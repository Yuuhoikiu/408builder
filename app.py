#!/usr/bin/env python3
"""408 错题知识点分析 - 本地应用

读取 csgraduates.com 存在浏览器 localStorage 中的作答记录
(answerBoardChoices)，抓取题目页面，按科目 / 知识点 / 错误类型
分类，并生成 Markdown 报告。仅使用 Python 标准库。
"""

from __future__ import annotations

import argparse
import copy
import gzip
import html as htmllib
import json
import os
import re
import sqlite3
import subprocess
import sys
import threading
import time
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import parse_qs, urlsplit
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent
WEB_INDEX = ROOT / "web" / "index.html"
STATIC_DIR = ROOT / "static"
DB_PATH = ROOT / "data.db"
SITE = "https://www.csgraduates.com"
ALLOWED_HOSTS = {"www.csgraduates.com", "csgraduates.com"}

SUBJECT_ORDER = ["数据结构", "组成原理", "操作系统", "计算机网络"]
TYPE_ORDER = ["单选错误", "多选漏选", "多选错选", "未作答"]

GENERIC_HEADINGS = {"选择题", "多选题", "单选题", "判断题", "解答题", "Text"}
URL_SUBJECTS = [
    (r"^/study_methods/408quiz/", "408 真题"),
    (r"^/study_methods/408simulate/", "408 模拟题"),
    (r"^/study_methods/exercise/", "408 练习题"),
    (r"^/study_methods/math/", "数学"),
    (r"^/study_methods/english/", "英语"),
    (r"^/study_methods/politics/", "政治"),
]

_CACHE: dict[str, str] = {}
_CACHE_LOCK = threading.Lock()

DIV_SCAN = re.compile(r"<div\b[^>]*>|</div\s*>", re.I)
CONTAINER_TAG = re.compile(r"<div\b[^>]*\bchoice-container\b[^>]*>", re.I)
ANSWER_CONTAINER = re.compile(r"<div\b[^>]*\banswer-container\b[^>]*>", re.I)
# 只处理 toc 以外的内容区，避免侧栏里的同名 class 干扰
CONTENT_START = re.compile(r"<main\b", re.I)


# --------------------------------------------------------------------------
# 抓取
# --------------------------------------------------------------------------

def fetch_page(url: str, use_cache: bool = True) -> str:
    parts = urlsplit(url)
    if parts.hostname and parts.hostname not in ALLOWED_HOSTS:
        raise ValueError(f"仅支持 csgraduates 站点：{url}")
    key = parts.path or "/"
    if use_cache:
        with _CACHE_LOCK:
            if key in _CACHE:
                return _CACHE[key]

    req = Request(
        SITE + key,
        headers={
            "User-Agent": (
                "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
                "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36"
            ),
            "Accept-Encoding": "gzip",
        },
    )
    with urlopen(req, timeout=40) as resp:
        raw = resp.read()
        if "gzip" in (resp.headers.get("Content-Encoding") or "").lower():
            raw = gzip.decompress(raw)
    text = raw.decode("utf-8", "replace")
    with _CACHE_LOCK:
        _CACHE[key] = text
    return text


def normalize_path(url: str) -> str:
    if not url:
        return ""
    path = urlsplit(url).path or "/"
    return path if path.endswith("/") else path + "/"


def absolute_url(url: str) -> str:
    url = (url or "").strip().strip("'\"")
    if not url:
        return ""
    if url.startswith("//"):
        return "https:" + url
    if url.startswith("/"):
        return SITE + url
    if url.startswith("http://"):
        return "https://" + url[len("http://"):]
    if url.startswith("https://"):
        return url
    return SITE + "/" + url.lstrip("./")


# --------------------------------------------------------------------------
# 本地数据库（SQLite）
# --------------------------------------------------------------------------

@contextmanager
def db():
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.row_factory = sqlite3.Row
    try:
        yield conn
        conn.commit()
    finally:
        conn.close()


def now_text() -> str:
    return datetime.now().strftime("%Y-%m-%d %H:%M")


def init_db():
    with db() as conn:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS pages (
                path TEXT PRIMARY KEY,
                title TEXT,
                fetched_at TEXT,
                questions TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS reports (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                scope TEXT,
                pages TEXT,
                stats TEXT,
                groups_json TEXT,
                generated_at TEXT
            );
            CREATE TABLE IF NOT EXISTS kps (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                subject TEXT,
                url TEXT NOT NULL DEFAULT '',
                content TEXT,
                content_html TEXT,
                paper_path TEXT,
                paper_title TEXT,
                created_at TEXT,
                UNIQUE(name, url)
            );
            CREATE TABLE IF NOT EXISTS attempts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                question_id TEXT NOT NULL,
                page_path TEXT,
                subject TEXT,
                num TEXT,
                selected TEXT,
                answer TEXT,
                correct INTEGER NOT NULL,
                created_at TEXT
            );
            CREATE INDEX IF NOT EXISTS idx_attempts_question
                ON attempts(question_id);
            CREATE TABLE IF NOT EXISTS essay_answers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                question_id TEXT NOT NULL,
                page_path TEXT,
                num TEXT,
                answer TEXT,
                score REAL,
                total REAL,
                comment TEXT,
                model TEXT,
                created_at TEXT
            );
            CREATE INDEX IF NOT EXISTS idx_essay_answers_question
                ON essay_answers(question_id);
            CREATE TABLE IF NOT EXISTS settings (
                key TEXT PRIMARY KEY,
                value TEXT
            );
            CREATE TABLE IF NOT EXISTS essay_drafts (
                question_id TEXT PRIMARY KEY,
                answer TEXT,
                updated_at TEXT
            );
            """
        )
        # 旧数据库补列：知识点正文富文本
        columns = {row["name"] for row in conn.execute("PRAGMA table_info(kps)")}
        if "content_html" not in columns:
            conn.execute("ALTER TABLE kps ADD COLUMN content_html TEXT")
        if "paper_path" not in columns:
            conn.execute("ALTER TABLE kps ADD COLUMN paper_path TEXT")
        if "paper_title" not in columns:
            conn.execute("ALTER TABLE kps ADD COLUMN paper_title TEXT")


def get_cached_page(path: str) -> dict | None:
    with db() as conn:
        row = conn.execute(
            "SELECT title, fetched_at, questions FROM pages WHERE path = ?", (path,)
        ).fetchone()
    if not row:
        return None
    try:
        questions = json.loads(row["questions"])
    except json.JSONDecodeError:
        return None
    if not questions:
        return None
    return {"title": row["title"], "fetched_at": row["fetched_at"], "questions": questions}


def store_page(path: str, questions: dict, title: str):
    if not questions:
        return
    with db() as conn:
        conn.execute(
            "INSERT INTO pages(path, title, fetched_at, questions) VALUES(?,?,?,?) "
            "ON CONFLICT(path) DO UPDATE SET title=excluded.title, "
            "fetched_at=excluded.fetched_at, questions=excluded.questions",
            (path, title, now_text(), json.dumps(questions, ensure_ascii=False)),
        )


def list_cached_pages() -> list[dict]:
    with db() as conn:
        rows = conn.execute(
            "SELECT path, title, fetched_at, questions FROM pages ORDER BY path"
        ).fetchall()
    pages = []
    for row in rows:
        try:
            questions = json.loads(row["questions"])
        except json.JSONDecodeError:
            questions = {}
        pages.append({
            "path": row["path"],
            "title": row["title"] or row["path"],
            "fetched_at": row["fetched_at"],
            "count": len([q for q in questions.values() if not q.get("essay")]),
        })
    return pages


def load_page(path: str, refresh: bool = False) -> tuple[dict, bool]:
    """读取页面题目，返回 (题目字典, 是否命中本地数据库)。"""
    if not refresh:
        cached = get_cached_page(path)
        if cached and all(
            "explanation_html" in q and "stem_html" in q
            for q in cached["questions"].values()
        ):
            return cached["questions"], True

    page_html = fetch_page(path, use_cache=not refresh)
    questions = parse_page(page_html, path)
    title = ""
    for question in questions.values():
        if question.get("page_title"):
            title = question["page_title"]
            break
    store_page(path, questions, title)
    return questions, False


def save_report(report: dict, scope: str, pages: list[str]):
    with db() as conn:
        conn.execute(
            "INSERT INTO reports(scope, pages, stats, groups_json, generated_at) "
            "VALUES(?,?,?,?,?)",
            (
                scope,
                json.dumps(pages, ensure_ascii=False),
                json.dumps(report["stats"], ensure_ascii=False),
                json.dumps(report["groups"], ensure_ascii=False),
                report["generated_at"],
            ),
        )
        conn.execute(
            "DELETE FROM reports WHERE id NOT IN "
            "(SELECT id FROM reports ORDER BY id DESC LIMIT 20)"
        )


def essay_bank_stats(pages: list[str]) -> tuple[int, float]:
    """统计套卷内解答题数量与满分，和作答情况无关。"""
    count = 0
    points = 0.0
    seen = set()
    for path in pages:
        path = str(path or "")
        if not path or path in seen:
            continue
        seen.add(path)
        cached = get_cached_page(path)
        if not cached:
            continue
        for question in cached["questions"].values():
            if question.get("essay"):
                count += 1
                points += float(question.get("points") or 0)
    return count, points


def essay_score_for_pages(pages: list[str]) -> tuple[float, float, int]:
    """汇总指定页面的解答题满分与最近一次 AI 评分。"""
    score = 0.0
    total = 0.0
    graded = 0
    seen = set()
    with db() as conn:
        for path in pages:
            path = str(path or "")
            if not path or path in seen:
                continue
            seen.add(path)
            cached = get_cached_page(path)
            if not cached:
                continue
            for question in cached["questions"].values():
                if not question.get("essay"):
                    continue
                total += float(question.get("points") or 0)
                row = conn.execute(
                    "SELECT score FROM essay_answers WHERE question_id = ? "
                    "ORDER BY id DESC LIMIT 1",
                    (question["id"],),
                ).fetchone()
                if row and row["score"] is not None:
                    score += float(row["score"])
                    graded += 1
    return score, total, graded


def practice_groups(pages: list[str], items: list[dict]) -> list[dict]:
    """按本次交卷的选择题结果，生成与错题报告一致的分组结构。"""
    by_id = {}
    for path in pages:
        cached = get_cached_page(path)
        if not cached:
            continue
        for question in cached["questions"].values():
            by_id[question["id"]] = question
    wrong_items = []
    unanswered_items = []
    for item in items:
        question = by_id.get(str(item.get("id") or ""))
        if not question or item.get("correct"):
            continue
        selected = [str(x) for x in (item.get("selected") or [])]
        entry = {
            "question": question,
            "kind": "错误" if selected else "未作答",
            "selected": selected,
            "expected": [
                str(x) for x in (item.get("answer") or question.get("answer") or [])
            ],
        }
        if selected:
            wrong_items.append(entry)
        else:
            unanswered_items.append(entry)
    return build_groups(wrong_items, unanswered_items)


def get_last_report() -> dict | None:
    with db() as conn:
        row = conn.execute(
            "SELECT id, scope, pages, stats, groups_json, generated_at "
            "FROM reports ORDER BY id DESC LIMIT 1"
        ).fetchone()
    if not row:
        return None
    try:
        return {
            "stats": json.loads(row["stats"]),
            "groups": json.loads(row["groups_json"]),
            "generated_at": row["generated_at"],
            "scope": row["scope"] or "",
            "pages": json.loads(row["pages"] or "[]"),
        }
    except json.JSONDecodeError:
        return None


def get_latest_report_for_page(page: str) -> dict | None:
    """取包含指定套卷、题目覆盖最全的一次报告，并合并其后的重做结果。"""
    return merged_report_for_paper(page, load_report_records())


def all_report_papers() -> list[str]:
    """列出所有有作答/报告的套卷路径。"""
    seen = set()
    paths = []
    with db() as conn:
        page_rows = conn.execute("SELECT path FROM pages ORDER BY path").fetchall()
        report_rows = conn.execute("SELECT pages FROM reports").fetchall()
    for row in page_rows:
        path = row["path"]
        if path and path not in seen:
            seen.add(path)
            paths.append(path)
    for row in report_rows:
        try:
            pages = json.loads(row["pages"] or "[]")
        except json.JSONDecodeError:
            continue
        for path in pages:
            if path and path not in seen:
                seen.add(path)
                paths.append(path)
    return paths


def per_paper_stats(report: dict, path: str) -> dict | None:
    """取报告里某套卷的统计，兼容只有单套卷的旧报告。"""
    for paper in report["stats"].get("papers") or []:
        if paper.get("path") == path:
            entry = dict(paper)
            if entry.get("answered") is None:
                entry["answered"] = (
                    int(entry.get("total") or 0) - int(entry.get("unanswered") or 0)
                )
            return entry
    if len(report["pages"]) == 1:
        stats = report["stats"]
        total = int(stats.get("total") or 0)
        unanswered = int(stats.get("unanswered") or 0)
        answered = stats.get("answered")
        return {
            "path": path,
            "title": report.get("scope") or path,
            "total": total,
            "answered": int(answered) if answered is not None else total - unanswered,
            "correct": stats.get("correct", 0),
            "wrong": stats.get("wrong", 0),
            "unanswered": unanswered,
            "accuracy": stats.get("accuracy", 0),
        }
    return None


def load_report_records() -> list[dict]:
    with db() as conn:
        rows = conn.execute(
            "SELECT id, scope, pages, stats, groups_json, generated_at "
            "FROM reports ORDER BY id DESC"
        ).fetchall()
    records = []
    for row in rows:
        try:
            records.append({
                "id": row["id"],
                "scope": row["scope"] or "",
                "pages": json.loads(row["pages"] or "[]"),
                "stats": json.loads(row["stats"]),
                "groups": json.loads(row["groups_json"]),
                "generated_at": row["generated_at"] or "",
            })
        except json.JSONDecodeError:
            continue
    return records


def _id_set(stats: dict, key: str) -> set[str]:
    return {str(item) for item in (stats.get(key) or []) if str(item)}


def _question_pages(pages: list[str]) -> dict[str, str]:
    result = {}
    for path in pages:
        cached = get_cached_page(path)
        if not cached:
            continue
        for key, question in cached["questions"].items():
            qid = str(question.get("id") or key or "")
            if qid:
                result[qid] = path
    return result


def merged_report_for_paper(path: str, records: list[dict]) -> dict | None:
    """以覆盖最全的报告为基底，叠加之后重做/错题练习的作答结果。

    总题量保持基底的整套卷题量，只更新正确 / 错误状态与得分。
    """
    candidates = [r for r in records if path in (r.get("pages") or [])]
    if not candidates:
        return None
    base = None
    base_total = -1
    for report in candidates:  # id 倒序，同覆盖取最新
        entry = per_paper_stats(report, path)
        total = int((entry or {}).get("total") or 0)
        if total > base_total:
            base = report
            base_total = total
    if base is None:
        return None

    stats = copy.deepcopy(base["stats"])
    groups = copy.deepcopy(base.get("groups") or [])
    correct = _id_set(stats, "correct_ids")
    wrong = _id_set(stats, "wrong_ids")
    unanswered = _id_set(stats, "unanswered_ids")
    if not (correct or wrong or unanswered):
        return {**base, "stats": stats, "groups": groups}

    newer = sorted(
        [r for r in candidates if r["id"] > base["id"]], key=lambda r: r["id"]
    )
    all_pages = set(base.get("pages") or [])
    for report in newer:
        all_pages.update(report.get("pages") or [])
    id_pages = _question_pages(sorted(all_pages))

    card_pool = {}

    def collect(report: dict, only_path: str = ""):
        for group in report.get("groups") or []:
            for kp in group.get("knowledges") or []:
                for card in kp.get("cards") or []:
                    qid = str(card.get("id") or "")
                    if not qid:
                        continue
                    page = card.get("page_path") or id_pages.get(qid) or ""
                    if only_path and page != only_path:
                        continue
                    item = copy.deepcopy(card)
                    item["_subject"] = group.get("subject") or "其他"
                    item["_kp_name"] = kp.get("name") or ""
                    item["_kp_url"] = kp.get("url") or ""
                    card_pool[qid] = item

    collect(base)
    latest_time = base.get("generated_at") or ""
    for report in newer:
        report_stats = report.get("stats") or {}
        applied = False
        for qid in _id_set(report_stats, "correct_ids"):
            correct.add(qid)
            wrong.discard(qid)
            unanswered.discard(qid)
            applied = True
        for qid in _id_set(report_stats, "wrong_ids"):
            wrong.add(qid)
            correct.discard(qid)
            unanswered.discard(qid)
            applied = True
        if applied:
            latest_time = max(latest_time, report.get("generated_at") or "")
        collect(report, path)

    unanswered = {
        qid for qid in unanswered if qid not in correct and qid not in wrong
    }

    grouped = {}
    subject_order = []
    for qid, card in card_pool.items():
        if qid in correct:
            continue
        subject = card.get("_subject") or "其他"
        if subject not in grouped:
            grouped[subject] = {}
            subject_order.append(subject)
        key = (card.get("_kp_name") or "", card.get("_kp_url") or "")
        grouped[subject].setdefault(key, []).append(card)

    rebuilt = []
    for subject in subject_order:
        knowledges = []
        group_wrong = 0
        group_unanswered = 0
        for (kp_name, kp_url), cards in grouped[subject].items():
            for card in cards:
                if card.get("kind") == "未作答":
                    group_unanswered += 1
                else:
                    group_wrong += 1
            knowledges.append({"name": kp_name, "url": kp_url, "cards": cards})
        rebuilt.append({
            "subject": subject,
            "wrong": group_wrong,
            "unanswered": group_unanswered,
            "knowledges": knowledges,
        })
    groups = rebuilt

    total = int(stats.get("total") or 0)
    correct_n = len(correct)
    wrong_n = len(wrong)
    stats["correct"] = correct_n
    stats["wrong"] = wrong_n
    stats["unanswered"] = max(0, total - correct_n - wrong_n)
    stats["answered"] = correct_n + wrong_n
    stats["choice_score"] = correct_n * 2
    stats["choice_total"] = total * 2
    stats["accuracy"] = round(correct_n * 100.0 / total, 1) if total else 0.0
    stats["correct_ids"] = sorted(correct)
    stats["wrong_ids"] = sorted(wrong)
    stats["unanswered_ids"] = sorted(unanswered)

    for paper in stats.get("papers") or []:
        paper_path = paper.get("path")
        if not paper_path:
            continue
        paper_total = int(paper.get("total") or 0)
        paper_correct = sum(
            1 for qid in correct if id_pages.get(qid) == paper_path
        )
        paper_wrong = sum(
            1 for qid in wrong if id_pages.get(qid) == paper_path
        )
        paper["correct"] = paper_correct
        paper["wrong"] = paper_wrong
        paper["unanswered"] = max(0, paper_total - paper_correct - paper_wrong)
        paper["answered"] = paper_correct + paper_wrong
        paper["choice_score"] = paper_correct * 2
        paper["choice_total"] = paper_total * 2
        paper["accuracy"] = (
            round(paper_correct * 100.0 / paper_total, 1) if paper_total else 0.0
        )

    return {
        **base,
        "stats": stats,
        "groups": groups,
        "generated_at": latest_time,
    }


def global_report() -> dict | None:
    """把每套卷的最新成绩合并为全局报告（含之后的错题重做结果）。"""
    records = load_report_records()
    if not records:
        return None

    paper_stats = {}
    paper_merged = {}
    for path in all_report_papers():
        merged = merged_report_for_paper(path, records)
        if not merged:
            continue
        entry = per_paper_stats(merged, path)
        if not entry:
            continue
        entry["path"] = path
        paper_stats[path] = entry
        paper_merged[path] = merged

    if not paper_stats:
        first = records[0]
        return {
            "stats": first["stats"],
            "groups": first["groups"],
            "generated_at": first["generated_at"],
            "scope": first["scope"] or "全部试卷",
            "pages": first["pages"],
        }

    allowed = set(paper_stats)
    stats = {}
    for key in ("total", "answered", "correct", "wrong", "unanswered"):
        stats[key] = sum(int(entry.get(key) or 0) for entry in paper_stats.values())
    stats["choice_score"] = stats["correct"] * 2
    stats["choice_total"] = stats["total"] * 2
    stats["accuracy"] = (
        round(stats["correct"] * 100.0 / stats["total"], 1)
        if stats["total"] else 0.0
    )
    stats["pages"] = len(allowed)

    attempt_pairs = (
        ("first_correct", "first_ids"),
        ("second_correct", "second_ids"),
        ("repeat_wrong", "repeat_ids"),
    )
    for count_key, id_key in attempt_pairs:
        merged_ids = []
        seen_ids = set()
        found_ids = False
        for path, merged in paper_merged.items():
            items = merged["stats"].get(id_key)
            if not isinstance(items, list):
                continue
            found_ids = True
            for item in items:
                item = str(item)
                if item in seen_ids:
                    continue
                seen_ids.add(item)
                merged_ids.append(item)
            paper_stats[path][id_key] = [str(item) for item in items]
            paper_stats[path][count_key] = len(items)
        if found_ids:
            stats[id_key] = merged_ids
            stats[count_key] = len(merged_ids)
        elif any(
            count_key in merged["stats"] for merged in paper_merged.values()
        ):
            stats[count_key] = sum(
                int(merged["stats"].get(count_key) or 0)
                for merged in paper_merged.values()
            )

    stats["papers"] = sorted(
        paper_stats.values(), key=lambda item: item.get("path") or "", reverse=True
    )

    grouped = {}
    subject_order = []
    seen_cards = set()
    for merged in paper_merged.values():
        for group in merged.get("groups") or []:
            subject = group.get("subject") or "其他"
            for kp in group.get("knowledges") or []:
                cards = []
                for card in kp.get("cards") or []:
                    qid = str(card.get("id") or "")
                    page = card.get("page_path") or ""
                    if page not in allowed:
                        continue
                    if qid and qid in seen_cards:
                        continue
                    if qid:
                        seen_cards.add(qid)
                    cards.append(card)
                if not cards:
                    continue
                if subject not in grouped:
                    grouped[subject] = {}
                    subject_order.append(subject)
                key = (kp.get("name") or "", kp.get("url") or "")
                grouped[subject].setdefault(key, []).extend(cards)

    groups = []
    for subject in subject_order:
        knowledges = []
        wrong_n = 0
        unanswered_n = 0
        for (kp_name, kp_url), cards in grouped[subject].items():
            for card in cards:
                if card.get("kind") == "未作答":
                    unanswered_n += 1
                else:
                    wrong_n += 1
            knowledges.append({"name": kp_name, "url": kp_url, "cards": cards})
        groups.append({
            "subject": subject,
            "wrong": wrong_n,
            "unanswered": unanswered_n,
            "knowledges": knowledges,
        })

    generated = max(
        (merged["generated_at"] for merged in paper_merged.values()), default=""
    )
    return {
        "stats": stats,
        "groups": groups,
        "generated_at": generated,
        "scope": "全部试卷",
        "pages": sorted(allowed, reverse=True),
    }


def report_response(report: dict | None) -> dict:
    if not report:
        return {"report": None}
    enrich_report(report)
    return {
        "report": {
            "stats": report["stats"],
            "groups": report["groups"],
            "essays": report.get("essays") or [],
            "generated_at": report["generated_at"],
        },
        "scope": report["scope"],
        "pages": report["pages"],
        "attempt_stats": attempt_stats(),
    }


def enrich_report(report: dict) -> dict:
    """给旧报告补齐题目 id / 页面路径 / 富文本题干与选项。"""
    by_num: dict[str, dict] = {}
    by_id: dict[str, dict] = {}
    for path in report.get("pages") or []:
        cached = get_cached_page(path)
        if not cached:
            continue
        for question in cached["questions"].values():
            by_num.setdefault(str(question["num"]), question)
            by_id[question["id"]] = question
    for group in report.get("groups") or []:
        for kp in group.get("knowledges") or []:
            for card in kp.get("cards") or []:
                question = by_id.get(card.get("id") or "") or by_num.get(str(card.get("num")))
                if not question:
                    continue
                if not card.get("id"):
                    card["id"] = question["id"]
                card["page_path"] = question["page_path"]
                if question.get("stem_html"):
                    card["stem_html"] = question["stem_html"]
                    card["stem"] = question.get("stem_text") or card.get("stem") or ""
                if question.get("explanation_html"):
                    card["explanation_html"] = question["explanation_html"]
                if question.get("options"):
                    card["options"] = [
                        {
                            "label": opt["label"],
                            "text": opt.get("plain") or opt.get("text"),
                            "html": opt.get("html") or "",
                        }
                        for opt in question["options"]
                    ]
    report["essays"] = report_essays(report.get("pages") or [])
    stats = report.setdefault("stats", {})
    if "choice_score" not in stats:
        stats["choice_score"] = int(stats.get("correct") or 0) * 2
        stats["choice_total"] = int(stats.get("answered") or 0) * 2
    pages_list = report.get("pages") or []
    essay_bank_count, essay_bank_points = essay_bank_stats(pages_list)
    essay_score, essay_total, essay_graded = essay_score_for_pages(pages_list)
    stats["essay_bank_count"] = essay_bank_count
    stats["essay_bank_points"] = essay_bank_points
    stats["essay_score"] = essay_score
    stats["essay_total"] = essay_total
    stats["essay_graded"] = essay_graded
    if not stats.get("essay_count"):
        stats["essay_count"] = essay_bank_count
    per_page = {}
    for path in pages_list:
        count, points = essay_bank_stats([path])
        score, total, graded = essay_score_for_pages([path])
        per_page[path] = (count, points, score, total, graded)
    attempt_keys = (
        "first_correct", "second_correct", "repeat_wrong",
        "first_ids", "second_ids", "repeat_ids",
    )
    single_page = len(pages_list) == 1
    for paper in stats.get("papers") or []:
        path = paper.get("path")
        count, points, score, total, graded = per_page.get(path, (0, 0, 0, 0, 0))
        paper["essay_bank_count"] = count
        paper["essay_bank_points"] = points
        paper["essay_score"] = score
        paper["essay_total"] = total
        paper["essay_graded"] = graded
        if not paper.get("essay_count"):
            paper["essay_count"] = count
        if single_page and path == pages_list[0]:
            for key in attempt_keys:
                if key in stats and key not in paper:
                    paper[key] = stats[key]
    return report


DB_TABLES = {
    "pages": {
        "label": "页面题库",
        "sql": "SELECT path AS id, title, fetched_at, length(questions) AS size "
               "FROM pages ORDER BY fetched_at DESC LIMIT 300",
    },
    "reports": {
        "label": "历史报告",
        "sql": "SELECT id, scope, generated_at, length(groups_json) AS size "
               "FROM reports ORDER BY id DESC LIMIT 100",
    },
    "kps": {
        "label": "知识点收藏",
        "sql": "SELECT id, name, subject, paper_title, created_at, "
               "length(content) AS size FROM kps ORDER BY id DESC LIMIT 300",
    },
    "attempts": {
        "label": "练习记录",
        "sql": "SELECT id, question_id, subject, num, correct, created_at "
               "FROM attempts ORDER BY id DESC LIMIT 300",
    },
    "essay_answers": {
        "label": "大题评分",
        "sql": "SELECT id, question_id, num, score, total, model, created_at "
               "FROM essay_answers ORDER BY id DESC LIMIT 300",
    },
}


def db_overview() -> dict:
    with db() as conn:
        counts = {}
        for table in DB_TABLES:
            counts[table] = conn.execute(
                f"SELECT COUNT(*) FROM {table}"  # noqa: S608 - 表名来自白名单
            ).fetchone()[0]
    size = DB_PATH.stat().st_size if DB_PATH.exists() else 0
    return {"counts": counts, "size": size, "path": str(DB_PATH)}


def format_score(value) -> str:
    try:
        number = float(value)
    except (TypeError, ValueError):
        return "0"
    if number == int(number):
        return str(int(number))
    return f"{number:.1f}"


def db_rows(table: str) -> list[dict]:
    info = DB_TABLES.get(table)
    if not info:
        raise ValueError("未知的数据表")
    if table == "reports":
        with db() as conn:
            rows = [dict(row) for row in conn.execute(
                "SELECT id, scope, pages, stats, generated_at, "
                "length(groups_json) AS size FROM reports "
                "ORDER BY id DESC LIMIT 100"
            )]
        result = []
        for row in rows:
            try:
                stats = json.loads(row.get("stats") or "{}")
            except json.JSONDecodeError:
                stats = {}
            try:
                pages = json.loads(row.get("pages") or "[]")
            except json.JSONDecodeError:
                pages = []
            choice_score = stats.get("choice_score")
            choice_total = stats.get("choice_total")
            if choice_score is None:
                choice_score = int(stats.get("correct") or 0) * 2
                choice_total = int(stats.get("answered") or 0) * 2
            essay_score = stats.get("essay_score")
            essay_total = stats.get("essay_total")
            if essay_score is None or essay_total is None:
                essay_score, essay_total, _ = essay_score_for_pages(pages)
            if stats.get("essay_count") == 0:
                essay_score, essay_total = 0, 0
            result.append({
                "id": row["id"],
                "scope": row.get("scope") or "",
                "选择题": f"{format_score(choice_score)} / {format_score(choice_total)}",
                "大题": f"{format_score(essay_score)} / {format_score(essay_total)}",
                "generated_at": row.get("generated_at") or "",
                "size": row.get("size") or 0,
            })
        return result
    with db() as conn:
        return [dict(row) for row in conn.execute(info["sql"])]


def db_delete(table: str, key: str) -> int:
    if table not in DB_TABLES:
        raise ValueError("未知的数据表")
    column = "path" if table == "pages" else "id"
    with db() as conn:
        cur = conn.execute(f"DELETE FROM {table} WHERE {column} = ?", (key,))  # noqa: S608
    return cur.rowcount


def db_clear(table: str) -> int:
    if table not in DB_TABLES:
        raise ValueError("未知的数据表")
    with db() as conn:
        cur = conn.execute(f"DELETE FROM {table}")  # noqa: S608
    return cur.rowcount


def export_db() -> dict:
    with db() as conn:
        pages = [dict(r) for r in conn.execute(
            "SELECT path, title, fetched_at, questions FROM pages ORDER BY path")]
        reports = [dict(r) for r in conn.execute(
            "SELECT scope, pages, stats, groups_json, generated_at "
            "FROM reports ORDER BY id")]
        kps = [dict(r) for r in conn.execute(
            "SELECT name, subject, url, content, content_html, paper_path, "
            "paper_title, created_at FROM kps ORDER BY id")]
        attempts = [dict(r) for r in conn.execute(
            "SELECT question_id, page_path, subject, num, selected, answer, "
            "correct, created_at FROM attempts ORDER BY id")]
        essay_answers = [dict(r) for r in conn.execute(
            "SELECT question_id, page_path, num, answer, score, total, comment, "
            "model, created_at FROM essay_answers ORDER BY id")]
    return {
        "version": 1,
        "exported_at": now_text(),
        "pages": pages,
        "reports": reports,
        "kps": kps,
        "attempts": attempts,
        "essay_answers": essay_answers,
    }


def import_db(data: dict) -> dict:
    if not isinstance(data, dict):
        raise ValueError("备份格式不正确")
    inserted = {}
    with db() as conn:
        pages = data.get("pages") or []
        if isinstance(pages, list):
            for row in pages:
                if not isinstance(row, dict) or not row.get("path"):
                    continue
                conn.execute(
                    "INSERT OR REPLACE INTO pages(path, title, fetched_at, questions) "
                    "VALUES(?,?,?,?)",
                    (row.get("path"), row.get("title") or "",
                     row.get("fetched_at") or "", row.get("questions") or "{}"),
                )
            inserted["pages"] = len(pages)
        reports = data.get("reports") or []
        if isinstance(reports, list):
            for row in reports:
                if not isinstance(row, dict):
                    continue
                conn.execute(
                    "INSERT INTO reports(scope, pages, stats, groups_json, generated_at) "
                    "VALUES(?,?,?,?,?)",
                    (row.get("scope") or "", row.get("pages") or "[]",
                     row.get("stats") or "{}", row.get("groups_json") or "[]",
                     row.get("generated_at") or now_text()),
                )
            inserted["reports"] = len(reports)
        kps = data.get("kps") or []
        if isinstance(kps, list):
            for row in kps:
                if not isinstance(row, dict) or not row.get("name"):
                    continue
                conn.execute(
                    "INSERT INTO kps(name, subject, url, content, content_html, "
                    "paper_path, paper_title, created_at) VALUES(?,?,?,?,?,?,?,?) "
                    "ON CONFLICT(name, url) DO UPDATE SET subject=excluded.subject, "
                    "content=excluded.content, content_html=excluded.content_html, "
                    "paper_path=excluded.paper_path, paper_title=excluded.paper_title",
                    (row.get("name"), row.get("subject") or "", row.get("url") or "",
                     row.get("content") or "", row.get("content_html") or "",
                     row.get("paper_path") or "", row.get("paper_title") or "",
                     row.get("created_at") or now_text()),
                )
            inserted["kps"] = len(kps)
        attempts = data.get("attempts") or []
        if isinstance(attempts, list):
            for row in attempts:
                if not isinstance(row, dict):
                    continue
                conn.execute(
                    "INSERT INTO attempts(question_id, page_path, subject, num, "
                    "selected, answer, correct, created_at) VALUES(?,?,?,?,?,?,?,?)",
                    (row.get("question_id") or "", row.get("page_path") or "",
                     row.get("subject") or "", row.get("num") or "",
                     row.get("selected") or "", row.get("answer") or "",
                     int(row.get("correct") or 0), row.get("created_at") or now_text()),
                )
            inserted["attempts"] = len(attempts)
        essay_answers = data.get("essay_answers") or []
        if isinstance(essay_answers, list):
            for row in essay_answers:
                if not isinstance(row, dict):
                    continue
                conn.execute(
                    "INSERT INTO essay_answers(question_id, page_path, num, answer, "
                    "score, total, comment, model, created_at) VALUES(?,?,?,?,?,?,?,?,?)",
                    (row.get("question_id") or "", row.get("page_path") or "",
                     row.get("num") or "", row.get("answer") or "",
                     float(row.get("score") or 0), float(row.get("total") or 0),
                     row.get("comment") or "", row.get("model") or "",
                     row.get("created_at") or now_text()),
                )
            inserted["essay_answers"] = len(essay_answers)
    return inserted


def list_recent_reports(limit: int = 20) -> list[dict]:
    """按时间倒序返回最近报告，供静态站按套卷切换。"""
    with db() as conn:
        rows = conn.execute(
            "SELECT id, scope, pages, stats, groups_json, generated_at "
            "FROM reports ORDER BY id DESC LIMIT ?", (limit,)
        ).fetchall()
    reports = []
    for row in rows:
        try:
            report = {
                "id": row["id"],
                "stats": json.loads(row["stats"]),
                "groups": json.loads(row["groups_json"]),
                "generated_at": row["generated_at"],
                "scope": row["scope"] or "",
                "pages": json.loads(row["pages"] or "[]"),
            }
        except json.JSONDecodeError:
            continue
        enrich_report(report)
        reports.append(report)
    return reports


def build_bundle() -> dict:
    """打包静态站所需数据：最近报告、题库、收藏。"""
    report = get_last_report()
    if report:
        enrich_report(report)
    global_data = global_report()
    if global_data:
        enrich_report(global_data)
    records = load_report_records()
    paper_reports = {}
    for path in all_report_papers():
        merged = merged_report_for_paper(path, records)
        if not merged:
            continue
        enrich_report(merged)
        paper_reports[path] = merged
    bank = {}
    for page in list_cached_pages():
        cached = get_cached_page(page["path"])
        if not cached:
            continue
        questions = load_page(page["path"])[0]
        bank[page["path"]] = {
            "title": page["title"],
            "questions": {k: v for k, v in questions.items() if not v.get("essay")},
        }
    return {
        "version": 1,
        "generated_at": now_text(),
        "report": report,
        "global": global_data,
        "reports": list_recent_reports(),
        "paper_reports": paper_reports,
        "bank": bank,
        "kps": list_kps(),
    }


def export_static() -> dict:
    """把当前数据导出为可直接部署的静态站。"""
    bundle = build_bundle()
    STATIC_DIR.mkdir(exist_ok=True)
    data_path = STATIC_DIR / "data.json"
    index_path = STATIC_DIR / "index.html"
    data_path.write_text(json.dumps(bundle, ensure_ascii=False), "utf-8")
    index_path.write_text(WEB_INDEX.read_text("utf-8"), "utf-8")
    (STATIC_DIR / ".nojekyll").write_text("", "utf-8")
    return {
        "data_size": data_path.stat().st_size,
        "index_size": index_path.stat().st_size,
        "pages": len(bundle["bank"]),
        "kps": len(bundle["kps"]),
        "path": str(STATIC_DIR),
    }


def save_kp(
    name: str,
    subject: str,
    url: str,
    content: str,
    content_html: str,
    paper_path: str = "",
    paper_title: str = "",
) -> dict:
    with db() as conn:
        conn.execute(
            "INSERT INTO kps(name, subject, url, content, content_html, "
            "paper_path, paper_title, created_at) VALUES(?,?,?,?,?,?,?,?) "
            "ON CONFLICT(name, url) DO UPDATE SET subject=excluded.subject, "
            "content=CASE WHEN excluded.content != '' THEN excluded.content "
            "ELSE kps.content END, "
            "content_html=CASE WHEN excluded.content_html != '' THEN excluded.content_html "
            "ELSE kps.content_html END, "
            "paper_path=CASE WHEN excluded.paper_path != '' THEN excluded.paper_path "
            "ELSE kps.paper_path END, "
            "paper_title=CASE WHEN excluded.paper_title != '' THEN excluded.paper_title "
            "ELSE kps.paper_title END",
            (name, subject, url, content, content_html, paper_path, paper_title, now_text()),
        )
        row = conn.execute(
            "SELECT id, name, subject, url, content, content_html, "
            "paper_path, paper_title, created_at FROM kps "
            "WHERE name = ? AND url = ?",
            (name, url),
        ).fetchone()
    return dict(row)


def list_kps() -> list[dict]:
    with db() as conn:
        rows = conn.execute(
            "SELECT id, name, subject, url, content, content_html, "
            "paper_path, paper_title, created_at FROM kps "
            "ORDER BY paper_path DESC, id DESC"
        ).fetchall()
    return [dict(row) for row in rows]


def delete_kp(kp_id: int):
    with db() as conn:
        conn.execute("DELETE FROM kps WHERE id = ?", (kp_id,))


def save_attempt(question_id: str, page_path: str, subject: str, num: str,
                 selected: list[str], answer: list[str], correct: bool):
    with db() as conn:
        conn.execute(
            "INSERT INTO attempts(question_id, page_path, subject, num, "
            "selected, answer, correct, created_at) VALUES(?,?,?,?,?,?,?,?)",
            (
                question_id,
                page_path,
                subject,
                num,
                json.dumps(selected, ensure_ascii=False),
                json.dumps(answer, ensure_ascii=False),
                1 if correct else 0,
                now_text(),
            ),
        )


def attempt_stats() -> dict[str, dict]:
    """按题目汇总练习记录：做错次数、做对次数、上次结果。"""
    with db() as conn:
        rows = conn.execute(
            "SELECT question_id, correct, created_at FROM attempts ORDER BY id"
        ).fetchall()
    stats: dict[str, dict] = {}
    for row in rows:
        entry = stats.setdefault(row["question_id"], {
            "wrong": 0, "right": 0, "last_correct": None, "last_at": ""
        })
        if row["correct"]:
            entry["right"] += 1
        else:
            entry["wrong"] += 1
        entry["last_correct"] = bool(row["correct"])
        entry["last_at"] = row["created_at"]
    return stats


def question_stats(question_id: str) -> dict:
    return attempt_stats().get(question_id, {
        "wrong": 0, "right": 0, "last_correct": None, "last_at": ""
    })


# --------------------------------------------------------------------------
# 解答题与 AI 评分
# --------------------------------------------------------------------------

DEFAULT_AI_BASE = "https://api.deepseek.com"
DEFAULT_AI_MODEL = "deepseek-chat"


def get_setting(key: str, default: str = "") -> str:
    with db() as conn:
        row = conn.execute("SELECT value FROM settings WHERE key = ?", (key,)).fetchone()
    return row["value"] if row and row["value"] is not None else default


def set_setting(key: str, value: str):
    with db() as conn:
        conn.execute(
            "INSERT INTO settings(key, value) VALUES(?,?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (key, value),
        )


def ai_config() -> dict:
    return {
        "base_url": get_setting("ai_base_url", DEFAULT_AI_BASE),
        "model": get_setting("ai_model", DEFAULT_AI_MODEL),
        "api_key": get_setting("ai_api_key", ""),
    }


def mask_key(key: str) -> str:
    if not key:
        return ""
    if len(key) <= 12:
        return "已配置"
    return key[:6] + "…" + key[-4:]


def save_essay_answer(question_id: str, page_path: str, num: str, answer: str,
                      score: float, total: float, comment: str, model: str) -> dict:
    created = now_text()
    with db() as conn:
        conn.execute(
            "INSERT INTO essay_answers(question_id, page_path, num, answer, score, "
            "total, comment, model, created_at) VALUES(?,?,?,?,?,?,?,?,?)",
            (question_id, page_path, num, answer, score, total, comment, model, created),
        )
    return {"score": score, "total": total, "comment": comment,
            "model": model, "created_at": created}


def essay_history(question_id: str, limit: int = 8) -> list[dict]:
    with db() as conn:
        rows = conn.execute(
            "SELECT answer, score, total, comment, model, created_at "
            "FROM essay_answers WHERE question_id = ? ORDER BY id DESC LIMIT ?",
            (question_id, limit),
        ).fetchall()
    return [dict(row) for row in rows]


def essay_draft(question_id: str) -> str:
    with db() as conn:
        row = conn.execute(
            "SELECT answer FROM essay_drafts WHERE question_id = ?", (question_id,)
        ).fetchone()
    return (row["answer"] if row else "") or ""


def save_essay_draft(question_id: str, answer: str):
    with db() as conn:
        conn.execute(
            "INSERT INTO essay_drafts(question_id, answer, updated_at) VALUES(?,?,?) "
            "ON CONFLICT(question_id) DO UPDATE SET answer = excluded.answer, "
            "updated_at = excluded.updated_at",
            (question_id, answer, now_text()),
        )


def report_essays(pages: list[str] | None = None) -> list[dict]:
    """把已评分的大题整理进报告：每道题取最近一次评分，并汇总最佳分与次数。"""
    with db() as conn:
        rows = conn.execute(
            "SELECT e.question_id, e.page_path, e.num, e.answer, e.score, e.total, "
            "e.comment, e.created_at, "
            "(SELECT COUNT(*) FROM essay_answers x WHERE x.question_id = e.question_id) AS attempts, "
            "(SELECT MAX(score) FROM essay_answers x WHERE x.question_id = e.question_id) AS best "
            "FROM essay_answers e JOIN ("
            "  SELECT question_id, MAX(id) AS mid FROM essay_answers GROUP BY question_id"
            ") t ON e.id = t.mid "
            "ORDER BY e.page_path, CAST(e.num AS INTEGER)"
        ).fetchall()
    items = []
    for row in rows:
        if pages and row["page_path"] not in pages:
            continue
        question = essay_question(row["question_id"])
        if not question:
            continue
        items.append({
            "id": row["question_id"],
            "num": row["num"],
            "subject": question.get("subject") or "",
            "page_path": row["page_path"],
            "page_title": question.get("page_title") or "",
            "page_url": question.get("page_url") or "",
            "stem": (question.get("stem_text") or "").strip()[:160],
            "points": row["total"] or question.get("points") or 10,
            "score": row["score"],
            "best": row["best"],
            "attempts": row["attempts"],
            "answer": row["answer"] or "",
            "comment": row["comment"] or "",
            "created_at": row["created_at"],
        })
    return items


def essay_payload(question: dict) -> dict:
    return {
        "id": question["id"],
        "num": question["num"],
        "subject": question.get("subject") or "",
        "page_path": question.get("page_path") or "",
        "page_title": question.get("page_title") or "",
        "stem": question.get("stem_text") or question.get("stem") or "",
        "stem_html": question.get("stem_html") or "",
        "tags": question.get("tags") or [],
        "points": question.get("points") or 10,
        "answer_html": question.get("explanation_html") or "",
        "answer_text": question.get("explanation_text") or "",
        "draft": essay_draft(question["id"]),
        "history": essay_history(question["id"], 5),
    }


def list_essays(page: str = "") -> dict:
    items: list[dict] = []
    papers: list[dict] = []
    for meta in list_cached_pages():
        if page and meta["path"] != page:
            continue
        cached = get_cached_page(meta["path"])
        if not cached:
            continue
        page_items = [
            essay_payload(q) for q in cached["questions"].values() if q.get("essay")
        ]
        if not page_items:
            continue
        page_items.sort(key=lambda q: int(q["num"]) if str(q["num"]).isdigit() else 999)
        items.extend(page_items)
        papers.append({"path": meta["path"], "title": meta["title"], "count": len(page_items)})
    return {"items": items, "papers": papers}


def ai_grade(question: dict, answer: str, total: float | None = None) -> dict:
    """调用 OpenAI 兼容接口（默认 DeepSeek）给解答题评分。"""
    cfg = ai_config()
    if not cfg["api_key"]:
        raise ValueError("尚未配置 AI API Key，请先在本页的「AI 设置」中填写。")
    answer = (answer or "").strip()
    if not answer:
        raise ValueError("请先填写你的作答内容。")

    total = float(total or question.get("points") or 10)
    total = max(1.0, min(100.0, total))
    stem = (question.get("stem_text") or "").strip()[:6000]
    reference = (question.get("explanation_text") or "").strip()[:8000]
    system = (
        "你是 408 计算机学科专业基础综合的阅卷老师。请严格依据参考答案和满分评分，"
        "按关键步骤给分，合理的等价表述可以得分；作答完全无关给 0 分。"
        "评语用中文，指出得分点与失分点，不超过 150 字。"
        '只输出一个 JSON 对象，不要额外文字：{"score": 数字, "comment": "评语"}。'
    )
    user = (
        f"题目：\n{stem}\n\n参考答案：\n{reference}\n\n"
        f"满分：{total:g} 分\n\n考生作答：\n{answer[:6000]}\n\n请只输出 JSON。"
    )

    url = cfg["base_url"].rstrip("/")
    if not url.endswith("/chat/completions"):
        url += "/chat/completions"
    body = {
        "model": cfg["model"],
        "messages": [
            {"role": "system", "content": system},
            {"role": "user", "content": user},
        ],
        "temperature": 0.2,
        "stream": False,
    }
    req = Request(
        url,
        data=json.dumps(body, ensure_ascii=False).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Authorization": "Bearer " + cfg["api_key"],
        },
        method="POST",
    )
    try:
        with urlopen(req, timeout=120) as resp:
            data = json.loads(resp.read().decode("utf-8", "replace"))
    except HTTPError as exc:
        detail = exc.read().decode("utf-8", "replace")[:300]
        raise ValueError(f"AI 接口错误（HTTP {exc.code}）：{detail}") from exc
    except Exception as exc:  # noqa: BLE001
        raise ValueError(f"调用 AI 接口失败：{exc}") from exc

    content = (((data.get("choices") or [{}])[0].get("message") or {})
               .get("content") or "").strip()
    match = re.search(r"\{.*\}", content, re.S)
    if not match:
        raise ValueError("AI 返回内容不是有效 JSON，请重试。")
    try:
        parsed = json.loads(match.group(0))
        score = float(parsed.get("score"))
        comment = str(parsed.get("comment") or "").strip()
    except (ValueError, TypeError, json.JSONDecodeError) as exc:
        raise ValueError("AI 返回内容无法解析为分数，请重试。") from exc
    score = max(0.0, min(total, score))
    return {"score": score, "total": total, "comment": comment, "model": cfg["model"]}


def essay_question(question_id: str) -> dict | None:
    for meta in list_cached_pages():
        cached = get_cached_page(meta["path"])
        if not cached:
            continue
        question = cached["questions"].get(question_id)
        if question and question.get("essay"):
            return question
    return None


# --------------------------------------------------------------------------
# HTML 解析
# --------------------------------------------------------------------------

def strip_tags(fragment: str) -> str:
    text = re.sub(r"(?is)<(script|style)\b.*?</\1>", "", fragment or "")
    text = re.sub(r"(?s)<[^>]+>", "", text)
    return re.sub(r"\s+", " ", htmllib.unescape(text)).strip()


def get_attr(tag: str, name: str) -> str | None:
    m = re.search(
        r"""\b%s\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))""" % re.escape(name),
        tag,
        re.I,
    )
    if not m:
        return None
    value = m.group(1) if m.group(1) is not None else (
        m.group(2) if m.group(2) is not None else m.group(3)
    )
    return htmllib.unescape(value)


def div_block_end(source: str, start: int) -> int:
    depth = 0
    for m in DIV_SCAN.finditer(source, start):
        if m.group(0).lower().startswith("</"):
            depth -= 1
        else:
            depth += 1
        if depth == 0:
            return m.end()
    return len(source)


def html_to_md(fragment: str) -> str:
    s = fragment or ""
    s = re.sub(r"(?is)<(script|style)\b.*?</\1>", "", s)
    s = re.sub(r"(?is)<!--.*?-->", "", s)

    def img_repl(m: re.Match) -> str:
        src = get_attr(m.group(0), "src") or ""
        alt = get_attr(m.group(0), "alt") or ""
        return f"![{alt}]({absolute_url(src)})" if src else ""

    def a_repl(m: re.Match) -> str:
        href = get_attr(m.group(0), "href") or ""
        text = strip_tags(m.group(2))
        if not text:
            return ""
        return f"[{text}]({absolute_url(href)})" if href else text

    s = re.sub(r"(?is)<img\b[^>]*>", img_repl, s)
    s = re.sub(r"(?is)<a\b([^>]*)>(.*?)</a>", a_repl, s)
    s = re.sub(r"(?is)<(strong|b)\b[^>]*>(.*?)</\1>", r"**\2**", s)
    s = re.sub(r"(?is)<(em|i)\b[^>]*>(.*?)</\1>", r"*\2*", s)
    s = re.sub(
        r"(?is)<code\b[^>]*>(.*?)</code>",
        lambda m: "`" + strip_tags(m.group(1)) + "`",
        s,
    )
    s = re.sub(r"(?i)<br\s*/?>", "\n", s)
    s = re.sub(r"(?i)</p\s*>", "\n\n", s)
    s = re.sub(r"(?i)<p\b[^>]*>", "", s)
    s = re.sub(r"(?i)<li\b[^>]*>", "\n- ", s)
    s = re.sub(r"(?i)</li\s*>", "", s)
    s = re.sub(r"(?i)</?(ul|ol)\b[^>]*>", "\n", s)
    s = re.sub(r"(?i)<t[hd]\b[^>]*>", "", s)
    s = re.sub(r"(?i)</t[hd]\s*>", " | ", s)
    s = re.sub(r"(?i)</?tr\b[^>]*>", "\n", s)
    s = re.sub(r"(?i)</?table\b[^>]*>", "\n", s)
    s = re.sub(r"(?is)<[^>]+>", "", s)
    s = htmllib.unescape(s)
    s = s.replace("\xa0", " ")
    s = re.sub(r"[ \t]+\n", "\n", s)
    s = re.sub(r"\n{3,}", "\n\n", s)
    s = re.sub(r"[ \t]{2,}", " ", s)
    return s.strip()


def html_to_text(fragment: str) -> str:
    """把题干/选项 HTML 转成适合网页展示的纯文本。"""
    s = fragment or ""
    s = re.sub(r"(?is)<(script|style)\b.*?</\1>", "", s)
    s = re.sub(r"(?is)<!--.*?-->", "", s)
    s = re.sub(r"(?is)<img\b[^>]*>", "［图片］", s)
    s = re.sub(r"(?i)<br\s*/?>", "\n", s)
    s = re.sub(r"(?i)<p\b[^>]*>", "", s)
    s = re.sub(r"(?i)</p\s*>", "\n\n", s)
    s = re.sub(r"(?i)<li\b[^>]*>", "\n· ", s)
    s = re.sub(r"(?i)</?(ul|ol)\b[^>]*>", "\n", s)
    s = re.sub(r"(?i)<t[hd]\b[^>]*>", " ", s)
    s = re.sub(r"(?i)</t[hd]\s*>", " | ", s)
    s = re.sub(r"(?i)</?tr\b[^>]*>", "\n", s)
    s = re.sub(r"(?is)<[^>]+>", "", s)
    s = htmllib.unescape(s).replace("\xa0", " ")
    s = re.sub(r"[ \t]+\n", "\n", s)
    s = re.sub(r"\n{3,}", "\n\n", s)
    s = re.sub(r"[ \t]{2,}", " ", s)
    return s.strip()


def tag_block_end(source: str, start: int, tag: str) -> int:
    """返回从 start 处开始的那个 <tag> 的闭合标签结束位置。"""
    pattern = re.compile(r"<(/?)%s\b[^>]*>" % re.escape(tag), re.I)
    depth = 0
    for m in pattern.finditer(source, start):
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return m.end()
    return len(source)


KATEX_OPEN = re.compile(r"""(?is)<span\b[^>]*class=["']?[^"'>]*\bkatex\b[^>]*>""")
KATEX_MSUB = re.compile(r"""(?is)<span\b[^>]*class=["']?[^"'>]*\bmsupsub\b[^>]*>""")
KATEX_SPACE = re.compile(r"""(?is)<span\b[^>]*class=["']?[^"'>]*\bmspace\b[^>]*>\s*</span>""")


def _katex_fragment(block: str, rich: bool) -> str:
    """把单个 KaTeX 渲染块的内部 HTML 还原成可读内容。"""
    s = block or ""
    # 上下标：负 top 视为上标，正 top 视为下标
    while True:
        m = KATEX_MSUB.search(s)
        if not m:
            break
        end = tag_block_end(s, m.start(), "span")
        inner = s[m.end():end]
        inner = re.sub(r"(?is)</span\s*>\s*$", "", inner)
        tm = re.search(r"""(?i)\btop\s*:\s*(-?\d*\.?\d+)em""", inner)
        top = float(tm.group(1)) if tm else -1.0
        kind = "SUP" if top < 0 else "SUB"
        text = htmllib.unescape(re.sub(r"(?is)<[^>]+>", "", inner)).strip()
        s = s[:m.start()] + f"\x01{kind}{{{text}}}\x01" + s[end:]
    s = KATEX_SPACE.sub(" ", s)
    s = re.sub(r"(?is)<[^>]+>", "", s)
    s = htmllib.unescape(s).replace("\xa0", " ")
    s = re.sub(r"[ \t]+", " ", s)
    if rich:
        def rep(m: re.Match) -> str:
            tag = "sup" if m.group(1) == "SUP" else "sub"
            return f"<{tag}>{htmllib.escape(m.group(2), quote=False)}</{tag}>"

        s = re.sub(r"\x01(SUP|SUB)\{(.*?)\}\x01", rep, s)
    else:
        s = re.sub(
            r"\x01(SUP|SUB)\{(.*?)\}\x01",
            lambda m: ("^" if m.group(1) == "SUP" else "_") + "(" + m.group(2) + ")",
            s,
        )
    return s.strip()


def demote_katex(fragment: str, rich: bool = True) -> str:
    """把 KaTeX 渲染出的 HTML 转成可读文本（可保留 sup/sub 富文本）。"""
    s = fragment or ""
    if "katex" not in s:
        return s
    pieces: list[str] = []
    pos = 0
    for m in KATEX_OPEN.finditer(s):
        if m.start() < pos:
            continue
        end = tag_block_end(s, m.start(), "span")
        pieces.append(s[pos:m.start()])
        inner = s[m.end():end]
        inner = re.sub(r"(?is)</span\s*>\s*$", "", inner)
        pieces.append(_katex_fragment(inner, rich))
        pos = end
    pieces.append(s[pos:])
    return "".join(pieces)


def clean_katex(block: str) -> str:
    """保留 KaTeX 原始结构（类名与内联样式），只去掉脚本与事件属性。"""
    s = re.sub(r"(?is)<(script|style|iframe|object|embed)\b.*?</\1>", "", block)
    s = re.sub(r"""(?i)\son[a-z]+\s*=\s*("[^"]*"|'[^']*'|[^\s>]+)""", "", s)
    s = re.sub(r"""(?i)(href|xlink:href)\s*=\s*("|')javascript:[^"']*\2""", 'href="#"', s)
    s = replace_tag_blocks(s, SVG_OPEN, "svg", clean_svg)
    return s


def stash_katex(source: str) -> tuple[str, list[str]]:
    """把 KaTeX 公式块整体暂存，清洗其余 HTML 后再还原，避免公式被拆散。"""
    s = source or ""
    if "katex" not in s:
        return s, []
    blocks: list[str] = []
    pieces: list[str] = []
    pos = 0
    for m in KATEX_OPEN.finditer(s):
        if m.start() < pos:
            continue
        end = tag_block_end(s, m.start(), "span")
        pieces.append(s[pos:m.start()])
        blocks.append(clean_katex(s[m.start():end]))
        pieces.append(f"\x00KATEX{len(blocks) - 1}\x00")
        pos = end
    pieces.append(s[pos:])
    return "".join(pieces), blocks


EXPLANATION_TAGS = {
    "p", "br", "strong", "b", "em", "i", "u", "code", "pre", "blockquote",
    "ul", "ol", "li", "table", "thead", "tbody", "tr", "th", "td",
    "span", "div", "sup", "sub", "hr", "h1", "h2", "h3", "h4", "h5", "h6",
    "figure", "figcaption",
}


def replace_tag_blocks(source: str, open_re: re.Pattern, tag: str, fn) -> str:
    """按标签配对整体替换块内容，避免嵌套同名标签被截断。"""
    s = source or ""
    pieces: list[str] = []
    pos = 0
    for m in open_re.finditer(s):
        if m.start() < pos:
            continue
        end = tag_block_end(s, m.start(), tag)
        pieces.append(s[pos:m.start()])
        pieces.append(fn(s[m.start():end]))
        pos = end
    pieces.append(s[pos:])
    return "".join(pieces)


SVG_OPEN = re.compile(r"(?is)<svg\b", re.I)


def clean_svg(svg: str) -> str:
    """清洗内联 SVG 中的脚本与事件属性，保留图形本身。"""
    s = re.sub(r"(?is)<script\b.*?</script>", "", svg)
    s = re.sub(r"(?is)<style\b.*?</style>", "", s)
    # drawio 导出的 SVG 会把文字标签额外存成 base64 图片，
    # 已有 foreignObject 文本时去掉这些重复图片，避免正文体积膨胀。
    if "foreignObject" in s and "<image" in s:
        s = re.sub(r"(?is)<image\b[^>]*>", "", s)
        s = re.sub(r"(?is)</image\s*>", "", s)
    s = re.sub(r"(?i)\son[a-z]+\s*=\s*(\"[^\"]*\"|'[^']*'|[^\s>]+)", "", s)
    s = re.sub(
        r"(?i)(xlink:href|href)\s*=\s*(\"|')javascript:[^\"']*\2",
        'href="#"',
        s,
    )
    return s


def sanitize_explanation(fragment: str) -> str:
    """把解析 HTML 清洗成可安全展示的富文本，保留图片、表格与公式。"""
    s = fragment or ""
    s = re.sub(r"(?is)<(script|style|noscript|iframe|object|embed)\b.*?</\1>", "", s)
    s = re.sub(r"(?is)<!--.*?-->", "", s)
    # 公式块整体保留（类名 + 内联样式），交给 KaTeX 样式表渲染
    s, katex_blocks = stash_katex(s)

    svgs: list[str] = []

    def stash(block: str) -> str:
        svgs.append(clean_svg(block))
        return f"\x00SVG{len(svgs) - 1}\x00"

    s = replace_tag_blocks(s, SVG_OPEN, "svg", stash)
    s = re.sub(r"(?is)<!doctype[^>]*>", "", s)

    def repl(m: re.Match) -> str:
        closing, name = m.group(1), m.group(2).lower()
        raw = m.group(0)
        if name == "img":
            if closing:
                return ""
            src = get_attr(raw, "src") or ""
            if src.startswith("data:image/"):
                return raw
            src = absolute_url(src)
            if not src:
                return ""
            alt = get_attr(raw, "alt") or ""
            return '<img class="exp-figure" src="%s" alt="%s" loading="lazy">' % (
                htmllib.escape(src, quote=True), htmllib.escape(alt, quote=True))
        if name == "a":
            if closing:
                return "</a>"
            href = absolute_url(get_attr(raw, "href") or "")
            if not href:
                return ""
            return '<a href="%s" target="_blank" rel="noopener">' % htmllib.escape(href, quote=True)
        if name not in EXPLANATION_TAGS:
            return ""
        if closing:
            return f"</{name}>"
        attrs = ""
        if name in ("td", "th"):
            for attr in ("colspan", "rowspan"):
                value = get_attr(raw, attr)
                if value:
                    attrs += ' %s="%s"' % (attr, htmllib.escape(value, quote=True))
        return f"<{name}{attrs}>"

    s = re.sub(r"(?is)<(/?)([a-z][a-z0-9]*)([^>]*)>", repl, s)
    for index, svg in enumerate(svgs):
        s = s.replace(f"\x00SVG{index}\x00", f'<div class="exp-figure">{svg}</div>')
    for index, block in enumerate(katex_blocks):
        s = s.replace(f"\x00KATEX{index}\x00", block)
    return s.strip()


def extract_main_text(page_html: str) -> str:
    """提取知识讲解页的正文文本，用于保存到本地。"""
    match = re.search(r"(?is)<main\b[^>]*>(.*?)</main>", page_html or "")
    body = match.group(1) if match else (page_html or "")
    body = re.sub(r"(?is)<(script|style|nav|header|footer|aside)\b.*?</\1>", "", body)
    return html_to_text(body)[:30000]


def sanitize_article(page_html: str) -> str:
    """提取知识点正文并清洗为可展示的富文本，保留配图与公式。"""
    match = re.search(r"(?is)<main\b[^>]*>(.*?)</main>", page_html or "")
    body = match.group(1) if match else (page_html or "")
    body = re.sub(r"(?is)<(nav|header|footer|aside)\b.*?</\1>", "", body)
    return sanitize_explanation(body)[:6000000]


def parse_tags(raw: str | None) -> list[str]:
    if not raw:
        return []
    raw = raw.strip().strip("[]")
    parts = re.split(r"[,，、;；]+", raw)
    return [p.strip() for p in parts if p.strip()]


def guess_subject(path: str, h4: str, h3: str, tags: list[str]) -> str:
    if h4 and h4 not in GENERIC_HEADINGS:
        return h4
    if tags and tags[0] in {"高等数学", "线性代数", "概率论与数理统计"}:
        return tags[0]
    for pattern, name in URL_SUBJECTS:
        if re.search(pattern, path):
            return name
    if h3 and h3 not in GENERIC_HEADINGS:
        return h3
    if h4:
        return h4
    return "未分类"


def parse_kp_links(block: str) -> dict[str, str]:
    links: dict[str, str] = {}
    for anchor in re.findall(r"(?is)<a\b[^>]*quiz-tag-kp-link[^>]*>", block):
        href = get_attr(anchor, "href") or ""
        title = get_attr(anchor, "title") or ""
        name_m = re.search(r"「(.+?)」", title)
        name = name_m.group(1) if name_m else ""
        if name and href:
            links[name] = absolute_url(href)
    return links


def essay_points(text: str) -> float:
    """从参考答案里的「（X 分）」标注推算满分，缺失时按 10 分。"""
    marks = [int(x) for x in re.findall(r"[（(]\s*(\d{1,2})\s*分\s*[)）]", text or "")]
    total = sum(marks)
    return float(total) if 1 <= total <= 30 else 10.0


def parse_page(page_html: str, page_path: str) -> dict:
    start_match = CONTENT_START.search(page_html)
    source = page_html[start_match.start():] if start_match else page_html

    token_re = re.compile(
        r"<h([345])\b([^>]*)>(.*?)</h\1>|"
        + CONTAINER_TAG.pattern + "|" + ANSWER_CONTAINER.pattern,
        re.I | re.S,
    )
    current_h3 = current_h4 = current_h5 = ""
    current_h5_id = ""
    last_heading_end = 0
    questions: dict[str, dict] = {}

    for m in token_re.finditer(source):
        if m.group(1):
            level = int(m.group(1))
            text = strip_tags(m.group(3))
            if level == 3:
                current_h3, current_h4, current_h5 = text, "", ""
            elif level == 4:
                current_h4, current_h5 = text, ""
            else:
                current_h5 = text
                current_h5_id = get_attr(m.group(2), "id") or ""
            last_heading_end = m.end()
            continue

        tag = m.group(0)
        if "answer-container" in tag.lower():
            # 解答题：题干在 h5 之后，答案与解析在紧随其后的 solution-detail 中
            answer_end = div_block_end(source, m.start())
            sol_open = re.search(
                r"(?is)<div\b[^>]*\bsolution-detail\b[^>]*>",
                source[answer_end:answer_end + 800],
            )
            solution = ""
            block_end = answer_end
            if sol_open:
                sol_start = answer_end + sol_open.start()
                sol_end = div_block_end(source, sol_start)
                block_end = sol_end
                solution = source[answer_end + sol_open.end():sol_end - len("</div>")]
            block = source[m.start():block_end]
            stem = source[last_heading_end:m.start()]

            qid = re.sub(r"^quiz-", "", (get_attr(tag, "id") or "").strip())
            if not qid:
                qid = "essay-" + page_path.strip("/").replace("/", "-") + "-" + current_h5
            if qid in questions:
                continue

            stem_plain = demote_katex(stem, rich=False)
            sol_plain = demote_katex(solution, rich=False)
            tags = parse_tags(get_attr(tag, "data-tags"))
            page_url = absolute_url(get_attr(tag, "data-page-url") or "")
            page_title = get_attr(tag, "data-page-title") or ""
            questions[qid] = {
                "id": qid,
                "num": current_h5,
                "anchor": current_h5_id,
                "section": current_h3,
                "subject": guess_subject(page_path, current_h4, current_h3, tags),
                "stem": html_to_md(stem_plain),
                "stem_text": html_to_text(stem_plain),
                "stem_html": sanitize_explanation(stem),
                "options": [],
                "answer": "",
                "tags": tags,
                "kp_links": parse_kp_links(block),
                "multiple": False,
                "explanation": html_to_md(sol_plain),
                "explanation_text": html_to_text(sol_plain),
                "explanation_html": sanitize_explanation(solution),
                "page_url": page_url or (SITE + page_path),
                "page_title": page_title,
                "page_path": page_path,
                "essay": True,
                "points": essay_points(html_to_text(sol_plain)),
            }
            continue

        block_end = div_block_end(source, m.start())
        block = source[m.start():block_end]
        stem = source[last_heading_end:m.start()]

        qid = get_attr(tag, "id") or ""
        qid = re.sub(r"^quiz-", "", qid)
        if not qid:
            continue

        options = []
        for opt in re.findall(
            r"""(?is)<label\b[^>]*class=["']?choice-option[^>]*>(.*?)</label>""", block
        ):
            label_m = re.search(r"""(?is)<span\b[^>]*class=["']?choice-label[^>]*>(.*?)</span>""", opt)
            label = strip_tags(label_m.group(1)) if label_m else ""
            # 选项内容可能嵌套大量 span（如 KaTeX 公式），需按配对取完整内容
            text_open = re.search(
                r"""(?is)<span\b[^>]*class=["']?choice-text[^>]*>""", opt
            )
            inner = ""
            if text_open:
                text_end = tag_block_end(opt, text_open.start(), "span")
                inner = opt[text_open.end():text_end]
                inner = re.sub(r"(?is)</span\s*>\s*$", "", inner)
            # 选项图片可能不在 choice-text 内，此时退回整个 label 内容
            if ("<img" in opt or "<svg" in opt) and not re.search(r"(?is)<(img|svg)\b", inner):
                inner = re.sub(r"(?is)<input\b[^>]*>", "", opt)
                inner = re.sub(
                    r"""(?is)<span\b[^>]*class=["']?choice-label[^>]*>.*?</span>""",
                    "",
                    inner,
                )
                inner = re.sub(
                    r"""(?is)<span\b[^>]*class=["']?choice-text[^>]*>(.*?)</span>""",
                    r"\1",
                    inner,
                )
            text_inner = demote_katex(inner, rich=False)
            text = html_to_md(text_inner) if inner else ""
            text = re.sub(r"\s*\n+\s*", " ", text).strip()
            plain = html_to_text(text_inner) if inner else ""
            plain = re.sub(r"\s*\n+\s*", " ", plain).strip()
            rich = sanitize_explanation(inner) if inner else ""
            if label or text or rich:
                options.append({"label": label, "text": text, "plain": plain, "html": rich})

        explanation = ""
        explanation_text = ""
        explanation_html = ""
        exp_open = re.search(r"(?is)<div\b[^>]*\bclass=[\"']?explanation\b[^>]*>", block)
        if exp_open:
            exp_end = div_block_end(block, exp_open.start())
            exp_html = block[exp_open.end():exp_end - len("</div>")]
            exp_plain = demote_katex(exp_html, rich=False)
            explanation = html_to_md(exp_plain)
            explanation_text = html_to_text(exp_plain)
            explanation_html = sanitize_explanation(exp_html)

        tags = parse_tags(get_attr(tag, "data-tags"))
        page_url = absolute_url(get_attr(tag, "data-page-url") or "")
        page_title = get_attr(tag, "data-page-title") or ""
        if not tags and "/exercise/" in page_path and page_title:
            tags = [page_title]

        kp_links = parse_kp_links(block)

        answer = (get_attr(tag, "data-answer") or "").strip().upper()
        multiple = (get_attr(tag, "data-multiple") or "").lower() == "true"

        stem_plain = demote_katex(stem, rich=False)
        questions[qid] = {
            "id": qid,
            "num": current_h5,
            "anchor": current_h5_id,
            "section": current_h3,
            "subject": guess_subject(page_path, current_h4, current_h3, tags),
            "stem": html_to_md(stem_plain),
            "stem_text": html_to_text(stem_plain),
            "stem_html": sanitize_explanation(stem),
            "options": options,
            "answer": answer,
            "tags": tags,
            "kp_links": kp_links,
            "multiple": multiple or len(answer) > 1,
            "explanation": explanation,
            "explanation_text": explanation_text,
            "explanation_html": explanation_html,
            "page_url": page_url or (SITE + page_path),
            "page_title": page_title,
            "page_path": page_path,
        }

    return questions


# --------------------------------------------------------------------------
# 分析
# --------------------------------------------------------------------------

def answer_set(value) -> set[str]:
    if value is None:
        return set()
    if isinstance(value, (list, tuple)):
        chars = "".join(str(v) for v in value)
    else:
        chars = str(value)
    return {c for c in chars.upper() if c.isalpha()}


def classify(selected: set[str], expected: set[str], multiple: bool) -> tuple[str, bool]:
    if not selected:
        return "未作答", True
    wrong = selected != expected
    if not wrong:
        return "正确", False
    if multiple or len(expected) > 1:
        if selected - expected:
            return "多选错选", True
        return "多选漏选", True
    return "单选错误", True


def question_link(q: dict) -> str:
    anchor = f"#{q['anchor']}" if q.get("anchor") else ""
    return f"{q['page_url']}{anchor}"


def build_groups(wrong_items: list[dict], unanswered_items: list[dict]) -> list[dict]:
    grouped: dict[str, dict[str, list[dict]]] = {}
    for item in wrong_items + unanswered_items:
        question = item["question"]
        primary = (question.get("tags") or ["未标注知识点"])[0]
        grouped.setdefault(question["subject"], {}).setdefault(primary, []).append(item)

    subjects = []
    for subject in sorted(grouped, key=subject_sort_key):
        knowledges = []
        subject_wrong = subject_unanswered = 0
        for kp in sorted(grouped[subject], key=lambda k: (-len(grouped[subject][k]), k)):
            cards = []
            link = ""
            for item in sorted(grouped[subject][kp], key=question_num_key):
                question = item["question"]
                if item["kind"] == "未作答":
                    subject_unanswered += 1
                else:
                    subject_wrong += 1
                if not link:
                    link = question["kp_links"].get(kp) or next(
                        iter(question["kp_links"].values()), ""
                    )
                cards.append({
                    "id": question["id"],
                    "num": question["num"],
                    "kind": item["kind"],
                    "selected": item["selected"],
                    "expected": item["expected"],
                    "stem": question.get("stem_text") or question.get("stem") or "",
                    "stem_html": question.get("stem_html") or "",
                    "options": [
                        {
                            "label": opt["label"],
                            "text": opt.get("plain") or opt["text"],
                            "html": opt.get("html") or "",
                        }
                        for opt in question["options"]
                    ],
                    "tags": question["tags"][1:],
                    "page_title": question["page_title"] or question["page_path"],
                    "page_path": question["page_path"],
                    "question_url": question_link(question),
                    "explanation": question.get("explanation_text") or "",
                    "explanation_html": question.get("explanation_html") or "",
                    "kp_url": link,
                })
            knowledges.append({"name": kp, "link": link, "cards": cards})
        subjects.append({
            "subject": subject,
            "wrong": subject_wrong,
            "unanswered": subject_unanswered,
            "knowledges": knowledges,
        })
    return subjects


def build_report(records: list[dict], stats_meta: dict, refresh: bool = False) -> dict:
    by_page: dict[str, list[dict]] = {}
    for record in records:
        path = normalize_path(record.get("pageUrl") or "")
        if path:
            by_page.setdefault(path, []).append(record)

    warnings: list[str] = []
    page_questions: dict[str, dict] = {}
    cached_count = fetched_count = 0

    def load(path: str):
        try:
            return path, load_page(path, refresh=refresh)
        except Exception as exc:  # noqa: BLE001
            return path, exc

    with ThreadPoolExecutor(max_workers=6) as pool:
        for path, result in pool.map(load, list(by_page)):
            if isinstance(result, Exception):
                warnings.append(f"页面抓取失败：{path}（{result}）")
                page_questions[path] = {}
            else:
                questions, from_cache = result
                page_questions[path] = questions
                if from_cache:
                    cached_count += 1
                else:
                    fetched_count += 1
                if not questions:
                    warnings.append(f"页面中未找到选择题：{path}")

    items: list[dict] = []
    unmatched: list[dict] = []

    for path, page_records in by_page.items():
        questions = page_questions.get(path, {})
        by_num = {}
        for q in questions.values():
            if q["num"]:
                by_num.setdefault(q["num"], q)

        for record in page_records:
            selected = answer_set(record.get("selected"))
            q = questions.get(record.get("id") or "")
            if q is None:
                q = by_num.get(str(record.get("quizNumber") or "").strip())
            if q is None:
                unmatched.append(record)
                continue

            expected = answer_set(q["answer"] or record.get("answer"))
            kind, is_wrong = classify(selected, expected, bool(q["multiple"]))
            items.append({
                "question": q,
                "selected": sorted(selected),
                "expected": sorted(expected),
                "kind": kind,
                "wrong": is_wrong,
                "page_title": q["page_title"] or record.get("pageTitle") or path,
            })

    # 统计
    subject_stats: dict[str, dict] = {}
    paper_stats: dict[str, dict] = {}
    for item in items:
        question = item["question"]
        subject = question["subject"]
        s = subject_stats.setdefault(
            subject, {"subject": subject, "total": 0, "correct": 0, "wrong": 0, "unanswered": 0}
        )
        s["total"] += 1
        path = question["page_path"]
        p = paper_stats.setdefault(path, {
            "path": path,
            "title": question.get("page_title") or path,
            "total": 0,
            "correct": 0,
            "wrong": 0,
            "unanswered": 0,
        })
        p["total"] += 1
        for target in (s, p):
            if item["kind"] == "未作答":
                target["unanswered"] += 1
            elif item["wrong"]:
                target["wrong"] += 1
            else:
                target["correct"] += 1

    papers = []
    for path in sorted(paper_stats, reverse=True):
        p = paper_stats[path]
        answered = p["total"] - p["unanswered"]
        p["accuracy"] = round(p["correct"] / answered * 100, 1) if answered else 0.0
        papers.append(p)

    type_stats: dict[str, int] = {}
    for item in items:
        if item["wrong"]:
            type_stats[item["kind"]] = type_stats.get(item["kind"], 0) + 1

    kp_stats: dict[str, dict] = {}
    for item in items:
        if not item["wrong"]:
            continue
        q = item["question"]
        for tag in (q["tags"] or ["未标注知识点"]):
            entry = kp_stats.setdefault(tag, {
                "name": tag,
                "subject": q["subject"],
                "count": 0,
                "link": q["kp_links"].get(tag, ""),
                "nums": [],
            })
            entry["count"] += 1
            if q["num"]:
                entry["nums"].append(q["num"])

    total = len(items)
    wrong_items = [it for it in items if it["wrong"] and it["kind"] != "未作答"]
    unanswered_items = [it for it in items if it["kind"] == "未作答"]
    correct = total - len(wrong_items) - len(unanswered_items)
    answered = total - len(unanswered_items)
    accuracy = (correct / answered * 100) if answered else 0.0

    stats = {
        "total": total,
        "answered": answered,
        "correct": correct,
        "wrong": len(wrong_items),
        "unanswered": len(unanswered_items),
        "accuracy": round(accuracy, 1),
        "pages": sum(1 for qs in page_questions.values() if qs),
        "papers": papers,
        "subjects": sorted(
            subject_stats.values(),
            key=lambda x: (SUBJECT_ORDER.index(x["subject"]) if x["subject"] in SUBJECT_ORDER else 99, x["subject"]),
        ),
        "types": sorted(
            type_stats.items(),
            key=lambda kv: (TYPE_ORDER.index(kv[0]) if kv[0] in TYPE_ORDER else 99, kv[0]),
        ),
        "knowledges": sorted(kp_stats.values(), key=lambda x: (-x["count"], x["name"])),
        "warnings": warnings,
        "unmatched": len(unmatched),
        "cached_pages": cached_count,
        "fetched_pages": fetched_count,
    }

    return {
        "stats": stats,
        "groups": build_groups(wrong_items, unanswered_items),
        "generated_at": datetime.now().strftime("%Y-%m-%d %H:%M"),
    }


def question_payload(question: dict, stats: dict | None = None) -> dict:
    """转成前端「重新做题」需要的题目结构。"""
    return {
        "id": question["id"],
        "num": question["num"],
        "subject": question["subject"],
        "page_path": question["page_path"],
        "stem": question.get("stem_text") or question.get("stem") or "",
        "stem_html": question.get("stem_html") or "",
        "options": [
            {
                "label": opt["label"],
                "text": opt.get("plain") or opt["text"],
                "html": opt.get("html") or "",
            }
            for opt in question["options"]
        ],
        "answer": sorted(answer_set(question["answer"])),
        "multiple": bool(question["multiple"]),
        "essay": bool(question.get("essay")),
        "points": question.get("points") or 0,
        "draft": essay_draft(question["id"]) if question.get("essay") else "",
        "tags": question["tags"][1:],
        "explanation": question.get("explanation_text") or "",
        "explanation_html": question.get("explanation_html") or "",
        "question_url": question_link(question),
        "stats": stats or {},
    }


def question_sort_key(question: dict):
    num = str(question.get("num") or "")
    return (
        SUBJECT_ORDER.index(question["subject"]) if question["subject"] in SUBJECT_ORDER else 99,
        (0, int(num)) if num.isdigit() else (1, num),
    )


# --------------------------------------------------------------------------
# Markdown
# --------------------------------------------------------------------------

def subject_sort_key(name: str):
    return (SUBJECT_ORDER.index(name) if name in SUBJECT_ORDER else 99, name)


def question_num_key(item: dict):
    num = str(item["question"].get("num") or "")
    return (0, int(num)) if num.isdigit() else (1, num)


def render_markdown(*, items, wrong_items, unanswered_items, stats, unmatched, meta) -> str:
    lines: list[str] = []
    now = datetime.now()
    scope = meta.get("scope_label") or "全部已作答页面"

    lines += [
        "# 408 错题知识点分析报告",
        "",
        f"> 数据来源：csgraduates.com 本机作答记录（`answerBoardChoices`）  ",
        f"> 生成时间：{now.strftime('%Y-%m-%d %H:%M')}  ",
        f"> 覆盖范围：{scope}（{stats['pages']} 个页面）  ",
        "> 判定口径：与页面标准答案比对；未作答题单独统计。",
        "",
        "## 一、总览",
        "",
        f"- 参与统计题目：**{stats['total']}** 道",
        f"- 答对：**{stats['correct']}** 道",
        f"- 答错：**{stats['wrong']}** 道",
        f"- 未作答：**{stats['unanswered']}** 道",
        f"- 正确率：**{stats['accuracy']}%**（不含未作答）",
        "",
        "### 1.1 按科目统计",
        "",
        "| 科目 | 作答 | 答对 | 答错 | 未作答 | 正确率 |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for s in stats["subjects"]:
        answered = s["total"] - s["unanswered"]
        acc = (s["correct"] / answered * 100) if answered else 0
        lines.append(
            f"| {s['subject']} | {answered} | {s['correct']} | {s['wrong']} | "
            f"{s['unanswered']} | {acc:.0f}% |"
        )

    lines += [
        "",
        "### 1.2 按错误类型统计",
        "",
        "| 错误类型 | 数量 | 说明 |",
        "|---|---:|---|",
    ]
    type_notes = {
        "单选错误": "单选题所选选项与标准答案不一致",
        "多选漏选": "多选题漏选，未选错项但有缺漏",
        "多选错选": "多选题包含错误选项",
        "未作答": "作答记录存在但没有选择任何选项",
    }
    total_wrong = stats["wrong"] + stats["unanswered"]
    for kind, count in stats["types"]:
        ratio = f"{count / total_wrong * 100:.0f}%" if total_wrong else "-"
        lines.append(f"| {kind} | {count}（{ratio}） | {type_notes.get(kind, '')} |")

    lines += ["", "### 1.3 薄弱知识点", ""]
    top_kps = [k for k in stats["knowledges"] if k["name"] != "未标注知识点"][:10]
    if top_kps:
        lines += [
            "| 排名 | 知识点 | 科目 | 错题数 | 讲解 |",
            "|---:|---|---|---:|---|",
        ]
        for idx, kp in enumerate(top_kps, 1):
            link = f"[讲解]({kp['link']})" if kp["link"] else "-"
            lines.append(f"| {idx} | {kp['name']} | {kp['subject']} | {kp['count']} | {link} |")
    else:
        lines.append("暂无带知识点标签的错题。")

    lines += ["", "## 二、错题明细（按科目 / 知识点分类）", ""]
    if not wrong_items and not unanswered_items:
        lines += ["没有需要整理的错题。", ""]
    else:
        grouped: dict[str, dict[str, list[dict]]] = {}
        for item in wrong_items + unanswered_items:
            q = item["question"]
            primary = (q["tags"] or ["未标注知识点"])[0]
            grouped.setdefault(q["subject"], {}).setdefault(primary, []).append(item)

        for subject in sorted(grouped, key=subject_sort_key):
            subject_items = [it for group in grouped[subject].values() for it in group]
            s_wrong = sum(1 for it in subject_items if it["kind"] != "未作答")
            s_unanswered = len(subject_items) - s_wrong
            lines += [
                f"### {subject}",
                "",
                f"共 **{len(subject_items)}** 道问题（答错 {s_wrong} 道，未作答 {s_unanswered} 道）。",
                "",
            ]
            kp_groups = grouped[subject]
            for kp in sorted(kp_groups, key=lambda k: (-len(kp_groups[k]), k)):
                its = kp_groups[kp]
                links = set()
                for it in its:
                    link = it["question"]["kp_links"].get(kp)
                    if link:
                        links.add(link)
                header = f"#### {kp}"
                lines += [header, ""]
                info = f"> 涉及错题 **{len(its)}** 道"
                if links:
                    info += f" · [知识点讲解]({sorted(links)[0]})"
                lines += [info, ""]

                for item in sorted(its, key=question_num_key):
                    q = item["question"]
                    num = q["num"] or "?"
                    lines.append(f"##### 第 {num} 题 · {item['kind']}")
                    lines.append("")
                    mine = "、".join(item["selected"]) or "（未选择）"
                    answer_text = "、".join(item["expected"]) or q["answer"] or "（缺失）"
                    lines.append(f"- **你的答案**：{mine}")
                    lines.append(f"- **正确答案**：{answer_text}")
                    extra = [t for t in q["tags"] if t != kp]
                    if extra:
                        lines.append(f"- **关联知识点**：{'、'.join(extra)}")
                    lines.append(
                        f"- **原题出处**：[{q['page_title'] or q['page_path']} · 第 {num} 题]({question_link(q)})"
                    )
                    lines.append("")

                    if q["stem"]:
                        lines += ["**题干**", "", q["stem"], ""]
                    if q["options"]:
                        lines += ["**选项**", ""]
                        image_only = all(not opt["text"] for opt in q["options"])
                        if image_only:
                            lines += ["- （本题选项为图片，请点击原题链接查看）"]
                        else:
                            for opt in q["options"]:
                                label = opt["label"] or ""
                                text = opt["text"] or "（图片选项）"
                                lines.append(f"- {label}{(' ' + text) if text else ''}".rstrip())
                        lines.append("")
                    if q["explanation"]:
                        lines += ["**解析**", "", q["explanation"], ""]
                    else:
                        lines += ["**解析**：该页面未提供文字解析，可点击原题链接查看。", ""]

    lines += ["## 三、知识点清单（速查）", ""]
    if stats["knowledges"]:
        for subject in sorted({k["subject"] for k in stats["knowledges"]}, key=subject_sort_key):
            kps = [k for k in stats["knowledges"] if k["subject"] == subject]
            lines += [f"### {subject}", ""]
            for kp in kps:
                nums = "、".join(f"第 {n} 题" for n in kp["nums"][:8])
                suffix = f"（{nums}）" if nums else ""
                link = f" · [讲解]({kp['link']})" if kp["link"] else ""
                lines.append(f"- **{kp['name']}** — 错 {kp['count']} 道{suffix}{link}")
            lines.append("")
    else:
        lines += ["暂无知识点数据。", ""]

    lines += ["## 四、复习建议", ""]
    suggestions: list[str] = []
    if top_kps:
        names = "、".join(f"「{k['name']}」" for k in top_kps[:3])
        suggestions.append(f"优先复习高频错题知识点：{names}。")
    weak_subjects = sorted(
        [s for s in stats["subjects"] if s["total"] - s["unanswered"] > 0],
        key=lambda s: (s["correct"] / (s["total"] - s["unanswered"])) if s["total"] - s["unanswered"] else 1,
    )
    if weak_subjects:
        weakest = weak_subjects[0]
        answered = weakest["total"] - weakest["unanswered"]
        if answered and weakest["correct"] < answered:
            suggestions.append(
                f"正确率最低的科目是「{weakest['subject']}」"
                f"（{weakest['correct']}/{answered}，{weakest['correct'] / answered * 100:.0f}%），"
                "建议先回顾该科目的错题解析再重做。"
            )
    if stats["unanswered"]:
        suggestions.append(f"还有 {stats['unanswered']} 道题未作答，建议补做后再统计一次。")
    if stats["types"]:
        main_type = max(stats["types"], key=lambda kv: kv[1])
        tips = {
            "单选错误": "单选题错得最多，注意对易混概念的辨析（如存储层次、协议层次、调度算法）。",
            "多选漏选": "多选题漏选较多，建议按「逐项判断 + 写出每个选项对/错原因」的方式训练。",
            "多选错选": "多选题出现错选，说明存在概念性误判，建议回看对应知识点讲解。",
            "未作答": "存在未作答题，建议先完成整套试卷再分析。",
        }
        if main_type[0] in tips:
            suggestions.append(tips[main_type[0]])
    if suggestions:
        for tip in suggestions:
            lines.append(f"- {tip}")
    else:
        lines.append("- 当前没有明显薄弱项，保持节奏继续刷题。")

    if unmatched:
        lines += ["", "## 附：未能匹配的作答记录", ""]
        lines.append(f"共 **{len(unmatched)}** 条，可能是题目 ID 变更或页面结构调整导致。")
        lines.append("")
        for record in unmatched[:50]:
            path = normalize_path(record.get("pageUrl") or "")
            num = record.get("quizNumber") or "?"
            selected = "、".join(sorted(answer_set(record.get("selected")))) or "（未选择）"
            lines.append(f"- {record.get('pageTitle') or path} · 第 {num} 题 · 你的答案：{selected}")
        if len(unmatched) > 50:
            lines.append(f"- …… 其余 {len(unmatched) - 50} 条略")
        lines.append("")

    lines.append("")
    return "\n".join(lines)


# --------------------------------------------------------------------------
# 本机浏览器读取（Safari）
# --------------------------------------------------------------------------

SAFARI_READ_SCRIPT = r'''
tell application "Safari"
    repeat with w in windows
        repeat with t in tabs of w
            set u to URL of t
            if u contains "csgraduates.com" then
                return (do JavaScript "localStorage.getItem('answerBoardChoices')||''" in t)
            end if
        end repeat
    end repeat
end tell
return "__NO_TAB__"
'''


class LocalReadError(Exception):
    def __init__(self, code: str, message: str, steps: list[str] | None = None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.steps = steps or []


def _safari_probe() -> str:
    try:
        proc = subprocess.run(
            ["osascript", "-e", SAFARI_READ_SCRIPT],
            capture_output=True,
            text=True,
            timeout=25,
        )
    except FileNotFoundError:
        raise LocalReadError("no_osascript", "系统缺少 osascript，无法读取 Safari。")
    except subprocess.TimeoutExpired:
        raise LocalReadError("timeout", "读取 Safari 超时，请确认 Safari 没有卡住。")

    if proc.returncode == 0:
        return proc.stdout.strip()

    err = (proc.stderr or "").strip()
    low = err.lower()
    if "allow javascript from apple events" in low:
        raise LocalReadError(
            "js_disabled",
            "Safari 还没有允许「Apple 事件中的 JavaScript」。",
            [
                "打开 Safari 菜单栏的「设置…」（⌘ ,）",
                "进入「高级」，勾选「显示网页开发者功能」",
                "菜单栏出现「开发」后，点开并勾选「允许 Apple 事件中的 JavaScript」",
                "回到本页，重新点击「自动读取」",
            ],
        )
    if "not authorized" in low or "-1743" in err or "未获授权" in err:
        raise LocalReadError(
            "automation_denied",
            "macOS 拒绝了对 Safari 的自动化控制。",
            [
                "打开「系统设置 → 隐私与安全性 → 自动化」",
                "找到运行本应用的终端（或 Trae），勾选 Safari",
                "回到本页，重新点击「自动读取」",
            ],
        )
    raise LocalReadError("safari_error", f"读取 Safari 失败：{err[:300]}")


def read_safari_choices(url: str) -> dict:
    path = normalize_path(url)
    target = SITE + path
    value = _safari_probe()

    if value == "__NO_TAB__":
        subprocess.run(["open", "-a", "Safari", target], check=False)
        for _ in range(12):
            time.sleep(1)
            value = _safari_probe()
            if value != "__NO_TAB__":
                break

    if value == "__NO_TAB__":
        raise LocalReadError("no_tab", "没有找到 csgraduates 页面，Safari 可能没有打开成功。")
    if not value:
        raise LocalReadError("no_records", "这个站点在本机还没有作答记录。")

    try:
        choices = json.loads(value)
    except json.JSONDecodeError:
        raise LocalReadError("bad_data", "本地作答数据解析失败。")
    if not isinstance(choices, dict):
        raise LocalReadError("bad_data", "本地作答数据格式异常。")

    filtered = {
        key: item for key, item in choices.items()
        if isinstance(item, dict) and normalize_path(item.get("pageUrl") or "") == path
    }
    if not filtered:
        raise LocalReadError(
            "no_records",
            "这个页面还没有作答记录，请先在 Safari 中完成题目再读取。",
        )
    return {
        "records": filtered,
        "browser": "Safari",
        "page_url": target,
        "page_path": path,
    }


# --------------------------------------------------------------------------
# HTTP 服务
# --------------------------------------------------------------------------

class Handler(BaseHTTPRequestHandler):
    server_version = "QuizReport/1.0"

    def log_message(self, fmt, *args):  # noqa: A003
        sys.stderr.write("%s - %s\n" % (self.address_string(), fmt % args))

    def _json(self, payload: dict, status: int = 200):
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _file(self, path: Path, content_type: str):
        if not path.exists():
            self.send_error(404)
            return
        body = path.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):  # noqa: N802
        route = urlsplit(self.path).path
        if route in ("/", "/index.html"):
            self._file(WEB_INDEX, "text/html; charset=utf-8")
        elif route == "/api/health":
            self._json({"ok": True})
        elif route == "/api/last-report":
            self._json(report_response(get_last_report()))
        elif route == "/api/report/latest":
            page = (parse_qs(urlsplit(self.path).query).get("paper") or [""])[0]
            self._json(report_response(
                get_latest_report_for_page(page) if page else get_last_report()
            ))
        elif route == "/api/report/global":
            self._json(report_response(global_report()))
        elif route == "/api/pages":
            self._json({"pages": list_cached_pages()})
        elif route == "/api/kp":
            self._json({"items": list_kps()})
        elif route == "/api/essays":
            page = (parse_qs(urlsplit(self.path).query).get("page") or [""])[0]
            self._json(list_essays(page))
        elif route == "/api/ai/settings":
            cfg = ai_config()
            self._json({
                "base_url": cfg["base_url"],
                "model": cfg["model"],
                "has_key": bool(cfg["api_key"]),
                "key_masked": mask_key(cfg["api_key"]),
            })
        elif route == "/api/db/overview":
            self._json(db_overview())
        elif route == "/api/db/rows":
            table = (parse_qs(urlsplit(self.path).query).get("table") or [""])[0]
            try:
                self._json({"table": table, "rows": db_rows(table)})
            except Exception as exc:  # noqa: BLE001
                self._json({"error": str(exc)}, 400)
        elif route == "/api/db/export":
            body = json.dumps(export_db(), ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header(
                "Content-Disposition", 'attachment; filename="408backup.json"'
            )
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif route == "/api/export/bundle":
            self._json(build_bundle())
        else:
            self.send_error(404)

    def _read_json_body(self) -> dict:
        length = int(self.headers.get("Content-Length") or 0)
        if length <= 0 or length > 8 * 1024 * 1024:
            raise ValueError("请求数据为空或过大")
        return json.loads(self.rfile.read(length).decode("utf-8"))

    def _handle_local_read(self):
        try:
            payload = self._read_json_body()
            url = str(payload.get("url") or "").strip()
            if urlsplit(url).hostname not in ALLOWED_HOSTS:
                raise LocalReadError("bad_url", "请粘贴 csgraduates.com 的题目页链接。")
            self._json(read_safari_choices(url))
        except LocalReadError as exc:
            self._json({"error": exc.message, "code": exc.code, "steps": exc.steps}, 400)
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def do_POST(self):  # noqa: N802
        route = urlsplit(self.path).path
        if route == "/api/local/read":
            self._handle_local_read()
        elif route == "/api/report":
            self._handle_report()
        elif route == "/api/questions":
            self._handle_questions()
        elif route == "/api/attempt":
            self._handle_attempt()
        elif route == "/api/attempts/batch":
            self._handle_attempts_batch()
        elif route == "/api/essays/drafts":
            self._handle_essay_drafts()
        elif route == "/api/essays/grade":
            self._handle_essay_grade()
        elif route == "/api/ai/settings":
            self._handle_ai_settings()
        elif route == "/api/kp/save":
            self._handle_kp_save()
        elif route == "/api/kp/delete":
            self._handle_kp_delete()
        elif route == "/api/db/delete":
            self._handle_db_delete()
        elif route == "/api/db/clear":
            self._handle_db_clear()
        elif route == "/api/db/import":
            self._handle_db_import()
        elif route == "/api/export/static":
            self._handle_static_export()
        else:
            self.send_error(404)

    def _handle_report(self):
        try:
            payload = self._read_json_body()
            records_obj = payload.get("records") or {}
            if not isinstance(records_obj, dict):
                raise ValueError("records 必须是对象")
            records = [r for r in records_obj.values() if isinstance(r, dict)]
            if not records:
                raise ValueError("没有可分析的作答记录")

            selected_paths = payload.get("pages")
            if selected_paths:
                allowed = set(selected_paths)
                records = [
                    r for r in records
                    if normalize_path(r.get("pageUrl") or "") in allowed
                ]
            if not records:
                raise ValueError("所选页面中没有作答记录")

            titles = []
            for r in records:
                title = (r.get("pageTitle") or "").strip()
                if title and title not in titles:
                    titles.append(title)
            if len(titles) == 1:
                scope = titles[0]
            elif len(titles) <= 3:
                scope = "、".join(titles)
            else:
                scope = f"{'、'.join(titles[:3])} 等 {len(titles)} 个页面"

            result = build_report(
                records,
                {"scope_label": scope},
                refresh=bool(payload.get("refresh")),
            )
            paths = sorted({
                normalize_path(r.get("pageUrl") or "") for r in records
            } - {""})
            save_report(result, scope, paths)
            result["pages"] = paths
            result = enrich_report(result)
            result["attempt_stats"] = attempt_stats()
            self._json(result)
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_questions(self):
        try:
            payload = self._read_json_body()
            pages = payload.get("pages") or []
            refresh = bool(payload.get("refresh"))
            include_essay = bool(payload.get("include_essay"))
            mode = str(payload.get("filter") or "all")
            if not pages:
                pages = [page["path"] for page in list_cached_pages()]
            if not pages:
                raise ValueError("本地题库为空，请先导入一次作答记录。")

            stats_map = attempt_stats()
            questions = []
            warnings = []
            for path in pages:
                try:
                    page_questions, _ = load_page(path, refresh=refresh)
                except Exception as exc:  # noqa: BLE001
                    warnings.append(f"{path}：{exc}")
                    continue
                questions.extend(
                    question_payload(q, stats_map.get(q["id"]))
                    for q in page_questions.values()
                    if include_essay or not q.get("essay")
                )

            if mode == "wrong1":
                questions = [q for q in questions
                             if q.get("essay") or q["stats"].get("wrong") == 1]
            elif mode == "wrong2":
                questions = [q for q in questions
                             if q.get("essay") or q["stats"].get("wrong", 0) >= 2]
            elif mode == "never":
                questions = [q for q in questions
                             if q.get("essay") or not q["stats"].get("wrong")]

            questions.sort(key=question_sort_key)
            if not questions:
                raise ValueError("当前筛选条件下没有题目。")
            self._json({
                "questions": questions,
                "warnings": warnings,
                "stats": stats_map,
            })
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_attempt(self):
        try:
            payload = self._read_json_body()
            question_id = str(payload.get("id") or "").strip()
            if not question_id:
                raise ValueError("缺少题目 id")
            save_attempt(
                question_id,
                str(payload.get("page_path") or ""),
                str(payload.get("subject") or ""),
                str(payload.get("num") or ""),
                [str(x) for x in (payload.get("selected") or [])],
                [str(x) for x in (payload.get("answer") or [])],
                bool(payload.get("correct")),
            )
            self._json({"ok": True, "stats": {question_id: question_stats(question_id)}})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_attempts_batch(self):
        try:
            payload = self._read_json_body()
            items = payload.get("items") or []
            saved = 0
            for item in items:
                if not isinstance(item, dict) or not item.get("id"):
                    continue
                save_attempt(
                    str(item["id"]),
                    str(item.get("page_path") or ""),
                    str(item.get("subject") or ""),
                    str(item.get("num") or ""),
                    [str(x) for x in (item.get("selected") or [])],
                    [str(x) for x in (item.get("answer") or [])],
                    bool(item.get("correct")),
                )
                saved += 1
            report = payload.get("report") or {}
            report_saved = False
            if isinstance(report, dict) and isinstance(report.get("stats"), dict):
                report_pages = [str(path) for path in (report.get("pages") or [])]
                save_report(
                    {
                        "stats": report["stats"],
                        "groups": practice_groups(report_pages, items),
                        "generated_at": now_text(),
                    },
                    str(report.get("scope") or "重做练习"),
                    report_pages,
                )
                report_saved = True
            self._json({
                "ok": True,
                "saved": saved,
                "stats": attempt_stats(),
                "report_saved": report_saved,
            })
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_essay_drafts(self):
        try:
            payload = self._read_json_body()
            items = payload.get("items") or []
            saved = 0
            for item in items:
                if not isinstance(item, dict):
                    continue
                question_id = str(item.get("id") or "").strip()
                if not question_id:
                    continue
                save_essay_draft(question_id, str(item.get("answer") or ""))
                saved += 1
            self._json({"ok": True, "saved": saved})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_essay_grade(self):
        try:
            payload = self._read_json_body()
            question_id = str(payload.get("id") or "").strip()
            answer = str(payload.get("answer") or "")
            if not question_id:
                raise ValueError("缺少题目 id")
            question = essay_question(question_id)
            if not question:
                raise ValueError("找不到这道大题，请先更新题库。")
            try:
                total = float(payload.get("total") or 0)
            except (TypeError, ValueError):
                total = 0.0
            result = ai_grade(question, answer, total or None)
            saved = save_essay_answer(
                question_id,
                question.get("page_path") or "",
                str(question.get("num") or ""),
                answer.strip(),
                result["score"],
                result["total"],
                result["comment"],
                result["model"],
            )
            self._json({
                "result": saved,
                "history": essay_history(question_id, 5),
            })
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_ai_settings(self):
        try:
            payload = self._read_json_body()
            base_url = str(payload.get("base_url") or "").strip()
            model = str(payload.get("model") or "").strip()
            api_key = str(payload.get("api_key") or "").strip()
            if base_url:
                if not base_url.startswith(("http://", "https://")):
                    raise ValueError("Base URL 需要以 http:// 或 https:// 开头")
                set_setting("ai_base_url", base_url)
            if model:
                set_setting("ai_model", model)
            if api_key:
                set_setting("ai_api_key", api_key)
            cfg = ai_config()
            self._json({
                "ok": True,
                "base_url": cfg["base_url"],
                "model": cfg["model"],
                "has_key": bool(cfg["api_key"]),
                "key_masked": mask_key(cfg["api_key"]),
            })
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_kp_save(self):
        try:
            payload = self._read_json_body()
            name = str(payload.get("name") or "").strip()
            if not name:
                raise ValueError("缺少知识点名称")
            subject = str(payload.get("subject") or "").strip()
            paper_path = str(payload.get("paper_path") or "").strip()
            paper_title = str(payload.get("paper_title") or "").strip()
            url = absolute_url(str(payload.get("url") or "").strip())
            if url and urlsplit(url).hostname not in ALLOWED_HOSTS:
                raise ValueError("仅支持保存 csgraduates 的知识点页面")
            content = ""
            content_html = ""
            if url:
                try:
                    page_html = fetch_page(url, use_cache=False)
                    content = extract_main_text(page_html)
                    content_html = sanitize_article(page_html)
                except Exception:  # noqa: BLE001
                    content = ""
                    content_html = ""
            self._json({"kp": save_kp(
                name, subject, url, content, content_html, paper_path, paper_title
            )})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_kp_delete(self):
        try:
            payload = self._read_json_body()
            kp_id = int(payload.get("id") or 0)
            if not kp_id:
                raise ValueError("缺少收藏 id")
            delete_kp(kp_id)
            self._json({"ok": True})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_db_delete(self):
        try:
            payload = self._read_json_body()
            table = str(payload.get("table") or "")
            key = str(payload.get("id") or "")
            if not key:
                raise ValueError("缺少要删除的记录 id")
            self._json({"deleted": db_delete(table, key)})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_db_clear(self):
        try:
            payload = self._read_json_body()
            table = str(payload.get("table") or "")
            self._json({"deleted": db_clear(table)})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_db_import(self):
        try:
            payload = self._read_json_body()
            self._json({"imported": import_db(payload)})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 400)

    def _handle_static_export(self):
        try:
            self._json({"static": export_static()})
        except Exception as exc:  # noqa: BLE001
            self._json({"error": str(exc)}, 500)


def main():
    parser = argparse.ArgumentParser(description="408 错题知识点分析本地应用")
    parser.add_argument("--port", type=int, default=8765, help="本地端口，默认 8765")
    parser.add_argument("--no-open", action="store_true", help="启动后不自动打开浏览器")
    args = parser.parse_args()

    if not WEB_INDEX.exists():
        sys.exit(f"缺少界面文件：{WEB_INDEX}")

    init_db()

    try:
        server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    except OSError as exc:
        sys.exit(f"端口 {args.port} 启动失败：{exc}\n可尝试：python3 app.py --port 8766")

    url = f"http://127.0.0.1:{args.port}/"
    print(f"408 错题分析已启动：{url}")
    print("在 csgraduates 页面点击书签即可导入本机作答记录，Ctrl+C 退出。")
    if not args.no_open:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n已退出。")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
