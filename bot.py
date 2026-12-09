import argparse
import html
import json
import logging
import os
import re
import sys
import time
import unicodedata
from dataclasses import dataclass
from datetime import date
from pathlib import Path
from typing import Callable
from urllib.parse import parse_qsl, urlencode, urljoin, urlparse, urlunparse

import requests
from bs4 import BeautifulSoup

STATE_FILE = Path(__file__).resolve().parent / "state.json"
HTTP_TIMEOUT = (10, 20)
MAX_STATE_ITEMS = 1000
MIN_TITLE_DEDUP_LEN = 18

USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

TR_MONTHS = {
    "jan": ("Ocak", 1),
    "oca": ("Ocak", 1),
    "ocak": ("Ocak", 1),
    "feb": ("Şubat", 2),
    "şub": ("Şubat", 2),
    "sub": ("Şubat", 2),
    "şubat": ("Şubat", 2),
    "subat": ("Şubat", 2),
    "mar": ("Mart", 3),
    "mart": ("Mart", 3),
    "apr": ("Nisan", 4),
    "nis": ("Nisan", 4),
    "nisan": ("Nisan", 4),
    "may": ("Mayıs", 5),
    "mayıs": ("Mayıs", 5),
    "mayis": ("Mayıs", 5),
    "jun": ("Haziran", 6),
    "haz": ("Haziran", 6),
    "haziran": ("Haziran", 6),
    "jul": ("Temmuz", 7),
    "tem": ("Temmuz", 7),
    "temmuz": ("Temmuz", 7),
    "aug": ("Ağustos", 8),
    "ağu": ("Ağustos", 8),
    "agu": ("Ağustos", 8),
    "ağustos": ("Ağustos", 8),
    "agustos": ("Ağustos", 8),
    "sep": ("Eylül", 9),
    "eyl": ("Eylül", 9),
    "eylül": ("Eylül", 9),
    "eylul": ("Eylül", 9),
    "oct": ("Ekim", 10),
    "eki": ("Ekim", 10),
    "ekim": ("Ekim", 10),
    "nov": ("Kasım", 11),
    "kas": ("Kasım", 11),
    "kasım": ("Kasım", 11),
    "kasim": ("Kasım", 11),
    "dec": ("Aralık", 12),
    "ara": ("Aralık", 12),
    "aralık": ("Aralık", 12),
    "aralik": ("Aralık", 12),
}

TRACKING_PARAMS = {
    "utm_source",
    "utm_medium",
    "utm_campaign",
    "utm_term",
    "utm_content",
    "fbclid",
    "gclid",
}

# Turkish-aware student relevance filter rules (applied ONLY to university-wide `ibu` source)
IBU_HARD_EXCLUDE_PATTERNS = [
    # Procurement and tenders
    re.compile(
        r"\b(?:"
        r"ihale\w*|doğrudan temin|satın alma|mal alımı|hizmet alımı|yapım işi|"
        r"teknik şartname|ekap|pazarlık usulü|açık teklif|taşınmaz kiralama|devlet ihale"
        r")\b"
    ),
    # Staff recruitment and personnel-only announcements
    re.compile(
        r"\b(?:"
        r"sözleşmeli personel|personel alım\w*|personel başvuru\w*|personel sonuç\w*|"
        r"personel yerleştirme|personel eğitim alma|personel ders verme|"
        r"personel hareketlili\w*|personel görevlendirme|personel nakil|personel atama|"
        r"personel servis\w*|personel yemek\w*|personel lojman\w*|"
        r"öğretim üyesi alım\w*|öğretim elemanı alım\w*|araştırma görevlisi alım\w*|"
        r"öğretim görevlisi alım\w*|akademik personel alım\w*|idari personel alım\w*|"
        r"akademik kadro|memur alım\w*|işçi alım\w*|daimi işçi|geçici işçi|"
        r"sözleşmeli bilişim|görevde yükselme|unvan değişikliği|naklen atama|"
        r"kadro ilanı|atama ilanı|yedeklere ait başvuru|"
        r"sınav görevli\w*|görevli tercih|gözetmen görevlendirme|hizmet içi eğitim"
        r")\b"
    ),
    # Internal condolences and personal staff notices
    re.compile(r"\b(?:taziye|başsağlığı|vefatı|vefat etmiştir|vefat eden)\b"),
    # Non-student community, family, children, or senior events
    re.compile(
        r"\b(?:"
        r"anneler üniversitede|çocuk üniversitesi|üçüncü yaş üniversitesi|"
        r"tazelenme üniversitesi|velilere yönelik|kreş|anaokulu|emekli personel"
        r")\b"
    ),
]

IBU_STUDENT_INCLUDE_PATTERNS = [
    # Academic calendars, exams, registration, courses
    re.compile(
        r"\b(?:"
        r"öğrenci\w*|akademik takvim|sınav\w*|vize|final|bütünleme|tek ders|"
        r"azami öğrenim|ders kayıt\w*|ders seçimi|kayıt yenileme|ekle sil|"
        r"yatay geçiş|dikey geçiş|çift anadal|yandal|yaz okulu|yaz öğretimi|"
        r"mezuniyet|diploma|transkript|pedagojik formasyon|harç|katkı payı|"
        r"öğrenim ücreti|muafiyet|hazırlık sınıf\w*|not itiraz|ubys|obs|"
        r"ders programı|eğitim öğretim|uzaktan eğitim|"
        r"lisansüstü|yüksek lisans|doktora|önlisans|lisans"
        r")\b"
    ),
    # Scholarships, financial aid, student support
    re.compile(
        r"\b(?:"
        r"burs\w*|kyk|kısmi zamanlı|işkur gençlik|yemek bursu|maddi destek|barınma destek"
        r")\b"
    ),
    # Campus closures, holidays, weather suspensions
    re.compile(
        r"\b(?:"
        r"kar tatili|hava muhalefeti|olumsuz hava|tatil|eğitime ara|"
        r"eğitim öğretime ara|derslere ara|resmi tatil|kampüs\w*|yerleşke\w*"
        r")\b"
    ),
    # Transportation, cafeteria, accommodation
    re.compile(
        r"\b(?:"
        r"yemekhane\w*|yemek listesi|yemek menü\w*|ring|otobüs|ulaşım|yurt\w*|barınma|konaklama"
        r")\b"
    ),
    # Erasmus, exchange programs, internships
    re.compile(
        r"\b(?:"
        r"erasmus|farabi|mevlana|değişim programı|staj\w*|iş yeri eğitimi|intörn\w*"
        r")\b"
    ),
    # Student-oriented events, competitions, opportunities, deadlines
    re.compile(
        r"\b(?:"
        r"yarışma\w*|teknofest|hackathon|kariyer\w*|fuar\w*|şenli\w*|festival\w*|"
        r"toplulu\w*|kulüb\w*|kulüp\w*|seminer\w*|webinar\w*|söyleşi\w*|"
        r"konferans\w*|panel\w*|atölye\w*|workshop|veri tabanı|kütüphane\w*|"
        r"deneme erişimi|gençlik|tübitak|2209|son başvuru|tercih kılavuzu"
        r")\b"
    ),
]

IBU_SOFT_ADMIN_EXCLUDE_PATTERNS = [
    re.compile(
        r"\b(?:"
        r"idari personel|akademik personel|kurum içi|kurum idari kurul\w*|"
        r"lojman\w*|mal bildirimi|ek ders ücreti|norm kadro|döner sermaye|"
        r"taşınır|iç denetim|sendika|toplu sözleşme|memuriyet|emeklilik|"
        r"yükseltilme ve atanma|disiplin amirleri|genelge|ebys|hizmet envanteri|"
        r"ihbarname|tebligat|yönetim kurulu|idari izin|personel\w*"
        r")\b"
    ),
]

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
log = logging.getLogger("baibu-bot")


@dataclass
class Announcement:
    source_key: str
    source_label: str
    title: str
    url: str
    published_date: str | None = None
    sort_date: tuple[int, int, int] = (0, 0, 0)


def tr_lower(text: str) -> str:
    return text.replace("İ", "i").replace("I", "ı").lower()


def clean_whitespace(text: str) -> str:
    return " ".join(text.split()).strip()


def tr_clean(text: str) -> str:
    lowered = tr_lower(text)
    cleaned = re.sub(r"[^0-9a-zçğıöşü]+", " ", lowered)
    return " ".join(cleaned.split())


def is_student_relevant_ibu(title: str) -> bool:
    """Return True if a university-wide (www.ibu.edu.tr) announcement is student-relevant.

    When relevance is uncertain, defaults to True to avoid missing important announcements.
    """
    text = tr_clean(title)
    if not text:
        return True

    if any(pattern.search(text) for pattern in IBU_HARD_EXCLUDE_PATTERNS):
        return False

    if any(pattern.search(text) for pattern in IBU_STUDENT_INCLUDE_PATTERNS):
        return True

    if any(pattern.search(text) for pattern in IBU_SOFT_ADMIN_EXCLUDE_PATTERNS):
        return False

    return True


def canonicalize_url(raw_url: str) -> str:
    parsed = urlparse(raw_url.strip())
    scheme = "https" if parsed.scheme in ("http", "https", "") else parsed.scheme.lower()
    netloc = parsed.netloc.lower()
    path = parsed.path.rstrip("/") or "/"
    query_pairs = [
        (k, v)
        for k, v in parse_qsl(parsed.query, keep_blank_values=False)
        if k.lower() not in TRACKING_PARAMS
    ]
    query = urlencode(sorted(query_pairs))
    return urlunparse((scheme, netloc, path, "", query, ""))


def normalize_title(title: str) -> str:
    lowered = tr_lower(title)
    decomposed = unicodedata.normalize("NFKD", lowered)
    stripped = "".join(ch for ch in decomposed if not unicodedata.combining(ch))
    stripped = stripped.replace("ı", "i")
    alnum = re.sub(r"[^a-z0-9]+", " ", stripped)
    return " ".join(alnum.split())


def parse_turkish_date(raw: str) -> tuple[str | None, tuple[int, int, int]]:
    text = clean_whitespace(raw)
    if not text:
        return None, (0, 0, 0)

    # Full date: "29 Temmuz 2026 Çarşamba" or "21 EYL 2026"
    m = re.search(r"(\d{1,2})\s+([A-Za-zÇĞİÖŞÜçğıöşü]+)\s+(\d{4})", text)
    if m:
        day = int(m.group(1))
        month_key = tr_lower(m.group(2))
        year = int(m.group(3))
        if month_key in TR_MONTHS:
            month_name, month_num = TR_MONTHS[month_key]
            return f"{day} {month_name} {year}", (year, month_num, day)

    # Day + month without year: "08 DEC", "8 Aralık"
    m = re.search(r"(\d{1,2})\s+([A-Za-zÇĞİÖŞÜçğıöşü]+)", text)
    if m:
        day = int(m.group(1))
        month_key = tr_lower(m.group(2))
        if month_key in TR_MONTHS:
            month_name, month_num = TR_MONTHS[month_key]
            today = date.today()
            inferred_year = today.year if month_num <= today.month + 1 else today.year - 1
            return f"{day} {month_name}", (inferred_year, month_num, day)

    return text, (0, 0, 0)


def fetch_html(session: requests.Session, url: str) -> BeautifulSoup:
    last_err: Exception | None = None
    for attempt in range(2):
        try:
            resp = session.get(url, timeout=HTTP_TIMEOUT)
            resp.raise_for_status()
            if not resp.encoding or resp.encoding.lower() == "iso-8859-1":
                resp.encoding = resp.apparent_encoding or "utf-8"
            return BeautifulSoup(resp.text, "html.parser")
        except requests.RequestException as exc:
            last_err = exc
            if attempt == 0:
                time.sleep(2)
    raise RuntimeError(f"Failed to fetch {url}: {last_err}") from last_err


def scrape_zdf(session: requests.Session) -> list[Announcement]:
    base_url = "https://zdf.ibu.edu.tr/tum-duyurular/"
    soup = fetch_html(session, base_url)
    items = soup.select("main .uni-duyurular .uni-duyuru-item")
    if not items:
        items = soup.select(".uni-duyurular .uni-duyuru-item")

    results: list[Announcement] = []
    for item in items:
        link = item.select_one(".uni-duyuru-icerik a[href]")
        if not link:
            continue
        for badge in link.select(".uni-yeni-badge, .blink"):
            badge.decompose()
        title = clean_whitespace(link.get_text(" ", strip=True))
        href = urljoin(base_url, link["href"].strip())
        if not title or not href:
            continue

        day_el = item.select_one(".uni-duyuru-gun")
        month_el = item.select_one(".uni-duyuru-ay")
        raw_date = " ".join(
            part
            for part in (
                day_el.get_text(strip=True) if day_el else "",
                month_el.get_text(strip=True) if month_el else "",
            )
            if part
        )
        pub_date, sort_date = parse_turkish_date(raw_date)
        results.append(
            Announcement(
                source_key="zdf",
                source_label="BAİBÜ Ziraat Fakültesi",
                title=title,
                url=href,
                published_date=pub_date,
                sort_date=sort_date,
            )
        )
    return results


def _scrape_oidb_listing(
    session: requests.Session,
    url: str,
    source_label: str,
) -> list[Announcement]:
    soup = fetch_html(session, url)
    rows = soup.select(".blog-post-inner ul li")
    results: list[Announcement] = []
    for row in rows:
        link = row.find("a", href=True)
        if not link:
            continue
        for badge in link.select(".blink"):
            badge.decompose()
        title = clean_whitespace(link.get_text(" ", strip=True))
        href = urljoin("https://oidb.ibu.edu.tr/", link["href"].strip())
        if not title or not href:
            continue

        date_el = row.select_one(".event-date")
        raw_date = date_el.get_text(" ", strip=True) if date_el else ""
        pub_date, sort_date = parse_turkish_date(raw_date)
        results.append(
            Announcement(
                source_key="oidb",
                source_label=source_label,
                title=title,
                url=href,
                published_date=pub_date,
                sort_date=sort_date,
            )
        )
    return results


def scrape_oidb(session: requests.Session) -> tuple[list[Announcement], bool]:
    """Fetch ÖİDB announcements and news independently.

    Returns (items, all_subfeeds_ok).
    """
    subfeeds = [
        ("https://oidb.ibu.edu.tr/tr/news", "BAİBÜ Öğrenci İşleri (Duyurular)"),
        (
            "https://oidb.ibu.edu.tr/tr/BreakingNews/AllActivities",
            "BAİBÜ Öğrenci İşleri (Haberler)",
        ),
    ]
    combined: list[Announcement] = []
    succeeded = 0
    for url, label in subfeeds:
        try:
            items = _scrape_oidb_listing(session, url, label)
            combined.extend(items)
            succeeded += 1
        except Exception as exc:
            log.warning("ÖİDB sub-feed failed (%s): %s", url, exc)

    if succeeded == 0:
        raise RuntimeError("All ÖİDB endpoints failed")

    # Sort newest first using parsed publication dates (preserving listing order on ties)
    combined.sort(key=lambda item: item.sort_date, reverse=True)
    return combined, succeeded == len(subfeeds)


def scrape_ibu(session: requests.Session) -> list[Announcement]:
    base_url = "https://www.ibu.edu.tr/"
    soup = fetch_html(session, base_url)

    container = None
    heading_link = soup.find(id="ContentPlaceHolder1_HL_AnnouncementTitle")
    if heading_link:
        title_div = heading_link.find_parent("div", class_="title")
        if title_div and title_div.parent:
            container = title_div.parent.select_one(".duyuru-wrapper")

    if container is None:
        wrappers = soup.select(".duyuru-wrapper")
        if len(wrappers) >= 2:
            container = wrappers[1]
        elif wrappers:
            container = wrappers[0]

    if container is None:
        raise RuntimeError("Could not locate announcement container on www.ibu.edu.tr")

    links = container.select(".duyuru .list .all a[href]")
    results: list[Announcement] = []
    filtered_out = 0
    for link in links:
        title_el = link.find("span")
        title = clean_whitespace(
            title_el.get_text(" ", strip=True) if title_el else link.get_text(" ", strip=True)
        )
        href = urljoin("https://www.ibu.edu.tr/Website/", link["href"].strip())
        if not title or not href:
            continue

        if not is_student_relevant_ibu(title):
            filtered_out += 1
            continue

        day_el = link.select_one(".tarih b")
        month_el = link.select_one(".tarih div")
        raw_date = " ".join(
            part
            for part in (
                day_el.get_text(strip=True) if day_el else "",
                month_el.get_text(strip=True) if month_el else "",
            )
            if part
        )
        pub_date, sort_date = parse_turkish_date(raw_date)
        results.append(
            Announcement(
                source_key="ibu",
                source_label="BAİBÜ Genel Duyurular",
                title=title,
                url=href,
                published_date=pub_date,
                sort_date=sort_date,
            )
        )
    if filtered_out:
        log.info("Filtered out %d non-student 'ibu' announcements", filtered_out)
    return results


def load_state(path: Path) -> dict:
    if not path.exists():
        return {"initialized_sources": [], "seen_urls": [], "seen_titles": []}
    data = json.loads(path.read_text(encoding="utf-8"))
    return {
        "initialized_sources": list(data.get("initialized_sources", [])),
        "seen_urls": list(data.get("seen_urls", [])),
        "seen_titles": list(data.get("seen_titles", [])),
    }


def save_state(path: Path, state: dict) -> None:
    trimmed = {
        "initialized_sources": sorted(set(state["initialized_sources"])),
        "seen_urls": state["seen_urls"][-MAX_STATE_ITEMS:],
        "seen_titles": state["seen_titles"][-MAX_STATE_ITEMS:],
    }
    path.write_text(
        json.dumps(trimmed, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


def is_seen(item: Announcement, seen_urls: set[str], seen_titles: set[str]) -> bool:
    if canonicalize_url(item.url) in seen_urls:
        return True
    norm_title = normalize_title(item.title)
    if len(norm_title) >= MIN_TITLE_DEDUP_LEN and norm_title in seen_titles:
        return True
    return False


def mark_seen(
    item: Announcement,
    state: dict,
    seen_urls: set[str],
    seen_titles: set[str],
) -> None:
    canon = canonicalize_url(item.url)
    if canon not in seen_urls:
        seen_urls.add(canon)
        state["seen_urls"].append(canon)
    norm_title = normalize_title(item.title)
    if len(norm_title) >= MIN_TITLE_DEDUP_LEN and norm_title not in seen_titles:
        seen_titles.add(norm_title)
        state["seen_titles"].append(norm_title)


def format_message(item: Announcement) -> str:
    lines = [
        f"📢 <b>{html.escape(item.source_label)}</b>",
        "",
        f"<b>{html.escape(item.title)}</b>",
        "",
    ]
    if item.published_date:
        lines.append(f"📅 {html.escape(item.published_date)}")
    lines.append(f"🔗 {html.escape(item.url)}")
    return "\n".join(lines)


def send_telegram(
    session: requests.Session,
    bot_token: str,
    chat_id: str,
    text: str,
) -> bool:
    endpoint = f"https://api.telegram.org/bot{bot_token}/sendMessage"
    payload = {
        "chat_id": chat_id,
        "text": text,
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    }
    for attempt in range(2):
        try:
            resp = session.post(endpoint, json=payload, timeout=HTTP_TIMEOUT)
            if resp.status_code == 429 and attempt == 0:
                retry_after = 5
                try:
                    retry_after = int(resp.json().get("parameters", {}).get("retry_after", 5))
                except ValueError:
                    pass
                time.sleep(min(max(retry_after, 1), 15))
                continue
            if resp.status_code != 200:
                log.error("Telegram API returned HTTP %s", resp.status_code)
                return False
            data = resp.json()
            if not data.get("ok"):
                log.error(
                    "Telegram API error: %s",
                    data.get("description", "unknown error"),
                )
                return False
            return True
        except requests.RequestException as exc:
            # Avoid logging exception details that might include the request URL/token
            log.error("Telegram request failed (%s)", type(exc).__name__)
            if attempt == 0:
                time.sleep(2)
    return False


def process_source(
    source_key: str,
    items: list[Announcement],
    can_initialize: bool,
    state: dict,
    seen_urls: set[str],
    seen_titles: set[str],
    deliver: Callable[[Announcement], bool],
) -> tuple[int, int]:
    """Process one source's items. Returns (sent_count, failed_delivery_count)."""
    if not items:
        log.warning("Source '%s' returned 0 announcements", source_key)
        return 0, 0

    initialized = set(state["initialized_sources"])

    # Initial execution: publish only the latest unseen announcement and mark older ones seen
    if source_key not in initialized:
        if not can_initialize:
            log.warning(
                "Deferring initial sync for '%s' until all sub-feeds respond",
                source_key,
            )
            return 0, 0

        latest = next((it for it in items if not is_seen(it, seen_urls, seen_titles)), None)
        sent = 0
        if latest is not None:
            if not deliver(latest):
                log.error(
                    "Initial delivery failed for '%s'; will retry next run",
                    source_key,
                )
                return 0, 1
            sent = 1

        for item in items:
            mark_seen(item, state, seen_urls, seen_titles)
        state["initialized_sources"].append(source_key)
        log.info(
            "Initialized '%s': published %d latest, marked %d total as seen",
            source_key,
            sent,
            len(items),
        )
        return sent, 0

    # Normal execution: find unseen items, publish oldest-first
    unseen = [it for it in items if not is_seen(it, seen_urls, seen_titles)]
    if not unseen:
        log.info("Source '%s': no new announcements", source_key)
        return 0, 0

    sent = 0
    failed = 0
    for item in reversed(unseen):
        # Re-check in case an earlier item in this same batch had the same title/URL
        if is_seen(item, seen_urls, seen_titles):
            continue
        if deliver(item):
            mark_seen(item, state, seen_urls, seen_titles)
            sent += 1
        else:
            failed += 1
            log.error("Delivery failed for '%s': %s", source_key, item.title)

    log.info("Source '%s': sent=%d failed=%d", source_key, sent, failed)
    return sent, failed


def main() -> int:
    parser = argparse.ArgumentParser(description="BAİBÜ Telegram announcement bot")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Scrape live sources and print messages without sending to Telegram or saving state",
    )
    parser.add_argument(
        "--state-file",
        type=Path,
        default=STATE_FILE,
        help="Path to JSON state file",
    )
    args = parser.parse_args()

    bot_token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat_id = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

    if not args.dry_run and (not bot_token or not chat_id):
        log.error("TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID must be set")
        return 1

    state = load_state(args.state_file)
    seen_urls = set(state["seen_urls"])
    seen_titles = set(state["seen_titles"])

    session = requests.Session()
    session.headers.update({"User-Agent": USER_AGENT})

    sent_counter = 0

    def deliver(item: Announcement) -> bool:
        nonlocal sent_counter
        message = format_message(item)
        if args.dry_run:
            print("-" * 60)
            print(message)
            return True
        if sent_counter > 0:
            time.sleep(0.6)
        ok = send_telegram(session, bot_token, chat_id, message)
        if ok:
            sent_counter += 1
        return ok

    sources: list[tuple[str, Callable[[], tuple[list[Announcement], bool]]]] = [
        ("zdf", lambda: (scrape_zdf(session), True)),
        ("oidb", lambda: scrape_oidb(session)),
        ("ibu", lambda: (scrape_ibu(session), True)),
    ]

    fetch_ok = 0
    total_sent = 0
    total_failed_deliveries = 0

    for source_key, fetcher in sources:
        try:
            items, can_init = fetcher()
            fetch_ok += 1
            log.info("Fetched '%s': %d announcements", source_key, len(items))
        except Exception as exc:
            log.error("Source '%s' failed: %s", source_key, exc)
            continue

        sent, failed = process_source(
            source_key=source_key,
            items=items,
            can_initialize=can_init,
            state=state,
            seen_urls=seen_urls,
            seen_titles=seen_titles,
            deliver=deliver,
        )
        total_sent += sent
        total_failed_deliveries += failed

    if not args.dry_run:
        save_state(args.state_file, state)

    log.info(
        "Run complete: sources_ok=%d/%d sent=%d failed_deliveries=%d",
        fetch_ok,
        len(sources),
        total_sent,
        total_failed_deliveries,
    )

    if fetch_ok == 0 or total_failed_deliveries > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
