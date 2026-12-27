"""Optional browser checks for contextual counts in the generated catalogue."""
import json
import os
from pathlib import Path

from playwright.sync_api import sync_playwright

site = Path(__file__).resolve().parent / "site"
rows = json.loads((site / "catalogue.json").read_text())
views = {
    "all": lambda r: True,
    "pdf": lambda r: r["pdf"],
    "note": lambda r: r["has_note"],
    "formal": lambda r: r["lean"] != "none",
    "prior": lambda r: bool(r["credit"]),
}


def check(page, view, topic):
    candidates = [r for r in rows if not topic or topic in r["subjects"]]
    expected = [str(r["number"]) for r in candidates if views[view](r)]
    actual = page.locator("#entries .item:visible").evaluate_all("a => a.map(x => x.dataset.num)")
    assert actual == expected, (view, topic, actual, expected)
    for name, matches in views.items():
        badge = page.locator(f'.views [data-view="{name}"] span')
        assert badge.is_visible() and int(badge.inner_text()) == sum(map(matches, candidates)), name
    assert page.locator("#count").inner_text().startswith(f"{len(expected)} of {sum(map(views[view], rows))} ")


with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.getenv("CHROMIUM_PATH"))
    page = browser.new_page(viewport={"width": 375, "height": 812})
    page.goto((site / "catalogue/index.html").as_uri())
    for topic in page.locator("#topic option").evaluate_all("a => a.map(o => o.value)"):
        page.select_option("#topic", topic)
        for view in views:
            page.click(f'.views [data-view="{view}"]')
            check(page, view, topic)
    page.select_option("#topic", "Tensor geometry")
    page.click('[data-view="formal"]')
    page.click("#clear-filters")
    check(page, "formal", "")
    page.click("#clear")
    check(page, "all", "")
    browser.close()
print("Subject and collection counts agree with the index.")
