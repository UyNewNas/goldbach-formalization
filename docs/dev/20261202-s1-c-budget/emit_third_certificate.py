"""Emit Lean pages for the row data from replay_third_corner.py."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


MODULE = "ImbalancedChen.Certificates.F089Third"
NAMESPACE = "ImbalancedChen.P5OriginalRestoreThirdEnvelope.LowerGainThreeCertificate"


def row_source(row):
    names = ("xl", "xr", "yl", "yr", "l", "r", "a", "b")
    coordinates = [str(Fraction(value)) for value in row["coordinates"]]
    fields = ", ".join(f"{name} := {value}" for name, value in zip(names, coordinates, strict=True))
    mask = row["mask"]
    if mask is None:
        selected = "none"
    else:
        assert 0 < mask < 8
        selected = "some {" + ", ".join(str(i) for i in range(3) if mask & (1 << i)) + "}"
    diagonal = "true" if row["diagonal"] else "false"
    return (f"{{ row := {{ {fields}, diagonal := {diagonal}, mask := {selected} }}, "
            f"credit := {int(row['credit'])} }}")


def paginate(groups, row_limit):
    page = []
    count = 0
    for group in groups:
        size = len(group[1])
        if page and count + size > row_limit:
            yield page
            page = []
            count = 0
        page.append(group)
        count += size
    if page:
        yield page


def subtotal(groups):
    return sum(int(row["credit"]) for _, rows in groups for row in rows)


def page_source(index, groups):
    contents = []
    for (i, j), rows in groups:
        entries = ",\n      ".join(map(row_source, rows))
        contents.append(f"{{ bin := ({i}, {j}), rows := [\n      {entries}\n    ] }}")
    group_list = ",\n    ".join(contents)
    return f"""import ImbalancedChen.P5OriginalLowerGainThirdCertificate
import ImbalancedChen.P5OriginalLowerGainThirdStoredReader

/-! Generated from the frozen F089 replay. The kernel checks the row data. -/

namespace {NAMESPACE}

set_option maxHeartbeats 2000000 in
noncomputable def page{index:03d} : Page storedReader 196609 where
  groups := [
    {group_list}
  ]
  checked := by decide +kernel
  subtotal := {subtotal(groups)}
  subtotal_eq := by decide +kernel

end {NAMESPACE}
"""


def root_source(indexed_pages):
    imports = "\n".join(f"import {MODULE}.Page{i:03d}" for i, _ in indexed_pages)
    names = ",\n   ".join(f"page{i:03d}" for i, _ in indexed_pages)
    total = sum(subtotal(groups) for _, groups in indexed_pages)
    assert 32 * total > 3 * (1 << 160)
    return f"""{imports}

namespace {NAMESPACE}

open P2OriginalLowerCompactStartCapConstructor (CompactStart)

private noncomputable def pages : List (Page storedReader 196609) :=
  [{names}]

set_option maxRecDepth 20000 in
private theorem keys_sorted : ((pages.map Page.groups).flatten.map Group.key).SortedLT := by
  decide +kernel

theorem three_div_32_le_lowerGainFullThreeIntegral_second (S : CompactStart)
    (hstart : S.start = .second) : (3 : ℝ) / 32 ≤ lowerGainFullThreeIntegral S := by
  have htotal : (pages.map Page.subtotal).sum = {total} := by decide +kernel
  have h := lower_bound_of_pages S hstart storedReader_eq_original pages keys_sorted
  rw [htotal] at h
  exact (show (3 : ℝ) / 32 ≤ ({total} : ℤ) / (2 : ℝ) ^ 160 by norm_num).trans h

end {NAMESPACE}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("output_root", type=Path)
    parser.add_argument("--page-rows", type=int, default=72)
    parser.add_argument("--page", type=int, help="Emit just one page for a build check.")
    parser.add_argument("--exclude-page", action="append", type=int, default=[],
                        help="Omit a page from the endpoint sum without renumbering.")
    args = parser.parse_args()
    if args.page_rows <= 0:
        parser.error("--page-rows must be positive")
    data = json.loads(args.data.read_text())
    groups = sorted((tuple(map(int, key.split(","))), rows) for key, rows in data.items())
    pages = list(paginate(groups, args.page_rows))
    if args.page is not None and not 0 <= args.page < len(pages):
        parser.error("--page is outside the generated pages")
    excluded = set(args.exclude_page)
    if any(not 0 <= i < len(pages) for i in excluded):
        parser.error("--exclude-page is outside the generated pages")
    if args.page in excluded:
        parser.error("--page is also listed in --exclude-page")
    retained = [(i, page) for i, page in enumerate(pages) if i not in excluded]
    output = args.output_root.joinpath(*MODULE.split("."))
    output.mkdir(parents=True, exist_ok=True)
    selected = retained if args.page is None else [(args.page, pages[args.page])]
    for index, page in selected:
        (output / f"Page{index:03d}.lean").write_text(page_source(index, page))
    if args.page is None:
        (output / "Endpoint.lean").write_text(root_source(retained))
    retained_groups = [group for _, page in retained for group in page]
    print(json.dumps({"pages": len(retained), "groups": len(retained_groups),
                      "slabs": sum(len(rows) for _, rows in retained_groups),
                      "numerator": str(subtotal(retained_groups))}))


if __name__ == "__main__":
    main()
