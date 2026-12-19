import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TEX = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
DATA = json.loads((ROOT / "results" / "summary.json").read_text(encoding="utf-8"))

# 1. Ban em/en dashes and double-hyphens in prose
assert "\u2014" not in TEX, "em-dash found!"
assert "\u2013" not in TEX, "en-dash found!"
for i, line in enumerate(TEX.splitlines(), 1):
    cleaned = line.replace("--fresh", "")
    assert "--" not in cleaned, f"double-hyphen on line {i}: {line}"

# 2. Check author spelling (no tilde/accent)
assert "Lluis Eriksson" in TEX
assert "Llu\u00eds" not in TEX

# 3. Check exact Table 1 (18 non-degenerate a0=6 tuples) parity against summary.json
parsed_tuples = {}
for m in re.finditer(
    r"\$\((\d+),(\d+),(\d+),(\d+),(\d+)\)\$\s*&\s*\$(\d+)\$\s*&\s*\$\(n-6,(2\^3|4,2)\)\$\s*(?:&|/)\s*\$(-?\d+)\$",
    TEX,
):
    tup = tuple(int(m.group(i)) for i in range(1, 6))
    s = int(m.group(6))
    killer = m.group(7)
    val = int(m.group(8))
    parsed_tuples[tup] = (s, killer, val)

assert len(parsed_tuples) == 18, f"Expected 18 table rows, got {len(parsed_tuples)}"
for row in DATA["a0_6"]["nondeg_killed"]:
    tup = tuple(row["m"])
    assert tup in parsed_tuples, f"Missing tuple {tup}"
    s, killer, val = parsed_tuples[tup]
    assert s == row["sum"], (tup, s, row["sum"])
    exp_k = "2^3" if row["killer"] == "(n-6,2,2,2)" else "4,2"
    assert killer == exp_k, (tup, killer, exp_k)
    assert val == row["value"], (tup, val, row["value"])

# 4. Check Lean Scope Table (35 declarations match AuditAxioms.lean verbatim!)
audit_txt = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
audited = re.findall(r"#print axioms MorottiPVanishing\.([A-Za-z0-9_]+)", audit_txt)
assert len(audited) == 35, f"Expected 35 audited declarations, got {len(audited)}"
tab_idx = TEX.index(r"\label{tab:lean}")
tab_tex = TEX[tab_idx:TEX.index(r"\end{table}", tab_idx)]
for name in audited:
    tex_name = name.replace("_", r"\_")
    assert tex_name in tab_tex, f"Missing Lean declaration {name} in Table tab:lean"

# Also check no stale declaration name remains
assert "a5\\_m1\\_eq4\\_forces\\_400" not in TEX, "Stale Lean name found in main.tex!"

# 5. Check key numerical stats and repair parity against summary.json
assert f"${DATA['shifted_beta_checks']}$" in TEX
assert f"${DATA['frob2_gf_checks']}$" in TEX
assert f"${DATA['giambelli_rect_checks']}$" in TEX
assert f"${DATA['near_hook_weight_checks']}$" in TEX
assert f"${DATA['exhaustive_mn_sweep']['5']['candidates_killed']}$" in TEX
assert f"${DATA['exhaustive_mn_sweep']['7']['candidates_killed']}$" in TEX
assert DATA["extended_F_verified"] is True and r"F_\mu(t)" in TEX
assert DATA["a0_5"]["a5_m1_eq4_e22_value"] == -6 and "-6 \\neq 0" in TEX

# 6. Check exact m2_ranges for a0=6 appear verbatim in main.tex
for m1_str, (lo, hi) in DATA["a0_6"]["m2_ranges"].items():
    needle = f"${m1_str}$"
    range_str = f"${lo}$ to ${hi}$"
    assert range_str in TEX, f"Missing m2 range {range_str} for m1={m1_str}"

# 7. Check prior-art citations exist
for key in ("Morotti2011", "Morotti2015", "Morotti2016", "GarsiaGoupil2009", "Macdonald1971", "Macdonald1995", "MNO2000"):
    assert f"\\bibitem{{{key}}}" in TEX, f"Missing citation {key}"

# 8. Verify no hardcoded 40-char git commit SHAs in paper/main.tex
assert not re.search(r"\b[0-9a-f]{40}\b", TEX), "Hardcoded 40-char SHA found!"

print("check_tex_parity.py PASSED ALL CHECKS!")
print(f"  Table 1 rows verified: {len(parsed_tuples)}")
print(f"  Lean declarations verified: {len(audited)}")
print(f"  Near-hook weight checks verified: {DATA['near_hook_weight_checks']}")
print(f"  a0=6 m2 ranges verified: {len(DATA['a0_6']['m2_ranges'])}")
