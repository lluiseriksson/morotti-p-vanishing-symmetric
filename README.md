# morotti-p-vanishing-symmetric

Unconditional resolution of Morotti's $p$-vanishing conjecture (*J. Algebra* **450** (2016), 349 to 383; arXiv:1409.8108v2, Conjectures 1.7 and 1.8) for $p \in \{5, 7\}$ across all $n \ge 0$, unconditional resolution of Conjecture 1.8 for all primes $p \ge 5$ and all residues $a_0 = n \bmod p \le 6$, and six universal Frobenius-rank-2 structural obstructions for all primes $p \ge 5$ (including exact $\mathbb{Z}[[t^p]]$-invariance for the extended near-hook series $F_\mu(t)$).

Conjectures 1.7 and 1.8 for primes $p \ge 11$ and residues $a_0 \ge 7$ remain open.

Author: Lluis Eriksson (MIT License).

## Verification Layers

1. **Exact zero-float Python (`verify_zero_float.py`):** AST checks `(0, 0, 0)` for float literals, `float`/`eval`/`evalf`/`N` calls, and floating-point imports (uses exact integers, `Fraction`, and `sympy.Integer`), verifying Morotti's $p=2,3$ base tables, 927 shifted-beta $p$-weight checks, 28 Frobenius-rank-2 generating function checks, 18 Giambelli rectangle checks, 387 exact piecewise near-hook weight checks (including `w_5(6,2,1^4) = 0`), the extended series $F_\mu(t)$ factorization (including $\mu = (5)$), all Jacobi-Trudi polynomial identities for $a_0 \in \{4,5,6\}$, the $p=5, a_0=4$ Pieri sum $-2$, the $a_0=5, m_1=4$ repair `(4,0,2) -> -6`, all 4 degenerate and 18 non-degenerate $a_0=6$ cases (with exact `m2_ranges`), and exhaustive Murnaghan-Nakayama sweeps (`p=5, n<=20`: 968 candidates; `p=7, n<=16`: 295 candidates).
2. **50-digit `mpmath` (`hp_check.py`, numerical corroboration only):** Cross-checks the $a_0=4$ consecutive-square squeeze, the $a_0=6$ discriminant $D(m_1) < 0$ and quadratic vertex bound, and the asymptotic leading coefficient of $Q(m_1, t m_1^2)/m_1^6$.
3. **Unit tests (`tests/test_morotti.py`):** 12 tests passing under `pytest -W error`.
4. **LaTeX parity (`check_tex_parity.py`):** Verifies Table 1 (all 18 tuples), Table 2 (all 35 audited Lean declarations), exact `m2_ranges`, repair values, citations, and key stats against `results/summary.json` and `lean/AuditAxioms.lean`, and bans dashes/hardcoded SHAs.
5. **Pure-`Init` Lean 4.36.0 (`lean/MorottiPVanishing.lean`):** Zero Mathlib dependency, `warningAsError = true`, zero `sorry`, zero `native_decide`, verified with `lake env leanchecker --fresh MorottiPVanishing`. All 35 audited declarations in `lean/AuditAxioms.lean` depend only on a subset of `{propext, Classical.choice, Quot.sound}`. Note that Lean certifies these elementary integer, binomial, polynomial, and finite-enumeration lemmas rather than the full character-theoretic Theorems 1.1 to 1.3.

## Reproduce

```bash
python3 verify_zero_float.py
python3 hp_check.py
python3 -m pytest -W error -v
python3 check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh MorottiPVanishing
```
