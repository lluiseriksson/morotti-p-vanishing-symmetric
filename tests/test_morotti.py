import json
from pathlib import Path
import pytest
import verify_zero_float as vzf


def test_ast_zero_float():
    assert vzf.verify_ast_zero_float() == (0, 0, 0)


def test_morotti_base_tables():
    for p, N, expected in [
        (2, 8, [(1, 1), (2, 1, 1), (4, 1, 1)]),
        (3, 9, [(2, 1), (1, 1, 1), (4, 1), (2, 1, 1, 1), (3, 2, 1), (3, 1, 1, 1), (4, 3, 1), (3, 2, 1, 1, 1)]),
    ]:
        non_pa = []
        for n in range(N):
            sing = [a for a in vzf.partitions(n) if vzf.is_p_singular(a, p, n)]
            for mu in vzf.partitions(n):
                if all(vzf.mn_eval(a, mu) == 0 for a in sing) and not vzf.is_p_adic_type(mu, p, n):
                    non_pa.append(mu)
        assert non_pa == expected


def test_p_invariance_hooks():
    # H_mu(t) = Q(t^p) * H_{mu_{!=0}}(t)
    for p in [5, 7]:
        for mu_nz, mu_0 in [((4, 3, 1, 1), (5,)), ((3, 2, 2, 2), (5, 10)), ((5, 3, 2, 1), (7,))]:
            mu = tuple(sorted(mu_nz + mu_0, reverse=True))
            h_full = vzf.hook_poly(mu)
            h_nz = vzf.hook_poly(mu_nz)
            # multiply h_nz by prod_{c in mu_0} (1 - t^c)
            q = [1]
            for c in mu_0:
                nq = [0] * (len(q) + c)
                for i, v in enumerate(q):
                    nq[i] += v
                    nq[i + c] -= v
                q = nq
            prod = [0] * (len(h_nz) + len(q) - 1)
            for i, a in enumerate(h_nz):
                for j, b in enumerate(q):
                    prod[i + j] += a * b
            assert prod == h_full


def test_shifted_beta_criterion():
    for p in [5, 7, 11]:
        for a0 in range(2, min(p, 7)):
            for c in range(0, a0):
                for gamma in vzf.partitions(a0 - c):
                    has_c = any(g - i == c for i, g in enumerate(gamma, 1))
                    for d1 in [1, 2]:
                        w = vzf.p_weight((d1 * p + c,) + gamma, p)
                        assert w == (d1 - 1 if has_c else d1)


def test_frob2_generating_function():
    mu = (15, 4, 3, 2, 1, 1)
    n = sum(mu)
    K = vzf.K_coeff(mu, 6, 6, 6)
    for b in range(2, 6):
        for r in range(1, 3):
            for c in range(0, 3):
                if b + 2 * r + c > 6:
                    continue
                gamma = (b,) + (2,) * r + (1,) * c
                exact = vzf.mn_eval((n - sum(gamma),) + gamma, mu)
                t1 = K.get((r + c + 1, r, b - 1), 0)
                t2 = K.get((r, r + c + 1, b - 1), 0)
                assert exact == ((-1) ** (c + 1)) * (t1 - t2)


def test_giambelli_rectangle():
    for s in [2, 3, 4]:
        mu = (30, s + 2, s, s, s)
        n = sum(mu)
        assert vzf.mn_eval((n - 2 * s,) + (2,) * s, mu) == 3


def test_near_hook_identity():
    for mu in [(4, 3, 1, 1), (4, 2, 2, 1), (3, 2, 2, 2), (5, 3, 2, 1)]:
        n = sum(mu)
        h = vzf.hook_poly(mu)
        m1 = mu.count(1)
        h2 = vzf.hook_poly(mu[:mu.index(1)] + mu[mu.index(1) + 1:]) if m1 > 0 else None
        for b in range(2, n - 1):
            if n - b < 2:
                continue
            exact = vzf.mn_eval((n - b, 2) + (1,) * (b - 2), mu)
            t1 = m1 * ((-1) ** (b - 1)) * h2[b - 1] if h2 is not None else 0
            th = ((-1) ** (b - 1)) * h[b - 1] + ((-1) ** b) * h[b]
            assert exact == t1 - th


def test_p5_a4_pieri_identity():
    for mu in [(7, 4, 3, 2, 2, 1), (6, 6, 4, 3, 2, 2, 1), (7, 6, 4, 3, 2, 2, 1)]:
        n = sum(mu)
        total = vzf.mn_eval((n - 6, 4, 1, 1), mu) + sum(
            vzf.mn_eval((n - sum(g),) + g, mu)
            for g in [(3, 1, 1, 1), (4, 1, 1, 1), (3, 2, 1, 1), (3, 1, 1, 1, 1)]
        )
        assert total == -2


def test_summary_json_exists_and_consistent():
    data = json.loads((Path(__file__).resolve().parent.parent / "results" / "summary.json").read_text(encoding="utf-8"))
    assert data["ast_zero_float"] == [0, 0, 0]
    assert data["p5_a4_pieri_sum"] == -2
    assert data["a0_6"]["D_shift_coeffs"] == [-2, -47, -420, -1734, -3098, -1543]
    assert data["a0_6"]["nondeg_killed_count"] == 18


def test_near_hook_exceptional_weight():
    assert vzf.p_weight((6, 2, 1, 1, 1, 1), 5) == 0


def test_a5_m1_eq4_repair():
    # 6*m3 + 18*m2 = 12 -> (m2, m3) = (0, 2), chi^{(n-4,2,2)} = -6
    mu = (15, 3, 3, 1, 1, 1, 1)
    n = sum(mu)
    assert vzf.mn_eval((n - 3, 3), mu) == 0
    assert vzf.mn_eval((n - 4, 2, 2), mu) == -6


def test_a6_m2_ranges_and_summary():
    data = json.loads((Path(__file__).resolve().parent.parent / "results" / "summary.json").read_text(encoding="utf-8"))
    assert data["a0_5"]["a5_m1_eq4_e22_value"] == -6
    assert data["near_hook_weight_checks"] == 387
    assert data["extended_F_verified"] is True
    assert data["a0_6"]["m2_ranges"]["6"] == [0, 21]
