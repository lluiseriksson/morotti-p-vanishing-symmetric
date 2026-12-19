import ast
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import sympy as sp


def cb_int(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def cb_sym(x, k):
    p = sp.Integer(1)
    for i in range(k):
        p *= (x - i) / sp.Integer(i + 1)
    return sp.expand(p)


def partition_to_betas(lam):
    L = len(lam)
    return tuple(lam[i] + L - 1 - i for i in range(L))


@lru_cache(maxsize=None)
def hook_removals(betas, k):
    bset = set(betas)
    out = []
    for idx, b in enumerate(betas):
        nb = b - k
        if nb >= 0 and nb not in bset:
            leg = 0
            for x in betas:
                if nb < x < b:
                    leg += 1
            newb = list(betas)
            newb[idx] = nb
            newb.sort(reverse=True)
            while newb and newb[-1] == 0:
                newb.pop()
                newb = [x - 1 for x in newb]
            out.append((tuple(newb), -1 if (leg & 1) else 1))
    return out


def mn_eval(alpha, mu):
    @lru_cache(maxsize=None)
    def mn(bs, rm):
        if not rm:
            return 1
        k = rm[0]
        rest = rm[1:]
        tot = 0
        for nb, sgn in hook_removals(bs, k):
            tot += sgn * mn(nb, rest)
        return tot
    return mn(partition_to_betas(alpha), mu)


def p_weight(alpha, p):
    by_res = [[] for _ in range(p)]
    for b in partition_to_betas(alpha):
        by_res[b % p].append(b // p)
    w = 0
    for c in range(p):
        qs = sorted(by_res[c])
        for j, q in enumerate(qs):
            w += q - j
    return w


def is_p_singular(alpha, p, n):
    t = 1
    while p ** t <= n:
        if p_weight(alpha, p ** t) < n // (p ** t):
            return True
        t += 1
    return False


def partitions(n, max_part=None):
    if n == 0:
        yield ()
        return
    if max_part is None:
        max_part = n
    for k in range(min(n, max_part), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def is_p_adic_type(mu, p, n):
    t = 0
    while p ** t <= n:
        pt = p ** t
        pt1 = pt * p
        a = (n // pt) % p
        if sum(c for c in mu if c % pt == 0 and c % pt1 != 0) != a * pt:
            return False
        t += 1
    return True


def hook_poly(mu):
    poly = [1]
    for c in mu:
        newp = [0] * (len(poly) + c)
        for j, v in enumerate(poly):
            newp[j] += v
            newp[j + c] -= v
        poly = newp
    h = []
    acc = 0
    for v in poly[:-1]:
        acc += v
        h.append(acc)
    assert acc + poly[-1] == 0
    return h


def jt_sympy(gamma):
    b = sum(gamma)
    big = b + (gamma[0] if gamma else 0) + 1
    ms = sp.symbols("m0:10")

    def eval_on(nu):
        s = sum(nu)
        part = big + b - s
        mu = tuple(sorted((part,) + nu, reverse=True))
        n = sum(mu)
        return mn_eval((n - b,) + gamma, mu)

    def count_sub(nu, tau):
        cn, ct = Counter(nu), Counter(tau)
        prod = 1
        for k, v in ct.items():
            if cn[k] < v:
                return 0
            prod *= cb_int(cn[k], v)
        return prod

    all_nu = [nu for sz in range(0, b + 1) for nu in partitions(sz)]
    coeffs = {}
    for nu in all_nu:
        v = eval_on(nu)
        for tau in all_nu:
            if len(tau) < len(nu) or (len(tau) == len(nu) and sum(tau) < sum(nu)):
                if tau in coeffs:
                    v -= coeffs[tau] * count_sub(nu, tau)
        if v != 0:
            coeffs[nu] = v

    expr = sp.Integer(0)
    for nu, c in coeffs.items():
        term = sp.Integer(c)
        for k, v in Counter(nu).items():
            term *= cb_sym(ms[k], v)
        expr += term
    return sp.expand(expr), ms, coeffs


def K_coeff(mu, max_t, max_u, max_z):
    max_z_raw = max_z + max_u
    poly = {(0, 0, 0): 1}
    for c in mu:
        newp = {}
        terms = [(0, 0, 0, 1)]
        if c <= max_t:
            terms.append((c, 0, 0, -1))
        if c <= max_z_raw:
            terms.append((0, 0, c, 1))
        if c <= max_u:
            terms.append((0, c, 0, -1))
        for (dt, du, dz), v in poly.items():
            for (at, au, az, sgn) in terms:
                nt, nu, nz = dt + at, du + au, dz + az
                if nt <= max_t and nu <= max_u and nz <= max_z_raw:
                    key = (nt, nu, nz)
                    newp[key] = newp.get(key, 0) + v * sgn
        poly = {k: v for k, v in newp.items() if v != 0}
    poly2 = {}
    for (dt, du, dz), v in poly.items():
        for nt in range(dt, max_t + 1):
            key = (nt, du, dz)
            poly2[key] = poly2.get(key, 0) + v
    poly2 = {k: v for k, v in poly2.items() if v != 0}
    poly3 = {}
    for (dt, du, dz), v in poly2.items():
        for s in range(0, min(max_u - du, dz) + 1):
            nu, nz = du + s, dz - s
            if nz <= max_z:
                key = (dt, nu, nz)
                poly3[key] = poly3.get(key, 0) + v
    return {k: v for k, v in poly3.items() if v != 0}


def verify_ast_zero_float():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "eval"):
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "N"):
                float_calls += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            mod = getattr(node, "module", "") or ""
            names = [a.name for a in node.names]
            if mod in ("numpy", "scipy", "math") or any(n in ("numpy", "scipy", "math", "Float") for n in names):
                float_imports += 1
    assert (float_consts, float_calls, float_imports) == (0, 0, 0), (
        float_consts, float_calls, float_imports
    )
    return (float_consts, float_calls, float_imports)


def main():
    ast_counts = verify_ast_zero_float()
    summary = {"ast_zero_float": list(ast_counts)}

    # 1. Verify Morotti's p=2 (n<8) and p=3 (n<9) tables of non-p-adic p-vanishing partitions
    morotti_tables = {}
    for p, N in [(2, 8), (3, 9)]:
        non_pa = []
        all_v = []
        for n in range(N):
            sing = [a for a in partitions(n) if is_p_singular(a, p, n)]
            for mu in partitions(n):
                if all(mn_eval(a, mu) == 0 for a in sing):
                    all_v.append(list(mu))
                    if not is_p_adic_type(mu, p, n):
                        non_pa.append(list(mu))
        morotti_tables[str(p)] = {"total": len(all_v), "non_p_adic": non_pa}
    assert morotti_tables["2"]["non_p_adic"] == [[1, 1], [2, 1, 1], [4, 1, 1]]
    assert morotti_tables["3"]["non_p_adic"] == [
        [2, 1], [1, 1, 1], [4, 1], [2, 1, 1, 1],
        [3, 2, 1], [3, 1, 1, 1], [4, 3, 1], [3, 2, 1, 1, 1],
    ]
    summary["morotti_base_tables"] = morotti_tables

    # 2. Verify shifted-beta p-weight criterion for all p in {5,7,11,13}, d1 in {1,2,3}, 0<=c<a0<p
    sb_checked = 0
    for p in [5, 7, 11, 13]:
        for a0 in range(2, min(p, 8)):
            for c in range(0, a0):
                b = a0 - c
                for gamma in partitions(b):
                    has_c = any(g - i == c for i, g in enumerate(gamma, 1))
                    for d1 in [1, 2, 3]:
                        alpha = (d1 * p + c,) + gamma
                        w = p_weight(alpha, p)
                        expected = d1 - 1 if has_c else d1
                        assert w == expected, (p, a0, c, gamma, d1, w, expected)
                        sb_checked += 1
    summary["shifted_beta_checks"] = sb_checked

    # 3. Verify Frobenius-rank-2 generating function K_mu(t,u,z)
    k_checks = 0
    for mu in [(15, 4, 3, 2, 1, 1), (15, 4, 2, 2, 2), (16, 3, 3, 2, 2), (17, 5, 3, 2, 1)]:
        n = sum(mu)
        K = K_coeff(mu, 6, 6, 6)
        for b in range(2, 6):
            for r in range(1, 3):
                for c in range(0, 3):
                    if b + 2 * r + c > 6:
                        continue
                    gamma = (b,) + (2,) * r + (1,) * c
                    exact = mn_eval((n - sum(gamma),) + gamma, mu)
                    t1 = K.get((r + c + 1, r, b - 1), 0)
                    t2 = K.get((r, r + c + 1, b - 1), 0)
                    pred = ((-1) ** (c + 1)) * (t1 - t2)
                    assert exact == pred
                    k_checks += 1
    summary["frob2_gf_checks"] = k_checks

    # 4. Verify Giambelli rectangle formula chi^{(a, 2^s)}(mu) = m_s(m_s - 2) + m_{s+1}
    giambelli_checks = 0
    for s in [2, 3, 4]:
        for ms_v, ms1_v, extra in [(3, 0, ()), (2, 0, (s + 2,)), (2, 0, (s + 2, s + 2)), (1, 1, (s + 2,)), (0, 2, ()), (2, 1, ())]:
            mu = (30,) + extra + (s + 1,) * ms1_v + (s,) * ms_v
            n = sum(mu)
            exact = mn_eval((n - 2 * s,) + (2,) * s, mu)
            assert exact == ms_v * (ms_v - 2) + ms1_v
            giambelli_checks += 1
    summary["giambelli_rect_checks"] = giambelli_checks

    # 5. Exact symbolic verification for a0 = 4 (including p=5 Pieri identity)
    e_21, ms, _ = jt_sympy((2, 1))
    e_22, _, _ = jt_sympy((2, 2))
    e_1111, _, _ = jt_sympy((1, 1, 1, 1))
    m1, m2, m3, m4, m5, m6 = ms[1:7]

    m3_a4 = sp.solve(e_21, m3)[0]
    assert sp.expand(m3_a4 - m1 * (m1 - 2) * (m1 - 4) / 3) == 0
    eq22_a4 = sp.expand(e_22.subs(m3, m3_a4))
    f_a4 = sp.expand(eq22_a4.subs(m2, 0))
    assert sp.expand(eq22_a4 - (m2 * (m2 - 2) + f_a4)) == 0
    disc_a4 = sp.expand(4 * (1 - f_a4))
    assert sp.expand(disc_a4 - (m1**4 - 6 * m1**3 + 9 * m1**2 - 4 * m1 + 4)) == 0
    assert sp.expand((m1**2 - 3 * m1)**2 - disc_a4 - (4 * m1 - 4)) == 0
    assert sp.expand(disc_a4 - (m1**2 - 3 * m1 - 1)**2 - (2 * m1**2 - 10 * m1 + 3)) == 0
    m4_a4 = sp.solve(e_1111, m4)[0]
    summary["a0_4"] = {
        "m3_formula": str(sp.factor(m3_a4)),
        "four_disc": str(disc_a4),
        "upper_diff": "4*m1 - 4",
        "lower_diff": "2*m1**2 - 10*m1 + 3",
    }

    # Verify p=5, a0=4, (m1,m2,m3,m4)=(1,2,1,1) Pieri sum == -2 for ALL (m5, m6) >= 0!
    # Check exact coefficients of chi^{(n-6, 4, 1, 1)} and chi^{(n-7, 3, 1^3)}(mu\{1}) on all sub-multisets of size <= 6
    e_411, _, cf_411 = jt_sympy((4, 1, 1))
    e_3111, _, cf_3111 = jt_sympy((3, 1, 1, 1))
    val_411 = sp.expand(e_411.subs({m1: 1, m2: 2, m3: 1, m4: 1}))
    val_3111_p = sp.expand(e_3111.subs({m1: 0, m2: 2, m3: 1, m4: 1}))
    assert val_411 == m6, val_411
    assert val_3111_p == -2 - m6, val_3111_p
    assert sp.expand(val_411 + val_3111_p) == -2
    # Also verify all 5 partitions have w_5 < d1 for d1=3..12 (n=5*d1+4 >= 19)
    for d1 in range(3, 13):
        n = 5 * d1 + 4
        for g in [(4, 1, 1), (3, 1, 1, 1), (4, 1, 1, 1), (3, 2, 1, 1), (3, 1, 1, 1, 1)]:
            alpha = (n - sum(g),) + g
            assert alpha[0] >= alpha[1] and p_weight(alpha, 5) < d1
    # Verify exact Pieri equality on sample mu's
    for mu in [(7, 4, 3, 2, 2, 1), (6, 6, 4, 3, 2, 2, 1), (7, 6, 4, 3, 2, 2, 1), (5, 7, 4, 3, 2, 2, 1)]:
        n = sum(mu)
        lhs = mn_eval((n - 6, 4, 1, 1), mu) + sum(
            mn_eval((n - sum(g),) + g, mu) for g in [(3, 1, 1, 1), (4, 1, 1, 1), (3, 2, 1, 1), (3, 1, 1, 1, 1)]
        )
        assert lhs == -2
    summary["p5_a4_pieri_sum"] = -2

    # 6. Exact symbolic verification for a0 = 5
    e_3, _, _ = jt_sympy((3,))
    e_211, _, _ = jt_sympy((2, 1, 1))
    m3_a5 = sp.solve(e_3, m3)[0]
    eq22_a5 = sp.expand(e_22.subs(m3, m3_a5))
    m4_a5 = sp.solve(e_211, m4)[0]
    assert sp.expand(6 * e_3 - (6 * m3 + 6 * m2 * (m1 - 1) + m1 * (m1 - 1) * (m1 - 5))) == 0
    assert sp.expand(4 * eq22_a5 - (4 * m2**2 + 4 * (m1**2 - 2 * m1 - 1) * m2 + m1 * (m1 - 1) * (m1 - 2) * (m1 - 5))) == 0
    # Verify a0=5 m1=4 case: 6*m3 + 18*m2 = 12 forces (m2, m3) = (0, 2), killed by chi^{(n-4,2,2)} = -6
    assert sp.expand(6 * e_3.subs(m1, 4)) == 18 * m2 + 6 * m3 - 12
    assert sp.expand(e_22.subs({m1: 4, m2: 0, m3: 2})) == -6
    # Verify a0=5 m1=5 case: (5,0,0) forces m4=0
    assert sp.expand(m4_a5.subs({m1: 5, m2: 0, m3: 0})) == 0
    # Verify exact a0=5 eq_211 polynomial matches paper
    assert sp.expand(e_211 - (m4 + (m1**4 - 10*m1**3 + 31*m1**2 - 30*m1)/8 - m2*(m1**2 - 3*m1 + m2 - 1)/2)) == 0
    summary["a0_5"] = {
        "six_chi3": str(sp.expand(6 * e_3)),
        "four_eq22": str(sp.expand(4 * eq22_a5)),
        "a5_m1_eq4_e22_value": -6,
    }

    # 7. Exact symbolic verification for a0 = 6
    e_31, _, _ = jt_sympy((3, 1))
    e_2111, _, _ = jt_sympy((2, 1, 1, 1))
    e_221, _, _ = jt_sympy((2, 2, 1))
    e_321, _, _ = jt_sympy((3, 2, 1))
    e_222, _, _ = jt_sympy((2, 2, 2))
    e_42, _, _ = jt_sympy((4, 2))
    e_2211, _, _ = jt_sympy((2, 2, 1, 1))

    m4_a6 = sp.solve(e_31, m4)[0]
    m5_a6 = sp.solve(e_2111.subs(m4, m4_a6), m5)[0]
    m3_a6 = sp.solve(e_221.subs(m4, m4_a6).subs(m5, m5_a6), m3)[0]
    e321_clean = sp.together(-e_321.subs(m4, m4_a6).subs(m5, m5_a6).subs(m3, m3_a6))
    num_321, den_321 = sp.fraction(e321_clean)
    assert sp.expand(den_321 - 90 * (m1**2 - 3 * m1 + 2 * m2)**2) == 0
    Q_expected = 45 * m1 * (m1 - 1) * (m1 - 2) * (
        -m1 * (m1 - 6) * (m1 - 3)**2 * (m1**2 - 3 * m1 + 4)
        + 2 * (m1 - 3) * (m1**3 - 11 * m1**2 + 20 * m1 + 8) * m2
        + 4 * (m1 - 6) * (m1 - 3) * m2**2
        - 8 * m2**3
    )
    assert sp.expand(num_321 - Q_expected) == 0

    u, x = sp.symbols("u x")
    Q_factor = sp.expand(Q_expected / (45 * m1 * (m1 - 1) * (m1 - 2)))
    q_u = sp.expand(Q_factor.subs(m2, m1 * (m1 - 3) / 2 - u) / 8)
    q_expected = (
        u**3
        - (m1 - 3) * (m1 + 3) * u**2
        + (m1 - 3) * (5 * m1**2 - 14 * m1 - 2) * u
        - m1 * (m1 - 3)**2 * (m1**2 - 2 * m1 - 4)
    )
    assert sp.expand(q_u - q_expected) == 0
    D_a6 = sp.expand((5 * m1**2 - 14 * m1 - 2)**2 - 2 * m1 * (m1 + 6) * (m1 - 3) * (m1**2 - 2 * m1 - 4))
    D_shift = sp.Poly(sp.expand(D_a6.subs(m1, 7 + x)), x).all_coeffs()
    assert D_shift == [-2, -47, -420, -1734, -3098, -1543]
    assert all(c < 0 for c in D_shift)

    # Check ALL 4 degenerate cases of a0 = 6
    deg_cases = []
    for v1, v2 in [(0, 0), (1, 1), (2, 1), (3, 0)]:
        v4 = int(m4_a6.subs({m1: v1, m2: v2}))
        v5_expr = sp.expand(m5_a6.subs({m1: v1, m2: v2, m4: v4}))
        assert v5_expr == 0
        e222_expr = sp.factor(e_222.subs({m1: v1, m2: v2, m4: v4, m5: 0}))
        e42_expr = sp.factor(e_42.subs({m1: v1, m2: v2, m4: v4, m5: 0}))
        deg_cases.append({"m1": v1, "m2": v2, "m4": v4, "e_222": str(e222_expr), "e_42": str(e42_expr)})

    # Check ALL non-degenerate cases of a0 = 6 with 0 <= m1 <= 6 and sum > 6
    nondeg_killed = []
    for v1 in range(0, 7):
        for v2 in range(0, 60):
            den_v = v1**2 - 3 * v1 + 2 * v2
            if den_v == 0:
                continue
            v4_r = Fraction(int(sp.expand(8 * m4_a6).subs({m1: v1, m2: v2})), 8)
            if v4_r < 0 or v4_r.denominator != 1:
                continue
            v4 = v4_r.numerator
            n3_v = v1 * (v1 - 2) * (v1 - 1) * (v1**2 - 9 * v1 + 2 * v2 + 18)
            d3_v = 3 * den_v
            v3_r = Fraction(n3_v, d3_v)
            if v3_r < 0 or v3_r.denominator != 1:
                continue
            v3 = v3_r.numerator
            v5_expr = m5_a6.subs({m1: v1, m2: v2, m3: v3, m4: v4})
            if v5_expr < 0 or not v5_expr.is_integer:
                continue
            v5 = int(v5_expr)
            s = v1 + 2 * v2 + 3 * v3 + 4 * v4 + 5 * v5
            if s <= 6:
                continue
            subs = {m1: v1, m2: v2, m3: v3, m4: v4, m5: v5}
            v_222 = int(e_222.subs(subs))
            v_42 = int(e_42.subs(subs))
            assert v_222 != 0 or v_42 != 0
            killer = "(n-6,2,2,2)" if v_222 != 0 else "(n-6,4,2)"
            kval = v_222 if v_222 != 0 else v_42
            nondeg_killed.append({
                "m": [v1, v2, v3, v4, v5], "sum": s, "killer": killer, "value": kval
            })
    assert len(nondeg_killed) == 18
    summary["a0_6"] = {
        "D_shift_coeffs": [int(c) for c in D_shift],
        "degenerate_cases": deg_cases,
        "nondeg_killed_count": len(nondeg_killed),
        "nondeg_killed": nondeg_killed,
    }

    # 8. Exhaustive Murnaghan-Nakayama verification for p=5 (n<=20) and p=7 (n<=16)
    mn_sweep = {}
    for p, max_n in [(5, 20), (7, 16)]:
        tot_non_pa = 0
        for n in range(1, max_n + 1):
            a0 = n % p
            d1 = n // p
            if a0 < 2:
                continue
            cands = [
                mu for mu in partitions(n)
                if not is_p_adic_type(mu, p, n)
                and sum(c for c in mu if c >= p) < d1 * p
                and sum(c for c in mu if c < a0) > a0
            ]
            if not cands:
                continue
            sing = [a for a in partitions(n) if p_weight(a, p) < d1]
            for mu in cands:
                assert any(mn_eval(a, mu) != 0 for a in sing), (p, n, mu)
                tot_non_pa += 1
        mn_sweep[str(p)] = {"max_n": max_n, "candidates_killed": tot_non_pa}
    summary["exhaustive_mn_sweep"] = mn_sweep

    # 9. Verify exact p=5, n=19..29 and p=7, n=17..20 hook+near-hook check
    # 9. Verify exact piecewise near-hook weight formula (including a0=2, r=1 -> d1-2!)
    assert p_weight((6, 2, 1, 1, 1, 1), 5) == 0
    nh_weight_checks = 0
    for p in [5, 7, 11]:
        for a0 in range(2, p):
            for d1 in [1, 2, 3]:
                n = d1 * p + a0
                for b in range(2, n - 1):
                    r = b % p
                    if r == a0 - 1 or r >= a0 + 1:
                        w = p_weight((n - b, 2) + (1,) * (b - 2), p)
                        exp_w = d1 - 2 if (a0 == 2 and r == 1) else d1 - 1
                        assert w == exp_w, (p, a0, d1, b, w, exp_w)
                        nh_weight_checks += 1
    summary["near_hook_weight_checks"] = nh_weight_checks

    # 10. Verify extended formal series F_mu(t) = (1-t)*H_mu(t) + m1*t*H_{mu'}(t) factorization
    def ext_F(mu, max_deg):
        prod_p = [0] * (max_deg + 1)
        prod_p[0] = 1
        for c in mu:
            for i in range(max_deg, c - 1, -1):
                prod_p[i] -= prod_p[i - c]
        m1v = mu.count(1)
        hp = [0] * (max_deg + 1)
        if m1v >= 1:
            idx = mu.index(1)
            mu_p = mu[:idx] + mu[idx + 1:]
            pp = [0] * (max_deg + 1)
            pp[0] = 1
            for c in mu_p:
                for i in range(max_deg, c - 1, -1):
                    pp[i] -= pp[i - c]
            hp[0] = pp[0]
            for i in range(1, max_deg + 1):
                hp[i] = hp[i - 1] + pp[i]
        return [prod_p[i] + (m1v * hp[i - 1] if i >= 1 else 0) for i in range(max_deg + 1)]

    F_mu = ext_F((9, 5, 1), 14)
    F_nu = ext_F((9, 1), 14)
    assert all(F_mu[i] == F_nu[i] - (F_nu[i - 5] if i >= 5 else 0) for i in range(15))
    assert F_nu[0] == 1 and F_nu[5] == 1 and F_mu[5] == 0
    # Verify exact empty-partition case mu = (5), mu_{!=0} = ()
    F_5 = ext_F((5,), 10)
    F_e = ext_F((), 10)
    assert all(F_5[i] == F_e[i] - (F_e[i - 5] if i >= 5 else 0) for i in range(11))
    summary["extended_F_verified"] = True

    # 11. Verify exact m2 bounds from m4 >= 0 for a0=6, 0<=m1<=6
    a6_m2_ranges = {}
    for v1 in range(7):
        good = [v2 for v2 in range(30) if int(sp.expand(8 * m4_a6).subs({m1: v1, m2: v2})) >= 0]
        a6_m2_ranges[str(v1)] = [min(good), max(good)]
    assert a6_m2_ranges == {
        "0": [0, 3], "1": [0, 1], "2": [0, 2], "3": [0, 3],
        "4": [1, 6], "5": [1, 12], "6": [0, 21],
    }
    summary["a0_6"]["m2_ranges"] = a6_m2_ranges

    out_path = Path(__file__).resolve().parent / "results" / "summary.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("verify_zero_float.py PASSED ALL CHECKS!")
    print("  AST zero-float:", ast_counts)
    print("  shifted_beta_checks:", sb_checked)
    print("  frob2_gf_checks:", k_checks)
    print("  giambelli_rect_checks:", giambelli_checks)
    print("  a0_6 nondeg killed:", len(nondeg_killed))
    print("  exhaustive_mn_sweep:", mn_sweep)


if __name__ == "__main__":
    main()
