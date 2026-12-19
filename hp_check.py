"""50-digit mpmath cross-check for Morotti p-vanishing algebraic bounds."""
import mpmath as mp

mp.mp.dps = 50


def main():
    # 1. a0 = 4 consecutive-square squeeze: (m1^2 - 3*m1 - 1)^2 < 4*disc(m1) < (m1^2 - 3*m1)^2 for m1 >= 5
    for m1 in range(5, 250):
        x = mp.mpf(m1)
        disc4 = x**4 - 6 * x**3 + 9 * x**2 - 4 * x + 4
        lo = (x**2 - 3 * x - 1) ** 2
        hi = (x**2 - 3 * x) ** 2
        assert lo < disc4 < hi, (m1, lo, disc4, hi)
        s = mp.sqrt(disc4)
        frac = s - mp.floor(s)
        assert frac > mp.mpf("0") and frac < mp.mpf("1")
    # Also verify asymptotic gap s - (m1^2 - 3*m1) -> 0 from below as -2/m1
    x_big = mp.mpf(10**6)
    gap = mp.sqrt(x_big**4 - 6 * x_big**3 + 9 * x_big**2 - 4 * x_big + 4) - (x_big**2 - 3 * x_big)
    assert abs(gap * x_big + 2) < mp.mpf("1e-5")

    # 2. a0 = 6 shifted discriminant D(m1) < 0 and quadratic bound on q(u) for m1 >= 7
    for m1 in range(7, 200):
        x = mp.mpf(m1)
        D = -2 * x**5 + 23 * x**4 - 84 * x**3 + 128 * x**2 - 88 * x + 4
        assert D < 0, (m1, D)
        # Verify q(u) < 0 on u in [0, m1*(m1-3)/2] at the quadratic vertex u_star = B / (2*A)
        A = (x - 3) * (x + 6) / 2
        B = (x - 3) * (5 * x**2 - 14 * x - 2)
        C = x * (x - 3) ** 2 * (x**2 - 2 * x - 4)
        disc = B**2 - 4 * A * C
        assert disc < 0, (m1, disc)
        u_star = B / (2 * A)
        q_max_bound = -A * u_star**2 + B * u_star - C
        assert q_max_bound < 0, (m1, q_max_bound)
        # Also verify exact cubic q(u) at u = u_star is strictly below bound
        q_val = (
            u_star**3
            - (x - 3) * (x + 3) * u_star**2
            + B * u_star
            - C
        )
        assert q_val <= q_max_bound < 0

    # 3. Verify asymptotic leading coefficient of -e_321(m1, t*m1^2) / m1^6 = -(2t - 1)^2*(2t + 1) / 8?
    # Check exact leading term: Q_factor = -m1^6 + 2*m1^4*m2 + 4*m1^2*m2^2 - 8*m2^3 + O(m1^5)
    # Wait: -1 + 2t + 4t^2 - 8t^3 = -(1 - 2t)^2 * (1 + 2t)
    for k in range(0, 11):
        t = mp.mpf(k) / 10
        lhs = -1 + 2 * t + 4 * t**2 - 8 * t**3
        rhs = -((1 - 2 * t) ** 2) * (1 + 2 * t)
        assert abs(lhs - rhs) < mp.mpf("1e-45")
    # Verify exact ratio at t = 0.25 with m1 = 10000:
    x = mp.mpf(10000)
    m2 = x**2 / 4
    Q_fac = (
        -x * (x - 6) * (x - 3) ** 2 * (x**2 - 3 * x + 4)
        + 2 * (x - 3) * (x**3 - 11 * x**2 + 20 * x + 8) * m2
        + 4 * (x - 6) * (x - 3) * m2**2
        - 8 * m2**3
    )
    ratio = Q_fac / x**6
    expected = -((mp.mpf(1) - mp.mpf("0.5")) ** 2) * (mp.mpf(1) + mp.mpf("0.5"))
    assert abs(ratio - expected) < mp.mpf("1e-3")

    print("hp_check.py (50-digit mpmath) PASSED ALL CHECKS!")
    print("  a0=4 gap*m1 at m1=1e6:", mp.nstr(gap * x_big, 12))
    print("  a0=6 D(7):", int(-2 * 7**5 + 23 * 7**4 - 84 * 7**3 + 128 * 7**2 - 88 * 7 + 4))
    print("  a0=6 leading ratio at t=1/4, m1=1e4:", mp.nstr(ratio, 12), "expected:", mp.nstr(expected, 12))


if __name__ == "__main__":
    main()
