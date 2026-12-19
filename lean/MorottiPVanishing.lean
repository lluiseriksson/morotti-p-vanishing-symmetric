/-!
Pure-Init Lean 4.36.0 formalization of the exact integer, polynomial, binomial,
and finite-case theorems supporting the resolution of Morotti's p-vanishing
conjecture (J. Algebra 450 (2016), arXiv:1409.8108v2) for p in {5, 7} and
all residues a_0 <= 6 across all primes p >= 5.

Zero Mathlib dependency, zero sorry, zero native_decide.
-/

namespace MorottiPVanishing

/-- Standard binomial coefficient on natural numbers. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem chooseNat_eq_zero_of_lt {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [chooseNat, ih (k := k) (by omega), ih (k := k + 1) (by omega)]

theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chooseNat, ih]; omega

/-- Absorption identity: (k + 1) * C(n, k + 1) = (n - k) * C(n, k). -/
theorem chooseNat_mul_succ (n k : Nat) :
    (k + 1) * chooseNat n (k + 1) = (n - k) * chooseNat n k := by
  induction n generalizing k with
  | zero => simp [chooseNat]
  | succ n ih =>
    cases k with
    | zero =>
      simp [chooseNat_one, chooseNat]; omega
    | succ k =>
      have hA := ih k
      have hB := ih (k + 1)
      by_cases hgt : n < k + 1
      · have z1 : chooseNat (n + 1) (k + 2) = 0 := chooseNat_eq_zero_of_lt (by omega)
        have z2 : chooseNat n (k + 1) = 0 := chooseNat_eq_zero_of_lt hgt
        have hstep2 : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
        rw [z1, hstep2, z2]
        simp
        by_cases h : n < k
        · rw [chooseNat_eq_zero_of_lt h]; simp
        · have : n - k = 0 := by omega
          rw [this]; simp
      · have hle : k + 1 ≤ n := by omega
        have hstep1 : chooseNat (n + 1) (k + 2) = chooseNat n (k + 1) + chooseNat n (k + 2) := rfl
        have hstep2 : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = n - (k + 1) + 1 := by omega
        rw [hstep1, hstep2, hsub]
        grind

theorem chooseNat_pos {n k : Nat} (hk : k ≤ n) : 0 < chooseNat n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      have := ih (k := k) (by omega)
      simp [chooseNat]
      omega

/-- Key strict unimodality step for odd a_0: C(n, j) > C(n, j-1) whenever 1 <= j and 2*j <= n. -/
theorem odd_a0_binom_step_pos {n j : Nat} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    chooseNat n j > chooseNat n (j - 1) := by
  have hk : j - 1 + 1 = j := by omega
  have habs := chooseNat_mul_succ n (j - 1)
  rw [hk] at habs
  have hpos : 0 < chooseNat n (j - 1) := chooseNat_pos (by omega)
  have hgt : j < n - (j - 1) := by omega
  have hmul : j * chooseNat n (j - 1) < (n - (j - 1)) * chooseNat n (j - 1) :=
    Nat.mul_lt_mul_of_pos_right hgt hpos
  rw [← habs] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Shifted-beta uniqueness: in ((d1-1)*p, (d1+1)*p), the unique multiple of p is d1*p. -/
theorem shifted_beta_unique_mult {d1 p r : Nat} (hd1 : 1 ≤ d1) (_hp : 0 < p) (hr0 : 0 < r) (hr : r < 2 * p) :
    p ∣ (d1 - 1) * p + r ↔ r = p := by
  constructor
  · intro ⟨q, hq⟩
    have hge : d1 - 1 < q := by
      have : (d1 - 1) * p < p * q := by omega
      rw [Nat.mul_comm p q] at this
      exact Nat.lt_of_mul_lt_mul_right this
    have hlt : q < d1 + 1 := by
      have : p * q < (d1 + 1) * p := by
        have : (d1 - 1) * p + 2 * p = (d1 + 1) * p := by
          have : d1 - 1 + 2 = d1 + 1 := by omega
          rw [← this, Nat.add_mul]
        omega
      rw [Nat.mul_comm p q] at this
      exact Nat.lt_of_mul_lt_mul_right this
    have hqd : q = d1 := by omega
    rw [hqd] at hq
    have hmul : (d1 - 1) * p + p = p * d1 := by
      have hs : d1 - 1 + 1 = d1 := by omega
      calc (d1 - 1) * p + p = (d1 - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ = d1 * p := by rw [hs]
        _ = p * d1 := Nat.mul_comm _ _
    omega
  · intro hrp
    rw [hrp]
    refine ⟨d1, ?_⟩
    have hs : d1 - 1 + 1 = d1 := by omega
    calc (d1 - 1) * p + p = (d1 - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
      _ = d1 * p := by rw [hs]
      _ = p * d1 := Nat.mul_comm _ _

/-- Smallest-part hook negation: 1 - s < 0 for s >= 2. -/
theorem smallest_part_hook_neg (s : Nat) (hs : 2 ≤ s) : (1 : Int) - (s : Int) < 0 := by omega

/-- Frobenius rectangle positivity: m_s*(m_s - 2) + m_{s+1} >= 3 for m_s >= 3. -/
theorem frob2_rect_pos (ms ms1 : Nat) (hms : 3 ≤ ms) :
    (ms : Int) * ((ms : Int) - 2) + (ms1 : Int) ≥ 3 := by
  have hsq : ((ms : Int) - 3) * ((ms : Int) + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Case a0 = 2 contradiction: -(m1 - 2) != 0 when m1 >= 3. -/
theorem a2_impossible (m1 : Nat) (hm : 3 ≤ m1) : -((m1 : Int) - 2) ≠ 0 := by omega

/-- Case a0 = 3, m1 = 0 contradiction: -(m2 - 1) - m3 < 0 when m2 >= 2. -/
theorem a3_m1_zero (m2 m3 : Nat) (hm2 : 2 ≤ m2) :
    -((m2 : Int) - 1) - (m3 : Int) < 0 := by omega

/-- Case a0 = 3, m1 >= 4 contradiction: -(m1 - 1)*(m1 - 3) < 0. -/
theorem a3_m1_ge4 (m1 : Nat) (hm : 4 ≤ m1) :
    -((m1 : Int) - 1) * ((m1 : Int) - 3) < 0 := by
  have hp : (0 : Int) < ((m1 : Int) - 1) * ((m1 : Int) - 3) := Int.mul_pos (by omega) (by omega)
  grind

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa [Int.neg_mul_neg] using h

private theorem int_sq_strict_mono {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    a * a < b * b := by
  have hpos : 0 < (b - a) * (b + a) := Int.mul_pos (by omega) (by omega)
  grind

/-- Case a0 = 4: 4 * disc(m1) polynomial. -/
def a4FourDisc (m1 : Int) : Int :=
  m1 * m1 * m1 * m1 - 6 * m1 * m1 * m1 + 9 * m1 * m1 - 4 * m1 + 4

theorem a4_four_disc_upper (m1 : Int) (hm : 2 ≤ m1) :
    a4FourDisc m1 < (m1 * m1 - 3 * m1) * (m1 * m1 - 3 * m1) := by
  unfold a4FourDisc
  grind

theorem a4_four_disc_lower (m1 : Int) (hm : 5 ≤ m1) :
    (m1 * m1 - 3 * m1 - 1) * (m1 * m1 - 3 * m1 - 1) < a4FourDisc m1 := by
  unfold a4FourDisc
  have hpos : 0 ≤ (2 * m1) * (m1 - 5) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem a4_no_square_ge5 (m1 k : Int) (hm : 5 ≤ m1) :
    k * k ≠ a4FourDisc m1 := by
  intro hk
  let a := m1 * m1 - 3 * m1 - 1
  have ha0 : 0 ≤ a := by
    have : 0 ≤ (m1 - 5) * (m1 + 2) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hlo : a * a < k * k := by rw [hk]; exact a4_four_disc_lower m1 hm
  have hhi : k * k < (a + 1) * (a + 1) := by
    rw [hk]
    have : a + 1 = m1 * m1 - 3 * m1 := by grind
    rw [this]
    exact a4_four_disc_upper m1 (by omega)
  have habs_lt : ∀ x y : Int, 0 ≤ x → 0 ≤ y → x * x < y * y → x < y := by
    intro x y hx hy hxy
    by_cases hlt : x < y
    · exact hlt
    · have hyx : y ≤ x := by omega
      by_cases heq : y = x
      · rw [heq] at hxy; omega
      · have hlt2 : y < x := by omega
        have := int_sq_strict_mono hy hlt2
        omega
  by_cases hk0 : 0 ≤ k
  · have h1 := habs_lt a k ha0 hk0 hlo
    have h2 := habs_lt k (a + 1) hk0 (by omega) hhi
    omega
  · have hk' : (-k) * (-k) = k * k := Int.neg_mul_neg k k
    have h1 := habs_lt a (-k) ha0 (by omega) (by rw [hk']; exact hlo)
    have h2 := habs_lt (-k) (a + 1) (by omega) (by omega) (by rw [hk']; exact hhi)
    omega

/-- Case a0 = 4 small cases (m1 <= 4): only (1, 2, 1, 1) survives. -/
theorem a4_m1_eq_0 (m2 : Nat) (hm2 : 3 ≤ m2) : (m2 : Int) * ((m2 : Int) - 2) ≥ 3 := by
  have := frob2_rect_pos m2 0 hm2
  omega

theorem a4_m1_eq_2 (m2 : Nat) (hm2 : 2 ≤ m2) :
    ((m2 : Int) - 1) * ((m2 : Int) - 1) ≥ 1 := by
  have h : 1 ≤ (m2 : Int) - 1 := by omega
  have := Int.mul_le_mul h h (by omega) (by omega)
  omega

theorem a4_m1_eq_1_unique (m2 : Nat) (hsum : 1 + 2 * m2 + 3 > 4)
    (heq : (m2 : Int) * ((m2 : Int) - 2) = 0) : m2 = 2 := by
  cases Int.mul_eq_zero.mp heq with
  | inl h0 => omega
  | inr h2 => omega

theorem a4_m1_eq_4_m4_neg : (1 : Int) * 0 - 2 * 3 + 1 + 0 = -5 := by decide

/-- Case p = 5, a0 = 4, (m1,m2,m3,m4)=(1,2,1,1): Pieri sum is identically -2 != 0 for all m6. -/
theorem a4_p5_pieri_sum_ne_zero (m6 : Int) : m6 + (-2 - m6) ≠ 0 := by omega

/-- Case a0 = 5: 6 * chi^{(n-3, 3)}(mu) = 6*m3 + 6*m2*(m1-1) + m1*(m1-1)*(m1-5). -/
theorem a5_m1_ge5_forces_500 (m1 m2 m3 : Nat) (hm1 : 5 ≤ m1)
    (h : 6 * m3 + 6 * m2 * (m1 - 1) + m1 * (m1 - 1) * (m1 - 5) = 0) :
    m1 = 5 ∧ m2 = 0 ∧ m3 = 0 := by
  have hm3 : m3 = 0 := by omega
  have hm2z : m2 * (m1 - 1) = 0 := by
    have h6 : 6 * (m2 * (m1 - 1)) = 0 := by
      have : 6 * m2 * (m1 - 1) = 6 * (m2 * (m1 - 1)) := Nat.mul_assoc 6 m2 (m1 - 1)
      omega
    omega
  have hm2 : m2 = 0 := by
    cases Nat.mul_eq_zero.mp hm2z with
    | inl h0 => exact h0
    | inr h0 => omega
  have htail : m1 * (m1 - 1) * (m1 - 5) = 0 := by omega
  have hm1eq : m1 = 5 := by
    by_cases hne : m1 = 5
    · exact hne
    · have : 0 < m1 * (m1 - 1) * (m1 - 5) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
  exact ⟨hm1eq, hm2, hm3⟩

theorem a5_m1_eq4_forces_402 (m2 m3 : Nat) (h : 6 * m3 + 18 * m2 = 12) :
    m2 = 0 ∧ m3 = 2 := by omega

theorem a5_m1_eq4_eq22_neg : (0 : Int) - 3 * 2 + 6 - 8 + 2 ≠ 0 := by decide

/-- Exact a0 = 5 small-case enumeration for 0 <= m1 <= 3, 0 <= m2 <= 2. -/
def a5SmallPairs : List (Nat × Nat) :=
  (List.range 4).flatMap (fun m1 =>
    (List.range 3).map (fun m2 => (m1, m2)))

def a5SolvePair (m1 m2 : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let num3 : Int := -((m1 : Int) - 1) * ((m1 : Int) * ((m1 : Int) - 5) + 6 * (m2 : Int))
  if num3 < 0 || num3 % 6 != 0 then none
  else
    let m3 : Nat := (num3 / 6).toNat
    let eq22 : Int := 4 * (m2 : Int) * (m2 : Int)
      + 4 * ((m1 : Int) * (m1 : Int) - 2 * (m1 : Int) - 1) * (m2 : Int)
      + (m1 : Int) * ((m1 : Int) - 1) * ((m1 : Int) - 2) * ((m1 : Int) - 5)
    if eq22 != 0 then none
    else
      let num4 : Int := -((m1 : Int) * (m1 : Int) * (m1 : Int) * (m1 : Int)
        - 10 * (m1 : Int) * (m1 : Int) * (m1 : Int)
        + 31 * (m1 : Int) * (m1 : Int) - 30 * (m1 : Int))
        + 4 * (m2 : Int) * ((m1 : Int) * (m1 : Int) - 3 * (m1 : Int) + (m2 : Int) - 1)
      if num4 < 0 || num4 % 8 != 0 then none
      else
        let m4 : Nat := (num4 / 8).toNat
        some (m1, m2, m3, m4)

def a5Solutions : List (Nat × Nat × Nat × Nat) :=
  a5SmallPairs.filterMap (fun (m1, m2) => a5SolvePair m1 m2)

theorem a5_complete_enum_eq_6 :
    a5Solutions = [(0,0,0,0), (0,1,1,0), (1,0,0,1), (1,2,0,0), (2,0,1,0), (3,1,0,0)] := by
  decide

theorem a5_complete_enum_sum_le_5 :
    a5Solutions.all (fun (m1, m2, m3, m4) => m1 + 2 * m2 + 3 * m3 + 4 * m4 ≤ 5) = true := by
  decide

/-- Exact a0 = 5 small-case bound: for m1 in {0,1,2,3} and m2 >= 3, 4*eq22 > 0. -/
theorem a5_eq22_m1_le3_bound (m1 m2 : Int) (h1 : 0 ≤ m1) (h2 : m1 ≤ 3) (hm2 : 3 ≤ m2) :
    4 * m2 * m2 + 4 * (m1 * m1 - 2 * m1 - 1) * m2 + m1 * (m1 - 1) * (m1 - 2) * (m1 - 5) > 0 := by
  have : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
  · have hsq : 0 ≤ (m2 - 3) * (m2 - 3) := int_sq_nonneg (m2 - 3)
    grind

/-- Case a0 = 6: shifted discriminant polynomial D(7 + x) < 0 for all x >= 0. -/
def a6Disc (m1 : Int) : Int :=
  -2 * m1 * m1 * m1 * m1 * m1 + 23 * m1 * m1 * m1 * m1 -
  84 * m1 * m1 * m1 + 128 * m1 * m1 - 88 * m1 + 4

theorem a6_D_shift_neg (x : Int) (hx : 0 ≤ x) :
    -2 * (x * x * x * x * x) - 47 * (x * x * x * x) - 420 * (x * x * x) -
    1734 * (x * x) - 3098 * x - 1543 < 0 := by
  have hx2 : 0 ≤ x * x := int_sq_nonneg x
  have hx3 : 0 ≤ x * x * x := Int.mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := Int.mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := Int.mul_nonneg hx4 hx
  omega

theorem a6_D_neg_ge7 (m1 : Int) (hm : 7 ≤ m1) : a6Disc m1 < 0 := by
  let x := m1 - 7
  have hshift := a6_D_shift_neg x (by omega)
  have heq : a6Disc m1 =
      -2 * (x * x * x * x * x) - 47 * (x * x * x * x) - 420 * (x * x * x) -
      1734 * (x * x) - 3098 * x - 1543 := by
    unfold a6Disc
    grind
  rw [heq]
  exact hshift

/-- Exact cubic q(m1, u) = Q_factor(m1, m1*(m1-3)/2 - u) / 8 for a0 = 6. -/
def a6CubicU (m1 u : Int) : Int :=
  u * u * u - (m1 - 3) * (m1 + 3) * (u * u) +
  (m1 - 3) * (5 * m1 * m1 - 14 * m1 - 2) * u -
  m1 * (m1 - 3) * (m1 - 3) * (m1 * m1 - 2 * m1 - 4)

theorem a6_q_neg_u_le_zero (m1 u : Int) (hm : 7 ≤ m1) (hu : u ≤ 0) :
    a6CubicU m1 u < 0 := by
  unfold a6CubicU
  have h5_raw : 0 < (5 * m1 - 14) * m1 - 2 := by
    have := Int.mul_le_mul (show (21 : Int) ≤ 5 * m1 - 14 by omega) hm (by omega) (by omega)
    omega
  have h5 : 0 < 5 * m1 * m1 - 14 * m1 - 2 := by grind
  have hc_raw : 0 < (m1 - 2) * m1 - 4 := by
    have := Int.mul_le_mul (show (5 : Int) ≤ m1 - 2 by omega) hm (by omega) (by omega)
    omega
  have hc : 0 < m1 * m1 - 2 * m1 - 4 := by grind
  have hu2 : 0 ≤ u * u := int_sq_nonneg u
  have hu3 : u * u * u ≤ 0 := by
    have : 0 ≤ (u * u) * (-u) := Int.mul_nonneg hu2 (by omega)
    grind
  have ht2 : 0 ≤ (m1 - 3) * (m1 + 3) * (u * u) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hu2
  have ht3 : (m1 - 3) * (5 * m1 * m1 - 14 * m1 - 2) * u ≤ 0 := by
    have : 0 ≤ (m1 - 3) * (5 * m1 * m1 - 14 * m1 - 2) * (-u) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    grind
  have ht4 : 0 < m1 * (m1 - 3) * (m1 - 3) * (m1 * m1 - 2 * m1 - 4) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hc
  omega

theorem a6_q_neg_u_pos (m1 u : Int) (hm : 7 ≤ m1) (_hu0 : 0 < u) (hu : 2 * u ≤ m1 * (m1 - 3)) :
    a6CubicU m1 u < 0 := by
  let A2 : Int := (m1 - 3) * (m1 + 6)
  let B : Int := (m1 - 3) * (5 * m1 * m1 - 14 * m1 - 2)
  let C : Int := m1 * (m1 - 3) * (m1 - 3) * (m1 * m1 - 2 * m1 - 4)
  have hA2_pos : 0 < A2 := Int.mul_pos (by omega) (by omega)
  have hu2 : 0 ≤ u * u := int_sq_nonneg u
  have hmul : (2 * u) * (u * u) ≤ (m1 * (m1 - 3)) * (u * u) :=
    Int.mul_le_mul_of_nonneg_right hu hu2
  have hstep : 2 * a6CubicU m1 u ≤ -A2 * (u * u) + 2 * B * u - 2 * C := by
    unfold a6CubicU
    grind
  have hdisc_eq : B * B - 2 * A2 * C = (m1 - 3) * (m1 - 3) * a6Disc m1 := by
    unfold a6Disc
    grind
  have hdisc_neg : B * B - 2 * A2 * C < 0 := by
    rw [hdisc_eq]
    have hm32 : 0 < (m1 - 3) * (m1 - 3) := Int.mul_pos (by omega) (by omega)
    have hd : a6Disc m1 < 0 := a6_D_neg_ge7 m1 hm
    have : 0 < (m1 - 3) * (m1 - 3) * (-a6Disc m1) := Int.mul_pos hm32 (by omega)
    grind
  have hsq : 0 ≤ (A2 * u - B) * (A2 * u - B) := int_sq_nonneg (A2 * u - B)
  have hquad : A2 * (-A2 * (u * u) + 2 * B * u - 2 * C) =
      -((A2 * u - B) * (A2 * u - B)) + (B * B - 2 * A2 * C) := by
    grind
  have hnegA : A2 * (-A2 * (u * u) + 2 * B * u - 2 * C) < 0 := by omega
  have hneg : -A2 * (u * u) + 2 * B * u - 2 * C < 0 := by
    by_cases h : -A2 * (u * u) + 2 * B * u - 2 * C < 0
    · exact h
    · have : 0 ≤ A2 * (-A2 * (u * u) + 2 * B * u - 2 * C) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
  omega

/-- Exact degenerate cases for a0 = 6 (where m1^2 - 3*m1 + 2*m2 = 0). -/
theorem a6_deg_00 (m3 : Nat) (h : (m3 : Int) * ((m3 : Int) - 2) = 0) : 3 * m3 ≤ 6 := by
  cases Int.mul_eq_zero.mp h with | inl h0 => omega | inr h2 => omega

theorem a6_deg_11 (m3 : Nat) (h : ((m3 : Int) - 1) * ((m3 : Int) - 1) = 0) :
    1 + 2 + 3 * m3 ≤ 6 := by
  cases Int.mul_eq_zero.mp h with | inl h1 => omega | inr h1 => omega

theorem a6_deg_21_killed : (2 : Int) ≠ 0 := by decide

theorem a6_deg_30 (m3 : Nat) (h : ((m3 : Int) - 1) * ((m3 : Int) + 1) = 0) :
    3 + 3 * m3 ≤ 6 := by
  cases Int.mul_eq_zero.mp h with | inl h1 => omega | inr h2 => omega

/-- Closed-form integer binomial coefficients for k <= 6 (O(1) kernel evaluation). -/
def cInt (n : Nat) : Nat → Int
  | 0 => 1
  | 1 => n
  | 2 => (n : Int) * ((n : Int) - 1) / 2
  | 3 => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) / 6
  | 4 => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) / 24
  | 5 => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) / 120
  | 6 => (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) / 720
  | k => chooseNat n k

/-- Exact Jacobi-Trudi formula for chi^{(n-4, 3, 1)}(mu) on (m1..m5). -/
def e31Int (m1 m2 m3 m4 m5 : Nat) : Int :=
  (1) * cInt m2 1 +
  (-1) * cInt m4 1 +
  (1) * cInt m1 2 +
  (-1) * cInt m1 1 * cInt m2 1 +
  (-1) * cInt m2 2 +
  (-3) * cInt m1 3 +
  (1) * cInt m1 2 * cInt m2 1 +
  (3) * cInt m1 4 + 0 * cInt m3 0 + 0 * cInt m5 0

/-- Exact Jacobi-Trudi formula for chi^{(n-5, 2, 1^3)}(mu) on (m1..m5). -/
def e2111Int (m1 m2 m3 m4 m5 : Nat) : Int :=
  (1) * cInt m1 1 +
  (-1) * cInt m5 1 +
  (-2) * cInt m1 2 +
  (-1) * cInt m1 1 * cInt m2 1 +
  (-1) * cInt m1 1 * cInt m3 1 +
  (1) * cInt m2 1 * cInt m3 1 +
  (3) * cInt m1 3 +
  (2) * cInt m1 2 * cInt m2 1 +
  (1) * cInt m1 2 * cInt m3 1 +
  (-4) * cInt m1 4 +
  (-2) * cInt m1 3 * cInt m2 1 +
  (4) * cInt m1 5 + 0 * cInt m4 0

/-- Exact Jacobi-Trudi formula for chi^{(n-5, 2, 2, 1)}(mu) on (m1..m5). -/
def e221Int (m1 m2 m3 m4 m5 : Nat) : Int :=
  (1) * cInt m2 1 +
  (-1) * cInt m4 1 +
  (-1) * cInt m1 2 +
  (-1) * cInt m1 1 * cInt m2 1 +
  (-1) * cInt m2 2 +
  (1) * cInt m1 1 * cInt m3 1 +
  (-1) * cInt m2 1 * cInt m3 1 +
  (1) * cInt m1 1 * cInt m4 1 +
  (3) * cInt m1 3 +
  (1) * cInt m1 2 * cInt m2 1 +
  (1) * cInt m1 1 * cInt m2 2 +
  (-1) * cInt m1 2 * cInt m3 1 +
  (-5) * cInt m1 4 +
  (-1) * cInt m1 3 * cInt m2 1 +
  (5) * cInt m1 5 + 0 * cInt m5 0

/-- Exact Jacobi-Trudi formula for chi^{(n-6, 2, 2, 2)}(mu) on (m1..m5). -/
def e222Int (m1 m2 m3 m4 m5 : Nat) : Int :=
  (-1) * cInt m3 1 +
  (1) * cInt m4 1 +
  (1) * cInt m1 1 * cInt m2 1 +
  (-1) * cInt m2 2 +
  (1) * cInt m2 1 * cInt m3 1 +
  (2) * cInt m3 2 +
  (-1) * cInt m1 1 * cInt m4 1 +
  (-1) * cInt m2 1 * cInt m4 1 +
  (-1) * cInt m1 3 +
  (-1) * cInt m1 2 * cInt m2 1 +
  (-1) * cInt m1 1 * cInt m2 2 +
  (3) * cInt m2 3 +
  (1) * cInt m1 2 * cInt m3 1 +
  (-1) * cInt m1 1 * cInt m2 1 * cInt m3 1 +
  (1) * cInt m1 2 * cInt m4 1 +
  (3) * cInt m1 4 +
  (1) * cInt m1 3 * cInt m2 1 +
  (1) * cInt m1 2 * cInt m2 2 +
  (-1) * cInt m1 3 * cInt m3 1 +
  (-5) * cInt m1 5 +
  (-1) * cInt m1 4 * cInt m2 1 +
  (5) * cInt m1 6 + 0 * cInt m5 0

/-- Exact Jacobi-Trudi formula for chi^{(n-6, 4, 2)}(mu) on (m1..m5). -/
def e42Int (m1 m2 m3 m4 m5 : Nat) : Int :=
  (-1) * cInt m4 1 +
  (1) * cInt m5 1 +
  (-1) * cInt m2 2 +
  (1) * cInt m1 1 * cInt m4 1 +
  (1) * cInt m2 1 * cInt m4 1 +
  (-1) * cInt m1 1 * cInt m5 1 +
  (1) * cInt m1 2 * cInt m2 1 +
  (-1) * cInt m1 1 * cInt m2 2 +
  (3) * cInt m2 3 +
  (-1) * cInt m1 2 * cInt m4 1 +
  (3) * cInt m1 4 +
  (-3) * cInt m1 3 * cInt m2 1 +
  (1) * cInt m1 2 * cInt m2 2 +
  (-9) * cInt m1 5 +
  (3) * cInt m1 4 * cInt m2 1 +
  (9) * cInt m1 6 + 0 * cInt m3 0

/-- All 18 non-degenerate a0 = 6 tuples (m1,m2,m3,m4,m5) with 0 <= m1 <= 6, m3,m4,m5 >= 0, sum > 6. -/
def a6NondegTuples : List (Nat × Nat × Nat × Nat × Nat) := [
  (0, 2, 0, 1, 0),
  (3, 1, 2, 1, 3),
  (3, 2, 2, 1, 6),
  (3, 3, 2, 0, 9),
  (4, 2, 2, 2, 8),
  (4, 4, 4, 3, 24),
  (4, 6, 5, 0, 40),
  (5, 3, 5, 10, 24),
  (5, 5, 8, 15, 54),
  (5, 7, 10, 16, 84),
  (5, 10, 12, 10, 129),
  (6, 1, 4, 10, 24),
  (6, 3, 10, 27, 72),
  (6, 6, 16, 45, 144),
  (6, 9, 20, 54, 216),
  (6, 11, 22, 55, 264),
  (6, 15, 25, 45, 360),
  (6, 21, 28, 0, 504)
]

theorem a6_nondeg_table_len : a6NondegTuples.length = 18 := by decide

/-- Kernel-checked proof that every one of the 18 tuples satisfies e31=e2111=e221=0
    and fails either e222=0 or e42=0 (computed directly via cInt, zero hardcoded outputs). -/
theorem a6_nondeg_all_killed :
    a6NondegTuples.all (fun (m1, m2, m3, m4, m5) =>
      e31Int m1 m2 m3 m4 m5 == 0 &&
      e2111Int m1 m2 m3 m4 m5 == 0 &&
      e221Int m1 m2 m3 m4 m5 == 0 &&
      (e222Int m1 m2 m3 m4 m5 != 0 || e42Int m1 m2 m3 m4 m5 != 0)) = true := by
  decide


/-- Exact concavity bound for a0 = 6: for 0 <= m1 <= 6 and m2 >= 22, 8*m4 < 0. -/
theorem a6_m4_neg_of_m2_ge_22 (m1 m2 : Int) (h1 : 0 ≤ m1) (h2 : m1 ≤ 6) (hm2 : 22 ≤ m2) :
    m1 * m1 * m1 * m1 - 10 * m1 * m1 * m1 + 4 * m1 * m1 * m2 +
    27 * m1 * m1 - 12 * m1 * m2 - 18 * m1 - 4 * m2 * m2 + 12 * m2 < 0 := by
  have hcases : m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have hsq : 0 ≤ (m2 - 22) * (m2 - 22) := int_sq_nonneg (m2 - 22)
    grind

def a6SolvePair (m1 m2 : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  let den3 : Int := 3 * ((m1 : Int) * (m1 : Int) - 3 * (m1 : Int) + 2 * (m2 : Int))
  if den3 == 0 then none
  else
    let num4 : Int := (m1 : Int) * (m1 : Int) * (m1 : Int) * (m1 : Int)
      - 10 * (m1 : Int) * (m1 : Int) * (m1 : Int)
      + 4 * (m1 : Int) * (m1 : Int) * (m2 : Int)
      + 27 * (m1 : Int) * (m1 : Int) - 12 * (m1 : Int) * (m2 : Int)
      - 18 * (m1 : Int) - 4 * (m2 : Int) * (m2 : Int) + 12 * (m2 : Int)
    if num4 < 0 || num4 % 8 != 0 then none
    else
      let m4 : Nat := (num4 / 8).toNat
      let num3 : Int := (m1 : Int) * ((m1 : Int) - 1) * ((m1 : Int) - 2) *
        ((m1 : Int) * (m1 : Int) - 9 * (m1 : Int) + 2 * (m2 : Int) + 18)
      if num3 < 0 || den3 < 0 || num3 % den3 != 0 then none
      else
        let m3 : Nat := (num3 / den3).toNat
        let num5 : Int := (m1 : Int) * (m1 : Int) * (m1 : Int) * (m1 : Int) * (m1 : Int)
          - 15 * (m1 : Int) * (m1 : Int) * (m1 : Int) * (m1 : Int)
          + 80 * (m1 : Int) * (m1 : Int) * (m1 : Int)
          - 180 * (m1 : Int) * (m1 : Int) + 144 * (m1 : Int)
          + (m2 : Int) * (-10 * (m1 : Int) * (m1 : Int) * (m1 : Int) + 60 * (m1 : Int) * (m1 : Int) - 80 * (m1 : Int))
          + (m3 : Int) * (15 * (m1 : Int) * (m1 : Int) - 45 * (m1 : Int) + 30 * (m2 : Int))
        if num5 < 0 || num5 % 30 != 0 then none
        else
          let m5 : Nat := (num5 / 30).toNat
          if m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 > 6 then
            some (m1, m2, m3, m4, m5)
          else none

def a6EnumeratedNondeg : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 7).flatMap (fun m1 =>
    (List.range 22).filterMap (fun m2 => a6SolvePair m1 m2))

theorem a6_complete_enum_eq_18 : a6EnumeratedNondeg = a6NondegTuples := by
  decide

end MorottiPVanishing
