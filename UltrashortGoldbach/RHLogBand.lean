import Mathlib

/-!
Research attachment for the Goldbach desk task `L-goldbach-dyn-ultrashort-restricted-hit`.

The frozen task asks for a restricted Goldbach hit with one prime in the square-root band
`[sqrt X, 2 sqrt X]` in every window `[y, y + y^(26/1075)]`.  This file proves, from two explicit
hypotheses, the same statement with the same window but with the band widened by a factor
`(log X)^3`:

* `VonKochTheta`: `|theta x - x| <= C sqrt x (log x)^2` for large `x`.  Under the Riemann
  Hypothesis this is classical (von Koch 1901; Schoenfeld 1976 gives `C = 1/(8 pi)`).
* `LiAlmostAll`: for some `eps` in `(0, 1/2000]`, all but `O(N / (log N)^2)` integers `n` in
  `[N, 2N]` have a prime in `[n, n + n^(1/21.5 + eps)]` (a weakening of R. Li,
  arXiv:2407.05651, Theorem 1.1, which is unconditional).

Neither hypothesis is proved here, and the frozen statement itself is not proved.
-/

open Filter Asymptotics

namespace UltrashortRestrictedHitRH

/-- Chebyshev's function `theta x = sum of log p over primes p <= x`, on natural numbers. -/
noncomputable def theta (x : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (x + 1), if Nat.Prime k then Real.log k else 0

/-- The RH consequence used as hypothesis (von Koch, Schoenfeld). -/
def VonKochTheta : Prop :=
  ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    |theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

/-- No prime in `[n, n + n^(1/21.5 + eps)]`. -/
def NoPrimeShort (ε : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, Nat.Prime p ∧ n ≤ p ∧ (p : ℝ) ≤ n + (n : ℝ) ^ ((1 : ℝ) / 21.5 + ε)

open Classical in
/-- Weakened form of R. Li, arXiv:2407.05651, Theorem 1.1 (exception exponent 2). -/
def LiAlmostAll : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2000 ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.Icc N (2 * N)).filter (NoPrimeShort ε)).card : ℝ) ≤
      C * N / (Real.log N) ^ 2

/-- The frozen window width. -/
noncomputable def width (y : ℕ) : ℕ :=
  Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075))

/-- The widened band size `floor (sqrt X * (log X)^3)`. -/
noncomputable def band (X : ℕ) : ℕ :=
  Nat.floor (Real.sqrt X * (Real.log X) ^ 3)

/-- The frozen statement with `Nat.sqrt X` replaced by `band X`. -/
def RestrictedHitLogBand : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + width y ≤ 2 * X →
    ∃ n : ℕ, y ≤ n ∧ n ≤ y + width y ∧ Even n ∧
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ band X ≤ p ∧
        p ≤ 2 * band X ∧ p + q = n

/-! ### Theta increments count primes -/

theorem theta_sub_eq (a b : ℕ) (h : a ≤ b) :
    theta b - theta a =
      ∑ k ∈ Finset.Ioc a b, if Nat.Prime k then Real.log k else 0 := by
  unfold theta
  rw [← Finset.sum_Ico_eq_sub _ (by omega : a + 1 ≤ b + 1),
    Finset.Ico_add_one_add_one_eq_Ioc]

theorem theta_sub_le_card_mul_log (a b : ℕ) (h : a ≤ b) :
    theta b - theta a ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log b := by
  rw [theta_sub_eq a b h, ← Finset.sum_filter]
  have hle := Finset.sum_le_card_nsmul ((Finset.Ioc a b).filter Nat.Prime)
    (fun k : ℕ => Real.log k) (Real.log b) (by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
      have hk1 : (0 : ℝ) < k := by
        have : 0 < k := by omega
        exact_mod_cast this
      exact Real.log_le_log hk1 (by exact_mod_cast hk.1.2))
  simpa [nsmul_eq_mul] using hle

/-! ### The pigeonhole step -/

open Classical in
noncomputable def badStarts (ε : ℝ) (B : ℕ) : Finset ℕ :=
  (Finset.Icc B (2 * B)).filter (NoPrimeShort ε)

noncomputable def largeCands (B W y : ℕ) : Finset ℕ :=
  (Finset.Ioc (y - 2 * B + W - 1) (y - B)).filter Nat.Prime

theorem pigeonhole_hit (ε : ℝ) (hε : 0 < ε) (B y : ℕ)
    (hEQ : (badStarts ε B).card < (largeCands B (width y) y).card)
    (hB3 : 3 ≤ B) (hWB : width y ≤ B) (hy : 2 * B + 3 ≤ y)
    (hshort : ((2 * B : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 < q ∧ B ≤ p ∧ p ≤ 2 * B ∧
      y ≤ p + q ∧ p + q ≤ y + width y := by
  classical
  have hqle : ∀ q ∈ largeCands B (width y) y, q ≤ y := by
    intro q hq
    simp only [largeCands, Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have hinj : Set.InjOn (fun q => y - q) (largeCands B (width y) y) := by
    intro q₁ h₁ q₂ h₂ heq
    have := hqle q₁ h₁
    have := hqle q₂ h₂
    simp only at heq
    omega
  have hlt : (badStarts ε B).card <
      ((largeCands B (width y) y).image (fun q => y - q)).card := by
    rw [Finset.card_image_iff.mpr hinj]; exact hEQ
  obtain ⟨m, hmQ, hmE⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hmQ
  have hqQ' := hqQ
  simp only [largeCands, Finset.mem_filter, Finset.mem_Ioc] at hqQ'
  obtain ⟨⟨hq1, hq2⟩, hqP⟩ := hqQ'
  have hmlo : B ≤ y - q := by omega
  have hmhi : y - q + width y ≤ 2 * B := by omega
  have hgood : ¬ NoPrimeShort ε (y - q) := by
    intro hbad
    exact hmE (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmlo, by omega⟩, hbad⟩)
  unfold NoPrimeShort at hgood
  push Not at hgood
  obtain ⟨p, hpP, hmp, hpr⟩ := hgood
  have hα : (0 : ℝ) ≤ (1 : ℝ) / 21.5 + ε := by positivity
  have hm2B : ((y - q : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast (by omega : y - q ≤ 2 * B)
  have hpow : ((y - q : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) :=
    (Real.rpow_le_rpow (by positivity) hm2B hα).trans hshort
  have hdiff : p - (y - q) ≤ width y := by
    unfold width
    apply Nat.le_floor
    have hcast : ((p - (y - q) : ℕ) : ℝ) = (p : ℝ) - ((y - q : ℕ) : ℝ) := by
      push_cast [hmp]; ring
    rw [hcast]
    linarith only [hpr, hpow]
  refine ⟨p, q, hpP, hqP, by omega, by omega, by omega, by omega, by omega⟩



theorem sqrt_two_mul_le (X : ℝ) (hX : 0 ≤ X) : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have := Real.sq_sqrt hX
  nlinarith only [this]

theorem log_two_mul_le (X : ℝ) (hX : 2 ≤ X) : Real.log (2 * X) ≤ 2 * Real.log X := by
  rw [Real.log_mul (by norm_num) (by linarith only [hX])]
  have := Real.log_le_log (by norm_num) hX
  linarith only [this]

/-- Error term of the von Koch bound at any point of `[1, 2X]`. -/
theorem vk_err_le (C : ℝ) (hC : 0 ≤ C) (X : ℝ) (hX : 2 ≤ X) (x : ℕ) (hx1 : 1 ≤ x)
    (hx : (x : ℝ) ≤ 2 * X) :
    C * Real.sqrt x * (Real.log x) ^ 2 ≤ 8 * C * Real.sqrt X * (Real.log X) ^ 2 := by
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hs : Real.sqrt x ≤ 2 * Real.sqrt X :=
    (Real.sqrt_le_sqrt hx).trans (sqrt_two_mul_le X (by linarith only [hX]))
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx0
  have hl : Real.log x ≤ 2 * Real.log X :=
    (Real.log_le_log (by linarith only [hx0]) hx).trans (log_two_mul_le X hX)
  have hl2 : (Real.log x) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
    nlinarith only [hl, hl0]
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hl2' : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  have h1 : C * Real.sqrt x * (Real.log x) ^ 2 ≤ C * (2 * Real.sqrt X) * (Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) hl2'
  have h2 : C * (2 * Real.sqrt X) * (Real.log x) ^ 2 ≤
      C * (2 * Real.sqrt X) * (4 * (Real.log X) ^ 2) :=
    mul_le_mul_of_nonneg_left hl2 (by positivity)
  linarith only [h1, h2]

set_option maxHeartbeats 1000000 in
/-- Deterministic core: one window at scale `X`, given explicit largeness facts. -/
theorem hit_of_largeness (C : ℝ) (hC : 0 ≤ C) (x₀ : ℕ)
    (hVK : ∀ x : ℕ, x₀ ≤ x → |theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2000) (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (N₀ : ℕ)
    (hLi : ∀ N : ℕ, N₀ ≤ N →
      ((badStarts ε N).card : ℝ) ≤ C₂ * N / (Real.log N) ^ 2)
    (X y : ℕ) (hXy : X ≤ y) (hwin : y + width y ≤ 2 * X)
    (G1 : 128 * C ≤ Real.log X) (G2 : 16 * C₂ < Real.log X) (G3 : 2 ≤ Real.log X)
    (G4 : 16 * (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ Real.sqrt X)
    (G5 : 2 * (Real.sqrt X * (Real.log X) ^ 3) ≤ (X : ℝ) ^ ((51 : ℝ) / 100))
    (G6 : 4 * (Real.sqrt X * (Real.log X) ^ 3) ≤ X)
    (G7 : 2 * x₀ + 8 ≤ X) (G8 : (N₀ : ℝ) ≤ Real.sqrt X) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 < q ∧ band X ≤ p ∧ p ≤ 2 * band X ∧
      y ≤ p + q ∧ p + q ≤ y + width y := by
  classical
  -- real-size facts
  have hX8 : 8 ≤ X := by omega
  have hXr : (8 : ℝ) ≤ X := by exact_mod_cast hX8
  have hX0 : (0 : ℝ) < X := by linarith only [hXr]
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hXr]
  have hyr : (X : ℝ) ≤ y := by exact_mod_cast hXy
  have hy2 : (y : ℝ) ≤ 2 * X := by
    have : y ≤ 2 * X := by omega
    exact_mod_cast this
  have hsq1 : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
  have hL : 0 < Real.log X := by linarith only [G3]
  have hL3 : 8 ≤ (Real.log X) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) G3 3
    norm_num at this
    exact this
  have hS8 : 8 * Real.sqrt X ≤ Real.sqrt X * (Real.log X) ^ 3 := by
    nlinarith only [hL3, hsq1]
  -- the band B
  obtain ⟨B, hBdef⟩ : ∃ B, B = band X := ⟨_, rfl⟩
  have hBle : (B : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 3 := by
    rw [hBdef]; exact Nat.floor_le (by positivity)
  have hBgt : Real.sqrt X * (Real.log X) ^ 3 - 1 < B := by
    have := Nat.lt_floor_add_one (Real.sqrt X * (Real.log X) ^ 3)
    rw [hBdef]; unfold band; linarith only [this]
  have hBhalf : Real.sqrt X * (Real.log X) ^ 3 / 2 ≤ B := by
    linarith only [hBgt, hS8, hsq1]
  have hB4 : 4 * Real.sqrt X ≤ B := by linarith only [hBhalf, hS8]
  have hB3 : 3 ≤ B := by
    have : (3 : ℝ) < B := by linarith only [hB4, hsq1]
    exact_mod_cast this.le
  have h4B : 4 * B ≤ X := by
    have : ((4 * B : ℕ) : ℝ) ≤ X := by push_cast; linarith only [hBle, G6]
    exact_mod_cast this
  have hN₀ : N₀ ≤ B := by
    have : (N₀ : ℝ) ≤ B := by linarith only [G8, hB4, hsq1]
    exact_mod_cast this
  -- the window W
  obtain ⟨W, hWdef⟩ : ∃ W, W = width y := ⟨_, rfl⟩
  have hc0 : (0 : ℝ) ≤ (26 : ℝ) / 1075 := by norm_num
  have hWr : (W : ℝ) ≤ 2 * (X : ℝ) ^ ((26 : ℝ) / 1075) := by
    have h1 : (W : ℝ) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) := by
      rw [hWdef]; exact Nat.floor_le (by positivity)
    have h2 : (y : ℝ) ^ ((26 : ℝ) / 1075) ≤ (2 * (X : ℝ)) ^ ((26 : ℝ) / 1075) :=
      Real.rpow_le_rpow (by positivity) hy2 hc0
    have h3 : (2 * (X : ℝ)) ^ ((26 : ℝ) / 1075) =
        (2 : ℝ) ^ ((26 : ℝ) / 1075) * (X : ℝ) ^ ((26 : ℝ) / 1075) :=
      Real.mul_rpow (by norm_num) hX0.le
    have h4 : (2 : ℝ) ^ ((26 : ℝ) / 1075) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (26 : ℝ) / 1075 ≤ 1)
    have h5 : 0 ≤ (X : ℝ) ^ ((26 : ℝ) / 1075) := by positivity
    rw [h3] at h2
    linarith only [h1, h2, mul_le_mul_of_nonneg_right h4 h5]
  have hW4 : 4 * (W : ℝ) ≤ B := by linarith only [hWr, G4, hB4]
  have hWB : W ≤ B := by
    have : (W : ℝ) ≤ B := by linarith only [hW4, hB4, hsq1]
    exact_mod_cast this
  have hy3 : 2 * B + 3 ≤ y := by omega
  -- the large-prime interval (a, b]
  obtain ⟨a, hadef⟩ : ∃ a, a = y - 2 * B + W - 1 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = y - B := ⟨_, rfl⟩
  have hab : a ≤ b := by omega
  have hba : (b : ℝ) - a = (B : ℝ) - W + 1 := by
    have : b = a + (B - W + 1) := by omega
    rw [this]; push_cast [hWB]; ring
  have ha0 : x₀ ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hb0 : x₀ ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have har : (a : ℝ) ≤ 2 * X := by
    have : a ≤ 2 * X := by omega
    exact_mod_cast this
  have hbr : (b : ℝ) ≤ 2 * X := by
    have : b ≤ 2 * X := by omega
    exact_mod_cast this
  have hX2 : (2 : ℝ) ≤ X := by linarith only [hXr]
  have hea := vk_err_le C hC X hX2 a ha1 har
  have heb := vk_err_le C hC X hX2 b hb1 hbr
  have hva := (abs_le.mp (hVK a ha0)).2
  have hvb := (abs_le.mp (hVK b hb0)).1
  have herr : 16 * C * Real.sqrt X * (Real.log X) ^ 2 ≤ (B : ℝ) / 4 := by
    have h1 : 16 * C * Real.sqrt X * (Real.log X) ^ 2 ≤
        Real.log X / 8 * Real.sqrt X * (Real.log X) ^ 2 := by
      have : 16 * C ≤ Real.log X / 8 := by linarith only [G1]
      have hp : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := by positivity
      nlinarith only [this, hp]
    have h2 : Real.log X / 8 * Real.sqrt X * (Real.log X) ^ 2 =
        Real.sqrt X * (Real.log X) ^ 3 / 8 := by ring
    linarith only [h1, h2, hBhalf]
  have hθ : (B : ℝ) / 2 ≤ theta b - theta a := by
    linarith only [hva, hvb, hea, heb, hba, herr, hW4]
  have hcnt := theta_sub_le_card_mul_log a b hab
  have hQeq : (Finset.Ioc a b).filter Nat.Prime = largeCands B W y := by
    rw [largeCands, hadef, hbdef]
  rw [hQeq] at hcnt
  have hlogb0 : 0 < Real.log b := by
    apply Real.log_pos
    have : 1 < b := by omega
    exact_mod_cast this
  have hlogb : Real.log b ≤ 2 * Real.log X :=
    (Real.log_le_log (by positivity) hbr).trans (log_two_mul_le X hX2)
  have hQ : (B : ℝ) / (4 * Real.log X) ≤ ((largeCands B W y).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hQ0 : (0 : ℝ) ≤ ((largeCands B W y).card : ℝ) := by positivity
    nlinarith only [hθ, hcnt, hlogb, hQ0]
  -- the exceptional starts
  have hE := hLi B hN₀
  have hBpos : (0 : ℝ) < B := by linarith only [hB4, hsq1]
  have hlogB : Real.log X / 2 ≤ Real.log B := by
    have h1 : Real.sqrt X ≤ B := by linarith only [hB4, hsq1]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_sqrt hX0.le] at h2
    exact h2
  have hlogB2 : (Real.log X) ^ 2 / 4 ≤ (Real.log B) ^ 2 := by
    have h0 : 0 ≤ Real.log X / 2 := by positivity
    nlinarith only [hlogB, h0]
  have hE' : ((badStarts ε B).card : ℝ) ≤ 4 * C₂ * B / (Real.log X) ^ 2 := by
    refine hE.trans ?_
    rw [div_le_div_iff₀ (by nlinarith only [hlogB2, hL]) (by positivity)]
    have hCB : 0 ≤ C₂ * B := by positivity
    nlinarith only [hlogB2, hCB]
  have hcmp : 4 * C₂ * B / (Real.log X) ^ 2 < (B : ℝ) / (4 * Real.log X) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (B : ℝ) * (Real.log X) ^ 2 := by positivity
    nlinarith only [G2, this, hL, hBpos]
  have hEQ : (badStarts ε B).card < (largeCands B W y).card := by
    have : ((badStarts ε B).card : ℝ) < ((largeCands B W y).card : ℝ) := by
      linarith only [hE', hcmp, hQ]
    exact_mod_cast this
  -- the short-window condition
  have hα0 : (0 : ℝ) ≤ (1 : ℝ) / 21.5 + ε := by positivity
  have hshort : ((2 * B : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) := by
    have h1 : ((2 * B : ℕ) : ℝ) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) := by
      push_cast; linarith only [hBle, G5]
    have h2 : ((2 * B : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤
        ((X : ℝ) ^ ((51 : ℝ) / 100)) ^ ((1 : ℝ) / 21.5 + ε) :=
      Real.rpow_le_rpow (by positivity) h1 hα0
    have h3 : ((X : ℝ) ^ ((51 : ℝ) / 100)) ^ ((1 : ℝ) / 21.5 + ε) =
        (X : ℝ) ^ ((51 : ℝ) / 100 * ((1 : ℝ) / 21.5 + ε)) :=
      (Real.rpow_mul hX0.le _ _).symm
    have h4 : (X : ℝ) ^ ((51 : ℝ) / 100 * ((1 : ℝ) / 21.5 + ε)) ≤
        (X : ℝ) ^ ((26 : ℝ) / 1075) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      norm_num
      linarith only [hε1]
    have h5 : (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) :=
      Real.rpow_le_rpow hX0.le hyr hc0
    rw [h3] at h2
    linarith only [h2, h4, h5]
  rw [hBdef] at hEQ hB3 hWB hy3 hshort
  rw [hWdef] at hEQ hWB
  exact pigeonhole_hit ε hε (band X) y hEQ hB3 hWB hy3 hshort



theorem ev_rpow_ge (e K : ℝ) (he : 0 < e) : ∀ᶠ X : ℕ in atTop, K ≤ (X : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

theorem ev_log_ge (K : ℝ) : ∀ᶠ X : ℕ in atTop, K ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

/-- `2 (log X)^3 ≤ X^(1/100)` eventually. -/
theorem ev_log_cube (K : ℝ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, K * (Real.log X) ^ 3 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).bound
    (show (0 : ℝ) < (1 / (K + 1)) by positivity)
  have hreal : ∀ᶠ x : ℝ in atTop, K * (Real.log x) ^ 3 ≤ x ^ ((1 : ℝ) / 100) := by
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : 0 ≤ x ^ ((1 : ℝ) / 300) := by positivity
    rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg hx0] at hx
    have hc : x ^ ((1 : ℝ) / 100) = (x ^ ((1 : ℝ) / 300)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hx1])]; norm_num
    rw [hc]
    have hK1 : 0 < K + 1 := by linarith only [hK]
    have h1 : (K + 1) * Real.log x ≤ x ^ ((1 : ℝ) / 300) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK1] at hx
      linarith only [hx]
    have h2 : ((K + 1) * Real.log x) ^ 3 ≤ (x ^ ((1 : ℝ) / 300)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h3 : K * (Real.log x) ^ 3 ≤ ((K + 1) * Real.log x) ^ 3 := by
      have hl3 : 0 ≤ (Real.log x) ^ 3 := by positivity
      have : K ≤ (K + 1) ^ 3 := by
        have he : (K + 1) ^ 3 = K ^ 3 + 3 * K ^ 2 + 3 * K + 1 := by ring
        rw [he]
        nlinarith only [pow_pos hK 3, pow_pos hK 2, hK]
      calc K * (Real.log x) ^ 3 ≤ (K + 1) ^ 3 * (Real.log x) ^ 3 :=
            mul_le_mul_of_nonneg_right this hl3
        _ = ((K + 1) * Real.log x) ^ 3 := by ring
    linarith only [h2, h3]
  exact tendsto_natCast_atTop_atTop.eventually hreal

theorem sqrt_eq_rpow_half (X : ℝ) : Real.sqrt X = X ^ ((1 : ℝ) / 2) :=
  Real.sqrt_eq_rpow X

/-- **Main theorem.** Under the von Koch bound (an RH consequence) and Li's almost-all
theorem, the frozen statement holds with band `sqrt X (log X)^3` instead of `sqrt X`. -/
theorem restrictedHitLogBand_of_vonKoch_Li (hVK : VonKochTheta) (hLi : LiAlmostAll) :
    RestrictedHitLogBand := by
  classical
  obtain ⟨C, x₀, hC⟩ := hVK
  obtain ⟨ε, hε, hε1, C₂, N₀, hH2⟩ := hLi
  have hC' : ∀ x : ℕ, x₀ ≤ x →
      |theta x - x| ≤ max C 0 * Real.sqrt x * (Real.log x) ^ 2 := by
    intro x hx
    refine (hC x hx).trans ?_
    have : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
    nlinarith only [this, le_max_left C 0]
  have hH2' : ∀ N : ℕ, N₀ ≤ N →
      ((badStarts ε N).card : ℝ) ≤ max C₂ 0 * N / (Real.log N) ^ 2 := by
    intro N hN
    refine (hH2 N hN).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hev : ∀ᶠ X : ℕ in atTop,
      128 * max C 0 ≤ Real.log X ∧ 16 * max C₂ 0 + 1 ≤ Real.log X ∧ 2 ≤ Real.log X ∧
      16 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 26 / 1075) ∧
      2 * (Real.log X) ^ 3 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) ∧
      2 ≤ (X : ℝ) ^ ((49 : ℝ) / 100) ∧
      2 * x₀ + 8 ≤ X ∧ (N₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    (ev_log_ge _).and <| (ev_log_ge _).and <| (ev_log_ge _).and <|
    (ev_rpow_ge _ 16 (by norm_num)).and <| (ev_log_cube 2 (by norm_num)).and <|
    (ev_rpow_ge _ 2 (by norm_num)).and <| (eventually_ge_atTop _).and
    (ev_rpow_ge _ _ (by norm_num))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨X₀, fun X hX y hXy hwin => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8⟩ := hX₀ X hX
  have hXpos : (0 : ℝ) < X := by
    have : 8 ≤ X := by omega
    have : (8 : ℝ) ≤ X := by exact_mod_cast this
    linarith only [this]
  have hsq : Real.sqrt X = (X : ℝ) ^ ((1 : ℝ) / 2) := sqrt_eq_rpow_half X
  have hsplit : ∀ a b : ℝ, (X : ℝ) ^ (a + b) = (X : ℝ) ^ a * (X : ℝ) ^ b :=
    fun a b => Real.rpow_add hXpos a b
  have hL3 : 0 ≤ (Real.log X) ^ 3 := by
    have : 0 ≤ Real.log X := by linarith only [E3]
    positivity
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have G4 : 16 * (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ Real.sqrt X := by
    have h : (X : ℝ) ^ ((1 : ℝ) / 2) =
        (X : ℝ) ^ ((26 : ℝ) / 1075) * (X : ℝ) ^ ((1 : ℝ) / 2 - 26 / 1075) := by
      rw [← hsplit]; norm_num
    have hp : 0 ≤ (X : ℝ) ^ ((26 : ℝ) / 1075) := by positivity
    rw [hsq, h]
    nlinarith only [mul_le_mul_of_nonneg_left E4 hp]
  have G5 : 2 * (Real.sqrt X * (Real.log X) ^ 3) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) := by
    have h : (X : ℝ) ^ ((51 : ℝ) / 100) =
        (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [← hsplit]; norm_num
    rw [h, ← hsq]
    nlinarith only [mul_le_mul_of_nonneg_left E5 hs0]
  have G6 : 4 * (Real.sqrt X * (Real.log X) ^ 3) ≤ X := by
    have h : (X : ℝ) = (X : ℝ) ^ ((51 : ℝ) / 100) * (X : ℝ) ^ ((49 : ℝ) / 100) := by
      rw [← hsplit]; norm_num
    have hp : 0 ≤ (X : ℝ) ^ ((51 : ℝ) / 100) := by positivity
    have h2 := mul_le_mul_of_nonneg_left E6 hp
    have hSn : 0 ≤ Real.sqrt X * (Real.log X) ^ 3 := by positivity
    linarith only [G5, h2, h, hSn]
  have G8 : (N₀ : ℝ) ≤ Real.sqrt X := by rw [hsq]; exact E8
  obtain ⟨p, q, hp, hq, hq2, hpB, hp2B, hlo, hhi⟩ :=
    hit_of_largeness (max C 0) (le_max_right _ _) x₀ hC' ε hε hε1 (max C₂ 0)
      (le_max_right _ _) N₀ hH2' X y hXy hwin E1 (by linarith only [E2]) E3 G4 G5 G6 E7 G8
  refine ⟨p + q, hlo, hhi, ?_, p, q, hp, hq, hpB, hp2B, rfl⟩
  have hB3 : 3 ≤ band X := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt X := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by
        have : 8 ≤ X := by omega
        have : (8 : ℝ) ≤ X := by exact_mod_cast this
        linarith only [this])
    have hl : (8 : ℝ) ≤ (Real.log X) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) E3 3
      norm_num at this
      exact this
    unfold band
    apply Nat.le_floor
    have : (8 : ℝ) ≤ Real.sqrt X * (Real.log X) ^ 3 := by nlinarith only [hsq1, hl]
    norm_num
    linarith only [this]
  exact (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))

end UltrashortRestrictedHitRH
