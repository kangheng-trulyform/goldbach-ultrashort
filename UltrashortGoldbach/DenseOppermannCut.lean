import Mathlib

-- child 1 zh: 带弱密度的 Oppermann：对充分大的 x，区间 (x - ⌊√x⌋/4, x] 中至少有 c√x/(log x)^A 个素数。
-- child 1 en: Oppermann with weak density: for large x, (x - floor(sqrt x)/4, x] contains at least c sqrt(x)/(log x)^A primes.
-- child 2 zh: Li（arXiv:2407.05651，定理 1.1）的弱化：对任意 A，存在 ε ∈ (0, 1/2000]，使 [N,2N] 中使 [n, n + ⌊n^(1/21.5+ε)⌋] 无素数的 n 至多 C N/(log N)^A 个。
-- child 2 en: Weakened Li (arXiv:2407.05651, Thm 1.1): for every A there is eps in (0, 1/2000] such that at most C N/(log N)^A of the n in [N,2N] have no prime in [n, n + floor(n^(1/21.5+eps))].

namespace UltrashortCutAux

noncomputable def width (y : ℕ) : ℕ :=
  Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075))

noncomputable def shortLen (ε : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 21.5 + ε))

noncomputable def badStarts (ε : ℝ) (B : ℕ) : Finset ℕ :=
  (Finset.Icc B (2 * B)).filter (fun n =>
    (Finset.Icc n (n + shortLen ε n)).filter Nat.Prime = ∅)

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
  have hne : (Finset.Icc (y - q) (y - q + shortLen ε (y - q))).filter Nat.Prime ≠ ∅ := by
    intro hbad
    exact hmE (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmlo, by omega⟩, hbad⟩)
  obtain ⟨p, hpmem⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Finset.mem_filter, Finset.mem_Icc] at hpmem
  obtain ⟨⟨hmp, hpm⟩, hpP⟩ := hpmem
  have hα : (0 : ℝ) ≤ (1 : ℝ) / 21.5 + ε := by positivity
  have hm2B : ((y - q : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by
    exact_mod_cast (by omega : y - q ≤ 2 * B)
  have hpow : ((y - q : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) :=
    (Real.rpow_le_rpow (by positivity) hm2B hα).trans hshort
  have hlen : shortLen ε (y - q) ≤ width y := Nat.floor_le_floor hpow
  refine ⟨p, q, hpP, hqP, by omega, by omega, by omega, by omega, by omega⟩

theorem log_two_mul_le (X : ℝ) (hX : 2 ≤ X) : Real.log (2 * X) ≤ 2 * Real.log X := by
  rw [Real.log_mul (by norm_num) (by linarith only [hX])]
  have := Real.log_le_log (by norm_num) hX
  linarith only [this]

/-- Final comparison of the two counts. -/
theorem count_compare (A : ℕ) (c C L Bm : ℝ) (hL : 0 < L)
    (hB : 0 < Bm) (hkey : C * 6 ^ (A + 1) < c * L) :
    C * Bm / (L / 3) ^ (A + 1) < c * Bm / (2 * (2 * L) ^ A) := by
  have hu : 0 < L ^ A := pow_pos hL A
  have ht : (0 : ℝ) < 3 ^ (A + 1) := by positivity
  have h1 : (L / 3) ^ (A + 1) = L ^ A * L / 3 ^ (A + 1) := by
    rw [div_pow, pow_succ]
  have h2 : 2 * (2 * L) ^ A = 2 ^ (A + 1) * L ^ A := by
    rw [mul_pow, pow_succ]; ring
  have h6 : (6 : ℝ) ^ (A + 1) = 2 ^ (A + 1) * 3 ^ (A + 1) := by
    rw [← mul_pow]; norm_num
  rw [h1, h2, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < Bm * L ^ A / 3 ^ (A + 1) := by positivity
  have hm := mul_lt_mul_of_pos_right hkey hpos
  rw [h6] at hm
  have e1 : C * Bm * (2 ^ (A + 1) * L ^ A) =
      C * (2 ^ (A + 1) * 3 ^ (A + 1)) * (Bm * L ^ A / 3 ^ (A + 1)) := by
    field_simp
  have e2 : c * Bm * (L ^ A * L / 3 ^ (A + 1)) = c * L * (Bm * L ^ A / 3 ^ (A + 1)) := by
    ring
  rw [e1, e2]
  exact hm

end UltrashortCutAux

namespace UltrashortCutAux

set_option maxHeartbeats 1000000 in
/-- One window at scale `X`, from explicit largeness facts. -/
theorem hit_of_largeness (A : ℕ) (c : ℝ) (hc : 0 < c) (x₀ : ℕ)
    (hT1 : ∀ x : ℕ, x₀ ≤ x → c * Real.sqrt x / (Real.log x) ^ A ≤
      (((Finset.Ioc (x - Nat.sqrt x / 4) x).filter Nat.Prime).card : ℝ))
    (ε : ℝ) (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) (N₀ : ℕ)
    (hLi : ∀ N : ℕ, N₀ ≤ N → ((badStarts ε N).card : ℝ) ≤ C * N / (Real.log N) ^ (A + 1))
    (X y : ℕ) (hXy : X ≤ y) (hwin : y + width y ≤ 2 * X)
    (F1 : 2 * x₀ + 16 ≤ X) (F2 : N₀ * N₀ ≤ X) (F3 : 6 ≤ Real.log X)
    (F4 : C * 6 ^ (A + 1) < c * Real.log X)
    (F5 : 16 * (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ Real.sqrt X)
    (F6 : 2 * (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) ≤ (X : ℝ) ^ ((26 : ℝ) / 1075)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 < q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧
      y ≤ p + q ∧ p + q ≤ y + width y := by
  classical
  obtain ⟨B, hBdef⟩ : ∃ B, B = Nat.sqrt X := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = width y := ⟨_, rfl⟩
  rw [← hBdef, ← hWdef]
  -- integer facts about B
  have hB4 : 4 ≤ B := by rw [hBdef]; exact Nat.le_sqrt.mpr (by omega)
  have hBB : B * B ≤ X := by rw [hBdef]; exact Nat.sqrt_le X
  have hXB : X < (B + 1) * (B + 1) := by rw [hBdef]; exact Nat.lt_succ_sqrt X
  have h4B : 4 * B ≤ X := by nlinarith only [hB4, hBB]
  have hN₀ : N₀ ≤ B := by rw [hBdef]; exact Nat.le_sqrt.mpr F2
  -- real facts
  have hXr : (16 : ℝ) ≤ X := by exact_mod_cast (by omega : 16 ≤ X)
  have hX0 : (0 : ℝ) < X := by linarith only [hXr]
  have hX1 : (1 : ℝ) ≤ X := by linarith only [hXr]
  have hy2 : (y : ℝ) ≤ 2 * X := by exact_mod_cast (by omega : y ≤ 2 * X)
  have hyr : (X : ℝ) ≤ y := by exact_mod_cast hXy
  have hBle : (B : ℝ) ≤ Real.sqrt X := by rw [hBdef]; exact Real.nat_sqrt_le_real_sqrt
  have hBgt : Real.sqrt X < B + 1 := by rw [hBdef]; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hB4r : (4 : ℝ) ≤ B := by exact_mod_cast hB4
  have hBhalf : Real.sqrt X / 2 ≤ B := by linarith only [hBgt, hB4r]
  have hL : 0 < Real.log X := by linarith only [F3]
  -- the window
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
  have hW4 : 4 * W ≤ B := by
    have : (4 * W : ℝ) ≤ B := by linarith only [hWr, F5, hBhalf]
    exact_mod_cast this
  have hy3 : 2 * B + 3 ≤ y := by omega
  -- the large-prime interval
  obtain ⟨b, hbdef⟩ : ∃ b, b = y - B := ⟨_, rfl⟩
  have hb4 : X ≤ 4 * b := by omega
  have hb0 : x₀ ≤ b := by omega
  have hbX : b ≤ 2 * X := by omega
  have hsb : Nat.sqrt b ≤ 2 * B + 1 := by
    have : Nat.sqrt b < 2 * B + 2 :=
      Nat.sqrt_lt.mpr (by nlinarith only [hXB, hbX])
    omega
  have hsub : (Finset.Ioc (b - Nat.sqrt b / 4) b).filter Nat.Prime ⊆ largeCands B W y := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    simp only [largeCands, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, hp.2⟩
  have hT := hT1 b hb0
  have hQge : c * Real.sqrt b / (Real.log b) ^ A ≤ ((largeCands B W y).card : ℝ) :=
    hT.trans (by exact_mod_cast Finset.card_le_card hsub)
  -- lower bound for the large-prime count
  have hbr4 : (X : ℝ) ≤ 4 * b := by exact_mod_cast hb4
  have hbr : (b : ℝ) ≤ 2 * X := by exact_mod_cast hbX
  have hb1 : (1 : ℝ) < b := by linarith only [hbr4, hXr]
  have hsqb : (B : ℝ) / 2 ≤ Real.sqrt b := by
    have hsq : ((B : ℝ) / 2) ^ 2 ≤ b := by
      have : ((B * B : ℕ) : ℝ) ≤ X := by exact_mod_cast hBB
      push_cast at this
      nlinarith only [this, hbr4]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hlb0 : 0 < Real.log b := Real.log_pos hb1
  have hlb : Real.log b ≤ 2 * Real.log X :=
    (Real.log_le_log (by positivity) hbr).trans (log_two_mul_le X (by linarith only [hXr]))
  have hpowb : (Real.log b) ^ A ≤ (2 * Real.log X) ^ A := pow_le_pow_left₀ hlb0.le hlb A
  have hQ : c * B / (2 * (2 * Real.log X) ^ A) ≤ ((largeCands B W y).card : ℝ) := by
    refine le_trans ?_ hQge
    have e : c * B / (2 * (2 * Real.log X) ^ A) = c * (B / 2) / (2 * Real.log X) ^ A := by
      field_simp
    rw [e]
    calc c * ((B : ℝ) / 2) / (2 * Real.log X) ^ A
        ≤ c * ((B : ℝ) / 2) / (Real.log b) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpowb
      _ ≤ c * Real.sqrt b / (Real.log b) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqb hc.le) (by positivity)
  -- upper bound for the exceptional starts
  have hE := hLi B hN₀
  have hBpos : (0 : ℝ) < B := by linarith only [hB4r]
  have hlogB : Real.log X / 3 ≤ Real.log B := by
    have h1 : Real.log (Real.sqrt X / 2) ≤ Real.log B :=
      Real.log_le_log (by positivity) hBhalf
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hX0.le] at h1
    have h2 := Real.log_two_lt_d9
    linarith only [h1, h2, F3]
  have hlogB3 : (Real.log X / 3) ^ (A + 1) ≤ (Real.log B) ^ (A + 1) :=
    pow_le_pow_left₀ (by positivity) hlogB (A + 1)
  have hE' : ((badStarts ε B).card : ℝ) ≤ C * B / (Real.log X / 3) ^ (A + 1) :=
    hE.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogB3)
  have hcmp := count_compare A c C (Real.log X) B hL hBpos F4
  have hEQ : (badStarts ε B).card < (largeCands B W y).card := by
    have : ((badStarts ε B).card : ℝ) < ((largeCands B W y).card : ℝ) := by
      linarith only [hE', hcmp, hQ]
    exact_mod_cast this
  -- short-window condition
  have hα0 : (0 : ℝ) ≤ (1 : ℝ) / 21.5 + ε := by positivity
  have hshort : ((2 * B : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) := by
    have h1 : ((2 * B : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; push_cast; linarith only [hBle]
    have h2 : ((2 * B : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤
        (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 21.5 + ε) :=
      Real.rpow_le_rpow (by positivity) h1 hα0
    have h3 : (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 21.5 + ε) =
        (2 : ℝ) ^ ((1 : ℝ) / 21.5 + ε) * (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX0.le]
      ring_nf
    have h4 : (2 : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ 2 := by
      have hle : (1 : ℝ) / 21.5 + ε ≤ 1 := by
        have : ε ≤ 1 / 2 := by
          by_contra hcon
          push Not at hcon
          have h6 : (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) ≥ (X : ℝ) ^ ((26 : ℝ) / 1075) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith only [hcon])
          have h7 : 0 < (X : ℝ) ^ ((26 : ℝ) / 1075) := by positivity
          linarith only [F6, h6, h7]
        norm_num; linarith only [this]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have h5 : 0 ≤ (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) := by positivity
    have h8 : (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ (y : ℝ) ^ ((26 : ℝ) / 1075) :=
      Real.rpow_le_rpow hX0.le hyr hc0
    rw [h3] at h2
    linarith only [h2, mul_le_mul_of_nonneg_right h4 h5, F6, h8]
  rw [hWdef] at hEQ hW4 ⊢
  exact pigeonhole_hit ε hε B y hEQ (by omega) (by omega) (by omega) hshort

theorem ev_rpow_ge (e K : ℝ) (he : 0 < e) : ∀ᶠ X : ℕ in Filter.atTop, K ≤ (X : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

theorem ev_log_ge (K : ℝ) : ∀ᶠ X : ℕ in Filter.atTop, K ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

end UltrashortCutAux

theorem UltrashortGoldbach.frozen_of_denseOppermann_li
    (h₁ : ∃ A : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      c * Real.sqrt x / (Real.log x) ^ A ≤
        (((Finset.Ioc (x - Nat.sqrt x / 4) x).filter Nat.Prime).card : ℝ))
    (h₂ : ∀ A : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2000 ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc N (2 * N)).filter (fun n =>
        (Finset.Icc n (n + Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 21.5 + ε)))).filter Nat.Prime = ∅)).card : ℝ)
        ≤ C * N / (Real.log N) ^ A) :
    let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075)); ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → ∃ n : ℕ, y ≤ n ∧ n ≤ y + W y ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧ p ≤ 2 * Nat.sqrt X ∧ p + q = n) := by
  intro W
  obtain ⟨A, c, hc, x₀, hT1⟩ := h₁
  obtain ⟨ε, hε, hε1, C, N₀, hLi⟩ := h₂ (A + 1)
  have hLi' : ∀ N : ℕ, N₀ ≤ N → ((UltrashortCutAux.badStarts ε N).card : ℝ) ≤
      max C 0 * N / (Real.log N) ^ (A + 1) := by
    intro N hN
    refine (hLi N hN).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hgap : (0 : ℝ) < (26 : ℝ) / 1075 - ((1 : ℝ) / 21.5 + ε) / 2 := by
    norm_num; linarith only [hε1]
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      2 * x₀ + 16 ≤ X ∧ N₀ * N₀ ≤ X ∧ 6 ≤ Real.log X ∧
      max C 0 * 6 ^ (A + 1) / c + 1 ≤ Real.log X ∧
      16 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 26 / 1075) ∧
      2 ≤ (X : ℝ) ^ ((26 : ℝ) / 1075 - ((1 : ℝ) / 21.5 + ε) / 2) :=
    (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
    (UltrashortCutAux.ev_log_ge _).and <| (UltrashortCutAux.ev_log_ge _).and <|
    (UltrashortCutAux.ev_rpow_ge _ 16 (by norm_num)).and
    (UltrashortCutAux.ev_rpow_ge _ 2 hgap)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun X hX y hXy hwin => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6⟩ := hX₀ X hX
  have hXpos : (0 : ℝ) < X := by
    have : (16 : ℝ) ≤ X := by exact_mod_cast (by omega : 16 ≤ X)
    linarith only [this]
  have hsplit : ∀ a b : ℝ, (X : ℝ) ^ (a + b) = (X : ℝ) ^ a * (X : ℝ) ^ b :=
    fun a b => Real.rpow_add hXpos a b
  have F4 : max C 0 * 6 ^ (A + 1) < c * Real.log X := by
    have h1 : max C 0 * 6 ^ (A + 1) / c < Real.log X := by linarith only [E4]
    rwa [div_lt_iff₀ hc, mul_comm (Real.log X) c] at h1
  have F5 : 16 * (X : ℝ) ^ ((26 : ℝ) / 1075) ≤ Real.sqrt X := by
    have h : (X : ℝ) ^ ((1 : ℝ) / 2) =
        (X : ℝ) ^ ((26 : ℝ) / 1075) * (X : ℝ) ^ ((1 : ℝ) / 2 - 26 / 1075) := by
      rw [← hsplit]; norm_num
    have hp : 0 ≤ (X : ℝ) ^ ((26 : ℝ) / 1075) := by positivity
    rw [Real.sqrt_eq_rpow, h]
    nlinarith only [mul_le_mul_of_nonneg_left E5 hp]
  have F6 : 2 * (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) ≤ (X : ℝ) ^ ((26 : ℝ) / 1075) := by
    have h : (X : ℝ) ^ ((26 : ℝ) / 1075) = (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) *
        (X : ℝ) ^ ((26 : ℝ) / 1075 - ((1 : ℝ) / 21.5 + ε) / 2) := by
      rw [← hsplit]; ring_nf
    have hp : 0 ≤ (X : ℝ) ^ (((1 : ℝ) / 21.5 + ε) / 2) := by positivity
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left E6 hp]
  obtain ⟨p, q, hp, hq, hq2, hpB, hp2B, hlo, hhi⟩ :=
    UltrashortCutAux.hit_of_largeness A c hc x₀ hT1 ε hε (max C 0) (le_max_right _ _) N₀ hLi'
      X y hXy hwin E1 E2 E3 F4 F5 F6
  have hB4 : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
  exact ⟨p + q, hlo, hhi,
    (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega)), p, q, hp, hq, hpB, hp2B, rfl⟩
