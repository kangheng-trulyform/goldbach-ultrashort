import Mathlib

/-!
This research attachment proves two reductions:
* the frozen restricted-hit statement implies an Oppermann-type prime-in-interval statement;
* explicit H1 and H2 analytic hypotheses imply the alternative proposition R with band exponent 53/100 and window exponent 1/40.
It does not prove the frozen statement or establish H1/H2 from Lean.
-/

open Filter

namespace UltrashortRestrictedHitResearch.ConditionalR

noncomputable def bandSize (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((53 : ℝ) / 100))

noncomputable def RWindow (y : ℕ) : ℕ :=
  Nat.floor ((y : ℝ) ^ ((1 : ℝ) / 40))

noncomputable def smallWindow (ε : ℝ) (m : ℕ) : ℕ :=
  Nat.floor ((m : ℝ) ^ ((1 : ℝ) / 21.5 + ε))

noncomputable def largePrimeCandidates (X y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (y - 2 * bandSize X + RWindow y) (y - bandSize X)).filter Nat.Prime

noncomputable def exceptionalStarts (ε : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  let B := bandSize X
  exact (Finset.Icc B (2 * B)).filter (fun m =>
    ((Finset.Icc m (m + smallWindow ε m)).filter Nat.Prime).card = 0)

def RestrictedHit53 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + RWindow y ≤ 2 * X →
    ∃ n : ℕ, y ≤ n ∧ n ≤ y + RWindow y ∧ Even n ∧
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ bandSize X ≤ p ∧
        p ≤ 2 * bandSize X ∧ p + q = n

theorem local_R_of_card_lt
    (ε : ℝ) (X y : ℕ)
    (hEQ : (exceptionalStarts ε X).card < (largePrimeCandidates X y).card)
    (hB3 : 3 ≤ bandSize X)
    (hgeom : 2 * bandSize X ≤ y)
    (hWleB : RWindow y ≤ bandSize X)
    (hQlarge : ∀ q ∈ largePrimeCandidates X y, 2 < q)
    (hshort : ∀ q ∈ largePrimeCandidates X y,
      smallWindow ε (y - q) ≤ RWindow y)
    (hshortCap : ∀ q ∈ largePrimeCandidates X y,
      y - q + smallWindow ε (y - q) ≤ 2 * bandSize X) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 < q ∧ bandSize X ≤ p ∧
      p ≤ 2 * bandSize X ∧ y ≤ p + q ∧ p + q ≤ y + RWindow y := by
  classical
  let Q := largePrimeCandidates X y
  let E := exceptionalStarts ε X
  let f : ℕ → ℕ := fun q => y - q
  have hqle : ∀ q ∈ Q, q ≤ y := by
    intro q hq
    have hmem := (Finset.mem_filter.mp hq).1
    have hupper := (Finset.mem_Icc.mp hmem).2
    have hB : bandSize X ≤ y := by omega
    omega
  have hinj : Set.InjOn f Q := by
    intro q₁ h₁ q₂ h₂ heq
    have h₁le := hqle q₁ h₁
    have h₂le := hqle q₂ h₂
    dsimp [f] at heq
    omega
  have hcard : (Q.image f).card = Q.card := Finset.card_image_iff.mpr hinj
  have hlt : E.card < (Q.image f).card := by
    rw [hcard]
    exact hEQ
  obtain ⟨m, hmQ, hmE⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hmQ
  have hqPrime : Nat.Prime q := (Finset.mem_filter.mp hqQ).2
  have hq2 : 2 < q := hQlarge q hqQ
  have hmlo : bandSize X ≤ y - q := by
    have hmem := (Finset.mem_filter.mp hqQ).1
    have hIcc := Finset.mem_Icc.mp hmem
    have hqle' := hqle q hqQ
    omega
  have hmhi : y - q ≤ 2 * bandSize X := by
    have hmem := (Finset.mem_filter.mp hqQ).1
    have hIcc := Finset.mem_Icc.mp hmem
    have hW := hWleB
    omega
  have hgood : ((Finset.Icc (y - q) (y - q + smallWindow ε (y - q))).filter Nat.Prime).card ≠ 0 := by
    intro hempty
    have hmE' : y - q ∈ E := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hmlo, hmhi⟩, ?_⟩
      simp [hempty]
    exact hmE (by simpa [E] using hmE')
  have hne : ((Finset.Icc (y - q) (y - q + smallWindow ε (y - q))).filter Nat.Prime).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      apply hgood
      simp [he])
  obtain ⟨p, hpMem⟩ := hne
  have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpMem).2
  have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hpMem).1
  have hpLow : bandSize X ≤ p := le_trans hmlo hpIcc.1
  have hpHigh : p ≤ 2 * bandSize X := by
    exact (hpIcc.2.trans (hshortCap q hqQ))
  have hsumLow : y ≤ p + q := by
    omega
  have hsumHigh : p + q ≤ y + RWindow y := by
    have hw := hshort q hqQ
    have hp' := hpIcc.2
    omega
  exact ⟨p, q, hpPrime, hqPrime, hq2, hpLow, hpHigh, hsumLow, hsumHigh⟩
theorem card_filter_Ioc_split (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ioc a c).filter P).card =
      ((Finset.Ioc a b).filter P).card + ((Finset.Ioc b c).filter P).card := by
  classical
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

/-- Chopping: `k` consecutive blocks of length `L`, each with at least `m` elements. -/
theorem card_filter_blocks (P : ℕ → Prop) [DecidablePred P] (a L : ℕ) (m : ℝ) :
    ∀ k : ℕ, (∀ j < k, m ≤ (((Finset.Ioc (a + j * L) (a + (j + 1) * L)).filter P).card : ℝ)) →
      (k : ℝ) * m ≤ (((Finset.Ioc a (a + k * L)).filter P).card : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have hk := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hlast := h k (Nat.lt_succ_self k)
    rw [card_filter_Ioc_split P (b := a + k * L) (by omega)
      (by nlinarith [Nat.zero_le L])]
    push_cast
    nlinarith [hk, hlast]

/-- Literature shape of the BHP / Li (2308.04458, Thm 2) lower bound, restricted to
integer `x` (a weaker statement than the real-variable one in the paper). -/
def H1Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    c * (x : ℝ) ^ ((21 : ℝ) / 40) / Real.log x ≤
      (((Finset.range (x + 1)).filter
        (fun p => Nat.Prime p ∧ (x : ℝ) - (x : ℝ) ^ ((21 : ℝ) / 40) < p)).card : ℝ)

/-- One block: a block of length `L ≥ x^{21/40}` ending at `x ≥ x₀` inherits the H1 bound. -/
theorem block_count_of_H1 (c : ℝ) (x₀ : ℕ)
    (hH1 : ∀ x : ℕ, x₀ ≤ x →
      c * (x : ℝ) ^ ((21 : ℝ) / 40) / Real.log x ≤
        (((Finset.range (x + 1)).filter
          (fun p => Nat.Prime p ∧ (x : ℝ) - (x : ℝ) ^ ((21 : ℝ) / 40) < p)).card : ℝ))
    (x L : ℕ) (hx : x₀ ≤ x) (hLx : L ≤ x) (hL : (x : ℝ) ^ ((21 : ℝ) / 40) ≤ L) :
    c * (x : ℝ) ^ ((21 : ℝ) / 40) / Real.log x ≤
      (((Finset.Ioc (x - L) x).filter Nat.Prime).card : ℝ) := by
  refine (hH1 x hx).trans ?_
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpx, hprime, hreal⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, by omega⟩, hprime⟩
    have hcast : ((x - L : ℕ) : ℝ) = (x : ℝ) - L := by push_cast [hLx]; ring
    have : ((x - L : ℕ) : ℝ) < p := by rw [hcast]; linarith
    exact_mod_cast this)


/-- No prime in `[n, n + n^{1/21.5+ε}]` (real interval), as in Li 2407.05651, Thm 1.1. -/
def NoPrimeShort (ε : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, Nat.Prime p ∧ n ≤ p ∧ (p : ℝ) ≤ n + (n : ℝ) ^ ((1 : ℝ) / 21.5 + ε)

open Classical in
/-- Literature shape of Li 2407.05651, Thm 1.1, with exception exponent `B = 2`,
for one admissible `ε ∈ (0, 1/2000]`. -/
def H2Statement : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2000 ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.Icc N (2 * N)).filter (NoPrimeShort ε)).card : ℝ) ≤
      C * N / (Real.log N) ^ 2

open Classical in
theorem exceptionalStarts_subset (ε : ℝ) (X : ℕ) :
    exceptionalStarts ε X ⊆
      (Finset.Icc (bandSize X) (2 * bandSize X)).filter (NoPrimeShort ε) := by
  classical
  intro m hm
  simp only [exceptionalStarts, Finset.mem_filter] at hm
  obtain ⟨hmI, hcard⟩ := hm
  refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
  rintro ⟨p, hp, hmp, hpreal⟩
  have hfl : p - m ≤ smallWindow ε m := by
    unfold smallWindow
    apply Nat.le_floor
    have : ((p - m : ℕ) : ℝ) = (p : ℝ) - m := by push_cast [hmp]; ring
    rw [this]; linarith
  have hmem : p ∈ (Finset.Icc m (m + smallWindow ε m)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmp, by omega⟩, hp⟩
  rw [Finset.card_eq_zero] at hcard
  rw [hcard] at hmem
  simp at hmem


set_option maxHeartbeats 4000000 in
/-- Deterministic core: for one window `[y, y + RWindow y]` at scale `X`, explicit
largeness conditions on `X` plus the two literature inputs give a restricted hit. -/
theorem hit_of_explicit_largeness (c C ε : ℝ) (x₀ : ℕ) (hc : 0 < c) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2000)
    (hH1 : ∀ x : ℕ, x₀ ≤ x →
      c * (x : ℝ) ^ ((21 : ℝ) / 40) / Real.log x ≤
        (((Finset.range (x + 1)).filter
          (fun p => Nat.Prime p ∧ (x : ℝ) - (x : ℝ) ^ ((21 : ℝ) / 40) < p)).card : ℝ))
    (X y : ℕ)
    (hH2B : ((exceptionalStarts ε X).card : ℝ) ≤
      C * (bandSize X : ℝ) / (Real.log (bandSize X)) ^ 2)
    (hXy : X ≤ y) (hwin : y + RWindow y ≤ 2 * X)
    (F1 : 16 ≤ (X : ℝ) ^ ((53 : ℝ) / 100 - 1 / 40))
    (F2 : 16 ≤ (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40))
    (F3 : 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 40 - 53 / 100 * ((1 : ℝ) / 21.5 + ε)))
    (F4 : 4 ≤ (X : ℝ) ^ (1 - (53 : ℝ) / 100))
    (F5a : 2 * Real.log 2 ≤ 53 / 100 * Real.log X)
    (F5b : 256 * C < c * (53 / 100) ^ 2 * Real.log X)
    (F6 : 4 ≤ (X : ℝ) ^ ((53 : ℝ) / 100))
    (F7 : 2 * x₀ + 16 ≤ X) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 < q ∧ bandSize X ≤ p ∧
      p ≤ 2 * bandSize X ∧ y ≤ p + q ∧ p + q ≤ y + RWindow y := by
  classical
  -- basic sizes
  have hX16 : 16 ≤ X := by omega
  have hu16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hu0 : (0 : ℝ) < X := by linarith only [hu16]
  have hu1 : (1 : ℝ) ≤ X := by linarith only [hu16]
  have hsplit : ∀ a b : ℝ, (X : ℝ) ^ (a + b) = (X : ℝ) ^ a * (X : ℝ) ^ b :=
    fun a b => Real.rpow_add hu0 a b
  have hβω : (X : ℝ) ^ ((53 : ℝ) / 100) =
      (X : ℝ) ^ ((1 : ℝ) / 40) * (X : ℝ) ^ ((53 : ℝ) / 100 - 1 / 40) := by
    rw [← hsplit]; norm_num
  have hβθ : (X : ℝ) ^ ((53 : ℝ) / 100) =
      (X : ℝ) ^ ((21 : ℝ) / 40) * (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40) := by
    rw [← hsplit]; norm_num
  have h1β : (X : ℝ) = (X : ℝ) ^ ((53 : ℝ) / 100) * (X : ℝ) ^ (1 - (53 : ℝ) / 100) := by
    rw [← hsplit]; norm_num
  have huθ1 : (1 : ℝ) ≤ (X : ℝ) ^ ((21 : ℝ) / 40) := Real.one_le_rpow hu1 (by norm_num)
  have huω1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 40) := Real.one_le_rpow hu1 (by norm_num)
  have h2θ : (2 : ℝ) ^ ((21 : ℝ) / 40) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (21 : ℝ) / 40 ≤ 1)
  have h2ω : (2 : ℝ) ^ ((1 : ℝ) / 40) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) / 40 ≤ 1)
  have hy2 : (y : ℝ) ≤ 2 * (X : ℝ) := by
    have : y ≤ 2 * X := by omega
    exact_mod_cast this
  -- the band B
  set B := bandSize X with hBdef
  have hBle : (B : ℝ) ≤ (X : ℝ) ^ ((53 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hBgt : (X : ℝ) ^ ((53 : ℝ) / 100) - 1 < B := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ ((53 : ℝ) / 100))
    simp only [hBdef, bandSize]; linarith only [this]
  -- the window W
  set W := RWindow y with hWdef
  have hWle : (W : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 40) := by
    have h1 : (W : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 40) := Nat.floor_le (by positivity)
    have h2 : (y : ℝ) ^ ((1 : ℝ) / 40) ≤ (2 * (X : ℝ)) ^ ((1 : ℝ) / 40) :=
      Real.rpow_le_rpow (by positivity) hy2 (by norm_num)
    have h3 : (2 * (X : ℝ)) ^ ((1 : ℝ) / 40) =
        (2 : ℝ) ^ ((1 : ℝ) / 40) * (X : ℝ) ^ ((1 : ℝ) / 40) :=
      Real.mul_rpow (by norm_num) hu0.le
    rw [h3] at h2
    linarith only [h1, h2,
      mul_le_mul_of_nonneg_right h2ω (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 40))]
  have hWB2 : (W : ℝ) + 1 ≤ (X : ℝ) ^ ((53 : ℝ) / 100) / 2 := by
    linarith only [hWle, huω1, hβω,
      mul_le_mul_of_nonneg_left F1 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 40))]
  have hWBr : (W : ℝ) < B := by linarith only [hWB2, hBgt]
  have hWB : W ≤ B := by exact_mod_cast hWBr.le
  have hBWr : (X : ℝ) ^ ((53 : ℝ) / 100) / 2 < (B : ℝ) - W := by linarith only [hWB2, hBgt]
  have hB3 : 3 ≤ B := by
    have : (3 : ℝ) < B := by linarith only [hBgt, F6]
    exact_mod_cast this.le
  have h4B : 4 * B ≤ X := by
    have : ((4 * B : ℕ) : ℝ) ≤ X := by
      push_cast
      linarith only [h1β, hBle,
        mul_le_mul_of_nonneg_left F4 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((53 : ℝ) / 100))]
    exact_mod_cast this
  have h2By : 2 * B ≤ y := by omega
  -- block length L and number of blocks k
  set L := ⌈(2 * (X : ℝ)) ^ ((21 : ℝ) / 40)⌉₊ with hLdef
  have h2uθ : (2 * (X : ℝ)) ^ ((21 : ℝ) / 40) =
      (2 : ℝ) ^ ((21 : ℝ) / 40) * (X : ℝ) ^ ((21 : ℝ) / 40) :=
    Real.mul_rpow (by norm_num) hu0.le
  have hL1 : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have hLge : (2 * (X : ℝ)) ^ ((21 : ℝ) / 40) ≤ L := Nat.le_ceil _
  have hL4 : (L : ℝ) ≤ 4 * (X : ℝ) ^ ((21 : ℝ) / 40) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 * (X : ℝ)) ^ ((21 : ℝ) / 40) by positivity)
    rw [← hLdef, h2uθ] at this
    linarith only [this, huθ1,
      mul_le_mul_of_nonneg_right h2θ (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((21 : ℝ) / 40))]
  set lo := y - 2 * B + W with hlodef
  set a := lo - 1 with hadef
  set k := (B - W) / L with hkdef
  have hkL : k * L ≤ B - W := Nat.div_mul_le_self _ _
  have hkL2 : B - W < k * L + L := Nat.lt_div_mul_add (by omega)
  clear_value B W L lo a k
  have hlo2 : X ≤ 2 * lo := by omega
  have hlo8 : 8 ≤ lo := by omega
  -- each block contains at least m0 primes
  set m0 : ℝ := c * (X : ℝ) ^ ((21 : ℝ) / 40) / (4 * Real.log X) with hm0def
  have hlogu : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hm0nn : 0 ≤ m0 := by positivity
  clear_value m0
  have hblock : ∀ j < k, m0 ≤
      (((Finset.Ioc (a + j * L) (a + (j + 1) * L)).filter Nat.Prime).card : ℝ) := by
    intro j hj
    have hjk : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L hj
    have hLj : L ≤ (j + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos j)
    obtain ⟨x, hxdef⟩ : ∃ x, x = a + (j + 1) * L := ⟨_, rfl⟩
    rw [← hxdef]
    have hxy : x ≤ y := by omega
    have hxlo : lo ≤ x := by omega
    have hLx : L ≤ x := by omega
    have hx0 : x₀ ≤ x := by omega
    have hxr : (x : ℝ) ≤ 2 * (X : ℝ) := by
      have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      linarith only [this, hy2]
    have hxr2 : (X : ℝ) ≤ 2 * (x : ℝ) := by
      have : X ≤ 2 * x := by omega
      exact_mod_cast this
    have hxθ : (x : ℝ) ^ ((21 : ℝ) / 40) ≤ L :=
      (Real.rpow_le_rpow (by positivity) hxr (by norm_num)).trans hLge
    have hsub : x - L = a + j * L := by
      have hjL : (j + 1) * L = j * L + L := by ring
      rw [hxdef, hjL, ← add_assoc, Nat.add_sub_cancel]
    have hb := block_count_of_H1 c x₀ hH1 x L hx0 hLx hxθ
    rw [hsub] at hb
    refine le_trans ?_ hb
    have hx1 : (1 : ℝ) < x := by
      have : 1 < x := by omega
      exact_mod_cast this
    have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hx1
    have hlogx2 : Real.log (x : ℝ) ≤ 2 * Real.log X := by
      have h1 : Real.log (x : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by linarith only [hx1]) hxr
      have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log X :=
        Real.log_mul (by norm_num) hu0.ne'
      have h3 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith only [hu16])
      linarith only [h1, h2, h3]
    have hxθ2 : (X : ℝ) ^ ((21 : ℝ) / 40) ≤ 2 * (x : ℝ) ^ ((21 : ℝ) / 40) := by
      have h1 : (X : ℝ) ^ ((21 : ℝ) / 40) ≤ (2 * (x : ℝ)) ^ ((21 : ℝ) / 40) :=
        Real.rpow_le_rpow hu0.le hxr2 (by norm_num)
      have h2 : (2 * (x : ℝ)) ^ ((21 : ℝ) / 40) =
          (2 : ℝ) ^ ((21 : ℝ) / 40) * (x : ℝ) ^ ((21 : ℝ) / 40) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h3 : 0 ≤ (x : ℝ) ^ ((21 : ℝ) / 40) := by positivity
      rw [h2] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right h2θ h3]
    rw [hm0def, div_le_div_iff₀ (by positivity) hlogx]
    have huθnn : 0 ≤ (X : ℝ) ^ ((21 : ℝ) / 40) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hlogx2 (mul_nonneg hc.le huθnn),
      mul_le_mul_of_nonneg_left hxθ2 (mul_nonneg hc.le hlogu.le)]
  have hblocks := card_filter_blocks Nat.Prime a L m0 k hblock
  have hQsub : (Finset.Ioc a (a + k * L)).filter Nat.Prime ⊆ largePrimeCandidates X y := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    simp only [largePrimeCandidates, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, hp.2⟩
  have hQlow : (k : ℝ) * m0 ≤ ((largePrimeCandidates X y).card : ℝ) :=
    hblocks.trans (by exact_mod_cast Finset.card_le_card hQsub)
  -- lower bound for k
  have hk : (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40) / 16 ≤ k := by
    have h1 : ((B - W : ℕ) : ℝ) < ((k : ℝ) + 1) * L := by
      have hkL3 : (k + 1) * L = k * L + L := by ring
      have : B - W < (k + 1) * L := by omega
      exact_mod_cast this
    have h2 : ((B - W : ℕ) : ℝ) = (B : ℝ) - W := by push_cast [hWB]; ring
    rw [h2] at h1
    have huθ0 : 0 < (X : ℝ) ^ ((21 : ℝ) / 40) := by positivity
    have h3 : ((k : ℝ) + 1) * L ≤ ((k : ℝ) + 1) * (4 * (X : ℝ) ^ ((21 : ℝ) / 40)) :=
      mul_le_mul_of_nonneg_left hL4 (by positivity)
    have hs : (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40) < 8 * ((k : ℝ) + 1) := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon huθ0.le
      have hβθ' := hβθ
      linarith only [this, h1, h3, hBWr, hβθ']
    linarith only [hs, F2]
  have hQbig : c * (X : ℝ) ^ ((53 : ℝ) / 100) / (64 * Real.log X) ≤
      ((largePrimeCandidates X y).card : ℝ) := by
    refine le_trans ?_ hQlow
    have : c * (X : ℝ) ^ ((53 : ℝ) / 100) / (64 * Real.log X) =
        (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40) / 16 * m0 := by
      rw [hm0def, hβθ]; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hk hm0nn
  -- upper bound for the exceptional set
  have hlogB : 53 / 100 / 2 * Real.log X ≤ Real.log B := by
    have h1 : (X : ℝ) ^ ((53 : ℝ) / 100) / 2 ≤ B := by linarith only [hBgt, F6]
    have h2 : Real.log ((X : ℝ) ^ ((53 : ℝ) / 100) / 2) ≤ Real.log B :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hu0] at h2
    linarith only [h2, F5a]
  have hlogBpos : 0 < 53 / 100 / 2 * Real.log X := by positivity
  have hEup : ((exceptionalStarts ε X).card : ℝ) ≤
      C * (X : ℝ) ^ ((53 : ℝ) / 100) / (53 / 100 / 2 * Real.log X) ^ 2 := by
    refine hH2B.trans ?_
    calc C * (B : ℝ) / (Real.log B) ^ 2
        ≤ C * (X : ℝ) ^ ((53 : ℝ) / 100) / (Real.log B) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBle hC) (by positivity)
      _ ≤ C * (X : ℝ) ^ ((53 : ℝ) / 100) / (53 / 100 / 2 * Real.log X) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hlogBpos.le hlogB 2)
  have hcmp : C * (X : ℝ) ^ ((53 : ℝ) / 100) / (53 / 100 / 2 * Real.log X) ^ 2 <
      c * (X : ℝ) ^ ((53 : ℝ) / 100) / (64 * Real.log X) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hP : 0 < (X : ℝ) ^ ((53 : ℝ) / 100) := by positivity
    have := mul_lt_mul_of_pos_left F5b (mul_pos hP hlogu)
    linarith only [this]
  have hEQ : (exceptionalStarts ε X).card < (largePrimeCandidates X y).card := by
    have : ((exceptionalStarts ε X).card : ℝ) < ((largePrimeCandidates X y).card : ℝ) := by
      linarith only [hEup, hcmp, hQbig]
    exact_mod_cast this
  -- side conditions of the pigeonhole lemma
  have hQmem : ∀ q ∈ largePrimeCandidates X y, lo ≤ q ∧ q ≤ y - B := by
    intro q hq
    simp only [largePrimeCandidates, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, _⟩ := hq
    constructor <;> omega
  have hα0 : (0 : ℝ) ≤ (1 : ℝ) / 21.5 + ε := by positivity
  have hshort : ∀ q ∈ largePrimeCandidates X y, smallWindow ε (y - q) ≤ RWindow y := by
    intro q hq
    obtain ⟨hq1, _⟩ := hQmem q hq
    have hm : y - q ≤ 2 * B := by omega
    have hmr : ((y - q : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((53 : ℝ) / 100) := by
      have : ((y - q : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hm
      linarith only [this, hBle]
    unfold smallWindow RWindow
    apply Nat.floor_le_floor
    have h1 : ((y - q : ℕ) : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤
        (2 * (X : ℝ) ^ ((53 : ℝ) / 100)) ^ ((1 : ℝ) / 21.5 + ε) :=
      Real.rpow_le_rpow (by positivity) hmr hα0
    have h2 : (2 * (X : ℝ) ^ ((53 : ℝ) / 100)) ^ ((1 : ℝ) / 21.5 + ε) =
        (2 : ℝ) ^ ((1 : ℝ) / 21.5 + ε) *
          (X : ℝ) ^ ((53 : ℝ) / 100 * ((1 : ℝ) / 21.5 + ε)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hu0.le]
    have h3 : (2 : ℝ) ^ ((1 : ℝ) / 21.5 + ε) ≤ 2 := by
      have : (1 : ℝ) / 21.5 + ε ≤ 1 := by norm_num; linarith only [hε1]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) this
    have h4 : (X : ℝ) ^ ((1 : ℝ) / 40) =
        (X : ℝ) ^ ((53 : ℝ) / 100 * ((1 : ℝ) / 21.5 + ε)) *
          (X : ℝ) ^ ((1 : ℝ) / 40 - 53 / 100 * ((1 : ℝ) / 21.5 + ε)) := by
      rw [← hsplit]; ring_nf
    have h5 : (X : ℝ) ^ ((1 : ℝ) / 40) ≤ (y : ℝ) ^ ((1 : ℝ) / 40) :=
      Real.rpow_le_rpow hu0.le (by exact_mod_cast hXy) (by norm_num)
    have h6 : 0 ≤ (X : ℝ) ^ ((53 : ℝ) / 100 * ((1 : ℝ) / 21.5 + ε)) := by positivity
    rw [h2] at h1
    linarith only [h1, h4, h5, mul_le_mul_of_nonneg_right h3 h6,
      mul_le_mul_of_nonneg_left F3 h6]
  have hshortCap : ∀ q ∈ largePrimeCandidates X y,
      y - q + smallWindow ε (y - q) ≤ 2 * bandSize X := by
    intro q hq
    have h1 := hshort q hq
    obtain ⟨hq1, _⟩ := hQmem q hq
    omega
  have hQlarge : ∀ q ∈ largePrimeCandidates X y, 2 < q := by
    intro q hq
    obtain ⟨hq1, _⟩ := hQmem q hq
    omega
  rw [hBdef, hWdef]
  exact local_R_of_card_lt ε X y hEQ (by omega) (by omega) (by omega) hQlarge hshort hshortCap

/-- Eventual largeness: every condition `F1`–`F7` holds for all large `X`. -/
theorem eventually_rpow_ge (e K : ℝ) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, K ≤ (X : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

theorem eventually_log_ge (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, K ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

open Classical in
/-- Literature form of H2 applied at `N = bandSize X`: holds for all large `X`. -/
theorem eventually_H2_band (ε C : ℝ) (N₀ : ℕ)
    (hH2 : ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc N (2 * N)).filter (NoPrimeShort ε)).card : ℝ) ≤
        C * N / (Real.log N) ^ 2) :
    ∀ᶠ X : ℕ in atTop, ((exceptionalStarts ε X).card : ℝ) ≤
      C * (bandSize X : ℝ) / (Real.log (bandSize X)) ^ 2 := by
  classical
  have hB : Tendsto bandSize atTop atTop := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ ((53 : ℝ) / 100)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_nat_floor_atTop.comp h1
  filter_upwards [hB.eventually_ge_atTop N₀] with X hX
  refine le_trans ?_ (hH2 _ hX)
  exact_mod_cast Finset.card_le_card (exceptionalStarts_subset ε X)

open Classical in
/-- **Conditional reduction.** The two literature inputs imply proposition R
(band `[⌊X^{53/100}⌋, 2⌊X^{53/100}⌋]`, window `⌊y^{1/40}⌋`). -/
theorem RestrictedHit53_of_H1_H2 (h1 : H1Statement) (h2 : H2Statement) :
    RestrictedHit53 := by
  obtain ⟨c, hc, x₀, hH1⟩ := h1
  obtain ⟨ε, hε, hε1, C, N₀, hH2⟩ := h2
  set C' := max C 0 with hC'
  have hH2' : ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc N (2 * N)).filter (NoPrimeShort ε)).card : ℝ) ≤
        C' * N / (Real.log N) ^ 2 := by
    intro N hN
    refine (hH2 N hN).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hgap : (0 : ℝ) < (1 : ℝ) / 40 - 53 / 100 * ((1 : ℝ) / 21.5 + ε) := by
    norm_num; linarith
  have hev : ∀ᶠ X : ℕ in atTop,
      ((exceptionalStarts ε X).card : ℝ) ≤
        C' * (bandSize X : ℝ) / (Real.log (bandSize X)) ^ 2 ∧
      16 ≤ (X : ℝ) ^ ((53 : ℝ) / 100 - 1 / 40) ∧
      16 ≤ (X : ℝ) ^ ((53 : ℝ) / 100 - 21 / 40) ∧
      2 ≤ (X : ℝ) ^ ((1 : ℝ) / 40 - 53 / 100 * ((1 : ℝ) / 21.5 + ε)) ∧
      4 ≤ (X : ℝ) ^ (1 - (53 : ℝ) / 100) ∧
      2 * Real.log 2 * (100 / 53) ≤ Real.log X ∧
      (256 * C' + 1) / (c * (53 / 100) ^ 2) ≤ Real.log X ∧
      4 ≤ (X : ℝ) ^ ((53 : ℝ) / 100) ∧
      2 * x₀ + 16 ≤ X :=
    (eventually_H2_band ε C' N₀ hH2').and <|
    (eventually_rpow_ge _ 16 (by norm_num)).and <|
    (eventually_rpow_ge _ 16 (by norm_num)).and <|
    (eventually_rpow_ge _ 2 hgap).and <|
    (eventually_rpow_ge _ 4 (by norm_num)).and <|
    (eventually_log_ge _).and <|
    (eventually_log_ge _).and <|
    (eventually_rpow_ge _ 4 (by norm_num)).and (eventually_ge_atTop _)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨X₀, fun X hX y hXy hwin => ?_⟩
  obtain ⟨hB2, F1, F2, F3, F4, F5a, F5b, F6, F7⟩ := hX₀ X hX
  have hcpos : 0 < c * (53 / 100 : ℝ) ^ 2 := by positivity
  have F5a' : 2 * Real.log 2 ≤ 53 / 100 * Real.log X := by
    have := mul_le_mul_of_nonneg_left F5a (by norm_num : (0 : ℝ) ≤ 53 / 100)
    linarith only [this]
  have F5b' : 256 * C' < c * (53 / 100) ^ 2 * Real.log X := by
    rw [div_le_iff₀ hcpos] at F5b
    linarith only [F5b]
  obtain ⟨p, q, hp, hq, hq2, hpB, hp2B, hlo, hhi⟩ :=
    hit_of_explicit_largeness c C' ε x₀ hc (le_max_right _ _) hε hε1 hH1 X y hB2
      hXy hwin F1 F2 F3 F4 F5a' F5b' F6 F7
  refine ⟨p + q, hlo, hhi, ?_, p, q, hp, hq, hpB, hp2B, rfl⟩
  have hp2 : p ≠ 2 := by
    intro h
    have : 3 ≤ bandSize X := by
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ ((53 : ℝ) / 100) := F6
      unfold bandSize
      exact Nat.le_floor (by norm_num; linarith only [h4])
    omega
  exact (hp.odd_of_ne_two hp2).add_odd (hq.odd_of_ne_two (by omega))

end UltrashortRestrictedHitResearch.ConditionalR

namespace UltrashortRestrictedHitResearch

noncomputable def width (y : ℕ) : ℕ :=
  Nat.floor ((y : ℝ) ^ ((26 : ℝ) / 1075))

def RestrictedHit : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + width y ≤ 2 * X →
    ∃ n : ℕ, y ≤ n ∧ n ≤ y + width y ∧ Even n ∧
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.sqrt X ≤ p ∧
        p ≤ 2 * Nat.sqrt X ∧ p + q = n

set_option maxHeartbeats 1000000 in
theorem oppermannesque_of_restricted_hit (h : RestrictedHit) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀,
      ∃ q : ℕ, Nat.Prime q ∧ z ≤ q ∧
        q ≤ z + Nat.sqrt z + width (z + 2 * Nat.sqrt z) := by
  obtain ⟨X₀, hhit⟩ := h
  refine ⟨max X₀ 16, ?_⟩
  intro z hz
  let m := Nat.sqrt z
  let y := z + 2 * m
  have hm : 4 ≤ m := by
    dsimp [m]
    have hz16 : 16 ≤ z := le_trans (le_max_right X₀ 16) hz
    exact Nat.le_sqrt.mpr (by nlinarith)
  have hmle : m ≤ z := by
    simpa [m] using Nat.sqrt_le_self z
  have hyge : z ≤ y := by dsimp [y]; omega
  have hylt : y ≤ 2 * z := by
    dsimp [y]
    have hsq : m * m ≤ z := by simpa [m] using Nat.sqrt_le z
    have htwo : 2 * m ≤ m * m := by nlinarith [Nat.mul_le_mul_left m hm]
    have hsmall : 2 * m ≤ z := htwo.trans hsq
    omega
  have hypos : (1 : ℝ) < (y : ℝ) := by
    have hz16 : 16 ≤ z := le_trans (le_max_right X₀ 16) hz
    have hz' : (1 : ℝ) < (z : ℝ) := by
      exact_mod_cast (show 1 < z by omega)
    have hy' : (y : ℝ) = (z : ℝ) + 2 * (m : ℝ) := by simp [y]
    rw [hy']
    linarith
  have hexp : (26 : ℝ) / 1075 ≤ (1 / 2 : ℝ) := by norm_num
  have hrpow : (y : ℝ) ^ ((26 : ℝ) / 1075) ≤ Real.sqrt (y : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hypos) hexp
  have hsqrt : Real.sqrt (y : ℝ) ≤ 2 * (m : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hsquare : z < (m + 1) * (m + 1) := by
        simpa [m] using Nat.lt_succ_sqrt z
      have hsquare' : (z : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 1) := by
        exact_mod_cast hsquare
      have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast hm
      have hy' : (y : ℝ) = (z : ℝ) + 2 * (m : ℝ) := by simp [y]
      rw [hy']
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
  have hwidth : width y ≤ 2 * m := by
    have hreal : (y : ℝ) ^ ((26 : ℝ) / 1075) ≤ (2 * m : ℕ) := by
      exact_mod_cast hrpow.trans hsqrt
    exact Nat.floor_le_of_le hreal
  have hwindow : y + width y ≤ 2 * z := by
    have hfour : 4 * m ≤ z := by
      have hmul : 4 * m ≤ m * m := by nlinarith [Nat.mul_le_mul_left m hm]
      exact hmul.trans (Nat.sqrt_le z)
    change z + 2 * m + width y ≤ 2 * z
    omega
  have hX : X₀ ≤ z := le_trans (le_max_left X₀ 16) hz
  obtain ⟨n, hlow, hhigh, heven, p, q, hp, hq, hsmall, hsmall', hsum⟩ :=
    hhit z hX y hyge hwindow
  change z + 2 * m ≤ n at hlow
  change n ≤ z + 2 * m + width y at hhigh
  change m ≤ p at hsmall
  change p ≤ 2 * m at hsmall'
  have hqlo : z ≤ q := by omega
  have hqhi : q ≤ z + m + width y := by omega
  exact ⟨q, hq, hqlo, by simpa [m] using hqhi⟩
