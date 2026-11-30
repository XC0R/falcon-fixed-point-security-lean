/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.BBound

/-! # The offset energy below the root, depth by depth

`lvM` … `lvDn`: the quantities of one depth of the check's `lvTerms` (`lvTerms_cons`). For a forest
of nodes at one depth meeting `Nd.Inv` and dominated by the µ pass's entry: `depth_ops` (the
operand recursion: merge errors, executable input errors and operands, exact operands),
`depth_next` (the children's operands and input errors), `depth_layer` (the depth's local errors,
`≤ κ·ℓv`). `forest_le`: the local errors of every node below a forest, `≤ κ·Σ ℓv`.

The `…G` forms state each of these at every size `2^(L+1)`, leaf constant `σq` and SamplerZ range
(the arguments of `check64G`); the statements named above are their Falcon-1024 instances, and
`check64_soundG` uses the `G` forms (at Falcon-512 through `check64_sound512`). -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTDef FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

variable (C : Choices) {f : ℕ}

/-! ## The depth terms of the check -/

section Depth

variable (Θ : Params64)

/-- The quantities of one depth of `lvTerms` (`m`, `cnt`, `cO`, `On`, `O`, `W`, `W0`, `Z`, `Ep`,
`Mg`, `√(cnt·m)`, `Δ′`, `X`, `ℓv`, the next `Δ`). -/
def lvM (d : ℕ) : ℚ := 2 ^ (10 - d)

def lvCnt (d : ℕ) : ℚ := 2 ^ d

def lvCO (d : ℕ) : ℚ := ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * lvM d * (83 / 2 + Θ.rbar) ^ 2 / σminQ ^ 2

def lvOn (d : ℕ) (v : NodeD) : ℚ := sqrtUB 200 (up 200 (lvCO Θ d * v.liw))

def lvO (d : ℕ) (v : NodeD) : ℚ := sqrtUB 200 (up 200 (lvCO Θ d * v.iw))

def lvW (d : ℕ) (v : NodeD) : ℚ := up 200 (max v.u00 v.u11 / (lvM d * σ2q))

def lvW0 (d : ℕ) (v : NodeD) : ℚ := up 200 (v.u00 / (lvM d * σ2q))

def lvZ (d : ℕ) (v : NodeD) : ℚ := up 200 (v.z / (lvM d * σ2q))

def lvEp (d : ℕ) (v : NodeD) (E : ℚ) : ℚ := up 200 ((sqrtUB 200 E + lvOn Θ d v) ^ 2)

def lvMg (d : ℕ) (v : NodeD) (T1 : ℚ) : ℚ :=
  up 200 (aLF (10 - d) * (sqrtUB 200 T1 + lvO Θ d v) + sqrtUB 200 (lvCnt d) * bLF (10 - d))

def lvSn (d : ℕ) : ℚ := sqrtUB 200 (lvCnt d * lvM d)

def lvDp (d : ℕ) (v : NodeD) (T1 Δ : ℚ) : ℚ :=
  up 200 ((2 + v.lam) * Δ + v.lam * lvMg Θ d v T1 + lvSn d * ρq)

def lvX (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (sqrtUB 200 (lvEp Θ d v E) + lvDp Θ d v T1 Δ)

def lvH (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (sqrtUB 200 (up 200 (4 * lvW d v * δtw ^ 2 * lvX Θ d v E T1 Δ ^ 2)) +
    sqrtUB 200 (up 200 (2 * lvW d v * lvCnt d * lvM d * (ρhq + ρq) ^ 2)) +
    sqrtUB 200 (up 200 (lvW0 d v * lvCnt d * lvM d * ρq ^ 2)) +
    sqrtUB 200 (lvZ d v) * lvMg Θ d v T1)

def lvDn (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (lvDp Θ d v T1 Δ * sqrt2Q / 2 + lvSn d * (ρhq + ρq) + sqrt2Q * δtw * lvX Θ d v E T1 Δ)

theorem lvTerms_cons (d : ℕ) (v : NodeD) (vs : List NodeD) (E T1 Δ : ℚ) :
    lvTerms Θ d (v :: vs) E T1 Δ = lvH Θ d v E T1 Δ ::
      lvTerms Θ (d + 1) vs (lvEp Θ d v E / 2) (lvEp Θ d v E / 2) (lvDn Θ d v E T1 Δ) := rfl

/-- The quantities of one depth of `lvTermsG K σq SP Θ` (keys of size `2^(K+1)`). -/
def lvMG (K d : ℕ) : ℚ := 2 ^ (K + 1 - d)

def lvCOG (K : ℕ) (SP : SampParams) (d : ℕ) : ℚ :=
  ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * lvMG K d * (83 / 2 + Θ.rbar) ^ 2 / SP.σmin ^ 2

def lvOnG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) : ℚ :=
  sqrtUB 200 (up 200 (lvCOG Θ K SP d * v.liw))

def lvOG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) : ℚ :=
  sqrtUB 200 (up 200 (lvCOG Θ K SP d * v.iw))

def lvWG (K : ℕ) (σq : ℚ) (d : ℕ) (v : NodeD) : ℚ :=
  up 200 (max v.u00 v.u11 / (lvMG K d * σq ^ 2))

def lvW0G (K : ℕ) (σq : ℚ) (d : ℕ) (v : NodeD) : ℚ := up 200 (v.u00 / (lvMG K d * σq ^ 2))

def lvZG (K : ℕ) (σq : ℚ) (d : ℕ) (v : NodeD) : ℚ := up 200 (v.z / (lvMG K d * σq ^ 2))

def lvEpG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) (E : ℚ) : ℚ :=
  up 200 ((sqrtUB 200 E + lvOnG Θ K SP d v) ^ 2)

def lvMgG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) (T1 : ℚ) : ℚ :=
  up 200 (aLF (K + 1 - d) * (sqrtUB 200 T1 + lvOG Θ K SP d v) +
    sqrtUB 200 (lvCnt d) * bLF (K + 1 - d))

def lvSnG (K d : ℕ) : ℚ := sqrtUB 200 (lvCnt d * lvMG K d)

def lvDpG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) (T1 Δ : ℚ) : ℚ :=
  up 200 ((2 + v.lam) * Δ + v.lam * lvMgG Θ K SP d v T1 + lvSnG K d * ρq)

def lvXG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (sqrtUB 200 (lvEpG Θ K SP d v E) + lvDpG Θ K SP d v T1 Δ)

def lvHG (K : ℕ) (σq : ℚ) (SP : SampParams) (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (sqrtUB 200 (up 200 (4 * lvWG K σq d v * δtw ^ 2 * lvXG Θ K SP d v E T1 Δ ^ 2)) +
    sqrtUB 200 (up 200 (2 * lvWG K σq d v * lvCnt d * lvMG K d * (ρhq + ρq) ^ 2)) +
    sqrtUB 200 (up 200 (lvW0G K σq d v * lvCnt d * lvMG K d * ρq ^ 2)) +
    sqrtUB 200 (lvZG K σq d v) * lvMgG Θ K SP d v T1)

def lvDnG (K : ℕ) (SP : SampParams) (d : ℕ) (v : NodeD) (E T1 Δ : ℚ) : ℚ :=
  up 200 (lvDpG Θ K SP d v T1 Δ * sqrt2Q / 2 + lvSnG K d * (ρhq + ρq) +
    sqrt2Q * δtw * lvXG Θ K SP d v E T1 Δ)

theorem lvTerms_consG (K : ℕ) (σq : ℚ) (SP : SampParams) (d : ℕ) (v : NodeD) (vs : List NodeD)
    (E T1 Δ : ℚ) :
    lvTermsG K σq SP Θ d (v :: vs) E T1 Δ = lvHG Θ K σq SP d v E T1 Δ ::
      lvTermsG K σq SP Θ (d + 1) vs (lvEpG Θ K SP d v E / 2) (lvEpG Θ K SP d v E / 2)
        (lvDnG Θ K SP d v E T1 Δ) := rfl

end Depth

theorem sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b) : a = √b := by
  rw [← h, Real.sqrt_sq ha]

theorem le_up_div_mul {x y : ℚ} (hy : 0 < y) : (x : ℝ) ≤ (up 200 (x / y) : ℝ) * y := by
  have h := le_up 200 (x / y)
  rw [div_le_iff₀ hy] at h
  exact_mod_cast h

theorem σminQ_eq : σminQ = 1298280334 / 10 ^ 9 := by
  simp only [σminQ, falcon1024S, sampS]; norm_num

/-- One depth of the operand recursion against `lvTermsG` (size `2^(K+1)`, leaf constant `σq`,
SamplerZ's `SP.σmin`): the merge errors `≤ Mg`, the
executable input errors `≤ Δ′`, the executable operands `≤ X`, the exact operands `≤ Ep`. -/
theorem depth_opsG (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    {K : ℕ} (htw : twOkN C.x.rc (K + 1) = true) {σ : ℝ} {σq : ℚ}
    {SP : SampParams} (hσ : 0 < σ) (hσq : 0 < σq) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo0 : 0 < SP.σmin) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = K + 1) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin)
    (hdom1 : ∀ p < n, (v.ok = true → ((F p).ndG σq).ok = true) ∧ ((F p).ndG σq).u00 ≤ v.u00 ∧
      ((F p).ndG σq).u11 ≤ v.u11 ∧ ((F p).ndG σq).lam ≤ v.lam ∧ ((F p).ndG σq).z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, (((F p).ndG σq).iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, (((F p).ndG σq).liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2) ≤ lvMgG Θ K SP d v T1 ∧
      √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1 - (F p).x1) ^ 2 +
        l2 (cv ((F p).xu C) - (F p).eu) ^ 2)) ≤ lvDpG Θ K SP d v T1 Δ ∧
      √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) ≤
        lvXG Θ K SP d v E T1 Δ ∧
      ∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2) ≤ (lvEpG Θ K SP d v E : ℝ) := by
  have hLd : K + 1 - d = L + 1 := by omega
  have hlo : (0 : ℝ) < SP.σmin := by exact_mod_cast hlo0
  have hn0 : 0 < n := hn ▸ Nat.two_pow_pos d
  have hmem : ∀ p ∈ Finset.range n, p < n := fun p hp => Finset.mem_range.1 hp
  have hok : ∀ p ∈ Finset.range n, ((F p).ndG σq).ok = true := fun p hp =>
    (hdom1 p (hmem p hp)).1 hvok
  have hM : ((lvMG K d : ℚ) : ℝ) = 2 ^ (L + 1) := by
    simp only [lvMG, hLd, Rat.cast_pow, Rat.cast_ofNat]
  have hcnt : ((lvCnt d : ℚ) : ℝ) = n := by
    simp only [lvCnt, hn, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hcO : ((lvCOG Θ K SP d : ℚ) : ℝ) = ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * 2 ^ (L + 1) *
      ((83 / 2 + Θ.rbar : ℚ) : ℝ) ^ 2 / (SP.σmin : ℝ) ^ 2 := by
    simp only [lvCOG, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, hM]
  have hΛ : (0 : ℝ) ≤ v.lam :=
    (Nd.lam_nonnegG hσq (hinv 0 hn0) (hok 0 (Finset.mem_range.2 hn0))).trans
      (by exact_mod_cast (hdom1 0 hn0).2.2.2.1)
  have hcO0 : (0 : ℝ) ≤ lvCOG Θ K SP d := by rw [hcO]; positivity
  have haF : 0 ≤ aF (L + 1) := by unfold aF; positivity
  have hbF : 0 ≤ bF (L + 1) := by unfold bF; positivity
  have fOff : ∀ p ∈ Finset.range n,
      l2 ((F p).x1 - fftZ (F p).z1) ^ 2 ≤ (lvCOG Θ K SP d : ℝ) * ((F p).ndG σq).iw := fun p hp => by
    rw [hcO]; exact Nd.offset_leG C hσq (hinv p (hmem p hp)) (hok p hp) hσ hσ2 hlo
  have fliw : ∀ p ∈ Finset.range n,
      (((F p).ndG σq).lam : ℝ) ^ 2 * ((F p).ndG σq).iw ≤ ((F p).ndG σq).liw := fun p _ => by
    change (((F p).ndG σq).lam : ℝ) ^ 2 * ((F p).ndG σq).iw ≤
      ((up 200 (((F p).ndG σq).lam ^ 2 * ((F p).ndG σq).iw) : ℚ) : ℝ)
    exact_mod_cast le_up 200 _
  have fM : ∀ p ∈ Finset.range n, l2 ((F p).em C) ≤
      aF (L + 1) * (l2 (F p).x1 + l2 ((F p).x1 - fftZ (F p).z1)) + bF (L + 1) := by
    intro p _
    refine (lemmaF C hw hr htw (L + 1) (by omega) (F p).z1).trans ?_
    have e : fftZ (F p).z1 = (F p).x1 + -((F p).x1 - fftZ (F p).z1) := by abel
    have h1 := l2_add_le (F p).x1 (-((F p).x1 - fftZ (F p).z1))
    rw [← e, show l2 (-((F p).x1 - fftZ (F p).z1)) = l2 ((F p).x1 - fftZ (F p).z1) by
      simp only [l2, Pi.neg_apply, norm_neg]] at h1
    have := mul_le_mul_of_nonneg_left h1 haF
    linarith
  have fXB : ∀ p ∈ Finset.range n,
      l2 (cv (F p).xb1) ≤ l2 (F p).x1 + l2 (cv (F p).xb1 - (F p).x1) := fun p _ => by
    have := l2_add_le (F p).x1 (cv (F p).xb1 - (F p).x1)
    rwa [add_sub_cancel] at this
  have fXU : ∀ p ∈ Finset.range n,
      l2 (cv ((F p).xu C)) ≤ l2 (F p).eu + l2 (cv ((F p).xu C) - (F p).eu) := fun p _ => by
    have := l2_add_le (F p).eu (cv ((F p).xu C) - (F p).eu)
    rwa [add_sub_cancel] at this
  have hE' : ∑ p ∈ Finset.range n, (l2 (F p).x0 ^ 2 + l2 (F p).x1 ^ 2) ≤ E :=
    (le_of_eq (Finset.sum_congr rfl fun p _ => by
      rw [pn, Real.sq_sqrt (by positivity)])).trans hE
  have hΔ' : √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb0 - (F p).x0) ^ 2 +
      l2 (cv (F p).xb1 - (F p).x1) ^ 2)) ≤ Δ :=
    (le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => by
      rw [pn, Real.sq_sqrt (by positivity)]; rfl))).trans hΔ
  obtain ⟨R1, R2, R3, R4⟩ := depth_arith n (X1 := fun p => l2 (F p).x1)
    (x0n := fun p => l2 (F p).x0) (Off := fun p => l2 ((F p).x1 - fftZ (F p).z1))
    (U := fun p => l2 (F p).eu) (M := fun p => l2 ((F p).em C))
    (D0 := fun p => l2 (cv (F p).xb0 - (F p).x0)) (D1 := fun p => l2 (cv (F p).xb1 - (F p).x1))
    (Dp := fun p => l2 (cv ((F p).xu C) - (F p).eu)) (XB1 := fun p => l2 (cv (F p).xb1))
    (XU := fun p => l2 (cv ((F p).xu C))) (lam := fun p => (((F p).ndG σq).lam : ℝ))
    (iw := fun p => (((F p).ndG σq).iw : ℝ)) (liw := fun p => (((F p).ndG σq).liw : ℝ))
    (c := √(2 ^ (L + 1)) * (√2 / 2 ^ 64)) hcO0 haF hbF (by positivity) hΛ
    (fun p hp => ⟨l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _,
      l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _,
      Nd.lam_nonnegG hσq (hinv p (hmem p hp)) (hok p hp),
      by exact_mod_cast (hdom1 p (hmem p hp)).2.2.2.1⟩)
    fOff fliw (fun p hp => Nd.eu_leG hσq (hinv p (hmem p hp)) (hok p hp)) fM
    (fun p hp => Nd.xu_eu_leG C hw hr hσq (hinv p (hmem p hp)) (hok p hp)) fXB fXU hE' hT hΔ'
    hiw hliw
  have sT : √(T1 : ℝ) ≤ sqrtUB 200 T1 := sqrt_le_sqrtUB 200 T1
  have sE : √(E : ℝ) ≤ sqrtUB 200 E := sqrt_le_sqrtUB 200 E
  have sOn : √((lvCOG Θ K SP d : ℝ) * v.liw) ≤ lvOnG Θ K SP d v :=
    le_sqrtUB (le_upR (le_of_eq (by push_cast; ring)))
  have sO : √((lvCOG Θ K SP d : ℝ) * v.iw) ≤ lvOG Θ K SP d v :=
    le_sqrtUB (le_upR (le_of_eq (by push_cast; ring)))
  have sn : √(n : ℝ) ≤ sqrtUB 200 (lvCnt d) := by
    rw [← hcnt]; exact sqrt_le_sqrtUB 200 _
  have ssn : √(n : ℝ) * √(2 ^ (L + 1)) ≤ lvSnG K d := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), lvSnG]
    exact le_sqrtUB (le_of_eq (by rw [Rat.cast_mul, hcnt, hM]))
  have hsUB : ∀ q : ℚ, (0 : ℝ) ≤ sqrtUB 200 q := fun q =>
    (Real.sqrt_nonneg _).trans (sqrt_le_sqrtUB 200 q)
  have hupnn : ∀ {x : ℝ} {q : ℚ}, 0 ≤ x → x ≤ q → (0 : ℝ) ≤ up 200 q :=
    fun h0 h => h0.trans (le_upR h)
  have hρ : √2 / 2 ^ 64 ≤ (ρq : ℝ) := by
    simp only [ρq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hρh : √2 / 2 ^ 65 ≤ (ρhq : ℝ) := by
    simp only [ρhq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hδ : ((δtw : ℚ) : ℝ) = 7072 / 10000 / 2 ^ 64 := by simp only [δtw]; push_cast; ring
  have hs2Q : √2 ≤ (sqrt2Q : ℝ) := sqrt_two_le_sqrt2Q
  have hMg : √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2) ≤ lvMgG Θ K SP d v T1 := by
    refine R2.trans (le_upR ?_)
    push_cast
    rw [hLd]
    have h1 := aF_le_aLF (L + 1)
    have h2 := bF_le_bLF (L + 1)
    have h3 : √(T1 : ℝ) + √((lvCOG Θ K SP d : ℝ) * v.iw) ≤ sqrtUB 200 T1 + lvOG Θ K SP d v := by
      linarith
    have h4 : 0 ≤ √(T1 : ℝ) + √((lvCOG Θ K SP d : ℝ) * v.iw) := by positivity
    have g1 : aF (L + 1) * (√T1 + √((lvCOG Θ K SP d : ℝ) * v.iw)) ≤
        aLF (L + 1) * (sqrtUB 200 T1 + lvOG Θ K SP d v) := mul_le_mul h1 h3 h4 (haF.trans h1)
    have g2 : √(n : ℝ) * bF (L + 1) ≤ sqrtUB 200 (lvCnt d) * bLF (L + 1) :=
      mul_le_mul sn h2 hbF (hsUB _)
    linarith
  have hMg0 : (0 : ℝ) ≤ lvMgG Θ K SP d v T1 := (Real.sqrt_nonneg _).trans hMg
  have hDp : √(∑ p ∈ Finset.range n,
      (l2 (cv (F p).xb1 - (F p).x1) ^ 2 + l2 (cv ((F p).xu C) - (F p).eu) ^ 2)) ≤
      lvDpG Θ K SP d v T1 Δ := by
    refine R3.trans (le_upR ?_)
    push_cast
    have := mul_le_mul_of_nonneg_left hMg hΛ
    have : √(n : ℝ) * (√(2 ^ (L + 1)) * (√2 / 2 ^ 64)) ≤ lvSnG K d * ρq := by
      rw [← mul_assoc]
      exact mul_le_mul ssn hρ (by positivity) (hsUB _)
    linarith
  have hEp : √(∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2)) ≤
      sqrtUB 200 (lvEpG Θ K SP d v E) := by
    refine (Real.sqrt_le_sqrt ?_).trans (sqrt_le_sqrtUB 200 _)
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun p _ => by positivity : (0 : ℝ) ≤
      ∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2))]
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (R1.trans (add_le_add sE sOn)) 2).trans ?_
    exact le_upR (le_of_eq (by push_cast; ring))
  have hX : √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) ≤
      lvXG Θ K SP d v E T1 Δ :=
    R4.trans ((add_le_add hEp hDp).trans (le_upR (le_of_eq (by push_cast; ring))))
  have hX0 : (0 : ℝ) ≤ lvXG Θ K SP d v E T1 Δ := (Real.sqrt_nonneg _).trans hX
  have hDp0 : (0 : ℝ) ≤ lvDpG Θ K SP d v T1 Δ := (Real.sqrt_nonneg _).trans hDp
  refine ⟨hMg, hDp, hX, ?_⟩
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun p _ => by positivity : (0 : ℝ) ≤
    ∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2))]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (R1.trans (add_le_add sE sOn)) 2).trans
    (le_upR (le_of_eq (by push_cast; ring)))

/-- One depth of the operand recursion against `lvTerms`: the merge errors `≤ Mg`, the
executable input errors `≤ Δ′`, the executable operands `≤ X`, the exact operands `≤ Ep`. -/
theorem depth_ops (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    (htw : twOkN C.x.rc 10 = true) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = 10) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ1024 Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) σminQ)
    (hdom1 : ∀ p < n, (v.ok = true → (F p).nd.ok = true) ∧ (F p).nd.u00 ≤ v.u00 ∧
      (F p).nd.u11 ≤ v.u11 ∧ (F p).nd.lam ≤ v.lam ∧ (F p).nd.z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, ((F p).nd.iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, ((F p).nd.liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2) ≤ lvMg Θ d v T1 ∧
      √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1 - (F p).x1) ^ 2 +
        l2 (cv ((F p).xu C) - (F p).eu) ^ 2)) ≤ lvDp Θ d v T1 Δ ∧
      √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) ≤
        lvX Θ d v E T1 Δ ∧
      ∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2) ≤ (lvEp Θ d v E : ℝ) :=
  depth_opsG C Θ hw hr (K := 9) htw (σ := σ1024) (σq := σ1024q) (SP := falcon1024S)
    (by norm_num [σ1024]) (by norm_num [σ1024q]) (by norm_num [σ1024, σ1024q])
    (by norm_num [falcon1024S, sampS]) hd hn hinv hdom1 hiw hliw hvok hE hT hΔ

/-- One depth to the next (size `2^(K+1)`): the children's exact operands `≤ Ep/2` and input errors
`≤ Δ_{d+1}`. -/
theorem depth_nextG (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    {K : ℕ} (htw : twOkN C.x.rc (K + 1) = true) {σ : ℝ} {σq : ℚ}
    {SP : SampParams} (hσ : 0 < σ) (hσq : 0 < σq) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo0 : 0 < SP.σmin) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = K + 1) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin)
    (hdom1 : ∀ p < n, (v.ok = true → ((F p).ndG σq).ok = true) ∧ ((F p).ndG σq).u00 ≤ v.u00 ∧
      ((F p).ndG σq).u11 ≤ v.u11 ∧ ((F p).ndG σq).lam ≤ v.lam ∧ ((F p).ndG σq).z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, (((F p).ndG σq).iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, (((F p).ndG σq).liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    ∑ q ∈ Finset.range (2 * n), pn ((kids C F q).x0, (kids C F q).x1) ^ 2 ≤
        ((lvEpG Θ K SP d v E / 2 : ℚ) : ℝ) ∧
      ∑ q ∈ Finset.range (2 * n), l2 (kids C F q).x1 ^ 2 ≤ ((lvEpG Θ K SP d v E / 2 : ℚ) : ℝ) ∧
      √(∑ q ∈ Finset.range (2 * n), pn (kids C F q).dl ^ 2) ≤ lvDnG Θ K SP d v E T1 Δ := by
  obtain ⟨hMg, hDp, hX, h2⟩ := depth_opsG C Θ hw hr htw hσ hσq hσ2 hlo0 hd hn hinv hdom1 hiw hliw
    hvok
    hE hT hΔ
  have hLd : K + 1 - d = L + 1 := by omega
  have hlo : (0 : ℝ) < SP.σmin := by exact_mod_cast hlo0
  have hn0 : 0 < n := hn ▸ Nat.two_pow_pos d
  have hmem : ∀ p ∈ Finset.range n, p < n := fun p hp => Finset.mem_range.1 hp
  have hok : ∀ p ∈ Finset.range n, ((F p).ndG σq).ok = true := fun p hp =>
    (hdom1 p (hmem p hp)).1 hvok
  have hM : ((lvMG K d : ℚ) : ℝ) = 2 ^ (L + 1) := by
    simp only [lvMG, hLd, Rat.cast_pow, Rat.cast_ofNat]
  have hcnt : ((lvCnt d : ℚ) : ℝ) = n := by
    simp only [lvCnt, hn, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hcO : ((lvCOG Θ K SP d : ℚ) : ℝ) = ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * 2 ^ (L + 1) *
      ((83 / 2 + Θ.rbar : ℚ) : ℝ) ^ 2 / (SP.σmin : ℝ) ^ 2 := by
    simp only [lvCOG, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, hM]
  have hΛ : (0 : ℝ) ≤ v.lam :=
    (Nd.lam_nonnegG hσq (hinv 0 hn0) (hok 0 (Finset.mem_range.2 hn0))).trans
      (by exact_mod_cast (hdom1 0 hn0).2.2.2.1)
  have fdk1 : ∀ p ∈ Finset.range n, pn ((F p).k1 C).dl ≤
      l2 (cv (F p).xb1 - (F p).x1) / √2 + √(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) +
        √2 * (7072 / 10000 / 2 ^ 64) * l2 (cv (F p).xb1) := fun p _ => by
    rw [Nd.dl_k1]
    have := eSplit_pn C hw hr htw (by omega : L < K + 1) (F p).xb1
    have := pn_add_le (splitE (cv (F p).xb1 - (F p).x1)) (eSplit C (F p).xb1)
    rw [pn_splitE] at this
    linarith
  have fdk0 : ∀ p ∈ Finset.range n, pn ((F p).k0 C).dl ≤
      l2 (cv ((F p).xu C) - (F p).eu) / √2 + √(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) +
        √2 * (7072 / 10000 / 2 ^ 64) * l2 (cv ((F p).xu C)) := fun p _ => by
    rw [Nd.dl_k0]
    have := eSplit_pn C hw hr htw (by omega : L < K + 1) ((F p).xu C)
    have := pn_add_le (splitE (cv ((F p).xu C) - (F p).eu)) (eSplit C ((F p).xu C))
    rw [pn_splitE] at this
    linarith
  obtain ⟨R5, -⟩ := depth_arith2 n (D1 := fun p => l2 (cv (F p).xb1 - (F p).x1))
    (Dp := fun p => l2 (cv ((F p).xu C) - (F p).eu)) (XB1 := fun p => l2 (cv (F p).xb1))
    (XU := fun p => l2 (cv ((F p).xu C))) (M := fun p => l2 ((F p).em C))
    (dk1 := fun p => pn ((F p).k1 C).dl) (dk0 := fun p => pn ((F p).k0 C).dl)
    (lay := fun _ => 0) (κ := 0) (K1 := 0) (K2 := 0) (K3 := 0) (K4 := 0)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun p _ => ⟨l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, pn_nonneg _,
      pn_nonneg _, le_rfl⟩) fdk1 fdk0 (fun _ _ => by simp)
  have hsUB : ∀ q : ℚ, (0 : ℝ) ≤ sqrtUB 200 q := fun q =>
    (Real.sqrt_nonneg _).trans (sqrt_le_sqrtUB 200 q)
  have ssn : √(n : ℝ) * √(2 ^ (L + 1)) ≤ lvSnG K d := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), lvSnG]
    exact le_sqrtUB (le_of_eq (by rw [Rat.cast_mul, hcnt, hM]))
  have hρ : √2 / 2 ^ 64 ≤ (ρq : ℝ) := by
    simp only [ρq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hρh : √2 / 2 ^ 65 ≤ (ρhq : ℝ) := by
    simp only [ρhq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hδ : ((δtw : ℚ) : ℝ) = 7072 / 10000 / 2 ^ 64 := by simp only [δtw]; push_cast; ring
  have hs2Q : √2 ≤ (sqrt2Q : ℝ) := sqrt_two_le_sqrt2Q
  have hDp0 : (0 : ℝ) ≤ lvDpG Θ K SP d v T1 Δ := (Real.sqrt_nonneg _).trans hDp
  have hEk : ∑ q ∈ Finset.range (2 * n), pn ((kids C F q).x0, (kids C F q).x1) ^ 2 ≤
      ((lvEpG Θ K SP d v E / 2 : ℚ) : ℝ) := by
    rw [sum_kids C F n (fun u => pn (u.x0, u.x1) ^ 2)]
    simp only [Nd.pn_x_k1, Nd.pn_x_k0]
    rw [Rat.cast_div, Rat.cast_ofNat]
    calc ∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 / 2 + l2 (F p).eu ^ 2 / 2) =
          (∑ p ∈ Finset.range n, (l2 (F p).x1 ^ 2 + l2 (F p).eu ^ 2)) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 (by norm_num)
  have hTk : ∑ q ∈ Finset.range (2 * n), l2 (kids C F q).x1 ^ 2 ≤
      ((lvEpG Θ K SP d v E / 2 : ℚ) : ℝ) :=
    (Finset.sum_le_sum fun q _ => by
      rw [pn, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (l2 (kids C F q).x0)]).trans
      hEk
  have hΔk : √(∑ q ∈ Finset.range (2 * n), pn (kids C F q).dl ^ 2) ≤ lvDnG Θ K SP d v E T1 Δ := by
    rw [sum_kids C F n (fun u => pn u.dl ^ 2)]
    refine R5.trans (le_upR ?_)
    push_cast
    have i1 : 1 / √2 ≤ (sqrt2Q : ℝ) / 2 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        mul_le_mul_of_nonneg_right sqrt_two_le_sqrt2Q (Real.sqrt_nonneg 2)]
    have i2 : √(n : ℝ) * (√2 * (√(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64))) ≤
        lvSnG K d * (ρhq + ρq) := by
      have e : √(n : ℝ) * (√2 * (√(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64))) =
          √(n : ℝ) * √(2 ^ (L + 1)) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) := by
        rw [pow_succ 2 L, Real.sqrt_mul (by positivity) 2]; ring
      rw [e]
      exact mul_le_mul ssn (add_le_add hρh hρ) (by positivity) (hsUB _)
    have i3 : √2 * (7072 / 10000 / 2 ^ 64) * √(∑ p ∈ Finset.range n,
        (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) ≤
        sqrt2Q * δtw * lvXG Θ K SP d v E T1 Δ := by
      rw [hδ]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hs2Q (by positivity)) hX
        (Real.sqrt_nonneg _) (by norm_num [sqrt2Q])
    have i4 : √(∑ p ∈ Finset.range n, (l2 (cv (F p).xb1 - (F p).x1) ^ 2 +
        l2 (cv ((F p).xu C) - (F p).eu) ^ 2)) / √2 ≤ lvDpG Θ K SP d v T1 Δ * sqrt2Q / 2 := by
      rw [div_eq_mul_one_div, mul_div_assoc]
      exact mul_le_mul hDp i1 (by positivity) hDp0
    linarith
  exact ⟨hEk, hTk, hΔk⟩

/-- One depth to the next: the children's exact operands `≤ Ep/2` and input errors
`≤ Δ_{d+1}`. -/
theorem depth_next (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    (htw : twOkN C.x.rc 10 = true) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = 10) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ1024 Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) σminQ)
    (hdom1 : ∀ p < n, (v.ok = true → (F p).nd.ok = true) ∧ (F p).nd.u00 ≤ v.u00 ∧
      (F p).nd.u11 ≤ v.u11 ∧ (F p).nd.lam ≤ v.lam ∧ (F p).nd.z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, ((F p).nd.iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, ((F p).nd.liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    ∑ q ∈ Finset.range (2 * n), pn ((kids C F q).x0, (kids C F q).x1) ^ 2 ≤
        ((lvEp Θ d v E / 2 : ℚ) : ℝ) ∧
      ∑ q ∈ Finset.range (2 * n), l2 (kids C F q).x1 ^ 2 ≤ ((lvEp Θ d v E / 2 : ℚ) : ℝ) ∧
      √(∑ q ∈ Finset.range (2 * n), pn (kids C F q).dl ^ 2) ≤ lvDn Θ d v E T1 Δ :=
  depth_nextG C Θ hw hr (K := 9) htw (σ := σ1024) (σq := σ1024q) (SP := falcon1024S)
    (by norm_num [σ1024]) (by norm_num [σ1024q]) (by norm_num [σ1024, σ1024q])
    (by norm_num [falcon1024S, sampS]) hd hn hinv hdom1 hiw hliw hvok hE hT hΔ

/-- The local errors of one depth (size `2^(K+1)`), summed with the depth's `W`, `W0`, `Z`. -/
theorem depth_layer_sumG (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    {K : ℕ} (htw : twOkN C.x.rc (K + 1) = true) {σ : ℝ} {σq : ℚ}
    {SP : SampParams} (hσ : 0 < σ) (hσq : 0 < σq) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo0 : 0 < SP.σmin) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} (hd : d + (L + 1) = K + 1) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin)
    (hdom1 : ∀ p < n, (v.ok = true → ((F p).ndG σq).ok = true) ∧ ((F p).ndG σq).u00 ≤ v.u00 ∧
      ((F p).ndG σq).u11 ≤ v.u11 ∧ ((F p).ndG σq).lam ≤ v.lam ∧ ((F p).ndG σq).z ≤ v.z)
    (hvok : v.ok = true) :
      (0 : ℝ) ≤ lvWG K σq d v ∧ (0 : ℝ) ≤ lvW0G K σq d v ∧ (0 : ℝ) ≤ lvZG K σq d v ∧
        √(∑ p ∈ Finset.range n, √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) ^ 2) ≤
          ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ *
            (2 * √(lvWG K σq d v : ℝ) * (7072 / 10000 / 2 ^ 64) * √(∑ p ∈ Finset.range n,
                (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) +
              √(n : ℝ) * (√2 * (√((lvWG K σq d v : ℝ) * 2 ^ (L + 1)) *
                (√2 / 2 ^ 65 + √2 / 2 ^ 64))) +
              √(n : ℝ) * (√((lvW0G K σq d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 64)) +
              √(lvZG K σq d v : ℝ) * √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2)) := by
  have hLd : K + 1 - d = L + 1 := by omega
  have hlo : (0 : ℝ) < SP.σmin := by exact_mod_cast hlo0
  have hn0 : 0 < n := hn ▸ Nat.two_pow_pos d
  have hmem : ∀ p ∈ Finset.range n, p < n := fun p hp => Finset.mem_range.1 hp
  have hok : ∀ p ∈ Finset.range n, ((F p).ndG σq).ok = true := fun p hp =>
    (hdom1 p (hmem p hp)).1 hvok
  have hM : ((lvMG K d : ℚ) : ℝ) = 2 ^ (L + 1) := by
    simp only [lvMG, hLd, Rat.cast_pow, Rat.cast_ofNat]
  have hcnt : ((lvCnt d : ℚ) : ℝ) = n := by
    simp only [lvCnt, hn, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hcO : ((lvCOG Θ K SP d : ℚ) : ℝ) = ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * 2 ^ (L + 1) *
      ((83 / 2 + Θ.rbar : ℚ) : ℝ) ^ 2 / (SP.σmin : ℝ) ^ 2 := by
    simp only [lvCOG, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, hM]
  have hΛ : (0 : ℝ) ≤ v.lam :=
    (Nd.lam_nonnegG hσq (hinv 0 hn0) (hok 0 (Finset.mem_range.2 hn0))).trans
      (by exact_mod_cast (hdom1 0 hn0).2.2.2.1)
  set κ := ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹
  have hκ : 0 ≤ κ := inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hy : (0 : ℚ) < lvMG K d * σq ^ 2 :=
    mul_pos (by unfold lvMG; positivity) (pow_pos hσq 2)
  have hyc : ((lvMG K d * σq ^ 2 : ℚ) : ℝ) = 2 ^ (L + 1) * σ ^ 2 := by
    rw [Rat.cast_mul, hM, hσ2]
  have wW : ((max v.u00 v.u11 : ℚ) : ℝ) ≤ lvWG K σq d v * (2 ^ (L + 1) * σ ^ 2) := by
    rw [← hyc]; exact le_up_div_mul hy
  have wW0 : (v.u00 : ℝ) ≤ lvW0G K σq d v * (2 ^ (L + 1) * σ ^ 2) := by
    rw [← hyc]; exact le_up_div_mul hy
  have wZ : (v.z : ℝ) ≤ lvZG K σq d v * (2 ^ (L + 1) * σ ^ 2) := by
    rw [← hyc]; exact le_up_div_mul hy
  have hmax1 : (v.u00 : ℝ) ≤ ((max v.u00 v.u11 : ℚ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hmax2 : (v.u11 : ℝ) ≤ ((max v.u00 v.u11 : ℚ) : ℝ) := by exact_mod_cast le_max_right _ _
  have flay : ∀ p ∈ Finset.range n,
      √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) ≤ κ *
        (2 * √(lvWG K σq d v : ℝ) * (7072 / 10000 / 2 ^ 64) *
            √(l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2) +
          √2 * (√((lvWG K σq d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 65 + √2 / 2 ^ 64)) +
          √((lvW0G K σq d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 64) +
          √(lvZG K σq d v : ℝ) * l2 ((F p).em C)) := by
    intro p hp
    have hnf := Nd.node_factsG hσq (hinv p (hmem p hp)) (hok p hp)
    obtain ⟨-, d2, d3, d4, d5⟩ := hdom1 p (hmem p hp)
    have d2' : (((F p).ndG σq).u00 : ℝ) ≤ v.u00 := by exact_mod_cast d2
    have d3' : (((F p).ndG σq).u11 : ℝ) ≤ v.u11 := by exact_mod_cast d3
    have d5' : (((F p).ndG σq).z : ℝ) ≤ v.z := by exact_mod_cast d5
    exact Nd.layer_le C hw hr htw (by omega) (hinv p (hmem p hp)) hσ hD hs1
      (fun o => ⟨(hnf o).1.trans (d2'.trans (hmax1.trans wW)),
        (hnf o).2.1.trans (d3'.trans (hmax2.trans wW))⟩)
      (fun o => (hnf o).1.trans (d2'.trans wW0)) (fun o => (hnf o).2.2.2.1.trans (d5'.trans wZ))
  have fdk1 : ∀ p ∈ Finset.range n, pn ((F p).k1 C).dl ≤
      l2 (cv (F p).xb1 - (F p).x1) / √2 + √(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) +
        √2 * (7072 / 10000 / 2 ^ 64) * l2 (cv (F p).xb1) := fun p _ => by
    rw [Nd.dl_k1]
    have := eSplit_pn C hw hr htw (by omega : L < K + 1) (F p).xb1
    have := pn_add_le (splitE (cv (F p).xb1 - (F p).x1)) (eSplit C (F p).xb1)
    rw [pn_splitE] at this
    linarith
  have fdk0 : ∀ p ∈ Finset.range n, pn ((F p).k0 C).dl ≤
      l2 (cv ((F p).xu C) - (F p).eu) / √2 + √(2 ^ L) * (√2 / 2 ^ 65 + √2 / 2 ^ 64) +
        √2 * (7072 / 10000 / 2 ^ 64) * l2 (cv ((F p).xu C)) := fun p _ => by
    rw [Nd.dl_k0]
    have := eSplit_pn C hw hr htw (by omega : L < K + 1) ((F p).xu C)
    have := pn_add_le (splitE (cv ((F p).xu C) - (F p).eu)) (eSplit C ((F p).xu C))
    rw [pn_splitE] at this
    linarith
  have hpos0 : (0 : ℝ) < 2 ^ (L + 1) * σ ^ 2 := by positivity
  have hnf0 := Nd.node_factsG hσq (hinv 0 hn0) (hok 0 (Finset.mem_range.2 hn0)) (o0 (L + 1))
  have hg0 := (hinv 0 hn0).gram.2.1 (o0 (L + 1))
  obtain ⟨-, d2, -, -, d5⟩ := hdom1 0 hn0
  have d2' : (((F 0).ndG σq).u00 : ℝ) ≤ v.u00 := by exact_mod_cast d2
  have d5' : (((F 0).ndG σq).z : ℝ) ≤ v.z := by exact_mod_cast d5
  have hWp : (0 : ℝ) ≤ lvWG K σq d v := (pos_of_mul_pos_left (hg0.trans_le
    (hnf0.1.trans (d2'.trans (hmax1.trans wW)))) hpos0.le).le
  have hW0p : (0 : ℝ) ≤ lvW0G K σq d v :=
    (pos_of_mul_pos_left (hg0.trans_le (hnf0.1.trans (d2'.trans wW0))) hpos0.le).le
  have hZp : (0 : ℝ) ≤ lvZG K σq d v := nonneg_of_mul_nonneg_left ((mul_nonneg hg0.le
    (sq_nonneg _)).trans (hnf0.2.2.2.1.trans (d5'.trans wZ))) hpos0
  obtain ⟨R5, R6⟩ := depth_arith2 n (D1 := fun p => l2 (cv (F p).xb1 - (F p).x1))
    (Dp := fun p => l2 (cv ((F p).xu C) - (F p).eu)) (XB1 := fun p => l2 (cv (F p).xb1))
    (XU := fun p => l2 (cv ((F p).xu C))) (M := fun p => l2 ((F p).em C))
    (dk1 := fun p => pn ((F p).k1 C).dl) (dk0 := fun p => pn ((F p).k0 C).dl)
    (lay := fun p => √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)))
    (by positivity) (by positivity) hκ (by positivity) (by positivity) (by positivity)
    (Real.sqrt_nonneg _)
    (fun p _ => ⟨l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, l2_nonneg _, pn_nonneg _,
      pn_nonneg _, Real.sqrt_nonneg _⟩) fdk1 fdk0 flay
  exact ⟨hWp, hW0p, hZp, R6⟩

/-- The local errors of one depth, summed with the depth's `W`, `W0`, `Z`. -/
theorem depth_layer_sum (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    (htw : twOkN C.x.rc 10 = true) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} (hd : d + (L + 1) = 10) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ1024 Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) σminQ)
    (hdom1 : ∀ p < n, (v.ok = true → (F p).nd.ok = true) ∧ (F p).nd.u00 ≤ v.u00 ∧
      (F p).nd.u11 ≤ v.u11 ∧ (F p).nd.lam ≤ v.lam ∧ (F p).nd.z ≤ v.z)
    (hvok : v.ok = true) :
      (0 : ℝ) ≤ lvW d v ∧ (0 : ℝ) ≤ lvW0 d v ∧ (0 : ℝ) ≤ lvZ d v ∧
        √(∑ p ∈ Finset.range n, √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) ^ 2) ≤
          ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ *
            (2 * √(lvW d v : ℝ) * (7072 / 10000 / 2 ^ 64) * √(∑ p ∈ Finset.range n,
                (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) +
              √(n : ℝ) * (√2 * (√((lvW d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 65 + √2 / 2 ^ 64))) +
              √(n : ℝ) * (√((lvW0 d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 64)) +
              √(lvZ d v : ℝ) * √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2)) :=
  depth_layer_sumG C Θ hw hr (K := 9) htw (σ := σ1024) (σq := σ1024q) (SP := falcon1024S)
    (by norm_num [σ1024]) (by norm_num [σ1024q]) (by norm_num [σ1024, σ1024q])
    (by norm_num [falcon1024S, sampS]) hD hs1 hd hn hinv hdom1 hvok

/-- The local errors of one depth against `lvTermsG` (size `2^(K+1)`): `≤ κ·ℓv`. -/
theorem depth_layerG (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    {K : ℕ} (htw : twOkN C.x.rc (K + 1) = true) {σ : ℝ} {σq : ℚ}
    {SP : SampParams} (hσ : 0 < σ) (hσq : 0 < σq) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo0 : 0 < SP.σmin) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = K + 1) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin)
    (hdom1 : ∀ p < n, (v.ok = true → ((F p).ndG σq).ok = true) ∧ ((F p).ndG σq).u00 ≤ v.u00 ∧
      ((F p).ndG σq).u11 ≤ v.u11 ∧ ((F p).ndG σq).lam ≤ v.lam ∧ ((F p).ndG σq).z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, (((F p).ndG σq).iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, (((F p).ndG σq).liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    √(∑ p ∈ Finset.range n, √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) ^ 2) ≤
      ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ * (lvHG Θ K σq SP d v E T1 Δ : ℝ) := by
  obtain ⟨hMg, -, hX, -⟩ := depth_opsG C Θ hw hr htw hσ hσq hσ2 hlo0 hd hn hinv hdom1 hiw hliw hvok
    hE hT hΔ
  obtain ⟨hWp, hW0p, hZp, R6⟩ := depth_layer_sumG C Θ hw hr htw hσ hσq hσ2 hlo0 hD hs1 hd hn hinv
    hdom1 hvok
  have hLd : K + 1 - d = L + 1 := by omega
  have hM : ((lvMG K d : ℚ) : ℝ) = 2 ^ (L + 1) := by
    simp only [lvMG, hLd, Rat.cast_pow, Rat.cast_ofNat]
  have hcnt : ((lvCnt d : ℚ) : ℝ) = n := by
    simp only [lvCnt, hn, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hκ : 0 ≤ ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ :=
    inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hX0 : (0 : ℝ) ≤ lvXG Θ K SP d v E T1 Δ := (Real.sqrt_nonneg _).trans hX
  have hsUB : ∀ q : ℚ, (0 : ℝ) ≤ sqrtUB 200 q := fun q =>
    (Real.sqrt_nonneg _).trans (sqrt_le_sqrtUB 200 q)
  have hρ : √2 / 2 ^ 64 ≤ (ρq : ℝ) := by
    simp only [ρq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hρh : √2 / 2 ^ 65 ≤ (ρhq : ℝ) := by
    simp only [ρhq, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right sqrt_two_le_sqrt2Q (by positivity)
  have hδ : ((δtw : ℚ) : ℝ) = 7072 / 10000 / 2 ^ 64 := by simp only [δtw]; push_cast; ring
  refine R6.trans (mul_le_mul_of_nonneg_left ?_ hκ)
  rw [lvHG]
  refine le_upR ?_
  push_cast
  have hj1 : 2 * √(lvWG K σq d v : ℝ) * (7072 / 10000 / 2 ^ 64) * lvXG Θ K SP d v E T1 Δ =
      √((4 * lvWG K σq d v * δtw ^ 2 * lvXG Θ K SP d v E T1 Δ ^ 2 : ℚ) : ℝ) :=
    sqrt_eq_of_sq (mul_nonneg (by positivity) hX0)
      (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hWp]; push_cast; rw [hδ]; ring)
  have j1 : 2 * √(lvWG K σq d v : ℝ) * (7072 / 10000 / 2 ^ 64) * √(∑ p ∈ Finset.range n,
      (l2 (cv (F p).xb1) ^ 2 + l2 (cv ((F p).xu C)) ^ 2)) ≤
      sqrtUB 200 (up 200 (4 * lvWG K σq d v * δtw ^ 2 * lvXG Θ K SP d v E T1 Δ ^ 2)) :=
    (mul_le_mul_of_nonneg_left hX (by positivity)).trans
      (hj1.trans_le (le_sqrtUB (le_upR le_rfl)))
  have j2 : √(n : ℝ) * (√2 * (√((lvWG K σq d v : ℝ) * 2 ^ (L + 1)) *
      (√2 / 2 ^ 65 + √2 / 2 ^ 64))) ≤
      sqrtUB 200 (up 200 (2 * lvWG K σq d v * lvCnt d * lvMG K d * (ρhq + ρq) ^ 2)) := by
    refine le_trans ?_ (le_sqrtUB (le_upR le_rfl))
    rw [sqrt_eq_of_sq (a := √(n : ℝ) * (√2 * (√((lvWG K σq d v : ℝ) * 2 ^ (L + 1)) *
      (√2 / 2 ^ 65 + √2 / 2 ^ 64)))) (b := 2 * (lvWG K σq d v : ℝ) * n * 2 ^ (L + 1) *
      (√2 / 2 ^ 65 + √2 / 2 ^ 64) ^ 2) (by positivity)
      (by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    rw [hcnt, hM]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add hρh hρ) 2)
      (by positivity)
  have j3 : √(n : ℝ) * (√((lvW0G K σq d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 64)) ≤
      sqrtUB 200 (up 200 (lvW0G K σq d v * lvCnt d * lvMG K d * ρq ^ 2)) := by
    refine le_trans ?_ (le_sqrtUB (le_upR le_rfl))
    rw [sqrt_eq_of_sq (a := √(n : ℝ) * (√((lvW0G K σq d v : ℝ) * 2 ^ (L + 1)) * (√2 / 2 ^ 64)))
      (b := (lvW0G K σq d v : ℝ) * n * 2 ^ (L + 1) * (√2 / 2 ^ 64) ^ 2)
      (by positivity) (by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (by positivity)]; ring)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    rw [hcnt, hM]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ 2) (by positivity)
  have j4 : √(lvZG K σq d v : ℝ) * √(∑ p ∈ Finset.range n, l2 ((F p).em C) ^ 2) ≤
      sqrtUB 200 (lvZG K σq d v) * lvMgG Θ K SP d v T1 :=
    mul_le_mul (sqrt_le_sqrtUB 200 _) hMg (Real.sqrt_nonneg _) (hsUB _)
  linarith

/-- The local errors of one depth against `lvTerms`: `≤ κ·ℓv`. -/
theorem depth_layer (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    (htw : twOkN C.x.rc 10 = true) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) {L d n : ℕ}
    {F : ℕ → Nd f (L + 1)} {v : NodeD} {E T1 Δ : ℚ} (hd : d + (L + 1) = 10) (hn : n = 2 ^ d)
    (hinv : ∀ p < n, (F p).Inv σ1024 Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) σminQ)
    (hdom1 : ∀ p < n, (v.ok = true → (F p).nd.ok = true) ∧ (F p).nd.u00 ≤ v.u00 ∧
      (F p).nd.u11 ≤ v.u11 ∧ (F p).nd.lam ≤ v.lam ∧ (F p).nd.z ≤ v.z)
    (hiw : ∑ p ∈ Finset.range n, ((F p).nd.iw : ℝ) ≤ v.iw)
    (hliw : ∑ p ∈ Finset.range n, ((F p).nd.liw : ℝ) ≤ v.liw) (hvok : v.ok = true)
    (hE : ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E)
    (hT : ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1)
    (hΔ : √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ) :
    √(∑ p ∈ Finset.range n, √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) ^ 2) ≤
      ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ * (lvH Θ d v E T1 Δ : ℝ) :=
  depth_layerG C Θ hw hr (K := 9) htw (σ := σ1024) (σq := σ1024q) (SP := falcon1024S)
    (by norm_num [σ1024]) (by norm_num [σ1024q]) (by norm_num [σ1024, σ1024q])
    (by norm_num [falcon1024S, sampS]) hD hs1 hd hn hinv hdom1 hiw hliw hvok hE hT hΔ

/-- **The forest bound**: for a forest of `2^d` nodes at level `L`
(`d + L = K + 1`) meeting `Nd.Inv` and dominated by the µ pass's entries `vs`, with exact input
energy `≤ E`, `T1` input energy `≤ T1` and input error `≤ Δ`, the local errors of all nodes
below have norm at most `κ·Σ ℓv` (`lvTermsG`). -/
theorem forest_leG (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    {K : ℕ} (htw : twOkN C.x.rc (K + 1) = true) {σ : ℝ} {σq : ℚ}
    {SP : SampParams} (hσ : 0 < σ) (hσq : 0 < σq) (hσ2 : σ ^ 2 = ((σq ^ 2 : ℚ) : ℝ))
    (hlo0 : 0 < SP.σmin) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) :
    ∀ (L d n : ℕ) (F : ℕ → Nd f L) (vs : List NodeD) (E T1 Δ : ℚ), d + L = K + 1 →
      n = 2 ^ d →
      vs.length = L →
      (∀ p < n, (F p).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin) →
      DomFG C σq n F vs → vs.all NodeD.ok = true →
      ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E →
      ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1 →
      √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ →
      √(∑ p ∈ Finset.range n, wnormSq (2 ^ (L + 1)) (F p).w (locE C (F p))) ≤
        ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ * ((lvTermsG K σq SP Θ d vs E T1 Δ).sum : ℝ)
  | 0, d, n, F, vs, E, T1, Δ, _, _, hl, _, _, _, _, _, _ => by
    obtain rfl : vs = [] := List.length_eq_zero_iff.1 hl
    simp [locE, wnormSq, lvTermsG]
  | _ + 1, _, _, _, [], _, _, _, _, _, hl, _, _, _, _, _, _ => by simp at hl
  | L + 1, d, n, F, v :: vs, E, T1, Δ, hd, hn, hl, hinv, hdom, hall, hE, hT, hΔ => by
    obtain ⟨hdom1, hiw, hliw, hdom'⟩ := hdom
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hvok, hall'⟩ := hall
    have hl' : vs.length = L := by simpa using hl
    obtain ⟨hEk, hTk, hΔk⟩ := depth_nextG C Θ hw hr htw hσ hσq hσ2 hlo0 hd hn hinv hdom1 hiw hliw
      hvok hE hT hΔ
    have hlay := depth_layerG C Θ hw hr htw hσ hσq hσ2 hlo0 hD hs1 hd hn hinv hdom1 hiw hliw hvok hE
      hT hΔ
    have hkinv : ∀ q < 2 * n,
        (kids C F q).Inv σ Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) SP.σmin := by
      intro q hq
      simp only [kids]
      split_ifs
      · exact (hinv (q / 2) (by omega)).k1 C
      · exact (hinv (q / 2) (by omega)).k0 C
    have IH := forest_leG Θ hw hr htw hσ hσq hσ2 hlo0 hD hs1 L (d + 1) (2 * n) (kids C F) vs _ _ _
      (by omega)
      (by rw [hn, pow_succ]; ring) hl' hkinv hdom' hall' hEk hTk hΔk
    rw [sum_kids C F n (fun u => wnormSq (2 ^ (L + 1)) u.w (locE C u))] at IH
    have hloc : ∀ p ∈ Finset.range n, 0 ≤ √(wnormSq (2 ^ (L + 1 + 1)) (F p).w (locE C (F p))) ∧
        √(wnormSq (2 ^ (L + 1 + 1)) (F p).w (locE C (F p))) ≤
          √(wnormSq (2 ^ (L + 1 + 1)) (F p).w ((F p).layE0 C)) +
          √(wnormSq (2 ^ (L + 1)) ((F p).k1 C).w (locE C ((F p).k1 C)) +
            wnormSq (2 ^ (L + 1)) ((F p).k0 C).w (locE C ((F p).k0 C))) := by
      intro p _
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      have e : locE C (F p) = (F p).layE0 C + fun i => if i < 2 ^ (L + 1) then
          locE C ((F p).k1 C) i else locE C ((F p).k0 C) (i - 2 ^ (L + 1)) := rfl
      rw [e]
      refine (sqrt_wnormSq_add_le _ _ _ _).trans (le_of_eq ?_)
      rw [show 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) by ring, wnormSq_blocks]
      rfl
    have hsq := sqrt_sum_sq_le_of (Finset.range n) hloc
    simp only [Real.sq_sqrt (wnormSq_nonneg _ _ _),
      Real.sq_sqrt (add_nonneg (wnormSq_nonneg _ _ _) (wnormSq_nonneg _ _ _))] at hsq
    simp only [Real.sq_sqrt (wnormSq_nonneg _ _ _)] at hlay
    rw [lvTerms_consG, List.sum_cons, Rat.cast_add, mul_add]
    exact hsq.trans (add_le_add hlay IH)

/-- **The forest bound**: for a forest of `2^d` nodes at level `L`
(`d + L = 10`) meeting `Nd.Inv` and dominated by the µ pass's entries `vs`, with exact input
energy `≤ E`, `T1` input energy `≤ T1` and input error `≤ Δ`, the local errors of all nodes
below have norm at most `κ·Σ ℓv` (`lvTerms`). -/
theorem forest_le (Θ : Params64) (hw : C.word = none) (hr : C.x.rm ≠ .floor)
    (htw : twOkN C.x.rc 10 = true) (hD : (Θ.Dq : ℝ) < 1) (hs1 : (Θ.s : ℝ) < 1) :
    ∀ (L d n : ℕ) (F : ℕ → Nd f L) (vs : List NodeD) (E T1 Δ : ℚ), d + L = 10 → n = 2 ^ d →
      vs.length = L →
      (∀ p < n, (F p).Inv σ1024 Θ.Dq Θ.s ((83 / 2 + Θ.rbar : ℚ) : ℝ) σminQ) →
      DomF C n F vs → vs.all NodeD.ok = true →
      ∑ p ∈ Finset.range n, pn ((F p).x0, (F p).x1) ^ 2 ≤ E →
      ∑ p ∈ Finset.range n, l2 (F p).x1 ^ 2 ≤ T1 →
      √(∑ p ∈ Finset.range n, pn (F p).dl ^ 2) ≤ Δ →
      √(∑ p ∈ Finset.range n, wnormSq (2 ^ (L + 1)) (F p).w (locE C (F p))) ≤
        ((1 - (Θ.Dq : ℝ)) * (1 - Θ.s))⁻¹ * ((lvTerms Θ d vs E T1 Δ).sum : ℝ) := by
  intro L d n F vs E T1 Δ hd hn hl hinv hdom hall hE hT hΔ
  rw [domF_eqG] at hdom
  rw [lvTerms_eqG]
  exact forest_leG C Θ hw hr (K := 9) htw (σ := σ1024) (σq := σ1024q) (SP := falcon1024S)
    (by norm_num [σ1024]) (by norm_num [σ1024q]) (by norm_num [σ1024, σ1024q])
    (by norm_num [falcon1024S, sampS]) hD hs1 L d n F vs E T1 Δ hd hn hl hinv hdom hall hE hT hΔ

end FalconPrecision.Exec
