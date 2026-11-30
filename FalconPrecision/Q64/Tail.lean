/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Stopped
public import FalconPrecision.Q64.Calls
public import FalconPrecision.Errors.GaussTail

/-! # The tail of a signing attempt: `Tail414`

Lemma 4.14 of Hwang (ePrint 2026/2902) for our chain, in the stored-leaf normalisation, by a
potential along the call sequence (`stopRun_none_le_of_potential`). With `Xᵢ(h)` the offset sum
of call `i` over the answers so far (`offX`), `Vᵢ` its variance sum (`varV`), `sᵢ = ξ/√Vᵢ` and
`ξ = √(2 ln(1/η′))`, the potential `tailPhi` is the remaining box exits plus
`Σᵢ Σ_{θ=±1} κ^(2048−|h|)·η′·exp(θ sᵢ Xᵢ(h) − sᵢ² Vᵢ(h)/2)` (Lemma B.5's moments). It is at least
`1` where the budget stops a call (`one_le_tailPhi_of_fire`: the partial sum of `Δᵢ²/σ̄ᵢ²` is at
most `W_tail` when every `|Xᵢ| ≤ ξ√Vᵢ`, by `HLin`, `HCheck` at a full in-box extension and the
triangle inequality), it does not increase over one answer (`lintegral_tailPhi_le`: Lemma B.4
under the smoothing bound, and `boxTail` per call), and at the empty history it is
`2048·boxTail + η_W`.

`tail414G`: `Tail414G` at every size, `Nc = 2^(L+2)` calls per attempt and every stored-leaf range
`[σlo, σmax]` with `0 < σlo` (the potential with `κ^(Nc−|h|)`, `Nc·boxTailG σlo σmax`); `tail414`:
`Tail414` (Falcon-1024, `Nc = 2048`, the `G` definitions `offXG` … `tailInvG` at `σlo1024`,
`σmax1024`); the Falcon-512 instance is `tail414_512` (`Q64.Tail512`). Below, the Falcon-1024
objects. -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory LatticeCrypto FalconPrecision.Exec FalconPrecision.Errors
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- **Triangle inequality** for finite sums of squares. -/
theorem sum_sq_add_le_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, (f i + g i) ^ 2 ≤ (√(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2)) ^ 2 := by
  have hf : √(∑ i ∈ s, f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (f i))
  have hg : √(∑ i ∈ s, g i ^ 2) ^ 2 = ∑ i ∈ s, g i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))
  calc ∑ i ∈ s, (f i + g i) ^ 2
      = ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i ∈ s, f i ^ 2 + 2 * (√(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2)) +
        ∑ i ∈ s, g i ^ 2 := by gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt s f g
    _ = _ := by rw [add_sq, hf, hg]; ring

/-- The constants at `N` calls: `κ = (1 + ε)/(1 − ε) ≥ 1` and `η′ = η_W/(2·N·κ^n) ∈ (0, 1)`. -/
theorem tail_constsG {ε ηW : ℝ} (N n : ℕ) (hN : 0 < N) (hη0 : 0 < ηW) (hη1 : ηW < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 ≤ (1 + ε) / (1 - ε) ∧ 0 < ηW / (2 * N * ((1 + ε) / (1 - ε)) ^ n) ∧
      ηW / (2 * N * ((1 + ε) / (1 - ε)) ^ n) < 1 := by
  have hκ : 1 ≤ (1 + ε) / (1 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hp : 1 ≤ ((1 + ε) / (1 - ε)) ^ n := one_le_pow₀ hκ
  have hNp : (1 : ℝ) ≤ N * ((1 + ε) / (1 - ε)) ^ n :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hN) hp
  have hd : 0 < 2 * (N : ℝ) * ((1 + ε) / (1 - ε)) ^ n := by rw [mul_assoc]; linarith
  exact ⟨hκ, div_pos hη0 hd, (div_lt_one hd).2 (by rw [mul_assoc]; linarith)⟩

/-- `ξ = √(2 ln(1/η))`: `ξ² = 2 ln(1/η)` and `η·exp(ξ²/2) = 1`. -/
theorem tail_xi {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    √(2 * Real.log (1 / η)) ^ 2 = 2 * Real.log (1 / η) ∧
      η * Real.exp (√(2 * Real.log (1 / η)) ^ 2 / 2) = 1 := by
  have hl : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hs : √(2 * Real.log (1 / η)) ^ 2 = 2 * Real.log (1 / η) := Real.sq_sqrt (by linarith)
  refine ⟨hs, ?_⟩
  rw [hs, show 2 * Real.log (1 / η) / 2 = Real.log (1 / η) by ring,
    Real.exp_log (one_div_pos.2 h0), mul_one_div_cancel h0.ne']

/-- **The moment bound under the smoothing bound** on a leaf range `[σlo, σmax]`, `0 < σlo`
(Lemma B.4 item 2): `E[exp(a(z − u))] ≤ κ·exp(σ²a²/2)`, `z ~ D_{σ,u}`, `κ = (1 + ε)/(1 − ε)`. -/
theorem lintegral_exp_le_of_sumG {σlo σmax ε : ℝ} (hlo : 0 < σlo) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hA4 : ∀ σ c : ℝ, σ ∈ Set.Icc σlo σmax →
      (1 - ε) * √(2 * Real.pi) * σ ≤ discreteGaussianSum σ c ∧
        discreteGaussianSum σ c ≤ (1 + ε) * √(2 * Real.pi) * σ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc σlo σmax) (u a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
      ENNReal.ofReal ((1 + ε) / (1 - ε) * Real.exp (σ ^ 2 * a ^ 2 / 2)) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le hlo hσ.1
  rw [GaussTail.lintegral_exp_eq σ u a hσ0, GaussTail.tsum_pmf_mul_exp σ u a hσ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (hA4 σ (u + σ ^ 2 * a) hσ).2
  have h2 := (hA4 σ u hσ).1
  have hr : discreteGaussianSum σ (u + σ ^ 2 * a) / discreteGaussianSum σ u ≤
      (1 + ε) / (1 - ε) := by
    rw [div_le_div_iff₀ (discreteGaussianSum_pos σ u hσ0) (by linarith)]
    calc discreteGaussianSum σ (u + σ ^ 2 * a) * (1 - ε)
        ≤ (1 + ε) * √(2 * Real.pi) * σ * (1 - ε) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (1 + ε) * ((1 - ε) * √(2 * Real.pi) * σ) := by ring
      _ ≤ (1 + ε) * discreteGaussianSum σ u := mul_le_mul_of_nonneg_left h2 (by linarith)
  rw [mul_div_assoc, mul_comm ((1 + ε) / (1 - ε))]
  exact mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le

/-- A call at a stored leaf in `[σlo, σmax]` leaves the box with probability at most
`boxTailG σlo σmax`. -/
theorem gauss_box_le_boxTailG {σlo σmax σ : ℝ} (hσ : σ ∈ Set.Icc σlo σmax) (t : ℝ) :
    discreteGaussianMeasure σ t {z : ℤ | boxY ≤ |(z : ℝ) - t|} ≤ boxTailG σlo σmax := by
  unfold boxTailG
  exact le_iSup₂_of_le σ hσ (le_iSup_of_le t le_rfl)

section PotentialG

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}
  (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) (C : Choices) (δq : ℕ → ℚ)
  (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1))

/-- The offset sum `Xᵢ(h) = Σ_{j < min(i, |h|)} Kᵢⱼ eⱼ(h)` at size `2^(L+1)`. -/
noncomputable def offXG (h : List ℤ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min i h.length), Ln.Kmat C δq k i j * eAtG E C δq k c h j

/-- The variance sum `Σ_{j < min(i, n)} Kᵢⱼ² σ̃ⱼ²` after `n` answers at size `2^(L+1)`. -/
noncomputable def varVG (n i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min i n), Ln.Kmat C δq k i j ^ 2 * Ln.σs C δq k j ^ 2

/-- The remainder term `ρᵢ(h) = rᵢ(h) + Σ_{j<i} Kᵢⱼ rⱼ(h)` at size `2^(L+1)`. -/
noncomputable def remRG (h : List ℤ) (i : ℕ) : ℝ :=
  rAtG E Ln C δq k c h i + ∑ j ∈ Finset.range i, Ln.Kmat C δq k i j * rAtG E Ln C δq k c h j

/-- The slope `sᵢ = ξ/√Vᵢ` at size `2^(L+1)`. -/
noncomputable def tailSG (ξ : ℝ) (i : ℕ) : ℝ := ξ / √(varVG Ln C δq k i i)

/-- The exponent `θ sᵢ Xᵢ(h) − sᵢ² Vᵢ(h)/2` at size `2^(L+1)`. -/
noncomputable def tailEG (ξ : ℝ) (h : List ℤ) (i : ℕ) (θ : ℝ) : ℝ :=
  θ * tailSG Ln C δq k ξ i * offXG E Ln C δq k c h i -
    tailSG Ln C δq k ξ i ^ 2 * varVG Ln C δq k h.length i / 2

/-- The moment `κ^(Nc−|h|)·η·exp(θ sᵢ Xᵢ(h) − sᵢ² Vᵢ(h)/2)` at `Nc` calls. -/
noncomputable def tailZG (Nc : ℕ) (κ η ξ : ℝ) (h : List ℤ) (i : ℕ) (θ : ℝ) : ℝ :=
  κ ^ (Nc - h.length) * η * Real.exp (tailEG E Ln C δq k c ξ h i θ)

/-- The potential at `Nc` calls and stored leaves in `[σlo, σmax]`: the remaining box exits and
the moments of both signs. -/
noncomputable def tailPhiG (Nc : ℕ) (σlo σmax κ η ξ : ℝ) (h : List ℤ) : ℝ≥0∞ :=
  ((Nc - h.length : ℕ) : ℝ≥0∞) * boxTailG σlo σmax + ∑ i ∈ Finset.range Nc,
    (ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i 1) +
      ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i (-1)))

/-- The invariant at size `2^(L+1)`: a history of the attempt in the box, with the budget its
calls leave. -/
def tailInvG (Wtail : ℝ) (h : List ℤ) (W : ℝ) : Prop :=
  RunHistG E C δq k c h ∧ InBoxG E C δq k c boxY h ∧
    W = Wtail - ∑ j ∈ Finset.range h.length,
      (offXG E Ln C δq k c h j + remRG E Ln C δq k c h j) ^ 2 / Ln.σs C δq k j ^ 2

theorem rAt_takeG (h : List ℤ) {j m : ℕ} (hj : j ≤ m) :
    rAtG E Ln C δq k c (h.take m) j = rAtG E Ln C δq k c h j := by
  simp only [rAtG, tbarAtG, List.take_take, min_eq_left hj]

theorem remR_takeG (h : List ℤ) {i m : ℕ} (hi : i ≤ m) :
    remRG E Ln C δq k c (h.take m) i = remRG E Ln C δq k c h i := by
  rw [remRG, remRG, rAt_takeG E Ln C δq k c h hi]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    rw [rAt_takeG E Ln C δq k c h ((Finset.mem_range.1 hj).le.trans hi)])

theorem remR_appendG (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    remRG E Ln C δq k c (h ++ [z]) i = remRG E Ln C δq k c h i := by
  rw [← remR_takeG E Ln C δq k c (h ++ [z]) hi, List.take_left' rfl]

theorem eAt_appendG (h : List ℤ) (z : ℤ) {l : ℕ} (hl : l < h.length) :
    eAtG E C δq k c (h ++ [z]) l = eAtG E C δq k c h l := by
  rw [eAtG, eAtG, tbarAtG, tbarAtG, List.take_append_of_le_length hl.le,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]

theorem eAt_append_selfG (h : List ℤ) (z : ℤ) :
    eAtG E C δq k c (h ++ [z]) h.length =
      z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0 := by
  rw [eAtG, tbarAtG, List.take_left' rfl, List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  simp

theorem offX_append_leG (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    offXG E Ln C δq k c (h ++ [z]) i = offXG E Ln C δq k c h i := by
  have h1 : min i (h ++ [z]).length = i := by
    rw [List.length_append, List.length_singleton]; omega
  rw [offXG, offXG, h1, min_eq_left hi]
  exact Finset.sum_congr rfl fun j hj => by
    rw [eAt_appendG E C δq k c h z ((Finset.mem_range.1 hj).trans_le hi)]

theorem offX_append_ltG (h : List ℤ) (z : ℤ) {i : ℕ} (hi : h.length < i) :
    offXG E Ln C δq k c (h ++ [z]) i = offXG E Ln C δq k c h i +
      Ln.Kmat C δq k i h.length * (z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0) := by
  have h1 : min i (h ++ [z]).length = h.length + 1 := by
    rw [List.length_append, List.length_singleton]; omega
  rw [offXG, offXG, h1, min_eq_right hi.le, Finset.sum_range_succ, eAt_append_selfG]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
    rw [eAt_appendG E C δq k c h z (Finset.mem_range.1 hj)])

theorem varV_of_leG {n i : ℕ} (hi : i ≤ n) : varVG Ln C δq k n i = varVG Ln C δq k i i := by
  rw [varVG, varVG, min_eq_left hi, min_self]

theorem varV_succG {n i : ℕ} (hi : n < i) :
    varVG Ln C δq k (n + 1) i =
      varVG Ln C δq k n i + Ln.Kmat C δq k i n ^ 2 * Ln.σs C δq k n ^ 2 := by
  rw [varVG, varVG, min_eq_right (Nat.succ_le_of_lt hi), min_eq_right hi.le,
    Finset.sum_range_succ]

theorem varV_nonnegG (n i : ℕ) : 0 ≤ varVG Ln C δq k n i :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem tailE_append_leG (ξ θ : ℝ) (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    tailEG E Ln C δq k c ξ (h ++ [z]) i θ = tailEG E Ln C δq k c ξ h i θ := by
  rw [tailEG, tailEG, offX_append_leG E Ln C δq k c h z hi, List.length_append,
    List.length_singleton, varV_of_leG Ln C δq k (hi.trans (Nat.le_succ _)),
    varV_of_leG Ln C δq k hi]

theorem tailE_append_ltG (ξ θ : ℝ) (h : List ℤ) (z : ℤ) {i : ℕ} (hi : h.length < i) :
    tailEG E Ln C δq k c ξ (h ++ [z]) i θ = tailEG E Ln C δq k c ξ h i θ -
      tailSG Ln C δq k ξ i ^ 2 * Ln.Kmat C δq k i h.length ^ 2 * Ln.σs C δq k h.length ^ 2 / 2 +
      θ * tailSG Ln C δq k ξ i * Ln.Kmat C δq k i h.length *
        (z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0) := by
  rw [tailEG, tailEG, offX_append_ltG E Ln C δq k c h z hi, List.length_append,
    List.length_singleton, varV_succG Ln C δq k hi]
  ring

/-- `Xᵢ = 0` when `Vᵢ = 0` (the leaves are nonzero), at size `2^(L+1)`. -/
theorem offX_eq_zeroG {i : ℕ} (hσ : ∀ j < i, Ln.σs C δq k j ≠ 0)
    (h0 : varVG Ln C δq k i i = 0) (h : List ℤ) : offXG E Ln C δq k c h i = 0 := by
  rw [varVG, min_self, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h0
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j < i := (Finset.mem_range.1 hj).trans_le (min_le_left _ _)
  rcases mul_eq_zero.1 (h0 j (Finset.mem_range.2 hj')) with h1 | h1
  · rw [(pow_eq_zero_iff two_ne_zero).1 h1, zero_mul]
  · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h1) (hσ j hj')

/-- The potential at the empty history, at `Nc` calls. -/
theorem tailPhi_nilG (Nc : ℕ) (σlo σmax : ℝ) {κ η : ℝ} (ξ : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ [] =
      ENNReal.ofReal (2 * Nc * κ ^ Nc * η) + Nc * boxTailG σlo σmax := by
  have hZ : ∀ i θ, tailZG E Ln C δq k c Nc κ η ξ [] i θ = κ ^ Nc * η := fun i θ => by
    simp [tailZG, tailEG, offXG, varVG]
  have hx : 0 ≤ κ ^ Nc * η := mul_nonneg (pow_nonneg hκ _) hη
  simp only [tailPhiG, hZ, List.length_nil, Nat.sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [add_comm (_ * boxTailG σlo σmax), ← ENNReal.ofReal_add hx hx,
    show 2 * (Nc : ℝ) * κ ^ Nc * η = Nc * (κ ^ Nc * η + κ ^ Nc * η) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

variable {E Ln C δq k c} {Nc : ℕ} {σlo σmax D M B : ℝ}

/-- **`HLin` at a history of the attempt** at size `2^(L+1)`: the call's stored leaf, its range,
and `Δ = Xₙ + ρₙ`. -/
theorem lin_atG (hE : CallEmbedSpecG.{u} Nc check64 E) (hL : HLinG E Ln)
    (hCk : HCheckG Nc σlo σmax E Ln D M B) (hS : ScopeG L C) (hc : ∀ i, |c i| < 12289)
    {h : List ℤ} {q : Falcon.CallP} (hh : RunHistG E C δq k c h)
    (hn : E.next C δq k c h = some q) :
    q.σbar = Ln.σs C δq k h.length ∧ q.σbar ∈ Set.Icc σlo σmax ∧
      q.tbar - q.t = offXG E Ln C δq k c h h.length + remRG E Ln C δq k c h h.length := by
  obtain ⟨hs, -, hd⟩ := (hL C hS δq k).2 c hc h q hh hn
  obtain ⟨h1, h2⟩ := (hCk C hS δq k).1 h.length (hE.calls C δq k c h q hn)
  refine ⟨hs, ⟨by rw [hs]; exact h1, by rw [hs]; exact h2⟩, ?_⟩
  rw [hd, offXG, remRG, min_self]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem σs_posG (hlo : 0 < σlo) (hCk : HCheckG Nc σlo σmax E Ln D M B) (hS : ScopeG L C)
    {j : ℕ} (hj : j < Nc) : 0 < Ln.σs C δq k j :=
  lt_of_lt_of_le hlo ((hCk C hS δq k).1 j hj).1

/-- **Small offsets keep the budget** at size `2^(L+1)`, `Nc = 2^(L+2)` (Lemma 4.14's proof,
(L8)-(L15), p. 351): if `Xᵢ² ≤ ξ² Vᵢ` for every `i ≤ |h|`, the partial sum
`Σ_{j ≤ |h|} (Xⱼ + ρⱼ)²/σ̃ⱼ²` is at most `W_tail`. -/
theorem sum_le_wtail_of_smallG (hNc : Nc = 2 ^ (L + 2)) (hE : CallEmbedSpecG.{u} Nc check64 E)
    (hCk : HCheckG Nc σlo σmax E Ln D M B) (hS : ScopeG L C) (hc : ∀ i, |c i| < 12289)
    {ξ Wtail : ℝ} (hWT : (√(ξ ^ 2 * M) + √B) ^ 2 ≤ Wtail) {h : List ℤ}
    (hbox : InBoxG E C δq k c boxY h) (hl : h.length < Nc)
    (hsmall : ∀ i ≤ h.length, offXG E Ln C δq k c h i ^ 2 ≤ ξ ^ 2 * varVG Ln C δq k i i) :
    ∑ j ∈ Finset.range (h.length + 1),
      (offXG E Ln C δq k c h j + remRG E Ln C δq k c h j) ^ 2 / Ln.σs C δq k j ^ 2 ≤ Wtail := by
  have hsub : Finset.range (h.length + 1) ⊆ Finset.range Nc :=
    Finset.range_subset_range.2 (by omega)
  have ha : ∑ j ∈ Finset.range (h.length + 1), (offXG E Ln C δq k c h j / Ln.σs C δq k j) ^ 2 ≤
      ξ ^ 2 * M := by
    calc _ ≤ ∑ j ∈ Finset.range (h.length + 1),
          ξ ^ 2 * (varVG Ln C δq k j j / Ln.σs C δq k j ^ 2) :=
          Finset.sum_le_sum fun j hj => by
            rw [div_pow, mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (hsmall j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range Nc, ξ ^ 2 * (varVG Ln C δq k j j / Ln.σs C δq k j ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (sq_nonneg _) (div_nonneg (varV_nonnegG Ln C δq k j j) (sq_nonneg _))
      _ = ξ ^ 2 * ∑ i ∈ Finset.range Nc, ∑ j ∈ Finset.range i,
          Ln.Kmat C δq k i j ^ 2 * Ln.σs C δq k j ^ 2 / Ln.σs C δq k i ^ 2 := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ => by
            rw [varVG, min_self, Finset.sum_div])
      _ ≤ ξ ^ 2 * M := mul_le_mul_of_nonneg_left (hCk C hS δq k).2.2.1 (sq_nonneg _)
  obtain ⟨h', hl', ht', hr', hb'⟩ :=
    inBox_extendG hE C hS.adm hS.rchk δq k c hc (by norm_num [boxY]) h hbox
      (by rw [← hNc]; exact hl.le)
  have hb : ∑ j ∈ Finset.range (h.length + 1), (remRG E Ln C δq k c h j / Ln.σs C δq k j) ^ 2 ≤
      B := by
    calc _ = ∑ j ∈ Finset.range (h.length + 1),
          remRG E Ln C δq k c h' j ^ 2 / Ln.σs C δq k j ^ 2 :=
          Finset.sum_congr rfl fun j hj => by
            rw [div_pow, ← remR_takeG E Ln C δq k c h'
              (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ht']
      _ ≤ ∑ j ∈ Finset.range Nc, remRG E Ln C δq k c h' j ^ 2 / Ln.σs C δq k j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ B := (hCk C hS δq k).2.2.2 c hc h' (hl'.trans hNc.symm) hr' hb'
  calc _ = ∑ j ∈ Finset.range (h.length + 1),
        (offXG E Ln C δq k c h j / Ln.σs C δq k j +
          remRG E Ln C δq k c h j / Ln.σs C δq k j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [← add_div, div_pow]
    _ ≤ _ := sum_sq_add_le_sq _ _ _
    _ ≤ (√(ξ ^ 2 * M) + √B) ^ 2 := by gcongr
    _ ≤ Wtail := hWT

/-- A large offset of one sign makes its moment at least `1`, at `Nc` calls. -/
theorem one_le_tailZG {κ η ξ θ : ℝ} (hκ : 1 ≤ κ) (hη0 : 0 < η)
    (hη : η * Real.exp (ξ ^ 2 / 2) = 1) (hξ : 0 ≤ ξ) {h : List ℤ} {i : ℕ} (hi : i ≤ h.length)
    (hV : 0 < varVG Ln C δq k i i)
    (hθX : ξ * √(varVG Ln C δq k i i) ≤ θ * offXG E Ln C δq k c h i) :
    1 ≤ tailZG E Ln C δq k c Nc κ η ξ h i θ := by
  have hr : 0 < √(varVG Ln C δq k i i) := Real.sqrt_pos.2 hV
  have hsV : tailSG Ln C δq k ξ i * √(varVG Ln C δq k i i) = ξ := div_mul_cancel₀ ξ hr.ne'
  have h1 : tailSG Ln C δq k ξ i ^ 2 * varVG Ln C δq k i i = ξ ^ 2 := by
    calc _ = (tailSG Ln C δq k ξ i * √(varVG Ln C δq k i i)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hV.le]
      _ = ξ ^ 2 := by rw [hsV]
  have h2 : ξ ^ 2 ≤ θ * tailSG Ln C δq k ξ i * offXG E Ln C δq k c h i := by
    calc ξ ^ 2 = tailSG Ln C δq k ξ i * (ξ * √(varVG Ln C δq k i i)) := by
          rw [mul_left_comm, hsV, sq]
      _ ≤ tailSG Ln C δq k ξ i * (θ * offXG E Ln C δq k c h i) :=
          mul_le_mul_of_nonneg_left hθX (div_nonneg hξ hr.le)
      _ = _ := by ring
  have hexp : ξ ^ 2 / 2 ≤ tailEG E Ln C δq k c ξ h i θ := by
    rw [tailEG, varV_of_leG Ln C δq k hi]
    linarith [h1, h2]
  rw [tailZG]
  calc (1 : ℝ) ≤ κ ^ (Nc - h.length) := one_le_pow₀ hκ
    _ = κ ^ (Nc - h.length) * (η * Real.exp (ξ ^ 2 / 2)) := by rw [hη, mul_one]
    _ ≤ κ ^ (Nc - h.length) * (η * Real.exp (tailEG E Ln C δq k c ξ h i θ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hη0.le)
          (pow_nonneg (by linarith) _)
    _ = _ := (mul_assoc _ _ _).symm

/-- **A large offset makes the potential at least `1`** at `Nc` calls (Lemma B.5 item 2 at the
firing call). -/
theorem one_le_tailPhi_of_largeG (hlo : 0 < σlo) (hCk : HCheckG Nc σlo σmax E Ln D M B)
    (hS : ScopeG L C) {κ η ξ : ℝ} (hκ : 1 ≤ κ) (hη0 : 0 < η) (hη : η * Real.exp (ξ ^ 2 / 2) = 1)
    (hξ : 0 ≤ ξ) {h : List ℤ} (hl : h.length < Nc) {i : ℕ} (hi : i ≤ h.length)
    (hgt : ξ ^ 2 * varVG Ln C δq k i i < offXG E Ln C δq k c h i ^ 2) :
    1 ≤ tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ h := by
  have hV : 0 < varVG Ln C δq k i i := by
    refine lt_of_le_of_ne (varV_nonnegG Ln C δq k i i) fun h0 => ?_
    rw [offX_eq_zeroG E Ln C δq k c (fun j hj => (σs_posG hlo hCk hS (by omega)).ne') h0.symm h,
      ← h0] at hgt
    simp at hgt
  have hX : ξ * √(varVG Ln C δq k i i) < |offXG E Ln C δq k c h i| := by
    have := sq_lt_sq.1 (show (ξ * √(varVG Ln C δq k i i)) ^ 2 < offXG E Ln C δq k c h i ^ 2 by
      rw [mul_pow, Real.sq_sqrt hV.le]; exact hgt)
    rwa [abs_of_nonneg (by positivity)] at this
  rw [tailPhiG]
  refine le_trans ?_ (le_add_left (Finset.single_le_sum (f := fun i =>
    ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i 1) +
      ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i (-1))) (fun _ _ => zero_le)
    (Finset.mem_range.2 (by omega : i < Nc))))
  rcases le_or_gt 0 (offXG E Ln C δq k c h i) with h0 | h0
  · refine le_add_right (ENNReal.one_le_ofReal.2 (one_le_tailZG hκ hη0 hη hξ hi hV ?_))
    rw [abs_of_nonneg h0] at hX
    linarith [hX]
  · refine le_add_left (ENNReal.one_le_ofReal.2 (one_le_tailZG hκ hη0 hη hξ hi hV ?_))
    rw [abs_of_neg h0] at hX
    linarith [hX]

/-- **Firing makes the potential at least `1`** at size `2^(L+1)`, `Nc = 2^(L+2)`: when the
budget stops the next call of a history meeting the invariant, some offset is large (Lemma 4.14's
proof, (L16)-(L20), p. 351). -/
theorem one_le_tailPhi_of_fireG (hNc : Nc = 2 ^ (L + 2)) (hlo : 0 < σlo)
    (hE : CallEmbedSpecG.{u} Nc check64 E) (hL : HLinG E Ln)
    (hCk : HCheckG Nc σlo σmax E Ln D M B) (hS : ScopeG L C) (hc : ∀ i, |c i| < 12289)
    {κ η ξ Wtail W : ℝ} (hκ : 1 ≤ κ) (hη0 : 0 < η) (hη : η * Real.exp (ξ ^ 2 / 2) = 1)
    (hξ : 0 ≤ ξ) (hWT : (√(ξ ^ 2 * M) + √B) ^ 2 ≤ Wtail) {h : List ℤ} {q : Falcon.CallP}
    (hI : tailInvG E Ln C δq k c Wtail h W) (hn : E.next C δq k c h = some q)
    (hq : W < (q.tbar - q.t) ^ 2 / q.σbar ^ 2) :
    1 ≤ tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ h := by
  obtain ⟨hh, hbox, hW⟩ := hI
  obtain ⟨hs, -, hd⟩ := lin_atG hE hL hCk hS hc hh hn
  have hl := hE.calls C δq k c h q hn
  by_cases hsmall : ∀ i ≤ h.length, offXG E Ln C δq k c h i ^ 2 ≤ ξ ^ 2 * varVG Ln C δq k i i
  · have h1 := sum_le_wtail_of_smallG hNc hE hCk hS hc hWT hbox hl hsmall
    rw [Finset.sum_range_succ] at h1
    rw [hd, hs] at hq
    exfalso
    linarith [h1, hq, hW]
  · push Not at hsmall
    obtain ⟨i, hi, hgt⟩ := hsmall
    exact one_le_tailPhi_of_largeG hlo hCk hS hκ hη0 hη hξ hl hi hgt

/-- **One step of a moment** at `Nc` calls (Lemma B.5's recursion at one call): its mean over the
answer is at most its value before. -/
theorem lintegral_tailZ_leG {κ η ξ θ : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η) (hθ : θ ^ 2 = 1)
    (hmgf : ∀ σ : ℝ, σ ∈ Set.Icc σlo σmax → ∀ u a : ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
        ENNReal.ofReal (κ * Real.exp (σ ^ 2 * a ^ 2 / 2)))
    {h : List ℤ} {q : Falcon.CallP} (hn : E.next C δq k c h = some q) (hl : h.length < Nc)
    (hs : q.σbar = Ln.σs C δq k h.length) (hσ : q.σbar ∈ Set.Icc σlo σmax) (i : ℕ) :
    ∫⁻ z, ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ (h ++ [z]) i θ)
        ∂discreteGaussianMeasure q.σbar q.tbar ≤
      ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i θ) := by
  have := isProbabilityMeasure_discreteGaussianMeasure q.σbar q.tbar q.hσbar
  have hκ0 : 0 ≤ κ := by linarith
  have hpow : κ ^ (Nc - h.length) = κ ^ (Nc - (h.length + 1)) * κ := by
    rw [← pow_succ]; congr 1; omega
  have hlen : ∀ z : ℤ, Nc - (h ++ [z]).length = Nc - (h.length + 1) := fun z => by
    rw [List.length_append, List.length_singleton]
  rcases le_or_gt i h.length with hi | hi
  · have hz : ∀ z : ℤ, ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ (h ++ [z]) i θ) =
        ENNReal.ofReal (κ ^ (Nc - (h.length + 1)) * η *
          Real.exp (tailEG E Ln C δq k c ξ h i θ)) := fun z => by
      rw [tailZG, hlen, tailE_append_leG E Ln C δq k c ξ θ h z hi]
    rw [lintegral_congr hz, lintegral_const, measure_univ, mul_one, tailZG, hpow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg hκ0 _) hκ) hη)
      (Real.exp_pos _).le)
  · have hP : ∀ x : ℝ, 0 ≤ κ ^ (Nc - (h.length + 1)) * η * Real.exp x := fun x =>
      mul_nonneg (mul_nonneg (pow_nonneg hκ0 _) hη) (Real.exp_pos _).le
    have hz : ∀ z : ℤ, ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ (h ++ [z]) i θ) =
        ENNReal.ofReal (κ ^ (Nc - (h.length + 1)) * η *
          Real.exp (tailEG E Ln C δq k c ξ h i θ - tailSG Ln C δq k ξ i ^ 2 *
            Ln.Kmat C δq k i h.length ^ 2 * Ln.σs C δq k h.length ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (θ * tailSG Ln C δq k ξ i * Ln.Kmat C δq k i h.length *
          (z - q.tbar))) := fun z => by
      rw [← ENNReal.ofReal_mul (hP _), tailZG, hlen,
        tailE_append_ltG E Ln C δq k c ξ θ h z hi, hn, Option.map_some, Option.getD_some,
        Real.exp_add, ← mul_assoc]
    rw [lintegral_congr hz, lintegral_const_mul _ (measurable_of_countable _)]
    refine (mul_le_mul_of_nonneg_left (hmgf q.σbar hσ q.tbar _) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (hP _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have he : Real.exp (tailEG E Ln C δq k c ξ h i θ - tailSG Ln C δq k ξ i ^ 2 *
        Ln.Kmat C δq k i h.length ^ 2 * Ln.σs C δq k h.length ^ 2 / 2) *
        Real.exp (Ln.σs C δq k h.length ^ 2 *
          (θ * tailSG Ln C δq k ξ i * Ln.Kmat C δq k i h.length) ^ 2 / 2) =
        Real.exp (tailEG E Ln C δq k c ξ h i θ) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination (tailSG Ln C δq k ξ i ^ 2 * Ln.Kmat C δq k i h.length ^ 2 *
        Ln.σs C δq k h.length ^ 2 / 2) * hθ
    rw [tailZG, hpow, hs, ← he]
    ring

/-- **One step of the potential** at `Nc` calls (Lemma B.5's recursion and the box exit of one
call). -/
theorem lintegral_tailPhi_leG {κ η ξ : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η)
    (hmgf : ∀ σ : ℝ, σ ∈ Set.Icc σlo σmax → ∀ u a : ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
        ENNReal.ofReal (κ * Real.exp (σ ^ 2 * a ^ 2 / 2)))
    {h : List ℤ} {q : Falcon.CallP} (hn : E.next C δq k c h = some q) (hl : h.length < Nc)
    (hs : q.σbar = Ln.σs C δq k h.length) (hσ : q.σbar ∈ Set.Icc σlo σmax) :
    ∫⁻ z, (if boxY ≤ |(z : ℝ) - q.tbar| then 1 else
        tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ (h ++ [z]))
        ∂discreteGaussianMeasure q.σbar q.tbar ≤ tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ h := by
  have := isProbabilityMeasure_discreteGaussianMeasure q.σbar q.tbar q.hσbar
  have hm : ∀ f : ℤ → ℝ≥0∞, Measurable f := fun f => measurable_of_countable f
  calc _ ≤ ∫⁻ z, ({z : ℤ | boxY ≤ |(z : ℝ) - q.tbar|}.indicator 1 z +
          tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ (h ++ [z]))
          ∂discreteGaussianMeasure q.σbar q.tbar :=
        lintegral_mono fun z => by
          split_ifs with hz
          · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | boxY ≤ |(z : ℝ) - q.tbar|} from hz)]
            exact le_add_right le_rfl
          · exact le_add_left le_rfl
    _ = discreteGaussianMeasure q.σbar q.tbar {z : ℤ | boxY ≤ |(z : ℝ) - q.tbar|} +
          (((Nc - (h.length + 1) : ℕ) : ℝ≥0∞) * boxTailG σlo σmax + ∑ i ∈ Finset.range Nc,
            (∫⁻ z, ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ (h ++ [z]) i 1)
                ∂discreteGaussianMeasure q.σbar q.tbar +
              ∫⁻ z, ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ (h ++ [z]) i (-1))
                ∂discreteGaussianMeasure q.σbar q.tbar)) := by
        rw [lintegral_add_left (hm _), lintegral_indicator_one MeasurableSet.of_discrete]
        congr 1
        simp only [tailPhiG, List.length_append, List.length_singleton]
        rw [lintegral_add_left (hm _), lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun _ _ => hm _]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => lintegral_add_left (hm _) _)
    _ ≤ boxTailG σlo σmax + (((Nc - (h.length + 1) : ℕ) : ℝ≥0∞) * boxTailG σlo σmax +
          ∑ i ∈ Finset.range Nc,
          (ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i 1) +
            ENNReal.ofReal (tailZG E Ln C δq k c Nc κ η ξ h i (-1)))) :=
        add_le_add (gauss_box_le_boxTailG hσ q.tbar) (add_le_add le_rfl (Finset.sum_le_sum
          fun i _ => add_le_add (lintegral_tailZ_leG hκ hη (by norm_num) hmgf hn hl hs hσ i)
            (lintegral_tailZ_leG hκ hη (by norm_num) hmgf hn hl hs hσ i)))
    _ = tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ h := by
        rw [tailPhiG, ← add_assoc]
        congr 1
        rw [show Nc - h.length = Nc - (h.length + 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, add_comm]

/-- **The invariant step** at size `2^(L+1)`: an in-box answer keeps the invariant with the
call's weight charged. -/
theorem tailInv_snocG (hE : CallEmbedSpecG.{u} Nc check64 E) (hL : HLinG E Ln)
    (hCk : HCheckG Nc σlo σmax E Ln D M B) (hS : ScopeG L C) (hc : ∀ i, |c i| < 12289)
    {Wtail W : ℝ} {h : List ℤ} {q : Falcon.CallP} (hI : tailInvG E Ln C δq k c Wtail h W)
    (hn : E.next C δq k c h = some q) (z : ℤ) (hz : |(z : ℝ) - q.tbar| < boxY) :
    tailInvG E Ln C δq k c Wtail (h ++ [z]) (W - (q.tbar - q.t) ^ 2 / q.σbar ^ 2) := by
  obtain ⟨hh, hbox, hW⟩ := hI
  obtain ⟨hs, -, hd⟩ := lin_atG hE hL hCk hS hc hh hn
  refine ⟨hist_snoc hh hn z, inBox_snocG hbox (by rw [hn]; exact hz), ?_⟩
  have hsum : ∑ j ∈ Finset.range h.length, (offXG E Ln C δq k c (h ++ [z]) j +
      remRG E Ln C δq k c (h ++ [z]) j) ^ 2 / Ln.σs C δq k j ^ 2 =
      ∑ j ∈ Finset.range h.length, (offXG E Ln C δq k c h j + remRG E Ln C δq k c h j) ^ 2 /
        Ln.σs C δq k j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [offX_append_leG E Ln C δq k c h z (Finset.mem_range.1 hj).le,
        remR_appendG E Ln C δq k c h z (Finset.mem_range.1 hj).le]
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, hsum, hW, hd, hs,
    offX_append_leG E Ln C δq k c h z le_rfl, remR_appendG E Ln C δq k c h z le_rfl]
  ring

end PotentialG

/-- **`Tail414` at every size**: H's Lemma 4.14 for our chain with the box exits, at size
`2^(L+1)` with `Nc = 2^(L+2)` calls per attempt and stored leaves in `[σlo, σmax]`, `0 < σlo`. For
every `E` meeting `CallEmbedSpecG Nc` and every `Ln` meeting `HLinG` and `HCheckG`, under the
smoothing bound on the leaf range, one signing attempt under `D_{σ̄,t̄}` stops with probability at
most `η_W + Nc·boxTailG σlo σmax ≤ η₁`. -/
theorem tail414G {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L} (Nc : ℕ)
    (σlo σmax : ℝ) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64)
    (D M B ε ηW Wtail η₁ : ℝ) (hNc : Nc = 2 ^ (L + 2)) (hlo : 0 < σlo) :
    Tail414G.{u} Nc σlo σmax E Ln D M B ε ηW Wtail η₁ := by
  intro hE hL hCk _ _ hη0 hη1 hε0 hε1 hA4 hWT hETA ιA aux m _ _ _ _ C hS δq implF hF k c hc
  have hN : 0 < Nc := by rw [hNc]; positivity
  obtain ⟨hκ, hη'0, hη'1⟩ := tail_constsG Nc Nc hN hη0 hη1 hε0 hε1
  obtain ⟨hξ2, hξη⟩ := tail_xi hη'0 hη'1
  set κ := (1 + ε) / (1 - ε)
  set η := ηW / (2 * Nc * κ ^ Nc) with hηd
  set ξ := √(2 * Real.log (1 / η))
  have hWT' : (√(ξ ^ 2 * M) + √B) ^ 2 ≤ Wtail := by
    rwa [hξ2, show 2 * Real.log (1 / η) * M = 2 * M * Real.log (1 / η) by ring]
  have hmgf := fun σ (hσ : σ ∈ Set.Icc σlo σmax) u a =>
    lintegral_exp_le_of_sumG hlo hε0 hε1 hA4 hσ u a
  refine (stopRun_none_le_of_potential (nx := E.next C δq k c) implF
    (fun q => discreteGaussianMeasure q.σbar q.tbar) hF boxY
    (tailPhiG E Ln C δq k c Nc σlo σmax κ η ξ) (tailInvG E Ln C δq k c Wtail)
    (fun h W q hI hn hq => one_le_tailPhi_of_fireG hNc hlo hE hL hCk hS hc hκ hη'0 hξη
      (Real.sqrt_nonneg _) hWT' hI hn hq)
    (fun h W q hI hn _ => by
      obtain ⟨hs, hσ, -⟩ := lin_atG hE hL hCk hS hc hI.1 hn
      exact lintegral_tailPhi_leG hκ hη'0.le hmgf hn (hE.calls C δq k c h q hn) hs hσ)
    (fun h W q hI hn _ z hz => tailInv_snocG hE hL hCk hS hc hI hn z hz)
    (hE.trace aux C δq k c) ⟨fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _), by simp⟩).trans ?_
  have hd : 2 * (Nc : ℝ) * κ ^ Nc ≠ 0 :=
    (mul_pos (mul_pos two_pos (Nat.cast_pos.2 hN)) (pow_pos (by linarith) _)).ne'
  rw [tailPhi_nilG E Ln C δq k c Nc σlo σmax ξ (by linarith) hη'0.le, hηd, mul_div_cancel₀ _ hd]
  exact hETA

/-! ## Falcon-1024 -/

variable {check64 : Check64}

/-- The constants: `κ = (1 + ε)/(1 − ε) ≥ 1` and `η′ = η_W/(2·2048·κ^n) ∈ (0, 1)`. -/
theorem tail_consts {ε ηW : ℝ} (n : ℕ) (hη0 : 0 < ηW) (hη1 : ηW < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    1 ≤ (1 + ε) / (1 - ε) ∧ 0 < ηW / (2 * 2048 * ((1 + ε) / (1 - ε)) ^ n) ∧
      ηW / (2 * 2048 * ((1 + ε) / (1 - ε)) ^ n) < 1 :=
  tail_constsG 2048 n (by norm_num) hη0 hη1 hε0 hε1

/-- **The moment bound under the smoothing bound** (Lemma B.4 item 2):
`E[exp(a(z − u))] ≤ κ·exp(σ²a²/2)`, `z ~ D_{σ,u}`, `κ = (1 + ε)/(1 − ε)`. -/
theorem lintegral_exp_le_of_sum {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hA4 : ∀ σ c : ℝ, σ ∈ Set.Icc σlo1024 σmax1024 →
      (1 - ε) * √(2 * Real.pi) * σ ≤ discreteGaussianSum σ c ∧
        discreteGaussianSum σ c ≤ (1 + ε) * √(2 * Real.pi) * σ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc σlo1024 σmax1024) (u a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
      ENNReal.ofReal ((1 + ε) / (1 - ε) * Real.exp (σ ^ 2 * a ^ 2 / 2)) :=
  lintegral_exp_le_of_sumG (by norm_num [σlo1024]) hε0 hε1 hA4 hσ u a

/-- A call at a stored leaf in range leaves the box with probability at most `boxTail`. -/
theorem gauss_box_le_boxTail {σ : ℝ} (hσ : σ ∈ Set.Icc σlo1024 σmax1024) (t : ℝ) :
    discreteGaussianMeasure σ t {z : ℤ | boxY ≤ |(z : ℝ) - t|} ≤ boxTail :=
  gauss_box_le_boxTailG hσ t

section Potential

variable (E : CallEmbed64 check64) (L : Lin413 check64) (C : Choices) (δq : ℕ → ℚ)
  (k : Key64 C.x C.xn δq check64) (c : ZPoly 10)

/-- The offset sum `Xᵢ(h) = Σ_{j < min(i, |h|)} Kᵢⱼ eⱼ(h)`. -/
noncomputable def offX (h : List ℤ) (i : ℕ) : ℝ :=
  offXG E.toG L.toG C δq k c h i

/-- The variance sum `Σ_{j < min(i, n)} Kᵢⱼ² σ̃ⱼ²` after `n` answers. -/
noncomputable def varV (n i : ℕ) : ℝ :=
  varVG L.toG C δq k n i

/-- The remainder term `ρᵢ(h) = rᵢ(h) + Σ_{j<i} Kᵢⱼ rⱼ(h)`. -/
noncomputable def remR (h : List ℤ) (i : ℕ) : ℝ :=
  remRG E.toG L.toG C δq k c h i

/-- The slope `sᵢ = ξ/√Vᵢ`. -/
noncomputable def tailS (ξ : ℝ) (i : ℕ) : ℝ := tailSG L.toG C δq k ξ i

/-- The exponent `θ sᵢ Xᵢ(h) − sᵢ² Vᵢ(h)/2`. -/
noncomputable def tailE (ξ : ℝ) (h : List ℤ) (i : ℕ) (θ : ℝ) : ℝ :=
  tailEG E.toG L.toG C δq k c ξ h i θ

/-- The moment `κ^(2048−|h|)·η·exp(θ sᵢ Xᵢ(h) − sᵢ² Vᵢ(h)/2)`. -/
noncomputable def tailZ (κ η ξ : ℝ) (h : List ℤ) (i : ℕ) (θ : ℝ) : ℝ :=
  tailZG E.toG L.toG C δq k c 2048 κ η ξ h i θ

/-- The potential: the remaining box exits and the moments of both signs. -/
noncomputable def tailPhi (κ η ξ : ℝ) (h : List ℤ) : ℝ≥0∞ :=
  tailPhiG E.toG L.toG C δq k c 2048 σlo1024 σmax1024 κ η ξ h

/-- The invariant: a history of the attempt in the box, with the budget its calls leave. -/
def tailInv (Wtail : ℝ) (h : List ℤ) (W : ℝ) : Prop :=
  tailInvG E.toG L.toG C δq k c Wtail h W

theorem rAt_take (h : List ℤ) {j m : ℕ} (hj : j ≤ m) :
    rAt E L C δq k c (h.take m) j = rAt E L C δq k c h j :=
  rAt_takeG E.toG L.toG C δq k c h hj

theorem remR_take (h : List ℤ) {i m : ℕ} (hi : i ≤ m) :
    remR E L C δq k c (h.take m) i = remR E L C δq k c h i :=
  remR_takeG E.toG L.toG C δq k c h hi

theorem remR_append (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    remR E L C δq k c (h ++ [z]) i = remR E L C δq k c h i :=
  remR_appendG E.toG L.toG C δq k c h z hi

theorem eAt_append (h : List ℤ) (z : ℤ) {l : ℕ} (hl : l < h.length) :
    eAt E C δq k c (h ++ [z]) l = eAt E C δq k c h l :=
  eAt_appendG E.toG C δq k c h z hl

theorem eAt_append_self (h : List ℤ) (z : ℤ) :
    eAt E C δq k c (h ++ [z]) h.length =
      z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0 :=
  eAt_append_selfG E.toG C δq k c h z

theorem offX_append_le (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    offX E L C δq k c (h ++ [z]) i = offX E L C δq k c h i :=
  offX_append_leG E.toG L.toG C δq k c h z hi

theorem offX_append_lt (h : List ℤ) (z : ℤ) {i : ℕ} (hi : h.length < i) :
    offX E L C δq k c (h ++ [z]) i = offX E L C δq k c h i +
      L.Kmat C δq k i h.length * (z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0) :=
  offX_append_ltG E.toG L.toG C δq k c h z hi

theorem varV_of_le {n i : ℕ} (hi : i ≤ n) : varV L C δq k n i = varV L C δq k i i :=
  varV_of_leG L.toG C δq k hi

theorem varV_succ {n i : ℕ} (hi : n < i) :
    varV L C δq k (n + 1) i = varV L C δq k n i + L.Kmat C δq k i n ^ 2 * L.σs C δq k n ^ 2 :=
  varV_succG L.toG C δq k hi

theorem varV_nonneg (n i : ℕ) : 0 ≤ varV L C δq k n i :=
  varV_nonnegG L.toG C δq k n i

theorem tailE_append_le (ξ θ : ℝ) (h : List ℤ) (z : ℤ) {i : ℕ} (hi : i ≤ h.length) :
    tailE E L C δq k c ξ (h ++ [z]) i θ = tailE E L C δq k c ξ h i θ :=
  tailE_append_leG E.toG L.toG C δq k c ξ θ h z hi

theorem tailE_append_lt (ξ θ : ℝ) (h : List ℤ) (z : ℤ) {i : ℕ} (hi : h.length < i) :
    tailE E L C δq k c ξ (h ++ [z]) i θ = tailE E L C δq k c ξ h i θ -
      tailS L C δq k ξ i ^ 2 * L.Kmat C δq k i h.length ^ 2 * L.σs C δq k h.length ^ 2 / 2 +
      θ * tailS L C δq k ξ i * L.Kmat C δq k i h.length *
        (z - ((E.next C δq k c h).map Falcon.CallP.tbar).getD 0) :=
  tailE_append_ltG E.toG L.toG C δq k c ξ θ h z hi

/-- `Xᵢ = 0` when `Vᵢ = 0` (the leaves are nonzero). -/
theorem offX_eq_zero {i : ℕ} (hσ : ∀ j < i, L.σs C δq k j ≠ 0) (h0 : varV L C δq k i i = 0)
    (h : List ℤ) : offX E L C δq k c h i = 0 :=
  offX_eq_zeroG E.toG L.toG C δq k c hσ h0 h

/-- The potential at the empty history. -/
theorem tailPhi_nil {κ η : ℝ} (ξ : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    tailPhi E L C δq k c κ η ξ [] =
      ENNReal.ofReal (2 * 2048 * κ ^ 2048 * η) + 2048 * boxTail :=
  tailPhi_nilG E.toG L.toG C δq k c 2048 σlo1024 σmax1024 ξ hκ hη

variable {E L C δq k c} {D M B : ℝ}

/-- **`HLin` at a history of the attempt**: the call's stored leaf, its range, and
`Δ = Xₙ + ρₙ`. -/
theorem lin_at (hE : CallEmbedSpec.{u} check64 E) (hL : HLin E L) (hCk : HCheck E L D M B)
    (hS : Scope1024 C) (hc : ∀ i, |c i| < 12289) {h : List ℤ} {q : Falcon.CallP}
    (hh : RunHist E C δq k c h) (hn : E.next C δq k c h = some q) :
    q.σbar = L.σs C δq k h.length ∧ q.σbar ∈ Set.Icc σlo1024 σmax1024 ∧
      q.tbar - q.t = offX E L C δq k c h h.length + remR E L C δq k c h h.length :=
  lin_atG ((callEmbedSpec_eq E).mp hE) ((hLin_eq E L).mp hL) ((hCheck_eq E L D M B).mp hCk)
    ((scope1024_eq C).mp hS) hc hh hn

theorem σs_pos (hCk : HCheck E L D M B) (hS : Scope1024 C) {j : ℕ} (hj : j < 2048) :
    0 < L.σs C δq k j :=
  σs_posG (by norm_num [σlo1024]) ((hCheck_eq E L D M B).mp hCk) ((scope1024_eq C).mp hS) hj

/-- **Small offsets keep the budget** (Lemma 4.14's proof, (L8)-(L15), p. 351): if `Xᵢ² ≤ ξ² Vᵢ`
for every `i ≤ |h|`, the partial sum `Σ_{j ≤ |h|} (Xⱼ + ρⱼ)²/σ̃ⱼ²` is at most `W_tail`. -/
theorem sum_le_wtail_of_small (hE : CallEmbedSpec.{u} check64 E) (hCk : HCheck E L D M B)
    (hS : Scope1024 C) (hc : ∀ i, |c i| < 12289) {ξ Wtail : ℝ}
    (hWT : (√(ξ ^ 2 * M) + √B) ^ 2 ≤ Wtail) {h : List ℤ} (hbox : InBox E C δq k c boxY h)
    (hl : h.length < 2048)
    (hsmall : ∀ i ≤ h.length, offX E L C δq k c h i ^ 2 ≤ ξ ^ 2 * varV L C δq k i i) :
    ∑ j ∈ Finset.range (h.length + 1),
      (offX E L C δq k c h j + remR E L C δq k c h j) ^ 2 / L.σs C δq k j ^ 2 ≤ Wtail :=
  sum_le_wtail_of_smallG (by norm_num) ((callEmbedSpec_eq E).mp hE)
    ((hCheck_eq E L D M B).mp hCk) ((scope1024_eq C).mp hS) hc hWT hbox hl hsmall

/-- A large offset of one sign makes its moment at least `1`. -/
theorem one_le_tailZ {κ η ξ θ : ℝ} (hκ : 1 ≤ κ) (hη0 : 0 < η)
    (hη : η * Real.exp (ξ ^ 2 / 2) = 1) (hξ : 0 ≤ ξ) {h : List ℤ} {i : ℕ} (hi : i ≤ h.length)
    (hV : 0 < varV L C δq k i i)
    (hθX : ξ * √(varV L C δq k i i) ≤ θ * offX E L C δq k c h i) :
    1 ≤ tailZ E L C δq k c κ η ξ h i θ :=
  one_le_tailZG (E := E.toG) (Ln := L.toG) hκ hη0 hη hξ hi hV hθX

/-- **A large offset makes the potential at least `1`** (Lemma B.5 item 2 at the firing call). -/
theorem one_le_tailPhi_of_large (hCk : HCheck E L D M B) (hS : Scope1024 C) {κ η ξ : ℝ}
    (hκ : 1 ≤ κ) (hη0 : 0 < η) (hη : η * Real.exp (ξ ^ 2 / 2) = 1) (hξ : 0 ≤ ξ)
    {h : List ℤ} (hl : h.length < 2048) {i : ℕ} (hi : i ≤ h.length)
    (hgt : ξ ^ 2 * varV L C δq k i i < offX E L C δq k c h i ^ 2) :
    1 ≤ tailPhi E L C δq k c κ η ξ h :=
  one_le_tailPhi_of_largeG (by norm_num [σlo1024]) ((hCheck_eq E L D M B).mp hCk)
    ((scope1024_eq C).mp hS) hκ hη0 hη hξ hl hi hgt

/-- **Firing makes the potential at least `1`**: when the budget stops the next call of a
history meeting the invariant, some offset is large (Lemma 4.14's proof, (L16)-(L20), p. 351). -/
theorem one_le_tailPhi_of_fire (hE : CallEmbedSpec.{u} check64 E) (hL : HLin E L)
    (hCk : HCheck E L D M B) (hS : Scope1024 C) (hc : ∀ i, |c i| < 12289) {κ η ξ Wtail W : ℝ}
    (hκ : 1 ≤ κ) (hη0 : 0 < η) (hη : η * Real.exp (ξ ^ 2 / 2) = 1) (hξ : 0 ≤ ξ)
    (hWT : (√(ξ ^ 2 * M) + √B) ^ 2 ≤ Wtail) {h : List ℤ} {q : Falcon.CallP}
    (hI : tailInv E L C δq k c Wtail h W) (hn : E.next C δq k c h = some q)
    (hq : W < (q.tbar - q.t) ^ 2 / q.σbar ^ 2) :
    1 ≤ tailPhi E L C δq k c κ η ξ h :=
  one_le_tailPhi_of_fireG (by norm_num) (by norm_num [σlo1024]) ((callEmbedSpec_eq E).mp hE)
    ((hLin_eq E L).mp hL) ((hCheck_eq E L D M B).mp hCk) ((scope1024_eq C).mp hS) hc hκ hη0
    hη hξ hWT hI hn hq

/-- **One step of a moment** (Lemma B.5's recursion at one call): its mean over the answer is at
most its value before. -/
theorem lintegral_tailZ_le {κ η ξ θ : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η) (hθ : θ ^ 2 = 1)
    (hmgf : ∀ σ : ℝ, σ ∈ Set.Icc σlo1024 σmax1024 → ∀ u a : ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
        ENNReal.ofReal (κ * Real.exp (σ ^ 2 * a ^ 2 / 2)))
    {h : List ℤ} {q : Falcon.CallP} (hn : E.next C δq k c h = some q) (hl : h.length < 2048)
    (hs : q.σbar = L.σs C δq k h.length) (hσ : q.σbar ∈ Set.Icc σlo1024 σmax1024) (i : ℕ) :
    ∫⁻ z, ENNReal.ofReal (tailZ E L C δq k c κ η ξ (h ++ [z]) i θ)
        ∂discreteGaussianMeasure q.σbar q.tbar ≤
      ENNReal.ofReal (tailZ E L C δq k c κ η ξ h i θ) :=
  lintegral_tailZ_leG (E := E.toG) (Ln := L.toG) hκ hη hθ hmgf hn hl hs hσ i

/-- **One step of the potential** (Lemma B.5's recursion and the box exit of one call). -/
theorem lintegral_tailPhi_le {κ η ξ : ℝ} (hκ : 1 ≤ κ) (hη : 0 ≤ η)
    (hmgf : ∀ σ : ℝ, σ ∈ Set.Icc σlo1024 σmax1024 → ∀ u a : ℝ,
      ∫⁻ z, ENNReal.ofReal (Real.exp (a * (z - u))) ∂discreteGaussianMeasure σ u ≤
        ENNReal.ofReal (κ * Real.exp (σ ^ 2 * a ^ 2 / 2)))
    {h : List ℤ} {q : Falcon.CallP} (hn : E.next C δq k c h = some q) (hl : h.length < 2048)
    (hs : q.σbar = L.σs C δq k h.length) (hσ : q.σbar ∈ Set.Icc σlo1024 σmax1024) :
    ∫⁻ z, (if boxY ≤ |(z : ℝ) - q.tbar| then 1 else tailPhi E L C δq k c κ η ξ (h ++ [z]))
        ∂discreteGaussianMeasure q.σbar q.tbar ≤ tailPhi E L C δq k c κ η ξ h :=
  lintegral_tailPhi_leG (E := E.toG) (Ln := L.toG) hκ hη hmgf hn hl hs hσ

/-- **The invariant step**: an in-box answer keeps the invariant with the call's weight charged. -/
theorem tailInv_snoc (hE : CallEmbedSpec.{u} check64 E) (hL : HLin E L)
    (hCk : HCheck E L D M B) (hS : Scope1024 C) (hc : ∀ i, |c i| < 12289) {Wtail W : ℝ}
    {h : List ℤ} {q : Falcon.CallP} (hI : tailInv E L C δq k c Wtail h W)
    (hn : E.next C δq k c h = some q) (z : ℤ) (hz : |(z : ℝ) - q.tbar| < boxY) :
    tailInv E L C δq k c Wtail (h ++ [z]) (W - (q.tbar - q.t) ^ 2 / q.σbar ^ 2) :=
  tailInv_snocG ((callEmbedSpec_eq E).mp hE) ((hLin_eq E L).mp hL)
    ((hCheck_eq E L D M B).mp hCk) ((scope1024_eq C).mp hS) hc hI hn z hz

end Potential

/-- **`Tail414`**: H's Lemma 4.14 for our chain with the box exits. For every `E` meeting
`CallEmbedSpec` and every `L` meeting `HLin` and `HCheck`, under the smoothing bound on the leaf
range, one signing attempt under `D_{σ̄,t̄}` stops with probability at most
`η_W + 2048·boxTail ≤ η₁`. -/
theorem tail414 (E : CallEmbed64 check64) (L : Lin413 check64) (D M B ε ηW Wtail η₁ : ℝ) :
    Tail414.{u} E L D M B ε ηW Wtail η₁ := by
  rw [tail414_eq]
  exact tail414G 2048 σlo1024 σmax1024 E.toG L.toG D M B ε ηW Wtail η₁ (by norm_num)
    (by norm_num [σlo1024])

end FalconPrecision.Q64
