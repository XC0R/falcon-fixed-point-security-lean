/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SampKeyCheck
public import FalconPrecision.Exec.RangeOfCheck1024

/-! # Word signers in the composed security theorems on keys passing `check`

With `Adm C` (resp. `AdmN 10 C`), which holds the tables and the scale-first order, `checkRange`
follows from `check` (`checkRange_of_check`, every `i ≥ 29`; `checkRange_of_check1024`, every
`i ≥ 31`). So on checked keys the signer whose attempts run on `(i + 64)`-bit words is the
unbounded one (`exec_word_of_check`, `exec_word_of_check1024`, with SamplerZ), and the word
theorems of `Exec.SignWordHop`, `Exec.SignWordHop1024` hold for experiments on keys passing
`check` (resp. `check1024`) alone: `falcon512_exec_word_sampler_vs_true_of_check`
(`29 ≤ i ≤ 64`), `falcon1024_exec_word_sampler_vs_true_of_check`,
`falcon1024_exec_word_sampler_vs_true256_of_check` (`31 ≤ i ≤ 64`; `i = 32`: 32.64, `i = 64`:
64.64), with the signer `execImpl { C with word := some i }` on `specK` (resp. `execImpl1024` on
`specK1024`). `checkedRKeyEquiv`, `checkedRKey1024Equiv`: the keys passing `check` and
`checkRange C i 19` are the keys passing `check`.

Not proved here: that any key passes `check` or `check1024` (not proved for any key); that the
tables pass `twOk` or `twOkN rc 10` (part of `Adm`, `AdmN 10`); what the composed theorems do not
prove otherwise; key expansion `storeC` on words (words reduce only the attempt `signX`); that a
word implementation of each operation computes `Fx.wrap` of the unbounded result. -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto FalconPrecision.RenyiPath
  FalconPrecision.Errors.HopB FalconPrecision.Errors.FFTRec
open scoped ENNReal

namespace FalconPrecision.Exec

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- **Keys passing `check` and `checkRange C i 19` are the keys passing `check`** for `Adm C`,
`i ≥ 29`. -/
def checkedRKeyEquiv (C : Choices) (hC : Adm C) {i : ℕ} (hi : 29 ≤ i) (δq : ℕ → ℚ) :
    CheckedRKey C i δq ≃ CheckedKey C.x C.xn δq where
  toFun k := ⟨k.1, k.2.1⟩
  invFun k := ⟨k.1, k.2, checkRange_of_check C hC.order δq k.1 k.2 hC.tw hi⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Keys passing `check1024` and `checkRange C i 19 · σ1024q` are the keys passing
`check1024`** for `AdmN 10 C`, `i ≥ 31`. -/
def checkedRKey1024Equiv (C : Choices) (hC : AdmN 10 C) {i : ℕ} (hi : 31 ≤ i) (δq : ℕ → ℚ) :
    CheckedRKey1024 C i δq ≃ CheckedKey1024 C.x C.xn δq where
  toFun k := ⟨k.1, k.2.1⟩
  invFun k := ⟨k.1, k.2, checkRange_of_check1024 C hC.order δq k.1 k.2 hC.tw hi⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **On checked keys the word world is the unbounded world**, with SamplerZ: for `Adm C` and
`29 ≤ i ≤ 64`. -/
theorem exec_word_of_check (C : Choices) (hC : Adm C) (δq : ℕ → ℚ) {i : ℕ} (hi : 29 ≤ i)
    (hi64 : i ≤ 64) {m : Type → Type*} [Monad m] [LawfulMonad m] (implA : QueryImpl aux m)
    (S : SampChoices) (ub : ℕ → m ℕ) {α : Type} (oe : OracleComp (specK C.x C.xn aux δq) α) :
    simulateQ (execImpl { C with word := some i } δq implA (samplerZ falcon512S S ub)) oe =
      simulateQ (execImpl C δq implA (samplerZ falcon512S S ub)) oe := by
  refine congrArg (fun impl => simulateQ impl oe) (funext fun t => ?_)
  rcases t with x | kc
  · rfl
  · have e := signX_word C δq i 19 (by omega) hi64 kc.1.1 kc.1.2
      (checkRange_of_check C hC.order δq kc.1.1 kc.1.2 hC.tw hi) (samplerZ falcon512S S ub) kc.2
    rw [clampS_samplerZ, with_word_none C hC.word] at e
    exact e

/-- **On checked keys the word world is the unbounded world at Falcon-1024**, with SamplerZ: for
`AdmN 10 C` and `31 ≤ i ≤ 64`. -/
theorem exec_word_of_check1024 (C : Choices) (hC : AdmN 10 C) (δq : ℕ → ℚ) {i : ℕ}
    (hi : 31 ≤ i) (hi64 : i ≤ 64) {m : Type → Type*} [Monad m] [LawfulMonad m]
    (implA : QueryImpl aux m) (S : SampChoices) (ub : ℕ → m ℕ) {α : Type}
    (oe : OracleComp (specK1024 C.x C.xn aux δq) α) :
    simulateQ (execImpl1024 { C with word := some i } δq implA (samplerZ falcon1024S S ub)) oe =
      simulateQ (execImpl1024 C δq implA (samplerZ falcon1024S S ub)) oe := by
  refine congrArg (fun impl => simulateQ impl oe) (funext fun t => ?_)
  rcases t with x | kc
  · rfl
  · have e := signX_word1024 C δq i 19 (by omega) hi64 kc.1.1 kc.1.2
      (checkRange_of_check1024 C hC.order δq kc.1.1 kc.1.2 hC.tw hi) (samplerZ falcon1024S S ub)
      kc.2
    rw [clampS_samplerZ1024, with_word_none C hC.word] at e
    exact e

section Hop

variable [hA : ∀ t, Countable (aux t)] {m : Type → Type*} [Monad m] [LawfulMonad m]
  [EvalDistSemantics m] [LawfulEvalDistSemantics m]

/-- **The composed theorem on `(i + 64)`-bit words on keys passing `check`** (`29 ≤ i ≤ 64`;
`i = 32`: 32.64; `i = 64`: 64.64): `falcon512_exec_sampler_vs_true_checked` for the signer whose
attempts run on `(i + 64)`-bit words, `execImpl { C with word := some i }`, on every experiment
`oe` on checked keys (`specK`); `checkRange` is discharged by `checkRange_of_check`
(`exec_word_of_check`). Every other hypothesis, and what is not proved, are those of
`falcon512_exec_sampler_vs_true_checked`; not proved also: key expansion `storeC` on words
(words reduce only the attempt `signX`), that a word implementation of each operation computes
`Fx.wrap` of the unbounded result. -/
theorem falcon512_exec_word_sampler_vs_true_of_check [∀ t, Nonempty (aux t)]
    (C : Choices) (hC : Adm C) (hR : C.rchk = none) (hq77 : C.qinv = .w77) (i : ℕ) (hi : 29 ≤ i)
    (hi64 : i ≤ 64) (δq : ℕ → ℚ)
    (K : ℕ) (hK : K ≤ 2 ^ 39) (hδ : (K : ℝ) * s2B (61 / 2) (fun j => (δq j : ℝ)) ≤ 1 / 2 ^ 9)
    (T : ℝ≥0∞) (hT : 1 ≤ T)
    (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (hAE : ∀ x, implE (.inl x) = implA x) (hAM : ∀ x, implM (.inl x) = implA x)
    (hAF : ∀ x, implF (.inl x) = implA x)
    (hE : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
      discreteGaussianMeasure q.σ q.t)
    (hM : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implM (.inr q)) =
      discreteGaussianMeasure q.σbar q.t)
    (hF : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
      discreteGaussianMeasure q.σbar q.tbar)
    (sampI : Fx 64 → Fx 64 → m ℤ)
    (hsamp : ∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (implF (.inr q) : m ℤ) = sampI σ t)
    (hI : ∀ σ t, inRangeB falcon512S σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal)
    (ub : ℕ → m ℕ) (hub : UnifBits ub)
    {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK C.x C.xn aux δq) α) (hq : PathSum (wKC C.x C.xn δq) oe K)
    {s : Set α} (hs : MeasurableSet s)
    (hwin : (2 : ℝ≥0∞) ^ (1 / 64 : ℝ) * (T * 2 ^ (-(126 : ℝ)) + 2 ^ (-(140 : ℝ))) +
        ENNReal.ofReal (if C.samp.shiftRej then 0 else 1 / 2 ^ 61) <
      𝒟[simulateQ (execImpl { C with word := some i } δq implA
        (samplerZ falcon512S C.samp ub)) oe] s) :
    T * (2 : ℝ≥0∞) ^ (-(131 : ℝ)) <
      𝒟[simulateQ implE (runT _ (embed C.x C.xn δq oe))] s + (2 : ℝ≥0∞) ^ (-(141 : ℝ)) := by
  rw [exec_word_of_check C hC δq hi hi64] at hwin
  exact falcon512_exec_sampler_vs_true_checked C hC hR hq77 δq K hK hδ T hT implA implE implM
    implF hAE hAM hAF hE hM hF sampI hsamp hI ub hub oe hq hs hwin

/-- **The composed theorem at Falcon-1024 on `(i + 64)`-bit words on keys passing `check1024`**
(`31 ≤ i ≤ 64`; `i = 32`: 32.64; `i = 64`: 64.64): `falcon1024_exec_sampler_vs_true_checked` for
the signer whose attempts run on `(i + 64)`-bit words, `execImpl1024 { C with word := some i }`,
on every experiment `oe` on checked keys (`specK1024`); `checkRange` is discharged by
`checkRange_of_check1024` (`exec_word_of_check1024`). Every other hypothesis, and what is not
proved, are those of `falcon1024_exec_sampler_vs_true_checked`; not proved also: key expansion
`storeC` on words (words reduce only the attempt `signX`), that a word implementation of each
operation computes `Fx.wrap` of the unbounded result. -/
theorem falcon1024_exec_word_sampler_vs_true_of_check [∀ t, Nonempty (aux t)]
    (C : Choices) (hC : AdmN 10 C) (hR : C.rchk = none) (hq77 : C.qinv = .w77) (i : ℕ)
    (hi : 31 ≤ i) (hi64 : i ≤ 64) (δq : ℕ → ℚ) (K : ℕ) (hK : K ≤ 2 ^ 29)
    (hδ : (K : ℝ) * s2B1024 (83 / 2) (fun j => (δq j : ℝ)) ≤ 1 / 2 ^ 9) (T : ℝ≥0∞) (hT : 1 ≤ T)
    (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (hAE : ∀ x, implE (.inl x) = implA x) (hAM : ∀ x, implM (.inl x) = implA x)
    (hAF : ∀ x, implF (.inl x) = implA x)
    (hE : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
      discreteGaussianMeasure q.σ q.t)
    (hM : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implM (.inr q)) =
      discreteGaussianMeasure q.σbar q.t)
    (hF : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
      discreteGaussianMeasure q.σbar q.tbar)
    (sampI : Fx 64 → Fx 64 → m ℤ)
    (hsamp : ∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (implF (.inr q) : m ℤ) = sampI σ t)
    (hI : ∀ σ t, inRangeB falcon1024S σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal)
    (ub : ℕ → m ℕ) (hub : UnifBits ub)
    {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK1024 C.x C.xn aux δq) α) (hq : PathSum (wKC1024 C.x C.xn δq) oe K)
    {s : Set α} (hs : MeasurableSet s)
    (hwin : (2 : ℝ≥0∞) ^ (1 / 64 : ℝ) * (T * 2 ^ (-(126 : ℝ)) + 2 ^ (-(280 : ℝ))) +
        ENNReal.ofReal (if C.samp.shiftRej then 0 else 1 / 2 ^ 70) <
      𝒟[simulateQ (execImpl1024 { C with word := some i } δq implA
        (samplerZ falcon1024S C.samp ub)) oe] s) :
    T * (2 : ℝ≥0∞) ^ (-(131 : ℝ)) <
      𝒟[simulateQ implE (runT1024 _ (embed1024 C.x C.xn δq oe))] s + (2 : ℝ≥0∞) ^ (-(281 : ℝ)) := by
  rw [exec_word_of_check1024 C hC δq hi hi64] at hwin
  exact falcon1024_exec_sampler_vs_true_checked C hC hR hq77 δq K hK hδ T hT implA implE implM
    implF hAE hAM hAF hE hM hF sampI hsamp hI ub hub oe hq hs hwin

/-- **The composed theorem at Falcon-1024 on `(i + 64)`-bit words, `λ = 256` level, on keys
passing `check1024`** (`31 ≤ i ≤ 64`): `falcon1024_exec_sampler_vs_true256_checked` for the signer
`execImpl1024 { C with word := some i }` on every experiment `oe` on checked keys (`specK1024`);
`checkRange` is discharged by `checkRange_of_check1024` (`exec_word_of_check1024`). Meaningful only
with shift rejection. Every other hypothesis, and what is not proved, are those of
`falcon1024_exec_sampler_vs_true256_checked`; not proved also: key expansion `storeC` on words
(words reduce only the attempt `signX`), that a word implementation of each operation computes
`Fx.wrap` of the unbounded result. -/
theorem falcon1024_exec_word_sampler_vs_true256_of_check [∀ t, Nonempty (aux t)]
    (C : Choices) (hC : AdmN 10 C) (hR : C.rchk = none) (hq77 : C.qinv = .w77) (i : ℕ)
    (hi : 31 ≤ i) (hi64 : i ≤ 64) (δq : ℕ → ℚ) (K : ℕ) (hK : K ≤ 2 ^ 29)
    (hδ : (K : ℝ) * s2B1024 (83 / 2) (fun j => (δq j : ℝ)) ≤ 1 / 2 ^ 10) (T : ℝ≥0∞) (hT : 1 ≤ T)
    (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (hAE : ∀ x, implE (.inl x) = implA x) (hAM : ∀ x, implM (.inl x) = implA x)
    (hAF : ∀ x, implF (.inl x) = implA x)
    (hE : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
      discreteGaussianMeasure q.σ q.t)
    (hM : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implM (.inr q)) =
      discreteGaussianMeasure q.σbar q.t)
    (hF : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
      discreteGaussianMeasure q.σbar q.tbar)
    (sampI : Fx 64 → Fx 64 → m ℤ)
    (hsamp : ∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (implF (.inr q) : m ℤ) = sampI σ t)
    (hI : ∀ σ t, inRangeB falcon1024S σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal)
    (ub : ℕ → m ℕ) (hub : UnifBits ub)
    {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK1024 C.x C.xn aux δq) α) (hq : PathSum (wKC1024 C.x C.xn δq) oe K)
    {s : Set α} (hs : MeasurableSet s)
    (hwin : (2 : ℝ≥0∞) ^ (1 / 64 : ℝ) * (T * 2 ^ (-(254 : ℝ)) + 2 ^ (-(280 : ℝ))) +
        ENNReal.ofReal (if C.samp.shiftRej then 0 else 1 / 2 ^ 70) <
      𝒟[simulateQ (execImpl1024 { C with word := some i } δq implA
        (samplerZ falcon1024S C.samp ub)) oe] s) :
    T * (2 : ℝ≥0∞) ^ (-(259 : ℝ)) <
      𝒟[simulateQ implE (runT1024 _ (embed1024 C.x C.xn δq oe))] s + (2 : ℝ≥0∞) ^ (-(281 : ℝ)) := by
  rw [exec_word_of_check1024 C hC δq hi hi64] at hwin
  exact falcon1024_exec_sampler_vs_true256_checked C hC hR hq77 δq K hK hδ T hT implA implE
    implM implF hAE hAM hAF hE hM hF sampI hsamp hI ub hub oe hq hs hwin

end Hop

end FalconPrecision.Exec
