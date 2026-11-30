/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.TargetG

/-! # The target at `2⁶⁴` signing attempts at Falcon-512

The generic statements of `Q64.TargetG` at Falcon-512: `L = 8`, `params512` (0.6.0's Falcon-512
check thresholds, the defaults of `check`: FFT bounds `255`, `3500`, stored leaves `≥ 1.277833697`,
`lam512q`, leaf constant `σ512q`; the bounds of `KeyB`), `falcon512S`, `Nc = 1024` SamplerZ calls
per attempt, stored leaves in `[σlo512, σmax512] = [1.277833697, 1.8205]` (`falcon512S`'s range),
`lamMin = 126`; the box `boxY = 41.5` and the other shared constants as at Falcon-1024. The
Falcon-512 named hypotheses `HS512` … `Q64FromHyps512` are the generic ones there.

Bridges: 0.6.0's Falcon-512 objects (`CheckedKey`, `SampKey`, `specKS`, `embedS`, `execImplS`,
`specK`, `embed`, `specS`, `runT`) and `Q64.Target`'s (`Key64_512`, `specK64_512`, `wK64_512`,
`embed64_512`, `Scope512`) are the generic ones at these arguments, so `Q64Target512` is
`Q64TargetG 8 params512 falcon512S` (`q64Target512_eq`) and `Q64Final512` is
`Q64FinalG 8 params512 falcon512S 126` (`q64Final512_eq`). The Falcon-512 proofs: `hs512`
(`Q64.SamplerHS512`), `r0_512` (`Q64.R0_512`), `embedE512_spec` (`Q64.Embed512`), `hlin512`,
`check64_sound512` (`Q64.Check64Sound512`), `tail414_512`, `r1_512`, `r2a512`, `r2b512`,
`q64Assembly512` (`Q64.Tail512`), `q64Final512` (`Q64.Final512`). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory LatticeCrypto FalconPrecision.Errors.HopB
  FalconPrecision.Errors.FFSamp FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-! ## The Falcon-512 arguments -/

/-- The thresholds of the Falcon-512 check (`check`'s defaults) and the bounds of `KeyB`. -/
noncomputable def params512 : CheckParams where
  fB := 255
  FB := 3500
  σlo := 1277833697 / 10 ^ 9
  Λq := lam512q
  σq := σ512q
  γf := 255
  γF := 3500
  σl := 1277833697 / 10 ^ 9
  hlo := σmin512_ok
  Λ := lam512
  σ := σ512
  hf := by norm_num
  hF := by norm_num
  hσl := by norm_num
  hΛ := lam512q_bounds
  hσ := σ512_eq
  hσ0 := by norm_num [σ512q]

/-- The stored-leaf lower bound of `falcon512S`. -/
noncomputable def σlo512 : ℝ := 1277833697 / 10 ^ 9

/-- The stored-leaf upper bound of `falcon512S`. -/
noncomputable def σmax512 : ℝ := 18205 / 10000

/-! ## The Falcon-512 instances -/

/-- The call embedding at Falcon-512. -/
abbrev CallEmbed512 (check64 : Check64_512) : Type 1 :=
  CallEmbedG 8 params512 falcon512S check64

/-- The specifying hypotheses of a Falcon-512 call embedding: at most `1024` calls per attempt. -/
abbrev CallEmbedSpec512 (check64 : Check64_512) (E : CallEmbed512 check64) : Prop :=
  CallEmbedSpecG.{u} 1024 check64 E

/-- Lemma 4.13's objects at Falcon-512. -/
abbrev Lin413_512 (check64 : Check64_512) : Type :=
  Lin413G 8 params512 falcon512S check64

/-- `HS` at `falcon512S`. -/
abbrev HS512 (aS εS : BaseBits → ℝ) : Prop :=
  HSG.{u} falcon512S aS εS

section Hyps

variable {check64 : Check64_512}

/-- `HLin` at Falcon-512. -/
abbrev HLin512 (E : CallEmbed512 check64) (Ln : Lin413_512 check64) : Prop :=
  HLinG E Ln

/-- `HTail` at Falcon-512. -/
abbrev HTail512 (E : CallEmbed512 check64) (Wtail η₁ : ℝ) : Prop :=
  HTailG.{u} E Wtail η₁

/-- `HCheck` at Falcon-512: `1024` calls, stored leaves in `[σlo512, σmax512]`. -/
abbrev HCheck512 (E : CallEmbed512 check64) (Ln : Lin413_512 check64) (D M B : ℝ) : Prop :=
  HCheckG 1024 σlo512 σmax512 E Ln D M B

/-- `s1Att` at `1024` calls. -/
noncomputable abbrev s1Att512 (D : ℝ) : ℝ :=
  s1AttG 1024 D

/-- `HBudget` at Falcon-512 (`1024·2⁶⁴` calls in H0). -/
abbrev HBudget512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ) :
    Prop :=
  HBudgetG 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D

/-- `H0` at Falcon-512. -/
abbrev H0_512 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (check64 : Check64_512) : Prop :=
  H0G.{u} 8 params512 falcon512S lam cS check64

/-- `H1` at Falcon-512. -/
abbrev H1_512 (η₁ Wtail : ℝ) (E : CallEmbed512 check64) : Prop :=
  H1G.{u} η₁ Wtail E

/-- `H2a` at Falcon-512. -/
abbrev H2a512 (lam N₀ : ℕ) (Wtail : ℝ) (E : CallEmbed512 check64) : Prop :=
  H2aG.{u} lam N₀ Wtail E

/-- `H2b` at Falcon-512. -/
abbrev H2b512 (lam N₀ : ℕ) (E : CallEmbed512 check64) : Prop :=
  H2bG.{u} lam N₀ E

/-- `R0` at Falcon-512. -/
abbrev R0_512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ)
    (check64 : Check64_512) : Prop :=
  R0G.{u} 8 params512 falcon512S 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D check64

/-- `R1` at Falcon-512. -/
abbrev R1_512 (η₁ Wtail : ℝ) (E : CallEmbed512 check64) : Prop :=
  R1G.{u} 1024 η₁ Wtail E

/-- `R2a` at Falcon-512. -/
abbrev R2a512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed512 check64) (Ln : Lin413_512 check64) : Prop :=
  R2aG.{u} 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D M B E Ln

/-- `R2b` at Falcon-512. -/
abbrev R2b512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed512 check64) (Ln : Lin413_512 check64) : Prop :=
  R2bG.{u} 1024 σlo512 σmax512 lam N₀ aS εS cS η₁ Wtail D M B E Ln

/-- The largest per-call box-exit probability at a stored leaf in `[σlo512, σmax512]`. -/
noncomputable abbrev boxTail512 : ℝ≥0∞ :=
  boxTailG σlo512 σmax512

/-- `Tail414` at Falcon-512: `N = 1024`, stored leaves in `[σlo512, σmax512]`. -/
abbrev Tail414_512 (E : CallEmbed512 check64) (Ln : Lin413_512 check64)
    (D M B ε ηW Wtail η₁ : ℝ) : Prop :=
  Tail414G.{u} 1024 σlo512 σmax512 E Ln D M B ε ηW Wtail η₁

/-- `Q64Assembly` at Falcon-512. -/
abbrev Q64Assembly512 (lam N₀ : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ)
    (check64 : Check64_512) (E : CallEmbed512 check64) : Prop :=
  Q64AssemblyG.{u} 1024 lam N₀ cS η₁ Wtail check64 E

/-- `Q64FromHyps` at Falcon-512 (`Meaningful 126`). -/
abbrev Q64FromHyps512 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (check64 : Check64_512) (E : CallEmbed512 check64)
    (Ln : Lin413_512 check64) : Prop :=
  Q64FromHypsG.{u} 1024 σlo512 σmax512 126 lam N₀ aS εS cS η₁ Wtail D M B check64 E Ln

end Hyps

/-! ## Bridges at Falcon-512

Each `…_eq` below states that a 0.6.0 Falcon-512 object or a definition of `Q64.Target` at
Falcon-512 is the generic one at `L = 8`, `params512`, `falcon512S` (by `rfl` where the bodies
agree, case by case for the query implementations). -/

theorem check64_512_eq : Check64_512 = Check64G 8 := rfl

theorem checkedKey_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    CheckedKey P n δq = CheckedKeyP P n params512 δq 8 := rfl

theorem sampKey_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    SampKey P n δq = SampKeyG 8 params512 falcon512S P n δq := rfl

theorem specKS_eq (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ) :
    specKS P n aux δq = specKSG 8 params512 falcon512S P n aux δq := rfl

theorem specK_eq (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ) :
    specK P n aux δq = specKP P n aux params512 δq 8 := rfl

theorem specS_eq (aux : OracleSpec.{0, 0} ιA) (δ : ℕ → ℝ) :
    specS aux δ = specSP (8 + 1) params512.γf params512.γF params512.σl params512.hlo
      params512.Λ params512.σ aux δ := rfl

theorem embedSImpl_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    embedSImpl (aux := aux) P n δq = embedSImplG 8 params512 falcon512S P n δq := by
  funext t
  rcases t with x | kc <;> rfl

theorem embedS_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) {α : Type}
    (oe : OracleComp (specKS P n aux δq) α) :
    embedS P n δq oe = embedSG 8 params512 falcon512S P n δq oe := by
  unfold embedS embedSG
  rw [embedSImpl_eq]
  rfl

theorem toKeyB_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (k : RawKey)
    (h : check P n δq k = true) : toKeyB P n δq k h = toKeyBP P n params512 δq k h := rfl

theorem toGood_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (k : CheckedKey P n δq) :
    CheckedKey.toGood k = CheckedKeyP.toGood (S := params512) (L := 8) k :=
  Subtype.ext (toKeyB_eq P n δq k.1 k.2)

theorem embedImpl_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    embedImpl (aux := aux) P n δq = embedImplP P n params512 δq 8 := by
  funext t
  rcases t with x | kc
  · rfl
  · exact congrArg (fun g => liftM (OracleSpec.query (spec := specS aux fun j => (δq j : ℝ))
      (.inr (g, kc.2)))) (toGood_eq P n δq kc.1)

theorem embed_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) {α : Type}
    (oe : OracleComp (specK P n aux δq) α) :
    embed P n δq oe = embedP P n params512 δq 8 oe := by
  unfold embed embedP
  rw [embedImpl_eq]
  rfl

theorem runT_eq (δ : ℕ → ℝ) {α : Type} (oe : OracleComp (specS aux δ) α) :
    runT δ oe = runTP δ oe := rfl

theorem execImplS_eq (C : Choices) (δq : ℕ → ℚ) {m : Type → Type*} [Monad m]
    (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) :
    execImplS C δq implA samp = execImplSG 8 params512 falcon512S C δq implA samp := by
  funext t
  rcases t with x | kc <;> rfl

theorem key64_512_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) :
    Key64_512 P n δq check64 = Key64G 8 params512 falcon512S P n δq check64 := rfl

theorem specK64_512_eq (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ)
    (check64 : Check64_512) :
    specK64_512 P n aux δq check64 = specK64G 8 params512 falcon512S P n aux δq check64 := rfl

theorem wK64_512_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) :
    wK64_512 (ιA := ιA) P n δq check64 = wK64G 8 params512 falcon512S P n δq check64 := rfl

theorem embed64Impl512_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) :
    embed64Impl512 (aux := aux) P n δq check64 =
      embed64ImplG 8 params512 falcon512S P n δq check64 := by
  funext t
  rcases t with x | kc <;> rfl

theorem embed64_512_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) {α : Type}
    (oe : OracleComp (specK64_512 P n aux δq check64) α) :
    embed64_512 P n δq check64 oe = embed64G 8 params512 falcon512S P n δq check64 oe := by
  unfold embed64_512 embed64G
  rw [embed64Impl512_eq]
  rfl

theorem scope512_eq (C : Choices) : Scope512 C = ScopeG 8 C :=
  propext ⟨fun h => ⟨h.adm.toN, h.rchk, h.qinv, h.shiftRej, h.xn⟩,
    fun h => ⟨⟨h.adm.near, h.adm.tw, h.adm.order, h.adm.word, h.adm.rchk⟩, h.rchk, h.qinv,
      h.shiftRej, h.xn⟩⟩

theorem meaningful512_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) :
    Meaningful512 lam cS η₁ = Meaningful 126 lam cS η₁ := rfl

/-- **`Q64Target512` is the generic target at Falcon-512.** -/
theorem q64Target512_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64_512) :
    Q64Target512.{u} lam cS η₁ check64 =
      Q64TargetG.{u} 8 params512 falcon512S lam cS η₁ check64 := by
  unfold Q64Target512 Q64TargetG
  simp only [scope512_eq, execImplS_eq, embed_eq]
  simp only [embedS_eq]
  simp only [embed64_512_eq]
  rfl

/-- **`Q64Final512` is the generic final form at Falcon-512.** -/
theorem q64Final512_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64_512) :
    Q64Final512.{u} lam cS η₁ check64 =
      Q64FinalG.{u} 8 params512 falcon512S 126 lam cS η₁ check64 := by
  unfold Q64Final512 Q64FinalG
  rw [q64Target512_eq, meaningful512_eq]

/-- `Q64FromHyps512` gives `Q64Final512`. -/
theorem q64Final512_of_fromHyps {lam N₀ : ℕ} {aS εS : BaseBits → ℝ} {cS : BaseBits → ℝ≥0∞}
    {η₁ Wtail D M B : ℝ} {check64 : Check64_512} {E : CallEmbed512 check64}
    {Ln : Lin413_512 check64} (h : Q64FromHyps512.{u} lam N₀ aS εS cS η₁ Wtail D M B check64 E Ln)
    (hm : Meaningful512 lam cS η₁) (hE : CallEmbedSpec512.{u} check64 E)
    (hS : HS512.{u} aS εS) (hL : HLin512 E Ln) (hT : HTail512.{u} E Wtail η₁)
    (hC : HCheck512 E Ln D M B) (hB : HBudget512 lam N₀ aS εS cS η₁ Wtail D) :
    Q64Final512.{u} lam cS η₁ check64 :=
  q64Final512_eq lam cS η₁ check64 ▸ h hm hE hS hL hT hC hB

end FalconPrecision.Q64
