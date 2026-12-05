/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Target

/-! # The target at `2⁶⁴` signing attempts at every Falcon size

Statement file: every definition of `Q64.Target` that depends on the Falcon size, stated with the
size data as explicit arguments, and the bridges to `Q64.Target` at Falcon-1024. Proved here
besides the bridges: `exec64G_eq` (the executable world on `Key64G`s is the one on `SampKeyG`s on
the embedded experiment, as `exec64_eq`).

Size data: `L` (keys of size `2^(L+1)`), `S : CheckParams` (0.6.0's check thresholds and the
bounds of `KeyBP` they give, `S.σq` the leaf constant of key expansion), `SP : SampParams`
(SamplerZ's range), `Nc` (SamplerZ calls per signing attempt), `σlo`, `σmax` (the stored-leaf
range), and `lamMin` (`Meaningful`). Falcon-1024: `L = 9`, `params1024`, `falcon1024S`,
`Nc = 2048`, `σlo1024`, `σmax1024`, `lamMin = 254`. Shared by both sizes and kept from
`Q64.Target`: `boxY`, `cSCap`, `κ₂`, `stopImpl`, `stopRun`, `Follows`, `IdealWorlds`,
`Meaningful`, the true-leaf floor `1.2778` of `Falcon.CallP` in `s1AttG`, `K ≤ 2⁶⁴`.

Bridges at Falcon-1024 (equalities): key types, oracle specs, weights, `HS`, `s1Att`, `boxTail`,
`Meaningful1024` by `rfl`; the query implementations defined by cases (`embedSImpl1024`,
`execImplS1024`, `embed64Impl`, `execImpl64`, `implQ`, `implG`) case by case; the statements over
`Scope1024` through `scope1024_eq` (`Scope1024 C = ScopeG 9 C`); `HBudget` through
`2⁷⁵ = 2048·2⁶⁴`; `CallEmbed64`, `Lin413` through `toG` (field by field, inverse `to1024`). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto FalconPrecision.RenyiPath
  FalconPrecision.Errors.HopB FalconPrecision.Errors.AbortTV FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTRec FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-! ## Keys and experiments -/

/-- The extended key check at size `2^(L+1)`, per key-expansion choice (`C.x`, `C.xn`). -/
abbrev Check64G (L : ℕ) : Type := XChoices → ℕ → RawKey (L + 1) → Bool

/-- Raw keys of size `2^(L+1)` passing `check` at the thresholds of `S` with stored leaves
(`storeC … S.σq`) in the range of `SP`. -/
def SampKeyG (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    Type :=
  {k : CheckedKeyP P n S δq L // (storeC P n k.1 S.σq).leavesB (inRangeB SP) = true}

/-- Experiment oracles: auxiliary oracles and a signing oracle on `SampKeyG`s. -/
@[reducible] def specKSG (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ)
    (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ) :
    OracleSpec (ιA ⊕ (SampKeyG L S SP P n δq × (Fin (2 ^ (L + 1)) → ℤ))) :=
  Sum.elim aux fun _ => Sig (L + 1)

/-- `SampKeyG` queries as `CheckedKeyP` queries. -/
def embedSImplG (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ)
    (δq : ℕ → ℚ) : QueryImpl (specKSG L S SP P n aux δq) (OracleComp (specKP P n aux S δq L))
  | .inl x => liftM (OracleSpec.query (spec := specKP P n aux S δq L) (.inl x))
  | .inr kc => liftM (OracleSpec.query (spec := specKP P n aux S δq L) (.inr (kc.1.1, kc.2)))

/-- An experiment on `SampKeyG`s as one on `CheckedKeyP`s. -/
def embedSG (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ) (δq : ℕ → ℚ)
    {α : Type} (oe : OracleComp (specKSG L S SP P n aux δq) α) :
    OracleComp (specKP P n aux S δq L) α :=
  simulateQ (embedSImplG L S SP P n δq) oe

/-- The executable signer's world on `SampKeyG`s. -/
def execImplSG (L : ℕ) (S : CheckParams) (SP : SampParams) (C : Choices) (δq : ℕ → ℚ)
    {m : Type → Type*} [Monad m] (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) :
    QueryImpl (specKSG L S SP C.x C.xn aux δq) m
  | .inl x => implA x
  | .inr kc => signX C samp (storeC C.x C.xn kc.1.1.1 S.σq) kc.1.1.1 kc.2

/-- Keys of the target: `SampKeyG`s whose raw key also passes the extended check `check64 P n`. -/
def Key64G (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ) (δq : ℕ → ℚ)
    (check64 : Check64G L) : Type :=
  {k : SampKeyG L S SP P n δq // check64 P n k.1.1 = true}

/-- The raw key of a `Key64G`. -/
def Key64G.raw {L : ℕ} {S : CheckParams} {SP : SampParams} {P : XChoices} {n : ℕ}
    {δq : ℕ → ℚ} {check64 : Check64G L} (k : Key64G L S SP P n δq check64) : RawKey (L + 1) :=
  k.1.1.1

/-- Experiment oracles: auxiliary oracles and a signing oracle on (`Key64G`, hash). -/
@[reducible] def specK64G (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ)
    (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ) (check64 : Check64G L) :
    OracleSpec (ιA ⊕ (Key64G L S SP P n δq check64 × (Fin (2 ^ (L + 1)) → ℤ))) :=
  Sum.elim aux fun _ => Sig (L + 1)

/-- One per signing attempt (restarts counted). -/
def wK64G (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ) (δq : ℕ → ℚ)
    (check64 : Check64G L) :
    ιA ⊕ (Key64G L S SP P n δq check64 × (Fin (2 ^ (L + 1)) → ℤ)) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- `Key64G` queries as `SampKeyG` queries. -/
def embed64ImplG (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ)
    (δq : ℕ → ℚ) (check64 : Check64G L) :
    QueryImpl (specK64G L S SP P n aux δq check64) (OracleComp (specKSG L S SP P n aux δq))
  | .inl x => liftM (OracleSpec.query (spec := specKSG L S SP P n aux δq) (.inl x))
  | .inr kc => liftM (OracleSpec.query (spec := specKSG L S SP P n aux δq) (.inr (kc.1.1, kc.2)))

/-- An experiment on `Key64G`s as one on `SampKeyG`s. -/
def embed64G (L : ℕ) (S : CheckParams) (SP : SampParams) (P : XChoices) (n : ℕ) (δq : ℕ → ℚ)
    (check64 : Check64G L) {α : Type} (oe : OracleComp (specK64G L S SP P n aux δq check64) α) :
    OracleComp (specKSG L S SP P n aux δq) α :=
  simulateQ (embed64ImplG L S SP P n δq check64) oe

/-- The executable signer's world on `Key64G`s. -/
def execImpl64G (L : ℕ) (S : CheckParams) (SP : SampParams) (C : Choices) (δq : ℕ → ℚ)
    (check64 : Check64G L) {m : Type → Type*} [Monad m] (implA : QueryImpl aux m)
    (samp : Fx 64 → Fx 64 → m ℤ) : QueryImpl (specK64G L S SP C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => signX C samp (storeC C.x C.xn kc.1.raw S.σq) kc.1.raw kc.2

/-- **Plumbing.** The executable world on `Key64G`s is the one on `SampKeyG`s on the embedded
experiment. -/
theorem exec64G_eq (L : ℕ) (S : CheckParams) (SP : SampParams) (C : Choices) (δq : ℕ → ℚ)
    (check64 : Check64G L) {m : Type → Type*} [Monad m] [LawfulMonad m] (implA : QueryImpl aux m)
    (samp : Fx 64 → Fx 64 → m ℤ) {α : Type}
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α) :
    simulateQ (execImpl64G L S SP C δq check64 implA samp) oe =
      simulateQ (execImplSG L S SP C δq implA samp) (embed64G L S SP C.x C.xn δq check64 oe) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := execImpl64G L S SP C δq check64 implA samp) (fun t => ?_) oe).symm
  rcases t with x | kc
  · exact simulateQ_spec_query (impl := execImplSG L S SP C δq implA samp) (Sum.inl x)
  · exact simulateQ_spec_query (impl := execImplSG L S SP C δq implA samp) (Sum.inr (kc.1.1, kc.2))

/-! ## Scope -/

/-- The scope of the target at size `2^(L+1)`: `AdmN (L+1) C` (by `#eval`; `test/ScopeKernel.lean`
kernel-checks `Scope1024`, `Scope512` for one `C`), no range checks, `1/q` at 77 bits, shift
rejection, `32` extra key-expansion fraction bits. -/
structure ScopeG (L : ℕ) (C : Choices) : Prop where
  adm : AdmN (L + 1) C
  rchk : C.rchk = none
  qinv : C.qinv = .w77
  shiftRej : C.samp.shiftRej = true
  xn : C.xn = 32

/-! ## The target -/

/-- **The target at size `2^(L+1)`**: `Q64Target1024` with the objects at `L`, `S`, `SP`. -/
def Q64TargetG (L : ℕ) (S : CheckParams) (SP : SampParams) (lam : ℕ) (cS : BaseBits → ℝ≥0∞)
    (η₁ : ℝ) (check64 : Check64G L) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)] [∀ t, Nonempty (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 → ∀ (T : ℝ≥0∞), 1 ≤ T →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds SP implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α),
    PathSum (wK64G L S SP C.x C.xn δq check64) oe K →
  ∀ {s : Set α}, MeasurableSet s →
    cS C.samp.base * (T * (2 : ℝ≥0∞) ^ (-((lam : ℝ) - 2))) +
        cS C.samp.base * ENNReal.ofReal (K * η₁) <
      𝒟[simulateQ (execImplSG L S SP C δq implA (samplerZ SP C.samp ub))
        (embed64G L S SP C.x C.xn δq check64 oe)] s →
    T * (2 : ℝ≥0∞) ^ (-(lam : ℝ)) <
      𝒟[simulateQ implE (runTP _ (embedP C.x C.xn S δq L
        (embedSG L S SP C.x C.xn δq (embed64G L S SP C.x C.xn δq check64 oe))))] s

/-- **The final form at size `2^(L+1)`**: `Meaningful lamMin` and the target. -/
def Q64FinalG (L : ℕ) (S : CheckParams) (SP : SampParams) (lamMin lam : ℕ)
    (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64G L) : Prop :=
  Meaningful lamMin lam cS η₁ ∧ Q64TargetG.{u} L S SP lam cS η₁ check64

/-! ## The call embedding and Lemma 4.13's objects -/

/-- The call embedding at size `2^(L+1)` (as `CallEmbed64`). -/
structure CallEmbedG (L : ℕ) (S : CheckParams) (SP : SampParams) (check64 : Check64G L) :
    Type 1 where
  sign : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) (C : Choices) (δq : ℕ → ℚ),
    Key64G L S SP C.x C.xn δq check64 → ZPoly (L + 1) →
      OracleComp (FalconGame.spec aux Falcon.CallP) (Sig (L + 1))
  next : ∀ (C : Choices) (δq : ℕ → ℚ), Key64G L S SP C.x C.xn δq check64 → ZPoly (L + 1) →
    List ℤ → Option Falcon.CallP

/-- The specifying hypotheses of the call embedding at size `2^(L+1)` with at most `Nc` calls
per attempt (as `CallEmbedSpec`). -/
structure CallEmbedSpecG {L : ℕ} {S : CheckParams} {SP : SampParams} (Nc : ℕ)
    (check64 : Check64G L) (E : CallEmbedG L S SP check64) : Prop where
  exec : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    (C : Choices), AdmN (L + 1) C → C.rchk = none → ∀ (δq : ℕ → ℚ)
    (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m) (samp : Fx 64 → Fx 64 → m ℤ),
    (∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (implF (.inr q) : m ℤ) = samp σ t) →
    ∀ (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)),
      simulateQ implF (E.sign aux C δq k c) = signX C samp (storeC C.x C.xn k.raw S.σq) k.raw c
  exact : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (C : Choices), AdmN (L + 1) C →
    C.rchk = none → ∀ (δq : ℕ → ℚ) (implE : QueryImpl (FalconGame.spec aux Falcon.CallP) m),
    (∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
      discreteGaussianMeasure q.σ q.t) →
    ∀ (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)),
      @evalDist m _ (Sig (L + 1)) ⊤ (simulateQ implE (E.sign aux C δq k c)) =
        @evalDist m _ (Sig (L + 1)) ⊤
          (simulateQ implE (signTP (aux := aux) (fun j => (δq j : ℝ)) k.1.1.toGood c))
  trace : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)),
    Follows (aux := aux) (E.next C δq k c) (E.sign aux C δq k c) []
  calls : ∀ (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) (h : List ℤ) (q : Falcon.CallP), E.next C δq k c h = some q → h.length < Nc

/-- Lemma 4.13's objects at size `2^(L+1)` (as `Lin413`). -/
structure Lin413G (L : ℕ) (S : CheckParams) (SP : SampParams) (check64 : Check64G L) : Type where
  σs : ∀ (C : Choices) (δq : ℕ → ℚ), Key64G L S SP C.x C.xn δq check64 → ℕ → ℝ
  σt : ∀ (C : Choices) (δq : ℕ → ℚ), Key64G L S SP C.x C.xn δq check64 → ℕ → ℝ
  Kmat : ∀ (C : Choices) (δq : ℕ → ℚ), Key64G L S SP C.x C.xn δq check64 → ℕ → ℕ → ℝ
  ctil : ∀ (C : Choices) (δq : ℕ → ℚ), Key64G L S SP C.x C.xn δq check64 → ZPoly (L + 1) →
    List ℤ → ℝ

section Hist

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- The executable centre `t̄ⱼ` of call `j` along the answers `h`. -/
noncomputable def tbarAtG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (h : List ℤ) (j : ℕ) : ℝ :=
  ((E.next C δq k c (h.take j)).map Falcon.CallP.tbar).getD 0

/-- The random offset `eⱼ = zⱼ − t̄ⱼ`. -/
noncomputable def eAtG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (h : List ℤ) (j : ℕ) : ℝ :=
  (h.getD j 0 : ℝ) - tbarAtG E C δq k c h j

/-- The rounding remainder `rⱼ = t̄ⱼ − c̃ⱼ`. -/
noncomputable def rAtG (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64)
    (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1))
    (h : List ℤ) (j : ℕ) : ℝ :=
  tbarAtG E C δq k c h j - Ln.ctil C δq k c (h.take j)

/-- `h` is a history of the attempt: every prefix of `h` is followed by a call. -/
def RunHistG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (h : List ℤ) : Prop :=
  ∀ j < h.length, (E.next C δq k c (h.take j)).isSome = true

/-- Every answer of `h` is within the box: `|zⱼ − t̄ⱼ| < y`. -/
def InBoxG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)) (y : ℝ) (h : List ℤ) : Prop :=
  ∀ j < h.length, |(h.getD j 0 : ℝ) - tbarAtG E C δq k c h j| < y

/-! ## The worlds of H1, H2a, H2b -/

/-- Signing attempts by the call embedding under the call world `W`. -/
def implQG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ) {m : Type → Type u}
    [Monad m] (implA : QueryImpl aux m) (W : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    QueryImpl (specK64G L S SP C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => simulateQ W (E.sign aux C δq kc.1 kc.2)

/-- The guarded world G (a proof device), as `implG`. -/
noncomputable def implGG (E : CallEmbedG L S SP check64) (C : Choices) (δq : ℕ → ℚ)
    (Wtail y : ℝ) {m : Type → Type u} [Monad m] (implA : QueryImpl aux m)
    (implF implM : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    QueryImpl (specK64G L S SP C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => simulateQ implF (stopRun Wtail y (E.sign aux C δq kc.1 kc.2)) >>= fun r =>
      r.elim (simulateQ implM (E.sign aux C δq kc.1 kc.2)) pure

/-! ## Named hypotheses -/

/-- `HLin` at size `2^(L+1)`. -/
def HLinG (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) : Prop :=
  ∀ (C : Choices), ScopeG L C → ∀ (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64),
    (∀ i j, i ≤ j → Ln.Kmat C δq k i j = 0) ∧
    ∀ (c : ZPoly (L + 1)), (∀ i, |c i| < 12289) → ∀ (h : List ℤ) (q : Falcon.CallP),
      RunHistG E C δq k c h → E.next C δq k c h = some q →
      q.σbar = Ln.σs C δq k h.length ∧ q.σ = Ln.σt C δq k h.length ∧
      q.tbar - q.t = rAtG E Ln C δq k c h h.length +
        ∑ j ∈ Finset.range h.length,
          Ln.Kmat C δq k h.length j * (eAtG E C δq k c h j + rAtG E Ln C δq k c h j)

/-- `HTail` at size `2^(L+1)`. -/
def HTailG (E : CallEmbedG L S SP check64) (Wtail η₁ : ℝ) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m),
    (∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
      discreteGaussianMeasure q.σbar q.tbar) →
  ∀ (k : Key64G L S SP C.x C.xn δq check64) (c : ZPoly (L + 1)), (∀ i, |c i| < 12289) →
    @evalDist m _ (Option (Sig (L + 1))) ⊤
        (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq k c))) {none} ≤
      ENNReal.ofReal η₁

/-- `HCheck` at size `2^(L+1)`, `Nc` calls, stored leaves in `[σlo, σmax]`. -/
def HCheckG (Nc : ℕ) (σlo σmax : ℝ) (E : CallEmbedG L S SP check64)
    (Ln : Lin413G L S SP check64) (D M B : ℝ) : Prop :=
  ∀ (C : Choices), ScopeG L C → ∀ (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64),
    (∀ i < Nc, σlo ≤ Ln.σs C δq k i ∧ Ln.σs C δq k i ≤ σmax) ∧
    (∀ i < Nc, |Ln.σs C δq k i / Ln.σt C δq k i - 1| ≤ D) ∧
    (∑ i ∈ Finset.range Nc, ∑ j ∈ Finset.range i,
        Ln.Kmat C δq k i j ^ 2 * Ln.σs C δq k j ^ 2 / Ln.σs C δq k i ^ 2) ≤ M ∧
    ∀ (c : ZPoly (L + 1)), (∀ i, |c i| < 12289) → ∀ (h : List ℤ), h.length = Nc →
      RunHistG E C δq k c h → InBoxG E C δq k c boxY h →
      (∑ i ∈ Finset.range Nc, (rAtG E Ln C δq k c h i +
          ∑ j ∈ Finset.range i, Ln.Kmat C δq k i j * rAtG E Ln C δq k c h j) ^ 2 /
            Ln.σs C δq k i ^ 2) ≤ B

end Hist

/-- `HS` at the SamplerZ parameters `SP`. -/
def HSG (SP : SampParams) (aS εS : BaseBits → ℝ) : Prop :=
  ∀ {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (SC : SampChoices), SC.shiftRej = true →
  ∀ (ub : ℕ → m ℕ), UnifBits ub → ∀ (σ t : Fx 64), inRangeB SP σ = true →
    renyiDiv (aS SC.base) 𝒟[samplerZ SP SC ub σ t]
        (discreteGaussianMeasure σ.toReal t.toReal) ≤
      ENNReal.ofReal (Real.exp (εS SC.base))

/-- Per attempt `Σᵢ (1/σ̄ᵢ² − 1/σᵢ²)²` from `|σ̄ᵢ/σᵢ − 1| ≤ D` and `σᵢ ≥ 1.2778`, `Nc` calls. -/
noncomputable def s1AttG (Nc : ℕ) (D : ℝ) : ℝ :=
  Nc * ((10000 / 12778) ^ 2 * (1 / (1 - D) ^ 2 - 1)) ^ 2

/-- `HBudget` at `Nc` calls per attempt (`Nc·2⁶⁴` calls in H0) and stored leaves in
`[σlo, σmax]`. -/
def HBudgetG (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ) (aS εS : BaseBits → ℝ)
    (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ) : Prop :=
  (∀ b, 2 ≤ aS b ∧
    ENNReal.ofReal ((Real.exp (Nc * 2 ^ 64 * εS b) *
      ((2 : ℝ) ^ (-((lam : ℝ) - 2))) ^ (-1 / (aS b - 1))) ^ ((aS b - 1) / aS b)) ≤ cS b) ∧
  (0 ≤ η₁ ∧ η₁ < 1 ∧
    (2 : ℝ) ^ 64 * Real.log ((1 - η₁) ^ (1 - (2 * (lam : ℝ) - 3)) *
        Real.exp ((2 * (lam : ℝ) - 3 - 1) * κ₂ (2 * (lam : ℝ) - 3) σlo *
          (Wtail * σmax ^ 2)) + η₁) ≤
      (2 * (lam : ℝ) - 3 - 1) * Real.log ((1 + 1 / (4 * (N₀ : ℝ))) ^ N₀)) ∧
  (0 ≤ D ∧ D < 1 ∧
    Real.exp ((2 * (lam : ℝ) - 1) * (2 * (lam : ℝ)) * ((2 : ℝ) ^ 64 * s1AttG Nc D) *
        ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / (2 * (2 * (lam : ℝ) - 2))) ≤
      (1 + 1 / (4 * (N₀ : ℝ))) ^ N₀)

/-! ## The hops -/

/-- `H0` at size `2^(L+1)`. -/
def H0G (L : ℕ) (S : CheckParams) (SP : SampParams) (lam : ℕ) (cS : BaseBits → ℝ≥0∞)
    (check64 : Check64G L) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (sampI : Fx 64 → Fx 64 → m ℤ),
    (∀ σ t, inRangeB SP σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal) →
  ∀ (ub : ℕ → m ℕ), UnifBits ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α),
    PathSum (wK64G L S SP C.x C.xn δq check64) oe K →
  ∀ {s : Set α}, MeasurableSet s → ∀ (θ : ℝ≥0∞), (2 : ℝ≥0∞) ^ (-((lam : ℝ) - 2)) ≤ θ →
    cS C.samp.base * θ <
      𝒟[simulateQ (execImpl64G L S SP C δq check64 implA (samplerZ SP C.samp ub)) oe] s →
    θ < 𝒟[simulateQ (execImpl64G L S SP C δq check64 implA sampI) oe] s

section Hops

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- `H1` at size `2^(L+1)`. -/
def H1G (η₁ Wtail : ℝ) (E : CallEmbedG L S SP check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds SP implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α),
    PathSum (wK64G L S SP C.x C.xn δq check64) oe K →
    (𝒟[simulateQ (execImpl64G L S SP C δq check64 implA sampI) oe]).etvDist
        𝒟[simulateQ (implGG E C δq Wtail boxY implA implF implM) oe] ≤
      ENNReal.ofReal (η₁ * K)

/-- `H2a` at size `2^(L+1)`. -/
def H2aG (lam N₀ : ℕ) (Wtail : ℝ) (E : CallEmbedG L S SP check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds SP implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α),
    PathSum (wK64G L S SP C.x C.xn δq check64) oe K →
    renyiMGF (2 * (lam : ℝ) - 3) 𝒟[simulateQ (implGG E C δq Wtail boxY implA implF implM) oe]
        𝒟[simulateQ (implQG E C δq implA implM) oe] ≤
      (ENNReal.ofReal (1 + 1 / (4 * N₀)) ^ N₀) ^ ((2 * (lam : ℝ) - 3) - 1)

/-- `H2b` at size `2^(L+1)`. -/
def H2bG (lam N₀ : ℕ) (E : CallEmbedG L S SP check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), ScopeG L C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds SP implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64G L S SP C.x C.xn aux δq check64) α),
    PathSum (wK64G L S SP C.x C.xn δq check64) oe K →
    renyiMGF (2 * (lam : ℝ) - 1) 𝒟[simulateQ (implQG E C δq implA implM) oe]
        𝒟[simulateQ (implQG E C δq implA implE) oe] ≤
      (ENNReal.ofReal (1 + 1 / (4 * N₀)) ^ N₀) ^ ((2 * (lam : ℝ) - 1) - 1)

end Hops

/-! ## From the named hypotheses to the hops -/

/-- `R0` at size `2^(L+1)`. -/
def R0G (L : ℕ) (S : CheckParams) (SP : SampParams) (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ)
    (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ) (check64 : Check64G L) :
    Prop :=
  HSG.{u} SP aS εS → HBudgetG Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D →
    H0G.{u} L S SP lam cS check64

section Reductions

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- `R1` at size `2^(L+1)`, `Nc` calls. -/
def R1G (Nc : ℕ) (η₁ Wtail : ℝ) (E : CallEmbedG L S SP check64) : Prop :=
  CallEmbedSpecG.{u} Nc check64 E → HTailG.{u} E Wtail η₁ → H1G.{u} η₁ Wtail E

/-- `R2a` at size `2^(L+1)`. -/
def R2aG (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) :
    Prop :=
  3 ≤ lam → CallEmbedSpecG.{u} Nc check64 E → HLinG E Ln → HTailG.{u} E Wtail η₁ →
    HCheckG Nc σlo σmax E Ln D M B → HBudgetG Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D →
      H2aG.{u} lam N₀ Wtail E

/-- `R2b` at size `2^(L+1)`. -/
def R2bG (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) :
    Prop :=
  3 ≤ lam → lam ≤ 512 → CallEmbedSpecG.{u} Nc check64 E → HLinG E Ln →
    HCheckG Nc σlo σmax E Ln D M B → HBudgetG Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D →
      H2bG.{u} lam N₀ E

end Reductions

/-- The largest per-call box-exit probability at a stored leaf in `[σlo, σmax]`. -/
noncomputable def boxTailG (σlo σmax : ℝ) : ℝ≥0∞ :=
  ⨆ (σ : ℝ) (_ : σ ∈ Set.Icc σlo σmax) (c : ℝ),
    discreteGaussianMeasure σ c {z : ℤ | boxY ≤ |(z : ℝ) - c|}

section Tail

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- `Tail414` at size `2^(L+1)`: `N = Nc` calls, stored leaves in `[σlo, σmax]`. -/
def Tail414G (Nc : ℕ) (σlo σmax : ℝ) (E : CallEmbedG L S SP check64)
    (Ln : Lin413G L S SP check64) (D M B ε ηW Wtail η₁ : ℝ) : Prop :=
  CallEmbedSpecG.{u} Nc check64 E → HLinG E Ln → HCheckG Nc σlo σmax E Ln D M B →
  0 ≤ M → 0 ≤ B → 0 < ηW → ηW < 1 → 0 ≤ ε → ε < 1 →
  (∀ σ c : ℝ, σ ∈ Set.Icc σlo σmax →
    (1 - ε) * √(2 * Real.pi) * σ ≤ discreteGaussianSum σ c ∧
      discreteGaussianSum σ c ≤ (1 + ε) * √(2 * Real.pi) * σ) →
  (√(2 * M * Real.log (1 / (ηW / (2 * Nc * ((1 + ε) / (1 - ε)) ^ Nc)))) + √B) ^ 2 ≤
    Wtail →
  ENNReal.ofReal ηW + Nc * boxTailG σlo σmax ≤ ENNReal.ofReal η₁ →
  HTailG.{u} E Wtail η₁

end Tail

/-! ## Assembly -/

/-- `Q64Assembly` at size `2^(L+1)`. -/
def Q64AssemblyG {L : ℕ} {S : CheckParams} {SP : SampParams} (Nc : ℕ) (lam N₀ : ℕ)
    (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ) (check64 : Check64G L)
    (E : CallEmbedG L S SP check64) : Prop :=
  3 ≤ lam → CallEmbedSpecG.{u} Nc check64 E →
    H0G.{u} L S SP lam cS check64 ∧ H1G.{u} η₁ Wtail E ∧ H2aG.{u} lam N₀ Wtail E ∧
      H2bG.{u} lam N₀ E →
      Q64TargetG.{u} L S SP lam cS η₁ check64

/-- `Q64FromHyps` at size `2^(L+1)`. -/
def Q64FromHypsG {L : ℕ} {S : CheckParams} {SP : SampParams} (Nc : ℕ) (σlo σmax : ℝ)
    (lamMin lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (check64 : Check64G L) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) :
    Prop :=
  Meaningful lamMin lam cS η₁ → CallEmbedSpecG.{u} Nc check64 E → HSG.{u} SP aS εS →
    HLinG E Ln → HTailG.{u} E Wtail η₁ → HCheckG Nc σlo σmax E Ln D M B →
      HBudgetG Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D →
        Q64FinalG.{u} L S SP lamMin lam cS η₁ check64

/-! ## Bridges at Falcon-1024

Each `…_eq` below states that a definition of `Q64.Target` is the generic one at `L = 9`,
`params1024`, `falcon1024S` (and `Nc = 2048`, `σlo1024`, `σmax1024`, `lamMin = 254` where they
occur): by `rfl` where the bodies agree, case by case for the query implementations, through
`scope1024_eq` and `toG` otherwise. -/

section Bridge1024

theorem check64_eq : Check64 = Check64G 9 := rfl

theorem sampKey1024_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    SampKey1024 P n δq = SampKeyG 9 params1024 falcon1024S P n δq := rfl

theorem specKS1024_eq (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ) :
    specKS1024 P n aux δq = specKSG 9 params1024 falcon1024S P n aux δq := rfl

theorem embedSImpl1024_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) :
    embedSImpl1024 (aux := aux) P n δq = embedSImplG 9 params1024 falcon1024S P n δq := by
  funext t
  rcases t with x | kc <;> rfl

theorem embedS1024_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) {α : Type}
    (oe : OracleComp (specKS1024 P n aux δq) α) :
    embedS1024 P n δq oe = embedSG 9 params1024 falcon1024S P n δq oe := by
  unfold embedS1024 embedSG
  rw [embedSImpl1024_eq]
  rfl

theorem execImplS1024_eq (C : Choices) (δq : ℕ → ℚ) {m : Type → Type*} [Monad m]
    (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) :
    execImplS1024 C δq implA samp = execImplSG 9 params1024 falcon1024S C δq implA samp := by
  funext t
  rcases t with x | kc <;> rfl

theorem key64_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) :
    Key64 P n δq check64 = Key64G 9 params1024 falcon1024S P n δq check64 := rfl

theorem key64_raw_eq {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} {check64 : Check64}
    (k : Key64 P n δq check64) :
    k.raw = Key64G.raw (S := params1024) (SP := falcon1024S) k := rfl

theorem specK64_eq (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ)
    (check64 : Check64) :
    specK64 P n aux δq check64 = specK64G 9 params1024 falcon1024S P n aux δq check64 := rfl

theorem wK64_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) :
    wK64 (ιA := ιA) P n δq check64 = wK64G 9 params1024 falcon1024S P n δq check64 := rfl

theorem embed64Impl_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) :
    embed64Impl (aux := aux) P n δq check64 =
      embed64ImplG 9 params1024 falcon1024S P n δq check64 := by
  funext t
  rcases t with x | kc <;> rfl

theorem embed64_eq (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) {α : Type}
    (oe : OracleComp (specK64 P n aux δq check64) α) :
    embed64 P n δq check64 oe = embed64G 9 params1024 falcon1024S P n δq check64 oe := by
  unfold embed64 embed64G
  rw [embed64Impl_eq]
  rfl

theorem execImpl64_eq (C : Choices) (δq : ℕ → ℚ) (check64 : Check64) {m : Type → Type*}
    [Monad m] (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) :
    execImpl64 C δq check64 implA samp =
      execImpl64G 9 params1024 falcon1024S C δq check64 implA samp := by
  funext t
  rcases t with x | kc <;> rfl

theorem scope1024_eq (C : Choices) : Scope1024 C = ScopeG 9 C :=
  propext ⟨fun h => ⟨h.adm, h.rchk, h.qinv, h.shiftRej, h.xn⟩,
    fun h => ⟨h.adm, h.rchk, h.qinv, h.shiftRej, h.xn⟩⟩

theorem q64Target1024_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64) :
    Q64Target1024.{u} lam cS η₁ check64 =
      Q64TargetG.{u} 9 params1024 falcon1024S lam cS η₁ check64 := by
  unfold Q64Target1024 Q64TargetG
  simp only [scope1024_eq, execImplS1024_eq, embedS1024_eq]
  simp only [embed64_eq]
  rfl

theorem meaningful1024_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) :
    Meaningful1024 lam cS η₁ = Meaningful 254 lam cS η₁ := rfl

theorem q64Final1024_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64) :
    Q64Final1024.{u} lam cS η₁ check64 =
      Q64FinalG.{u} 9 params1024 falcon1024S 254 lam cS η₁ check64 := by
  unfold Q64Final1024 Q64FinalG
  rw [q64Target1024_eq, meaningful1024_eq]

/-- A Falcon-1024 call embedding as one at `L = 9`. -/
def CallEmbed64.toG {check64 : Check64} (E : CallEmbed64 check64) :
    CallEmbedG 9 params1024 falcon1024S check64 :=
  ⟨E.sign, E.next⟩

/-- A call embedding at `L = 9` as a Falcon-1024 one. -/
def CallEmbedG.to1024 {check64 : Check64} (E : CallEmbedG 9 params1024 falcon1024S check64) :
    CallEmbed64 check64 :=
  ⟨E.sign, E.next⟩

theorem CallEmbedG.to1024_toG {check64 : Check64}
    (E : CallEmbedG 9 params1024 falcon1024S check64) : E.to1024.toG = E := rfl

/-- Falcon-1024 Lemma 4.13 objects as ones at `L = 9`. -/
def Lin413.toG {check64 : Check64} (Ln : Lin413 check64) :
    Lin413G 9 params1024 falcon1024S check64 :=
  ⟨Ln.σs, Ln.σt, Ln.Kmat, Ln.ctil⟩

/-- Lemma 4.13 objects at `L = 9` as Falcon-1024 ones. -/
def Lin413G.to1024 {check64 : Check64} (Ln : Lin413G 9 params1024 falcon1024S check64) :
    Lin413 check64 :=
  ⟨Ln.σs, Ln.σt, Ln.Kmat, Ln.ctil⟩

theorem Lin413G.to1024_toG {check64 : Check64}
    (Ln : Lin413G 9 params1024 falcon1024S check64) : Ln.to1024.toG = Ln := rfl

section Objects

variable {check64 : Check64}

theorem callEmbedSpec_eq (E : CallEmbed64 check64) :
    CallEmbedSpec.{u} check64 E = CallEmbedSpecG.{u} 2048 check64 E.toG :=
  propext ⟨fun h => ⟨h.exec, h.exact, h.trace, h.calls⟩,
    fun h => ⟨h.exec, h.exact, h.trace, h.calls⟩⟩

theorem tbarAt_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) :
    tbarAt E C δq k c h j = tbarAtG E.toG C δq k c h j := rfl

theorem eAt_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) :
    eAt E C δq k c h j = eAtG E.toG C δq k c h j := rfl

theorem rAt_toG (E : CallEmbed64 check64) (Ln : Lin413 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) :
    rAt E Ln C δq k c h j = rAtG E.toG Ln.toG C δq k c h j := rfl

theorem runHist_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) :
    RunHist E C δq k c h = RunHistG E.toG C δq k c h := rfl

theorem inBox_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (y : ℝ) (h : List ℤ) :
    InBox E C δq k c y h = InBoxG E.toG C δq k c y h := rfl

theorem implQ_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ) {m : Type → Type u}
    [Monad m] (implA : QueryImpl aux m) (W : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    implQ E C δq implA W = implQG E.toG C δq implA W := by
  funext t
  rcases t with x | kc <;> rfl

theorem implG_eq (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ) (Wtail y : ℝ)
    {m : Type → Type u} [Monad m] (implA : QueryImpl aux m)
    (implF implM : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    implG E C δq Wtail y implA implF implM = implGG E.toG C δq Wtail y implA implF implM := by
  funext t
  rcases t with x | kc <;> rfl

end Objects

section Hyps

variable {check64 : Check64}

theorem hS_eq (aS εS : BaseBits → ℝ) : HS.{u} aS εS = HSG.{u} falcon1024S aS εS := rfl

theorem hLin_eq (E : CallEmbed64 check64) (Ln : Lin413 check64) :
    HLin E Ln = HLinG E.toG Ln.toG := by
  unfold HLin HLinG
  simp only [scope1024_eq]
  rfl

theorem hTail_eq (E : CallEmbed64 check64) (Wtail η₁ : ℝ) :
    HTail.{u} E Wtail η₁ = HTailG.{u} E.toG Wtail η₁ := by
  unfold HTail HTailG
  simp only [scope1024_eq]
  rfl

theorem hCheck_eq (E : CallEmbed64 check64) (Ln : Lin413 check64) (D M B : ℝ) :
    HCheck E Ln D M B = HCheckG 2048 σlo1024 σmax1024 E.toG Ln.toG D M B := by
  unfold HCheck HCheckG
  simp only [scope1024_eq]
  rfl

theorem s1Att_eq (D : ℝ) : s1Att D = s1AttG 2048 D := rfl

theorem hBudget_eq (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D : ℝ) :
    HBudget lam N₀ aS εS cS η₁ Wtail D =
      HBudgetG 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D := by
  unfold HBudget HBudgetG
  rw [show (2 : ℝ) ^ 75 = ((2048 : ℕ) : ℝ) * 2 ^ 64 by norm_num]
  rfl

theorem h0_eq (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (check64 : Check64) :
    H0.{u} lam cS check64 = H0G.{u} 9 params1024 falcon1024S lam cS check64 := by
  unfold H0 H0G
  simp only [scope1024_eq, execImpl64_eq]
  rfl

theorem h1_eq (η₁ Wtail : ℝ) (E : CallEmbed64 check64) :
    H1.{u} η₁ Wtail E = H1G.{u} η₁ Wtail E.toG := by
  unfold H1 H1G
  simp only [scope1024_eq, execImpl64_eq, implG_eq]
  rfl

theorem h2a_eq (lam N₀ : ℕ) (Wtail : ℝ) (E : CallEmbed64 check64) :
    H2a.{u} lam N₀ Wtail E = H2aG.{u} lam N₀ Wtail E.toG := by
  unfold H2a H2aG
  simp only [scope1024_eq, implQ_eq, implG_eq]
  rfl

theorem h2b_eq (lam N₀ : ℕ) (E : CallEmbed64 check64) :
    H2b.{u} lam N₀ E = H2bG.{u} lam N₀ E.toG := by
  unfold H2b H2bG
  simp only [scope1024_eq, implQ_eq]
  rfl

theorem r0_eq (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ)
    (check64 : Check64) :
    R0.{u} lam N₀ aS εS cS η₁ Wtail D check64 =
      R0G.{u} 9 params1024 falcon1024S 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D
        check64 := by
  unfold R0 R0G
  rw [hS_eq, hBudget_eq, h0_eq]

theorem r1_eq (η₁ Wtail : ℝ) (E : CallEmbed64 check64) :
    R1.{u} η₁ Wtail E = R1G.{u} 2048 η₁ Wtail E.toG := by
  unfold R1 R1G
  rw [callEmbedSpec_eq, hTail_eq, h1_eq]

theorem r2a_eq (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbed64 check64) (Ln : Lin413 check64) :
    R2a.{u} lam N₀ aS εS cS η₁ Wtail D M B E Ln =
      R2aG.{u} 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D M B E.toG Ln.toG := by
  unfold R2a R2aG
  rw [callEmbedSpec_eq, hLin_eq, hTail_eq, hCheck_eq, hBudget_eq, h2a_eq]

theorem r2b_eq (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbed64 check64) (Ln : Lin413 check64) :
    R2b.{u} lam N₀ aS εS cS η₁ Wtail D M B E Ln =
      R2bG.{u} 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D M B E.toG Ln.toG := by
  unfold R2b R2bG
  rw [callEmbedSpec_eq, hLin_eq, hCheck_eq, hBudget_eq, h2b_eq]

theorem boxTail_eq : boxTail = boxTailG σlo1024 σmax1024 := rfl

theorem tail414_eq (E : CallEmbed64 check64) (Ln : Lin413 check64) (D M B ε ηW Wtail η₁ : ℝ) :
    Tail414.{u} E Ln D M B ε ηW Wtail η₁ =
      Tail414G.{u} 2048 σlo1024 σmax1024 E.toG Ln.toG D M B ε ηW Wtail η₁ := by
  unfold Tail414 Tail414G
  rw [callEmbedSpec_eq, hLin_eq, hCheck_eq, hTail_eq]
  rfl

theorem q64Assembly_eq (lam N₀ : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ) (check64 : Check64)
    (E : CallEmbed64 check64) :
    Q64Assembly.{u} lam N₀ cS η₁ Wtail check64 E =
      Q64AssemblyG.{u} 2048 lam N₀ cS η₁ Wtail check64 E.toG := by
  unfold Q64Assembly Q64AssemblyG
  rw [callEmbedSpec_eq, h0_eq, h1_eq, h2a_eq, h2b_eq, q64Target1024_eq]

theorem q64FromHyps_eq (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (check64 : Check64) (E : CallEmbed64 check64) (Ln : Lin413 check64) :
    Q64FromHyps.{u} lam N₀ aS εS cS η₁ Wtail D M B check64 E Ln =
      Q64FromHypsG.{u} 2048 σlo1024 σmax1024 254 lam N₀ aS εS cS η₁ Wtail D M B check64 E.toG
        Ln.toG := by
  unfold Q64FromHyps Q64FromHypsG
  rw [meaningful1024_eq, callEmbedSpec_eq, hS_eq, hLin_eq, hTail_eq, hCheck_eq, hBudget_eq,
    q64Final1024_eq]

end Hyps

end Bridge1024

end FalconPrecision.Q64
