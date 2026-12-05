/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.SamplerHop1024

/-! # The target at `2⁶⁴` signing attempts, its named hypotheses and its hops

The statements of the result at `K ≤ 2⁶⁴` signing attempts at Falcon-1024 (and of the Falcon-512
target), with every step between the executable signer and exact Falcon a named `Prop`. Proved
here: only the definitional equation `exec64_eq`; the proofs are in the other `Q64` modules
(theorem names below), and `Q64.TargetG` states every size-dependent definition at every Falcon
size (its Falcon-512 instances: `Q64.Target512`). H below is V. Hwang, ePrint 2026/2902 (Draft
v0.1), whose Def 4.12 and Lemmas 4.13, 4.14 `Lin413`, `HLin`, `HCheck` and `Tail414` follow.

Keys and worlds: `Key64` (raw Falcon-1024 keys passing `check1024` with stored leaves in the range
of `falcon1024S`, i.e. `SampKey1024`, and passing the extended check `check64 P n`, which like
`check1024 P n` sees the key-expansion choices `P = C.x` and `n = C.xn`), experiments `specK64`
with one weight per signing attempt (`wK64`), `embed64` into 0.6.0's `specKS1024`, the executable
world `execImpl64`; Falcon-512 analogues `Key64_512`, `specK64_512`, `embed64_512`.
`Scope1024`, `Scope512`: the 0.6.0 scope hypotheses on the choices plus shift rejection and
`xn = 32`; `IdealWorlds`: the 0.6.0 ideal-world hypotheses (`hE`, `hM`, `hF`, `hsamp`, `hI`,
`UnifBits`).

* `Q64Target1024`, `Q64Target512`: success `> c_S·T·2^−(λ″−2) + c_S·K·η₁` with the executable
  signer and the executable SamplerZ on uniform bits gives success `> T·2^−λ″` in exact Falcon
  (true tree, exact centre), `ε_out = 0`, for `K ≤ 2⁶⁴` signing attempts along every execution.
* `Meaningful1024`, `Meaningful512`: the parameters are not degenerate (`λ″` floor, `c_S` caps per
  table, `ε_add` far below `2^−λ″`); `Q64Final1024`, `Q64Final512`: `Meaningful ∧ Target`, the
  statements of `q64Final1024` (`Q64.Final1024`) and `q64Final512` (`Q64.Final512`).
* `HS`: per SamplerZ call, `ln R_{a_S}(samplerZ ‖ D_{σ̄,t̄}) ≤ ε_S` (every `σ̄` in range, every
  `t̄`); `hs1024`.
* `HLin`: Lemma 4.13 of H for our chain: `Δ = eK + r(I_N + K)`, `K` strictly lower triangular,
  `σ`, `σ̄` independent of `z`; `hlin`.
* `HTail`: per signing attempt, `P(bad) ≤ η₁` under the ideal sampler at the computed parameters,
  bad = the stop rule fires (box `41.5` exit or `W > W_tail`); `htail1024` at the numerals.
* `HCheck`: keys passing `check64`: `δ̄_K ≤ D`, `µ_key ≤ M`, `B̄_K ≤ B` over every `c` and every
  `z` in the box, stored leaves in range; `check64_sound`.
* `HBudget`: the arithmetic of the budgets (H0's `c_S`, H2a's `h36` form with the mixture term,
  H2b's `h35` form) at `K = 2⁶⁴`; `hbudget1024` at the numerals.
* `H0` (threshold form), `H1` (total variation), `H2a`, `H2b` (joint Rényi MGF in lemma15's budget
  form): the hops; `Q64Assembly`: the hops give `Q64Target1024` (`q64Assembly`).
* `R0`, `R1`, `R2a`, `R2b`: the named hypotheses give the hops (`r0`, `r1`, `r2a`, `r2b`);
  `Tail414`: Lemma 4.14 of H for our chain, `HLin` and `HCheck` give `HTail` (`tail414`);
  `Q64FromHyps`: the final theorem with every gap a named hypothesis, `Meaningful1024`,
  `CallEmbedSpec`, `HS`, `HLin`, `HTail`, `HCheck`, `HBudget` give `Q64Final1024` (`q64FromHyps`).

Parameters with specifying hypotheses: `CallEmbed64` (signing on both trees with the executable
arithmetic: SamplerZ calls carrying the true leaf `σ`, the exact true-tree centre `t`, the stored
leaf `σ̄` and the executable centre `t̄`, and the call sequence `next`) with `CallEmbedSpec` (its
world equalities, its trace, at most `2048` calls; `embedE` meets it, `embedE_spec`); `Lin413`
(H's Def 4.12 / Lemma 4.13 objects: `σ̃`, `σ`, `K`, `c̃`; `Tail414` is stated for every `Lin413`
meeting `HLin`, `linE` is Def 4.12's). Defined here from those: the stop rule (`stopImpl`,
`stopRun`), the signing worlds `implQ` and the guarded world `implG` (a proof device, not an
executable world).

The final theorems are `Q64Final1024` / `Q64Final512` at numerals for `λ″`, `c_S`, `η₁` and at
the concrete `check64 Θ1024` / `check64_512 Θ1024`; `Meaningful` does not exclude a `check64` that
accepts no key, which only runs of the check on keys exclude (on the round-3 KAT keys: evidence,
not a proof).

Not proved by the target (as 0.6.0, plus): that any key passes `check64` (acceptance on KAT keys is
evidence); `AdmN 10 C` beyond `#eval` (except for one `C`: `test/ScopeKernel.lean`); range checks
(`C.rchk = none`); words (`C.word = none`); half-spectrum storage; multiply-first and the split
path; the unbounded loop (`fuel = 128`); SamplerZ's internal arithmetic exact in `ℚ`; key expansion
in unbounded `Int`; NTRUSolve / key generation; the true leaves' range; binary64 implementations;
the PRNG (`ub` ideal); side channels; NIST's 79-bit table (ours); the restart loop as a whole
(`signMsgX`). `K` counts signing attempts (fewer than `2⁶⁴` signatures); the statement is empty for
success below `c_S·K·η₁`. -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto FalconPrecision.RenyiPath
  FalconPrecision.Errors.HopB FalconPrecision.Errors.AbortTV FalconPrecision.Errors.AbortExact
  FalconPrecision.Errors.FFTRec FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-! ## Keys and experiments -/

/-- The extended key check at Falcon-1024, per key-expansion choice (`C.x`, `C.xn`), as
`check1024 P n`. -/
abbrev Check64 : Type := XChoices → ℕ → RawKey 10 → Bool

/-- The extended key check at Falcon-512, per key-expansion choice. -/
abbrev Check64_512 : Type := XChoices → ℕ → RawKey 9 → Bool

/-- Falcon-1024 keys of the target: `SampKey1024`s (raw keys passing `check1024`, stored leaves in
the range of `falcon1024S`) whose raw key also passes the extended check `check64 P n`. -/
def Key64 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) : Type :=
  {k : SampKey1024 P n δq // check64 P n k.1.1 = true}

/-- The raw key of a `Key64`. -/
def Key64.raw {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} {check64 : Check64}
    (k : Key64 P n δq check64) : RawKey 10 :=
  k.1.1.1

/-- Experiment oracles: auxiliary oracles and a signing oracle on (`Key64`, hash). -/
@[reducible] def specK64 (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ)
    (check64 : Check64) :
    OracleSpec (ιA ⊕ (Key64 P n δq check64 × (Fin (2 ^ 10) → ℤ))) :=
  Sum.elim aux fun _ => Sig 10

/-- One per signing attempt (restarts counted). -/
def wK64 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) :
    ιA ⊕ (Key64 P n δq check64 × (Fin (2 ^ 10) → ℤ)) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- `Key64` queries as `SampKey1024` queries. -/
def embed64Impl (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) :
    QueryImpl (specK64 P n aux δq check64) (OracleComp (specKS1024 P n aux δq))
  | .inl x => liftM (OracleSpec.query (spec := specKS1024 P n aux δq) (.inl x))
  | .inr kc => liftM (OracleSpec.query (spec := specKS1024 P n aux δq) (.inr (kc.1.1, kc.2)))

/-- An experiment on `Key64`s as one on `SampKey1024`s. -/
def embed64 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64) {α : Type}
    (oe : OracleComp (specK64 P n aux δq check64) α) : OracleComp (specKS1024 P n aux δq) α :=
  simulateQ (embed64Impl P n δq check64) oe

/-- The executable signer's world on `Key64`s. -/
def execImpl64 (C : Choices) (δq : ℕ → ℚ) (check64 : Check64) {m : Type → Type*}
    [Monad m] (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) :
    QueryImpl (specK64 C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => signX C samp (storeC C.x C.xn kc.1.raw σ1024q) kc.1.raw kc.2

/-- **Plumbing.** The executable world on `Key64`s is 0.6.0's on the embedded experiment. -/
theorem exec64_eq (C : Choices) (δq : ℕ → ℚ) (check64 : Check64) {m : Type → Type*}
    [Monad m] [LawfulMonad m] (implA : QueryImpl aux m) (samp : Fx 64 → Fx 64 → m ℤ) {α : Type}
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α) :
    simulateQ (execImpl64 C δq check64 implA samp) oe =
      simulateQ (execImplS1024 C δq implA samp) (embed64 C.x C.xn δq check64 oe) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := execImpl64 C δq check64 implA samp)
    (fun t => ?_) oe).symm
  rcases t with x | kc
  · exact simulateQ_spec_query (impl := execImplS1024 C δq implA samp) (Sum.inl x)
  · exact simulateQ_spec_query (impl := execImplS1024 C δq implA samp) (Sum.inr (kc.1.1, kc.2))

/-- Falcon-512 keys of the target: `SampKey`s whose raw key also passes `check64 P n`. -/
def Key64_512 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) : Type :=
  {k : SampKey P n δq // check64 P n k.1.1 = true}

/-- Experiment oracles at Falcon-512: auxiliary oracles and a signing oracle on `Key64_512`s. -/
@[reducible] def specK64_512 (P : XChoices) (n : ℕ) (aux : OracleSpec.{0, 0} ιA) (δq : ℕ → ℚ)
    (check64 : Check64_512) :
    OracleSpec (ιA ⊕ (Key64_512 P n δq check64 × (Fin (2 ^ 9) → ℤ))) :=
  Sum.elim aux fun _ => Sig

/-- One per signing attempt at Falcon-512. -/
def wK64_512 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) :
    ιA ⊕ (Key64_512 P n δq check64 × (Fin (2 ^ 9) → ℤ)) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- `Key64_512` queries as `SampKey` queries. -/
def embed64Impl512 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) :
    QueryImpl (specK64_512 P n aux δq check64) (OracleComp (specKS P n aux δq))
  | .inl x => liftM (OracleSpec.query (spec := specKS P n aux δq) (.inl x))
  | .inr kc => liftM (OracleSpec.query (spec := specKS P n aux δq) (.inr (kc.1.1, kc.2)))

/-- An experiment on `Key64_512`s as one on `SampKey`s. -/
def embed64_512 (P : XChoices) (n : ℕ) (δq : ℕ → ℚ) (check64 : Check64_512) {α : Type}
    (oe : OracleComp (specK64_512 P n aux δq check64) α) : OracleComp (specKS P n aux δq) α :=
  simulateQ (embed64Impl512 P n δq check64) oe

/-! ## Scope and ideal worlds (as 0.6.0) -/

/-- The scope of the Falcon-1024 target: `AdmN 10 C` (by `#eval`; one concrete `C` is kernel-checked
in `test/ScopeKernel.lean`), no range checks, `1/q` at 77 bits, shift rejection, `32` extra
key-expansion fraction bits. -/
structure Scope1024 (C : Choices) : Prop where
  adm : AdmN 10 C
  rchk : C.rchk = none
  qinv : C.qinv = .w77
  shiftRej : C.samp.shiftRej = true
  xn : C.xn = 32

/-- The scope of the Falcon-512 target: `Adm C` (0.6.0's Falcon-512 form, `AdmN 9`), otherwise as
`Scope1024`. -/
structure Scope512 (C : Choices) : Prop where
  adm : Adm C
  rchk : C.rchk = none
  qinv : C.qinv = .w77
  shiftRej : C.samp.shiftRej = true
  xn : C.xn = 32

/-- The ideal-world hypotheses of 0.6.0 (`falcon1024_exec_sampler_vs_true256`), with SamplerZ's
range `S`: worlds `implE`, `implM`, `implF` answering SamplerZ calls by `D_{σ,t}`, `D_{σ̄,t}`,
`D_{σ̄,t̄}`, `implF` given by an ideal sampler `sampI`, and uniform bits `ub`. Witnessed together
in one monad by `exec_sampler_worlds_exist1024` (non-vacuity (a)). -/
structure IdealWorlds (S : SampParams) {m : Type → Type u} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (implA : QueryImpl aux m)
    (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ) : Prop where
  hAE : ∀ x, implE (.inl x) = implA x
  hAM : ∀ x, implM (.inl x) = implA x
  hAF : ∀ x, implF (.inl x) = implA x
  hE : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
    discreteGaussianMeasure q.σ q.t
  hM : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implM (.inr q)) =
    discreteGaussianMeasure q.σbar q.t
  hF : ∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
    discreteGaussianMeasure q.σbar q.tbar
  hsamp : ∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
    (implF (.inr q) : m ℤ) = sampI σ t
  hI : ∀ σ t, inRangeB S σ = true → 𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal
  hub : UnifBits ub

/-! ## The target -/

/-- **The target at Falcon-1024**. For every admissible `C` in scope, every `δq`, every
experiment `oe` on `Key64`s with at most `K ≤ 2⁶⁴` signing attempts along every execution, every
`T ≥ 1` and every measurable event `s`: success `> c_S·T·2^−(λ″−2) + ε_add`, `ε_add = c_S·K·η₁`,
with the executable signer running `samplerZ falcon1024S C.samp ub` gives success `> T·2^−λ″` with
exact Falcon signing on the true tree (`ε_out = 0`). `c_S` is per table (`C.samp.base`). -/
def Q64Target1024 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64) :
    Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)] [∀ t, Nonempty (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 → ∀ (T : ℝ≥0∞), 1 ≤ T →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds falcon1024S implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α),
    PathSum (wK64 C.x C.xn δq check64) oe K →
  ∀ {s : Set α}, MeasurableSet s →
    cS C.samp.base * (T * (2 : ℝ≥0∞) ^ (-((lam : ℝ) - 2))) +
        cS C.samp.base * ENNReal.ofReal (K * η₁) <
      𝒟[simulateQ (execImplS1024 C δq implA (samplerZ falcon1024S C.samp ub))
        (embed64 C.x C.xn δq check64 oe)] s →
    T * (2 : ℝ≥0∞) ^ (-(lam : ℝ)) <
      𝒟[simulateQ implE (runT1024 _ (embed1024 C.x C.xn δq
        (embedS1024 C.x C.xn δq (embed64 C.x C.xn δq check64 oe))))] s

/-- **The target at Falcon-512** (`λ″` near `128`): `Q64Target1024` with 0.6.0's Falcon-512
objects (`SampKey`, `execImplS`, `embedS`, `embed`, `runT`, `falcon512S`, `Adm C`). Its hops and
budgets are the Falcon-512 instances (`Q64.Target512`) of `Q64.TargetG`; `q64Final512` proves it at
the numerals. -/
def Q64Target512 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64_512) :
    Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)] [∀ t, Nonempty (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope512 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 → ∀ (T : ℝ≥0∞), 1 ≤ T →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds falcon512S implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64_512 C.x C.xn aux δq check64) α),
    PathSum (wK64_512 C.x C.xn δq check64) oe K →
  ∀ {s : Set α}, MeasurableSet s →
    cS C.samp.base * (T * (2 : ℝ≥0∞) ^ (-((lam : ℝ) - 2))) +
        cS C.samp.base * ENNReal.ofReal (K * η₁) <
      𝒟[simulateQ (execImplS C δq implA (samplerZ falcon512S C.samp ub))
        (embed64_512 C.x C.xn δq check64 oe)] s →
    T * (2 : ℝ≥0∞) ^ (-(lam : ℝ)) <
      𝒟[simulateQ implE (runT _ (embed C.x C.xn δq
        (embedS C.x C.xn δq (embed64_512 C.x C.xn δq check64 oe))))] s

/-! ## Non-degenerate parameters and the form of the final theorems -/

/-- Per-table caps on `c_S`: bounds with slack, not computed values (they only exclude a degenerate
`c_S`; each bit of cap costs one bit of threshold, not soundness). The final theorems use
`cS1024` (`2^(3/16)` for `b79`, `2^(9/16)` for `b72`, `Q64.Final1024`) at both sizes. -/
noncomputable def cSCap : BaseBits → ℝ
  | .b79 => (2 : ℝ) ^ (1 / 4 : ℝ)
  | .b72 => 2

/-- **Non-degenerate parameters** (at the numerals: `meaningful1024`, `meaningful512`):
`λ″ ≥ lamMin` (the target is monotone in `λ″`, so a floor is what matters), `λ″ ≤ 512` (the σ hop's
per-call leaf conditions at order `2λ″ − 1 ≤ 1023`, `CallP.hleaf1023`, as `HopB.renyiP`),
`c_S ≤ cSCap` per table (excludes `c_S = ⊤`, which makes the target true for every experiment), and
`c_S·2⁶⁴·η₁ ≤ 2^−(λ″+16)` (so `ε_add = c_S·K·η₁` is far below `T·2^−λ″` at every `K ≤ 2⁶⁴`, `T ≥ 1`;
excludes `η₁` near `1/K`, which empties the target below a large success). Not in it: that the ideal
worlds exist together (`worlds1024`, `worlds512`, as 0.6.0's `exec_sampler_worlds_exist1024`); that
keys pass `check64` at the chosen `(D, M, B)` (KAT runs, evidence; `check64 = fun _ _ _ => false`
empties `Key64`). -/
def Meaningful (lamMin lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) : Prop :=
  lamMin ≤ lam ∧ lam ≤ 512 ∧ (∀ b, cS b ≤ ENNReal.ofReal (cSCap b)) ∧
    ∀ b, cS b * ENNReal.ofReal (2 ^ 64 * η₁) ≤ (2 : ℝ≥0∞) ^ (-((lam : ℝ) + 16))

/-- `Meaningful` at Falcon-1024: `λ″ ≥ 254`. -/
def Meaningful1024 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) : Prop :=
  Meaningful 254 lam cS η₁

/-- `Meaningful` at Falcon-512: `λ″ ≥ 126`, with the same `c_S` caps as Falcon-1024 (half the calls
per attempt). -/
def Meaningful512 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) : Prop :=
  Meaningful 126 lam cS η₁

/-- **The final theorem's statement at Falcon-1024** (`q64Final1024`): non-degenerate parameters
and the target. -/
def Q64Final1024 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64) : Prop :=
  Meaningful1024 lam cS η₁ ∧ Q64Target1024.{u} lam cS η₁ check64

/-- **The final theorem's statement at Falcon-512** (`q64Final512`): non-degenerate parameters
and the target. -/
def Q64Final512 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ : ℝ) (check64 : Check64_512) : Prop :=
  Meaningful512 lam cS η₁ ∧ Q64Target512.{u} lam cS η₁ check64

/-! ## The call embedding and Lemma 4.13's objects (parameters) -/

/-- **The call embedding** (a parameter; `embedE`, `Q64.Embed`, is the one the final theorem
uses): one signing attempt on both trees with the
executable arithmetic, each SamplerZ call carrying the true leaf `σ`, the exact true-tree centre
`t`, the stored leaf `σ̄` and the executable centre `t̄` (`Falcon.CallP`); `next k c h`: the
parameters of the next SamplerZ call after the answers `h` (`none`: the attempt is over). -/
structure CallEmbed64 (check64 : Check64) : Type 1 where
  sign : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) (C : Choices) (δq : ℕ → ℚ),
    Key64 C.x C.xn δq check64 → ZPoly 10 → OracleComp (FalconGame.spec aux Falcon.CallP) (Sig 10)
  next : ∀ (C : Choices) (δq : ℕ → ℚ), Key64 C.x C.xn δq check64 → ZPoly 10 → List ℤ →
    Option Falcon.CallP

/-- The SamplerZ calls of `oa` follow `nx`: after the answers `h`, `oa` makes the call `nx h`, or
stops when `nx h = none`; no auxiliary queries. -/
inductive Follows (nx : List ℤ → Option Falcon.CallP) :
    {α : Type} → OracleComp (FalconGame.spec aux Falcon.CallP) α → List ℤ → Prop
  | pure {α : Type} (x : α) (h : List ℤ) (hn : nx h = none) : Follows nx (pure x) h
  | query_bind {α : Type} (q : Falcon.CallP)
      (k : ℤ → OracleComp (FalconGame.spec aux Falcon.CallP) α) (h : List ℤ)
      (hn : nx h = some q) (hk : ∀ z, Follows nx (k z) (h ++ [z])) :
      Follows nx ((liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inr q)) :
        OracleComp _ ℤ) >>= k) h

/-- **The specifying hypotheses of the call embedding** (`embedE_spec` for `embedE`). `exec`: under
every world answering a call by `sampI σ̄ t̄` it is the executable attempt `signX` on the stored
tree (world equality, as `world_eq1024`). `exact`: under every world with law `D_{σ,t}` it has the
law of exact signing on the true tree (`signTP`). `trace`: its calls are `next`. `calls`: at most
`2048` calls per attempt. -/
structure CallEmbedSpec (check64 : Check64) (E : CallEmbed64 check64) : Prop where
  exec : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    (C : Choices), AdmN 10 C → C.rchk = none → ∀ (δq : ℕ → ℚ)
    (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m) (samp : Fx 64 → Fx 64 → m ℤ),
    (∀ (σ t : Fx 64) (q : Falcon.CallP), q.σbar = σ.toReal → q.tbar = t.toReal →
      (implF (.inr q) : m ℤ) = samp σ t) →
    ∀ (k : Key64 C.x C.xn δq check64) (c : ZPoly 10),
      simulateQ implF (E.sign aux C δq k c) = signX C samp (storeC C.x C.xn k.raw σ1024q) k.raw c
  exact : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (C : Choices), AdmN 10 C → C.rchk = none →
    ∀ (δq : ℕ → ℚ) (implE : QueryImpl (FalconGame.spec aux Falcon.CallP) m),
    (∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implE (.inr q)) =
      discreteGaussianMeasure q.σ q.t) →
    ∀ (k : Key64 C.x C.xn δq check64) (c : ZPoly 10),
      @evalDist m _ (Sig 10) ⊤ (simulateQ implE (E.sign aux C δq k c)) =
        @evalDist m _ (Sig 10) ⊤
          (simulateQ implE (signTP (aux := aux) (fun j => (δq j : ℝ)) k.1.1.toGood c))
  trace : ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10),
    Follows (aux := aux) (E.next C δq k c) (E.sign aux C δq k c) []
  calls : ∀ (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (c : ZPoly 10)
    (h : List ℤ) (q : Falcon.CallP), E.next C δq k c h = some q → h.length < 2048

/-- **Lemma 4.13's objects** (a parameter; `linE`, `Q64.Lin`, is Def 4.12's). H's Def 4.12 /
Lemma 4.13 objects for our chain, per key (and
hash, and answers so far): the stored leaf `σ̃ᵢ` and the true leaf `σᵢ` of call `i`, a matrix `K`
(row `i`, column `j`) and leaf centres `c̃ᵢ`. Def 4.12's are `K = L̃⁻¹L − I_N` and `c̃` the leaf
centres of exact arithmetic on the stored tree at the exact centre (H p. 47); `HLin` pins less (see
there). No range-validity field: with `C.rchk = none` and `C.word = none` the executable arithmetic
is unbounded `Int` and has no range condition (range checks are not proved, header). -/
structure Lin413 (check64 : Check64) : Type where
  σs : ∀ (C : Choices) (δq : ℕ → ℚ), Key64 C.x C.xn δq check64 → ℕ → ℝ
  σt : ∀ (C : Choices) (δq : ℕ → ℚ), Key64 C.x C.xn δq check64 → ℕ → ℝ
  Kmat : ∀ (C : Choices) (δq : ℕ → ℚ), Key64 C.x C.xn δq check64 → ℕ → ℕ → ℝ
  ctil : ∀ (C : Choices) (δq : ℕ → ℚ), Key64 C.x C.xn δq check64 → ZPoly 10 → List ℤ → ℝ

variable {check64 : Check64}

/-- The executable centre `t̄ⱼ` of call `j` along the answers `h`. -/
noncomputable def tbarAt (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) : ℝ :=
  ((E.next C δq k c (h.take j)).map Falcon.CallP.tbar).getD 0

/-- The random offset `eⱼ = zⱼ − t̄ⱼ` (Lemma 4.13). -/
noncomputable def eAt (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) : ℝ :=
  (h.getD j 0 : ℝ) - tbarAt E C δq k c h j

/-- The rounding remainder `rⱼ = t̄ⱼ − c̃ⱼ` (Lemma 4.13). -/
noncomputable def rAt (E : CallEmbed64 check64) (L : Lin413 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) (j : ℕ) : ℝ :=
  tbarAt E C δq k c h j - L.ctil C δq k c (h.take j)

/-- `h` is a history of the attempt: every prefix of `h` is followed by a call. -/
def RunHist (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (h : List ℤ) : Prop :=
  ∀ j < h.length, (E.next C δq k c (h.take j)).isSome = true

/-- The box radius `y = 41.5`, absolute around `t̄ᵢ` (0.6.0's `pclamp` radius at Falcon-1024). -/
noncomputable def boxY : ℝ := 83 / 2

/-- Every answer of `h` is within the box: `|zⱼ − t̄ⱼ| < y`. -/
def InBox (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (y : ℝ) (h : List ℤ) : Prop :=
  ∀ j < h.length, |(h.getD j 0 : ℝ) - tbarAt E C δq k c h j| < y

/-! ## The stop rule and the worlds of H1, H2a, H2b -/

/-- **The stop rule** (state: the remaining budget `W_tail − Σ_{j<i} Δⱼ²/σ̄ⱼ²`): before call `i`,
abort when the partial sum including `Δᵢ²/σ̄ᵢ²` (`Δᵢ = t̄ᵢ − tᵢ`) exceeds `W_tail`; after the answer
`zᵢ`, abort when `|zᵢ − t̄ᵢ| ≥ y`. Auxiliary queries pass through. -/
noncomputable def stopImpl (y : ℝ) :
    QueryImpl (FalconGame.spec aux Falcon.CallP)
      (StateT ℝ (OptionT (OracleComp (FalconGame.spec aux Falcon.CallP))))
  | .inl x => liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inl x))
  | .inr q => do
      let S ← get
      if S < (q.tbar - q.t) ^ 2 / q.σbar ^ 2 then failure
      else
        set (S - (q.tbar - q.t) ^ 2 / q.σbar ^ 2)
        let z ← (liftM (OracleSpec.query (spec := FalconGame.spec aux Falcon.CallP) (.inr q)) :
          StateT ℝ (OptionT (OracleComp (FalconGame.spec aux Falcon.CallP))) ℤ)
        if y ≤ |(z : ℝ) - q.tbar| then failure else pure z

/-- **The stopped run** of `oa` with budget `W_tail` and box `y`: `none` when the stop rule fires
(bad), else the output of `oa`. -/
noncomputable def stopRun (Wtail y : ℝ) {α : Type}
    (oa : OracleComp (FalconGame.spec aux Falcon.CallP) α) :
    OracleComp (FalconGame.spec aux Falcon.CallP) (Option α) :=
  Option.map Prod.fst <$> ((simulateQ (stopImpl y) oa).run Wtail).run

/-- Signing attempts by the call embedding under the call world `W` (`W = implM`: the world M,
`D_{σ̄,t}`; `W = implE`: exact Falcon, `D_{σ,t}`). -/
def implQ (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ) {m : Type → Type u} [Monad m]
    (implA : QueryImpl aux m) (W : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    QueryImpl (specK64 C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => simulateQ W (E.sign aux C δq kc.1 kc.2)

/-- **The guarded world G** (a proof device): a signing attempt runs the stopped signing under
`implF`; when the stop rule fires, it answers by a fresh signing in M (under `implM`). -/
noncomputable def implG (E : CallEmbed64 check64) (C : Choices) (δq : ℕ → ℚ) (Wtail y : ℝ)
    {m : Type → Type u} [Monad m] (implA : QueryImpl aux m)
    (implF implM : QueryImpl (FalconGame.spec aux Falcon.CallP) m) :
    QueryImpl (specK64 C.x C.xn aux δq check64) m
  | .inl x => implA x
  | .inr kc => simulateQ implF (stopRun Wtail y (E.sign aux C δq kc.1 kc.2)) >>= fun r =>
      r.elim (simulateQ implM (E.sign aux C δq kc.1 kc.2)) pure

/-! ## Named hypotheses -/

/-- **`HS`** (proved: `hs1024`): per SamplerZ call at Falcon-1024 with shift rejection, every `σ̄`
in range and every `t̄`, `R_{a_S}(samplerZ ‖ D_{σ̄,t̄}) ≤ exp ε_S` on uniform bits, the fuel cut
(`fuel = 128`) included (the sampler is `samplerZ` itself); order and bound per table. -/
def HS (aS εS : BaseBits → ℝ) : Prop :=
  ∀ {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (SC : SampChoices), SC.shiftRej = true →
  ∀ (ub : ℕ → m ℕ), UnifBits ub → ∀ (σ t : Fx 64), inRangeB falcon1024S σ = true →
    renyiDiv (aS SC.base) 𝒟[samplerZ falcon1024S SC ub σ t]
        (discreteGaussianMeasure σ.toReal t.toReal) ≤
      ENNReal.ofReal (Real.exp (εS SC.base))

/-- **`HLin`** (proved for `embedE`, `linE`: `hlin`): H's Lemma 4.13 for our chain (w77, `xn = 32`,
scale-first plain `t`, stored vs true tree). `K` strictly lower triangular; along every history `h`
of an attempt with `|cᵢ| < 12289`, call `i = |h|` has stored and true leaves `σ̃ᵢ`, `σᵢ` independent
of `z` (and of `c`), and `Δᵢ = t̄ᵢ − tᵢ = rᵢ + Σ_{j<i} Kᵢⱼ(eⱼ + rⱼ)`, i.e. `Δ = eK + r(I_N + K)`
with `K` acting on the row vector (`(eK)ᵢ = Σ_{j<i} eⱼKᵢⱼ` in this file's indexing).

What `HLin` pins: the leaves' independence of `z`, and that `K` is strictly lower triangular and
independent of `z`. It does not pin `K = L̃⁻¹L − I_N` or `c̃`: for every such `K`, the recursion
`rᵢ := Δᵢ − Σ_{j<i} Kᵢⱼ(eⱼ + rⱼ)`, `c̃ᵢ := t̄ᵢ − rᵢ` solves the identity. Choice: `Tail414` is
stated for every `L` meeting `HLin` (`tail414` proves the tail for every such pair `(K, c̃)`), and
`linE` is Def 4.12's `L` (`K = L̃⁻¹L − I_N`, `c̃` by exact arithmetic on the stored tree at the
exact centre), for which `check64_sound` gives `HCheck`, so that `µ_key`, `B̄_K` are Def 4.12's
quantities. -/
def HLin (E : CallEmbed64 check64) (L : Lin413 check64) : Prop :=
  ∀ (C : Choices), Scope1024 C → ∀ (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64),
    (∀ i j, i ≤ j → L.Kmat C δq k i j = 0) ∧
    ∀ (c : ZPoly 10), (∀ i, |c i| < 12289) → ∀ (h : List ℤ) (q : Falcon.CallP),
      RunHist E C δq k c h → E.next C δq k c h = some q →
      q.σbar = L.σs C δq k h.length ∧ q.σ = L.σt C δq k h.length ∧
      q.tbar - q.t = rAt E L C δq k c h h.length +
        ∑ j ∈ Finset.range h.length,
          L.Kmat C δq k h.length j * (eAt E C δq k c h j + rAt E L C δq k c h j)

/-- **`HTail`** (at the numerals: `htail1024`, from `tail414`): for keys passing `check64` and every
`c` with `|cᵢ| < 12289`, one signing attempt under the ideal sampler at the computed parameters
(`D_{σ̄,t̄}`) stops (box exit or `W > W_tail`) with probability at most `η₁` (`Meaningful1024` needs
`η₁ ≲ 2⁻³⁴⁰`; `Tail414` gives it from `HLin`, `HCheck` and Lemma 4.14's `W_tail`). -/
def HTail (E : CallEmbed64 check64) (Wtail η₁ : ℝ) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) {m : Type → Type u} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m),
    (∀ q, @evalDist m _ ((FalconGame.spec aux _).Range (.inr q)) ⊤ (implF (.inr q)) =
      discreteGaussianMeasure q.σbar q.tbar) →
  ∀ (k : Key64 C.x C.xn δq check64) (c : ZPoly 10), (∀ i, |c i| < 12289) →
    @evalDist m _ (Option (Sig 10)) ⊤ (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq k c)))
        {none} ≤ ENNReal.ofReal η₁

/-- **`HCheck`** (proved for `embedE`, `linE` at `check64 Θ` and `Θ`'s `D`, `M`, `B`:
`check64_sound`; H's Hyp. I.91 items 4-6, which H assumes):
for every key passing `check64` (`Key64`; `Close δ` at `δq` comes with `check1024`): the stored
leaves in SamplerZ's range; `δ̄_K = maxᵢ |σ̃ᵢ/σᵢ − 1| ≤ D`;
`µ_key = Σᵢ Σ_{j<i} Kᵢⱼ² σ̃ⱼ²/σ̃ᵢ² ≤ M`; and for every `c` with `|cᵢ| < 12289` and every full
history `z` in the `41.5` box, `Σᵢ (r(I_N + K))ᵢ²/σ̃ᵢ² ≤ B` (so `B̄_K ≤ B`, Def 4.12's `σ̃`
normalisation, the guard's: `W = Σᵢ Δᵢ²/σ̃ᵢ²` is weighted by the same `σ̃`, so no `(1 + D)²`
factor arises; it appears only for H's `W = Σᵢ Δᵢ²/σᵢ²`). -/
def HCheck (E : CallEmbed64 check64) (L : Lin413 check64) (D M B : ℝ) : Prop :=
  ∀ (C : Choices), Scope1024 C → ∀ (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64),
    (∀ i < 2048, 1298280334 / 10 ^ 9 ≤ L.σs C δq k i ∧ L.σs C δq k i ≤ 18205 / 10000) ∧
    (∀ i < 2048, |L.σs C δq k i / L.σt C δq k i - 1| ≤ D) ∧
    (∑ i ∈ Finset.range 2048, ∑ j ∈ Finset.range i,
        L.Kmat C δq k i j ^ 2 * L.σs C δq k j ^ 2 / L.σs C δq k i ^ 2) ≤ M ∧
    ∀ (c : ZPoly 10), (∀ i, |c i| < 12289) → ∀ (h : List ℤ), h.length = 2048 →
      RunHist E C δq k c h → InBox E C δq k c boxY h →
      (∑ i ∈ Finset.range 2048, (rAt E L C δq k c h i +
          ∑ j ∈ Finset.range i, L.Kmat C δq k i j * rAt E L C δq k c h j) ^ 2 /
            L.σs C δq k i ^ 2) ≤ B

/-- The stored-leaf lower bound of `falcon1024S` (`σlo` of `theorem2`'s centre hop). -/
noncomputable def σlo1024 : ℝ := 1298280334 / 10 ^ 9

/-- The stored-leaf upper bound of `falcon1024S` (`σ̄max` of the `W_tail` conversion). -/
noncomputable def σmax1024 : ℝ := 18205 / 10000

/-- `theorem2`'s centre-hop constant `κ₂` at order `a` and `σlo`. -/
noncomputable def κ₂ (a σlo : ℝ) : ℝ :=
  a / (2 * σlo ^ 2) + a * (a + 1) * (1 / 2 ^ 30) / (2 * (a - 1))

/-- Per attempt `Σᵢ (1/σ̄ᵢ² − 1/σᵢ²)²` from `|σ̄ᵢ/σᵢ − 1| ≤ D` and `σᵢ ≥ 1.2778` (`Falcon.CallP`),
`2048` calls. -/
noncomputable def s1Att (D : ℝ) : ℝ := 2048 * ((10000 / 12778) ^ 2 * (1 / (1 - D) ^ 2 - 1)) ^ 2

/-- **`HBudget`** (at the numerals: `hbudget1024`): the arithmetic of the budgets at `K = 2⁶⁴`.
H0: per table, `a_S ≥ 2` and `c_S ≥ (R·θ₀^(−1/(a_S−1)))^((a_S−1)/a_S)`, `R = exp(2⁷⁵·ε_S)`
(`2048·2⁶⁴` calls), `θ₀ = 2^−(λ″−2)`. H2a (`h36` form, order `a = 2λ″ − 3`, weight `(t̄ − t)²`,
`ΣΔ² ≤ W_tail·σ̄max²` per attempt, mixture term with `b ≤ η₁`):
`2⁶⁴·ln((1 − η₁)^(1−a)·exp((a − 1)·κ₂·W_tail·σ̄max²) + η₁) ≤ (a − 1)·ln((1 + 1/(4N₀))^N₀)`.
H2b (`h35` form, order `2λ″ − 1`, `τlo = 3/10`): at `S₁ = 2⁶⁴·s1Att D`. -/
def HBudget (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ) :
    Prop :=
  (∀ b, 2 ≤ aS b ∧
    ENNReal.ofReal ((Real.exp (2 ^ 75 * εS b) *
      ((2 : ℝ) ^ (-((lam : ℝ) - 2))) ^ (-1 / (aS b - 1))) ^ ((aS b - 1) / aS b)) ≤ cS b) ∧
  (0 ≤ η₁ ∧ η₁ < 1 ∧
    (2 : ℝ) ^ 64 * Real.log ((1 - η₁) ^ (1 - (2 * (lam : ℝ) - 3)) *
        Real.exp ((2 * (lam : ℝ) - 3 - 1) * κ₂ (2 * (lam : ℝ) - 3) σlo1024 *
          (Wtail * σmax1024 ^ 2)) + η₁) ≤
      (2 * (lam : ℝ) - 3 - 1) * Real.log ((1 + 1 / (4 * (N₀ : ℝ))) ^ N₀)) ∧
  (0 ≤ D ∧ D < 1 ∧
    Real.exp ((2 * (lam : ℝ) - 1) * (2 * (lam : ℝ)) * ((2 : ℝ) ^ 64 * s1Att D) *
        ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / (2 * (2 * (lam : ℝ) - 2))) ≤
      (1 + 1 / (4 * (N₀ : ℝ))) ^ N₀)

/-! ## The hops -/

/-- **H0** (from `HS` and `HBudget`: `r0`; threshold form, `thresh_samplerE`
regeneralised): exec signer + exec SamplerZ → exec signer + ideal `D_{σ̄,t̄}` per call. For every
`θ ≥ 2^−(λ″−2)`: success `> c_S·θ` with `samplerZ falcon1024S C.samp ub` gives success `> θ` with
an ideal sampler `sampI` on `falcon1024S`'s range. -/
def H0 (lam : ℕ) (cS : BaseBits → ℝ≥0∞) (check64 : Check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (sampI : Fx 64 → Fx 64 → m ℤ),
    (∀ σ t, inRangeB falcon1024S σ = true →
      𝒟[sampI σ t] = discreteGaussianMeasure σ.toReal t.toReal) →
  ∀ (ub : ℕ → m ℕ), UnifBits ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α),
    PathSum (wK64 C.x C.xn δq check64) oe K →
  ∀ {s : Set α}, MeasurableSet s → ∀ (θ : ℝ≥0∞), (2 : ℝ≥0∞) ^ (-((lam : ℝ) - 2)) ≤ θ →
    cS C.samp.base * θ <
      𝒟[simulateQ (execImpl64 C δq check64 implA (samplerZ falcon1024S C.samp ub)) oe] s →
    θ < 𝒟[simulateQ (execImpl64 C δq check64 implA sampI) oe] s

/-- **H1** (from `HTail`: `r1`; total variation, `etvDist_simulateQ_le_path` with
`wK64`): exec signer + ideal sampler → the guarded world G, within `η₁·K`. -/
def H1 (η₁ Wtail : ℝ) (E : CallEmbed64 check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds falcon1024S implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α),
    PathSum (wK64 C.x C.xn δq check64) oe K →
    (𝒟[simulateQ (execImpl64 C δq check64 implA sampI) oe]).etvDist
        𝒟[simulateQ (implG E C δq Wtail boxY implA implF implM) oe] ≤
      ENNReal.ofReal (η₁ * K)

/-- **H2a** (`r2a`: mixture convexity, restricted MGF ≤ MGF of the stopped run,
`renyiMGF_simulateQ_le_path`, `HBudget`'s `h36` form): G → M, joint Rényi MGF at order
`2λ″ − 3` within lemma15's budget at `λ″ − 1` (`(1 + 1/(4N₀))^N₀` on `R`). -/
def H2a (lam N₀ : ℕ) (Wtail : ℝ) (E : CallEmbed64 check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds falcon1024S implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α),
    PathSum (wK64 C.x C.xn δq check64) oe K →
    renyiMGF (2 * (lam : ℝ) - 3) 𝒟[simulateQ (implG E C δq Wtail boxY implA implF implM) oe]
        𝒟[simulateQ (implQ E C δq implA implM) oe] ≤
      (ENNReal.ofReal (1 + 1 / (4 * N₀)) ^ N₀) ^ ((2 * (lam : ℝ) - 3) - 1)

/-- **H2b** (`r2b`: `theorem2`'s σ hop per call, `renyiMGF_simulateQ_le_path`,
`HCheck`'s `δ̄_K ≤ D`, `HBudget`'s `h35` form; unguarded): M → exact Falcon, joint Rényi MGF at
order `2λ″ − 1` within lemma15's budget at `λ″`. -/
def H2b (lam N₀ : ℕ) (E : CallEmbed64 check64) : Prop :=
  ∀ {ιA : Type} (aux : OracleSpec.{0, 0} ιA) [∀ t, Countable (aux t)]
    {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m] (C : Choices), Scope1024 C →
  ∀ (δq : ℕ → ℚ) (K : ℕ), K ≤ 2 ^ 64 →
  ∀ (implA : QueryImpl aux m) (implE implM implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (sampI : Fx 64 → Fx 64 → m ℤ) (ub : ℕ → m ℕ),
    IdealWorlds falcon1024S implA implE implM implF sampI ub →
  ∀ {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (oe : OracleComp (specK64 C.x C.xn aux δq check64) α),
    PathSum (wK64 C.x C.xn δq check64) oe K →
    renyiMGF (2 * (lam : ℝ) - 1) 𝒟[simulateQ (implQ E C δq implA implM) oe]
        𝒟[simulateQ (implQ E C δq implA implE) oe] ≤
      (ENNReal.ofReal (1 + 1 / (4 * N₀)) ^ N₀) ^ ((2 * (lam : ℝ) - 1) - 1)

/-! ## From the named hypotheses to the hops -/

/-- **R0** (proved: `r0`): `HS` and `HBudget`'s H0 part (`a_S`, `c_S` per table at `2⁷⁵` calls)
give `H0` (`thresh_samplerE` regeneralised beyond `N ≤ 2⁴⁶(256 − e)`). -/
def R0 (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D : ℝ)
    (check64 : Check64) : Prop :=
  HS.{u} aS εS → HBudget lam N₀ aS εS cS η₁ Wtail D → H0.{u} lam cS check64

/-- **R1** (proved: `r1`): with the call embedding's `exec` (the executable attempt under `sampI`
is `E.sign` under `implF`) and `HTail` (per attempt, G differs from it only when the stop rule
fires), `etvDist_simulateQ_le_path` with `wK64` gives `H1`. -/
def R1 (η₁ Wtail : ℝ) (E : CallEmbed64 check64) : Prop :=
  CallEmbedSpec.{u} check64 E → HTail.{u} E Wtail η₁ → H1.{u} η₁ Wtail E

/-- **R2a** (proved: `r2a`): mixture convexity with `b = P(bad) ≤ η₁` (`HTail`), the restricted MGF
at most the MGF of the stopped run, `theorem2`'s centre hop per call (every call of an attempt with
`|cᵢ| < 12289` has its stored leaf in `[σlo, σ̄max]`, from `HLin`, `HCheck`'s leaf range and
`CallEmbedSpec.trace`, `.calls`; `ΣΔ² ≤ W_tail·σ̄max²` by the guard), `renyiMGF_simulateQ_le_path`
and `HBudget`'s `h36` form give `H2a`. -/
def R2a (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed64 check64) (L : Lin413 check64) : Prop :=
  3 ≤ lam → CallEmbedSpec.{u} check64 E → HLin E L → HTail.{u} E Wtail η₁ → HCheck E L D M B →
    HBudget lam N₀ aS εS cS η₁ Wtail D → H2a.{u} lam N₀ Wtail E

/-- **R2b** (proved: `r2b`): `theorem2`'s σ hop per call with `|σ̄ᵢ/σᵢ − 1| ≤ D` (`HLin` links the
calls' leaves to `L.σs`, `L.σt`; `HCheck` bounds them), `σᵢ ≥ 1.2778` (`Falcon.CallP`), at most
`2048` calls (`CallEmbedSpec.calls`), so `s1Att D` per attempt; `renyiMGF_simulateQ_le_path` and
`HBudget`'s `h35` form give `H2b`. `3 ≤ λ″ ≤ 512`: the route uses `CallP.hleaf1023` (orders
`2λ″ − 1 ≤ 1023`, as `HopB.renyiP`); `h35` with `HCheck`'s `D` would give the leaf conditions only
up to `2λ″ − 1 ≈ 2.4·10¹⁶`. -/
def R2b (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed64 check64) (L : Lin413 check64) : Prop :=
  3 ≤ lam → lam ≤ 512 → CallEmbedSpec.{u} check64 E → HLin E L → HCheck E L D M B →
    HBudget lam N₀ aS εS cS η₁ Wtail D → H2b.{u} lam N₀ E

/-- The largest per-call box-exit probability at a stored leaf in range:
`sup P[|z − c| ≥ y]`, `z ~ D_{σ,c}`, over `σ ∈ [σlo, σ̄max]` and `c ∈ ℝ` (`y = 41.5`). -/
noncomputable def boxTail : ℝ≥0∞ :=
  ⨆ (σ : ℝ) (_ : σ ∈ Set.Icc σlo1024 σmax1024) (c : ℝ),
    discreteGaussianMeasure σ c {z : ℤ | boxY ≤ |(z : ℝ) - c|}

/-- **Tail414** (proved: `tail414`): H's Lemma 4.14 for our chain, in the guard's `σ̄` normalisation
(`W = Σᵢ Δᵢ²/σ̄ᵢ²`, `µ_key` and `B̄_K` weighted by the same `σ̃ = σ̄`, so H's factor `(1 + D)²` is
`1`), for every `Lin413` meeting `HLin`. Its assumptions: (A1)-(A3) are `HCheck`'s `D`, `M`, `B`;
(A4) is the smoothing bound `ρ_{σ,c}(ℤ) ∈ [(1 − ε)√(2π)σ, (1 + ε)√(2π)σ]` on the leaf range; (A5)
(no fringe, `ε_hi = 0`) holds for the ideal sampler `D_{σ̄,t̄}`; (A6), (A7) are `HCheck`'s leaf
range. With `κ = (1 + ε)/(1 − ε)`, `η′ = η_W/(2N κ^N)`, `N = 2048` and
`((2M ln(1/η′))^½ + B^½)² ≤ W_tail`, the in-box event `W > W_tail` has probability at most `η_W`;
with the box exits (at most `2048·boxTail`, union bound) the stop rule fires with probability at
most `η₁` when `η_W + 2048·boxTail ≤ η₁`. -/
def Tail414 (E : CallEmbed64 check64) (L : Lin413 check64) (D M B ε ηW Wtail η₁ : ℝ) : Prop :=
  CallEmbedSpec.{u} check64 E → HLin E L → HCheck E L D M B →
  0 ≤ M → 0 ≤ B → 0 < ηW → ηW < 1 → 0 ≤ ε → ε < 1 →
  (∀ σ c : ℝ, σ ∈ Set.Icc σlo1024 σmax1024 →
    (1 - ε) * √(2 * Real.pi) * σ ≤ discreteGaussianSum σ c ∧
      discreteGaussianSum σ c ≤ (1 + ε) * √(2 * Real.pi) * σ) →
  (√(2 * M * Real.log (1 / (ηW / (2 * 2048 * ((1 + ε) / (1 - ε)) ^ 2048)))) + √B) ^ 2 ≤
    Wtail →
  ENNReal.ofReal ηW + 2048 * boxTail ≤ ENNReal.ofReal η₁ →
  HTail.{u} E Wtail η₁

/-! ## Assembly -/

/-- **The assembly** (proved: `q64Assembly`): for `λ″ ≥ 3` and a call embedding meeting its
specifying hypotheses, H0, H1, H2a and H2b give the target (`exec64_eq`; H0; H1 with
`le_add_etvDist`; lemma15 at `λ″ − 1` and at `λ″`; `CallEmbedSpec.exact` for the exact world). -/
def Q64Assembly (lam N₀ : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ) (check64 : Check64)
    (E : CallEmbed64 check64) : Prop :=
  3 ≤ lam → CallEmbedSpec.{u} check64 E →
    H0.{u} lam cS check64 ∧ H1.{u} η₁ Wtail E ∧ H2a.{u} lam N₀ Wtail E ∧ H2b.{u} lam N₀ E →
      Q64Target1024.{u} lam cS η₁ check64

/-- **The final theorem with every gap a named hypothesis** (proved: `q64FromHyps`, from `r0`,
`r1`, `r2a`, `r2b` and `q64Assembly`; `3 ≤ λ″` from `Meaningful1024`). The premises and what
discharges them in `q64Final1024`: `CallEmbedSpec` (`embedE_spec`), `HS` (`hs1024`), `HLin`
(`hlin`), `HTail` (`htail1024`, from `tail414` with `HLin` and `HCheck`), `HCheck`
(`check64_sound`), `HBudget` (`hbudget1024`), `Meaningful1024` (`meaningful1024`). -/
def Q64FromHyps (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (check64 : Check64) (E : CallEmbed64 check64) (L : Lin413 check64) : Prop :=
  Meaningful1024 lam cS η₁ → CallEmbedSpec.{u} check64 E → HS.{u} aS εS → HLin E L →
    HTail.{u} E Wtail η₁ → HCheck E L D M B → HBudget lam N₀ aS εS cS η₁ Wtail D →
      Q64Final1024.{u} lam cS η₁ check64

end FalconPrecision.Q64
