/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.TargetG

/-! # Out-of-range hashes, path sums and query predicates of a call embedding

`sign_eq_pure_noneG`: at every size, for every `E` meeting `CallEmbedSpecG`, a hash `c` with some
`|cᵢ| ≥ 12289` gives `E.sign aux C δq k c = pure none` (`CallEmbedSpecG.exec` in `OptionT ULift`,
every call answered by `failure`: `signX` is `pure none` there, and a computation making a query
simulates to `failure`); `sign_eq_pure_none`: the same at Falcon-1024. `pathSum_of_follows`: a
computation following `nx` from the answers `h`, whose calls after every history have index below
`N` and weight at most `B`, has path sum `B·(N − |h|)`. `allQueriesSatisfy_of_follows`: such a
computation whose calls after every history satisfy `G` makes only queries in `G`. `hist_snoc`: the
history step both use. -/

@[expose] public section

open OracleSpec OracleComp FalconPrecision.RenyiPath FalconPrecision.Exec

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

/-- A computation whose simulation under the always-`failure` handler is `pure x` is `pure x`. -/
theorem eq_pure_of_simulateQ_failure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {x : α}
    (h : simulateQ (fun _ => (failure : OptionT ULift.{u, 0} _)) oa = pure x) : oa = pure x := by
  induction oa using OracleComp.inductionOn with
  | pure y =>
    rw [simulateQ_pure] at h
    have := congrArg (fun z : OptionT ULift.{u, 0} α => z.run.down) h
    simp only [OptionT.run_pure] at this
    rw [Option.some_inj.1 this]
  | query_bind t k _ =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    have := congrArg (fun z : OptionT ULift.{u, 0} α => z.run.down) h
    simp only [failure_bind, OptionT.run_failure] at this
    exact absurd (show (none : Option α) = some x from this) (by simp)

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- **Out-of-range hashes** at every size. -/
theorem sign_eq_pure_noneG {Nc : ℕ} {E : CallEmbedG L S SP check64}
    (hE : CallEmbedSpecG.{u} Nc check64 E) (aux : OracleSpec.{0, 0} ιA) (C : Choices)
    (hA : AdmN (L + 1) C) (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) (hc : ¬∀ i, |c i| < 12289) : E.sign aux C δq k c = pure none := by
  have h := hE.exec aux (m := OptionT ULift.{u, 0}) C hA hR δq (fun _ => failure)
    (fun _ _ => failure) (fun _ _ _ _ _ => rfl) k c
  simp only [signX, hc, ↓reduceIte] at h
  exact eq_pure_of_simulateQ_failure h

end Size

variable {check64 : Check64}

/-- **Out-of-range hashes** (Falcon-1024: `sign_eq_pure_noneG` at `E.toG`). -/
theorem sign_eq_pure_none {E : CallEmbed64 check64} (hE : CallEmbedSpec.{u} check64 E)
    (aux : OracleSpec.{0, 0} ιA) (C : Choices) (hA : AdmN 10 C) (hR : C.rchk = none) (δq : ℕ → ℚ)
    (k : Key64 C.x C.xn δq check64) (c : ZPoly 10) (hc : ¬∀ i, |c i| < 12289) :
    E.sign aux C δq k c = pure none :=
  sign_eq_pure_noneG ((callEmbedSpec_eq E).mp hE) aux C hA hR δq k c hc

/-- A history followed by a call extends by its answer. -/
theorem hist_snoc {nx : List ℤ → Option Falcon.CallP} {h : List ℤ} {q : Falcon.CallP}
    (hh : ∀ j < h.length, (nx (h.take j)).isSome = true) (hn : nx h = some q) (z : ℤ) :
    ∀ j < (h ++ [z]).length, (nx ((h ++ [z]).take j)).isSome = true := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.take_append_of_le_length hj.le]; exact hh j hj
  · rw [List.take_left' rfl, hn]; rfl

/-- **Path sums along a call sequence.** -/
theorem pathSum_of_follows {nx : List ℤ → Option Falcon.CallP} (w : ιA ⊕ Falcon.CallP → ℝ)
    (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hq : ∀ h q, (∀ j < h.length, (nx (h.take j)).isSome = true) → nx h = some q →
      h.length < N ∧ w (.inr q) ≤ B)
    {α : Type} {oa : OracleComp (FalconGame.spec aux Falcon.CallP) α} {h : List ℤ}
    (hf : Follows nx oa h) (hh : ∀ j < h.length, (nx (h.take j)).isSome = true)
    (hN : h.length ≤ N) : PathSum w oa (B * (N - h.length)) := by
  induction hf with
  | pure x h _ =>
    exact .pure x (mul_nonneg hB (sub_nonneg.2 (by exact_mod_cast hN)))
  | query_bind q k h hn _ ih =>
    obtain ⟨hlt, hw⟩ := hq h q hh hn
    refine PathSum.query_bind (spec := FalconGame.spec aux Falcon.CallP) (Sum.inr q) k
      fun (z : ℤ) => ?_
    have hz := hist_snoc hh hn z
    have hzN : (h ++ [z]).length ≤ N := by
      rw [List.length_append, List.length_singleton]; omega
    refine (ih z hz hzN).weaken ?_
    rw [List.length_append, List.length_singleton]; push_cast; linarith

/-- **Query predicates along a call sequence.** -/
theorem allQueriesSatisfy_of_follows {nx : List ℤ → Option Falcon.CallP}
    (G : ιA ⊕ Falcon.CallP → Prop)
    (hq : ∀ h q, (∀ j < h.length, (nx (h.take j)).isSome = true) → nx h = some q → G (.inr q))
    {α : Type} {oa : OracleComp (FalconGame.spec aux Falcon.CallP) α} {h : List ℤ}
    (hf : Follows nx oa h) (hh : ∀ j < h.length, (nx (h.take j)).isSome = true) :
    AllQueriesSatisfy oa G := by
  induction hf with
  | pure x h _ => exact allQueriesSatisfy_pure x G
  | query_bind q k h hn _ ih =>
    exact (allQueriesSatisfy_query_bind_iff (spec := FalconGame.spec aux Falcon.CallP) (.inr q)
      k G).2 ⟨hq h q hh hn, fun z => ih z (hist_snoc hh hn z)⟩

end FalconPrecision.Q64
