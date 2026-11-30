/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.TargetG

/-! # The assembly at `2⁶⁴` signing attempts

`q64AssemblyG`: `Q64AssemblyG` at every size and every `Nc`. For `λ″ ≥ 3` and a call embedding
meeting `CallEmbedSpecG`, the hops `H0G`, `H1G`, `H2aG`, `H2bG` give `Q64TargetG`: `exec64G_eq`;
`H0G` at `θ = T·2^−(λ″−2) + K·η₁`; `H1G` with `le_add_etvDist`; `lemma15` at `λ″ − 1` and at
`λ″`; `CallEmbedSpecG.exact` moves the call embedding's exact world to `runTP`
(`distEq_simulateQ`). `q64Assembly`: `Q64Assembly` (Falcon-1024, `Nc = 2048`); the Falcon-512
instance is `q64Assembly512` (`Q64.Tail512`).

Not proved here: the hops and `CallEmbedSpec` (premises; proved in `Q64.R0`, `Q64.Reductions`,
`Q64.Embed`). -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory FalconPrecision.RenyiPath FalconPrecision.Errors.HopB
  FalconPrecision.Errors.AbortExact FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

/-- **The assembly at every size**: `Q64AssemblyG` holds for every parameter and every `Nc`. -/
theorem q64AssemblyG {L : ℕ} {S : CheckParams} {SP : SampParams} (Nc : ℕ) (lam N₀ : ℕ)
    (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ) (check64 : Check64G L)
    (E : CallEmbedG L S SP check64) : Q64AssemblyG.{u} Nc lam N₀ cS η₁ Wtail check64 E := by
  rintro h3 hE ⟨h0, h1, h2a, h2b⟩ ιA aux _ _ m _ _ _ _ C hC δq K hK T hT implA implE implM implF
    sampI ub hW α _ _ _ oe hq s hs hwin
  rw [← exec64G_eq] at hwin
  have p0 := h0 aux C hC δq K hK implA sampI hW.hI ub hW.hub oe hq hs _
    (le_add_right (le_mul_of_one_le_left (by positivity) hT)) (by rwa [mul_add])
  have h1' := h1 aux C hC δq K hK implA implE implM implF sampI ub hW oe hq
  rw [mul_comm η₁] at h1'
  have p1 := (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1
    (p0.trans_le ((le_add_etvDist _ _ hs).trans (add_le_add le_rfl h1')))
  have e2 : ((lam - 1 : ℕ) : ℝ) = (lam : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e1 : (2 * ((lam - 1 : ℕ) : ℝ) - 1) = 2 * (lam : ℝ) - 3 := by rw [e2]; ring
  have p2 := lemma15 (lam - 1) (by omega) N₀ T hT
    𝒟[simulateQ (implGG E C δq Wtail boxY implA implF implM) oe]
    𝒟[simulateQ (implQG E C δq implA implM) oe]
    (by rw [e1]; exact h2a aux C hC δq K hK implA implE implM implF sampI ub hW oe hq) hs
    (by rw [e2, show -(((lam : ℝ) - 1) - 1) = -((lam : ℝ) - 2) by ring]; exact p1)
  rw [e2] at p2
  have p3 := lemma15 lam (by omega) N₀ T hT _ _
    (h2b aux C hC δq K hK implA implE implM implF sampI ub hW oe hq) hs p2
  unfold runTP embedP embedSG embed64G
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oe,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oe]
  erw [QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oe,
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) oe]
  refine p3.trans_le ((distEq_simulateQ _ _ (fun t => ?_) oe).le s)
  · rcases t with x | kc
    · refine congrArg _ ?_
      erw [simulateQ_spec_query]
      exact (hW.hAE x).symm
    · refine (hE.exact aux C hC.adm hC.rchk δq implE hW.hE kc.1 kc.2).trans (congrArg _ ?_)
      refine congrArg (simulateQ implE) (Eq.symm ?_)
      refine (congrArg (fun x => simulateQ _ (simulateQ _ x))
        (simulateQ_spec_query (embedSImplG L S SP C.x C.xn δq) (Sum.inr (kc.1.1, kc.2)))).trans ?_
      refine (congrArg (simulateQ _) (simulateQ_spec_query (embedImplP C.x C.xn S δq L)
        (Sum.inr (kc.1.1.1, kc.2)))).trans ?_
      exact simulateQ_spec_query (signImplP (signTP fun j => (δq j : ℝ)))
        (Sum.inr (kc.1.1.1.toGood, kc.2))

/-- **The assembly**: `Q64Assembly` holds for every parameter. -/
theorem q64Assembly (lam N₀ : ℕ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail : ℝ) (check64 : Check64)
    (E : CallEmbed64 check64) : Q64Assembly.{u} lam N₀ cS η₁ Wtail check64 E := by
  rw [q64Assembly_eq]
  exact q64AssemblyG 2048 lam N₀ cS η₁ Wtail check64 E.toG

end FalconPrecision.Q64
