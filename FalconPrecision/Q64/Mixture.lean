/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.RenyiPath

/-! # Mixture convexity of the Rényi MGF

`renyiMGF_le_of_mix`: for `a > 1`, `b ≤ 1` and a subprobability `Q` on a countable space, a
measure `G` with `G{x} = p x + b·Q{x}` has `M_a(G‖Q) ≤ (1 − b)^(1−a)·Σₓ p(x)^a Q{x}^(1−a) + b`
(convexity of `t ↦ tᵃ`, pointwise; `M_a(Q‖Q) ≤ 1`). `renyiMGF_bind_elim_le`: the form for a
computation that runs `oa : m (Option α)` and answers by `ob` when `oa` returns `none`, against
`ob`, with `b = P{none}` and `p x = P{some x}` (`P` the law of `oa`). -/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace FalconPrecision.Q64

/-- Convexity of `t ↦ tᵃ` at weights `1 − b`, `b`: `(x + b·q)ᵃ ≤ (1 − b)^(1−a)·xᵃ + b·qᵃ`. -/
theorem rpow_add_mul_le {a : ℝ} (ha : 1 < a) (x q : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≤ 1) :
    (x + b * q) ^ a ≤ (1 - b) ^ (1 - a) * x ^ a + b * q ^ a := by
  rcases hb.lt_or_eq with hb1 | rfl
  · have hs0 : 1 - b ≠ 0 := (tsub_pos_of_lt hb1).ne'
    have hsT : 1 - b ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have h := ENNReal.rpow_arith_mean_le_arith_mean2_rpow (1 - b) b (x / (1 - b)) q
      (tsub_add_cancel_of_le hb) ha.le
    rw [ENNReal.mul_div_cancel hs0 hsT] at h
    refine h.trans_eq ?_
    rw [ENNReal.div_rpow_of_nonneg _ _ (by linarith), ENNReal.rpow_sub _ _ hs0 hsT,
      ENNReal.rpow_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < a)]
    · rw [tsub_self, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hx) (by linarith)).ne',
        top_add]
      exact le_top

/-- **Mixture convexity.** `G{x} = p x + b·Q{x}` with `b ≤ 1`, `Q(univ) ≤ 1`:
`M_a(G‖Q) ≤ (1 − b)^(1−a)·Σₓ p(x)^a Q{x}^(1−a) + b`. -/
theorem renyiMGF_le_of_mix {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a) (G Q : Measure α) [IsFiniteMeasure G]
    [IsFiniteMeasure Q] (p : α → ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≤ 1) (hQ : Q Set.univ ≤ 1)
    (hG : ∀ x, G {x} = p x + b * Q {x}) :
    renyiMGF a G Q ≤ (1 - b) ^ (1 - a) * ∑' x, p x ^ a * Q {x} ^ (1 - a) + b := by
  have hQQ := RenyiPath.renyiMGF_self_le ha Q hQ
  rw [RenyiHybrid.renyiMGF_eq_tsum ha] at hQQ ⊢
  calc ∑' x, G {x} ^ a * Q {x} ^ (1 - a)
      ≤ ∑' x, ((1 - b) ^ (1 - a) * (p x ^ a * Q {x} ^ (1 - a)) +
          b * (Q {x} ^ a * Q {x} ^ (1 - a))) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        calc G {x} ^ a * Q {x} ^ (1 - a)
            ≤ ((1 - b) ^ (1 - a) * p x ^ a + b * Q {x} ^ a) * Q {x} ^ (1 - a) := by
              rw [hG]; gcongr; exact rpow_add_mul_le ha _ _ hb
          _ = _ := by ring
    _ = (1 - b) ^ (1 - a) * ∑' x, p x ^ a * Q {x} ^ (1 - a) +
          b * ∑' x, Q {x} ^ a * Q {x} ^ (1 - a) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left hQQ zero_le).trans_eq (mul_one b))

variable {m : Type → Type*} [Monad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]

/-- **Mixture convexity on computations.** Run `oa`; on `none` answer by `ob`. Against `ob`, with
`P` the law of `oa` (`Option α` discrete): `M_a ≤ (1 − P{none})^(1−a)·Σₓ P{some x}^a·Q{x}^(1−a) +
P{none}`, `Q` the law of `ob`. -/
theorem renyiMGF_bind_elim_le {α : Type} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {a : ℝ} (ha : 1 < a) (oa : m (Option α)) (ob : m α) :
    renyiMGF a 𝒟[oa >>= fun r => r.elim ob pure] 𝒟[ob] ≤
      (1 - @evalDist m _ (Option α) ⊤ oa {none}) ^ (1 - a) *
          ∑' x, @evalDist m _ (Option α) ⊤ oa {some x} ^ a * 𝒟[ob] {x} ^ (1 - a) +
        @evalDist m _ (Option α) ⊤ oa {none} := by
  let : MeasurableSpace (Option α) := ⊤
  have : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩
  refine renyiMGF_le_of_mix ha _ _ _
    ((measure_mono (Set.subset_univ _)).trans (evalDist_apply_univ_le_one oa))
    (evalDist_apply_univ_le_one ob) fun x => ?_
  rw [evalDist_bind_of_discrete, Measure.bind_apply (measurableSet_singleton x)
      Measurable.of_discrete.aemeasurable, lintegral_countable', tsum_option _ ENNReal.summable,
    tsum_eq_single x fun y hy => by
      rw [Option.elim_some, evalDist_pure, Measure.dirac_apply' _ (measurableSet_singleton x),
        Set.indicator_of_notMem (by simpa using hy), zero_mul]]
  rw [Option.elim_none, Option.elim_some, evalDist_pure,
    Measure.dirac_apply_of_mem (Set.mem_singleton x), one_mul, add_comm, mul_comm]

end FalconPrecision.Q64
