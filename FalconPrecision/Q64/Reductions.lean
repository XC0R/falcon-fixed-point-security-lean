/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Stopped
public import FalconPrecision.Q64.Mixture
public import FalconPrecision.Q64.PerCall
public import FalconPrecision.Q64.OutOfRange
public import FalconPrecision.Q64.TargetG

/-! # `R1`, `R2a` and `R2b`

Each at every size (`r1G`, `r2aG` with `1.277 ≤ σlo`, `r2bG`, over every `Nc`, `σlo`, `σmax`) and
at Falcon-1024 (`r1`, `r2a`, `r2b`, the `G` forms at `2048`, `σlo1024`, `σmax1024`); the Falcon-512
instances are `r1_512`, `r2a512`, `r2b512` (`Q64.Tail512`). Below, the Falcon-1024 objects.

`etvDist_stopRun_elim_le`: running `oa` against running its stopped run and answering by `ob` when
the stop rule fires differs in total variation by at most the probability that it fires.
`r1`: `R1`, by `etvDist_simulateQ_le_path` with `wK64`: per signing attempt the executable attempt
under `sampI` is `E.sign` under `implF` (`CallEmbedSpec.exec`), within `P(stop) ≤ η₁` of G's
attempt (`HTail`; `P(stop) = 0` for out-of-range hashes, `sign_eq_pure_noneG`).
`r2b`: `R2b`, by `renyiMGF_simulateQ_le_path` twice: per SamplerZ call the σ hop at order
`2λ″ − 1 ≤ 1023` (`renyiMGF_scale_callP`), along an attempt the squared leaf errors sum to at most
`s1Att D` (`pathSum_of_follows` with `CallEmbedSpec.trace`, `calls`, `HLin`, `HCheck`); per
experiment at most `2⁶⁴` attempts; `HBudget`'s `h35` form.
`r2a`: `R2a`, by `renyiMGF_simulateQ_le_path`: per signing attempt mixture convexity
(`renyiMGF_bind_elim_le`) with `b = P(stop) ≤ η₁` (`HTail`) and the restricted MGF of the stopped
run at most `exp(c·W_tail)`, `c = (a − 1)·κ₂·σ̄max²` (`tsum_stopRun_le`; per call the centre hop
`renyiMGF_shift_callP`, stored leaves in `[σlo, σ̄max]` by `allQueriesSatisfy_of_follows` with
`HLin`, `HCheck`); out-of-range hashes and `W_tail < 0` give pure attempts (`W_tail < 0` and a call:
`P(stop) = 1`, against `HTail`); `HBudget`'s `h36` form. -/

@[expose] public section

open OracleSpec OracleComp MeasureTheory InformationTheory LatticeCrypto
  FalconPrecision.RenyiPath FalconPrecision.Errors.AbortTV FalconPrecision.Errors.HopB
  FalconPrecision.Exec
open scoped ENNReal

universe u

namespace FalconPrecision.Q64

variable {ιA : Type} {aux : OracleSpec.{0, 0} ιA}

section Stop

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m]

/-- One step of `etvDist_stopRun_elim_le`. -/
theorem etvDist_bind_elim_le {β α : Type} (mf : m β) (k : β → m α) (g : β → m (Option α))
    (ob : m α)
    (h : ∀ u, @Measure.etvDist α ⊤ (@evalDist m _ α ⊤ (k u))
      (@evalDist m _ α ⊤ (g u >>= fun r => r.elim ob pure)) ≤
        @evalDist m _ (Option α) ⊤ (g u) {none}) :
    @Measure.etvDist α ⊤ (@evalDist m _ α ⊤ (mf >>= k))
      (@evalDist m _ α ⊤ ((mf >>= g) >>= fun r => r.elim ob pure)) ≤
        @evalDist m _ (Option α) ⊤ (mf >>= g) {none} := by
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace (Option α) := ⊤
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    evalDist_bind_of_discrete, Measure.bind_apply MeasurableSpace.measurableSet_top
      Measurable.of_discrete.aemeasurable]
  exact Measure.etvDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable _ (ae_of_all _ h)

/-- **A stopped run with a fallback** is within the stopping probability of the run. -/
theorem etvDist_stopRun_elim_le {α : Type} (implF : QueryImpl (FalconGame.spec aux Falcon.CallP) m)
    (y : ℝ) (ob : m α) (oa : OracleComp (FalconGame.spec aux Falcon.CallP) α) (W : ℝ) :
    @Measure.etvDist α ⊤ (@evalDist m _ α ⊤ (simulateQ implF oa))
      (@evalDist m _ α ⊤ (simulateQ implF (stopRun W y oa) >>= fun r => r.elim ob pure)) ≤
        @evalDist m _ (Option α) ⊤ (simulateQ implF (stopRun W y oa)) {none} := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace (Option α) := ⊤
  have hstop : ∀ mx : m α, @Measure.etvDist α ⊤ 𝒟[mx]
      (@evalDist m _ α ⊤ ((pure none : m (Option α)) >>= fun r => r.elim ob pure)) ≤
        @evalDist m _ (Option α) ⊤ (pure none : m (Option α)) {none} := fun mx => by
    rw [pure_bind, Option.elim_none, evalDist_pure,
      Measure.dirac_apply_of_mem (Set.mem_singleton none)]
    exact Measure.etvDist_le_one _ _ (evalDist_apply_univ_le_one _) (evalDist_apply_univ_le_one _)
  induction oa using OracleComp.inductionOn generalizing W with
  | pure x =>
    rw [stopRun_pure, simulateQ_pure, simulateQ_pure, pure_bind, Option.elim_some,
      Measure.etvDist_self]
    exact zero_le
  | query_bind t k ih =>
    rcases t with x | q
    · rw [stopRun_inl, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
        simulateQ_spec_query]
      exact etvDist_bind_elim_le _ _ _ ob fun u => ih u W
    · rw [stopRun_inr]
      split_ifs with hq
      · rw [simulateQ_pure]; exact hstop _
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        refine etvDist_bind_elim_le _ _ _ ob fun u => ?_
        split_ifs
        · rw [simulateQ_pure]; exact hstop _
        · exact ih u _

end Stop

/-- `b ≤ η < 1` in the mixture bound: `(1 − b)^(1−a)·y + b ≤ (1 − η)^(1−a)·y + η`. -/
theorem rpow_one_sub_mul_add_le {a η y : ℝ} (ha : 1 < a) (hη0 : 0 ≤ η) (hη1 : η < 1) (hy : 0 ≤ y)
    {b : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal η) :
    (1 - b) ^ (1 - a) * ENNReal.ofReal y + b ≤ ENNReal.ofReal ((1 - η) ^ (1 - a) * y + η) := by
  have h1 : ENNReal.ofReal (1 - η) ≤ 1 - b := by
    rw [ENNReal.ofReal_sub _ hη0, ENNReal.ofReal_one]; exact tsub_le_tsub_left hb 1
  have h2 : (1 - b) ^ (1 - a) ≤ ENNReal.ofReal ((1 - η) ^ (1 - a)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by linarith), show 1 - a = -(a - 1) by ring,
      ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 (by linarith))
  rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by linarith) _) hy) hη0,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  exact add_le_add (mul_le_mul_of_nonneg_right h2 zero_le) hb

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- **`R1` at every size**, for every `Nc`. -/
theorem r1G (Nc : ℕ) (η₁ Wtail : ℝ) (E : CallEmbedG L S SP check64) : R1G.{u} Nc η₁ Wtail E := by
  intro hE hT ιA aux _ m _ _ _ _ C hC δq K hK implA implE implM implF sampI ub hW α _ _ _ oe hq
  refine ((etvDist_simulateQ_le_path _ _ (le_max_right η₁ 0) (wK64G L S SP C.x C.xn δq check64)
    (by rintro (x | kc) <;> simp [wK64G]) (fun t => ?_) hq).2).trans ?_
  · rcases t with x | kc
    · exact (@Measure.etvDist_self _ ⊤ _).trans_le bot_le
    · change @Measure.etvDist _ ⊤ (@evalDist m _ _ ⊤
          (signX C sampI (storeC C.x C.xn kc.1.raw S.σq) kc.1.raw kc.2))
        (@evalDist m _ _ ⊤ (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq kc.1 kc.2)) >>=
          fun r => r.elim (simulateQ implM (E.sign aux C δq kc.1 kc.2)) pure)) ≤ _
      rw [← hE.exec aux C hC.adm hC.rchk δq implF sampI hW.hsamp kc.1 kc.2]
      refine (etvDist_stopRun_elim_le implF boxY _ _ Wtail).trans ?_
      simp only [wK64G, Sum.elim_inr, mul_one]
      by_cases hc : ∀ i, |kc.2 i| < 12289
      · exact (hT aux C hC δq implF hW.hF kc.1 kc.2 hc).trans
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · rw [sign_eq_pure_noneG hE aux C hC.adm hC.rchk δq kc.1 kc.2 hc, stopRun_pure,
          simulateQ_pure, @evalDist_pure m _ _ _ _ ⊤,
          @Measure.dirac_apply' _ ⊤ _ _ trivial]
        simp
  · rcases le_total 0 η₁ with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_mul, ENNReal.ofReal_zero]
      exact zero_le

/-- **`R2b` at every size**, for every `Nc`, `σlo`, `σmax`. -/
theorem r2bG (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64) :
    R2bG.{u} Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D M B E Ln := by
  intro h3 h512 hE hL hC hBud ιA aux _ m _ _ _ _ C hC' δq K hK implA implE implM implF sampI ub
    hW α _ _ _ oe hq
  obtain ⟨-, -, hD0, hD1, h35⟩ := hBud
  have hl3 : (3 : ℝ) ≤ lam := by exact_mod_cast h3
  have hl512 : (lam : ℝ) ≤ 512 := by exact_mod_cast h512
  set a : ℝ := 2 * lam - 1 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  set cσ : ℝ := a * (a + 1) * ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) / 2 with hcσ
  have hcσ0 : 0 ≤ cσ :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (by norm_num)
  set X : ℝ := (10000 / 12778) ^ 2 * (1 / (1 - D) ^ 2 - 1) with hX
  have hS1 : s1AttG Nc D = X ^ 2 * Nc := by rw [s1AttG, hX]; ring
  have hS10 : 0 ≤ s1AttG Nc D := by rw [hS1]; positivity
  have hcnt : ∀ t, Countable ((specK64G L S SP C.x C.xn aux δq check64).Range t) := by
    rintro (x | kc)
    · exact inferInstanceAs (Countable (aux x))
    · exact inferInstanceAs (Countable (Sig (L + 1)))
  have hop := renyiMGF_simulateQ_le_path ha1 (implQG E C δq implA implM)
    (implQG E C δq implA implE)
    (mul_nonneg hcσ0 hS10) (wK64G L S SP C.x C.xn δq check64) (fun t => ?_) hq
  · refine hop.trans ?_
    have hK' : (K : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hK
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hK' (mul_nonneg hcσ0 hS10)))).trans ?_
    refine le_trans (le_of_eq ?_) (FalconGame.budget ha1 (by positivity)
      (E := a * (a + 1) * ((2 : ℝ) ^ 64 * s1AttG Nc D) * ((1 / 2 + 1 / 2 ^ 19) / (3 / 10) ^ 2) /
        (2 * (a - 1))) ?_)
    · have : a - 1 ≠ 0 := by linarith
      congr 2
      rw [hcσ]
      field_simp
    · convert h35 using 3 <;> rw [ha] <;> ring
  rcases t with x | kc
  · change @renyiMGF _ ⊤ a (@evalDist m _ _ ⊤ (implA x)) (@evalDist m _ _ ⊤ (implA x)) ≤ _
    let : MeasurableSpace (aux.Range x) := ⊤
    have : MeasurableSingletonClass (aux.Range x) := ⟨fun _ => trivial⟩
    simp only [wK64G, Sum.elim_inl, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact renyiMGF_self_le ha1 _ (evalDist_apply_univ_le_one (implA x))
  · change @renyiMGF _ ⊤ a (@evalDist m _ _ ⊤ (simulateQ implM (E.sign aux C δq kc.1 kc.2)))
      (@evalDist m _ _ ⊤ (simulateQ implE (E.sign aux C δq kc.1 kc.2))) ≤ _
    simp only [wK64G, Sum.elim_inr, mul_one]
    let : MeasurableSpace (Sig (L + 1)) := ⊤
    have : MeasurableSingletonClass (Sig (L + 1)) := ⟨fun _ => trivial⟩
    by_cases hc : ∀ i, |kc.2 i| < 12289
    · have hpath : PathSum
          (Sum.elim (fun _ => 0) fun q : Falcon.CallP => (1 / q.σbar ^ 2 - 1 / q.σ ^ 2) ^ 2)
          (E.sign aux C δq kc.1 kc.2) (s1AttG Nc D) := by
        refine (pathSum_of_follows (B := X ^ 2) _ Nc (sq_nonneg _) (fun h q hh hn => ?_)
          (hE.trace aux C δq kc.1 kc.2) (by simp) (by simp)).weaken (by simp [hS1])
        obtain ⟨hs, ht, -⟩ := (hL C hC' δq kc.1).2 kc.2 hc h q hh hn
        have hlt := hE.calls C δq kc.1 kc.2 h q hn
        have hD := (hC C hC' δq kc.1).2.1 h.length hlt
        rw [← hs, ← ht] at hD
        exact ⟨hlt, sq_inv_sub_le _ _ D hD0 hD1 q.hσ.1 q.hσbar hD⟩
      refine renyiMGF_simulateQ_le_path ha1 implM implE hcσ0 _ (fun t => ?_) hpath
      rcases t with x | q
      · exact FalconGame.aux_le ha1 implA implM implE hW.hAM hW.hAE _ _ x
      · rw [hW.hM, hW.hE]
        exact renyiMGF_scale_callP q ha1 (by rw [ha]; linarith)
    · rw [sign_eq_pure_noneG hE aux C hC'.adm hC'.rchk δq kc.1 kc.2 hc]
      simp only [simulateQ_pure, evalDist_pure]
      rw [renyiMGF_self, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hcσ0 hS10))

/-- **`R2a` at every size**, for every `Nc`, `σmax` and every `σlo ≥ 1.277` (`theorem2`'s
per-call centre hop, `renyiMGF_shift_le`). -/
theorem r2aG (Nc : ℕ) (σlo σmax : ℝ) (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞)
    (η₁ Wtail D M B : ℝ) (E : CallEmbedG L S SP check64) (Ln : Lin413G L S SP check64)
    (hσlo : 1277 / 1000 ≤ σlo) :
    R2aG.{u} Nc σlo σmax lam N₀ aS εS cS η₁ Wtail D M B E Ln := by
  intro h3 hE hL hT hC hBud ιA aux _ m _ _ _ _ C hC' δq K hK implA implE implM implF sampI ub
    hW α _ _ _ oe hq
  obtain ⟨-, ⟨hη0, hη1, h36⟩, -⟩ := hBud
  have hl3 : (3 : ℝ) ≤ lam := by exact_mod_cast h3
  set a : ℝ := 2 * lam - 3 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  have hκ : 0 ≤ κ₂ a σlo := by
    unfold κ₂
    exact add_nonneg (div_nonneg (by linarith) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
        (by linarith))
  set c : ℝ := (a - 1) * κ₂ a σlo * σmax ^ 2 with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by linarith) hκ) (sq_nonneg _)
  have e : c * Wtail = (a - 1) * κ₂ a σlo * (Wtail * σmax ^ 2) := by rw [hc]; ring
  rw [← e] at h36
  set X : ℝ := (1 - η₁) ^ (1 - a) * Real.exp (c * Wtail) + η₁
  have hX0 : 0 < X := add_pos_of_pos_of_nonneg
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)) hη0
  have hcnt : ∀ t, Countable ((specK64G L S SP C.x C.xn aux δq check64).Range t) := by
    rintro (x | kc)
    · exact inferInstanceAs (Countable (aux x))
    · exact inferInstanceAs (Countable (Sig (L + 1)))
  have hop := renyiMGF_simulateQ_le_path ha1 (implGG E C δq Wtail boxY implA implF implM)
    (implQG E C δq implA implM) (le_max_left 0 (Real.log X)) (wK64G L S SP C.x C.xn δq check64)
    (fun t => ?_) hq
  · refine hop.trans ?_
    have hK' : (K : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hK
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hK' (le_max_left 0 (Real.log X))))).trans ?_
    refine le_trans (le_of_eq ?_) (FalconGame.budget ha1 (by positivity)
      (E := max 0 (Real.log X) * 2 ^ 64 / (a - 1)) ?_)
    · have : a - 1 ≠ 0 := by linarith
      congr 2
      field_simp
    · have hR : 1 ≤ 1 + 1 / (4 * (N₀ : ℝ)) := le_add_of_nonneg_right (by positivity)
      rw [← Real.exp_log (pow_pos (by linarith) N₀ : 0 < (1 + 1 / (4 * (N₀ : ℝ))) ^ N₀)]
      refine Real.exp_le_exp.2 ((div_le_iff₀ (by linarith)).2 ?_)
      have hL0 : 0 ≤ Real.log ((1 + 1 / (4 * (N₀ : ℝ))) ^ N₀) * (a - 1) :=
        mul_nonneg (Real.log_nonneg (one_le_pow₀ hR)) (by linarith)
      rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
      exact max_le hL0 (by linarith)
  rcases t with x | kc
  · change @renyiMGF _ ⊤ a (@evalDist m _ _ ⊤ (implA x)) (@evalDist m _ _ ⊤ (implA x)) ≤ _
    let : MeasurableSpace (aux.Range x) := ⊤
    have : MeasurableSingletonClass (aux.Range x) := ⟨fun _ => trivial⟩
    simp only [wK64G, Sum.elim_inl, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact renyiMGF_self_le ha1 _ (evalDist_apply_univ_le_one (implA x))
  change @renyiMGF _ ⊤ a (@evalDist m _ _ ⊤
      (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq kc.1 kc.2)) >>=
        fun r => r.elim (simulateQ implM (E.sign aux C δq kc.1 kc.2)) pure))
    (@evalDist m _ _ ⊤ (simulateQ implM (E.sign aux C δq kc.1 kc.2))) ≤ _
  simp only [wK64G, Sum.elim_inr, mul_one]
  let : MeasurableSpace (Sig (L + 1)) := ⊤
  have : MeasurableSingletonClass (Sig (L + 1)) := ⟨fun _ => trivial⟩
  by_cases hp : ∃ x, E.sign aux C δq kc.1 kc.2 = pure x
  · obtain ⟨x, hx⟩ := hp
    rw [hx, stopRun_pure]
    simp only [simulateQ_pure, pure_bind, Option.elim_some, evalDist_pure]
    rw [renyiMGF_self, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (le_max_left _ _))
  have hcr : ∀ i, |kc.2 i| < 12289 := by
    by_contra hcr
    exact hp ⟨none, sign_eq_pure_noneG hE aux C hC'.adm hC'.rchk δq kc.1 kc.2 hcr⟩
  have hb := hT aux C hC' δq implF hW.hF kc.1 kc.2 hcr
  have hW0 : 0 ≤ Wtail := by
    by_contra hW0
    refine hp ?_
    have htr := hE.trace aux C δq kc.1 kc.2
    generalize hs : E.sign aux C δq kc.1 kc.2 = oa at htr
    cases htr with
    | pure x _ _ => exact ⟨x, rfl⟩
    | query_bind q k _ _ _ =>
      have hq0 : Wtail < stopW (ιA := ιA) (.inr q) :=
        lt_of_lt_of_le (not_le.1 hW0) (by simp only [stopW, Sum.elim_inr]; positivity)
      rw [hs] at hb
      erw [stopRun_inr] at hb
      simp only [hq0, ↓reduceIte] at hb
      rw [simulateQ_pure, @evalDist_pure m _ _ _ _ ⊤,
        @Measure.dirac_apply' _ ⊤ _ _ trivial] at hb
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal η₁ := by simpa using hb
      linarith [ENNReal.one_le_ofReal.1 h1]
  have hG : AllQueriesSatisfy (E.sign aux C δq kc.1 kc.2)
      (Sum.elim (fun _ => False) fun q : Falcon.CallP => σlo ≤ q.σbar ∧ q.σbar ≤ σmax) :=
    allQueriesSatisfy_of_follows _ (fun h q hh hn => by
      obtain ⟨hs, -, -⟩ := (hL C hC' δq kc.1).2 kc.2 hcr h q hh hn
      rw [Sum.elim_inr, hs]
      exact (hC C hC' δq kc.1).1 h.length (hE.calls C δq kc.1 kc.2 h q hn))
      (hE.trace aux C δq kc.1 kc.2) (by simp)
  have hs := tsum_stopRun_le ha1 implF implM hc0 _ (fun t ht => by
    rcases t with x | q
    · exact False.elim ht
    · rw [hW.hF, hW.hM, hc]
      exact renyiMGF_shift_callP hσlo ha1 q ht) boxY _ hG hW0
  refine (renyiMGF_bind_elim_le ha1 _ _).trans ?_
  calc _ ≤ (1 - @evalDist m _ (Option (Sig (L + 1))) ⊤
          (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq kc.1 kc.2))) {none}) ^ (1 - a) *
          ENNReal.ofReal (Real.exp (c * Wtail)) +
        @evalDist m _ (Option (Sig (L + 1))) ⊤
          (simulateQ implF (stopRun Wtail boxY (E.sign aux C δq kc.1 kc.2))) {none} :=
        add_le_add (mul_le_mul_of_nonneg_left hs zero_le) le_rfl
    _ ≤ ENNReal.ofReal X := rpow_one_sub_mul_add_le ha1 hη0 hη1 (Real.exp_pos _).le hb
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((Real.exp_log hX0).symm.le.trans (Real.exp_le_exp.2 (le_max_right _ _)))

end Size

variable {check64 : Check64}

/-- **`R1`.** -/
theorem r1 (η₁ Wtail : ℝ) (E : CallEmbed64 check64) : R1.{u} η₁ Wtail E := by
  rw [r1_eq]
  exact r1G 2048 η₁ Wtail E.toG

/-- **`R2b`.** -/
theorem r2b (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed64 check64) (L : Lin413 check64) :
    R2b.{u} lam N₀ aS εS cS η₁ Wtail D M B E L := by
  rw [r2b_eq]
  exact r2bG 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D M B E.toG L.toG

/-- **`R2a`.** -/
theorem r2a (lam N₀ : ℕ) (aS εS : BaseBits → ℝ) (cS : BaseBits → ℝ≥0∞) (η₁ Wtail D M B : ℝ)
    (E : CallEmbed64 check64) (L : Lin413 check64) :
    R2a.{u} lam N₀ aS εS cS η₁ Wtail D M B E L := by
  rw [r2a_eq]
  exact r2aG 2048 σlo1024 σmax1024 lam N₀ aS εS cS η₁ Wtail D M B E.toG L.toG
    (by norm_num [σlo1024])

end FalconPrecision.Q64
