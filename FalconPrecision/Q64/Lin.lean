/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Runs

/-! # Lemma 4.13 for the call embedding

Leaf vectors are functions `ℕ → ℂ` (call `i` at index `i`). `mergeP` is the exact `mergefft` of a
pair; a split undoes it (`splitE_mergeP`) and it undoes a split (`mergeP_splitE`). `mergeL_fftZ`,
`splitE_fftZ`: the exact FFT of the answers merges and splits as the answers; `outs_opsE_run`: the
outputs of an exact run are the FFTs of its answers, on every tree.

Tree maps on a `GTree ℂ`: the backward map `GTree.bwd` (`P_T`: leaf `(δ0, δ1)`, node `T1`'s calls
`P_{T1}(split δ1)` then `T0`'s `P_{T0}(split(δ0 + δ1·ℓ))`) and the forward map `GTree.fwd` (`Φ_T`),
both ℂ-linear, with `P_T ∘ Φ_T = id` on the calls and `Φ_T ∘ P_T = id` (`GTree.bwd_fwd`,
`GTree.fwd_bwd`). `GTree.backward_id`: the answers minus the leaf inputs of an exact run are `P_T`
of the FFT of the answers minus the inputs. `GTree.kmap U T = P_U ∘ Φ_T − I`: its block form at a
node (`GTree.kmap_node_lt`, `GTree.kmap_node_ge`) and its columns on `T0`'s rows
(`GTree.kmap_node_ge_single_ge`, `GTree.kmap_node_ge_single_lt`), strict triangularity
(`GTree.kmap_tri`), the expansion `(K u)ᵢ = Σ_{j<i} uⱼ(K eⱼ)ᵢ` (`GTree.kmap_eq_sum`), and
`GTree.leafIns_sub`: on two trees with the same inputs and answers, the leaf inputs differ by `K`
applied to the answers minus the leaf inputs on `T`. `CTree.leafIns_real`: the exact run on a real
stored tree at real inputs has real leaf inputs.

For a `Key64`: `Kmat` (`Re K` in `HLin`'s indexing, `K` for the true tree and the stored tree read
exactly; H's Def 4.12 `L̃⁻¹L − I`), `ctil` (the leaf centres of the exact run on the stored tree
at the exact target), `linE` (with `σs`, `σt`), and `hlin : HLin (embedE check64) (linE check64)`
for every `check64`. `trueTree_toKeyBP`, `gram00_toKeyBP`: the true tree and `(B·B⋆)₀₀` of a
`Key64` are those of its raw key.

At every size `2^(L+1)`: `trueTree_toKeyBPG`, `gram00_toKeyBPG`, `KmatG`, `ctilG`, `linEG`, `hlinG`;
`linE` is `linEG` at `L = 9` (`linE_toG`) and `hlin` follows from `hlinG`. Falcon-512: `hlin512`
(`Q64.Check64Sound512`). -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFSamp FalconPrecision.Errors.FFTRec
  FalconPrecision.Errors.FFTReal FalconPrecision.Errors.Fixed FalconPrecision.Errors.AbortExact
  FalconPrecision.Exec ComplexConjugate

namespace FalconPrecision.Exec

/-! ## Split and merge -/

/-- `mergefft` of a pair, exact: `(a, b) ↦ (a ± ζ·b)`. -/
noncomputable def mergeP {L : ℕ} (d : (Out L → ℂ) × (Out L → ℂ)) : Out (L + 1) → ℂ :=
  mergeL d.1 fun o => zeta L o * d.2 o

/-- A merge undoes a split (`mergeL_splitE` for `mergeP`). -/
theorem mergeP_splitE {L : ℕ} (t : Out (L + 1) → ℂ) : mergeP (splitE t) = t := mergeL_splitE t

/-- A split undoes a merge. -/
theorem splitE_mergeP {L : ℕ} (d : (Out L → ℂ) × (Out L → ℂ)) : splitE (mergeP d) = d := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · change (d.1 o + zeta L o * d.2 o + (d.1 o - zeta L o * d.2 o)) / 2 = d.1 o
    ring
  · change conj (zeta L o) / 2 * (d.1 o + zeta L o * d.2 o - (d.1 o - zeta L o * d.2 o)) = d.2 o
    linear_combination d.2 o * zeta_mul_conj L o

theorem mergeP_add {L : ℕ} (d e : (Out L → ℂ) × (Out L → ℂ)) :
    mergeP (d + e) = mergeP d + mergeP e := by
  funext x
  obtain ⟨o, b⟩ := x
  cases b
  · change d.1 o + e.1 o + zeta L o * (d.2 o + e.2 o) =
      d.1 o + zeta L o * d.2 o + (e.1 o + zeta L o * e.2 o)
    ring
  · change d.1 o + e.1 o - zeta L o * (d.2 o + e.2 o) =
      d.1 o - zeta L o * d.2 o + (e.1 o - zeta L o * e.2 o)
    ring

theorem mergeP_smul {L : ℕ} (a : ℂ) (d : (Out L → ℂ) × (Out L → ℂ)) :
    mergeP (a • d) = a • mergeP d := by
  funext x
  obtain ⟨o, b⟩ := x
  cases b
  · change a * d.1 o + zeta L o * (a * d.2 o) = a * (d.1 o + zeta L o * d.2 o)
    ring
  · change a * d.1 o - zeta L o * (a * d.2 o) = a * (d.1 o - zeta L o * d.2 o)
    ring

theorem mergeP_zero {L : ℕ} : mergeP (0 : (Out L → ℂ) × (Out L → ℂ)) = 0 := by
  have h := mergeP_smul (0 : ℂ) (0 : (Out L → ℂ) × (Out L → ℂ))
  rwa [zero_smul, zero_smul] at h

/-- `splitE_add` as one equation of pairs. -/
theorem splitE_add_prod {L : ℕ} (s t : Out (L + 1) → ℂ) :
    splitE (s + t) = splitE s + splitE t :=
  Prod.ext (splitE_add s t).1 (splitE_add s t).2

theorem splitE_smul {L : ℕ} (a : ℂ) (t : Out (L + 1) → ℂ) : splitE (a • t) = a • splitE t := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · change (a * t (o, false) + a * t (o, true)) / 2 = a * ((t (o, false) + t (o, true)) / 2)
    ring
  · change conj (zeta L o) / 2 * (a * t (o, false) - a * t (o, true)) =
      a * (conj (zeta L o) / 2 * (t (o, false) - t (o, true)))
    ring

theorem splitE_zero {L : ℕ} : splitE (0 : Out (L + 1) → ℂ) = 0 := by
  have h := splitE_smul (0 : ℂ) (0 : Out (L + 1) → ℂ)
  rwa [zero_smul, zero_smul] at h

/-- The exact FFT of the answers merges as the answers. -/
theorem mergeL_fftZ {L : ℕ} (z : Fin (2 ^ (L + 1)) → ℤ) :
    (mergeL (fftZ (evensZ z)) fun o => zeta L o * fftZ (oddsZ z) o) = fftZ z := by
  have h := mergeL_ilv (evensZ z) (oddsZ z)
  rw [ilv_evensZ_oddsZ] at h
  exact h

theorem splitE_fftZ {L : ℕ} (z : Fin (2 ^ (L + 1)) → ℤ) :
    splitE (fftZ z) = (fftZ (evensZ z), fftZ (oddsZ z)) := by
  rw [← mergeL_fftZ z]
  exact splitE_mergeP (fftZ (evensZ z), fftZ (oddsZ z))

theorem splitE_fftZ_sub {L : ℕ} (z : Fin (2 ^ (L + 1)) → ℤ) (t : Out (L + 1) → ℂ) :
    splitE (fftZ z - t) = (fftZ (evensZ z) - (splitE t).1, fftZ (oddsZ z) - (splitE t).2) := by
  have e := splitE_fftZ z
  refine Prod.ext ?_ ?_
  · rw [← (splitE_sub _ _).1, e]
  · rw [← (splitE_sub _ _).2, e]

/-- **The outputs of an exact run** are the FFTs of its answers, on every tree and inputs. -/
theorem outs_opsE_run {L : ℕ} (T : GTree ℂ L) : ∀ (t0 t1 : Out L → ℂ) (z0 z1 : Fin (2 ^ L) → ℤ),
    (opsE.run T t0 t1 z0 z1).outs opsE = (fftZ z0, fftZ z1) := by
  induction T with
  | leaf σ =>
    intro _ _ z0 z1
    exact Prod.ext (funext (opsE_fft 0 z0)) (funext (opsE_fft 0 z1))
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro t0 t1 z0 z1
    refine Prod.ext ?_ ?_
    · change opsE.merge L ((opsE.run T0 _ _ (evensZ z0) (oddsZ z0)).outs opsE).1
        ((opsE.run T0 _ _ (evensZ z0) (oddsZ z0)).outs opsE).2 = fftZ z0
      rw [ih0, opsE_merge]
      exact mergeL_fftZ z0
    · change opsE.merge L ((opsE.run T1 _ _ (evensZ z1) (oddsZ z1)).outs opsE).1
        ((opsE.run T1 _ _ (evensZ z1) (oddsZ z1)).outs opsE).2 = fftZ z1
      rw [ih1, opsE_merge]
      exact mergeL_fftZ z1

/-! ## The tree maps -/

/-- **The backward tree map** `P_T` (pairs of node inputs to leaf vectors; H's `𝓛`): at a leaf
`(δ0, δ1)`, at a node `T1`'s calls `P_{T1}(split δ1)`, then `T0`'s `P_{T0}(split(δ0 + δ1·ℓ))`. -/
noncomputable def GTree.bwd : {L : ℕ} → GTree ℂ L → (Out L → ℂ) × (Out L → ℂ) → ℕ → ℂ
  | _, .leaf _, δ, i => if i = 0 then δ.1 () else δ.2 ()
  | _, @GTree.node _ L ℓ T0 T1, δ, i =>
    if i < 2 ^ (L + 1) then T1.bwd (splitE δ.2) i
    else T0.bwd (splitE fun o => δ.1 o + δ.2 o * ℓ o) (i - 2 ^ (L + 1))

/-- **The forward tree map** `Φ_T` (leaf vectors to pairs; the inverse of `P_T`): at a leaf
`(u₀, u₁)`, at a node `(merge Φ_{T0}(u₀) − merge Φ_{T1}(u₁)·ℓ, merge Φ_{T1}(u₁))` with `u₁` the
first `2^(L+1)` entries and `u₀` the next. -/
noncomputable def GTree.fwd : {L : ℕ} → GTree ℂ L → (ℕ → ℂ) → (Out L → ℂ) × (Out L → ℂ)
  | _, .leaf _, u => (fun _ => u 0, fun _ => u 1)
  | _, @GTree.node _ L ℓ T0 T1, u =>
    (fun o => mergeP (T0.fwd fun i => u (i + 2 ^ (L + 1))) o - mergeP (T1.fwd u) o * ℓ o,
      mergeP (T1.fwd u))

/-- `eⱼ` read past `N` calls is `e_{j−N}` for `N ≤ j`. -/
theorem single_shift_ge {N j : ℕ} (hj : N ≤ j) :
    (fun k => (Pi.single j (1 : ℂ) : ℕ → ℂ) (k + N)) = Pi.single (j - N) 1 := by
  funext k
  simp only [Pi.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `eⱼ` read past `N` calls is `0` for `j < N`. -/
theorem single_shift_lt {N j : ℕ} (hj : j < N) :
    (fun k => (Pi.single j (1 : ℂ) : ℕ → ℂ) (k + N)) = 0 :=
  funext fun _ => Pi.single_eq_of_ne (by omega) 1

namespace GTree

theorem fwd_congr {L : ℕ} (T : GTree ℂ L) :
    ∀ (u v : ℕ → ℂ), (∀ i < 2 ^ (L + 1), u i = v i) → T.fwd u = T.fwd v := by
  induction T with
  | leaf σ =>
    intro u v h
    simp only [fwd, h 0 (by norm_num), h 1 (by norm_num)]
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro u v h
    have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    simp only [fwd]
    rw [ih1 u v fun i hi => h i (by omega),
      ih0 (fun i => u (i + 2 ^ (L + 1))) (fun i => v (i + 2 ^ (L + 1))) fun i hi =>
        h _ (by omega)]

/-- `Φ_T` reads `u` only on the calls: `Φ_T(u) = Φ_T(Σ_{j<2^(L+1)} uⱼ·eⱼ)`. -/
theorem fwd_eq_sum {L : ℕ} (T : GTree ℂ L) (u : ℕ → ℂ) :
    T.fwd u = T.fwd (∑ j ∈ Finset.range (2 ^ (L + 1)), u j • Pi.single j 1) := by
  refine T.fwd_congr _ _ fun k hk => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]

theorem fwd_add {L : ℕ} (T : GTree ℂ L) : ∀ (u v : ℕ → ℂ), T.fwd (u + v) = T.fwd u + T.fwd v := by
  induction T with
  | leaf σ => intro u v; rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro u v
    have h0 : T0.fwd (fun i => (u + v) (i + 2 ^ (L + 1))) =
        T0.fwd (fun i => u (i + 2 ^ (L + 1))) + T0.fwd (fun i => v (i + 2 ^ (L + 1))) :=
      ih0 _ _
    refine Prod.ext (funext fun o => ?_) ?_
    · change mergeP (T0.fwd fun i => (u + v) (i + 2 ^ (L + 1))) o -
          mergeP (T1.fwd (u + v)) o * ℓ o =
        mergeP (T0.fwd fun i => u (i + 2 ^ (L + 1))) o - mergeP (T1.fwd u) o * ℓ o +
          (mergeP (T0.fwd fun i => v (i + 2 ^ (L + 1))) o - mergeP (T1.fwd v) o * ℓ o)
      rw [h0, ih1, mergeP_add, mergeP_add]
      simp only [Pi.add_apply]
      ring
    · change mergeP (T1.fwd (u + v)) = mergeP (T1.fwd u) + mergeP (T1.fwd v)
      rw [ih1, mergeP_add]

theorem fwd_smul {L : ℕ} (T : GTree ℂ L) : ∀ (a : ℂ) (u : ℕ → ℂ), T.fwd (a • u) = a • T.fwd u := by
  induction T with
  | leaf σ => intro a u; rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro a u
    have h0 : T0.fwd (fun i => (a • u) (i + 2 ^ (L + 1))) =
        a • T0.fwd (fun i => u (i + 2 ^ (L + 1))) :=
      ih0 a _
    refine Prod.ext (funext fun o => ?_) ?_
    · change mergeP (T0.fwd fun i => (a • u) (i + 2 ^ (L + 1))) o -
          mergeP (T1.fwd (a • u)) o * ℓ o =
        a * (mergeP (T0.fwd fun i => u (i + 2 ^ (L + 1))) o - mergeP (T1.fwd u) o * ℓ o)
      rw [h0, ih1, mergeP_smul, mergeP_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · change mergeP (T1.fwd (a • u)) = a • mergeP (T1.fwd u)
      rw [ih1, mergeP_smul]

theorem fwd_zero {L : ℕ} (T : GTree ℂ L) : T.fwd 0 = 0 := by
  have h := T.fwd_smul 0 0
  rwa [zero_smul, zero_smul] at h

theorem bwd_add {L : ℕ} (T : GTree ℂ L) :
    ∀ (δ ε : (Out L → ℂ) × (Out L → ℂ)) (i : ℕ), T.bwd (δ + ε) i = T.bwd δ i + T.bwd ε i := by
  induction T with
  | leaf σ =>
    intro δ ε i
    simp only [bwd]
    split_ifs <;> rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro δ ε i
    have e : (fun o => (δ + ε).1 o + (δ + ε).2 o * ℓ o) =
        (fun o => δ.1 o + δ.2 o * ℓ o) + fun o => ε.1 o + ε.2 o * ℓ o := by
      funext o
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    simp only [bwd]
    split_ifs
    · rw [Prod.snd_add, splitE_add_prod, ih1]
    · rw [e, splitE_add_prod, ih0]

theorem bwd_smul {L : ℕ} (T : GTree ℂ L) :
    ∀ (a : ℂ) (δ : (Out L → ℂ) × (Out L → ℂ)) (i : ℕ), T.bwd (a • δ) i = a * T.bwd δ i := by
  induction T with
  | leaf σ =>
    intro a δ i
    simp only [bwd]
    split_ifs <;> rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro a δ i
    have e : (fun o => (a • δ).1 o + (a • δ).2 o * ℓ o) = a • fun o => δ.1 o + δ.2 o * ℓ o := by
      funext o
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [bwd]
    split_ifs
    · rw [Prod.smul_snd, splitE_smul, ih1]
    · rw [e, splitE_smul, ih0]

theorem bwd_zero {L : ℕ} (T : GTree ℂ L) (i : ℕ) : T.bwd 0 i = 0 := by
  have h := T.bwd_smul 0 0 i
  rwa [zero_smul, zero_mul] at h

/-- `P_T ∘ Φ_T` is the identity on the calls. -/
theorem bwd_fwd {L : ℕ} (T : GTree ℂ L) :
    ∀ (u : ℕ → ℂ) (i : ℕ), i < 2 ^ (L + 1) → T.bwd (T.fwd u) i = u i := by
  induction T with
  | leaf σ =>
    intro u i hi
    have hi2 : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro u i hi
    have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    simp only [bwd, fwd, splitE_mergeP, sub_add_cancel]
    split_ifs with h
    · exact ih1 u i h
    · exact (ih0 _ _ (by omega)).trans (congrArg u (Nat.sub_add_cancel (not_lt.1 h)))

/-- `Φ_T ∘ P_T` is the identity. -/
theorem fwd_bwd {L : ℕ} (T : GTree ℂ L) :
    ∀ (δ : (Out L → ℂ) × (Out L → ℂ)), T.fwd (T.bwd δ) = δ := by
  induction T with
  | leaf σ => intro δ; rfl
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro δ
    have h1 : T1.fwd ((GTree.node ℓ T0 T1).bwd δ) = splitE δ.2 :=
      (T1.fwd_congr _ (T1.bwd (splitE δ.2)) fun i hi => by
        simp only [bwd, ite_eq_left hi]).trans (ih1 _)
    have h0 : (fun i => (GTree.node ℓ T0 T1).bwd δ (i + 2 ^ (L + 1))) =
        T0.bwd (splitE fun o => δ.1 o + δ.2 o * ℓ o) := by
      funext i
      simp only [bwd, ite_eq_right (Nat.not_lt.2 (Nat.le_add_left _ i)), Nat.add_sub_cancel]
    simp only [fwd]
    rw [h0, h1, ih0, mergeP_splitE, mergeP_splitE]
    exact Prod.ext (funext fun o => add_sub_cancel_right (δ.1 o) (δ.2 o * ℓ o)) rfl

/-- **The backward identity**: the answers minus the leaf inputs of an exact run are `P_T` of the
FFT of the answers minus the inputs. -/
theorem backward_id {L : ℕ} (T : GTree ℂ L) :
    ∀ (t0 t1 : Out L → ℂ) (z0 z1 : Fin (2 ^ L) → ℤ) (i : ℕ), i < 2 ^ (L + 1) →
      ((tapeOf L z0 z1).getD i 0 : ℂ) - (opsE.run T t0 t1 z0 z1).leafIns.getD i 0 =
        T.bwd (fftZ z0 - t0, fftZ z1 - t1) i := by
  induction T with
  | leaf σ =>
    intro t0 t1 z0 z1 i hi
    have hi2 : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact congrArg (· - t0 ()) (opsE_fft 0 z0 ())
    · exact congrArg (· - t1 ()) (opsE_fft 0 z1 ())
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro t0 t1 z0 z1 i hi
    have hA := tapeOf_length L (evensZ z1) (oddsZ z1)
    have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    have ht : tapeOf (L + 1) z0 z1 =
        tapeOf L (evensZ z1) (oddsZ z1) ++ tapeOf L (evensZ z0) (oddsZ z0) := rfl
    by_cases h : i < 2 ^ (L + 1)
    · have hl : i < (tapeOf L (evensZ z1) (oddsZ z1)).length := by rw [hA]; exact h
      have hw : (tapeOf (L + 1) z0 z1).getD i 0 = (tapeOf L (evensZ z1) (oddsZ z1)).getD i 0 := by
        simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
      rw [hw, VOps.leafIns_run_lt opsE h, opsE_split, ih1 _ _ _ _ i h]
      simp only [bwd, ite_eq_left h, splitE_fftZ_sub]
    · have hge : 2 ^ (L + 1) ≤ i := not_lt.1 h
      have hl : (tapeOf L (evensZ z1) (oddsZ z1)).length ≤ i := by rw [hA]; exact hge
      have hw : (tapeOf (L + 1) z0 z1).getD i 0 =
          (tapeOf L (evensZ z0) (oddsZ z0)).getD (i - 2 ^ (L + 1)) 0 := by
        simp only [ht, List.getD_eq_getElem?_getD, List.getElem?_append_right hl, hA]
      have e : (fun o => (fftZ z0 - t0) o + (fftZ z1 - t1) o * ℓ o) =
          fftZ z0 - Errors.FFSamp.upd t0 t1 (fftZ z1) ℓ := by
        funext o
        simp only [Pi.sub_apply, Errors.FFSamp.upd]
        ring
      rw [hw, VOps.leafIns_run_ge opsE hge]
      simp only [opsE_split, opsE_upd, opsE_merge, outs_opsE_run, mergeL_fftZ]
      rw [ih0 _ _ _ _ (i - 2 ^ (L + 1)) (by omega)]
      simp only [bwd, ite_eq_right h]
      rw [e, splitE_fftZ_sub]

/-! ## `K = P_U ∘ Φ_T − I` -/

/-- **`K = P_U ∘ Φ_T − I`** on leaf vectors (`U` the true tree, `T` the stored tree: H's Def 4.12
`L̃⁻¹L − I`). -/
noncomputable def kmap {L : ℕ} (U T : GTree ℂ L) (u : ℕ → ℂ) (i : ℕ) : ℂ := U.bwd (T.fwd u) i - u i

/-- **Block form, `T1`'s rows**: the `K` of the `T1` children. -/
theorem kmap_node_lt {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L) (u : ℕ → ℂ)
    {i : ℕ} (hi : i < 2 ^ (L + 1)) :
    (GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) u i = U1.kmap T1 u i := by
  simp only [kmap, bwd, fwd, splitE_mergeP, ite_eq_left hi]

/-- **Block form, `T0`'s rows**: the `K` of the `T0` children on the `T0` entries, plus
`X(u) = P_{U0}(split(merge Φ_{T1}(u)·(ℓ − ℓ')))` of the `T1` entries. -/
theorem kmap_node_ge {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L) (u : ℕ → ℂ)
    {i : ℕ} (hi : 2 ^ (L + 1) ≤ i) :
    (GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) u i =
      U0.kmap T0 (fun j => u (j + 2 ^ (L + 1))) (i - 2 ^ (L + 1)) +
        U0.bwd (splitE fun o => mergeP (T1.fwd u) o * (ℓ o - ℓ' o)) (i - 2 ^ (L + 1)) := by
  have e : (fun o => mergeP (T0.fwd fun j => u (j + 2 ^ (L + 1))) o -
      mergeP (T1.fwd u) o * ℓ' o + mergeP (T1.fwd u) o * ℓ o) =
      mergeP (T0.fwd fun j => u (j + 2 ^ (L + 1))) +
        fun o => mergeP (T1.fwd u) o * (ℓ o - ℓ' o) := by
    funext o
    simp only [Pi.add_apply]
    ring
  simp only [kmap, bwd, fwd, ite_eq_right (not_lt.2 hi)]
  rw [e, splitE_add_prod, splitE_mergeP, bwd_add, Nat.sub_add_cancel hi]
  ring

theorem kmap_zero {L : ℕ} (U T : GTree ℂ L) (i : ℕ) : U.kmap T 0 i = 0 := by
  rw [kmap, T.fwd_zero, U.bwd_zero, Pi.zero_apply, sub_zero]

/-- A unit vector past the calls: `Φ_T(eⱼ) = 0` for `j ≥ 2^(L+1)`. -/
theorem fwd_single_ge {L : ℕ} (T : GTree ℂ L) {j : ℕ} (hj : 2 ^ (L + 1) ≤ j) :
    T.fwd (Pi.single j 1) = 0 :=
  (T.fwd_congr (Pi.single j 1) 0 fun k hk => Pi.single_eq_of_ne (by omega) 1).trans T.fwd_zero

/-- **Column `j ≥ N` on `T0`'s rows**: the `K` of the `T0` children at `e_{j−N}`. -/
theorem kmap_node_ge_single_ge {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L)
    {i j : ℕ} (hi : 2 ^ (L + 1) ≤ i) (hj : 2 ^ (L + 1) ≤ j) :
    (GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) (Pi.single j 1) i =
      U0.kmap T0 (Pi.single (j - 2 ^ (L + 1)) 1) (i - 2 ^ (L + 1)) := by
  have hX : (fun o => mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o)) = 0 := by
    funext o
    rw [T1.fwd_single_ge hj, mergeP_zero]
    exact zero_mul _
  rw [kmap_node_ge _ _ _ _ _ _ _ hi, single_shift_ge hj, hX, splitE_zero, bwd_zero, add_zero]

/-- **Column `j < N` on `T0`'s rows**: the block
`X(eⱼ) = P_{U0}(split(merge Φ_{T1}(eⱼ)·(ℓ − ℓ')))`. -/
theorem kmap_node_ge_single_lt {L : ℕ} (ℓ ℓ' : Out (L + 1) → ℂ) (U0 U1 T0 T1 : GTree ℂ L)
    {i j : ℕ} (hi : 2 ^ (L + 1) ≤ i) (hj : j < 2 ^ (L + 1)) :
    (GTree.node ℓ U0 U1).kmap (.node ℓ' T0 T1) (Pi.single j 1) i =
      U0.bwd (splitE fun o => mergeP (T1.fwd (Pi.single j 1)) o * (ℓ o - ℓ' o))
        (i - 2 ^ (L + 1)) := by
  rw [kmap_node_ge _ _ _ _ _ _ _ hi, single_shift_lt hj, kmap_zero, zero_add]

/-- **`K` is strictly lower triangular**: `(K eⱼ)ᵢ = 0` for `i ≤ j` (H's Lemma 4.13, item 2). -/
theorem kmap_tri {L : ℕ} (U : GTree ℂ L) :
    ∀ (T : GTree ℂ L) (i j : ℕ), i < 2 ^ (L + 1) → i ≤ j → U.kmap T (Pi.single j 1) i = 0 := by
  induction U with
  | leaf σ =>
    intro T i j hi _
    cases T with
    | leaf σ' =>
      have hi2 : i < 2 := hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact sub_self _
      · exact sub_self _
  | @node L ℓ U0 U1 ih0 ih1 =>
    intro T i j hi hij
    cases T with
    | node ℓ' T0 T1 =>
      have hN : 2 ^ (L + 1 + 1) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
      by_cases h : i < 2 ^ (L + 1)
      · rw [kmap_node_lt _ _ _ _ _ _ _ h]
        exact ih1 T1 i j h hij
      · have hge : 2 ^ (L + 1) ≤ i := not_lt.1 h
        rw [kmap_node_ge_single_ge _ _ _ _ _ _ hge (hge.trans hij)]
        exact ih0 T0 _ _ (by omega) (by omega)

/-- `P_U ∘ Φ_T` expanded over the unit vectors of the calls. -/
theorem bwd_fwd_sum {L : ℕ} (U T : GTree ℂ L) (u : ℕ → ℂ) (i : ℕ) :
    U.bwd (T.fwd u) i =
      ∑ j ∈ Finset.range (2 ^ (L + 1)), u j * U.bwd (T.fwd (Pi.single j 1)) i := by
  let M : (ℕ → ℂ) →ₗ[ℂ] ℕ → ℂ :=
    { toFun := fun v => U.bwd (T.fwd v)
      map_add' := fun v w => funext fun k =>
        (congrArg (fun d => U.bwd d k) (T.fwd_add v w)).trans (U.bwd_add _ _ k)
      map_smul' := fun a v => funext fun k =>
        (congrArg (fun d => U.bwd d k) (T.fwd_smul a v)).trans (U.bwd_smul _ _ k) }
  have hu := T.fwd_eq_sum u
  have h := congrFun (map_sum M (fun j => u j • Pi.single j 1) (Finset.range (2 ^ (L + 1)))) i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [hu]
  exact h

/-- `K` expanded over the unit vectors of all calls: `(K u)ᵢ = Σ_j uⱼ·(K eⱼ)ᵢ`. -/
theorem kmap_eq_sum_all {L : ℕ} (U T : GTree ℂ L) (u : ℕ → ℂ) {i : ℕ} (hi : i < 2 ^ (L + 1)) :
    U.kmap T u i = ∑ j ∈ Finset.range (2 ^ (L + 1)), u j * U.kmap T (Pi.single j 1) i := by
  have hd : ∑ j ∈ Finset.range (2 ^ (L + 1)), u j * (Pi.single j (1 : ℂ) : ℕ → ℂ) i = u i := by
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
      hi, ↓reduceIte]
  simp only [kmap, mul_sub, Finset.sum_sub_distrib, hd]
  rw [U.bwd_fwd_sum T u i]

/-- `K` expanded over the unit vectors of the earlier calls: `(K u)ᵢ = Σ_{j<i} uⱼ·(K eⱼ)ᵢ`. -/
theorem kmap_eq_sum {L : ℕ} (U T : GTree ℂ L) (u : ℕ → ℂ) {i : ℕ} (hi : i < 2 ^ (L + 1)) :
    U.kmap T u i = ∑ j ∈ Finset.range i, u j * U.kmap T (Pi.single j 1) i := by
  rw [U.kmap_eq_sum_all T u hi]
  exact (Finset.sum_subset (Finset.range_subset_range.2 hi.le) fun j _ hji => by
    rw [Finset.mem_range, not_lt] at hji
    rw [U.kmap_tri T i j hi hji, mul_zero]).symm

/-- **Lemma 4.13, exact form on two trees**: with the same inputs and answers `w`, the leaf inputs
`c̃` of the exact run on `T` and `t` of the exact run on `U` satisfy
`c̃ᵢ − tᵢ = Σ_{j<i} (wⱼ − c̃ⱼ)·(K eⱼ)ᵢ`, `K = P_U ∘ Φ_T − I`. -/
theorem leafIns_sub {L : ℕ} (U T : GTree ℂ L) (t0 t1 : Out L → ℂ) (z0 z1 : Fin (2 ^ L) → ℤ)
    {i : ℕ} (hi : i < 2 ^ (L + 1)) :
    (opsE.run T t0 t1 z0 z1).leafIns.getD i 0 - (opsE.run U t0 t1 z0 z1).leafIns.getD i 0 =
      ∑ j ∈ Finset.range i, (((tapeOf L z0 z1).getD j 0 : ℂ) -
        (opsE.run T t0 t1 z0 z1).leafIns.getD j 0) * U.kmap T (Pi.single j 1) i := by
  set v : ℕ → ℂ := fun j => ((tapeOf L z0 z1).getD j 0 : ℂ) -
    (opsE.run T t0 t1 z0 z1).leafIns.getD j 0 with hv
  have hΦ : T.fwd v = (fftZ z0 - t0, fftZ z1 - t1) :=
    (T.fwd_congr v (T.bwd (fftZ z0 - t0, fftZ z1 - t1)) fun j hj =>
      T.backward_id t0 t1 z0 z1 j hj).trans (T.fwd_bwd _)
  have hU := U.backward_id t0 t1 z0 z1 i hi
  rw [← hΦ] at hU
  change _ = ∑ j ∈ Finset.range i, v j * U.kmap T (Pi.single j 1) i
  rw [← U.kmap_eq_sum T v hi, kmap, ← hU, hv]
  ring

end GTree

/-- **The stored exact run is real**: on a stored tree passing `CTree.realB` (read exactly) at
real inputs, every leaf input of the exact run is real. -/
theorem CTree.leafIns_real {L : ℕ} (T : CTree 64 L) :
    T.realB = true → ∀ (t0 t1 : Out L → ℂ), IsReal t0 → IsReal t1 →
      ∀ (z0 z1 : Fin (2 ^ L) → ℤ) (i : ℕ),
        ((opsE.run (T.toG.map Cx.toC) t0 t1 z0 z1).leafIns.getD i 0).im = 0 := by
  induction T with
  | leaf σ =>
    intro _ t0 t1 h0 h1 z0 z1 i
    rcases i with _ | _ | i
    · exact im_eq_zero h0 ()
    · exact im_eq_zero h1 ()
    · exact Complex.zero_im
  | @node L ℓ T0 T1 ih0 ih1 =>
    intro hT t0 t1 h0 h1 z0 z1 i
    have hℓ := CTree.real_ℓ hT
    simp only [CTree.realB, Bool.and_eq_true] at hT
    change ((opsE.run (.node (fun o => (ℓ o).toC) (T0.toG.map Cx.toC) (T1.toG.map Cx.toC)) t0 t1
      z0 z1).leafIns.getD i 0).im = 0
    by_cases hi : i < 2 ^ (L + 1)
    · rw [VOps.leafIns_run_lt opsE hi, opsE_split]
      exact ih1 hT.2 _ _ (isReal_splitE h1).1 (isReal_splitE h1).2 _ _ i
    · rw [VOps.leafIns_run_ge opsE (not_lt.1 hi)]
      simp only [opsE_split, opsE_upd, opsE_merge, outs_opsE_run, mergeL_fftZ]
      have s0 := isReal_splitE (isReal_upd h0 h1 (isReal_fftZP z1) hℓ)
      exact ih0 hT.1.2 _ _ s0.1 s0.2 _ _ _

end FalconPrecision.Exec

namespace FalconPrecision.Q64

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L}

/-- The true tree of a `Key64G` is its raw key's. -/
theorem trueTree_toKeyBPG {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} (σ : ℝ)
    (k : Key64G L S SP P n δq check64) : KeyBP.trueTree σ k.1.1.toGood.1 = k.raw.trueTree σ :=
  rfl

/-- `(B·B⋆)₀₀` of a `Key64G` is its raw key's. -/
theorem gram00_toKeyBPG {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} (k : Key64G L S SP P n δq check64) :
    k.1.1.toGood.1.gram00 = k.raw.g00 := rfl

/-- **`K` of Lemma 4.13** at size `2^(L+1)` in `HLinG`'s indexing: `KmatG i j = Re (K eⱼ)ᵢ`,
`K = P_U ∘ Φ_{T̃} − I` with `U` the true tree (`S.σ`) and `T̃` the stored tree (`S.σq`) read
exactly; `0` outside the `2^(L+2)` calls. -/
noncomputable def KmatG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (i j : ℕ) : ℝ :=
  if i < 2 ^ (L + 2) ∧ j < 2 ^ (L + 2) then
    ((KeyBP.trueTree S.σ k.1.1.toGood.1).toG.kmap
      ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (Pi.single j 1) i).re
  else 0

/-- **The leaf centre** `c̃ᵢ` at size `2^(L+1)`, `i = |h|`: leaf input `i` of the exact run on the
stored tree (read exactly) at the exact target, along `h` completed by zeros. -/
noncomputable def ctilG (C : Choices) (δq : ℕ → ℚ) (k : Key64G L S SP C.x C.xn δq check64)
    (c : ZPoly (L + 1)) (h : List ℤ) : ℝ :=
  ((opsE.run ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
    (t1E k.1.1.toGood.1.toKey c) (padTape (L + 1) h).1 (padTape (L + 1) h).2).leafIns.getD
      h.length 0).re

end Size

/-- **Lemma 4.13's objects for the call embedding** at size `2^(L+1)`: stored and true leaves,
`K`, leaf centres. -/
noncomputable def linEG (L : ℕ) (S : CheckParams) (SP : SampParams) (check64 : Check64G L) :
    Lin413G L S SP check64 :=
  ⟨σsG, σtG, KmatG, ctilG⟩

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams}

/-- **`HLinG` for the call embedding** at size `2^(L+1)` (H's Lemma 4.13), for every
`check64`. -/
theorem hlinG (check64 : Check64G L) : HLinG (embedEG L S SP check64) (linEG L S SP check64) := by
  intro C hS δq k
  refine ⟨fun i j hij => ?_, fun c _ h q _ hq => ?_⟩
  · change KmatG C δq k i j = 0
    unfold KmatG
    split_ifs with hb
    · rw [GTree.kmap_tri _ _ i j hb.1 hij, Complex.zero_re]
    · rfl
  have hl :=
    (embedE_specG.{0} (S := S) (SP := SP) (check64 := check64) le_rfl).calls C δq k c h q hq
  have hz := tapeOf_padTape (L + 1) hl.le
  obtain ⟨-, -, ht, -⟩ := embedE_callG hS.rchk hq _ _ hz
  refine ⟨σs_eqG hS.rchk hq, σt_eqG hS.rchk hq, ?_⟩
  have hT : (storeC C.x C.xn k.raw S.σq).realB = true :=
    storeB_centreP C.x C.xn k.raw S.σq ▸ (check_ok C.x C.xn k.1.1.2).real
  have hre := CTree.leafIns_real _ hT _ _ (isReal_t0EP k.1.1.toGood.1.toKey c)
    (isReal_t1EP k.1.1.toGood.1.toKey c) (padTape (L + 1) h).1 (padTape (L + 1) h).2
  have key := GTree.leafIns_sub (KeyBP.trueTree S.σ k.1.1.toGood.1).toG
    ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
    (t1E k.1.1.toGood.1.toKey c) (padTape (L + 1) h).1 (padTape (L + 1) h).2 hl
  have hw : ∀ j < h.length,
      (tapeOf (L + 1) (padTape (L + 1) h).1 (padTape (L + 1) h).2).getD j 0 = h.getD j 0 := by
    intro j hj
    have e := congrArg (fun l : List ℤ => l[j]?) hz
    simp only [List.getElem?_take_of_lt hj] at e
    simp only [List.getD_eq_getElem?_getD, e]
  set RS := opsE.run ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
    (t1E k.1.1.toGood.1.toKey c) (padTape (L + 1) h).1 (padTape (L + 1) h).2
  have hcausal : ∀ j < h.length, ctilG C δq k c (h.take j) = (RS.leafIns.getD j 0).re := by
    intro j hj
    have hlj : (h.take j).length = j := List.length_take_of_le hj.le
    have e1 := tapeOf_padTape (L + 1) (h := h.take j) (by rw [hlj]; exact hj.le.trans hl.le)
    rw [hlj] at e1
    have e2 := congrArg (List.take j) hz
    rw [List.take_take, min_eq_left hj.le] at e2
    unfold ctilG
    rw [hlj]
    exact congrArg Complex.re (opsE.leafIns_causal _ _ _ _ _ _ _ j 0 (e1.trans e2.symm))
  have hr : rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h h.length =
      q.tbar - (RS.leafIns.getD h.length 0).re := by
    simp only [rAtG, tbarAtG, List.take_length, hq, Option.map_some, Option.getD_some, linEG]
    rfl
  have hsum : ∑ j ∈ Finset.range h.length, (linEG L S SP check64).Kmat C δq k h.length j *
      (eAtG (embedEG L S SP check64) C δq k c h j +
        rAtG (embedEG L S SP check64) (linEG L S SP check64) C δq k c h j) =
      ∑ j ∈ Finset.range h.length, (linEG L S SP check64).Kmat C δq k h.length j *
        ((h.getD j 0 : ℝ) - (RS.leafIns.getD j 0).re) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hcausal j (Finset.mem_range.1 hj)]
    simp only [eAtG, rAtG, linEG]
    ring
  have hkey : (RS.leafIns.getD h.length 0).re - q.t =
      ∑ j ∈ Finset.range h.length, (linEG L S SP check64).Kmat C δq k h.length j *
        ((h.getD j 0 : ℝ) - (RS.leafIns.getD j 0).re) := by
    rw [ht, ← Complex.sub_re, key, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    change _ = KmatG C δq k h.length j * _
    unfold KmatG
    rw [ite_eq_left ⟨hl, hj'.trans hl⟩]
    simp only [Complex.mul_re, Complex.sub_im, Complex.intCast_im, hre j, sub_zero, zero_mul,
      Complex.sub_re, Complex.intCast_re, hw j hj']
    ring
  rw [hr, hsum]
  linarith

end Size

variable {check64 : Check64}

/-- The true tree of a `Key64` is its raw key's. -/
theorem trueTree_toKeyBP {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} (σ : ℝ) (k : Key64 P n δq check64) :
    KeyBP.trueTree σ k.1.1.toGood.1 = k.raw.trueTree σ :=
  trueTree_toKeyBPG (S := params1024) (SP := falcon1024S) σ k

/-- `(B·B⋆)₀₀` of a `Key64` is its raw key's. -/
theorem gram00_toKeyBP {P : XChoices} {n : ℕ} {δq : ℕ → ℚ} (k : Key64 P n δq check64) :
    k.1.1.toGood.1.gram00 = k.raw.g00 :=
  gram00_toKeyBPG (S := params1024) (SP := falcon1024S) k

/-- **`K` of Lemma 4.13** in `HLin`'s indexing: `Kmat i j = Re (K eⱼ)ᵢ`, `K = P_U ∘ Φ_{T̃} − I`
with `U` the true tree and `T̃` the stored tree read exactly (H's Def 4.12 `L̃⁻¹L − I`); `0` outside
the `2048` calls. -/
noncomputable def Kmat (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (i j : ℕ) : ℝ :=
  if i < 2048 ∧ j < 2048 then
    ((KeyBP.trueTree σ1024 k.1.1.toGood.1).toG.kmap
      ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC) (Pi.single j 1) i).re
  else 0

/-- **The leaf centre** `c̃ᵢ`, `i = |h|`: leaf input `i` of the exact run on the stored tree (read
exactly) at the exact target, along `h` completed by zeros (real: `CTree.leafIns_real`). -/
noncomputable def ctil (C : Choices) (δq : ℕ → ℚ) (k : Key64 C.x C.xn δq check64) (c : ZPoly 10)
    (h : List ℤ) : ℝ :=
  ((opsE.run ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC) (t0E k.1.1.toGood.1.toKey c)
    (t1E k.1.1.toGood.1.toKey c) (padTape 10 h).1 (padTape 10 h).2).leafIns.getD h.length 0).re

/-- **Lemma 4.13's objects for the call embedding**: stored and true leaves, `K`, leaf centres. -/
noncomputable def linE (check64 : Check64) : Lin413 check64 :=
  (linEG 9 params1024 falcon1024S check64).to1024

theorem linE_toG (check64 : Check64) :
    (linE check64).toG = linEG 9 params1024 falcon1024S check64 :=
  Lin413G.to1024_toG _

/-- **`HLin` for the call embedding** (H's Lemma 4.13), for every `check64`. -/
theorem hlin (check64 : Check64) : HLin (embedE check64) (linE check64) := by
  rw [hLin_eq, embedE_toG, linE_toG]
  exact hlinG check64

end FalconPrecision.Q64
