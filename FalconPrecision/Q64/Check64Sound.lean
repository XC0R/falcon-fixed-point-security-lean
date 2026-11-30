/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.BKey

/-! # Soundness of the extended key check

`BTree.leafB`: the leaf ball of call `i` of a ball tree; its centre is the stored leaf of call `i`
(`BTree.leafB_centre`) and it holds the true leaf of call `i` (`BTree.leafB_holds`); an accepted
leaf pass bounds its ratio (`leafD_facts`). `Q64.hcheck_D_check64`: `HCheck`'s ratio conjunct
for `check64 Θ`. `Q64.check64_sound`: all of `HCheck` for every key `check64 Θ` accepts.

`check64_soundG`: `HCheckG` for `check64G` at every size, with `Nc = 2^(L+2)`,
`sqLo² ≤ 2^(L+1) ≤ sqHi²` and the leaf-range conditions as hypotheses; `check64_sound` is its
Falcon-1024 instance and `check64_sound512` (`Q64.Check64Sound512`) its Falcon-512 one. -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Exec

namespace FalconPrecision.Exec

/-- The leaf ball of call `i` (call order of `tapeOf`: `T1`'s calls before `T0`'s). -/
def BTree.leafB {f : ℕ} : {L : ℕ} → BTree f L → ℕ → CB f
  | _, .leaf s, _ => s
  | _, @BTree.node _ L _ T0 T1, i =>
    if i < 2 ^ (L + 1) then T1.leafB i else T0.leafB (i - 2 ^ (L + 1))

theorem BTree.leafB_centre {f : ℕ} : ∀ {L : ℕ} (B : BTree f L) (i : ℕ),
    (B.leafB i).c.re = B.centre.leafσ i
  | _, .leaf _, _ => rfl
  | _, .node _ T0 T1, i => by
    simp only [BTree.leafB, BTree.centre, CTree.leafσ]
    split_ifs
    · exact leafB_centre T1 i
    · exact leafB_centre T0 _

theorem BTree.leafB_holds {f : ℕ} : ∀ {L : ℕ} (B : BTree f L) (U : LTree L), B.HoldsT U →
    ∀ i, (B.leafB i).Holds (U.leafσ i : ℂ)
  | _, .leaf _, .leaf _, h, _ => h
  | _, .node _ T0 T1, .node _ U0 U1, h, i => by
    simp only [BTree.leafB, LTree.leafσ]
    split_ifs
    · exact leafB_holds T1 U1 h.2.2 i
    · exact leafB_holds T0 U0 h.2.1 _

/-- An accepted leaf pass: every leaf ball has a radius `r`, `lb = Re c − r > 0` and
`r/lb` at most the pass's maximum. -/
theorem leafD_facts {f : ℕ} : ∀ {L : ℕ} (B : BTree f L), (leafD B).1 = true → ∀ i,
    ∃ r, (B.leafB i).r = some r ∧ 0 < (B.leafB i).c.re.toRat - r ∧
      r / ((B.leafB i).c.re.toRat - r) ≤ (leafD B).2
  | _, .leaf b, h, _ => by
    rcases b with ⟨c, _ | r⟩
    · simp [leafD, leafOf] at h
    · simp only [leafD, leafOf] at h ⊢
      split_ifs at h ⊢ with hlo
      exact ⟨r, rfl, hlo, le_rfl⟩
  | _, @BTree.node _ L _ T0 T1, h, i => by
    simp only [leafD, leafJoin, Bool.and_eq_true] at h
    simp only [BTree.leafB, leafD, leafJoin]
    split_ifs
    · obtain ⟨r, h1, h2, h3⟩ := leafD_facts T1 h.2 i
      exact ⟨r, h1, h2, h3.trans (le_max_right _ _)⟩
    · obtain ⟨r, h1, h2, h3⟩ := leafD_facts T0 h.1 (i - 2 ^ (L + 1))
      exact ⟨r, h1, h2, h3.trans (le_max_left _ _)⟩

end FalconPrecision.Exec

namespace FalconPrecision.Q64

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L} {Nc : ℕ}
  {sqLo sqHi : ℚ} {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}

/-- **`HCheckG`'s ratio conjunct for `check64G`** at size `2^(L+1)`: every stored leaf within
`Dq` of the true one (`CB.leafD` on the leaf ball of each call, the check's `r/lb ≤ Dq`). -/
theorem hcheck_D_check64G (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true) :
    ∀ i < 2 ^ (L + 2), |σsG C δq k i / σtG C δq k i - 1| ≤ Θ.Dq := by
  intro i hi
  obtain ⟨-, -, -, -, hl1, hl2, -, -, -, -⟩ := check64_accG k hc
  have hn := (check_ok C.x C.xn k.1.1.2).ntru
  have hH := storeB_holdsTP C.x C.xn S.σ S.σq S.hσ S.hσ0 k.raw hn
  obtain ⟨r, hr, hlo, hle⟩ := leafD_facts _ hl1 i
  have hb := (storeB C.x C.xn k.raw S.σq).leafB_holds _ hH i
  have hc' : (((storeB C.x C.xn k.raw S.σq).leafB i).c.re).toReal =
      ((storeC C.x C.xn k.raw S.σq).leafσ i).toReal := by
    rw [BTree.leafB_centre, storeB_centreP]
  have hlt : (r : ℝ) < (((storeB C.x C.xn k.raw S.σq).leafB i).c.re).toReal := by
    rw [Fx.toReal_eq_toRat]
    exact_mod_cast sub_pos.1 hlo
  have h := CB.leafD hb hr hlt
  rw [σsG, σtG, ite_eq_left hi, ite_eq_left hi, ← hc']
  refine h.trans ?_
  have : (r / ((((storeB C.x C.xn k.raw S.σq).leafB i).c.re).toRat - r) : ℚ) ≤ Θ.Dq :=
    hle.trans hl2
  rw [Fx.toReal_eq_toRat]
  exact_mod_cast this

end Size

/-- **Soundness of `check64G`** at size `2^(L+1)`: for every `Θ`, all of `HCheckG` for the call
embedding and Lemma 4.13's objects at `D = Dq`, `M = Mq`, `B = Bq`, `Nc = 2^(L+2)` calls and
stored leaves in `[σlo, σmax]`, when the check's leaf constant is the keys' (`σq = S.σq > 0`),
`0 < sqLo`, `sqLo² ≤ 2^(L+1) ≤ sqHi²`, `0 ≤ sqHi`, SamplerZ's range contains the stored-leaf
range (`0 < SP.σmin ≤ S.σlo`, `1.8205 ≤ SP.σmax`) and `[S.σlo, 1.8205] ⊆ [σlo, σmax]`. The
numerals `Θ` are not restricted. That any key passes `check64G … Θ` is not proved. -/
theorem check64_soundG {L : ℕ} {S : CheckParams} {SP : SampParams} {σq : ℚ} {Nc : ℕ}
    {sqLo sqHi : ℚ} {σlo σmax : ℝ} (Θ : Params64) (hσq : σq = S.σq) (hσq0 : 0 < σq)
    (hNc : Nc = 2 ^ (L + 2)) (hlo0 : 0 < sqLo) (hlo : sqLo ^ 2 ≤ 2 ^ (L + 1)) (hhi0 : 0 ≤ sqHi)
    (hhi : 2 ^ (L + 1) ≤ sqHi ^ 2) (hmin0 : 0 < SP.σmin) (hmin : SP.σmin ≤ S.σlo)
    (hmax : 18205 / 10000 ≤ SP.σmax) (hσlo : σlo ≤ S.σlo) (hσmax : 18205 / 10000 ≤ σmax) :
    HCheckG Nc σlo σmax (embedEG L S SP (check64G L σq SP Nc sqLo sqHi Θ))
      (linEG L S SP (check64G L σq SP Nc sqLo sqHi Θ)) Θ.Dq Θ.Mq Θ.Bq := by
  subst hσq hNc
  have hlo' : (sqLo : ℝ) ≤ √((2 : ℝ) ^ (L + 1)) := by
    rw [← Real.sqrt_sq (by exact_mod_cast hlo0.le : (0 : ℝ) ≤ sqLo)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have hhi' : √((2 : ℝ) ^ (L + 1)) ≤ sqHi := by
    rw [← Real.sqrt_sq (by exact_mod_cast hhi0 : (0 : ℝ) ≤ sqHi)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hhi)
  have hσ : (0 : ℝ) < S.σ := by rw [S.hσ]; exact_mod_cast hσq0
  have hc : ∀ P n k, check64G L S.σq SP (2 ^ (L + 2)) sqLo sqHi Θ P n k = true →
      check64G L S.σq SP (2 ^ (L + 2)) sqLo sqHi Θ P n k = true := fun _ _ _ h => h
  intro C hS δq k
  have hD2 := hcheck_D_check64G k hc
  refine ⟨fun i hi => ?_, hD2,
    hcheck_mu_check64G k hc hσ (root_premises k.raw (check_ok C.x C.xn k.1.1.2).ntru) hD2,
    hcheck_B_check64G hS k hc hσq0 hlo0 hlo' hhi' le_rfl hmin0 hmin hmax hD2⟩
  obtain ⟨h1, h2⟩ := σs_rangeG C δq k i hi
  exact ⟨hσlo.trans h1, h2.trans hσmax⟩

variable {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}

/-- **`HCheck`'s ratio conjunct for `check64 Θ`**: every stored leaf within `Dq` of the true one
(`CB.leafD` on the leaf ball of each call, the check's `r/lb ≤ Dq`). -/
theorem hcheck_D_check64 (k : Key64 C.x C.xn δq (check64 Θ)) :
    ∀ i < 2048, |σs C δq k i / σt C δq k i - 1| ≤ Θ.Dq :=
  hcheck_D_check64G (S := params1024) (SP := falcon1024S) (Nc := 2048) (sqLo := 32) (sqHi := 32)
    k (check64_toG Θ)

/-- **Soundness of `check64`**: for every `Θ`, all of `HCheck` for the call embedding and
Lemma 4.13's objects at `D = Dq`, `M = Mq`, `B = Bq` (the stored leaves in range; leaf ratios
`≤ Dq`; `µ_key ≤ Mq`; the offset energy `≤ Bq` along every full history in the box). The numerals
`Θ` are not restricted: a key passing `check64 Θ` carries `Dq < 1/2`, `0 ≤ s < 1/2`, `0 < r̄` and
the check's bounds. That any key passes `check64 Θ` is not proved. -/
theorem check64_sound (Θ : Params64) :
    HCheck (embedE (check64 Θ)) (linE (check64 Θ)) Θ.Dq Θ.Mq Θ.Bq := by
  rw [hCheck_eq, embedE_toG, linE_toG, Exec.check64_eqG]
  exact check64_soundG (S := params1024) Θ rfl (by norm_num [σ1024q]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [falcon1024S, sampS])
    (by norm_num [falcon1024S, sampS, params1024]) (by norm_num [falcon1024S, sampS, falcon512S])
    (by norm_num [σlo1024, params1024]) (by norm_num [σmax1024])

end FalconPrecision.Q64
