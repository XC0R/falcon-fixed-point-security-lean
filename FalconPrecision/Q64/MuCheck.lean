/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.Check64G

/-! # The extended key check and the µ bound

For a ball holding `z`: `Re z ≤ nUB c + r` (`CB.Holds.re_le`) and `Re c − r ≤ Re z`
(`CB.Holds.le_re`). `muData`: the µ data `(rad, ub00, lb11)` of a stored ball tree and its node Gram
balls, slot by slot as `check64`'s µ pass reads them (`slotM`, the form of `slotD`). For balls
holding the true tree and the node Gram values, a pass with every slot accepted gives `GTree.MuOk`
(`muData_muOk`, at a key `storeB_muOk`), and `S` of the data is at most the pass's `S↑`
(`muData_sumS`, `sumS_le_sUp`); `γ*` at the numerals is `γ*↑` (`gammaStar_gammaUp`).
`Q64.check64_muOk`: a `Key64` for `check64 Θ` meets every hypothesis of `Q64.hcheck_mu` except
`GramInv` at the root and `HCheck`'s ratio conjunct; `Q64.hcheck_mu_check64`: `HCheck`'s µ conjunct
from those two.

The `…G` forms state each of these at every size `2^(L+1)`, leaf constant `σq` and SamplerZ range
(the arguments of `check64G`); the statements named above are their Falcon-1024 instances, and
`check64_soundG` uses the `G` forms (at Falcon-512 through `check64_sound512`). -/

@[expose] public section

open FalconPrecision.Errors.HopB FalconPrecision.Errors.FFTRec FalconPrecision.Exec

namespace FalconPrecision.Exec

/-! ## Balls -/

/-- The real part of a value held by a ball is at most `nUB c + r`. -/
theorem CB.Holds.re_le {f : ℕ} {b : CB f} {z : ℂ} {r : ℚ} (h : b.Holds z) (hr : b.r = some r) :
    z.re ≤ ((b.c.nUB + r : ℚ) : ℝ) := by
  have e : (b.bnd : ℝ) = ((b.c.nUB + r : ℚ) : ℝ) := by simp only [CB.bnd, hr]
  exact (Complex.re_le_norm z).trans ((CB.norm_le_bnd h (by rw [hr]; rfl)).trans_eq e)

/-- The real part of a value held by a ball is at least `Re c − r`. -/
theorem CB.Holds.le_re {f : ℕ} {b : CB f} {z : ℂ} {r : ℚ} (h : b.Holds z) (hr : b.r = some r) :
    ((b.c.re.toRat - r : ℚ) : ℝ) ≤ z.re := by
  have hd := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h r hr))).1
  rw [Complex.sub_re, show b.c.toC.re = b.c.re.toReal from rfl, Fx.toReal_eq_toRat] at hd
  push_cast
  linarith

/-! ## The data tree -/

/-- The µ data of a node slot, as `slotD`: the radius of the lowered factor ball `ℓ`,
`ub(D00) = nUB c + r` and `lb(D11) = Re c − r` of the Gram balls `g` when the three radii are known
and `lb(D11) > 0`, else zero. -/
noncomputable def slotM {f : ℕ} (ℓ : CB 64) (g : CB f × CB f) : MuSlot :=
  match ℓ.r, g.1.r, g.2.r with
  | some r, some r0, some r1 =>
    if 0 < g.2.c.re.toRat - r1 then
      ⟨r, ((g.1.c.nUB + r0 : ℚ) : ℝ), ((g.2.c.re.toRat - r1 : ℚ) : ℝ)⟩
    else ⟨0, 0, 0⟩
  | _, _, _ => ⟨0, 0, 0⟩

/-- The µ data of a stored ball tree and its node Gram balls, slot by slot (`slotM`). -/
noncomputable def muData {f : ℕ} : {L : ℕ} → BTree 64 L → GTree (CB f × CB f) L → GTree MuSlot L
  | _, .leaf _, .leaf _ => .leaf ⟨0, 0, 0⟩
  | _, .node ℓ T0 T1, .node g G0 G1 =>
    .node (fun o => slotM (ℓ o) (g o)) (muData T0 G0) (muData T1 G1)

/-- A slot's term of `S` is at most the slot's `s` (leaf constant `σq`). -/
theorem slotM_leG (σq : ℚ) {f : ℕ} (m : ℕ) (ℓ : CB 64) (g : CB f × CB f) :
    (slotM ℓ g).rad ^ 2 * (slotM ℓ g).ub00 / (slotM ℓ g).lb11 ≤ ((slotDG σq m ℓ g).s : ℝ) := by
  rcases ℓ with ⟨c, _ | r⟩ <;> rcases g with ⟨⟨c0, _ | r0⟩, ⟨c1, _ | r1⟩⟩ <;>
    simp only [slotM, slotDG] <;> try split_ifs
  all_goals first
    | (simp [NodeD.bad]; done)
    | (dsimp only; exact_mod_cast le_up 200 _)

/-- A slot's term of `S` is at most the slot's `s`. -/
theorem slotM_le {f : ℕ} (m : ℕ) (ℓ : CB 64) (g : CB f × CB f) :
    (slotM ℓ g).rad ^ 2 * (slotM ℓ g).ub00 / (slotM ℓ g).lb11 ≤ ((slotD m ℓ g).s : ℝ) :=
  slotM_leG σ1024q m ℓ g

/-- An accepted slot with holding balls satisfies `MuOk`'s slot conditions (leaf constant
`σq`). -/
theorem slotM_holdsG {σq : ℚ} {f m : ℕ} {ℓ : CB 64} {g : CB f × CB f} {z a b : ℂ}
    (hℓ : ℓ.Holds z) (h0 : g.1.Holds a) (h1 : g.2.Holds b) (hok : (slotDG σq m ℓ g).ok = true) :
    ‖z - ℓ.c.toC‖ ≤ (slotM ℓ g).rad ∧ a.re ≤ (slotM ℓ g).ub00 ∧ 0 < (slotM ℓ g).lb11 ∧
      (slotM ℓ g).lb11 ≤ b.re := by
  rcases ℓ with ⟨c, _ | r⟩ <;> rcases g with ⟨⟨c0, _ | r0⟩, ⟨c1, _ | r1⟩⟩ <;>
    simp only [slotDG, NodeD.bad, Bool.false_eq_true] at hok
  split_ifs at hok with hlo
  simp only [slotM, hlo, ↓reduceIte]
  exact ⟨hℓ r rfl, h0.re_le rfl, by exact_mod_cast hlo, h1.le_re rfl⟩

/-- An accepted slot with holding balls satisfies `MuOk`'s slot conditions. -/
theorem slotM_holds {f m : ℕ} {ℓ : CB 64} {g : CB f × CB f} {z a b : ℂ} (hℓ : ℓ.Holds z)
    (h0 : g.1.Holds a) (h1 : g.2.Holds b) (hok : (slotD m ℓ g).ok = true) :
    ‖z - ℓ.c.toC‖ ≤ (slotM ℓ g).rad ∧ a.re ≤ (slotM ℓ g).ub00 ∧ 0 < (slotM ℓ g).lb11 ∧
      (slotM ℓ g).lb11 ≤ b.re :=
  slotM_holdsG (σq := σ1024q) hℓ h0 h1 hok

/-! ## The µ pass -/

theorem foldOut_join_ok : ∀ (L : ℕ) (p : Out L → NodeD),
    (foldOut NodeD.join L p).ok = true → ∀ o, (p o).ok = true
  | 0, _, h, _ => h
  | L + 1, p, h, o => by
    rw [foldOut] at h
    have h' := foldOut_join_ok L _ h o.1
    simp only [NodeD.join, Bool.and_eq_true] at h'
    rcases o with ⟨o, _ | _⟩
    · exact h'.1
    · exact h'.2

theorem foldOut_join_s : ∀ (L : ℕ) (p : Out L → NodeD),
    ((foldOut NodeD.join L p).s : ℝ) = ∑ o, ((p o).s : ℝ)
  | 0, p => by
    change _ = ∑ o : Unit, ((p o).s : ℝ)
    exact (Fintype.sum_unique fun o : Unit => ((p o).s : ℝ)).symm
  | L + 1, p => by
    rw [foldOut, foldOut_join_s L, sum_out_succ]
    exact Finset.sum_congr rfl fun o _ => Rat.cast_add _ _

theorem muPass_lengthG (σq : ℚ) {f : ℕ} : ∀ {L : ℕ} (B : BTree 64 L) (G : GTree (CB f × CB f) L),
    (muPassG σq B G).length = L
  | _, .leaf _, .leaf _ => rfl
  | _, .node _ B0 B1, .node _ G0 G1 => by
    simp only [muPassG, List.length_cons, List.length_zipWith, muPass_lengthG, min_self]

theorem muPass_length {f : ℕ} {L : ℕ} (B : BTree 64 L) (G : GTree (CB f × CB f) L) :
    (muPass B G).length = L := by
  rw [muPass_eqG]
  exact muPass_lengthG σ1024q B G

theorem sum_s_zipWith {a b : List NodeD} (h : a.length = b.length) :
    ((List.zipWith NodeD.add a b).map NodeD.s).sum = (a.map NodeD.s).sum + (b.map NodeD.s).sum := by
  rw [List.sum_add_sum_eq_sum_zipWith_of_length_eq (a.map NodeD.s) (b.map NodeD.s)
    (by simpa using h), List.zipWith_map, List.map_zipWith]
  rfl

theorem all_ok_zipWith : ∀ (a b : List NodeD), a.length = b.length →
    (List.zipWith NodeD.add a b).all NodeD.ok = true → a.all NodeD.ok = true ∧ b.all NodeD.ok = true
  | [], [], _, _ => ⟨rfl, rfl⟩
  | x :: a, y :: b, hl, h => by
    simp only [List.zipWith_cons_cons, List.all_cons, NodeD.add, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hx, hy⟩, h⟩ := h
    obtain ⟨ha, hb⟩ := all_ok_zipWith a b (by simpa using hl) h
    exact ⟨⟨hx, ha⟩, hy, hb⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-! ## `MuOk` and `S` -/

/-- **The µ pass gives `MuOk`** (leaf constant `σq`): for a ball tree `B` holding `U` and node
Gram balls `G` holding `D`, a pass accepting every slot gives `MuOk` of `U`, the centres of `B`,
`D` and `muData B G`. -/
theorem muData_muOkG (σq : ℚ) {f : ℕ} : ∀ {L : ℕ} (B : BTree 64 L) (U : LTree L)
    (G : GTree (CB f × CB f) L) (D : GTree (ℂ × ℂ) L), B.HoldsT U →
    G.Rel (fun b z => b.1.Holds z.1 ∧ b.2.Holds z.2) D → (muPassG σq B G).all NodeD.ok = true →
    GTree.MuOk U.toG (B.centre.toG.map Cx.toC) D (muData B G)
  | _, .leaf _, .leaf _, .leaf _, .leaf _, _, _, _ => trivial
  | _, @BTree.node _ L ℓ B0 B1, .node ℓ' U0 U1, .node g G0 G1, .node d D0 D1, hH, hG, hok => by
    simp only [muPassG, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hn, hz⟩ := hok
    obtain ⟨h0, h1⟩ := all_ok_zipWith _ _ (by rw [muPass_lengthG, muPass_lengthG]) hz
    have hs := foldOut_join_ok (L + 1) (fun o => slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)) hn
    simp only [LTree.toG, BTree.centre, CTree.toG, GTree.map, muData, GTree.MuOk]
    exact ⟨fun o => slotM_holdsG (hH.1 o) (hG.1 o).1 (hG.1 o).2 (hs o),
      muData_muOkG σq B0 U0 G0 D0 hH.2.1 hG.2.1 h0, muData_muOkG σq B1 U1 G1 D1 hH.2.2 hG.2.2 h1⟩

/-- **The µ pass gives `MuOk`**: for a ball tree `B` holding `U` and node Gram balls `G` holding
`D`, a pass accepting every slot gives `MuOk` of `U`, the centres of `B`, `D` and `muData B G`. -/
theorem muData_muOk {f : ℕ} {L : ℕ} (B : BTree 64 L) (U : LTree L)
    (G : GTree (CB f × CB f) L) (D : GTree (ℂ × ℂ) L) (hH : B.HoldsT U)
    (hG : G.Rel (fun b z => b.1.Holds z.1 ∧ b.2.Holds z.2) D)
    (hok : (muPass B G).all NodeD.ok = true) :
    GTree.MuOk U.toG (B.centre.toG.map Cx.toC) D (muData B G) := by
  rw [muPass_eqG] at hok
  exact muData_muOkG σ1024q B U G D hH hG hok

/-- `S` of the data is at most the sum of the pass's `s` (leaf constant `σq`). -/
theorem muData_sumSG (σq : ℚ) {f : ℕ} : ∀ {L : ℕ} (B : BTree 64 L) (G : GTree (CB f × CB f) L),
    (muData B G).sumS ≤ (((muPassG σq B G).map NodeD.s).sum : ℝ)
  | _, .leaf _, .leaf _ => by simp [muData, muPassG, GTree.sumS]
  | _, @BTree.node _ L ℓ B0 B1, .node g G0 G1 => by
    have e : ((nodeDG σq (L + 1) ℓ g).s : ℝ) =
        ∑ o, ((slotDG σq (2 ^ (L + 1)) (ℓ o) (g o)).s : ℝ) :=
      foldOut_join_s _ _
    have h := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) =>
      slotM_leG σq (2 ^ (L + 1)) (ℓ o) (g o)
    rw [muData, muPassG, GTree.sumS, List.map_cons, List.sum_cons,
      sum_s_zipWith (by rw [muPass_lengthG, muPass_lengthG]), Rat.cast_add, Rat.cast_add]
    linarith [muData_sumSG σq B0 G0, muData_sumSG σq B1 G1]

/-- `S` of the data is at most the sum of the pass's `s`. -/
theorem muData_sumS {f : ℕ} {L : ℕ} (B : BTree 64 L) (G : GTree (CB f × CB f) L) :
    (muData B G).sumS ≤ (((muPass B G).map NodeD.s).sum : ℝ) := by
  rw [muPass_eqG]
  exact muData_sumSG σ1024q B G

/-- **`MuOk` at a key** (the µ pass at the leaf constant `σq`): if `check64G`'s µ pass on `storeB`
and `expandGB` accepts every slot, `MuOk` holds for the true tree, the stored tree read exactly,
the node Gram values and `muData`. -/
theorem storeB_muOkG (P : XChoices) (n : ℕ) (σ : ℝ) (σq : ℚ) (hσ : σ = σq) (hσ0 : 0 ≤ σq)
    {L : ℕ} (k : RawKey (L + 1)) (hn : ntruB k = true)
    (hok : (muPassG σq (storeB P n k σq) (expandGB P (64 + n) k)).all NodeD.ok = true) :
    GTree.MuOk (k.trueTree σ).toG ((storeC P n k σq).toG.map Cx.toC)
      (gramT (L + 1) k.g00 k.g10 k.g11) (muData (storeB P n k σq) (expandGB P (64 + n) k)) := by
  rw [← storeB_centreP]
  exact muData_muOkG σq _ _ _ _ (storeB_holdsTP P n σ σq hσ hσ0 k hn)
    (expandB_holdsG P (64 + n) k fun _ => hn) hok

/-- **`MuOk` at a key**: if `check64`'s µ pass on `storeB` and `expandGB` accepts every slot,
`MuOk` holds for the true tree, the stored tree read exactly, the node Gram values and `muData`. -/
theorem storeB_muOk (P : XChoices) (n : ℕ) (σ : ℝ) (σq : ℚ) (hσ : σ = σq) (hσ0 : 0 ≤ σq) {L : ℕ}
    (k : RawKey (L + 1)) (hn : ntruB k = true)
    (hok : (muPass (storeB P n k σq) (expandGB P (64 + n) k)).all NodeD.ok = true) :
    GTree.MuOk (k.trueTree σ).toG ((storeC P n k σq).toG.map Cx.toC)
      (gramT (L + 1) k.g00 k.g10 k.g11) (muData (storeB P n k σq) (expandGB P (64 + n) k)) := by
  rw [← storeB_centreP]
  exact muData_muOk _ _ _ _ (storeB_holdsTP P n σ σq hσ hσ0 k hn)
    (expandB_holdsG P (64 + n) k fun _ => hn) hok

/-- `S ≤ S↑` at a key of size `2^(L+1)` (leaf constant `σq`). -/
theorem sumS_le_sUpG (L : ℕ) (σq : ℚ) (P : XChoices) (n : ℕ) (k : RawKey (L + 1)) :
    (muData (storeB P n k σq) (expandGB P (64 + n) k)).sumS ≤ (sUp (keyDG L σq P n k) : ℝ) :=
  muData_sumSG σq _ _

/-- `S ≤ S↑` at a key. -/
theorem sumS_le_sUp (P : XChoices) (n : ℕ) (k : RawKey 10) :
    (muData (storeB P n k σ1024q) (expandGB P (64 + n) k)).sumS ≤ (sUp (keyD P n k) : ℝ) := by
  rw [keyD_eqG]
  exact sumS_le_sUpG 9 σ1024q P n k

/-- `γ*` at the numerals is `γ*↑`. -/
theorem gammaStar_gammaUp (Θ : Params64) : gammaStar Θ.Dq Θ.s = (gammaUp Θ : ℝ) := by
  simp only [gammaStar, gammaUp, Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_one]

end FalconPrecision.Exec

namespace FalconPrecision.Q64

/-- A key accepted by `check64 Θ` is accepted by `check64G` at the Falcon-1024 arguments. -/
theorem check64_toG (Θ : Params64) (P : XChoices) (n : ℕ) (k : RawKey 10)
    (h : check64 Θ P n k = true) :
    check64G 9 params1024.σq falcon1024S 2048 32 32 Θ P n k = true := by
  rw [Exec.check64_eqG] at h
  exact h

section Size

variable {L : ℕ} {S : CheckParams} {SP : SampParams} {check64 : Check64G L} {Nc : ℕ}
  {sqLo sqHi : ℚ} {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}

/-- **`check64G` and the hypotheses of `hcheck_muG`**: for a `Key64G` whose check implies
`check64G L S.σq SP Nc sqLo sqHi Θ`, the data `muData` of `storeB` and `expandGB` give `MuOk` on the
key's true tree, its stored tree read exactly and the node Gram values, and `Dq < 1`, `0 ≤ s`,
`γ*·S ≤ s²`, `γ*·S ≤ Mq` at `γ* = gammaStar Dq s`. -/
theorem check64_muOkG (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true) :
    GTree.MuOk (k.raw.trueTree S.σ).toG ((storeC C.x C.xn k.raw S.σq).toG.map Cx.toC)
        (gramT (L + 1) k.raw.g00 k.raw.g10 k.raw.g11)
        (muData (storeB C.x C.xn k.raw S.σq) (expandGB C.x (64 + C.xn) k.raw)) ∧
      (Θ.Dq : ℝ) < 1 ∧ (0 : ℝ) ≤ Θ.s ∧
      gammaStar Θ.Dq Θ.s *
          (muData (storeB C.x C.xn k.raw S.σq) (expandGB C.x (64 + C.xn) k.raw)).sumS ≤
        (Θ.s : ℝ) ^ 2 ∧
      gammaStar Θ.Dq Θ.s *
          (muData (storeB C.x C.xn k.raw S.σq) (expandGB C.x (64 + C.xn) k.raw)).sumS ≤
        Θ.Mq := by
  have h := hc _ _ _ k.2
  simp only [check64G, acceptBG, k0B, kmuB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hD, hs⟩, -⟩, -⟩, -⟩, ⟨hall, hS⟩, hM⟩, -⟩ := h
  have hb : gammaStar Θ.Dq Θ.s *
      (muData (storeB C.x C.xn k.raw S.σq) (expandGB C.x (64 + C.xn) k.raw)).sumS ≤
      ((gammaUp Θ * sUp (keyDG L S.σq C.x C.xn k.raw) : ℚ) : ℝ) := by
    rw [Rat.cast_mul, ← gammaStar_gammaUp]
    exact mul_le_mul_of_nonneg_left (sumS_le_sUpG L S.σq C.x C.xn k.raw) (sq_nonneg _)
  exact ⟨storeB_muOkG C.x C.xn S.σ S.σq S.hσ S.hσ0 k.raw (check_ok C.x C.xn k.1.1.2).ntru hall,
    by exact_mod_cast hD.trans (by norm_num : (1 / 2 : ℚ) < 1), by exact_mod_cast hs,
    hb.trans (by exact_mod_cast hS), hb.trans (by exact_mod_cast hM)⟩

/-- **`HCheckG`'s µ conjunct for `check64G`** at `D = Dq`, `M = Mq` (`0 < S.σ`), from `GramInv`
at the root and `HCheckG`'s ratio conjunct. -/
theorem hcheck_mu_check64G (k : Key64G L S SP C.x C.xn δq check64)
    (hc : ∀ P n k, check64 P n k = true → check64G L S.σq SP Nc sqLo sqHi Θ P n k = true)
    (hσ : 0 < S.σ) (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2 ^ (L + 2),
      |(linEG L S SP check64).σs C δq k i / (linEG L S SP check64).σt C δq k i - 1| ≤ Θ.Dq) :
    (∑ i ∈ Finset.range (2 ^ (L + 2)), ∑ j ∈ Finset.range i,
        (linEG L S SP check64).Kmat C δq k i j ^ 2 * (linEG L S SP check64).σs C δq k j ^ 2 /
          (linEG L S SP check64).σs C δq k i ^ 2) ≤ Θ.Mq := by
  obtain ⟨hok, hD, hs, hS, hM⟩ := check64_muOkG k hc
  exact hcheck_muG k _ hσ hok hg hD2 hD hs hS hM

end Size

/-- **`check64` and the hypotheses of `hcheck_mu`**: for a `Key64` for `check64 Θ`, the data
`muData` of `storeB` and `expandGB` give `MuOk` on the key's true tree, its stored tree read
exactly and the node Gram values, and `Dq < 1`, `0 ≤ s`, `γ*·S ≤ s²`, `γ*·S ≤ Mq` at
`γ* = gammaStar Dq s`. -/
theorem check64_muOk {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}
    (k : Key64 C.x C.xn δq (check64 Θ)) :
    GTree.MuOk (k.raw.trueTree σ1024).toG ((storeC C.x C.xn k.raw σ1024q).toG.map Cx.toC)
        (gramT 10 k.raw.g00 k.raw.g10 k.raw.g11)
        (muData (storeB C.x C.xn k.raw σ1024q) (expandGB C.x (64 + C.xn) k.raw)) ∧
      (Θ.Dq : ℝ) < 1 ∧ (0 : ℝ) ≤ Θ.s ∧
      gammaStar Θ.Dq Θ.s *
          (muData (storeB C.x C.xn k.raw σ1024q) (expandGB C.x (64 + C.xn) k.raw)).sumS ≤
        (Θ.s : ℝ) ^ 2 ∧
      gammaStar Θ.Dq Θ.s *
          (muData (storeB C.x C.xn k.raw σ1024q) (expandGB C.x (64 + C.xn) k.raw)).sumS ≤
        Θ.Mq :=
  check64_muOkG (S := params1024) (SP := falcon1024S) k (check64_toG Θ)

/-- **`HCheck`'s µ conjunct for `check64 Θ`** at `D = Dq`, `M = Mq`, from `GramInv` at the root
and `HCheck`'s ratio conjunct. -/
theorem hcheck_mu_check64 {Θ : Params64} {C : Choices} {δq : ℕ → ℚ}
    (k : Key64 C.x C.xn δq (check64 Θ)) (hg : GramInv k.raw.g00 k.raw.g10 k.raw.g11)
    (hD2 : ∀ i < 2048,
      |(linE (check64 Θ)).σs C δq k i / (linE (check64 Θ)).σt C δq k i - 1| ≤ Θ.Dq) :
    (∑ i ∈ Finset.range 2048, ∑ j ∈ Finset.range i,
        (linE (check64 Θ)).Kmat C δq k i j ^ 2 * (linE (check64 Θ)).σs C δq k j ^ 2 /
          (linE (check64 Θ)).σs C δq k i ^ 2) ≤ Θ.Mq :=
  hcheck_mu_check64G (S := params1024) (SP := falcon1024S) k (check64_toG Θ)
    (show (0 : ℝ) < σ1024 by norm_num [σ1024]) hg hD2

end FalconPrecision.Q64
