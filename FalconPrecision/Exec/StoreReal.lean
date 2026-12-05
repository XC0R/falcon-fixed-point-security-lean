/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.ExpandErr

/-! # The stored key tree is conjugate-symmetric, exactly

`CTree.realB` (`Exec.KeyCheck`): every stored factor at the conjugate position `cj` is the exact
`Cx.conjg` of the factor. It is a property of the computation `storeC P n k σq`, not of the key:
`storeC_realB` proves it for every size `2^(L+1)`, every `n`, `σq` and raw key `k` when `P.rm`
rounds odd-symmetrically, `rdiv (-n) d = -rdiv n d` for `d > 0` (`RMode.rdiv_neg`: ties to even,
ties away from zero), under two premises stated as decidable `Bool`s:
- `twConjN P.rc (64 + n) L`: the merge and split tables `twB`, `twsB` at levels `1..L` are
  conjugate-symmetric (level `0` needs only `Re ζ = 0`, true for every `rc`: `twB_re_zero`,
  `twsB_re_zero`);
- `P.dm = .direct → expandDivB P (64 + n) k`: in direct division every divisor, the real part of
  the Gram diagonal `g00` at every node of the computation, is nonzero (`invMul` needs nothing).

Every operation commutes with conjugation (`Cx.conjg_mul`, `Cx.conjg_half`, `Cx.conjg_divR`,
`Fx.lower_neg_eq`); `ConjSym L v` (`v (cj L o) = (v o).conjg`) holds for the FFT of an integer
polynomial (`fftC_sym`), the Gram matrix (`gramC_sym`), the splits (`splitC_sym`) and both roots
`D11` (`d11C_sym`, `ntruC_sym`). ePrint 2026/1531 has no counterpart: its precision analysis is
partly empirical (abstract item 2; §7.5, Figs. 7-8, pp. 40-41).

Not proved here: `realB` for `floor` or ties up (`rdiv` is not odd there: `⌊-1/2⌋ ≠ -⌊1/2⌋`; ties up
at a tie); that `twConjN` holds for any `rc`, `f`, `N` (kernel-checked instances are in
`test/ExecStoreReal.lean`); that `expandDivB` holds for a given key (`expandDivB_near` in
`Exec.TheoremB` proves it at 64 fraction bits, `n = 0`, under the premises of `expandC_near`;
`n > 0` is not proved); any other part of `check`. -/

@[expose] public section

namespace FalconPrecision.Exec

open FalconPrecision.Errors.FFTRec FalconPrecision.Errors.FFTReal

/-! ## Odd rounding -/

/-- Ties to even and ties away from zero are odd: `rdiv (-n) d = -rdiv n d` for `d > 0`. -/
theorem RMode.rdiv_neg {r : RMode} (hr : r = .halfEven ∨ r = .halfAway) (n : ℤ) {d : ℤ}
    (hd : 0 < d) : r.rdiv (-n) d = -r.rdiv n d := by
  have h0 := Int.emod_nonneg n hd.ne'
  have h1 := Int.emod_lt_of_pos n hd
  have hn := Int.emod_add_mul_ediv n d
  unfold RMode.rdiv
  rcases h0.eq_or_lt with hm | hm
  · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique hd).2
      (⟨by rw [mul_neg]; linarith, le_rfl, hd⟩ :
        (0 : ℤ) + d * -(n / d) = -n ∧ 0 ≤ (0 : ℤ) ∧ 0 < d)
    rw [e1, e2, ← hm]
    rcases hr with rfl | rfl <;> simp [RMode.pick, compareOfLessAndEq, hd]
  · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique hd).2
      (⟨by rw [mul_sub, mul_neg, mul_one]; linarith, by omega, by omega⟩ :
        d - n % d + d * (-(n / d) - 1) = -n ∧ 0 ≤ d - n % d ∧ d - n % d < d)
    rw [e1, e2]
    generalize n / d = q
    generalize n % d = m at hm h1 ⊢
    rcases hr with rfl | rfl <;> unfold compareOfLessAndEq <;> split_ifs <;>
      simp only [RMode.pick, RMode.tie, reduceCtorEq, ↓reduceIte] <;> (try split_ifs) <;> omega

section Ops

variable {f : ℕ} {r : RMode}

theorem Fx.neg_mul_eq (hr : r = .halfEven ∨ r = .halfAway) (a b : Fx f) :
    a.neg.mul r b = (a.mul r b).neg := by
  have h2 : (0 : ℤ) < 2 ^ f := by positivity
  change (⟨r.rdiv (-a.m * b.m) (2 ^ f)⟩ : Fx f) = ⟨-r.rdiv (a.m * b.m) (2 ^ f)⟩
  rw [neg_mul, RMode.rdiv_neg hr _ h2]

theorem Fx.mul_neg_eq (hr : r = .halfEven ∨ r = .halfAway) (a b : Fx f) :
    a.mul r b.neg = (a.mul r b).neg := by
  have h2 : (0 : ℤ) < 2 ^ f := by positivity
  change (⟨r.rdiv (a.m * -b.m) (2 ^ f)⟩ : Fx f) = ⟨-r.rdiv (a.m * b.m) (2 ^ f)⟩
  rw [mul_neg, RMode.rdiv_neg hr _ h2]

theorem Fx.neg_mul_neg_eq (a b : Fx f) : a.neg.mul r b.neg = a.mul r b := by
  change (⟨r.rdiv (-a.m * -b.m) (2 ^ f)⟩ : Fx f) = ⟨r.rdiv (a.m * b.m) (2 ^ f)⟩
  rw [neg_mul_neg]

theorem Fx.neg_neg_eq (a : Fx f) : a.neg.neg = a := by
  change (⟨- -a.m⟩ : Fx f) = a
  rw [neg_neg]

theorem Fx.neg_add_neg_eq (a b : Fx f) : a.neg.add b.neg = (a.add b).neg := by
  change (⟨-a.m + -b.m⟩ : Fx f) = ⟨-(a.m + b.m)⟩
  rw [neg_add]

theorem Fx.neg_sub_neg_eq (a b : Fx f) : a.neg.sub b.neg = (a.sub b).neg := by
  change (⟨-a.m - -b.m⟩ : Fx f) = ⟨-(a.m - b.m)⟩
  congr 1; ring

theorem Fx.half_neg_eq (hr : r = .halfEven ∨ r = .halfAway) (a : Fx f) :
    a.neg.half r = (a.half r).neg := by
  change (⟨r.rdiv (-a.m) 2⟩ : Fx f) = ⟨-r.rdiv a.m 2⟩
  rw [RMode.rdiv_neg hr a.m two_pos]

theorem Fx.div_neg_eq (hr : r = .halfEven ∨ r = .halfAway) (a b : Fx f) (hb : b.m ≠ 0) :
    a.neg.div r b = (a.div r b).neg := by
  unfold Fx.div
  split_ifs with h
  · change (⟨r.rdiv (-a.m * 2 ^ f) b.m⟩ : Fx f) = ⟨-r.rdiv (a.m * 2 ^ f) b.m⟩
    rw [neg_mul, RMode.rdiv_neg hr _ h]
  · change (⟨r.rdiv (-(-a.m * 2 ^ f)) (-b.m)⟩ : Fx f) = ⟨-r.rdiv (-(a.m * 2 ^ f)) (-b.m)⟩
    rw [neg_mul, RMode.rdiv_neg hr (-(a.m * 2 ^ f)) (by omega)]

theorem Fx.lower_neg_eq (hr : r = .halfEven ∨ r = .halfAway) (k : ℕ) (x : Fx (f + k)) :
    x.neg.lower r k = (x.lower r k).neg := by
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  change (⟨r.rdiv (-x.m) (2 ^ k)⟩ : Fx f) = ⟨-r.rdiv x.m (2 ^ k)⟩
  rw [RMode.rdiv_neg hr x.m h2]

theorem Cx.conjg_re (z : Cx f) : z.conjg.re = z.re := rfl

theorem Cx.conjg_conjg (z : Cx f) : z.conjg.conjg = z := by
  simp only [Cx.conjg, Fx.neg_neg_eq]

theorem Cx.conjg_eq_self {z : Cx f} : z.conjg = z ↔ z.im.m = 0 := by
  obtain ⟨re, ⟨m⟩⟩ := z
  simp only [Cx.conjg, Fx.neg, Cx.mk.injEq, Fx.mk.injEq, true_and]
  constructor <;> intro h <;> omega

theorem Cx.conjg_add (z w : Cx f) : z.conjg.add w.conjg = (z.add w).conjg := by
  simp only [Cx.add, Cx.conjg, Fx.neg_add_neg_eq]

theorem Cx.conjg_sub (z w : Cx f) : z.conjg.sub w.conjg = (z.sub w).conjg := by
  simp only [Cx.sub, Cx.conjg, Fx.neg_sub_neg_eq]

theorem Cx.conjg_mul (hr : r = .halfEven ∨ r = .halfAway) (z w : Cx f) :
    z.conjg.mul r w.conjg = (z.mul r w).conjg := by
  simp only [Cx.mul, Cx.conjg, Fx.mul_neg_eq hr, Fx.neg_mul_eq hr, Fx.neg_neg_eq,
    Fx.neg_add_neg_eq]

theorem Cx.conjg_half (hr : r = .halfEven ∨ r = .halfAway) (z : Cx f) :
    z.conjg.half r = (z.half r).conjg := by
  simp only [Cx.half, Cx.conjg, Fx.half_neg_eq hr]

theorem Cx.normSqR_conjg (z : Cx f) : z.conjg.normSqR r = z.normSqR r := by
  simp only [Cx.normSqR, Cx.conjg, Fx.neg_mul_neg_eq]

theorem Cx.conjg_divR (hr : r = .halfEven ∨ r = .halfAway) (dm : Cx.DivMode) (z : Cx f)
    (d : Fx f) (hd : dm = .direct → d.m ≠ 0) : z.conjg.divR r dm d = (z.divR r dm d).conjg := by
  cases dm
  · simp only [Cx.divR, Cx.conjg, Fx.div_neg_eq hr _ _ (hd rfl)]
  · simp only [Cx.divR, Cx.conjg, Fx.neg_mul_eq hr]

theorem Cx.divR_real (dm : Cx.DivMode) {z : Cx f} (d : Fx f) (hz : z.im.m = 0)
    (hd : dm = .direct → d.m ≠ 0) : (z.divR r dm d).im.m = 0 := by
  cases dm
  · change (z.im.div r d).m = 0
    unfold Fx.div
    split_ifs with h
    · change r.rdiv (z.im.m * 2 ^ f) d.m = 0
      rw [hz, zero_mul]
      exact RMode.rdiv_zero r h
    · change r.rdiv (-(z.im.m * 2 ^ f)) (-d.m) = 0
      rw [hz, zero_mul, neg_zero]
      exact RMode.rdiv_zero r (by have := hd rfl; omega)
  · change r.rdiv (z.im.m * _) (2 ^ f) = 0
    rw [hz, zero_mul]
    exact RMode.rdiv_zero r (by positivity)

theorem Cx.mul_re_zero {z w : Cx f} (hz : z.re.m = 0) (hw : w.im.m = 0) :
    (z.mul r w).re.m = 0 := by
  have h2 : (0 : ℤ) < 2 ^ f := by positivity
  change r.rdiv (z.re.m * w.re.m) (2 ^ f) - r.rdiv (z.im.m * w.im.m) (2 ^ f) = 0
  rw [hz, hw, zero_mul, mul_zero, RMode.rdiv_zero r h2, sub_zero]

theorem Cx.mul_im_zero {z w : Cx f} (hz : z.re.m = 0) (hw : w.re.m = 0) :
    (z.mul r w).im.m = 0 := by
  have h2 : (0 : ℤ) < 2 ^ f := by positivity
  change r.rdiv (z.re.m * w.im.m) (2 ^ f) + r.rdiv (z.im.m * w.re.m) (2 ^ f) = 0
  rw [hz, hw, zero_mul, mul_zero, RMode.rdiv_zero r h2, add_zero]

theorem Cx.sub_eq_conjg_add {u p : Cx f} (hu : u.im.m = 0) (hp : p.re.m = 0) :
    u.sub p = (u.add p).conjg := by
  simp only [Cx.sub, Cx.add, Cx.conjg, Fx.sub, Fx.add, Fx.neg, Cx.mk.injEq, Fx.mk.injEq]
  omega

end Ops

/-! ## Conjugate-symmetric vectors and tables -/

/-- `v` at the conjugate position is the conjugate of `v` (the `Cx` twin of `FFTReal.IsReal`). -/
def ConjSym {f : ℕ} (L : ℕ) (v : Out L → Cx f) : Prop := ∀ o, v (cj L o) = (v o).conjg

theorem ConjSym.conjg {f L : ℕ} {v : Out L → Cx f} (h : ConjSym L v) :
    ConjSym L fun o => (v o).conjg := fun o => by
  change (v (cj L o)).conjg = (v o).conjg.conjg
  rw [h o]

theorem conjSym_zero {f : ℕ} {v : Out 0 → Cx f} : ConjSym 0 v ↔ ∀ o, (v o).im.m = 0 := by
  refine forall_congr' fun o => ?_
  change v o = (v o).conjg ↔ _
  rw [eq_comm, Cx.conjg_eq_self]

theorem cj_succ_of_ne {L : ℕ} (hL : L ≠ 0) (o : Out L) (b : Bool) :
    cj (L + 1) (o, b) = (cj L o, b) := by
  change (cj L o, if L = 0 then !b else b) = (cj L o, b)
  simp only [hL, ↓reduceIte]

/-- The merge and split tables at levels `1..N` are conjugate-symmetric, exactly. A key of size
`2^(L+1)` needs `twConjN rc f L` but `twOkN rc (L + 1)` (`twOkN` counts levels `< N`). -/
def twConjN (rc : RMode) (f N : ℕ) : Bool :=
  (List.range N).all fun l =>
    let t := twB rc f (l + 1)
    let s := twsB rc f (l + 1)
    allOut (l + 1) fun o =>
      decide ((t (cj (l + 1) o)).c = (t o).c.conjg) && decide ((s (cj (l + 1) o)).c = (s o).c.conjg)

theorem twConjN_mono {rc : RMode} {f M N : ℕ} (h : twConjN rc f N = true) (hMN : M ≤ N) :
    twConjN rc f M = true := by
  simp only [twConjN, List.all_eq_true, List.mem_range] at h ⊢
  exact fun l hl => h l (by omega)

theorem twConjN_at {rc : RMode} {f N L : ℕ} (h : twConjN rc f N = true) (h0 : L ≠ 0)
    (hL : L ≤ N) (o : Out L) : (twB rc f L (cj L o)).c = (twB rc f L o).c.conjg ∧
      (twsB rc f L (cj L o)).c = (twsB rc f L o).c.conjg := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  simp only [twConjN, List.all_eq_true, List.mem_range, allOut_iff, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h l (by omega) o

theorem twB_re_zero (rc : RMode) (f : ℕ) (o : Out 0) : (twB rc f 0 o).c.re.m = 0 := by
  change rc.rdiv 0 (2 ^ 64) = 0
  exact RMode.rdiv_zero rc (by positivity)

theorem twsB_re_zero (rc : RMode) (f : ℕ) (o : Out 0) : (twsB rc f 0 o).c.re.m = 0 := by
  change rc.rdiv 0 (2 ^ (64 + 1)) = 0
  exact RMode.rdiv_zero rc (by positivity)

/-! ## The divisors -/

section Defs

variable (P : XChoices) (f : ℕ)

/-- One ffLDL⋆ step's divisors `(g00 o).re` nonzero, and the children's by `rec`. -/
def divStepB (L : ℕ) (g00 d11 : Out (L + 1) → Cx f)
    (rec : (Out L → Cx f) → (Out L → Cx f) → (Out L → Cx f) → Bool) : Bool :=
  let s0 := splitC P f L g00
  let s1 := splitC P f L d11
  allOut (L + 1) (fun o => decide ((g00 o).re.m ≠ 0)) &&
    rec s0.1 (fun o => (s0.2 o).conjg) s0.1 && rec s1.1 (fun o => (s1.2 o).conjg) s1.1

/-- Every divisor of `ldlC` nonzero. -/
def ldlDivB : (L : ℕ) → (g00 g10 g11 : Out L → Cx f) → Bool
  | 0, _, _, _ => true
  | L + 1, g00, g10, g11 => divStepB P f L g00 (d11C P f (L + 1) g00 g10 g11) (ldlDivB L)

/-- Every divisor of `expandC P f k` nonzero: the real parts of the Gram diagonals `g00` at every
node. -/
def expandDivB {L : ℕ} (k : RawKey (L + 1)) : Bool :=
  let gr := gramC P f k
  let d11 := match P.root with
    | .plain => d11C P f (L + 1) gr.1 gr.2.1 gr.2.2
    | .ntru => memo (L + 1) fun o => (Cx.ofInt (12289 ^ 2)).divR P.rm P.dm (gr.1 o).re
  divStepB P f L gr.1 d11 (ldlDivB P f L)

end Defs

/-! ## Every step keeps conjugate symmetry -/

variable {P : XChoices} {f : ℕ}

theorem divStepB_div {L : ℕ} {g00 d11 : Out (L + 1) → Cx f}
    {B : (Out L → Cx f) → (Out L → Cx f) → (Out L → Cx f) → Bool}
    (h : divStepB P f L g00 d11 B = true) (o : Out (L + 1)) : (g00 o).re.m ≠ 0 := by
  simp only [divStepB, Bool.and_eq_true, allOut_iff, decide_eq_true_eq] at h
  exact h.1.1 o

theorem fftC_succ (L : ℕ) (a : Fin (2 ^ (L + 1)) → ℤ) (o : Out L) (b : Bool) :
    fftC P f (L + 1) a (o, b) = if b then
      (fftC P f L (evensZ a) o).sub ((twB P.rc f L o).c.mul P.rm (fftC P f L (oddsZ a) o))
    else (fftC P f L (evensZ a) o).add ((twB P.rc f L o).c.mul P.rm (fftC P f L (oddsZ a) o)) := by
  simp only [fftC]
  erw [memo_eq]

/-- For `P.rm` ties to even or away and tables `twConjN P.rc f N`, the FFT of an integer
polynomial of size `2^L`, `L ≤ N + 1`, is conjugate-symmetric. -/
theorem fftC_sym (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {N : ℕ}
    (ht : twConjN P.rc f N = true) :
    ∀ (L : ℕ), L ≤ N + 1 → ∀ a : Fin (2 ^ L) → ℤ, ConjSym L (fftC P f L a)
  | 0, _, _ => conjSym_zero.2 fun _ => rfl
  | L + 1, hL, a => by
    have hu := fftC_sym hr ht L (by omega) (evensZ a)
    have hv := fftC_sym hr ht L (by omega) (oddsZ a)
    intro x
    obtain ⟨o, b⟩ := (x : Out L × Bool)
    rcases Nat.eq_zero_or_pos L with rfl | hL0
    · have hp := Cx.mul_re_zero (r := P.rm) (twB_re_zero P.rc f o) (conjSym_zero.1 hv o)
      have e := Cx.sub_eq_conjg_add (conjSym_zero.1 hu o) hp
      change fftC P f (0 + 1) a (o, !b) = _
      rw [fftC_succ, fftC_succ]
      cases b
      · exact e
      · exact ((congrArg Cx.conjg e).trans (Cx.conjg_conjg _)).symm
    · rw [cj_succ_of_ne hL0.ne', fftC_succ, fftC_succ, hu o, hv o,
        (twConjN_at ht hL0.ne' (by omega) o).1, Cx.conjg_mul hr]
      cases b
      · exact Cx.conjg_add _ _
      · exact Cx.conjg_sub _ _

/-- For `P.rm` ties to even or away and tables `twConjN P.rc f N`, the Gram matrix of a raw key
of size `2^L`, `L ≤ N + 1`, is conjugate-symmetric. -/
theorem gramC_sym (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {N L : ℕ}
    (ht : twConjN P.rc f N = true) (hL : L ≤ N + 1) (k : RawKey L) :
    ConjSym L (gramC P f k).1 ∧ ConjSym L (gramC P f k).2.1 ∧ ConjSym L (gramC P f k).2.2 := by
  have hf := fftC_sym hr ht L hL k.f
  have hg := fftC_sym hr ht L hL k.g
  have hF := fftC_sym hr ht L hL k.F
  have hG := fftC_sym hr ht L hL k.G
  simp only [gramC, memo_eq]
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_⟩ <;> beta_reduce
  · rw [hg o, hf o, Cx.normSqR_conjg, Cx.normSqR_conjg]
    exact (Cx.conjg_eq_self.2 (add_zero (0 : ℤ))).symm
  · rw [hG o, hg o, hF o, hf o, Cx.conjg_mul hr, Cx.conjg_mul hr, Cx.conjg_add]
  · rw [hG o, hF o, Cx.normSqR_conjg, Cx.normSqR_conjg]
    exact (Cx.conjg_eq_self.2 (add_zero (0 : ℤ))).symm

/-- For `P.rm` ties to even or away and tables `twConjN P.rc f N`, `L ≤ N`, `splitfft` of a
conjugate-symmetric vector is conjugate-symmetric. -/
theorem splitC_sym (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {N L : ℕ}
    (ht : twConjN P.rc f N = true) (hL : L ≤ N) {t : Out (L + 1) → Cx f}
    (h : ConjSym (L + 1) t) : ConjSym L (splitC P f L t).1 ∧ ConjSym L (splitC P f L t).2 := by
  simp only [splitC, memo_eq]
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · refine ⟨conjSym_zero.2 fun o => ?_, conjSym_zero.2 fun o => ?_⟩
    · have e : t (o, true) = (t (o, false)).conjg := h (o, false)
      change (((t (o, false)).add (t (o, true))).half P.rm).im.m = 0
      rw [e]
      change P.rm.rdiv ((t (o, false)).im.m + -(t (o, false)).im.m) 2 = 0
      rw [add_neg_cancel]
      exact RMode.rdiv_zero _ two_pos
    · have e : t (o, true) = (t (o, false)).conjg := h (o, false)
      change ((twsB P.rc f 0 o).c.mul P.rm ((t (o, false)).sub (t (o, true)))).im.m = 0
      rw [e]
      exact Cx.mul_im_zero (twsB_re_zero P.rc f o) (sub_self _)
  · have hc : ∀ (o : Out L) (b : Bool), t (cj L o, b) = (t (o, b)).conjg := fun o b => by
      rw [← cj_succ_of_ne hL0.ne']
      exact h (o, b)
    refine ⟨fun o => ?_, fun o => ?_⟩
    · change ((t (cj L o, false)).add (t (cj L o, true))).half P.rm =
        (((t (o, false)).add (t (o, true))).half P.rm).conjg
      rw [hc, hc, Cx.conjg_add, Cx.conjg_half hr]
    · change (twsB P.rc f L (cj L o)).c.mul P.rm ((t (cj L o, false)).sub (t (cj L o, true))) =
        ((twsB P.rc f L o).c.mul P.rm ((t (o, false)).sub (t (o, true)))).conjg
      rw [hc, hc, Cx.conjg_sub, (twConjN_at ht hL0.ne' hL o).2, Cx.conjg_mul hr]

/-- `D11 = g11 - |g10|²/g00` of conjugate-symmetric inputs is conjugate-symmetric (every
`P.rm`; in direct division every `(g00 o).re` nonzero). -/
theorem d11C_sym {L : ℕ} {g00 g10 g11 : Out L → Cx f}
    (h00 : ConjSym L g00) (h10 : ConjSym L g10) (h11 : ConjSym L g11)
    (hd : P.dm = .direct → ∀ o, (g00 o).re.m ≠ 0) : ConjSym L (d11C P f L g00 g10 g11) := by
  simp only [d11C, memo_eq]
  intro o
  beta_reduce
  rw [h00 o, h10 o, h11 o, Cx.normSqR_conjg, Cx.conjg_re, ← Cx.conjg_sub,
    Cx.conjg_eq_self.2 (Cx.divR_real (r := P.rm) P.dm _ rfl fun h => hd h o)]

/-- `D11 = z/g00` (the NTRU root, `z = q²`) of a real `z` and a conjugate-symmetric `g00` is
conjugate-symmetric (every `P.rm`; in direct division every `(g00 o).re` nonzero). -/
theorem ntruC_sym {L : ℕ} {g00 : Out L → Cx f} {z : Cx f} (h00 : ConjSym L g00)
    (hz : z.im.m = 0) (hd : P.dm = .direct → ∀ o, (g00 o).re.m ≠ 0) :
    ConjSym L fun o => z.divR P.rm P.dm (g00 o).re := fun o => by
  change z.divR P.rm P.dm (g00 (cj L o)).re = (z.divR P.rm P.dm (g00 o).re).conjg
  rw [h00 o, Cx.conjg_re]
  exact (Cx.conjg_eq_self.2 (Cx.divR_real (r := P.rm) P.dm _ hz fun h => hd h o)).symm

/-- For `P.rm` ties to even or away, tables `twConjN P.rc f N`, `L ≤ N`, in direct division
nonzero divisors (`divStepB`), and children `rec` that keep `realB` on conjugate-symmetric inputs
(`hrec`), one ffLDL⋆ step on conjugate-symmetric inputs stores conjugate-symmetric factors. -/
theorem ldlStepC_realB (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {N L : ℕ}
    (ht : twConjN P.rc f N = true) (hL : L ≤ N) {g00 g10 d11 : Out (L + 1) → Cx f}
    {rec : (Out L → Cx f) → (Out L → Cx f) → (Out L → Cx f) → CTree f L}
    {B : (Out L → Cx f) → (Out L → Cx f) → (Out L → Cx f) → Bool}
    (h00 : ConjSym (L + 1) g00) (h10 : ConjSym (L + 1) g10) (h11 : ConjSym (L + 1) d11)
    (hd : P.dm = .direct → divStepB P f L g00 d11 B = true)
    (hrec : ∀ a b, ConjSym L a → ConjSym L b → (P.dm = .direct → B a b a = true) →
      (rec a b a).realB = true) :
    (ldlStepC P f L g00 g10 d11 rec).realB = true := by
  have hs0 := splitC_sym hr ht hL h00
  have hs1 := splitC_sym hr ht hL h11
  have hdB : P.dm = .direct → _ := fun h => by
    have := hd h
    simp only [divStepB, Bool.and_eq_true] at this
    exact this
  simp only [ldlStepC, CTree.realB, Bool.and_eq_true, allOut_iff, decide_eq_true_eq, memo_eq]
  refine ⟨⟨fun o => ?_, hrec _ _ hs0.1 hs0.2.conjg fun h => (hdB h).1.2⟩,
    hrec _ _ hs1.1 hs1.2.conjg fun h => (hdB h).2⟩
  rw [h10 o, h00 o, Cx.conjg_re]
  exact Cx.conjg_divR hr _ _ _ fun h => divStepB_div (hd h) o

/-- For `P.rm` ties to even or away, tables `twConjN P.rc f N`, and in direct division nonzero
divisors (`ldlDivB`), ffLDL⋆ on conjugate-symmetric inputs of size `2^L`, `L ≤ N + 1`, stores
conjugate-symmetric factors. -/
theorem ldlC_realB (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {N : ℕ}
    (ht : twConjN P.rc f N = true) (σq : ℚ) :
    ∀ (L : ℕ), L ≤ N + 1 → ∀ (g00 g10 g11 : Out L → Cx f), ConjSym L g00 → ConjSym L g10 →
      ConjSym L g11 → (P.dm = .direct → ldlDivB P f L g00 g10 g11 = true) →
      (ldlC P f L g00 g10 g11 σq).realB = true
  | 0, _, _, _, _, _, _, _, _ => rfl
  | L + 1, hL, g00, g10, g11, h00, h10, h11, hd => by
    have hd' : P.dm = .direct →
        divStepB P f L g00 (d11C P f (L + 1) g00 g10 g11) (ldlDivB P f L) = true := hd
    simp only [ldlC]
    exact ldlStepC_realB hr ht (by omega) h00 h10
      (d11C_sym h00 h10 h11 fun h => divStepB_div (hd' h)) hd'
      fun a b ha hb hab => ldlC_realB hr ht σq L (by omega) a b a ha hb ha hab

/-- Key expansion at `f` fraction bits stores conjugate-symmetric factors, for `P.rm` ties to even
or away, tables `twConjN P.rc f L` and, in direct division, nonzero divisors (`expandDivB`). -/
theorem expandC_realB (hr : P.rm = .halfEven ∨ P.rm = .halfAway) {L : ℕ}
    (ht : twConjN P.rc f L = true) (k : RawKey (L + 1)) (σq : ℚ)
    (hd : P.dm = .direct → expandDivB P f k = true) : (expandC P f k σq).realB = true := by
  obtain ⟨h00, h10, h11⟩ := gramC_sym hr ht le_rfl k
  have hrec : ∀ a b, ConjSym L a → ConjSym L b → (P.dm = .direct → ldlDivB P f L a b a = true) →
      (ldlC P f L a b a σq).realB = true :=
    fun a b ha hb hab => ldlC_realB hr ht σq L (by omega) a b a ha hb ha hab
  cases hroot : P.root <;> simp only [expandDivB, hroot, memo_eq] at hd <;>
    simp only [expandC, hroot, memo_eq]
  · exact ldlStepC_realB hr ht le_rfl h00 h10
      (d11C_sym h00 h10 h11 fun h => divStepB_div (hd h)) hd hrec
  · exact ldlStepC_realB hr ht le_rfl h00 h10
      (ntruC_sym h00 rfl fun h => divStepB_div (hd h)) hd hrec

/-- For `r` ties to even or away, rounding every stored value from `f + n` to `f` fraction bits
keeps `realB`. -/
theorem CTree.realB_lower {r : RMode} (hr : r = .halfEven ∨ r = .halfAway) {f : ℕ} (n : ℕ) :
    ∀ {L : ℕ} (T : CTree (f + n) L), T.realB = true → (T.lower r n).realB = true
  | _, .leaf _, _ => rfl
  | _, .node ℓ T0 T1, h => by
    simp only [CTree.realB, CTree.lower, Bool.and_eq_true, allOut_iff, decide_eq_true_eq] at h ⊢
    refine ⟨⟨fun o => ?_, realB_lower hr n T0 h.1.2⟩, realB_lower hr n T1 h.2⟩
    rw [h.1.1 o]
    simp only [Cx.conjg, Fx.lower_neg_eq hr]

/-- **The stored tree is conjugate-symmetric** (`CTree.realB`, one of `check`'s tests), for every
raw key `k` of size `2^(L+1)`, every `n` and `σq`, when `P.rm` is ties to even or ties away from
zero, the tables `twB P.rc (64 + n)`, `twsB P.rc (64 + n)` at levels `1..L` are
conjugate-symmetric (`twConjN`), and, in direct division, every divisor of the expansion is
nonzero (`expandDivB`). Falcon-512: `L = 8`; Falcon-1024: `L = 9`. -/
theorem storeC_realB (P : XChoices) (n : ℕ) {L : ℕ} (k : RawKey (L + 1)) (σq : ℚ)
    (hr : P.rm = .halfEven ∨ P.rm = .halfAway) (ht : twConjN P.rc (64 + n) L = true)
    (hd : P.dm = .direct → expandDivB P (64 + n) k = true) : (storeC P n k σq).realB = true :=
  CTree.realB_lower hr n _ (expandC_realB hr ht k σq hd)

end FalconPrecision.Exec
