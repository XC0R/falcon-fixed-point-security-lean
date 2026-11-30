/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Q64.Mu
public import FalconPrecision.Exec.SignFast

/-! # The extended key check at Falcon-1024

`check64 Θ : Q64.Check64` decides, for a raw key, on the ball expansion
`expandB P (64 + n) k σ1024q` (its node Gram balls `expandGB`) and its lowering
`storeB P n k σ1024q`, with the numerals `Θ` (`Params64`): the numerals themselves (`k0B`);
every lowered leaf ball `b` has `lb(b) > 0` and `r ≤ Dq·lb(b)` (`kdB`); `γ*↑·S↑ ≤ s²` and
`γ*↑·S↑ ≤ Mq` (`kmuB`); `σmax²·R↑ < r̄²` and `(1 + s)²·R↑ ≤ Bq` (`krB`). Here
`ub(b) = nUB(c) + r`, `lb(b) = Re c − r`, every rational sum is exact or rounded up by `up 200` and
every root is bounded by `sqrtUB 200`. A `Key64 … (check64 Θ)` also passes `check1024` (through
its `SampKey1024` part); `check64` does not repeat it.

The data are computed once per key (`keyD`: `leafD`, `muPass`, `rootOf`, `epsQ`), the scalars from
them (`sUp`, `gammaUp`, `rootUp`, `lvTerms`, `rUp`). `check64Fast` computes the same on arrays
(`passA`, `keyDA`, as `ldlBA`, `expandBA`): `check64Fast_eq`. That a key passes `check64` is not
proved for any key; what the computed numbers bound is `Q64.check64_sound`. The size-generic form
is `check64G` (`Exec.Check64G`, `check64_eqG`), with the Falcon-512 instance `check64_512`. -/

@[expose] public section

namespace FalconPrecision.Exec

open FalconPrecision.Errors.FFTRec

/-! ## Parameters and constants -/

/-- The numerals of the extended check. -/
structure Params64 where
  /-- The leaf-ratio threshold. -/
  Dq : ℚ
  /-- A bound of `√µ` of the key. -/
  s : ℚ
  /-- A bound of every offset `|r|`. -/
  rbar : ℚ
  /-- The bound of the `µ` sum. -/
  Mq : ℚ
  /-- The bound of the offset energy. -/
  Bq : ℚ
  deriving Repr

/-- `σ1024q²`. -/
def σ2q : ℚ := σ1024q ^ 2

/-- `√2·2⁻⁶⁴` (one complex product), as `sqrt2Q`. -/
def ρq : ℚ := sqrt2Q / 2 ^ 64

/-- `√2·2⁻⁶⁵` (one halving or division by `q`), as `sqrt2Q`. -/
def ρhq : ℚ := sqrt2Q / 2 ^ 65

/-- `n(q − 1)` at `n = 1024`. -/
def chatQ : ℚ := 1024 * 12288

/-- The smallest stored leaf (SamplerZ's `σmin` at Falcon-1024). -/
def σminQ : ℚ := falcon1024S.σmin

/-- The largest stored leaf (SamplerZ's `σmax`). -/
def σmaxQ : ℚ := falcon1024S.σmax

/-- The signer choices of `fftW` at key-expansion choices `P`, words unreduced (the other fields do
not enter `fftW`). -/
def cOf (P : XChoices) : Choices :=
  { x := P, xn := 0, target := .scaleFirst, qinv := .w77, word := none, rchk := none,
    salt := .reused, cap := 1, beta2 := 0, infB := none, samp := ⟨.plain, false, .b72⟩ }

/-- `c` over the values of `p` at every position. -/
def foldOut {A : Type} (c : A → A → A) : (L : ℕ) → (Out L → A) → A
  | 0, p => p ()
  | L + 1, p => foldOut c L fun o =>
      c (p (show Out L × Bool from (o, false))) (p (show Out L × Bool from (o, true)))

/-! ## Node data -/

/-- Data of a node (or of all nodes of a depth): every radius known and every `lb(D11)` positive
(`ok`), `Σ up(rad²·ub(D00)/lb(D11))` (`s`), the maxima of `ub(D00)`, `ub(D11)`, `‖ℓ̃‖`,
`ub(D00)·‖ℓ̃‖²` (`u00`, `u11`, `lam`, `z`), `max up(mσ²/lb(D11))` (`iw`), `up(lam²·iw)` (`liw`);
over a depth `s`, `iw`, `liw` are summed. -/
structure NodeD where
  ok : Bool
  s : ℚ
  u00 : ℚ
  u11 : ℚ
  lam : ℚ
  z : ℚ
  iw : ℚ
  liw : ℚ
  deriving Repr, Inhabited

/-- A failed slot. -/
def NodeD.bad : NodeD := ⟨false, 0, 0, 0, 0, 0, 0, 0⟩

/-- Two slots of a node. -/
def NodeD.join (a b : NodeD) : NodeD :=
  ⟨a.ok && b.ok, a.s + b.s, max a.u00 b.u00, max a.u11 b.u11, max a.lam b.lam, max a.z b.z,
    max a.iw b.iw, 0⟩

/-- Two nodes of a depth. -/
def NodeD.add (a b : NodeD) : NodeD :=
  ⟨a.ok && b.ok, a.s + b.s, max a.u00 b.u00, max a.u11 b.u11, max a.lam b.lam, max a.z b.z,
    a.iw + b.iw, a.liw + b.liw⟩

/-- One slot of a node of `m` slots: the lowered factor ball `ℓ`, the Gram balls `(D00, D11)`. -/
def slotD {f : ℕ} (m : ℕ) (ℓ : CB 64) (g : CB f × CB f) : NodeD :=
  match ℓ.r, g.1.r, g.2.r with
  | some r, some r0, some r1 =>
    let u0 := g.1.c.nUB + r0
    let lo := g.2.c.re.toRat - r1
    if 0 < lo then
      ⟨true, up 200 (r ^ 2 * u0 / lo), u0, g.2.c.nUB + r1, ℓ.c.nUB, u0 * ℓ.c.nUB ^ 2,
        up 200 (m * σ2q / lo), 0⟩
    else NodeD.bad
  | _, _, _ => NodeD.bad

/-- A node of `2^L` slots. -/
def nodeD {f : ℕ} (L : ℕ) (ℓ : Out L → CB 64) (g : Out L → CB f × CB f) : NodeD :=
  let a := foldOut NodeD.join L fun o => slotD (2 ^ L) (ℓ o) (g o)
  { a with liw := up 200 (a.lam ^ 2 * a.iw) }

/-- The node data by depth (entry `d`: the nodes at depth `d`) of a lowered tree and its node Gram
balls. -/
def muPass {f : ℕ} : {L : ℕ} → BTree 64 L → GTree (CB f × CB f) L → List NodeD
  | _, .leaf _, .leaf _ => []
  | _, @BTree.node _ L ℓ T0 T1, .node g G0 G1 =>
    nodeD (L + 1) ℓ g :: List.zipWith NodeD.add (muPass T0 G0) (muPass T1 G1)

/-! ## Leaf data -/

/-- A lowered leaf ball: radius known and `lb > 0`, and `r/lb`. -/
def leafOf {f : ℕ} (b : CB f) : Bool × ℚ :=
  match b.r with
  | some r => if 0 < b.c.re.toRat - r then (true, r / (b.c.re.toRat - r)) else (false, 0)
  | none => (false, 0)

/-- Two sets of leaves. -/
def leafJoin (a b : Bool × ℚ) : Bool × ℚ := (a.1 && b.1, max a.2 b.2)

/-- Every leaf ball has a known radius and `lb > 0`, and the maximum of `r/lb`. -/
def leafD {f : ℕ} : {L : ℕ} → BTree f L → Bool × ℚ
  | _, .leaf b => leafOf b
  | _, .node _ T0 T1 => leafJoin (leafD T0) (leafD T1)

/-! ## Root data -/

/-- Data of the root slots: every radius known (`ok`), the maxima of `λ_o` (`lmax`),
`up(λ_o(eF_o² + ef_o²))` (`le`), `ub(F̂_o)`, `ub(f̂_o)` (`mF`, `mf`), `eF_o`, `ef_o`. -/
structure RootD where
  ok : Bool
  lmax : ℚ
  le : ℚ
  mF : ℚ
  mf : ℚ
  eF : ℚ
  ef : ℚ
  deriving Repr, Inhabited

/-- A failed slot. -/
def RootD.bad : RootD := ⟨false, 0, 0, 0, 0, 0, 0⟩

/-- Two root slots. -/
def RootD.join (a b : RootD) : RootD :=
  ⟨a.ok && b.ok, max a.lmax b.lmax, max a.le b.le, max a.mF b.mF, max a.mf b.mf, max a.eF b.eF,
    max a.ef b.ef⟩

/-- `|x − c| + r`, the root by `sqrtUB 200`. -/
def errQ {f : ℕ} (x : Cx 64) (b : CB f) (r : ℚ) : ℚ :=
  sqrtUB 200 ((x.re.toRat - b.c.re.toRat) ^ 2 + (x.im.toRat - b.c.im.toRat) ^ 2) + r

/-- One root slot: Gram balls `g00`, `g10`, `g11`, FFT balls of `F`, `f` and the computed FFTs. -/
def rootSlot {f : ℕ} (a00 a10 a11 bF bf : CB f) (xF xf : Cx 64) : RootD :=
  match a00.r, a10.r, a11.r, bF.r, bf.r with
  | some r0, some r1, some r2, some rF, some rf =>
    let A := a00.c.nUB + r0
    let B := a11.c.nUB + r2
    let Cc := a10.c.nUB + r1
    let lam := up 200 ((A + B) / 2 + sqrtUB 200 (up 200 (((A - B) / 2) ^ 2 + Cc ^ 2)))
    let eF := errQ xF bF rF
    let ef := errQ xf bf rf
    ⟨true, lam, up 200 (lam * (eF ^ 2 + ef ^ 2)), bF.c.nUB + rF, bf.c.nUB + rf, eF, ef⟩
  | _, _, _, _, _ => RootD.bad

/-- The root data. -/
def rootOf {f : ℕ} (L : ℕ) (gr : (Out L → CB f) × (Out L → CB f) × (Out L → CB f))
    (bF bf : Out L → CB f) (xF xf : Out L → Cx 64) : RootD :=
  foldOut RootD.join L fun o =>
    rootSlot (gr.1 o) (gr.2.1 o) (gr.2.2 o) (bF o) (bf o) (xF o) (xf o)

/-- `|q·q̃ − 1|` for the stored `q̃ = qinv rm`. -/
def epsQ (rm : RMode) : ℚ := |12289 * (Cx.qinv rm).toRat - 1|

/-! ## The data of a key -/

/-- The data of a key: leaves, nodes by depth, root slots, `|q·q̃ − 1|`. -/
structure KeyD where
  leaf : Bool × ℚ
  nodes : List NodeD
  root : RootD
  eq : ℚ

variable (P : XChoices) (n : ℕ)

/-- The data of a key on `storeB P n k σ1024q`, `expandGB P (64 + n) k`, `gramB`, `fftB` and
`fftW (cOf P)`. -/
def keyD (k : RawKey 10) : KeyD :=
  let T := storeB P n k σ1024q
  ⟨leafD T, muPass T (expandGB P (64 + n) k),
    rootOf 10 (gramB P (64 + n) k) (fftB P (64 + n) 10 k.F) (fftB P (64 + n) 10 k.f)
      (fftW (cOf P) 10 k.F) (fftW (cOf P) 10 k.f), epsQ P.rm⟩

/-! ## The scalars -/

/-- `S↑`: the sum over all nodes. -/
def sUp (D : KeyD) : ℚ := (D.nodes.map NodeD.s).sum

/-- `γ*↑ = ((1 + Dq)(1 + s)/(1 − Dq))²`. -/
def gammaUp (Θ : Params64) : ℚ := ((1 + Θ.Dq) * (1 + Θ.s) / (1 - Θ.Dq)) ^ 2

/-- `a_L = (1 + δ)^L·L·δ`. -/
def aLF (L : ℕ) : ℚ := up 200 ((1 + δtw) ^ L * L * δtw)

/-- `b_L = (1 + δ)^L·2^{L/2}·ρ·Σ_{i<L} 2^{i/2}`. -/
def bLF (L : ℕ) : ℚ :=
  up 200 ((1 + δtw) ^ L * sqrtUB 200 (2 ^ L) * ρq *
    ((List.range L).map fun i => sqrtUB 200 (2 ^ i)).sum)

/-- `Q_w = (1 + εq)(a₁₀Ĉ + b₁₀) + εqĈ + q√n·ρh`. -/
def qW (εq : ℚ) : ℚ :=
  up 200 ((1 + εq) * (aLF 10 * chatQ + bLF 10) + εq * chatQ + 12289 * 32 * ρhq)

/-- `W̄ = (Ĉ + Q_w)/q`. -/
def wBar (εq : ℚ) : ℚ := up 200 ((chatQ + qW εq) / 12289)

/-- `Root = [Q_w + √(max λ(eF² + ef²))·W̄ + √(max λ·2n)·ρ]/√(nσ²)`. -/
def rootUp (D : KeyD) : ℚ :=
  up 200 ((qW D.eq + sqrtUB 200 D.root.le * wBar D.eq +
    sqrtUB 200 (D.root.lmax * 2048) * ρq) / (32 * σ1024q))

/-- `Δ₀`. -/
def delta0 (D : KeyD) : ℚ :=
  sqrtUB 200 (up 200 ((D.root.mF * qW D.eq / 12289 + D.root.eF * wBar D.eq + 32 * ρq) ^ 2 +
    (D.root.mf * qW D.eq / 12289 + D.root.ef * wBar D.eq + 32 * ρq) ^ 2))

/-- `E₀ = (maxF² + maxf²)Ĉ²/q²`. -/
def e0 (D : KeyD) : ℚ := up 200 ((D.root.mF ^ 2 + D.root.mf ^ 2) * chatQ ^ 2 / 12289 ^ 2)

/-- `T1₀ = maxf²Ĉ²/q²`. -/
def t10 (D : KeyD) : ℚ := up 200 (D.root.mf ^ 2 * chatQ ^ 2 / 12289 ^ 2)

/-- The depth terms `ℓv_d`, from depth `d` on, given `E_d`, `T1_d`, `Δ_d` and the node data of
depths `d, d + 1, …`. -/
def lvTerms (Θ : Params64) : ℕ → List NodeD → ℚ → ℚ → ℚ → List ℚ
  | _, [], _, _, _ => []
  | d, v :: vs, E, T1, Δ =>
    let m : ℚ := 2 ^ (10 - d)
    let cnt : ℚ := 2 ^ d
    let cO := ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * m * (83 / 2 + Θ.rbar) ^ 2 / σminQ ^ 2
    let On := sqrtUB 200 (up 200 (cO * v.liw))
    let O := sqrtUB 200 (up 200 (cO * v.iw))
    let W := up 200 (max v.u00 v.u11 / (m * σ2q))
    let W0 := up 200 (v.u00 / (m * σ2q))
    let Z := up 200 (v.z / (m * σ2q))
    let Ep := up 200 ((sqrtUB 200 E + On) ^ 2)
    let Mg := up 200 (aLF (10 - d) * (sqrtUB 200 T1 + O) + sqrtUB 200 cnt * bLF (10 - d))
    let sn := sqrtUB 200 (cnt * m)
    let Δ' := up 200 ((2 + v.lam) * Δ + v.lam * Mg + sn * ρq)
    let X := up 200 (sqrtUB 200 Ep + Δ')
    let lv := up 200 (sqrtUB 200 (up 200 (4 * W * δtw ^ 2 * X ^ 2)) +
      sqrtUB 200 (up 200 (2 * W * cnt * m * (ρhq + ρq) ^ 2)) +
      sqrtUB 200 (up 200 (W0 * cnt * m * ρq ^ 2)) + sqrtUB 200 Z * Mg)
    lv :: lvTerms Θ (d + 1) vs (Ep / 2) (Ep / 2)
      (up 200 (Δ' * sqrt2Q / 2 + sn * (ρhq + ρq) + sqrt2Q * δtw * X))

/-- `R↑ = κ²(Root + Σ_d ℓv_d)²`, `κ = 1/((1 − Dq)(1 − s))`. -/
def rUp (Θ : Params64) (D : KeyD) : ℚ :=
  up 200 ((1 / ((1 - Θ.Dq) * (1 - Θ.s))) ^ 2 *
    (rootUp D + (lvTerms Θ 0 D.nodes (e0 D) (t10 D) (delta0 D)).sum) ^ 2)

/-! ## The check -/

/-- The numerals: `Dq < 1/2`, `0 ≤ s < 1/2`, `0 < r̄`. -/
def k0B (Θ : Params64) : Bool :=
  decide (Θ.Dq < 1 / 2) && decide (0 ≤ Θ.s) && decide (Θ.s < 1 / 2) && decide (0 < Θ.rbar)

/-- Every leaf ball: `lb > 0` and `r/lb ≤ Dq`. -/
def kdB (Θ : Params64) (D : KeyD) : Bool := D.leaf.1 && decide (D.leaf.2 ≤ Θ.Dq)

/-- Every node slot bounded, `γ*↑·S↑ ≤ s²`, `γ*↑·S↑ ≤ Mq`. -/
def kmuB (Θ : Params64) (D : KeyD) : Bool :=
  D.nodes.all NodeD.ok && decide (gammaUp Θ * sUp D ≤ Θ.s ^ 2) &&
    decide (gammaUp Θ * sUp D ≤ Θ.Mq)

/-- Every root slot bounded, `σmax²·R↑ < r̄²`, `(1 + s)²·R↑ ≤ Bq`. -/
def krB (Θ : Params64) (D : KeyD) : Bool :=
  D.root.ok && decide (σmaxQ ^ 2 * rUp Θ D < Θ.rbar ^ 2) && decide ((1 + Θ.s) ^ 2 * rUp Θ D ≤ Θ.Bq)

/-- All four. -/
def acceptB (Θ : Params64) (D : KeyD) : Bool := k0B Θ && kdB Θ D && kmuB Θ D && krB Θ D

/-- **The extended key check at Falcon-1024.** -/
def check64 (Θ : Params64) : Q64.Check64 := fun P n k => acceptB Θ (keyD P n k)

/-! ## Array version -/

/-- The leaf data and the node data by depth. -/
abbrev PassD : Type := (Bool × ℚ) × List NodeD

/-- One node of the pass on arrays (as `ldlStepBA`), children by `rec`. -/
def passStepA (L : ℕ) (g00 g10 d11 : Array (CB (64 + n)))
    (rec : Array (CB (64 + n)) → Array (CB (64 + n)) → Array (CB (64 + n)) → PassD) : PassD :=
  let ℓ := toArr (L + 1) fun o =>
    (CB.divR P.rm P.dm (ofArr (L + 1) g10 o) (ofArr (L + 1) g00 o)).lower P.rm n
  let s0 := splitBA P (64 + n) L g00
  let s1 := splitBA P (64 + n) L d11
  let r0 := rec s0.1 (toArr L fun o => (ofArr L s0.2 o).conjg) s0.1
  let r1 := rec s1.1 (toArr L fun o => (ofArr L s1.2 o).conjg) s1.1
  (leafJoin r0.1 r1.1,
    nodeD (L + 1) (ofArr (L + 1) ℓ) (fun o => (ofArr (L + 1) g00 o, ofArr (L + 1) d11 o)) ::
      List.zipWith NodeD.add r0.2 r1.2)

/-- The pass on arrays (as `ldlBA`, leaves at `σ1024q`). -/
def passA : (L : ℕ) → (g00 g10 g11 : Array (CB (64 + n))) → PassD
  | 0, g00, _, _ => (leafOf ((CB.leaf P.rm P.rc σ1024q (ofArr 0 g00 ())).lower P.rm n), [])
  | L + 1, g00, g10, g11 =>
    passStepA P n L g00 g10 (d11BA P (64 + n) (L + 1) g00 g10 g11) fun a b c => passA L a b c

/-- `keyD` on arrays (as `expandBA`). -/
def keyDA (k : RawKey 10) : KeyD :=
  let gr := gramBA P (64 + n) k
  let p := passStepA P n 9 gr.1 gr.2.1 (rootBA P (64 + n) gr 10) fun a b c => passA P n 9 a b c
  ⟨p.1, p.2,
    rootOf 10 (ofArr 10 gr.1, ofArr 10 gr.2.1, ofArr 10 gr.2.2)
      (ofArr 10 (fftBA P (64 + n) 10 k.F)) (ofArr 10 (fftBA P (64 + n) 10 k.f))
      (ofArr 10 (fftWA (cOf P) 10 k.F)) (ofArr 10 (fftWA (cOf P) 10 k.f)), epsQ P.rm⟩

/-- `check64` on the array version. -/
def check64Fast (Θ : Params64) : Q64.Check64 := fun P n k => acceptB Θ (keyDA P n k)

theorem passA_eq : ∀ (L : ℕ) (g00 g10 g11 : Array (CB (64 + n))),
    passA P n L g00 g10 g11 =
      (leafD ((ldlB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11) σ1024q).lower P.rm n),
        muPass ((ldlB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11) σ1024q).lower P.rm n)
          (ldlGB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11)))
  | 0, _, _, _ => rfl
  | L + 1, g00, g10, g11 => by
    simp only [passA, passStepA, passA_eq L, ldlB, ldlStepB, ldlGB, BTree.lower, leafD, muPass,
      splitBA, splitB, d11BA, d11B, ofArr_toArr, ofArr_twsBA, memo_eq]

theorem keyDA_eq (k : RawKey 10) : keyDA P n k = keyD P n k := by
  obtain ⟨rm, rc, dm, root⟩ := P
  cases root <;>
  simp only [keyDA, keyD, passStepA, passA_eq, storeB, expandB, expandGB, ldlStepB, BTree.lower,
    leafD, muPass, rootBA, rootB, gramBA, gramB, d11BA, d11B, splitBA, splitB, ofArr_toArr,
    ofArr_twsBA, ofArr_fftBA, ofArr_fftWA, memo_eq]

/-- `check64Fast = check64`. -/
theorem check64Fast_eq (Θ : Params64) (P : XChoices) (n : ℕ) (k : RawKey 10) :
    check64Fast Θ P n k = check64 Θ P n k := by
  simp only [check64Fast, check64, keyDA_eq]

end FalconPrecision.Exec
