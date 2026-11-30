/-
Copyright (c) 2026 XC0R. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import FalconPrecision.Exec.Check64
public import FalconPrecision.Q64.TargetG

/-! # The extended key check at every Falcon size

`check64G L σq SP Nc sqLo sqHi Θ : Q64.Check64G L` is `check64 Θ` (`Exec.Check64`) with the size
data as explicit arguments: keys `RawKey (L + 1)` of size `n = 2^(L+1)`, the leaf constant `σq`
of `storeB`, SamplerZ's range `SP` (`SP.σmin` in `lvTermsG`, `SP.σmax` in `krBG`), `Nc = 2n`, and
rationals `sqLo`, `sqHi` in place of `√n`: `sqHi` where `√n` multiplies (`qWG`, `delta0G`), `sqLo`
where it divides (`rootUpG`). `chatG L = n(q − 1)`. The size-free parts of `Exec.Check64` are
reused.

At Falcon-1024 (`9, σ1024q, falcon1024S, 2048, 32, 32`) it is `check64` (`check64_eqG`).
`check64_512` is the Falcon-512 instance (`8, σ512q, falcon512S, 1024, sqLo512, sqHi512`),
`check64FastG` the array version (`check64FastG_eq`). What the computed numbers bound is proved in
`Q64.Check64Sound` (`check64_soundG`, with `sqLo² ≤ n ≤ sqHi²` a hypothesis; at Falcon-1024
`check64_sound`, at Falcon-512 `check64_sound512`); that any key passes `check64_512` is not proved
(runs on the round-3 KAT keys are evidence). -/

@[expose] public section

namespace FalconPrecision.Exec

open FalconPrecision.Errors.FFTRec

/-! ## Node data -/

/-- `slotD` at the leaf constant `σq`. -/
def slotDG (σq : ℚ) {f : ℕ} (m : ℕ) (ℓ : CB 64) (g : CB f × CB f) : NodeD :=
  match ℓ.r, g.1.r, g.2.r with
  | some r, some r0, some r1 =>
    let u0 := g.1.c.nUB + r0
    let lo := g.2.c.re.toRat - r1
    if 0 < lo then
      ⟨true, up 200 (r ^ 2 * u0 / lo), u0, g.2.c.nUB + r1, ℓ.c.nUB, u0 * ℓ.c.nUB ^ 2,
        up 200 (m * σq ^ 2 / lo), 0⟩
    else NodeD.bad
  | _, _, _ => NodeD.bad

/-- `nodeD` at the leaf constant `σq`. -/
def nodeDG (σq : ℚ) {f : ℕ} (L : ℕ) (ℓ : Out L → CB 64) (g : Out L → CB f × CB f) : NodeD :=
  let a := foldOut NodeD.join L fun o => slotDG σq (2 ^ L) (ℓ o) (g o)
  { a with liw := up 200 (a.lam ^ 2 * a.iw) }

/-- `muPass` at the leaf constant `σq`. -/
def muPassG (σq : ℚ) {f : ℕ} : {L : ℕ} → BTree 64 L → GTree (CB f × CB f) L → List NodeD
  | _, .leaf _, .leaf _ => []
  | _, @BTree.node _ L ℓ T0 T1, .node g G0 G1 =>
    nodeDG σq (L + 1) ℓ g :: List.zipWith NodeD.add (muPassG σq T0 G0) (muPassG σq T1 G1)

/-! ## The data of a key -/

/-- `keyD` at size `2^(L+1)` and leaf constant `σq`. -/
def keyDG (L : ℕ) (σq : ℚ) (P : XChoices) (n : ℕ) (k : RawKey (L + 1)) : KeyD :=
  let T := storeB P n k σq
  ⟨leafD T, muPassG σq T (expandGB P (64 + n) k),
    rootOf (L + 1) (gramB P (64 + n) k) (fftB P (64 + n) (L + 1) k.F)
      (fftB P (64 + n) (L + 1) k.f) (fftW (cOf P) (L + 1) k.F) (fftW (cOf P) (L + 1) k.f),
    epsQ P.rm⟩

/-! ## The scalars -/

/-- `n(q − 1)` at `n = 2^(L+1)`. -/
def chatG (L : ℕ) : ℚ := 2 ^ (L + 1) * 12288

/-- `Q_w = (1 + εq)(a_{L+1}Ĉ + b_{L+1}) + εqĈ + q·sqHi·ρh`. -/
def qWG (L : ℕ) (sqHi εq : ℚ) : ℚ :=
  up 200 ((1 + εq) * (aLF (L + 1) * chatG L + bLF (L + 1)) + εq * chatG L + 12289 * sqHi * ρhq)

/-- `W̄ = (Ĉ + Q_w)/q`. -/
def wBarG (L : ℕ) (sqHi εq : ℚ) : ℚ := up 200 ((chatG L + qWG L sqHi εq) / 12289)

/-- `Root = [Q_w + √(max λ(eF² + ef²))·W̄ + √(max λ·Nc)·ρ]/(sqLo·σq)`. -/
def rootUpG (L : ℕ) (σq : ℚ) (Nc : ℕ) (sqLo sqHi : ℚ) (D : KeyD) : ℚ :=
  up 200 ((qWG L sqHi D.eq + sqrtUB 200 D.root.le * wBarG L sqHi D.eq +
    sqrtUB 200 (D.root.lmax * Nc) * ρq) / (sqLo * σq))

/-- `Δ₀` with `sqHi` for `√n`. -/
def delta0G (L : ℕ) (sqHi : ℚ) (D : KeyD) : ℚ :=
  sqrtUB 200 (up 200
    ((D.root.mF * qWG L sqHi D.eq / 12289 + D.root.eF * wBarG L sqHi D.eq + sqHi * ρq) ^ 2 +
      (D.root.mf * qWG L sqHi D.eq / 12289 + D.root.ef * wBarG L sqHi D.eq + sqHi * ρq) ^ 2))

/-- `E₀ = (maxF² + maxf²)Ĉ²/q²`. -/
def e0G (L : ℕ) (D : KeyD) : ℚ :=
  up 200 ((D.root.mF ^ 2 + D.root.mf ^ 2) * chatG L ^ 2 / 12289 ^ 2)

/-- `T1₀ = maxf²Ĉ²/q²`. -/
def t10G (L : ℕ) (D : KeyD) : ℚ := up 200 (D.root.mf ^ 2 * chatG L ^ 2 / 12289 ^ 2)

/-- `lvTerms` at size `2^(L+1)`, leaf constant `σq` and SamplerZ's `SP.σmin`. -/
def lvTermsG (L : ℕ) (σq : ℚ) (SP : SampParams) (Θ : Params64) :
    ℕ → List NodeD → ℚ → ℚ → ℚ → List ℚ
  | _, [], _, _, _ => []
  | d, v :: vs, E, T1, Δ =>
    let m : ℚ := 2 ^ (L + 1 - d)
    let cnt : ℚ := 2 ^ d
    let cO := ((1 + Θ.Dq) * (1 + Θ.s)) ^ 2 * m * (83 / 2 + Θ.rbar) ^ 2 / SP.σmin ^ 2
    let On := sqrtUB 200 (up 200 (cO * v.liw))
    let O := sqrtUB 200 (up 200 (cO * v.iw))
    let W := up 200 (max v.u00 v.u11 / (m * σq ^ 2))
    let W0 := up 200 (v.u00 / (m * σq ^ 2))
    let Z := up 200 (v.z / (m * σq ^ 2))
    let Ep := up 200 ((sqrtUB 200 E + On) ^ 2)
    let Mg := up 200 (aLF (L + 1 - d) * (sqrtUB 200 T1 + O) + sqrtUB 200 cnt * bLF (L + 1 - d))
    let sn := sqrtUB 200 (cnt * m)
    let Δ' := up 200 ((2 + v.lam) * Δ + v.lam * Mg + sn * ρq)
    let X := up 200 (sqrtUB 200 Ep + Δ')
    let lv := up 200 (sqrtUB 200 (up 200 (4 * W * δtw ^ 2 * X ^ 2)) +
      sqrtUB 200 (up 200 (2 * W * cnt * m * (ρhq + ρq) ^ 2)) +
      sqrtUB 200 (up 200 (W0 * cnt * m * ρq ^ 2)) + sqrtUB 200 Z * Mg)
    lv :: lvTermsG L σq SP Θ (d + 1) vs (Ep / 2) (Ep / 2)
      (up 200 (Δ' * sqrt2Q / 2 + sn * (ρhq + ρq) + sqrt2Q * δtw * X))

/-- `R↑ = κ²(Root + Σ_d ℓv_d)²`, `κ = 1/((1 − Dq)(1 − s))`. -/
def rUpG (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ) (Θ : Params64)
    (D : KeyD) : ℚ :=
  up 200 ((1 / ((1 - Θ.Dq) * (1 - Θ.s))) ^ 2 *
    (rootUpG L σq Nc sqLo sqHi D +
      (lvTermsG L σq SP Θ 0 D.nodes (e0G L D) (t10G L D) (delta0G L sqHi D)).sum) ^ 2)

/-! ## The check -/

/-- Every root slot bounded, `SP.σmax²·R↑ < r̄²`, `(1 + s)²·R↑ ≤ Bq`. -/
def krBG (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ) (Θ : Params64)
    (D : KeyD) : Bool :=
  D.root.ok && decide (SP.σmax ^ 2 * rUpG L σq SP Nc sqLo sqHi Θ D < Θ.rbar ^ 2) &&
    decide ((1 + Θ.s) ^ 2 * rUpG L σq SP Nc sqLo sqHi Θ D ≤ Θ.Bq)

/-- All four. -/
def acceptBG (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ) (Θ : Params64)
    (D : KeyD) : Bool :=
  k0B Θ && kdB Θ D && kmuB Θ D && krBG L σq SP Nc sqLo sqHi Θ D

/-- **The extended key check at size `2^(L+1)`.** -/
def check64G (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ) (Θ : Params64) :
    Q64.Check64G L :=
  fun P n k => acceptBG L σq SP Nc sqLo sqHi Θ (keyDG L σq P n k)

/-! ## Array version -/

/-- `passStepA` at the leaf constant `σq`. -/
def passStepAG (σq : ℚ) (P : XChoices) (n L : ℕ) (g00 g10 d11 : Array (CB (64 + n)))
    (rec : Array (CB (64 + n)) → Array (CB (64 + n)) → Array (CB (64 + n)) → PassD) : PassD :=
  let ℓ := toArr (L + 1) fun o =>
    (CB.divR P.rm P.dm (ofArr (L + 1) g10 o) (ofArr (L + 1) g00 o)).lower P.rm n
  let s0 := splitBA P (64 + n) L g00
  let s1 := splitBA P (64 + n) L d11
  let r0 := rec s0.1 (toArr L fun o => (ofArr L s0.2 o).conjg) s0.1
  let r1 := rec s1.1 (toArr L fun o => (ofArr L s1.2 o).conjg) s1.1
  (leafJoin r0.1 r1.1,
    nodeDG σq (L + 1) (ofArr (L + 1) ℓ) (fun o => (ofArr (L + 1) g00 o, ofArr (L + 1) d11 o)) ::
      List.zipWith NodeD.add r0.2 r1.2)

/-- `passA` at the leaf constant `σq`. -/
def passAG (σq : ℚ) (P : XChoices) (n : ℕ) :
    (L : ℕ) → (g00 g10 g11 : Array (CB (64 + n))) → PassD
  | 0, g00, _, _ => (leafOf ((CB.leaf P.rm P.rc σq (ofArr 0 g00 ())).lower P.rm n), [])
  | L + 1, g00, g10, g11 =>
    passStepAG σq P n L g00 g10 (d11BA P (64 + n) (L + 1) g00 g10 g11) fun a b c =>
      passAG σq P n L a b c

/-- `keyDG` on arrays. -/
def keyDAG (L : ℕ) (σq : ℚ) (P : XChoices) (n : ℕ) (k : RawKey (L + 1)) : KeyD :=
  let gr := gramBA P (64 + n) k
  let p := passStepAG σq P n L gr.1 gr.2.1 (rootBA P (64 + n) gr (L + 1)) fun a b c =>
    passAG σq P n L a b c
  ⟨p.1, p.2,
    rootOf (L + 1) (ofArr (L + 1) gr.1, ofArr (L + 1) gr.2.1, ofArr (L + 1) gr.2.2)
      (ofArr (L + 1) (fftBA P (64 + n) (L + 1) k.F))
      (ofArr (L + 1) (fftBA P (64 + n) (L + 1) k.f))
      (ofArr (L + 1) (fftWA (cOf P) (L + 1) k.F)) (ofArr (L + 1) (fftWA (cOf P) (L + 1) k.f)),
    epsQ P.rm⟩

/-- `check64G` on the array version. -/
def check64FastG (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ) (Θ : Params64) :
    Q64.Check64G L :=
  fun P n k => acceptBG L σq SP Nc sqLo sqHi Θ (keyDAG L σq P n k)

theorem passAG_eq (σq : ℚ) (P : XChoices) (n : ℕ) :
    ∀ (L : ℕ) (g00 g10 g11 : Array (CB (64 + n))),
    passAG σq P n L g00 g10 g11 =
      (leafD ((ldlB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11) σq).lower P.rm n),
        muPassG σq ((ldlB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11) σq).lower P.rm n)
          (ldlGB P (64 + n) L (ofArr L g00) (ofArr L g10) (ofArr L g11)))
  | 0, _, _, _ => rfl
  | L + 1, g00, g10, g11 => by
    simp only [passAG, passStepAG, passAG_eq σq P n L, ldlB, ldlStepB, ldlGB, BTree.lower, leafD,
      muPassG, splitBA, splitB, d11BA, d11B, ofArr_toArr, ofArr_twsBA, memo_eq]

theorem keyDAG_eq (L : ℕ) (σq : ℚ) (P : XChoices) (n : ℕ) (k : RawKey (L + 1)) :
    keyDAG L σq P n k = keyDG L σq P n k := by
  obtain ⟨rm, rc, dm, root⟩ := P
  cases root <;>
  simp only [keyDAG, keyDG, passStepAG, passAG_eq, storeB, expandB, expandGB, ldlStepB,
    BTree.lower, leafD, muPassG, rootBA, rootB, gramBA, gramB, d11BA, d11B, splitBA, splitB,
    ofArr_toArr, ofArr_twsBA, ofArr_fftBA, ofArr_fftWA, memo_eq]

/-- `check64FastG = check64G`. -/
theorem check64FastG_eq (L : ℕ) (σq : ℚ) (SP : SampParams) (Nc : ℕ) (sqLo sqHi : ℚ)
    (Θ : Params64) (P : XChoices) (n : ℕ) (k : RawKey (L + 1)) :
    check64FastG L σq SP Nc sqLo sqHi Θ P n k = check64G L σq SP Nc sqLo sqHi Θ P n k := by
  simp only [check64FastG, check64G, keyDAG_eq]

/-! ## Falcon-1024: `check64` -/

theorem slotD_eqG {f : ℕ} (m : ℕ) (ℓ : CB 64) (g : CB f × CB f) :
    slotD m ℓ g = slotDG σ1024q m ℓ g := rfl

theorem nodeD_eqG {f : ℕ} (L : ℕ) (ℓ : Out L → CB 64) (g : Out L → CB f × CB f) :
    nodeD L ℓ g = nodeDG σ1024q L ℓ g := by
  simp only [nodeD, nodeDG, slotD_eqG]

theorem muPass_eqG {f : ℕ} : ∀ {L : ℕ} (T : BTree 64 L) (G : GTree (CB f × CB f) L),
    muPass T G = muPassG σ1024q T G
  | _, .leaf _, .leaf _ => rfl
  | _, .node _ T0 T1, .node _ G0 G1 => by
    simp only [muPass, muPassG, nodeD_eqG, muPass_eqG T0 G0, muPass_eqG T1 G1]

theorem keyD_eqG (P : XChoices) (n : ℕ) (k : RawKey 10) :
    keyD P n k = keyDG 9 σ1024q P n k := by
  simp only [keyD, keyDG, muPass_eqG]

theorem chatG_nine : chatG 9 = chatQ := by
  norm_num [chatG, chatQ]

theorem qW_eqG (εq : ℚ) : qW εq = qWG 9 32 εq := by
  simp only [qW, qWG, chatG_nine]

theorem wBar_eqG (εq : ℚ) : wBar εq = wBarG 9 32 εq := by
  simp only [wBar, wBarG, chatG_nine, qW_eqG]

theorem rootUp_eqG (D : KeyD) : rootUp D = rootUpG 9 σ1024q 2048 32 32 D := by
  simp only [rootUp, rootUpG, qW_eqG, wBar_eqG, Nat.cast_ofNat]

theorem delta0_eqG (D : KeyD) : delta0 D = delta0G 9 32 D := by
  simp only [delta0, delta0G, qW_eqG, wBar_eqG]

theorem e0_eqG (D : KeyD) : e0 D = e0G 9 D := by
  simp only [e0, e0G, chatG_nine]

theorem t10_eqG (D : KeyD) : t10 D = t10G 9 D := by
  simp only [t10, t10G, chatG_nine]

theorem lvTerms_eqG (Θ : Params64) : ∀ (d : ℕ) (vs : List NodeD) (E T1 Δ : ℚ),
    lvTerms Θ d vs E T1 Δ = lvTermsG 9 σ1024q falcon1024S Θ d vs E T1 Δ
  | _, [], _, _, _ => rfl
  | d, _ :: vs, _, _, _ => by
    simp only [lvTerms, lvTermsG, σ2q, σminQ, lvTerms_eqG Θ (d + 1) vs]

theorem rUp_eqG (Θ : Params64) (D : KeyD) :
    rUp Θ D = rUpG 9 σ1024q falcon1024S 2048 32 32 Θ D := by
  simp only [rUp, rUpG, rootUp_eqG, lvTerms_eqG, e0_eqG, t10_eqG, delta0_eqG]

theorem krB_eqG (Θ : Params64) (D : KeyD) :
    krB Θ D = krBG 9 σ1024q falcon1024S 2048 32 32 Θ D := by
  simp only [krB, krBG, rUp_eqG, σmaxQ]

theorem acceptB_eqG (Θ : Params64) (D : KeyD) :
    acceptB Θ D = acceptBG 9 σ1024q falcon1024S 2048 32 32 Θ D := by
  simp only [acceptB, acceptBG, krB_eqG]

/-- `check64` is `check64G` at Falcon-1024. -/
theorem check64_eqG (Θ : Params64) :
    check64 Θ = check64G 9 σ1024q falcon1024S 2048 32 32 Θ := by
  funext P n k
  simp only [check64, check64G, acceptB_eqG, keyD_eqG]

/-! ## Falcon-512 -/

/-- A rational below `√512`. -/
def sqLo512 : ℚ := 2262741 / 10 ^ 5

/-- A rational above `√512`. -/
def sqHi512 : ℚ := 2262742 / 10 ^ 5

/-- **The extended key check at Falcon-512.** -/
def check64_512 (Θ : Params64) : Q64.Check64_512 :=
  check64G 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ

/-- `check64_512` on the array version. -/
def check64Fast512 (Θ : Params64) : Q64.Check64_512 :=
  check64FastG 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ

/-- `check64Fast512 = check64_512`. -/
theorem check64Fast512_eq (Θ : Params64) (P : XChoices) (n : ℕ) (k : RawKey 9) :
    check64Fast512 Θ P n k = check64_512 Θ P n k :=
  check64FastG_eq 8 σ512q falcon512S 1024 sqLo512 sqHi512 Θ P n k

end FalconPrecision.Exec
