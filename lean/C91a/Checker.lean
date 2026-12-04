/-
  C91a/Checker.lean: Standalone Pure Lean 4.36.0 (`Init`-only)
  unboxed-scalar certificate checker (`ArmV` + `RowV` + 2-constructor `B16`)
  and complete soundness proof constructing `CertAuto` from
  `∀ i < CERT_R, checkRow (rowAt i) = true`.
-/

import C91a.Bellman
import C91a.Table
import C91a.Spec
import C91a.Data

namespace C91a

/-! ### Pure-`Nat` Arithmetic & Arm Validation -/

/-- `min(a, b) = b - (b - a)`: evaluates `a` strictly once (prevents call-by-name blowup). -/
def minSub (a b : Nat) : Nat := b - (b - a)

theorem minSub_eq (a b : Nat) : minSub a b = min a b := by
  unfold minSub; omega

/-- Check that an `ArmV` stores valid `len ≤ 5`, `bits ≤ 31`, and exact shifted DP values `v1..v5`. -/
def validArmV : ArmV → Bool
  | .nil => false
  | .mk l v1 v2 v3 v4 v5 bits =>
    Nat.ble l 5 && Nat.ble bits 31 &&
    Nat.ble 9 v1 && Nat.ble v1 11 && (Nat.ble 1 l || Nat.beq v1 11) &&
    Nat.ble v1 (v2 + 1) && Nat.ble v2 (v1 + 1) && (Nat.ble 2 l || Nat.beq v2 (v1 + 1)) &&
    Nat.ble v2 (v3 + 1) && Nat.ble v3 (v2 + 1) && (Nat.ble 3 l || Nat.beq v3 (v2 + 1)) &&
    Nat.ble v3 (v4 + 1) && Nat.ble v4 (v3 + 1) && (Nat.ble 4 l || Nat.beq v4 (v3 + 1)) &&
    Nat.ble v4 (v5 + 1) && Nat.ble v5 (v4 + 1) && (Nat.ble 5 l || Nat.beq v5 (v4 + 1))

/-- Convert `ArmV` to canonical `LFrontier.Arm`. -/
def toArm : ArmV → Arm
  | .nil => { len := 0, diffs := 0, bits := 0 }
  | .mk l v1 v2 v3 v4 v5 bits =>
    let d0 := cond (Nat.ble 1 l) (v1 - 9) 0
    let d1 := cond (Nat.ble 2 l) (v2 + 1 - v1) 0
    let d2 := cond (Nat.ble 3 l) (v3 + 1 - v2) 0
    let d3 := cond (Nat.ble 4 l) (v4 + 1 - v3) 0
    let d4 := cond (Nat.ble 5 l) (v5 + 1 - v4) 0
    { len := l, diffs := d0 + 4 * d1 + 16 * d2 + 64 * d3 + 256 * d4, bits := bits }

/-- Convert a pair of `ArmV`s to `LState`. -/
def toLState (ax ay : ArmV) : LState :=
  { ax := toArm ax, ay := toArm ay }

theorem toArm_props {l v1 v2 v3 v4 v5 bits : Nat}
    (hv : validArmV (.mk l v1 v2 v3 v4 v5 bits) = true) :
    let a := toArm (.mk l v1 v2 v3 v4 v5 bits)
    armLen a = l ∧
    a.bits = bits ∧
    armVal10 a 1 = v1 ∧
    armVal10 a 2 = v2 ∧
    armVal10 a 3 = v3 ∧
    armVal10 a 4 = v4 ∧
    armVal10 a 5 = v5 ∧
    armVal10 a 6 = v5 + 1 := by
  unfold validArmV at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, _hbits⟩, hv1a⟩, hv1b⟩, hv1c⟩, hv2a⟩, hv2b⟩, hv2c⟩,
      hv3a⟩, hv3b⟩, hv3c⟩, hv4a⟩, hv4b⟩, hv4c⟩, hv5a⟩, hv5b⟩, hv5c⟩
  dsimp only [toArm]
  let d0 := cond (Nat.ble 1 l) (v1 - 9) 0
  let d1 := cond (Nat.ble 2 l) (v2 + 1 - v1) 0
  let d2 := cond (Nat.ble 3 l) (v3 + 1 - v2) 0
  let d3 := cond (Nat.ble 4 l) (v4 + 1 - v3) 0
  let d4 := cond (Nat.ble 5 l) (v5 + 1 - v4) 0
  have hd0 : d0 ≤ 2 := by dsimp only [d0]; cases Nat.ble 1 l <;> simp <;> omega
  have hd1 : d1 ≤ 2 := by dsimp only [d1]; cases Nat.ble 2 l <;> simp <;> omega
  have hd2 : d2 ≤ 2 := by dsimp only [d2]; cases Nat.ble 3 l <;> simp <;> omega
  have hd3 : d3 ≤ 2 := by dsimp only [d3]; cases Nat.ble 4 l <;> simp <;> omega
  have hd4 : d4 ≤ 2 := by dsimp only [d4]; cases Nat.ble 5 l <;> simp <;> omega
  let a : Arm := { len := l, diffs := d0 + 4 * d1 + 16 * d2 + 64 * d3 + 256 * d4, bits := bits }
  have hlen_a : armLen a = l := by unfold armLen; dsimp only [a]; omega
  have ha0 : armDiffNat a 0 = v1 - 9 := by
    unfold armDiffNat; rw [hlen_a]
    by_cases h0 : 0 < l
    · have hb : Nat.ble 1 l = true := Nat.ble_eq.mpr (by omega)
      simp only [h0, ↓reduceIte, pow4Small, a, d0, hb, Bool.cond_true]; omega
    · simp only [h0, ↓reduceIte]; rcases hv1c with h1 | h1 <;> omega
  have ha1 : armDiffNat a 1 = v2 + 1 - v1 := by
    unfold armDiffNat; rw [hlen_a]
    by_cases h0 : 1 < l
    · have hb : Nat.ble 2 l = true := Nat.ble_eq.mpr (by omega)
      simp only [h0, ↓reduceIte, pow4Small, a, d1, hb, Bool.cond_true]; omega
    · simp only [h0, ↓reduceIte]; rcases hv2c with h1 | h1 <;> omega
  have ha2 : armDiffNat a 2 = v3 + 1 - v2 := by
    unfold armDiffNat; rw [hlen_a]
    by_cases h0 : 2 < l
    · have hb : Nat.ble 3 l = true := Nat.ble_eq.mpr (by omega)
      simp only [h0, ↓reduceIte, pow4Small, a, d2, hb, Bool.cond_true]; omega
    · simp only [h0, ↓reduceIte]; rcases hv3c with h1 | h1 <;> omega
  have ha3 : armDiffNat a 3 = v4 + 1 - v3 := by
    unfold armDiffNat; rw [hlen_a]
    by_cases h0 : 3 < l
    · have hb : Nat.ble 4 l = true := Nat.ble_eq.mpr (by omega)
      simp only [h0, ↓reduceIte, pow4Small, a, d3, hb, Bool.cond_true]; omega
    · simp only [h0, ↓reduceIte]; rcases hv4c with h1 | h1 <;> omega
  have ha4 : armDiffNat a 4 = v5 + 1 - v4 := by
    unfold armDiffNat; rw [hlen_a]
    by_cases h0 : 4 < l
    · have hb : Nat.ble 5 l = true := Nat.ble_eq.mpr (by omega)
      simp only [h0, ↓reduceIte, pow4Small, a, d4, hb, Bool.cond_true]; omega
    · simp only [h0, ↓reduceIte]; rcases hv5c with h1 | h1 <;> omega
  have ha5 : armDiffNat a 5 = 2 := armDiffNat_ge_five a 5 (Nat.le_refl 5)
  have hu1 : armVal10 a 1 = v1 := by simp only [armVal10, ha0]; omega
  have hu2 : armVal10 a 2 = v2 := by rw [armVal10, hu1, ha1]; omega
  have hu3 : armVal10 a 3 = v3 := by rw [armVal10, hu2, ha2]; omega
  have hu4 : armVal10 a 4 = v4 := by rw [armVal10, hu3, ha3]; omega
  have hu5 : armVal10 a 5 = v5 := by rw [armVal10, hu4, ha4]; omega
  have hu6 : armVal10 a 6 = v5 + 1 := by rw [armVal10, hu5, ha5]; omega
  exact ⟨hlen_a, rfl, hu1, hu2, hu3, hu4, hu5, hu6⟩

/-! ### Fast CPS DP Step & Dominance Checkers on `ArmV` -/

def withRow {α : Type} (r : RowV) (d : α)
    (k : ArmV → ArmV → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  match r with
  | .mk ax ay v h act cg n0 n1 n2 n3 => k ax ay v h act cg n0 n1 n2 n3
  | .nil => d

def withStepArm {α : Type} (a : ArmV) (b : Nat) (d : α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  match a with
  | .nil => d
  | .mk l v1 v2 v3 v4 v5 bits =>
    let n5 := v5 + 1
    let c4 := cond (Nat.ble 5 l) (cond (Nat.beq ((bits / 16) % 2) b) 0 1) 1
    let n4 := minSub (n5 + 1) (minSub (v5 + c4) (v4 + 1))
    let c3 := cond (Nat.ble 4 l) (cond (Nat.beq ((bits / 8) % 2) b) 0 1) 1
    let n3 := minSub (n4 + 1) (minSub (v4 + c3) (v3 + 1))
    let c2 := cond (Nat.ble 3 l) (cond (Nat.beq ((bits / 4) % 2) b) 0 1) 1
    let n2 := minSub (n3 + 1) (minSub (v3 + c2) (v2 + 1))
    let c1 := cond (Nat.ble 2 l) (cond (Nat.beq ((bits / 2) % 2) b) 0 1) 1
    let n1 := minSub (n2 + 1) (minSub (v2 + c1) (v1 + 1))
    let c0 := cond (Nat.ble 1 l) (cond (Nat.beq (bits % 2) b) 0 1) 1
    let n0 := minSub (n1 + 1) (minSub (v1 + c0) 11)
    k n0 n1 n2 n3 n4 n5

def domArmV (a : ArmV) (corner10 t1 t2 t3 t4 t5 t6 availLen bits flipBit : Nat) : Bool :=
  match a with
  | .nil => false
  | .mk l u1 u2 u3 u4 u5 rb =>
    let m := pow2Small l
    let tb := cond (Nat.beq flipBit 1) (m - 1 - (rb % m)) rb
    Nat.ble l availLen &&
    Nat.beq (bits % m) (tb % m) &&
    Nat.ble (t1 + 10) (u1 + corner10) &&
    Nat.ble (t2 + 10) (u2 + corner10) &&
    Nat.ble (t3 + 10) (u3 + corner10) &&
    Nat.ble (t4 + 10) (u4 + corner10) &&
    Nat.ble (t5 + 10) (u5 + corner10) &&
    Nat.ble (t6 + 10) (u5 + 1 + corner10)

def checkBothOutV (lx bx ly by_ : Nat) (tax tay : ArmV) (g bx0 by0 c1 : Nat)
    (nx0 nx1 nx2 nx3 nx4 nx5 ny0 ny1 ny2 ny3 ny4 ny5 : Nat) : Bool :=
  let corner10 := minSub (minSub (ny0 + 1) (nx0 + 1)) (10 + cond (Nat.beq bx0 by0) 0 1)
  let sw := Nat.ble 2 (g % 4)
  let fl := g % 2
  Nat.beq corner10 (c1 + 9) &&
  domArmV (cond sw tay tax) corner10 nx0 nx1 nx2 nx3 nx4 nx5 (lx + 1) (2 * bx + bx0) fl &&
  domArmV (cond sw tax tay) corner10 ny0 ny1 ny2 ny3 ny4 ny5 (ly + 1) (2 * by_ + by0) fl

def checkXOutV (lx x1 x2 x3 x4 x5 bx ly by_ : Nat) (tax tay : ArmV) (g b0 c1 : Nat)
    (n0 n1 n2 n3 n4 n5 : Nat) : Bool :=
  let sw := Nat.ble 2 (g % 4)
  let fl := g % 2
  Nat.beq n0 (c1 + 9) &&
  domArmV (cond sw tax tay) n0 n1 n2 n3 n4 n5 (n5 + 1) ly by_ fl &&
  domArmV (cond sw tay tax) n0 10 x1 x2 x3 x4 x5 (lx + 1) (2 * bx + b0) fl

/-! ### Exact Soundness Equivalence of `withStepArm` and `domArmV` -/

private theorem bit_eq_nat_bool (x : Nat) (b : Bool) :
    (((x % 2) == 1) == b) = Nat.beq (x % 2) (if b then 1 else 0) := by
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with h | h <;> cases b <;> rw [h] <;> decide

private theorem cell_eq_step {a : ArmV} {l v1 v2 v3 v4 v5 bits : Nat}
    (ha : a = .mk l v1 v2 v3 v4 v5 bits) (hv : validArmV a = true) (b : Bool) :
    withStepArm a (if b then 1 else 0) (0, 0, 0, 0, 0, 0)
      (fun n0 n1 n2 n3 n4 n5 => (n0, n1, n2, n3, n4, n5)) =
    stepArm10 (toArm a) b := by
  subst ha
  have hp := toArm_props hv
  dsimp only at hp
  rcases hp with ⟨hlen, hbits, hu1, hu2, hu3, hu4, hu5, _hu6⟩
  unfold withStepArm stepArm10 cellUpdate10
  rw [hu1, hu2, hu3, hu4, hu5]
  have hbit : ∀ r, armBit (toArm (.mk l v1 v2 v3 v4 v5 bits)) r = ((bits / pow2Small r) % 2 == 1) := by
    intro r; unfold armBit; rw [hbits]
  have hc : ∀ r, (if r < armLen (toArm (.mk l v1 v2 v3 v4 v5 bits)) then
        (if armBit (toArm (.mk l v1 v2 v3 v4 v5 bits)) r == b then 0 else 1) else 1) =
      cond (Nat.ble (r + 1) l) (cond (Nat.beq ((bits / pow2Small r) % 2) (if b then 1 else 0)) 0 1) 1 := by
    intro r
    rw [hlen, hbit r, bit_eq_nat_bool]
    by_cases hr : r < l
    · have hble : Nat.ble (r + 1) l = true := Nat.ble_eq.mpr (by omega)
      simp only [hr, ↓reduceIte, hble, Bool.cond_true]
      cases Nat.beq ((bits / pow2Small r) % 2) (if b then 1 else 0) <;> rfl
    · have hble : Nat.ble (r + 1) l = false := by
        cases hb : Nat.ble (r + 1) l with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      simp only [hr, ↓reduceIte, hble, Bool.cond_false]
  rw [hc 4, hc 3, hc 2, hc 1, hc 0]
  simp only [pow2Small, Nat.div_one]
  have hm : ∀ x y z : Nat, minSub (z + 1) (minSub x y) = min x (min y (z + 1)) := by
    intro x y z; rw [minSub_eq, minSub_eq]; omega
  rw [hm, hm, hm, hm, hm]

theorem withStepArm_eq {α : Type} {a : ArmV} (hv : validArmV a = true) (b : Bool) (d : α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → α) :
    withStepArm a (if b then 1 else 0) d k =
      let (n0, n1, n2, n3, n4, n5) := stepArm10 (toArm a) b
      k n0 n1 n2 n3 n4 n5 := by
  cases a with
  | nil => simp [validArmV] at hv
  | mk l v1 v2 v3 v4 v5 bits =>
    have heq := cell_eq_step rfl hv b
    rw [← heq]
    rfl

theorem armVal10_flip (a : Arm) (r : Nat) (hr : r ≤ 6) : armVal10 (flipArm a) r = armVal10 a r := by
  have h1 := armVal10_eq (flipArm a) r hr
  have h2 := armVal10_eq a r hr
  have h3 := armVal_flip a r
  omega

theorem domArmV_eq {a : ArmV} (hv : validArmV a = true)
    (corner10 t1 t2 t3 t4 t5 t6 availLen bits g : Nat) :
    domArmV a corner10 t1 t2 t3 t4 t5 t6 availLen bits (g % 2) =
    checkArmDom6 (if g % 2 == 1 then flipArm (toArm a) else toArm a)
      corner10 t1 t2 t3 t4 t5 t6 availLen bits := by
  cases a with
  | nil => simp [validArmV] at hv
  | mk l u1 u2 u3 u4 u5 rb =>
    have hp := toArm_props hv
    dsimp only at hp
    rcases hp with ⟨hlen, hbits, hu1, hu2, hu3, hu4, hu5, hu6⟩
    cases hfl : (g % 2 == 1) with
    | true =>
      have hbeq : Nat.beq (g % 2) 1 = true := by simpa using hfl
      simp only [↓reduceIte]
      unfold domArmV checkArmDom6
      dsimp only
      rw [hbeq, Bool.cond_true, armLen_flip, hlen,
          armVal10_flip _ 1 (by omega), armVal10_flip _ 2 (by omega),
          armVal10_flip _ 3 (by omega), armVal10_flip _ 4 (by omega),
          armVal10_flip _ 5 (by omega), armVal10_flip _ 6 (by omega),
          hu1, hu2, hu3, hu4, hu5, hu6]
      unfold flipArm
      dsimp only
      rw [hlen, hbits]
    | false =>
      have hbeq : Nat.beq (g % 2) 1 = false := by
        cases hb : Nat.beq (g % 2) 1 with
        | false => rfl
        | true => have : (g % 2 == 1) = true := by simpa using hb
                  rw [this] at hfl; cases hfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold domArmV checkArmDom6
      dsimp only
      rw [hbeq, Bool.cond_false, hlen, hu1, hu2, hu3, hu4, hu5, hu6, hbits]

theorem checkBothOutV_sound {ax ay tax tay : ArmV} {lx vx1 vx2 vx3 vx4 vx5 bx ly vy1 vy2 vy3 vy4 vy5 by_ : Nat}
    (hax : ax = .mk lx vx1 vx2 vx3 vx4 vx5 bx) (hay : ay = .mk ly vy1 vy2 vy3 vy4 vy5 by_)
    (hvax : validArmV ax = true) (hvay : validArmV ay = true)
    (hvtx : validArmV tax = true) (hvty : validArmV tay = true)
    (g : Nat) (bx0 by0 : Bool) (c1 : Nat)
    {nx0 nx1 nx2 nx3 nx4 nx5 ny0 ny1 ny2 ny3 ny4 ny5 : Nat}
    (hpx : stepArm10 (toArm ax) by0 = (nx0, nx1, nx2, nx3, nx4, nx5))
    (hpy : stepArm10 (toArm ay) bx0 = (ny0, ny1, ny2, ny3, ny4, ny5))
    (h : checkBothOutV lx bx ly by_ tax tay g (if bx0 then 1 else 0) (if by0 then 1 else 0) c1
           nx0 nx1 nx2 nx3 nx4 nx5 ny0 ny1 ny2 ny3 ny4 ny5 = true) :
    checkStepBoth (toLState ax ay) (applySym (toLState tax tay) g) bx0 by0 ((c1 : Int) - 1) = true := by
  subst hax; subst hay
  have hpx_p := toArm_props hvax
  have hpy_p := toArm_props hvay
  dsimp only at hpx_p hpy_p
  unfold checkStepBoth toLState applySym
  unfold checkBothOutV at h
  rw [hpy, hpx]
  dsimp only at h ⊢
  have hcm : minSub (minSub (ny0 + 1) (nx0 + 1)) (10 + cond (Nat.beq (if bx0 then 1 else 0) (if by0 then 1 else 0)) 0 1) =
      min (10 + if (bx0 == by0) = true then 0 else 1) (min (ny0 + 1) (nx0 + 1)) := by
    rw [minSub_eq, minSub_eq]
    cases bx0 <;> cases by0 <;> simp <;> omega
  rw [hcm] at h
  rw [hpx_p.1, hpx_p.2.1, hpy_p.1, hpy_p.2.1]
  by_cases hsw : g % 4 ≥ 2
  · have hble : Nat.ble 2 (g % 4) = true := Nat.ble_eq.mpr hsw
    simp only [hble, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [hsw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [domArmV_eq hvty] at h
    rw [domArmV_eq hvtx] at h
    have hax_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tay), ay := flipArm (toArm tax) }
                   else { ax := toArm tay, ay := toArm tax } : LState).ax =
                  (if (g % 2 == 1) = true then flipArm (toArm tay) else toArm tay) := by
      cases g % 2 == 1 <;> rfl
    have hay_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tay), ay := flipArm (toArm tax) }
                   else { ax := toArm tay, ay := toArm tax } : LState).ay =
                  (if (g % 2 == 1) = true then flipArm (toArm tax) else toArm tax) := by
      cases g % 2 == 1 <;> rfl
    rw [hax_eq, hay_eq]
    exact ⟨⟨by omega, h.1.2⟩, h.2⟩
  · have hble : Nat.ble 2 (g % 4) = false := by
      cases hb : Nat.ble 2 (g % 4) with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [hble, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [hsw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [domArmV_eq hvtx] at h
    rw [domArmV_eq hvty] at h
    have hax_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tax), ay := flipArm (toArm tay) }
                   else { ax := toArm tax, ay := toArm tay } : LState).ax =
                  (if (g % 2 == 1) = true then flipArm (toArm tax) else toArm tax) := by
      cases g % 2 == 1 <;> rfl
    have hay_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tax), ay := flipArm (toArm tay) }
                   else { ax := toArm tax, ay := toArm tay } : LState).ay =
                  (if (g % 2 == 1) = true then flipArm (toArm tay) else toArm tay) := by
      cases g % 2 == 1 <;> rfl
    rw [hax_eq, hay_eq]
    exact ⟨⟨by omega, h.1.2⟩, h.2⟩

theorem checkXOutV_sound {ax ay tax tay : ArmV} {lx vx1 vx2 vx3 vx4 vx5 bx ly vy1 vy2 vy3 vy4 vy5 by_ : Nat}
    (hax : ax = .mk lx vx1 vx2 vx3 vx4 vx5 bx) (hay : ay = .mk ly vy1 vy2 vy3 vy4 vy5 by_)
    (hvax : validArmV ax = true) (hvay : validArmV ay = true)
    (hvtx : validArmV tax = true) (hvty : validArmV tay = true)
    (g : Nat) (b0 : Bool) (c1 : Nat)
    {n0 n1 n2 n3 n4 n5 : Nat}
    (hpy : stepArm10 (toArm ay) b0 = (n0, n1, n2, n3, n4, n5))
    (h : checkXOutV lx vx1 vx2 vx3 vx4 vx5 bx ly by_ tax tay g (if b0 then 1 else 0) c1
           n0 n1 n2 n3 n4 n5 = true) :
    checkStepX (toLState ax ay) (applySym (toLState tax tay) g) b0 ((c1 : Int) - 1) = true := by
  subst hax; subst hay
  have hpx_p := toArm_props hvax
  have hpy_p := toArm_props hvay
  dsimp only at hpx_p hpy_p
  unfold checkStepX checkArmDom5 toLState applySym
  unfold checkXOutV at h
  rw [hpy]
  dsimp only at h ⊢
  rw [hpx_p.1, hpx_p.2.1, hpx_p.2.2.1, hpx_p.2.2.2.1, hpx_p.2.2.2.2.1, hpx_p.2.2.2.2.2.1, hpx_p.2.2.2.2.2.2.1,
      hpy_p.1, hpy_p.2.1]
  by_cases hsw : g % 4 ≥ 2
  · have hble : Nat.ble 2 (g % 4) = true := Nat.ble_eq.mpr hsw
    simp only [hble, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [hsw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [domArmV_eq hvtx] at h
    rw [domArmV_eq hvty] at h
    have hax_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tay), ay := flipArm (toArm tax) }
                   else { ax := toArm tay, ay := toArm tax } : LState).ax =
                  (if (g % 2 == 1) = true then flipArm (toArm tay) else toArm tay) := by
      cases g % 2 == 1 <;> rfl
    have hay_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tay), ay := flipArm (toArm tax) }
                   else { ax := toArm tay, ay := toArm tax } : LState).ay =
                  (if (g % 2 == 1) = true then flipArm (toArm tax) else toArm tax) := by
      cases g % 2 == 1 <;> rfl
    rw [hax_eq, hay_eq]
    exact ⟨⟨by omega, h.1.2⟩, h.2⟩
  · have hble : Nat.ble 2 (g % 4) = false := by
      cases hb : Nat.ble 2 (g % 4) with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [hble, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
    simp only [hsw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [domArmV_eq hvty] at h
    rw [domArmV_eq hvtx] at h
    have hax_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tax), ay := flipArm (toArm tay) }
                   else { ax := toArm tax, ay := toArm tay } : LState).ax =
                  (if (g % 2 == 1) = true then flipArm (toArm tax) else toArm tax) := by
      cases g % 2 == 1 <;> rfl
    have hay_eq : (if (g % 2 == 1) = true then { ax := flipArm (toArm tax), ay := flipArm (toArm tay) }
                   else { ax := toArm tax, ay := toArm tay } : LState).ay =
                  (if (g % 2 == 1) = true then flipArm (toArm tay) else toArm tay) := by
      cases g % 2 == 1 <;> rfl
    rw [hax_eq, hay_eq]
    exact ⟨⟨by omega, h.1.2⟩, h.2⟩

theorem checkYOutV_sound {ax ay tax tay : ArmV} {lx vx1 vx2 vx3 vx4 vx5 bx ly vy1 vy2 vy3 vy4 vy5 by_ : Nat}
    (hax : ax = .mk lx vx1 vx2 vx3 vx4 vx5 bx) (hay : ay = .mk ly vy1 vy2 vy3 vy4 vy5 by_)
    (hvax : validArmV ax = true) (hvay : validArmV ay = true)
    (hvtx : validArmV tax = true) (hvty : validArmV tay = true)
    (g : Nat) (b0 : Bool) (c1 : Nat)
    {n0 n1 n2 n3 n4 n5 : Nat}
    (hpx : stepArm10 (toArm ax) b0 = (n0, n1, n2, n3, n4, n5))
    (h : checkXOutV ly vy1 vy2 vy3 vy4 vy5 by_ lx bx tay tax g (if b0 then 1 else 0) c1
           n0 n1 n2 n3 n4 n5 = true) :
    checkStepY (toLState ax ay) (applySym (toLState tax tay) g) b0 ((c1 : Int) - 1) = true := by
  have hxs := checkXOutV_sound hay hax hvay hvax hvty hvtx g b0 c1 hpx h
  unfold checkStepY toLState applySym at hxs ⊢
  by_cases hsw : g % 4 ≥ 2 <;> by_cases hfl : g % 2 == 1 <;>
    simp only [hsw, hfl, ↓reduceIte, Bool.false_eq_true] at hxs ⊢ <;> exact hxs

/-! ### Signed-Shifted Pure-`Nat` Drift Helper -/

def signedHNat (g hOff : Nat) : Nat :=
  cond (Nat.ble 2 (g % 4)) (2 * CERT_H_MAX_NAT - hOff) hOff

theorem signedHNat_eq (g hOff : Nat) (hbound : hOff ≤ 2 * CERT_H_MAX_NAT) :
    (signedHNat g hOff : Int) - CERT_H_MAX = swapSign g * ((hOff : Int) - CERT_H_MAX) := by
  have heq : (CERT_H_MAX_NAT : Int) = CERT_H_MAX := by decide
  unfold signedHNat swapSign
  by_cases hsw : g % 4 ≥ 2
  · have hble : Nat.ble 2 (g % 4) = true := Nat.ble_eq.mpr hsw
    simp only [hble, Bool.cond_true, hsw, ↓reduceIte]
    omega
  · have hble : Nat.ble 2 (g % 4) = false := by
      cases hb : Nat.ble 2 (g % 4) with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    simp only [hble, Bool.cond_false, hsw, ↓reduceIte]
    omega

/-! ### Single-Row Unboxed-Scalar Certificate Checker -/

def checkRow (r : RowV) : Bool :=
  withRow r false fun ax ay v h act cg n0 n1 n2 n3 =>
    if validArmV ax && validArmV ay && Nat.ble v CERT_V_SPAN && Nat.ble h (2 * CERT_H_MAX_NAT) then
      let c0 := cg % 4
      let c1 := (cg / 4) % 4
      let g0 := (cg / 256) % 4
      let g1 := (cg / 1024) % 4
      if Nat.beq act 0 then
        let c2 := (cg / 16) % 4
        let c3 := (cg / 64) % 4
        let g2 := (cg / 4096) % 4
        let g3 := (cg / 16384) % 4
        if Nat.ble (n0 + 1) CERT_R && Nat.ble (n1 + 1) CERT_R &&
           Nat.ble (n2 + 1) CERT_R && Nat.ble (n3 + 1) CERT_R then
          withRow (rowAt n0) false fun ax0 ay0 v0 h0 _ _ _ _ _ _ =>
          withRow (rowAt n1) false fun ax1 ay1 v1 h1 _ _ _ _ _ _ =>
          withRow (rowAt n2) false fun ax2 ay2 v2 h2 _ _ _ _ _ _ =>
          withRow (rowAt n3) false fun ax3 ay3 v3 h3 _ _ _ _ _ _ =>
            let bellOk := Nat.ble
              (CERT_Q * (c0 + c1 + c2 + c3) + v0 + v1 + v2 + v3)
              (4 * CERT_Q + 4 * v + 4 * CERT_PV)
            let sumH := signedHNat g0 h0 + signedHNat g1 h1 + signedHNat g2 h2 + signedHNat g3 h3
            let tgtH := 4 * h
            let driftOk := Nat.ble sumH (tgtH + 8 * CERT_EPS_H) && Nat.ble tgtH (sumH + 8 * CERT_EPS_H)
            if bellOk && driftOk then
              match ax, ay with
              | .mk lx _ _ _ _ _ bx, .mk ly _ _ _ _ _ by_ =>
                withStepArm ay 0 false fun y00 y01 y02 y03 y04 y05 =>
                withStepArm ay 1 false fun y10 y11 y12 y13 y14 y15 =>
                withStepArm ax 0 false fun x00 x01 x02 x03 x04 x05 =>
                withStepArm ax 1 false fun x10 x11 x12 x13 x14 x15 =>
                  checkBothOutV lx bx ly by_ ax0 ay0 g0 0 0 c0 x00 x01 x02 x03 x04 x05 y00 y01 y02 y03 y04 y05 &&
                  checkBothOutV lx bx ly by_ ax1 ay1 g1 0 1 c1 x10 x11 x12 x13 x14 x15 y00 y01 y02 y03 y04 y05 &&
                  checkBothOutV lx bx ly by_ ax2 ay2 g2 1 0 c2 x00 x01 x02 x03 x04 x05 y10 y11 y12 y13 y14 y15 &&
                  checkBothOutV lx bx ly by_ ax3 ay3 g3 1 1 c3 x10 x11 x12 x13 x14 x15 y10 y11 y12 y13 y14 y15
              | _, _ => false
            else false
        else false
      else
        if Nat.ble (n0 + 1) CERT_R && Nat.ble (n1 + 1) CERT_R then
          withRow (rowAt n0) false fun ax0 ay0 v0 h0 _ _ _ _ _ _ =>
          withRow (rowAt n1) false fun ax1 ay1 v1 h1 _ _ _ _ _ _ =>
            let bellOk := Nat.ble
              (CERT_Q * (c0 + c1) + v0 + v1)
              (2 * CERT_Q + 2 * v + CERT_PV)
            if bellOk then
              if Nat.beq act 1 then
                let sumH := 2 * CERT_Q + signedHNat g0 h0 + signedHNat g1 h1
                let tgtH := 2 * h
                let driftOk := Nat.ble sumH (tgtH + 2 * CERT_EPS_H) && Nat.ble tgtH (sumH + 2 * CERT_EPS_H)
                if driftOk then
                  match ax, ay with
                  | .mk lx x1 x2 x3 x4 x5 bx, .mk ly _ _ _ _ _ by_ =>
                    withStepArm ay 0 false fun n00 n01 n02 n03 n04 n05 =>
                    withStepArm ay 1 false fun n10 n11 n12 n13 n14 n15 =>
                      checkXOutV lx x1 x2 x3 x4 x5 bx ly by_ ax0 ay0 g0 0 c0 n00 n01 n02 n03 n04 n05 &&
                      checkXOutV lx x1 x2 x3 x4 x5 bx ly by_ ax1 ay1 g1 1 c1 n10 n11 n12 n13 n14 n15
                  | _, _ => false
                else false
              else
                let sumH := signedHNat g0 h0 + signedHNat g1 h1
                let tgtH := 2 * CERT_Q + 2 * h
                let driftOk := Nat.ble sumH (tgtH + 2 * CERT_EPS_H) && Nat.ble tgtH (sumH + 2 * CERT_EPS_H)
                if driftOk then
                  match ax, ay with
                  | .mk lx _ _ _ _ _ bx, .mk ly y1 y2 y3 y4 y5 by_ =>
                    withStepArm ax 0 false fun n00 n01 n02 n03 n04 n05 =>
                    withStepArm ax 1 false fun n10 n11 n12 n13 n14 n15 =>
                      checkXOutV ly y1 y2 y3 y4 y5 by_ lx bx ay0 ax0 g0 0 c0 n00 n01 n02 n03 n04 n05 &&
                      checkXOutV ly y1 y2 y3 y4 y5 by_ lx bx ay1 ax1 g1 1 c1 n10 n11 n12 n13 n14 n15
                  | _, _ => false
                else false
            else false
        else false
    else false

/-- Guarded row predicate for aligned 64-entry table chunks: vacuously true for `i ≥ CERT_R`. -/
def checkIdx (i : Nat) (r : RowV) : Bool :=
  Nat.ble CERT_R i || checkRow r

/-! ### Row Accessors & Soundness Proof Constructing `CertAuto` -/

def rowState : RowV → LState
  | .mk ax ay _ _ _ _ _ _ _ _ => toLState ax ay
  | .nil => initLState

def rowAct : RowV → Nat
  | .mk _ _ _ _ act _ _ _ _ _ => act
  | .nil => 0

def rowVOff : RowV → Nat
  | .mk _ _ v _ _ _ _ _ _ _ => v
  | .nil => 0

def rowHOff : RowV → Nat
  | .mk _ _ _ h _ _ _ _ _ _ => h
  | .nil => 0

def rowCost1 : RowV → Nat → Nat
  | .mk _ _ _ _ _ cg _ _ _ _, 0 => cg % 4
  | .mk _ _ _ _ _ cg _ _ _ _, 1 => (cg / 4) % 4
  | .mk _ _ _ _ _ cg _ _ _ _, 2 => (cg / 16) % 4
  | .mk _ _ _ _ _ cg _ _ _ _, _ => (cg / 64) % 4
  | .nil, _ => 0

def rowSym : RowV → Nat → Nat
  | .mk _ _ _ _ _ cg _ _ _ _, 0 => (cg / 256) % 4
  | .mk _ _ _ _ _ cg _ _ _ _, 1 => (cg / 1024) % 4
  | .mk _ _ _ _ _ cg _ _ _ _, 2 => (cg / 4096) % 4
  | .mk _ _ _ _ _ cg _ _ _ _, _ => (cg / 16384) % 4
  | .nil, _ => 0

def rowNxt : RowV → Nat → Nat
  | .mk _ _ _ _ _ _ n0 _ _ _, 0 => n0
  | .mk _ _ _ _ _ _ _ n1 _ _, 1 => n1
  | .mk _ _ _ _ _ _ _ _ n2 _, 2 => n2
  | .mk _ _ _ _ _ _ _ _ _ n3, _ => n3
  | .nil, _ => 0

private theorem row_ok_props {r : RowV} (h : checkRow r = true) :
    ∃ ax ay v h0 act cg n0 n1 n2 n3,
      r = .mk ax ay v h0 act cg n0 n1 n2 n3 ∧
      validArmV ax = true ∧ validArmV ay = true ∧
      v ≤ CERT_V_SPAN ∧ h0 ≤ 2 * CERT_H_MAX_NAT := by
  cases r with
  | nil => simp [checkRow, withRow] at h
  | mk ax ay v h0 act cg n0 n1 n2 n3 =>
    unfold checkRow withRow at h
    dsimp only at h
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      exact ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, rfl, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
    · simp at h

/-- Construct a fully certified `CertAuto` once every row `i < CERT_R` passes `checkRow`. -/
def mkCertAuto (hall : ∀ i, i < CERT_R → checkRow (rowAt i) = true) : CertAuto :=
  have hprops : ∀ s < CERT_R,
      ∃ ax ay v h0 act cg n0 n1 n2 n3,
        rowAt s = .mk ax ay v h0 act cg n0 n1 n2 n3 ∧
        validArmV ax = true ∧ validArmV ay = true ∧
        v ≤ CERT_V_SPAN ∧ h0 ≤ 2 * CERT_H_MAX_NAT :=
    fun s hs => row_ok_props (hall s hs)
  have hVspan_eq : (CERT_V_SPAN : Int) = CERT_V_MAX - CERT_V_MIN := by decide
  have hHmax_eq : (CERT_H_MAX_NAT : Int) = CERT_H_MAX := by decide
  { R := CERT_R
    hR := by decide
    Q := CERT_Q
    hQ := by decide
    PV := CERT_PV
    EPS_H := CERT_EPS_H
    V_MIN := CERT_V_MIN
    V_MAX := CERT_V_MAX
    H_MAX := CERT_H_MAX
    hH_MAX := by decide
    hV_range := by decide
    stateOf := fun s => rowState (rowAt s)
    actOf := fun s => rowAct (rowAt s)
    nxtOf := fun s k => rowNxt (rowAt s) k
    symOf := fun s k => rowSym (rowAt s) k
    costOf := fun s k => (rowCost1 (rowAt s) k : Int) - 1
    VOf := fun s => (rowVOff (rowAt s) : Int) + CERT_V_MIN
    HOf := fun s => (rowHOff (rowAt s) : Int) - CERT_H_MAX
    hInit := by rfl
    hV_bounds := fun s hs => by
      obtain ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, heq, _, _, hv, _⟩ := hprops s hs
      rw [heq]; dsimp only [rowVOff]; omega
    hH_bounds := fun s hs => by
      obtain ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, heq, _, _, _, hh⟩ := hprops s hs
      rw [heq]; dsimp only [rowHOff]; omega
    hBoth := fun s hs ha0 => by
      obtain ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, heq, hvax, hvay, hvb, hhb⟩ := hprops s hs
      have hchk := hall s hs
      rw [heq] at hchk ha0 ⊢
      dsimp only [rowAct] at ha0
      subst ha0
      unfold checkRow withRow at hchk
      have hguard : (validArmV ax && validArmV ay && Nat.ble v CERT_V_SPAN && Nat.ble h0 (2 * CERT_H_MAX_NAT)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨hvax, hvay⟩, hvb⟩, hhb⟩
      simp only [hguard, Nat.beq_refl, ↓reduceIte] at hchk
      split at hchk
      · rename_i hnxt
        simp only [Bool.and_eq_true, Nat.ble_eq] at hnxt
        rcases hnxt with ⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩
        obtain ⟨ax0, ay0, v0, hh0, a0, cg0, m00, m01, m02, m03, heq0, hvx0, hvy0, _, hhb0⟩ := hprops n0 (by omega)
        obtain ⟨ax1, ay1, v1, hh1, a1, cg1, m10, m11, m12, m13, heq1, hvx1, hvy1, _, hhb1⟩ := hprops n1 (by omega)
        obtain ⟨ax2, ay2, v2, hh2, a2, cg2, m20, m21, m22, m23, heq2, hvx2, hvy2, _, hhb2⟩ := hprops n2 (by omega)
        obtain ⟨ax3, ay3, v3, hh3, a3, cg3, m30, m31, m32, m33, heq3, hvx3, hvy3, _, hhb3⟩ := hprops n3 (by omega)
        rw [heq0, heq1, heq2, heq3] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hbd
          simp only [Bool.and_eq_true, Nat.ble_eq] at hbd
          rcases hbd with ⟨hbell, ⟨hd1, hd2⟩⟩
          cases ax with
          | nil => simp [validArmV] at hvax
          | mk lx vx1 vx2 vx3 vx4 vx5 bx =>
          cases ay with
          | nil => simp [validArmV] at hvay
          | mk ly vy1 vy2 vy3 vy4 vy5 by_ =>
          dsimp only at hchk
          have hs_y0 := withStepArm_eq hvay false false
          have hs_y1 := withStepArm_eq hvay true false
          have hs_x0 := withStepArm_eq hvax false false
          have hs_x1 := withStepArm_eq hvax true false
          simp only [Bool.false_eq_true, ↓reduceIte] at hs_y0 hs_x0
          simp only [↓reduceIte] at hs_y1 hs_x1
          rw [hs_y0] at hchk
          rcases hpy0 : stepArm10 (toArm (.mk ly vy1 vy2 vy3 vy4 vy5 by_)) false with ⟨y00, y01, y02, y03, y04, y05⟩
          rw [hpy0] at hchk; dsimp only at hchk
          rw [hs_y1] at hchk
          rcases hpy1 : stepArm10 (toArm (.mk ly vy1 vy2 vy3 vy4 vy5 by_)) true with ⟨y10, y11, y12, y13, y14, y15⟩
          rw [hpy1] at hchk; dsimp only at hchk
          rw [hs_x0] at hchk
          rcases hpx0 : stepArm10 (toArm (.mk lx vx1 vx2 vx3 vx4 vx5 bx)) false with ⟨x00, x01, x02, x03, x04, x05⟩
          rw [hpx0] at hchk; dsimp only at hchk
          rw [hs_x1] at hchk
          rcases hpx1 : stepArm10 (toArm (.mk lx vx1 vx2 vx3 vx4 vx5 bx)) true with ⟨x10, x11, x12, x13, x14, x15⟩
          rw [hpx1] at hchk; dsimp only at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨⟨ho0, ho1⟩, ho2⟩, ho3⟩
          refine ⟨?_, ?_, ?_⟩
          · intro k hk
            match k with
            | 0 =>
              simp only [rowNxt, rowState, rowSym, rowCost1, heq0]
              exact ⟨by omega, checkBothOutV_sound rfl rfl hvax hvay hvx0 hvy0 _ false false _ hpx0 hpy0 ho0⟩
            | 1 =>
              simp only [rowNxt, rowState, rowSym, rowCost1, heq1]
              exact ⟨by omega, checkBothOutV_sound rfl rfl hvax hvay hvx1 hvy1 _ false true _ hpx1 hpy0 ho1⟩
            | 2 =>
              simp only [rowNxt, rowState, rowSym, rowCost1, heq2]
              exact ⟨by omega, checkBothOutV_sound rfl rfl hvax hvay hvx2 hvy2 _ true false _ hpx0 hpy1 ho2⟩
            | 3 =>
              simp only [rowNxt, rowState, rowSym, rowCost1, heq3]
              exact ⟨by omega, checkBothOutV_sound rfl rfl hvax hvay hvx3 hvy3 _ true true _ hpx1 hpy1 ho3⟩
            | k + 4 => omega
          · simp only [rowCost1, rowNxt, heq0, heq1, heq2, heq3, rowVOff]
            have hmul : (CERT_Q : Int) * (((cg % 4 : Nat) : Int) - 1 + (((cg / 4 % 4 : Nat) : Int) - 1) +
                (((cg / 16 % 4 : Nat) : Int) - 1) + (((cg / 64 % 4 : Nat) : Int) - 1)) =
                ((CERT_Q * (cg % 4 + cg / 4 % 4 + cg / 16 % 4 + cg / 64 % 4) : Nat) : Int) - 4 * (CERT_Q : Int) := by
              rw [Int.natCast_mul]
              have hsum : ((cg % 4 + cg / 4 % 4 + cg / 16 % 4 + cg / 64 % 4 : Nat) : Int) =
                  (cg % 4 : Nat) + (cg / 4 % 4 : Nat) + (cg / 16 % 4 : Nat) + (cg / 64 % 4 : Nat) := by omega
              rw [hsum]
              have h4 : (CERT_Q : Int) * 4 = 4 * (CERT_Q : Int) := Int.mul_comm _ _
              rw [← h4, ← Int.mul_sub]; congr 1; omega
            rw [hmul]; omega
          · simp only [rowSym, rowNxt, heq0, heq1, heq2, heq3, rowHOff]
            rw [← signedHNat_eq (cg / 256 % 4) hh0 hhb0,
                ← signedHNat_eq (cg / 1024 % 4) hh1 hhb1,
                ← signedHNat_eq (cg / 4096 % 4) hh2 hhb2,
                ← signedHNat_eq (cg / 16384 % 4) hh3 hhb3]
            omega
        · simp at hchk
      · simp at hchk
    hX := fun s hs ha1 => by
      obtain ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, heq, hvax, hvay, hvb, hhb⟩ := hprops s hs
      have hchk := hall s hs
      rw [heq] at hchk ha1 ⊢
      dsimp only [rowAct] at ha1
      subst ha1
      unfold checkRow withRow at hchk
      have hguard : (validArmV ax && validArmV ay && Nat.ble v CERT_V_SPAN && Nat.ble h0 (2 * CERT_H_MAX_NAT)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨hvax, hvay⟩, hvb⟩, hhb⟩
      simp only [hguard, ↓reduceIte] at hchk
      change (if Nat.ble (n0 + 1) CERT_R && Nat.ble (n1 + 1) CERT_R then _ else false) = true at hchk
      split at hchk
      · rename_i hnxt
        simp only [Bool.and_eq_true, Nat.ble_eq] at hnxt
        rcases hnxt with ⟨hn0, hn1⟩
        obtain ⟨ax0, ay0, v0, hh0, a0, cg0, m00, m01, m02, m03, heq0, hvx0, hvy0, _, hhb0⟩ := hprops n0 (by omega)
        obtain ⟨ax1, ay1, v1, hh1, a1, cg1, m10, m11, m12, m13, heq1, hvx1, hvy1, _, hhb1⟩ := hprops n1 (by omega)
        rw [heq0, heq1] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hbell
          simp only [Nat.ble_eq] at hbell
          simp only [Nat.beq_refl, ↓reduceIte] at hchk
          split at hchk
          · rename_i hdrift
            simp only [Bool.and_eq_true, Nat.ble_eq] at hdrift
            rcases hdrift with ⟨hd1, hd2⟩
            cases ax with
            | nil => simp [validArmV] at hvax
            | mk lx vx1 vx2 vx3 vx4 vx5 bx =>
            cases ay with
            | nil => simp [validArmV] at hvay
            | mk ly vy1 vy2 vy3 vy4 vy5 by_ =>
            dsimp only at hchk
            have hs_y0 := withStepArm_eq hvay false false
            have hs_y1 := withStepArm_eq hvay true false
            simp only [Bool.false_eq_true, ↓reduceIte] at hs_y0
            simp only [↓reduceIte] at hs_y1
            rw [hs_y0] at hchk
            rcases hpy0 : stepArm10 (toArm (.mk ly vy1 vy2 vy3 vy4 vy5 by_)) false with ⟨y00, y01, y02, y03, y04, y05⟩
            rw [hpy0] at hchk; dsimp only at hchk
            rw [hs_y1] at hchk
            rcases hpy1 : stepArm10 (toArm (.mk ly vy1 vy2 vy3 vy4 vy5 by_)) true with ⟨y10, y11, y12, y13, y14, y15⟩
            rw [hpy1] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨ho0, ho1⟩
            refine ⟨?_, ?_, ?_⟩
            · intro k hk
              match k with
              | 0 =>
                simp only [rowNxt, rowState, rowSym, rowCost1, heq0]
                exact ⟨by omega, checkXOutV_sound rfl rfl hvax hvay hvx0 hvy0 _ false _ hpy0 ho0⟩
              | 1 =>
                simp only [rowNxt, rowState, rowSym, rowCost1, heq1]
                exact ⟨by omega, checkXOutV_sound rfl rfl hvax hvay hvx1 hvy1 _ true _ hpy1 ho1⟩
              | k + 2 => omega
            · simp only [rowCost1, rowNxt, heq0, heq1, rowVOff]
              have hmul : (CERT_Q : Int) * (((cg % 4 : Nat) : Int) - 1 + (((cg / 4 % 4 : Nat) : Int) - 1)) =
                  ((CERT_Q * (cg % 4 + cg / 4 % 4) : Nat) : Int) - 2 * (CERT_Q : Int) := by
                rw [Int.natCast_mul]
                have hsum : ((cg % 4 + cg / 4 % 4 : Nat) : Int) = (cg % 4 : Nat) + (cg / 4 % 4 : Nat) := by omega
                rw [hsum]
                have h2 : (CERT_Q : Int) * 2 = 2 * (CERT_Q : Int) := Int.mul_comm _ _
                rw [← h2, ← Int.mul_sub]; congr 1; omega
              rw [hmul]; omega
            · simp only [rowSym, rowNxt, heq0, heq1, rowHOff]
              rw [← signedHNat_eq (cg / 256 % 4) hh0 hhb0,
                  ← signedHNat_eq (cg / 1024 % 4) hh1 hhb1]
              omega
          · simp at hchk
        · simp at hchk
      · simp at hchk
    hY := fun s hs ha0 ha1 => by
      obtain ⟨ax, ay, v, h0, act, cg, n0, n1, n2, n3, heq, hvax, hvay, hvb, hhb⟩ := hprops s hs
      have hchk := hall s hs
      rw [heq] at hchk ha0 ha1 ⊢
      dsimp only [rowAct] at ha0 ha1
      have hact0 : Nat.beq act 0 = false := by
        cases hb : Nat.beq act 0 with | false => rfl | true => have := Nat.beq_eq.mp hb; omega
      have hact1 : Nat.beq act 1 = false := by
        cases hb : Nat.beq act 1 with | false => rfl | true => have := Nat.beq_eq.mp hb; omega
      unfold checkRow withRow at hchk
      have hguard : (validArmV ax && validArmV ay && Nat.ble v CERT_V_SPAN && Nat.ble h0 (2 * CERT_H_MAX_NAT)) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨hvax, hvay⟩, hvb⟩, hhb⟩
      simp only [hguard, hact0, hact1, Bool.false_eq_true, ↓reduceIte] at hchk
      split at hchk
      · rename_i hnxt
        simp only [Bool.and_eq_true, Nat.ble_eq] at hnxt
        rcases hnxt with ⟨hn0, hn1⟩
        obtain ⟨ax0, ay0, v0, hh0, a0, cg0, m00, m01, m02, m03, heq0, hvx0, hvy0, _, hhb0⟩ := hprops n0 (by omega)
        obtain ⟨ax1, ay1, v1, hh1, a1, cg1, m10, m11, m12, m13, heq1, hvx1, hvy1, _, hhb1⟩ := hprops n1 (by omega)
        rw [heq0, heq1] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hbell
          simp only [Nat.ble_eq] at hbell
          split at hchk
          · rename_i hdrift
            simp only [Bool.and_eq_true, Nat.ble_eq] at hdrift
            rcases hdrift with ⟨hd1, hd2⟩
            cases ax with
            | nil => simp [validArmV] at hvax
            | mk lx vx1 vx2 vx3 vx4 vx5 bx =>
            cases ay with
            | nil => simp [validArmV] at hvay
            | mk ly vy1 vy2 vy3 vy4 vy5 by_ =>
            dsimp only at hchk
            have hs_x0 := withStepArm_eq hvax false false
            have hs_x1 := withStepArm_eq hvax true false
            simp only [Bool.false_eq_true, ↓reduceIte] at hs_x0
            simp only [↓reduceIte] at hs_x1
            rw [hs_x0] at hchk
            rcases hpx0 : stepArm10 (toArm (.mk lx vx1 vx2 vx3 vx4 vx5 bx)) false with ⟨x00, x01, x02, x03, x04, x05⟩
            rw [hpx0] at hchk; dsimp only at hchk
            rw [hs_x1] at hchk
            rcases hpx1 : stepArm10 (toArm (.mk lx vx1 vx2 vx3 vx4 vx5 bx)) true with ⟨x10, x11, x12, x13, x14, x15⟩
            rw [hpx1] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨ho0, ho1⟩
            refine ⟨?_, ?_, ?_⟩
            · intro k hk
              match k with
              | 0 =>
                simp only [rowNxt, rowState, rowSym, rowCost1, heq0]
                exact ⟨by omega, checkYOutV_sound rfl rfl hvax hvay hvx0 hvy0 _ false _ hpx0 ho0⟩
              | 1 =>
                simp only [rowNxt, rowState, rowSym, rowCost1, heq1]
                exact ⟨by omega, checkYOutV_sound rfl rfl hvax hvay hvx1 hvy1 _ true _ hpx1 ho1⟩
              | k + 2 => omega
            · simp only [rowCost1, rowNxt, heq0, heq1, rowVOff]
              have hmul : (CERT_Q : Int) * (((cg % 4 : Nat) : Int) - 1 + (((cg / 4 % 4 : Nat) : Int) - 1)) =
                  ((CERT_Q * (cg % 4 + cg / 4 % 4) : Nat) : Int) - 2 * (CERT_Q : Int) := by
                rw [Int.natCast_mul]
                have hsum : ((cg % 4 + cg / 4 % 4 : Nat) : Int) = (cg % 4 : Nat) + (cg / 4 % 4 : Nat) := by omega
                rw [hsum]
                have h2 : (CERT_Q : Int) * 2 = 2 * (CERT_Q : Int) := Int.mul_comm _ _
                rw [← h2, ← Int.mul_sub]; congr 1; omega
              rw [hmul]; omega
            · simp only [rowSym, rowNxt, heq0, heq1, rowHOff]
              rw [← signedHNat_eq (cg / 256 % 4) hh0 hhb0,
                  ← signedHNat_eq (cg / 1024 % 4) hh1 hhb1]
              omega
          · simp at hchk
        · simp at hchk
      · simp at hchk }

end C91a
