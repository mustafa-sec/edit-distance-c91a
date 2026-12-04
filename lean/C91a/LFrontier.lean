/-
  C91a/LFrontier.lean: Standalone Pure Lean 4.36.0 (`Init`-only) formalization of
  the active-arm L-frontier dynamic-programming state (arm length <= 5), 4-fold
  symmetry (bit-flip and X <-> Y swap), unrolled pure-Nat DP step & dominance
  checkers, and complete soundness proofs against exact Levenshtein `ed`.
-/

import C91a.EditDist

namespace C91a

/-! ### Packed Arm & State Representation (`len <= 5`) -/

/-- Power of 2 for `r <= 6` (avoids `Nat.pow` overhead in kernel reduction). -/
def pow2Small : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | r => 2 ^ r

theorem pow2Small_eq (r : Nat) : pow2Small r = 2 ^ r := by
  match r with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | r + 7 => rfl

/-- Power of 4 for `r <= 5`. -/
def pow4Small : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 16
  | 3 => 64
  | 4 => 256
  | 5 => 1024
  | r => 4 ^ r

/-- An arm of length `len <= 5`:
    - `len`: active arm length (capped at `5`)
    - `diffs`: 5 base-4 digits (`0` = `-1`, `1` = `0`, `2` = `+1`)
    - `bits`: lowest `len` bits (`bit r` = `(bits / 2^r) % 2 == 1`) -/
structure Arm where
  len : Nat
  diffs : Nat
  bits : Nat

/-- Full L-frontier state: pair of X-arm and Y-arm. -/
structure LState where
  ax : Arm
  ay : Arm

/-- Unpack an 18-bit arm word `len * 32768 + diffs * 32 + bits`. -/
def unpackArm (w : Nat) : Arm :=
  { len := min (w / 32768) 5
    diffs := (w / 32) % 1024
    bits := w % 32 }

/-- Unpack a 36-bit state word `armX * 262144 + armY`. -/
def unpackState (pk : Nat) : LState :=
  { ax := unpackArm (pk / 262144)
    ay := unpackArm (pk % 262144) }

/-- Empty initial state (`lx = 0, ly = 0`, all diffs `+1`). -/
def initLState : LState :=
  { ax := { len := 0, diffs := 0, bits := 0 }
    ay := { len := 0, diffs := 0, bits := 0 } }

/-- Effective arm length (always `<= 5`). -/
def armLen (a : Arm) : Nat := min a.len 5

/-- Shifted diff `d ∈ {0, 1, 2}` (representing `Int` diff `d - 1 ∈ {-1, 0, +1}`) at index `r`. -/
def armDiffNat (a : Arm) (r : Nat) : Nat :=
  if r < armLen a then min ((a.diffs / pow4Small r) % 4) 2 else 2

/-- Bit `r` of arm `a`. -/
def armBit (a : Arm) (r : Nat) : Bool :=
  ((a.bits / pow2Small r) % 2) == 1

/-- Exact `Int` relative DP offset along arm `a` at distance `r` from the corner. -/
def armVal (a : Arm) : Nat → Int
  | 0 => 0
  | r + 1 => armVal a r + ((armDiffNat a r : Int) - 1)

/-- Shifted `Nat` arm offset `10 + armVal a r` for `r <= 6` (always in `[4, 16]`). -/
def armVal10 (a : Arm) : Nat → Nat
  | 0 => 10
  | r + 1 => armVal10 a r + armDiffNat a r - 1

theorem armDiffNat_le_two (a : Arm) (r : Nat) : armDiffNat a r ≤ 2 := by
  unfold armDiffNat; split <;> omega

theorem armDiffNat_ge_five (a : Arm) (r : Nat) (hr : 5 ≤ r) : armDiffNat a r = 2 := by
  unfold armDiffNat armLen
  have : ¬(r < min a.len 5) := by omega
  simp [this]

theorem armVal_ge_five (a : Arm) (r : Nat) (hr : 5 ≤ r) :
    armVal a r = armVal a 5 + ((r - 5 : Nat) : Int) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h5 : r = 4
    · subst h5; simp
    · have hr5 : 5 ≤ r := by omega
      simp only [armVal, ih hr5, armDiffNat_ge_five a r hr5]
      omega

theorem armVal_ge_six (a : Arm) (r : Nat) (hr : 6 ≤ r) :
    armVal a r = armVal a 6 + ((r - 6 : Nat) : Int) := by
  have h1 := armVal_ge_five a r (by omega)
  have h2 := armVal_ge_five a 6 (by omega)
  omega

theorem armVal10_ge (a : Arm) (r : Nat) (hr : r ≤ 6) : 10 - r ≤ armVal10 a r := by
  induction r with
  | zero => simp [armVal10]
  | succ r ih =>
    simp only [armVal10]
    have h1 := ih (by omega)
    omega

theorem armVal10_eq (a : Arm) (r : Nat) (hr : r ≤ 6) :
    (armVal10 a r : Int) = 10 + armVal a r := by
  induction r with
  | zero => simp [armVal10, armVal]
  | succ r ih =>
    simp only [armVal10, armVal]
    have h1 := ih (by omega)
    have h2 := armVal10_ge a r (by omega)
    have h3 := armDiffNat_le_two a r
    omega

/-! ### 4-Fold Symmetry (`g ∈ {0=id, 1=flip, 2=swap, 3=swap+flip}`) -/

def flipArm (a : Arm) : Arm :=
  let l := armLen a
  let m := pow2Small l - 1
  { len := l, diffs := a.diffs, bits := m - (a.bits % pow2Small l) }

def applySym (s : LState) (g : Nat) : LState :=
  let s1 := if g % 4 ≥ 2 then { ax := s.ay, ay := s.ax } else s
  if g % 2 == 1 then { ax := flipArm s1.ax, ay := flipArm s1.ay } else s1

theorem armLen_flip (a : Arm) : armLen (flipArm a) = armLen a := by
  simp only [flipArm, armLen]
  omega

theorem armDiffNat_flip (a : Arm) (r : Nat) : armDiffNat (flipArm a) r = armDiffNat a r := by
  unfold armDiffNat
  rw [armLen_flip]
  rfl

theorem armVal_flip (a : Arm) (r : Nat) : armVal (flipArm a) r = armVal a r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [armVal, ih, armDiffNat_flip]

private theorem bit_sub_mask (l x r : Nat) (hr : r < l) (hx : x < 2 ^ l) :
    (((2 ^ l - 1 - x) / 2 ^ r) % 2 == 1) = !(((x / 2 ^ r) % 2) == 1) := by
  have hpow : 2 ^ l = 2 ^ r * 2 ^ (l - r) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hr)]
  have hpos_r : 0 < 2 ^ r := Nat.pow_pos (by omega)
  have hpos_lr : 0 < 2 ^ (l - r) := Nat.pow_pos (by omega)
  have hq : x / 2 ^ r < 2 ^ (l - r) := by
    rw [Nat.div_lt_iff_lt_mul hpos_r]
    rw [Nat.mul_comm, ← hpow]; exact hx
  have hrem : x % 2 ^ r < 2 ^ r := Nat.mod_lt x hpos_r
  have hx_eq : x = (x / 2 ^ r) * 2 ^ r + x % 2 ^ r := by
    have := Nat.div_add_mod x (2 ^ r)
    rw [Nat.mul_comm] at this; exact this.symm
  have hmul1 : (2 ^ (l - r) - 1 - x / 2 ^ r) * 2 ^ r + (x / 2 ^ r) * 2 ^ r = (2 ^ (l - r) - 1) * 2 ^ r := by
    rw [← Nat.add_mul]; congr 1; omega
  have hmul2 : (2 ^ (l - r) - 1) * 2 ^ r + 2 ^ r = 2 ^ l := by
    have hstep : (2 ^ (l - r) - 1) + 1 = 2 ^ (l - r) := by omega
    calc (2 ^ (l - r) - 1) * 2 ^ r + 2 ^ r
        = (2 ^ (l - r) - 1) * 2 ^ r + 1 * 2 ^ r := by rw [Nat.one_mul]
      _ = ((2 ^ (l - r) - 1) + 1) * 2 ^ r := by rw [Nat.add_mul]
      _ = 2 ^ (l - r) * 2 ^ r := by rw [hstep]
      _ = 2 ^ l := by rw [Nat.mul_comm, ← hpow]
  have hdecomp : 2 ^ l - 1 - x = (2 ^ (l - r) - 1 - x / 2 ^ r) * 2 ^ r + (2 ^ r - 1 - x % 2 ^ r) := by
    omega
  have hdiv : (2 ^ l - 1 - x) / 2 ^ r = 2 ^ (l - r) - 1 - x / 2 ^ r := by
    have hmul_div : ((2 ^ (l - r) - 1 - x / 2 ^ r) * 2 ^ r + (2 ^ r - 1 - x % 2 ^ r)) / 2 ^ r =
        (2 ^ (l - r) - 1 - x / 2 ^ r) + (2 ^ r - 1 - x % 2 ^ r) / 2 ^ r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_r, Nat.add_comm]
    rw [hdecomp, hmul_div]
    have hsmall : (2 ^ r - 1 - x % 2 ^ r) / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsmall, Nat.add_zero]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (l - r) := by
    have hk : l - r = (l - r - 1) + 1 := by omega
    rw [hk, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  obtain ⟨k, hk⟩ := heven
  have hodd : (2 ^ (l - r) - 1 - x / 2 ^ r) % 2 = 1 - (x / 2 ^ r) % 2 := by omega
  rw [hodd]
  have hmod2 : x / 2 ^ r % 2 = 0 ∨ x / 2 ^ r % 2 = 1 := by omega
  rcases hmod2 with h | h <;> simp [h]

theorem armBit_flip (a : Arm) (r : Nat) (hr : r < armLen a) :
    armBit (flipArm a) r = !armBit a r := by
  unfold armBit flipArm
  dsimp only
  rw [pow2Small_eq (armLen a), pow2Small_eq r]
  have hpos : 0 < 2 ^ armLen a := Nat.pow_pos (by omega)
  have hlt : a.bits % 2 ^ armLen a < 2 ^ armLen a := Nat.mod_lt _ hpos
  rw [bit_sub_mask (armLen a) (a.bits % 2 ^ armLen a) r hr hlt]
  congr 1
  have hb := bitFn_mod_pow a.bits (armLen a) r hr
  unfold bitFn at hb
  exact hb

/-- Symmetry action on infinite bitstreams and coordinates. -/
def symX (g : Nat) (X Y : Nat → Bool) : Nat → Bool :=
  let U := if g % 4 ≥ 2 then Y else X
  if g % 2 == 1 then (fun t => !U t) else U

def symY (g : Nat) (X Y : Nat → Bool) : Nat → Bool :=
  let V := if g % 4 ≥ 2 then X else Y
  if g % 2 == 1 then (fun t => !V t) else V

def symI (g : Nat) (i j : Nat) : Nat := if g % 4 ≥ 2 then j else i
def symJ (g : Nat) (i j : Nat) : Nat := if g % 4 ≥ 2 then i else j

theorem ed_sym_group (g : Nat) (X Y : Nat → Bool) (i j : Nat) :
    ed (symX g X Y) (symY g X Y) (symI g i j) (symJ g i j) = ed X Y i j := by
  unfold symX symY symI symJ
  split <;> split
  · rw [ed_flip, ed_sym]
  · rw [ed_sym]
  · rw [ed_flip]
  · rfl

/-! ### Exact Soundness Invariant -/

/-- `Sound X Y i j base s` means state `s` at corner `(i, j)` with corner upper bound `base`
    validly majorizes exact Levenshtein `ed X Y` along both arms and stores exact recent bits. -/
structure Sound (X Y : Nat → Bool) (i j : Nat) (base : Int) (s : LState) : Prop where
  hx_len : armLen s.ax ≤ i
  hy_len : armLen s.ay ≤ j
  hx_bits : ∀ r, r < armLen s.ax → armBit s.ax r = X (i - 1 - r)
  hy_bits : ∀ r, r < armLen s.ay → armBit s.ay r = Y (j - 1 - r)
  hx_val : ∀ r, r ≤ i → (ed X Y (i - r) j : Int) ≤ base + armVal s.ax r
  hy_val : ∀ r, r ≤ j → (ed X Y i (j - r) : Int) ≤ base + armVal s.ay r

theorem ed_le_of_sound {X Y : Nat → Bool} {i j : Nat} {base : Int} {s : LState}
    (hs : Sound X Y i j base s) : (ed X Y i j : Int) ≤ base := by
  have h := hs.hx_val 0 (Nat.zero_le i)
  simpa [armVal] using h

theorem sound_init (X Y : Nat → Bool) : Sound X Y 0 0 0 initLState where
  hx_len := by decide
  hy_len := by decide
  hx_bits := fun r hr => by simp [initLState, armLen] at hr
  hy_bits := fun r hr => by simp [initLState, armLen] at hr
  hx_val := fun r hr => by
    have : r = 0 := by omega
    subst this; simp [ed_zero_left, armVal]
  hy_val := fun r hr => by
    have : r = 0 := by omega
    subst this; simp [ed_zero_left, armVal]

theorem sound_of_applySym {X Y : Nat → Bool} {i j : Nat} {base : Int} {s : LState} {g : Nat}
    (hs : Sound (symX g X Y) (symY g X Y) (symI g i j) (symJ g i j) base s) :
    Sound X Y i j base (applySym s g) := by
  unfold applySym
  unfold symX symY symI symJ at hs
  by_cases hsw : g % 4 ≥ 2
  · by_cases hfl : g % 2 == 1
    · simp only [hsw, hfl, ↓reduceIte] at hs ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [armLen_flip]; exact hs.hy_len
      · rw [armLen_flip]; exact hs.hx_len
      · intro r hr
        rw [armLen_flip] at hr
        rw [armBit_flip _ r hr, hs.hy_bits r hr, Bool.not_not]
      · intro r hr
        rw [armLen_flip] at hr
        rw [armBit_flip _ r hr, hs.hx_bits r hr, Bool.not_not]
      · intro r hr
        rw [armVal_flip]
        have h := hs.hy_val r hr
        rwa [ed_flip, ed_sym] at h
      · intro r hr
        rw [armVal_flip]
        have h := hs.hx_val r hr
        rwa [ed_flip, ed_sym] at h
    · simp only [hsw, hfl, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      refine ⟨hs.hy_len, hs.hx_len, hs.hy_bits, hs.hx_bits, ?_, ?_⟩
      · intro r hr; have h := hs.hy_val r hr; rwa [ed_sym] at h
      · intro r hr; have h := hs.hx_val r hr; rwa [ed_sym] at h
  · by_cases hfl : g % 2 == 1
    · simp only [hsw, hfl, ↓reduceIte] at hs ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [armLen_flip]; exact hs.hx_len
      · rw [armLen_flip]; exact hs.hy_len
      · intro r hr
        rw [armLen_flip] at hr
        rw [armBit_flip _ r hr, hs.hx_bits r hr, Bool.not_not]
      · intro r hr
        rw [armLen_flip] at hr
        rw [armBit_flip _ r hr, hs.hy_bits r hr, Bool.not_not]
      · intro r hr
        rw [armVal_flip]
        have h := hs.hx_val r hr
        rwa [ed_flip] at h
      · intro r hr
        rw [armVal_flip]
        have h := hs.hy_val r hr
        rwa [ed_flip] at h
    · simp only [hsw, hfl, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      exact hs

theorem sound_to_applySym {X Y : Nat → Bool} {i j : Nat} {base : Int} {s : LState} {g : Nat}
    (hs : Sound X Y i j base (applySym s g)) :
    Sound (symX g X Y) (symY g X Y) (symI g i j) (symJ g i j) base s := by
  unfold applySym at hs
  unfold symX symY symI symJ
  by_cases hsw : g % 4 ≥ 2
  · by_cases hfl : g % 2 == 1
    · simp only [hsw, hfl, ↓reduceIte] at hs ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hs.hy_len; rwa [armLen_flip] at h
      · have h := hs.hx_len; rwa [armLen_flip] at h
      · intro r hr
        have hb := hs.hy_bits r (by rw [armLen_flip]; exact hr)
        rw [armBit_flip _ r hr] at hb
        cases h1 : armBit s.ax r <;> cases h2 : Y (j - 1 - r) <;> simp_all
      · intro r hr
        have hb := hs.hx_bits r (by rw [armLen_flip]; exact hr)
        rw [armBit_flip _ r hr] at hb
        cases h1 : armBit s.ay r <;> cases h2 : X (i - 1 - r) <;> simp_all
      · intro r hr
        rw [ed_flip, ed_sym]
        have hv := hs.hy_val r hr; rwa [armVal_flip] at hv
      · intro r hr
        rw [ed_flip, ed_sym]
        have hv := hs.hx_val r hr; rwa [armVal_flip] at hv
    · simp only [hsw, hfl, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      refine ⟨hs.hy_len, hs.hx_len, hs.hy_bits, hs.hx_bits, ?_, ?_⟩
      · intro r hr; rw [ed_sym]; exact hs.hy_val r hr
      · intro r hr; rw [ed_sym]; exact hs.hx_val r hr
  · by_cases hfl : g % 2 == 1
    · simp only [hsw, hfl, ↓reduceIte] at hs ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hs.hx_len; rwa [armLen_flip] at h
      · have h := hs.hy_len; rwa [armLen_flip] at h
      · intro r hr
        have hb := hs.hx_bits r (by rw [armLen_flip]; exact hr)
        rw [armBit_flip _ r hr] at hb
        cases h1 : armBit s.ax r <;> cases h2 : X (i - 1 - r) <;> simp_all
      · intro r hr
        have hb := hs.hy_bits r (by rw [armLen_flip]; exact hr)
        rw [armBit_flip _ r hr] at hb
        cases h1 : armBit s.ay r <;> cases h2 : Y (j - 1 - r) <;> simp_all
      · intro r hr
        rw [ed_flip]
        have hv := hs.hx_val r hr; rwa [armVal_flip] at hv
      · intro r hr
        rw [ed_flip]
        have hv := hs.hy_val r hr; rwa [armVal_flip] at hv
    · simp only [hsw, hfl, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      exact hs

/-! ### Unrolled Pure-`Nat` DP Row Update & Dominance Checkers -/

/-- One backward DP cell update (named helper prevents exponential `whnf` blowup in proofs). -/
def cellUpdate10 (a : Arm) (b : Bool) (r vr vr1 nr1 : Nat) : Nat :=
  let cr := if r < armLen a then (if armBit a r == b then 0 else 1) else 1
  min (vr1 + cr) (min (vr + 1) (nr1 + 1))

/-- Exact unrolled 5-cell DP row update shifted by `+10`.
    Returns `(n0, n1, n2, n3, n4, n5)` where `n_r` majorizes `10 + (DP(i+1, j-r) - base)`. -/
def stepArm10 (a : Arm) (b : Bool) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let v0 := 10
  let v1 := armVal10 a 1
  let v2 := armVal10 a 2
  let v3 := armVal10 a 3
  let v4 := armVal10 a 4
  let v5 := armVal10 a 5
  let n5 := v5 + 1
  let n4 := cellUpdate10 a b 4 v4 v5 n5
  let n3 := cellUpdate10 a b 3 v3 v4 n4
  let n2 := cellUpdate10 a b 2 v2 v3 n3
  let n1 := cellUpdate10 a b 1 v1 v2 n2
  let n0 := cellUpdate10 a b 0 v0 v1 n1
  (n0, n1, n2, n3, n4, n5)

/-- Check that arm `tgt` dominates a 6-cell frontier `(t1..t6)` relative to `corner10`,
    with bit-prefix `bits` of valid length `availLen`. -/
def checkArmDom6 (tgt : Arm) (corner10 t1 t2 t3 t4 t5 t6 : Nat) (availLen bits : Nat) : Bool :=
  let l := armLen tgt
  let m := pow2Small l
  Nat.ble l availLen &&
  Nat.beq (bits % m) (tgt.bits % m) &&
  Nat.ble (t1 + 10) (armVal10 tgt 1 + corner10) &&
  Nat.ble (t2 + 10) (armVal10 tgt 2 + corner10) &&
  Nat.ble (t3 + 10) (armVal10 tgt 3 + corner10) &&
  Nat.ble (t4 + 10) (armVal10 tgt 4 + corner10) &&
  Nat.ble (t5 + 10) (armVal10 tgt 5 + corner10) &&
  Nat.ble (t6 + 10) (armVal10 tgt 6 + corner10)

/-- Same check for a 5-cell frontier (outer extension has diff `+1`, so `t6 = t5 + 1`). -/
def checkArmDom5 (tgt : Arm) (corner10 t1 t2 t3 t4 t5 : Nat) (availLen bits : Nat) : Bool :=
  checkArmDom6 tgt corner10 t1 t2 t3 t4 t5 (t5 + 1) availLen bits

/-- Soundness checker for `stepX` (`i -> i + 1`, reading bit `b`). -/
def checkStepX (s tgt : LState) (b : Bool) (cost : Int) : Bool :=
  let (n0, n1, n2, n3, n4, n5) := stepArm10 s.ay b
  let bNat := if b then 1 else 0
  let x1 := armVal10 s.ax 1
  let x2 := armVal10 s.ax 2
  let x3 := armVal10 s.ax 3
  let x4 := armVal10 s.ax 4
  let x5 := armVal10 s.ax 5
  decide ((n0 : Int) - 10 = cost) &&
  checkArmDom5 tgt.ay n0 n1 n2 n3 n4 n5 (armLen s.ay) s.ay.bits &&
  checkArmDom6 tgt.ax n0 10 x1 x2 x3 x4 x5 (armLen s.ax + 1) (2 * s.ax.bits + bNat)

/-- Soundness checker for `stepY` (`j -> j + 1`, reading bit `b`), defined by exact symmetry. -/
def checkStepY (s tgt : LState) (b : Bool) (cost : Int) : Bool :=
  checkStepX { ax := s.ay, ay := s.ax } { ax := tgt.ay, ay := tgt.ax } b cost

/-- Soundness checker for `stepBoth` (`(i, j) -> (i + 1, j + 1)`, reading `(bx, by_)`). -/
def checkStepBoth (s tgt : LState) (bx by_ : Bool) (cost : Int) : Bool :=
  let (ny0, ny1, ny2, ny3, ny4, ny5) := stepArm10 s.ay bx
  let (nx0, nx1, nx2, nx3, nx4, nx5) := stepArm10 s.ax by_
  let corner10 := min (10 + (if bx == by_ then 0 else 1)) (min (ny0 + 1) (nx0 + 1))
  let bxNat := if bx then 1 else 0
  let byNat := if by_ then 1 else 0
  decide ((corner10 : Int) - 10 = cost) &&
  checkArmDom6 tgt.ax corner10 nx0 nx1 nx2 nx3 nx4 nx5 (armLen s.ax + 1) (2 * s.ax.bits + bxNat) &&
  checkArmDom6 tgt.ay corner10 ny0 ny1 ny2 ny3 ny4 ny5 (armLen s.ay + 1) (2 * s.ay.bits + byNat)

/-! ### Complete Soundness Proofs for `checkStepX`, `checkStepY`, `checkStepBoth` -/

private theorem armBit_of_mod_eq (bits1 bits2 l r : Nat) (hr : r < l)
    (hmod : bits1 % 2 ^ l = bits2 % 2 ^ l) :
    ((bits1 / 2 ^ r) % 2 == 1) = ((bits2 / 2 ^ r) % 2 == 1) := by
  have h1 := bitFn_mod_pow bits1 l r hr
  have h2 := bitFn_mod_pow bits2 l r hr
  unfold bitFn at h1 h2
  rw [← h1, ← h2, hmod]

private theorem shift_bit_eq (X : Nat → Bool) (i bits availLen r : Nat)
    (hbits : ∀ k, k < availLen → ((bits / 2 ^ k) % 2 == 1) = X (i - 1 - k))
    (hr : r < availLen + 1) :
    (((2 * bits + (if X i then 1 else 0)) / 2 ^ r) % 2 == 1) = X (i + 1 - 1 - r) := by
  cases r with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero]
    cases X i <;> simp
  | succ r =>
    have hr' : r < availLen := by omega
    have hidx : i + 1 - 1 - (r + 1) = i - 1 - r := by omega
    rw [hidx]
    have hdiv : (2 * bits + (if X i then 1 else 0)) / 2 ^ (r + 1) = bits / 2 ^ r := by
      cases X i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_div_mul_left _ _ (by omega)]
      · simp only [↓reduceIte]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
        have h1 : (2 * bits + 1) / 2 = bits := by omega
        rw [h1]
    rw [hdiv]
    exact hbits r hr'

private theorem cell_step_sound (X Y : Nat → Bool) (i j : Nat) (base : Int) (ay : Arm)
    (hy_len : armLen ay ≤ j)
    (hy_bits : ∀ r, r < armLen ay → armBit ay r = Y (j - 1 - r))
    (hy_val : ∀ r, r ≤ j → (ed X Y i (j - r) : Int) ≤ base + armVal ay r)
    (r vr vr1 nr1 : Nat)
    (hvr : (vr : Int) = 10 + armVal ay r)
    (hvr1 : (vr1 : Int) = 10 + armVal ay (r + 1))
    (hnr1 : r + 1 ≤ j → (ed X Y (i + 1) (j - (r + 1)) : Int) ≤ base + (nr1 : Int) - 10)
    (hdead1 : armLen ay ≤ r + 1 → nr1 = vr1 + 1) :
    let nr := cellUpdate10 ay (X i) r vr vr1 nr1
    (r ≤ j → (ed X Y (i + 1) (j - r) : Int) ≤ base + (nr : Int) - 10) ∧
    (armLen ay ≤ r → nr = vr + 1) := by
  dsimp only [cellUpdate10]
  have hdead : armLen ay ≤ r →
      min (vr1 + (if r < armLen ay then (if armBit ay r == X i then 0 else 1) else 1))
          (min (vr + 1) (nr1 + 1)) = vr + 1 := by
    intro hle
    have hnotl : ¬(r < armLen ay) := by omega
    have hdiff : armDiffNat ay r = 2 := by unfold armDiffNat; simp [hnotl]
    have hvrel : vr1 = vr + 1 := by
      have : armVal ay (r + 1) = armVal ay r + 1 := by simp [armVal, hdiff]
      omega
    have hn1 : nr1 = vr1 + 1 := hdead1 (by omega)
    simp only [hnotl, ↓reduceIte]
    omega
  refine ⟨?_, hdead⟩
  intro hrj
  have hdel : (ed X Y (i + 1) (j - r) : Int) ≤ base + ((vr + 1 : Nat) : Int) - 10 := by
    have h1 := ed_del X Y i (j - r)
    have h2 := hy_val r hrj
    omega
  by_cases hr1j : r + 1 ≤ j
  · have hpos : j - r = (j - (r + 1)) + 1 := by omega
    have hins : (ed X Y (i + 1) (j - r) : Int) ≤ base + ((nr1 + 1 : Nat) : Int) - 10 := by
      rw [hpos]
      have h1 := ed_ins X Y (i + 1) (j - (r + 1))
      have h2 := hnr1 hr1j
      omega
    have hsub : (ed X Y (i + 1) (j - r) : Int) ≤
        base + ((vr1 + (if r < armLen ay then (if armBit ay r == X i then 0 else 1) else 1) : Nat) : Int) - 10 := by
      rw [hpos]
      have h1 := ed_sub X Y i (j - (r + 1))
      have h2 := hy_val (r + 1) hr1j
      by_cases hrl : r < armLen ay
      · simp only [hrl, ↓reduceIte]
        have hb := hy_bits r hrl
        have hidx : j - 1 - r = j - (r + 1) := by omega
        rw [hidx] at hb
        have hbeq : (armBit ay r == X i) = (X i == Y (j - (r + 1))) := by
          rw [hb]; cases X i <;> cases Y (j - (r + 1)) <;> rfl
        rw [hbeq]; omega
      · simp only [hrl, ↓reduceIte]
        split at h1 <;> omega
    have hmin_le : ∀ (a b c : Nat),
        (ed X Y (i + 1) (j - r) : Int) ≤ base + (a : Int) - 10 →
        (ed X Y (i + 1) (j - r) : Int) ≤ base + (b : Int) - 10 →
        (ed X Y (i + 1) (j - r) : Int) ≤ base + (c : Int) - 10 →
        (ed X Y (i + 1) (j - r) : Int) ≤ base + ((min a (min b c) : Nat) : Int) - 10 := by
      intro a b c ha hb hc
      by_cases h1 : a ≤ min b c
      · rw [Nat.min_eq_left h1]; exact ha
      · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
        by_cases h2 : b ≤ c
        · rw [Nat.min_eq_left h2]; exact hb
        · rw [Nat.min_eq_right (Nat.le_of_not_le h2)]; exact hc
    exact hmin_le _ _ _ hsub hdel hins
  · have hle : armLen ay ≤ r := by omega
    rw [hdead hle]
    exact hdel

private theorem stepArm10_sound_y (X Y : Nat → Bool) (i j : Nat) (base : Int) (ay : Arm)
    (hy_len : armLen ay ≤ j)
    (hy_bits : ∀ r, r < armLen ay → armBit ay r = Y (j - 1 - r))
    (hy_val : ∀ r, r ≤ j → (ed X Y i (j - r) : Int) ≤ base + armVal ay r) :
    let (n0, n1, n2, n3, n4, n5) := stepArm10 ay (X i)
    (5 ≤ j → (ed X Y (i + 1) (j - 5) : Int) ≤ base + (n5 : Int) - 10) ∧
    (4 ≤ j → (ed X Y (i + 1) (j - 4) : Int) ≤ base + (n4 : Int) - 10) ∧
    (3 ≤ j → (ed X Y (i + 1) (j - 3) : Int) ≤ base + (n3 : Int) - 10) ∧
    (2 ≤ j → (ed X Y (i + 1) (j - 2) : Int) ≤ base + (n2 : Int) - 10) ∧
    (1 ≤ j → (ed X Y (i + 1) (j - 1) : Int) ≤ base + (n1 : Int) - 10) ∧
    ((ed X Y (i + 1) j : Int) ≤ base + (n0 : Int) - 10) := by
  dsimp only [stepArm10]
  have hv0 : (10 : Int) = 10 + armVal ay 0 := by simp [armVal]
  have hv1 : (armVal10 ay 1 : Int) = 10 + armVal ay 1 := armVal10_eq ay 1 (by omega)
  have hv2 : (armVal10 ay 2 : Int) = 10 + armVal ay 2 := armVal10_eq ay 2 (by omega)
  have hv3 : (armVal10 ay 3 : Int) = 10 + armVal ay 3 := armVal10_eq ay 3 (by omega)
  have hv4 : (armVal10 ay 4 : Int) = 10 + armVal ay 4 := armVal10_eq ay 4 (by omega)
  have hv5 : (armVal10 ay 5 : Int) = 10 + armVal ay 5 := armVal10_eq ay 5 (by omega)
  have h5 : 5 ≤ j → (ed X Y (i + 1) (j - 5) : Int) ≤ base + ((armVal10 ay 5 + 1 : Nat) : Int) - 10 := by
    intro h5j
    have h1 := ed_del X Y i (j - 5)
    have h2 := hy_val 5 h5j
    omega
  have hd5 : armLen ay ≤ 5 → armVal10 ay 5 + 1 = armVal10 ay 5 + 1 := fun _ => rfl
  have ⟨h4, hd4⟩ := cell_step_sound X Y i j base ay hy_len hy_bits hy_val 4
    (armVal10 ay 4) (armVal10 ay 5) (armVal10 ay 5 + 1) hv4 hv5 h5 hd5
  have ⟨h3, hd3⟩ := cell_step_sound X Y i j base ay hy_len hy_bits hy_val 3
    (armVal10 ay 3) (armVal10 ay 4) _ hv3 hv4 h4 hd4
  have ⟨h2, hd2⟩ := cell_step_sound X Y i j base ay hy_len hy_bits hy_val 2
    (armVal10 ay 2) (armVal10 ay 3) _ hv2 hv3 h3 hd3
  have ⟨h1, hd1⟩ := cell_step_sound X Y i j base ay hy_len hy_bits hy_val 1
    (armVal10 ay 1) (armVal10 ay 2) _ hv1 hv2 h2 hd2
  have ⟨h0, _⟩ := cell_step_sound X Y i j base ay hy_len hy_bits hy_val 0
    10 (armVal10 ay 1) _ hv0 hv1 h1 hd1
  exact ⟨h5, h4, h3, h2, h1, h0 (Nat.zero_le j)⟩

private theorem stepArm10_sound_x (X Y : Nat → Bool) (i j : Nat) (base : Int) (ax : Arm)
    (hx_len : armLen ax ≤ i)
    (hx_bits : ∀ r, r < armLen ax → armBit ax r = X (i - 1 - r))
    (hx_val : ∀ r, r ≤ i → (ed X Y (i - r) j : Int) ≤ base + armVal ax r) :
    let (n0, n1, n2, n3, n4, n5) := stepArm10 ax (Y j)
    (5 ≤ i → (ed X Y (i - 5) (j + 1) : Int) ≤ base + (n5 : Int) - 10) ∧
    (4 ≤ i → (ed X Y (i - 4) (j + 1) : Int) ≤ base + (n4 : Int) - 10) ∧
    (3 ≤ i → (ed X Y (i - 3) (j + 1) : Int) ≤ base + (n3 : Int) - 10) ∧
    (2 ≤ i → (ed X Y (i - 2) (j + 1) : Int) ≤ base + (n2 : Int) - 10) ∧
    (1 ≤ i → (ed X Y (i - 1) (j + 1) : Int) ≤ base + (n1 : Int) - 10) ∧
    ((ed X Y i (j + 1) : Int) ≤ base + (n0 : Int) - 10) := by
  have hy_val : ∀ r, r ≤ i → (ed Y X j (i - r) : Int) ≤ base + armVal ax r := by
    intro r hr; rw [ed_sym]; exact hx_val r hr
  have h := stepArm10_sound_y Y X j i base ax hx_len hx_bits hy_val
  dsimp only at h ⊢
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, ?_⟩
  · rw [ed_sym]; exact h.1 hr
  · rw [ed_sym]; exact h.2.1 hr
  · rw [ed_sym]; exact h.2.2.1 hr
  · rw [ed_sym]; exact h.2.2.2.1 hr
  · rw [ed_sym]; exact h.2.2.2.2.1 hr
  · rw [ed_sym]; exact h.2.2.2.2.2

/-- Soundness of `checkArmDom6` for an arbitrary target arm `tgt` against a 6-cell majorant. -/
private theorem armDom6_sound (tgt : Arm) (corner10 t1 t2 t3 t4 t5 t6 availLen bits : Nat)
    (base : Int) (m : Nat) (F : Nat → Nat)
    (hchk : checkArmDom6 tgt corner10 t1 t2 t3 t4 t5 t6 availLen bits = true)
    (hF0 : (F 0 : Int) ≤ base + (corner10 : Int) - 10)
    (hF1 : 1 ≤ m → (F 1 : Int) ≤ base + (t1 : Int) - 10)
    (hF2 : 2 ≤ m → (F 2 : Int) ≤ base + (t2 : Int) - 10)
    (hF3 : 3 ≤ m → (F 3 : Int) ≤ base + (t3 : Int) - 10)
    (hF4 : 4 ≤ m → (F 4 : Int) ≤ base + (t4 : Int) - 10)
    (hF5 : 5 ≤ m → (F 5 : Int) ≤ base + (t5 : Int) - 10)
    (hF6 : 6 ≤ m → (F 6 : Int) ≤ base + (t6 : Int) - 10)
    (hFgt : ∀ r, 6 ≤ r → r ≤ m → F r ≤ F 6 + (r - 6)) :
    armLen tgt ≤ availLen ∧
    bits % 2 ^ armLen tgt = tgt.bits % 2 ^ armLen tgt ∧
    ∀ r, r ≤ m → (F r : Int) ≤ (base + ((corner10 : Int) - 10)) + armVal tgt r := by
  unfold checkArmDom6 at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, pow2Small_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hlen, hmod⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩
  refine ⟨hlen, hmod, ?_⟩
  have hv1 := armVal10_eq tgt 1 (by omega)
  have hv2 := armVal10_eq tgt 2 (by omega)
  have hv3 := armVal10_eq tgt 3 (by omega)
  have hv4 := armVal10_eq tgt 4 (by omega)
  have hv5 := armVal10_eq tgt 5 (by omega)
  have hv6 := armVal10_eq tgt 6 (by omega)
  intro r hr
  match r with
  | 0 => simp [armVal]; omega
  | 1 => have := hF1 hr; omega
  | 2 => have := hF2 hr; omega
  | 3 => have := hF3 hr; omega
  | 4 => have := hF4 hr; omega
  | 5 => have := hF5 hr; omega
  | 6 => have := hF6 hr; omega
  | r + 7 =>
    have h6 := hF6 (by omega)
    have hgt := hFgt (r + 7) (by omega) hr
    have hval := armVal_ge_six tgt (r + 7) (by omega)
    omega

/-- **Soundness of `checkStepX`**: advancing `X` by 1 bit preserves `Sound`. -/
theorem sound_of_checkStepX {X Y : Nat → Bool} {i j : Nat} {base cost : Int} {s tgt : LState}
    (hs : Sound X Y i j base s)
    (hchk : checkStepX s tgt (X i) cost = true) :
    Sound X Y (i + 1) j (base + cost) tgt := by
  unfold checkStepX at hchk
  have hstep := stepArm10_sound_y X Y i j base s.ay hs.hy_len hs.hy_bits hs.hy_val
  rcases hprod : stepArm10 s.ay (X i) with ⟨n0, n1, n2, n3, n4, n5⟩
  rw [hprod] at hchk hstep
  dsimp only at hchk hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hcost, hdomY⟩, hdomX⟩
  subst hcost
  -- Y-arm soundness via armDom6_sound (with t6 = n5 + 1)
  have hy := armDom6_sound tgt.ay n0 n1 n2 n3 n4 n5 (n5 + 1) (armLen s.ay) s.ay.bits
    base j (fun r => ed X Y (i + 1) (j - r)) hdomY
    hstep.2.2.2.2.2 hstep.2.2.2.2.1 hstep.2.2.2.1 hstep.2.2.1 hstep.2.1 hstep.1
    (fun h6j => by
      have h1 := hstep.1 (by omega)
      have h2 := ed_lipschitz_y_rev X Y (i + 1) (j - 6)
      have hidx : (j - 6) + 1 = j - 5 := by omega
      rw [hidx] at h2; omega)
    (fun r hr6 hrj => by
      have hsub := ed_sub_y_le X Y (i + 1) (j - r) (r - 6)
      have hidx : j - r + (r - 6) = j - 6 := by omega
      rwa [hidx] at hsub)
  -- X-arm soundness via armDom6_sound
  have hx1 := armVal10_eq s.ax 1 (by omega)
  have hx2 := armVal10_eq s.ax 2 (by omega)
  have hx3 := armVal10_eq s.ax 3 (by omega)
  have hx4 := armVal10_eq s.ax 4 (by omega)
  have hx5 := armVal10_eq s.ax 5 (by omega)
  have hx := armDom6_sound tgt.ax n0 10 (armVal10 s.ax 1) (armVal10 s.ax 2)
    (armVal10 s.ax 3) (armVal10 s.ax 4) (armVal10 s.ax 5)
    (armLen s.ax + 1) (2 * s.ax.bits + if X i then 1 else 0)
    base (i + 1) (fun r => ed X Y (i + 1 - r) j) hdomX
    hstep.2.2.2.2.2
    (fun _ => by have := hs.hx_val 0 (Nat.zero_le i); simp [armVal] at this ⊢; omega)
    (fun h2 => by
      have := hs.hx_val 1 (by omega)
      have hidx : i + 1 - 2 = i - 1 := by omega
      rw [hidx]; omega)
    (fun h3 => by
      have := hs.hx_val 2 (by omega)
      have hidx : i + 1 - 3 = i - 2 := by omega
      rw [hidx]; omega)
    (fun h4 => by
      have := hs.hx_val 3 (by omega)
      have hidx : i + 1 - 4 = i - 3 := by omega
      rw [hidx]; omega)
    (fun h5 => by
      have := hs.hx_val 4 (by omega)
      have hidx : i + 1 - 5 = i - 4 := by omega
      rw [hidx]; omega)
    (fun h6 => by
      have := hs.hx_val 5 (by omega)
      have hidx : i + 1 - 6 = i - 5 := by omega
      rw [hidx]; omega)
    (fun r hr6 hri => by
      have hsub := ed_sub_x_le X Y (i + 1 - r) (r - 6) j
      have hidx : i + 1 - r + (r - 6) = i + 1 - 6 := by omega
      rwa [hidx] at hsub)
  refine ⟨by have := hs.hx_len; omega, by have := hs.hy_len; omega, ?_, ?_, hx.2.2, hy.2.2⟩
  · intro r hr
    unfold armBit; rw [pow2Small_eq]
    rw [← armBit_of_mod_eq _ _ (armLen tgt.ax) r hr hx.2.1]
    exact shift_bit_eq X i s.ax.bits (armLen s.ax) r
      (fun k hk => by have := hs.hx_bits k hk; unfold armBit at this; rwa [pow2Small_eq] at this)
      (by omega)
  · intro r hr
    unfold armBit; rw [pow2Small_eq]
    rw [← armBit_of_mod_eq _ _ (armLen tgt.ay) r hr hy.2.1]
    have hb := hs.hy_bits r (by omega)
    unfold armBit at hb; rwa [pow2Small_eq] at hb

/-- **Soundness of `checkStepY`**: advancing `Y` by 1 bit preserves `Sound`. -/
theorem sound_of_checkStepY {X Y : Nat → Bool} {i j : Nat} {base cost : Int} {s tgt : LState}
    (hs : Sound X Y i j base s)
    (hchk : checkStepY s tgt (Y j) cost = true) :
    Sound X Y i (j + 1) (base + cost) tgt := by
  -- Exact symmetry with `checkStepX` via `ed_sym`!
  have hs_sw : Sound Y X j i base { ax := s.ay, ay := s.ax } :=
    { hx_len := hs.hy_len, hy_len := hs.hx_len,
      hx_bits := hs.hy_bits, hy_bits := hs.hx_bits,
      hx_val := fun r hr => by rw [ed_sym]; exact hs.hy_val r hr,
      hy_val := fun r hr => by rw [ed_sym]; exact hs.hx_val r hr }
  have hchk_sw : checkStepX { ax := s.ay, ay := s.ax } { ax := tgt.ay, ay := tgt.ax } (Y j) cost = true := hchk
  have hout := sound_of_checkStepX hs_sw hchk_sw
  exact
    { hx_len := hout.hy_len, hy_len := hout.hx_len,
      hx_bits := hout.hy_bits, hy_bits := hout.hx_bits,
      hx_val := fun r hr => by rw [ed_sym]; exact hout.hy_val r hr,
      hy_val := fun r hr => by rw [ed_sym]; exact hout.hx_val r hr }

/-- **Soundness of `checkStepBoth`**: advancing both `X` and `Y` by 1 bit preserves `Sound`. -/
theorem sound_of_checkStepBoth {X Y : Nat → Bool} {i j : Nat} {base cost : Int} {s tgt : LState}
    (hs : Sound X Y i j base s)
    (hchk : checkStepBoth s tgt (X i) (Y j) cost = true) :
    Sound X Y (i + 1) (j + 1) (base + cost) tgt := by
  unfold checkStepBoth at hchk
  have hstepY := stepArm10_sound_y X Y i j base s.ay hs.hy_len hs.hy_bits hs.hy_val
  have hstepX := stepArm10_sound_x X Y i j base s.ax hs.hx_len hs.hx_bits hs.hx_val
  rcases hpy : stepArm10 s.ay (X i) with ⟨ny0, ny1, ny2, ny3, ny4, ny5⟩
  rcases hpx : stepArm10 s.ax (Y j) with ⟨nx0, nx1, nx2, nx3, nx4, nx5⟩
  rw [hpy] at hchk hstepY
  rw [hpx] at hchk hstepX
  dsimp only at hchk hstepY hstepX
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hcost, hdomX⟩, hdomY⟩
  subst hcost
  let corner10 := min (10 + if (X i == Y j) = true then 0 else 1) (min (ny0 + 1) (nx0 + 1))
  have hcorner : (ed X Y (i + 1) (j + 1) : Int) ≤ base + (corner10 : Int) - 10 := by
    have hsub : (ed X Y (i + 1) (j + 1) : Int) ≤ base + ((10 + if X i == Y j then 0 else 1 : Nat) : Int) - 10 := by
      have h1 := ed_sub X Y i j
      have h2 := ed_le_of_sound hs
      cases hb : (X i == Y j) <;> simp [hb] at h1 ⊢ <;> omega
    have hins : (ed X Y (i + 1) (j + 1) : Int) ≤ base + ((ny0 + 1 : Nat) : Int) - 10 := by
      have h1 := ed_ins X Y (i + 1) j
      have h2 := hstepY.2.2.2.2.2
      omega
    have hdel : (ed X Y (i + 1) (j + 1) : Int) ≤ base + ((nx0 + 1 : Nat) : Int) - 10 := by
      have h1 := ed_del X Y i (j + 1)
      have h2 := hstepX.2.2.2.2.2
      omega
    dsimp only [corner10]
    by_cases h1 : 10 + (if X i == Y j then 0 else 1) ≤ min (ny0 + 1) (nx0 + 1)
    · rw [Nat.min_eq_left h1]; exact hsub
    · rw [Nat.min_eq_right (Nat.le_of_not_le h1)]
      by_cases h2 : ny0 + 1 ≤ nx0 + 1
      · rw [Nat.min_eq_left h2]; exact hins
      · rw [Nat.min_eq_right (Nat.le_of_not_le h2)]; exact hdel
  -- X-arm: ed(i+1-r, j+1) for r = 0..6
  have hx := armDom6_sound tgt.ax corner10 nx0 nx1 nx2 nx3 nx4 nx5
    (armLen s.ax + 1) (2 * s.ax.bits + if X i then 1 else 0)
    base (i + 1) (fun r => ed X Y (i + 1 - r) (j + 1)) hdomX
    hcorner
    (fun _ => by simpa using hstepX.2.2.2.2.2)
    (fun h2 => by
      have hidx : i + 1 - 2 = i - 1 := by omega
      rw [hidx]; exact hstepX.2.2.2.2.1 (by omega))
    (fun h3 => by
      have hidx : i + 1 - 3 = i - 2 := by omega
      rw [hidx]; exact hstepX.2.2.2.1 (by omega))
    (fun h4 => by
      have hidx : i + 1 - 4 = i - 3 := by omega
      rw [hidx]; exact hstepX.2.2.1 (by omega))
    (fun h5 => by
      have hidx : i + 1 - 5 = i - 4 := by omega
      rw [hidx]; exact hstepX.2.1 (by omega))
    (fun h6 => by
      have hidx : i + 1 - 6 = i - 5 := by omega
      rw [hidx]; exact hstepX.1 (by omega))
    (fun r hr6 hri => by
      have hsub := ed_sub_x_le X Y (i + 1 - r) (r - 6) (j + 1)
      have hidx : i + 1 - r + (r - 6) = i + 1 - 6 := by omega
      rwa [hidx] at hsub)
  -- Y-arm: ed(i+1, j+1-r) for r = 0..6
  have hy := armDom6_sound tgt.ay corner10 ny0 ny1 ny2 ny3 ny4 ny5
    (armLen s.ay + 1) (2 * s.ay.bits + if Y j then 1 else 0)
    base (j + 1) (fun r => ed X Y (i + 1) (j + 1 - r)) hdomY
    hcorner
    (fun _ => by simpa using hstepY.2.2.2.2.2)
    (fun h2 => by
      have hidx : j + 1 - 2 = j - 1 := by omega
      rw [hidx]; exact hstepY.2.2.2.2.1 (by omega))
    (fun h3 => by
      have hidx : j + 1 - 3 = j - 2 := by omega
      rw [hidx]; exact hstepY.2.2.2.1 (by omega))
    (fun h4 => by
      have hidx : j + 1 - 4 = j - 3 := by omega
      rw [hidx]; exact hstepY.2.2.1 (by omega))
    (fun h5 => by
      have hidx : j + 1 - 5 = j - 4 := by omega
      rw [hidx]; exact hstepY.2.1 (by omega))
    (fun h6 => by
      have hidx : j + 1 - 6 = j - 5 := by omega
      rw [hidx]; exact hstepY.1 (by omega))
    (fun r hr6 hrj => by
      have hsub := ed_sub_y_le X Y (i + 1) (j + 1 - r) (r - 6)
      have hidx : j + 1 - r + (r - 6) = j + 1 - 6 := by omega
      rwa [hidx] at hsub)
  refine ⟨by have := hs.hx_len; omega, by have := hs.hy_len; omega, ?_, ?_, hx.2.2, hy.2.2⟩
  · intro r hr
    unfold armBit; rw [pow2Small_eq]
    rw [← armBit_of_mod_eq _ _ (armLen tgt.ax) r hr hx.2.1]
    exact shift_bit_eq X i s.ax.bits (armLen s.ax) r
      (fun k hk => by have := hs.hx_bits k hk; unfold armBit at this; rwa [pow2Small_eq] at this)
      (by omega)
  · intro r hr
    unfold armBit; rw [pow2Small_eq]
    rw [← armBit_of_mod_eq _ _ (armLen tgt.ay) r hr hy.2.1]
    exact shift_bit_eq Y j s.ay.bits (armLen s.ay) r
      (fun k hk => by have := hs.hy_bits k hk; unfold armBit at this; rwa [pow2Small_eq] at this)
      (by omega)

end C91a
