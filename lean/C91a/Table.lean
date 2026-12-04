/-
  C91a/Table.lean: Standalone Pure Lean 4.36.0 (`Init`-only) 2-constructor
  inductive 16-ary table (`B16`), pre-unpacked arm (`ArmV`), and row (`RowV`).
  Using 2-constructor inductives guarantees Lean's kernel reduces `casesOn`
  strictly once per lookup with zero call-by-name projection duplication.
-/

namespace C91a

/-- 2-constructor 16-slot inductive tree node (forces single-evaluation `casesOn`). -/
inductive B16 (α : Type) where
  | mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : α)
  | nil

/-- Pure-`Nat` balanced 4-comparison lookup into `B16`. -/
def B16.get {α : Type} (d : α) (b : B16 α) (r : Nat) : α :=
  match b with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    cond (Nat.ble r 7)
      (cond (Nat.ble r 3)
        (cond (Nat.ble r 1) (cond (Nat.ble r 0) c0 c1) (cond (Nat.ble r 2) c2 c3))
        (cond (Nat.ble r 5) (cond (Nat.ble r 4) c4 c5) (cond (Nat.ble r 6) c6 c7)))
      (cond (Nat.ble r 11)
        (cond (Nat.ble r 9) (cond (Nat.ble r 8) c8 c9) (cond (Nat.ble r 10) c10 c11))
        (cond (Nat.ble r 13) (cond (Nat.ble r 12) c12 c13) (cond (Nat.ble r 14) c14 c15)))
  | .nil => d

/-- Pre-unpacked arm with shifted offsets `v1..v5` (`10 + armVal a r`) and recent `bits`. -/
inductive ArmV where
  | mk (len v1 v2 v3 v4 v5 bits : Nat)
  | nil

/-- Unboxed-scalar row for one automaton state (every `Nat` field `< 2^31`).
    `cg` packs 4 two-bit shifted costs `c0..c3` (`cost + 1`) and 4 two-bit symmetries `g0..g3`. -/
inductive RowV where
  | mk (ax ay : ArmV) (vOff hOff act cg n0 n1 n2 n3 : Nat)
  | nil

/-- 4-level 16-ary table (`16^4 = 65,536` entries). -/
abbrev Table64K := B16 (B16 (B16 (B16 RowV)))

/-- 3-level 16-ary shard (`16^3 = 4,096` entries). -/
abbrev Block4K := B16 (B16 (B16 RowV))

/-- 2-level 16-ary sub-block (`16^2 = 256` entries). -/
abbrev Sub256 := B16 (B16 RowV)

/-- O(1) strictly-forced lookup in a `Table64K` for any `i < 65536`. -/
def get64K (t : Table64K) (i : Nat) : RowV :=
  B16.get .nil (B16.get .nil (B16.get .nil (B16.get .nil t (i / 4096)) ((i / 256) % 16)) ((i / 16) % 16)) (i % 16)

/-- Boolean conjunction over all 16 slots of a `B16` with index `base + r * step`. -/
def B16.allIdx {α : Type} (p : Nat → α → Bool) (b : B16 α) (base step : Nat) : Bool :=
  match b with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    p base c0 &&
    p (base + step) c1 &&
    p (base + 2 * step) c2 &&
    p (base + 3 * step) c3 &&
    p (base + 4 * step) c4 &&
    p (base + 5 * step) c5 &&
    p (base + 6 * step) c6 &&
    p (base + 7 * step) c7 &&
    p (base + 8 * step) c8 &&
    p (base + 9 * step) c9 &&
    p (base + 10 * step) c10 &&
    p (base + 11 * step) c11 &&
    p (base + 12 * step) c12 &&
    p (base + 13 * step) c13 &&
    p (base + 14 * step) c14 &&
    p (base + 15 * step) c15
  | .nil => false

theorem B16.allIdx_spec {α : Type} (d : α) (p : Nat → α → Bool) (b : B16 α) (base step : Nat)
    (h : B16.allIdx p b base step = true) (r : Nat) (hr : r < 16) :
    p (base + r * step) (B16.get d b r) = true := by
  cases b with
  | nil => simp [B16.allIdx] at h
  | mk c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    unfold B16.allIdx at h
    simp only [Bool.and_eq_true] at h
    match r with
    | 0 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    | 1 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 2 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 3 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 4 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.1.2
    | 5 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.1.2
    | 6 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.1.2
    | 7 => simpa [B16.get] using h.1.1.1.1.1.1.1.1.2
    | 8 => simpa [B16.get] using h.1.1.1.1.1.1.1.2
    | 9 => simpa [B16.get] using h.1.1.1.1.1.1.2
    | 10 => simpa [B16.get] using h.1.1.1.1.1.2
    | 11 => simpa [B16.get] using h.1.1.1.1.2
    | 12 => simpa [B16.get] using h.1.1.1.2
    | 13 => simpa [B16.get] using h.1.1.2
    | 14 => simpa [B16.get] using h.1.2
    | 15 => simpa [B16.get] using h.2
    | r + 16 => omega

/-- Check a single 16-entry leaf `B16 RowV` starting at `base`. -/
def checkLeaf16 (p : Nat → RowV → Bool) (leaf : B16 RowV) (base : Nat) : Bool :=
  B16.allIdx p leaf base 1

/-- Check 4 consecutive 16-entry leaves (64 entries total) starting at `base`. -/
def checkQuad64 (p : Nat → RowV → Bool) (l0 l1 l2 l3 : B16 RowV) (base : Nat) : Bool :=
  checkLeaf16 p l0 base &&
  checkLeaf16 p l1 (base + 16) &&
  checkLeaf16 p l2 (base + 32) &&
  checkLeaf16 p l3 (base + 48)

theorem checkLeaf16_spec (p : Nat → RowV → Bool) (leaf : B16 RowV) (base : Nat)
    (h : checkLeaf16 p leaf base = true) (r : Nat) (hr : r < 16) :
    p (base + r) (B16.get .nil leaf r) = true := by
  have h1 := B16.allIdx_spec .nil p leaf base 1 h r hr
  simpa [Nat.mul_one] using h1

theorem sub256_of_quads (p : Nat → RowV → Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : B16 RowV) (base : Nat)
    (h0 : checkQuad64 p l0 l1 l2 l3 base = true)
    (h1 : checkQuad64 p l4 l5 l6 l7 (base + 64) = true)
    (h2 : checkQuad64 p l8 l9 l10 l11 (base + 128) = true)
    (h3 : checkQuad64 p l12 l13 l14 l15 (base + 192) = true)
    (i : Nat) (hlo : base ≤ i) (hhi : i < base + 256) :
    p i (B16.get .nil (B16.get .nil (.mk l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15)
           ((i - base) / 16)) ((i - base) % 16)) = true := by
  unfold checkQuad64 at h0 h1 h2 h3
  simp only [Bool.and_eq_true] at h0 h1 h2 h3
  have hq : (i - base) / 16 < 16 := by omega
  have hr : (i - base) % 16 < 16 := by omega
  match hqm : (i - base) / 16 with
  | 0 =>
    have h := checkLeaf16_spec p l0 base h0.1.1.1 ((i - base) % 16) hr
    have heq : base + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 1 =>
    have h := checkLeaf16_spec p l1 (base + 16) h0.1.1.2 ((i - base) % 16) hr
    have heq : base + 16 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 2 =>
    have h := checkLeaf16_spec p l2 (base + 32) h0.1.2 ((i - base) % 16) hr
    have heq : base + 32 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 3 =>
    have h := checkLeaf16_spec p l3 (base + 48) h0.2 ((i - base) % 16) hr
    have heq : base + 48 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 4 =>
    have h := checkLeaf16_spec p l4 (base + 64) h1.1.1.1 ((i - base) % 16) hr
    have heq : base + 64 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 5 =>
    have h := checkLeaf16_spec p l5 (base + 64 + 16) h1.1.1.2 ((i - base) % 16) hr
    have heq : base + 64 + 16 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 6 =>
    have h := checkLeaf16_spec p l6 (base + 64 + 32) h1.1.2 ((i - base) % 16) hr
    have heq : base + 64 + 32 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 7 =>
    have h := checkLeaf16_spec p l7 (base + 64 + 48) h1.2 ((i - base) % 16) hr
    have heq : base + 64 + 48 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 8 =>
    have h := checkLeaf16_spec p l8 (base + 128) h2.1.1.1 ((i - base) % 16) hr
    have heq : base + 128 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 9 =>
    have h := checkLeaf16_spec p l9 (base + 128 + 16) h2.1.1.2 ((i - base) % 16) hr
    have heq : base + 128 + 16 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 10 =>
    have h := checkLeaf16_spec p l10 (base + 128 + 32) h2.1.2 ((i - base) % 16) hr
    have heq : base + 128 + 32 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 11 =>
    have h := checkLeaf16_spec p l11 (base + 128 + 48) h2.2 ((i - base) % 16) hr
    have heq : base + 128 + 48 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 12 =>
    have h := checkLeaf16_spec p l12 (base + 192) h3.1.1.1 ((i - base) % 16) hr
    have heq : base + 192 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 13 =>
    have h := checkLeaf16_spec p l13 (base + 192 + 16) h3.1.1.2 ((i - base) % 16) hr
    have heq : base + 192 + 16 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 14 =>
    have h := checkLeaf16_spec p l14 (base + 192 + 32) h3.1.2 ((i - base) % 16) hr
    have heq : base + 192 + 32 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | 15 =>
    have h := checkLeaf16_spec p l15 (base + 192 + 48) h3.2 ((i - base) % 16) hr
    have heq : base + 192 + 48 + (i - base) % 16 = i := by omega
    simpa [B16.get, heq] using h
  | k + 16 => omega

/-- Lift a `Sub256` property on aligned `base = blk * 4096 + sub * 256` directly to `get64K`. -/
theorem table64K_of_sub256 (p : Nat → RowV → Bool) (t : Table64K) (blk sub : Nat)
    (_hblk : blk < 16) (hsub : sub < 16)
    (hall : ∀ i, blk * 4096 + sub * 256 ≤ i → i < blk * 4096 + sub * 256 + 256 →
      p i (B16.get .nil (B16.get .nil (B16.get .nil (B16.get .nil t blk) sub)
            ((i - (blk * 4096 + sub * 256)) / 16))
            ((i - (blk * 4096 + sub * 256)) % 16)) = true)
    (i : Nat) (hlo : blk * 4096 + sub * 256 ≤ i) (hhi : i < blk * 4096 + sub * 256 + 256) :
    p i (get64K t i) = true := by
  have h1 : i / 4096 = blk := by omega
  have h2 : (i / 256) % 16 = sub := by omega
  have h3 : (i / 16) % 16 = (i - (blk * 4096 + sub * 256)) / 16 := by omega
  have h4 : i % 16 = (i - (blk * 4096 + sub * 256)) % 16 := by omega
  unfold get64K
  rw [h1, h2, h3, h4]
  exact hall i hlo hhi

/-- Combine 16 aligned `Sub256` proofs into one 4,096-entry `Block4K` proof. -/
theorem block4K_of_subs (p : Nat → RowV → Bool) (t : Table64K) (blk : Nat)
    (h : ∀ sub, sub < 16 → ∀ i, blk * 4096 + sub * 256 ≤ i → i < blk * 4096 + sub * 256 + 256 → p i (get64K t i) = true)
    (i : Nat) (hlo : blk * 4096 ≤ i) (hhi : i < blk * 4096 + 4096) :
    p i (get64K t i) = true := by
  let off := i - blk * 4096
  let q := off / 256
  have hq : q < 16 := by omega
  have hmul : q * 256 ≤ off ∧ off < q * 256 + 256 := by
    have h1 := Nat.div_add_mod off 256
    have h2 : off % 256 < 256 := Nat.mod_lt off (by omega)
    have h3 : 256 * q = q * 256 := Nat.mul_comm 256 q
    omega
  have hlo' : blk * 4096 + q * 256 ≤ i := by
    have h1 := Nat.add_le_add_left hmul.1 (blk * 4096)
    rwa [Nat.add_sub_cancel' hlo] at h1
  have hhi' : i < blk * 4096 + q * 256 + 256 := by
    have h1 := Nat.add_lt_add_left hmul.2 (blk * 4096)
    rwa [Nat.add_sub_cancel' hlo, ← Nat.add_assoc] at h1
  exact h q hq i hlo' hhi'

end C91a
