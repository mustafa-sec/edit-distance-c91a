/-
  C91a/Bellman.lean: Standalone Pure Lean 4.36.0 (`Init`-only) universal bridge
  from any finite certified active-arm L-frontier automaton (`CertAuto`) with
  integer Bellman potential `V` and antisymmetric integer drift corrector `H` to
  an unconditional finite-`n` and asymptotic upper bound on `C_91` (average binary
  Levenshtein edit distance).

  Zero Mathlib, zero measure theory, zero floats: all expectations are exact
  finite sums over `2^(2n) x 2^(2n)` binary strings, proved by strong induction
  on remaining bit budget `k : Nat` and elementary finite Cauchy-Schwarz.
-/

import C91a.EditDist
import C91a.LFrontier

namespace C91a

/-! ### Symmetry Group `Z_2 x Z_2` Helpers -/

/-- Swap sign of symmetry element `g ∈ {0,1,2,3}` (`+1` if unswapped, `-1` if swapped). -/
def swapSign (g : Nat) : Int :=
  if g % 4 ≥ 2 then -1 else 1

/-- Group composition in `Z_2 x Z_2` (`g = 2 * sw + fl`). -/
def compSym (g1 g2 : Nat) : Nat :=
  (((g1 % 4) / 2 + (g2 % 4) / 2) % 2) * 2 + ((g1 % 2 + g2 % 2) % 2)

theorem swapSign_compSym (g1 g2 : Nat) :
    swapSign (compSym g1 g2) = swapSign g1 * swapSign g2 := by
  unfold swapSign compSym
  have h1 : g1 % 4 = 0 ∨ g1 % 4 = 1 ∨ g1 % 4 = 2 ∨ g1 % 4 = 3 := by omega
  have h2 : g2 % 4 = 0 ∨ g2 % 4 = 1 ∨ g2 % 4 = 2 ∨ g2 % 4 = 3 := by omega
  have hm1 : g1 % 2 = (g1 % 4) % 2 := by omega
  have hm2 : g2 % 2 = (g2 % 4) % 2 := by omega
  rw [hm1, hm2]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp [h1, h2]

theorem compSym_zero_left (g : Nat) : compSym 0 g = g % 4 := by
  unfold compSym; omega

theorem sym_comp_all (g1 g2 : Nat) (X Y : Nat → Bool) (i j : Nat) :
    symX (compSym g1 g2) X Y = symX g2 (symX g1 X Y) (symY g1 X Y) ∧
    symY (compSym g1 g2) X Y = symY g2 (symX g1 X Y) (symY g1 X Y) ∧
    symI (compSym g1 g2) i j = symI g2 (symI g1 i j) (symJ g1 i j) ∧
    symJ (compSym g1 g2) i j = symJ g2 (symI g1 i j) (symJ g1 i j) := by
  unfold symX symY symI symJ compSym
  have h1 : g1 % 4 = 0 ∨ g1 % 4 = 1 ∨ g1 % 4 = 2 ∨ g1 % 4 = 3 := by omega
  have h2 : g2 % 4 = 0 ∨ g2 % 4 = 1 ∨ g2 % 4 = 2 ∨ g2 % 4 = 3 := by omega
  have hm1 : g1 % 2 = (g1 % 4) % 2 := by omega
  have hm2 : g2 % 2 = (g2 % 4) % 2 := by omega
  rw [hm1, hm2]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    simp [h1, h2, Bool.not_not]

/-! ### Certified Finite Automaton Structure -/

/-- A finite certified active-arm L-frontier automaton with integer Bellman potential `V`
    and antisymmetric drift corrector `H` at shared integer scale `Q`. -/
structure CertAuto where
  R : Nat
  hR : 0 < R
  Q : Nat
  hQ : 0 < Q
  PV : Nat
  EPS_H : Nat
  V_MIN : Int
  V_MAX : Int
  H_MAX : Int
  hH_MAX : 0 ≤ H_MAX
  hV_range : V_MIN ≤ V_MAX
  stateOf : Nat → LState
  actOf : Nat → Nat
  nxtOf : Nat → Nat → Nat
  symOf : Nat → Nat → Nat
  costOf : Nat → Nat → Int
  VOf : Nat → Int
  HOf : Nat → Int
  hInit : stateOf 0 = initLState
  hV_bounds : ∀ s < R, V_MIN ≤ VOf s ∧ VOf s ≤ V_MAX
  hH_bounds : ∀ s < R, -H_MAX ≤ HOf s ∧ HOf s ≤ H_MAX
  hBoth : ∀ s < R, actOf s = 0 →
    (∀ k < 4, nxtOf s k < R ∧
      checkStepBoth (stateOf s) (applySym (stateOf (nxtOf s k)) (symOf s k))
        (k / 2 == 1) (k % 2 == 1) (costOf s k) = true) ∧
    (Q : Int) * (costOf s 0 + costOf s 1 + costOf s 2 + costOf s 3) +
      (VOf (nxtOf s 0) + VOf (nxtOf s 1) + VOf (nxtOf s 2) + VOf (nxtOf s 3)) - 4 * VOf s ≤
      4 * (PV : Int) ∧
    (-(8 * (EPS_H : Int)) ≤
      swapSign (symOf s 0) * HOf (nxtOf s 0) + swapSign (symOf s 1) * HOf (nxtOf s 1) +
      swapSign (symOf s 2) * HOf (nxtOf s 2) + swapSign (symOf s 3) * HOf (nxtOf s 3) - 4 * HOf s ∧
     swapSign (symOf s 0) * HOf (nxtOf s 0) + swapSign (symOf s 1) * HOf (nxtOf s 1) +
      swapSign (symOf s 2) * HOf (nxtOf s 2) + swapSign (symOf s 3) * HOf (nxtOf s 3) - 4 * HOf s ≤
      8 * (EPS_H : Int))
  hX : ∀ s < R, actOf s = 1 →
    (∀ k < 2, nxtOf s k < R ∧
      checkStepX (stateOf s) (applySym (stateOf (nxtOf s k)) (symOf s k))
        (k == 1) (costOf s k) = true) ∧
    (Q : Int) * (costOf s 0 + costOf s 1) + (VOf (nxtOf s 0) + VOf (nxtOf s 1)) - 2 * VOf s ≤ (PV : Int) ∧
    (-(2 * (EPS_H : Int)) ≤
      ((Q : Int) + swapSign (symOf s 0) * HOf (nxtOf s 0)) +
      ((Q : Int) + swapSign (symOf s 1) * HOf (nxtOf s 1)) - 2 * HOf s ∧
     ((Q : Int) + swapSign (symOf s 0) * HOf (nxtOf s 0)) +
      ((Q : Int) + swapSign (symOf s 1) * HOf (nxtOf s 1)) - 2 * HOf s ≤
      2 * (EPS_H : Int))
  hY : ∀ s < R, actOf s ≠ 0 → actOf s ≠ 1 →
    (∀ k < 2, nxtOf s k < R ∧
      checkStepY (stateOf s) (applySym (stateOf (nxtOf s k)) (symOf s k))
        (k == 1) (costOf s k) = true) ∧
    (Q : Int) * (costOf s 0 + costOf s 1) + (VOf (nxtOf s 0) + VOf (nxtOf s 1)) - 2 * VOf s ≤ (PV : Int) ∧
    (-(2 * (EPS_H : Int)) ≤
      (-(Q : Int) + swapSign (symOf s 0) * HOf (nxtOf s 0)) +
      (-(Q : Int) + swapSign (symOf s 1) * HOf (nxtOf s 1)) - 2 * HOf s ∧
     (-(Q : Int) + swapSign (symOf s 0) * HOf (nxtOf s 0)) +
      (-(Q : Int) + swapSign (symOf s 1) * HOf (nxtOf s 1)) - 2 * HOf s ≤
      2 * (EPS_H : Int))

/-! ### 2-Sheeted Relative-Bitstream Execution & Martingale Decomposition -/

/-- Outcome of running automaton `M` for `budget` bits on remaining streams `(rx, ry)`. -/
structure ExecRes where
  di : Nat
  dj : Nat
  cost : Int
  endS : Nat
  endG : Nat
  bias4 : Int
  mart4 : Int

/-- Shift stream by 1 bit. -/
def tailStream (S : Nat → Bool) : Nat → Bool := fun t => S (t + 1)

/-- Shift stream by `m` bits. -/
def dropStream (S : Nat → Bool) (m : Nat) : Nat → Bool := fun t => S (m + t)

theorem tailStream_drop (S : Nat → Bool) (m : Nat) :
    tailStream (dropStream S m) = dropStream S (m + 1) := by
  funext t; unfold tailStream dropStream; congr 1; omega

/-- Helper: canonical bit given symmetry flip flag. -/
def flipBool (g : Nat) (b : Bool) : Bool :=
  if g % 2 == 1 then !b else b

def boolIdx (b : Bool) : Nat := if b then 1 else 0

theorem boolIdx_lt_two (b : Bool) : boolIdx b < 2 := by
  cases b <;> decide

theorem boolIdx_pair_lt_four (b1 b2 : Bool) : 2 * boolIdx b1 + boolIdx b2 < 4 := by
  cases b1 <;> cases b2 <;> decide

theorem swapSign_abs_bound (g : Nat) {x B : Int} (h : -B ≤ x ∧ x ≤ B) :
    -B ≤ swapSign g * x ∧ swapSign g * x ≤ B := by
  unfold swapSign; split <;> omega

theorem swapSign_two_bound (g : Nat) {x B : Int} (h : -B ≤ x ∧ x ≤ B) :
    -(2 * B) ≤ 2 * swapSign g * x ∧ 2 * swapSign g * x ≤ 2 * B := by
  unfold swapSign; split <;> omega

/-- 1-step conditional mean `4 * d_step` (exact integer) on canonical state `s`. -/
def stepBias4 (M : CertAuto) (s g : Nat) : Int :=
  if M.actOf s == 0 then
    swapSign g * (swapSign (M.symOf s 0) * M.HOf (M.nxtOf s 0) +
                  swapSign (M.symOf s 1) * M.HOf (M.nxtOf s 1) +
                  swapSign (M.symOf s 2) * M.HOf (M.nxtOf s 2) +
                  swapSign (M.symOf s 3) * M.HOf (M.nxtOf s 3) - 4 * M.HOf s)
  else if M.actOf s == 1 then
    2 * swapSign g * (((M.Q : Int) + swapSign (M.symOf s 0) * M.HOf (M.nxtOf s 0)) +
                      ((M.Q : Int) + swapSign (M.symOf s 1) * M.HOf (M.nxtOf s 1)) - 2 * M.HOf s)
  else
    2 * swapSign g * ((-(M.Q : Int) + swapSign (M.symOf s 0) * M.HOf (M.nxtOf s 0)) +
                      (-(M.Q : Int) + swapSign (M.symOf s 1) * M.HOf (M.nxtOf s 1)) - 2 * M.HOf s)

theorem stepBias4_bound_both (M : CertAuto) {s g : Nat} (hs : s < M.R) (ha0 : M.actOf s = 0) :
    -(8 * (M.EPS_H : Int)) ≤ stepBias4 M s g ∧ stepBias4 M s g ≤ 8 * (M.EPS_H : Int) := by
  unfold stepBias4
  simp only [ha0, beq_self_eq_true, ↓reduceIte]
  exact swapSign_abs_bound g (M.hBoth s hs ha0).2.2

theorem stepBias4_bound_xy (M : CertAuto) {s g : Nat} (hs : s < M.R) (ha0 : M.actOf s ≠ 0) :
    -(4 * (M.EPS_H : Int)) ≤ stepBias4 M s g ∧ stepBias4 M s g ≤ 4 * (M.EPS_H : Int) := by
  unfold stepBias4
  have ha0b : (M.actOf s == 0) = false := by simp [ha0]
  simp only [ha0b, Bool.false_eq_true, ↓reduceIte]
  by_cases ha1 : M.actOf s = 1
  · simp only [ha1, beq_self_eq_true, ↓reduceIte]
    have h := swapSign_two_bound g (M.hX s hs ha1).2.2
    omega
  · have ha1b : (M.actOf s == 1) = false := by simp [ha1]
    simp only [ha1b, Bool.false_eq_true, ↓reduceIte]
    have h := swapSign_two_bound g (M.hY s hs ha0 ha1).2.2
    omega

/-- Deterministic 2-sheeted execution of `M` from `(s, g)` with remaining bit-budget `budget`. -/
def exec (M : CertAuto) (s g : Nat) : Nat → (Nat → Bool) → (Nat → Bool) → ExecRes
  | 0, _, _ => { di := 0, dj := 0, cost := 0, endS := s, endG := g, bias4 := 0, mart4 := 0 }
  | 1, _, _ => { di := 0, dj := 0, cost := 0, endS := s, endG := g, bias4 := 0, mart4 := 0 }
  | k + 2, rx, ry =>
    let a := M.actOf s
    let sw := g % 4 ≥ 2
    if a == 0 then
      let bx := rx 0
      let by_ := ry 0
      let cbx := flipBool g (if sw then by_ else bx)
      let cby := flipBool g (if sw then bx else by_)
      let idx := 2 * boolIdx cbx + boolIdx cby
      let nxt := M.nxtOf s idx
      let sg := M.symOf s idx
      let g' := compSym g sg
      let c := M.costOf s idx
      let d4 := stepBias4 M s g
      let inc4 := 4 * (swapSign g' * M.HOf nxt - swapSign g * M.HOf s)
      let xi4 := inc4 - d4
      let res := exec M nxt g' k (tailStream rx) (tailStream ry)
      { di := res.di + 1, dj := res.dj + 1, cost := c + res.cost,
        endS := res.endS, endG := res.endG,
        bias4 := d4 + res.bias4, mart4 := xi4 + res.mart4 }
    else if (a == 1 && !sw) || (a != 1 && sw) then
      -- Real X-step (`di += 1`, canonical X if unswapped or canonical Y if swapped)
      let bx := rx 0
      let cb := flipBool g bx
      let idx := boolIdx cb
      let nxt := M.nxtOf s idx
      let sg := M.symOf s idx
      let g' := compSym g sg
      let c := M.costOf s idx
      let d4 := stepBias4 M s g
      let inc4 := 4 * ((M.Q : Int) + swapSign g' * M.HOf nxt - swapSign g * M.HOf s)
      let xi4 := inc4 - d4
      let res := exec M nxt g' (k + 1) (tailStream rx) ry
      { di := res.di + 1, dj := res.dj, cost := c + res.cost,
        endS := res.endS, endG := res.endG,
        bias4 := d4 + res.bias4, mart4 := xi4 + res.mart4 }
    else
      -- Real Y-step (`dj += 1`, canonical Y if unswapped or canonical X if swapped)
      let by_ := ry 0
      let cb := flipBool g by_
      let idx := boolIdx cb
      let nxt := M.nxtOf s idx
      let sg := M.symOf s idx
      let g' := compSym g sg
      let c := M.costOf s idx
      let d4 := stepBias4 M s g
      let inc4 := 4 * (-(M.Q : Int) + swapSign g' * M.HOf nxt - swapSign g * M.HOf s)
      let xi4 := inc4 - d4
      let res := exec M nxt g' (k + 1) rx (tailStream ry)
      { di := res.di, dj := res.dj + 1, cost := c + res.cost,
        endS := res.endS, endG := res.endG,
        bias4 := d4 + res.bias4, mart4 := xi4 + res.mart4 }

/-! ### Basic Deterministic Invariants of `exec` -/

theorem exec_invariants (M : CertAuto) :
    ∀ budget s g rx ry, s < M.R →
      let r := exec M s g budget rx ry
      r.endS < M.R ∧
      (r.di + r.dj = budget ∨ r.di + r.dj + 1 = budget) ∧
      4 * ((M.Q : Int) * ((r.di : Int) - (r.dj : Int)) +
           swapSign r.endG * M.HOf r.endS - swapSign g * M.HOf s) = r.bias4 + r.mart4 ∧
      -(4 * (M.EPS_H : Int) * (budget : Int)) ≤ r.bias4 ∧
      r.bias4 ≤ 4 * (M.EPS_H : Int) * (budget : Int) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s g rx ry hs
    match budget with
    | 0 => simp [exec, hs]
    | 1 => simp [exec, hs]; omega
    | k + 2 =>
      simp only [exec]
      by_cases ha0 : M.actOf s == 0
      · simp only [ha0, ↓reduceIte]
        have ha0' : M.actOf s = 0 := by simpa using ha0
        have hb := M.hBoth s hs ha0'
        let bx := rx 0
        let by_ := ry 0
        let cbx := flipBool g (if g % 4 ≥ 2 then by_ else bx)
        let cby := flipBool g (if g % 4 ≥ 2 then bx else by_)
        let idx := 2 * boolIdx cbx + boolIdx cby
        have hidx : idx < 4 := boolIdx_pair_lt_four cbx cby
        have hnxt : M.nxtOf s idx < M.R := (hb.1 idx hidx).1
        have hrec := ih k (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
          (tailStream rx) (tailStream ry) hnxt
        have hd4_bound := stepBias4_bound_both M (g := g) hs ha0'
        have hk2 : 4 * (M.EPS_H : Int) * ((k + 2 : Nat) : Int) =
            4 * (M.EPS_H : Int) * (k : Int) + 8 * (M.EPS_H : Int) := by
          have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
          rw [this, Int.mul_add]; omega
        dsimp only [idx, cbx, cby, bx, by_] at hrec ⊢
        refine ⟨hrec.1, by omega, ?_, by omega, by omega⟩
        have hrec_eq := hrec.2.2.1
        have hsub : (((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (tailStream rx) (tailStream ry)).di + 1 : Nat) : Int) -
            (((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (tailStream rx) (tailStream ry)).dj + 1 : Nat) : Int) =
            ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (tailStream rx) (tailStream ry)).di : Int) -
            ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (tailStream rx) (tailStream ry)).dj : Int) := by omega
        dsimp only [idx, cbx, cby, bx, by_] at hsub
        rw [hsub]
        omega
      · have ha0' : M.actOf s ≠ 0 := by simpa using ha0
        simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        have hk1 : 4 * (M.EPS_H : Int) * ((k + 2 : Nat) : Int) =
            4 * (M.EPS_H : Int) * ((k + 1 : Nat) : Int) + 4 * (M.EPS_H : Int) := by
          have : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.mul_add]; omega
        have hd4_bound := stepBias4_bound_xy M (g := g) hs ha0'
        by_cases hbranch : ((M.actOf s == 1) && !(decide (g % 4 ≥ 2))) || ((M.actOf s != 1) && decide (g % 4 ≥ 2))
        · simp only [hbranch, ↓reduceIte]
          let idx := boolIdx (flipBool g (rx 0))
          have hidx : idx < 2 := boolIdx_lt_two _
          have hnxt : M.nxtOf s idx < M.R := by
            by_cases ha1 : M.actOf s = 1
            · exact ((M.hX s hs ha1).1 idx hidx).1
            · exact ((M.hY s hs ha0' ha1).1 idx hidx).1
          have hrec := ih (k + 1) (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
            (tailStream rx) ry hnxt
          dsimp only [idx] at hrec ⊢
          refine ⟨hrec.1, by omega, ?_, by omega, by omega⟩
          have hrec_eq := hrec.2.2.1
          have hsub : (((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (tailStream rx) ry).di + 1 : Nat) : Int) -
              ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (tailStream rx) ry).dj : Int) =
              ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (tailStream rx) ry).di : Int) -
              ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (tailStream rx) ry).dj : Int) + 1 := by omega
          dsimp only [idx] at hsub
          rw [hsub, Int.mul_add (M.Q : Int), Int.mul_one]
          omega
        · simp only [hbranch, Bool.false_eq_true, ↓reduceIte]
          let idx := boolIdx (flipBool g (ry 0))
          have hidx : idx < 2 := boolIdx_lt_two _
          have hnxt : M.nxtOf s idx < M.R := by
            by_cases ha1 : M.actOf s = 1
            · exact ((M.hX s hs ha1).1 idx hidx).1
            · exact ((M.hY s hs ha0' ha1).1 idx hidx).1
          have hrec := ih (k + 1) (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
            rx (tailStream ry) hnxt
          dsimp only [idx] at hrec ⊢
          refine ⟨hrec.1, by omega, ?_, by omega, by omega⟩
          have hrec_eq := hrec.2.2.1
          have hsub : ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) rx (tailStream ry)).di : Int) -
              (((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) rx (tailStream ry)).dj + 1 : Nat) : Int) =
              ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) rx (tailStream ry)).di : Int) -
              ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) rx (tailStream ry)).dj : Int) - 1 := by omega
          dsimp only [idx] at hsub
          rw [hsub, Int.mul_sub (M.Q : Int), Int.mul_one]
          omega

/-! ### Exact Soundness Bridge: `exec` Majorizes `ed` on Every String Pair -/

theorem exec_sound (M : CertAuto) (X Y : Nat → Bool) :
    ∀ budget s g i j base, s < M.R →
      Sound (symX g X Y) (symY g X Y) (symI g i j) (symJ g i j) base (M.stateOf s) →
      let r := exec M s g budget (dropStream X i) (dropStream Y j)
      Sound (symX r.endG X Y) (symY r.endG X Y) (symI r.endG (i + r.di) (j + r.dj))
        (symJ r.endG (i + r.di) (j + r.dj)) (base + r.cost) (M.stateOf r.endS) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s g i j base hs hsound
    match budget with
    | 0 => simpa [exec] using hsound
    | 1 => simpa [exec] using hsound
    | k + 2 =>
      simp only [exec]
      by_cases ha0 : M.actOf s == 0
      · simp only [ha0, ↓reduceIte]
        have ha0' : M.actOf s = 0 := by simpa using ha0
        have hb := M.hBoth s hs ha0'
        let bx := dropStream X i 0
        let by_ := dropStream Y j 0
        let cbx := flipBool g (if g % 4 ≥ 2 then by_ else bx)
        let cby := flipBool g (if g % 4 ≥ 2 then bx else by_)
        let idx := 2 * boolIdx cbx + boolIdx cby
        have hidx : idx < 4 := boolIdx_pair_lt_four cbx cby
        have hcbx : cbx = symX g X Y (symI g i j) := by
          dsimp only [cbx, bx, by_, dropStream, flipBool, symX, symI]
          by_cases hsw : g % 4 ≥ 2 <;> by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
        have hcby : cby = symY g X Y (symJ g i j) := by
          dsimp only [cby, bx, by_, dropStream, flipBool, symY, symJ]
          by_cases hsw : g % 4 ≥ 2 <;> by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
        have hid_x : (idx / 2 == 1) = cbx := by dsimp only [idx, boolIdx]; cases cbx <;> cases cby <;> rfl
        have hid_y : (idx % 2 == 1) = cby := by dsimp only [idx, boolIdx]; cases cbx <;> cases cby <;> rfl
        have hchk := (hb.1 idx hidx).2
        rw [hid_x, hid_y, hcbx, hcby] at hchk
        have hstep := sound_of_checkStepBoth hsound hchk
        have hstep' := sound_to_applySym hstep
        have hcomp := sym_comp_all g (M.symOf s idx) X Y (i + 1) (j + 1)
        have hsi : symI g (i + 1) (j + 1) = symI g i j + 1 := by unfold symI; split <;> rfl
        have hsj : symJ g (i + 1) (j + 1) = symJ g i j + 1 := by unfold symJ; split <;> rfl
        rw [← hsi, ← hsj, ← hcomp.1, ← hcomp.2.1, ← hcomp.2.2.1, ← hcomp.2.2.2] at hstep'
        rw [tailStream_drop, tailStream_drop]
        have hrec := ih k (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
          (i + 1) (j + 1) (base + M.costOf s idx) (hb.1 idx hidx).1 hstep'
        have ha1 : i + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).di + 1 =
            i + 1 + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).di := by omega
        have ha2 : j + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).dj + 1 =
            j + 1 + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).dj := by omega
        have ha3 : base + (M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).cost) =
            base + M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) k (dropStream X (i + 1)) (dropStream Y (j + 1))).cost := by omega
        dsimp only at hrec ⊢
        rw [← Nat.add_assoc, ← Nat.add_assoc, ha1, ha2, ha3]
        exact hrec
      · have ha0' : M.actOf s ≠ 0 := by simpa using ha0
        simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        by_cases hbranch : ((M.actOf s == 1) && !(decide (g % 4 ≥ 2))) || ((M.actOf s != 1) && decide (g % 4 ≥ 2))
        · simp only [hbranch, ↓reduceIte]
          let cb := flipBool g (dropStream X i 0)
          let idx := boolIdx cb
          have hidx : idx < 2 := boolIdx_lt_two cb
          have hid : (idx == 1) = cb := by dsimp only [idx, boolIdx]; cases cb <;> rfl
          -- Determine whether unswapped (act = 1) or swapped (act ≠ 1)
          have hstep' : Sound (symX (compSym g (M.symOf s idx)) X Y)
              (symY (compSym g (M.symOf s idx)) X Y)
              (symI (compSym g (M.symOf s idx)) (i + 1) j)
              (symJ (compSym g (M.symOf s idx)) (i + 1) j)
              (base + M.costOf s idx) (M.stateOf (M.nxtOf s idx)) ∧ M.nxtOf s idx < M.R := by
            have hcomp := sym_comp_all g (M.symOf s idx) X Y (i + 1) j
            by_cases hsw : g % 4 ≥ 2
            · -- Swapped: so actOf s ≠ 1, canonical stepY advances symJ (which is i)!
              have ha1 : M.actOf s ≠ 1 := by
                intro heq; simp [heq, hsw] at hbranch
              have hy := M.hY s hs ha0' ha1
              have hcb : cb = symY g X Y (symJ g i j) := by
                dsimp only [cb, dropStream, flipBool, symY, symJ]
                by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
              have hchk := (hy.1 idx hidx).2
              rw [hid, hcb] at hchk
              have hst := sound_to_applySym (sound_of_checkStepY hsound hchk)
              have hsi : symI g (i + 1) j = symI g i j := by unfold symI; simp [hsw]
              have hsj : symJ g (i + 1) j = symJ g i j + 1 := by unfold symJ; simp [hsw]
              rw [← hsi, ← hsj, ← hcomp.1, ← hcomp.2.1, ← hcomp.2.2.1, ← hcomp.2.2.2] at hst
              exact ⟨hst, (hy.1 idx hidx).1⟩
            · -- Unswapped: so actOf s = 1, canonical stepX advances symI (which is i)!
              have ha1 : M.actOf s = 1 := by
                by_cases hne : M.actOf s = 1
                · exact hne
                · have hb1 : (M.actOf s == 1) = false := by simp [hne]
                  simp [hb1, hsw] at hbranch
              have hx := M.hX s hs ha1
              have hcb : cb = symX g X Y (symI g i j) := by
                dsimp only [cb, dropStream, flipBool, symX, symI]
                by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
              have hchk := (hx.1 idx hidx).2
              rw [hid, hcb] at hchk
              have hst := sound_to_applySym (sound_of_checkStepX hsound hchk)
              have hsi : symI g (i + 1) j = symI g i j + 1 := by unfold symI; simp [hsw]
              have hsj : symJ g (i + 1) j = symJ g i j := by unfold symJ; simp [hsw]
              rw [← hsi, ← hsj, ← hcomp.1, ← hcomp.2.1, ← hcomp.2.2.1, ← hcomp.2.2.2] at hst
              exact ⟨hst, (hx.1 idx hidx).1⟩
          rw [tailStream_drop]
          have hrec := ih (k + 1) (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
            (i + 1) j (base + M.costOf s idx) hstep'.2 hstep'.1
          dsimp only at hrec ⊢
          have ha1 : i + ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X (i + 1)) (dropStream Y j)).di + 1) =
              i + 1 + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X (i + 1)) (dropStream Y j)).di := by omega
          have ha3 : base + (M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X (i + 1)) (dropStream Y j)).cost) =
              base + M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X (i + 1)) (dropStream Y j)).cost := by omega
          rw [ha1, ha3]
          exact hrec
        · simp only [hbranch, Bool.false_eq_true, ↓reduceIte]
          let cb := flipBool g (dropStream Y j 0)
          let idx := boolIdx cb
          have hidx : idx < 2 := boolIdx_lt_two cb
          have hid : (idx == 1) = cb := by dsimp only [idx, boolIdx]; cases cb <;> rfl
          have hstep' : Sound (symX (compSym g (M.symOf s idx)) X Y)
              (symY (compSym g (M.symOf s idx)) X Y)
              (symI (compSym g (M.symOf s idx)) i (j + 1))
              (symJ (compSym g (M.symOf s idx)) i (j + 1))
              (base + M.costOf s idx) (M.stateOf (M.nxtOf s idx)) ∧ M.nxtOf s idx < M.R := by
            have hcomp := sym_comp_all g (M.symOf s idx) X Y i (j + 1)
            by_cases hsw : g % 4 ≥ 2
            · -- Swapped and branch false => actOf s = 1, canonical stepX advances symI (which is j)!
              have ha1 : M.actOf s = 1 := by
                by_cases hne : M.actOf s = 1
                · exact hne
                · have hb1 : (M.actOf s != 1) = true := by simp [hne]
                  simp [hb1, hsw] at hbranch
              have hx := M.hX s hs ha1
              have hcb : cb = symX g X Y (symI g i j) := by
                dsimp only [cb, dropStream, flipBool, symX, symI]
                by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
              have hchk := (hx.1 idx hidx).2
              rw [hid, hcb] at hchk
              have hst := sound_to_applySym (sound_of_checkStepX hsound hchk)
              have hsi : symI g i (j + 1) = symI g i j + 1 := by unfold symI; simp [hsw]
              have hsj : symJ g i (j + 1) = symJ g i j := by unfold symJ; simp [hsw]
              rw [← hsi, ← hsj, ← hcomp.1, ← hcomp.2.1, ← hcomp.2.2.1, ← hcomp.2.2.2] at hst
              exact ⟨hst, (hx.1 idx hidx).1⟩
            · -- Unswapped and branch false => actOf s ≠ 1, canonical stepY advances symJ (which is j)!
              have ha1 : M.actOf s ≠ 1 := by
                intro heq; simp [heq, hsw] at hbranch
              have hy := M.hY s hs ha0' ha1
              have hcb : cb = symY g X Y (symJ g i j) := by
                dsimp only [cb, dropStream, flipBool, symY, symJ]
                by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl]
              have hchk := (hy.1 idx hidx).2
              rw [hid, hcb] at hchk
              have hst := sound_to_applySym (sound_of_checkStepY hsound hchk)
              have hsi : symI g i (j + 1) = symI g i j := by unfold symI; simp [hsw]
              have hsj : symJ g i (j + 1) = symJ g i j + 1 := by unfold symJ; simp [hsw]
              rw [← hsi, ← hsj, ← hcomp.1, ← hcomp.2.1, ← hcomp.2.2.1, ← hcomp.2.2.2] at hst
              exact ⟨hst, (hy.1 idx hidx).1⟩
          rw [tailStream_drop]
          have hrec := ih (k + 1) (by omega) (M.nxtOf s idx) (compSym g (M.symOf s idx))
            i (j + 1) (base + M.costOf s idx) hstep'.2 hstep'.1
          dsimp only at hrec ⊢
          have ha2 : j + ((exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X i) (dropStream Y (j + 1))).dj + 1) =
              j + 1 + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X i) (dropStream Y (j + 1))).dj := by omega
          have ha3 : base + (M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X i) (dropStream Y (j + 1))).cost) =
              base + M.costOf s idx + (exec M (M.nxtOf s idx) (compSym g (M.symOf s idx)) (k + 1) (dropStream X i) (dropStream Y (j + 1))).cost := by omega
          rw [ha2, ha3]
          exact hrec

/-- Pointwise edit-distance upper bound from running `exec` from `(0, 0)` for `2 * n` bits. -/
theorem ed_le_exec_2n (M : CertAuto) (X Y : Nat → Bool) (n : Nat) :
    let r := exec M 0 0 (2 * n) X Y
    (ed X Y n n : Int) ≤ r.cost + Int.natAbs ((r.di : Int) - (r.dj : Int)) := by
  have hinit : Sound (symX 0 X Y) (symY 0 X Y) (symI 0 0 0) (symJ 0 0 0) 0 (M.stateOf 0) := by
    rw [M.hInit]; exact sound_init X Y
  have hdropX : dropStream X 0 = X := by funext t; simp [dropStream]
  have hdropY : dropStream Y 0 = Y := by funext t; simp [dropStream]
  have hs := exec_sound M X Y (2 * n) 0 0 0 0 0 M.hR hinit
  have hinv := exec_invariants M (2 * n) 0 0 X Y M.hR
  rw [hdropX, hdropY] at hs
  dsimp only at hs hinv ⊢
  have hed := ed_le_of_sound hs
  rw [ed_sym_group] at hed
  simp only [Nat.zero_add, Int.zero_add] at hed
  have hadj := ed_adjust X Y (exec M 0 0 (2 * n) X Y).di (exec M 0 0 (2 * n) X Y).dj n hinv.2.1
  omega

/-! ### Exact Finite-Stream Averages (`avgSum`) & Splitting Identities -/

/-- Exact integer sum of `F (bitFn x) (bitFn y)` over `x < 2^rx`, `y < 2^ry`. -/
def avgSum (rx ry : Nat) (F : (Nat → Bool) → (Nat → Bool) → Int) : Int :=
  finSumInt (2 ^ rx) (fun x => finSumInt (2 ^ ry) (fun y => F (bitFn x) (bitFn y)))

theorem avgSum_congr (rx ry : Nat) (F G : (Nat → Bool) → (Nat → Bool) → Int)
    (h : ∀ x y, F x y = G x y) : avgSum rx ry F = avgSum rx ry G := by
  unfold avgSum
  apply finSumInt_congr; intro x _
  apply finSumInt_congr; intro y _
  exact h _ _

theorem avgSum_add (rx ry : Nat) (F G : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum rx ry (fun x y => F x y + G x y) = avgSum rx ry F + avgSum rx ry G := by
  unfold avgSum
  rw [finSumInt_congr _ _ _ (fun x _ => finSumInt_add _ _ _), finSumInt_add]

theorem avgSum_sub (rx ry : Nat) (F G : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum rx ry (fun x y => F x y - G x y) = avgSum rx ry F - avgSum rx ry G := by
  unfold avgSum
  rw [finSumInt_congr _ _ _ (fun x _ => finSumInt_sub _ _ _), finSumInt_sub]

theorem avgSum_mul_left (rx ry : Nat) (c : Int) (F : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum rx ry (fun x y => c * F x y) = c * avgSum rx ry F := by
  unfold avgSum
  rw [finSumInt_congr _ _ _ (fun x _ => finSumInt_mul_left _ c _), finSumInt_mul_left]

theorem avgSum_const (rx ry : Nat) (c : Int) :
    avgSum rx ry (fun _ _ => c) = ((2 ^ (rx + ry) : Nat) : Int) * c := by
  unfold avgSum
  rw [finSumInt_congr _ _ _ (fun _ _ => finSumInt_const _ c), finSumInt_const]
  rw [← Int.mul_assoc]
  congr 1
  have h : 2 ^ (rx + ry) = 2 ^ rx * 2 ^ ry := Nat.pow_add 2 rx ry
  omega

theorem avgSum_le (rx ry : Nat) (F G : (Nat → Bool) → (Nat → Bool) → Int)
    (h : ∀ x y, F x y ≤ G x y) : avgSum rx ry F ≤ avgSum rx ry G := by
  unfold avgSum
  apply finSumInt_le; intro x _
  apply finSumInt_le; intro y _
  exact h _ _

/-- Prepend a single bit `b` onto a bitstream. -/
def consStream (b : Bool) (S : Nat → Bool) : Nat → Bool
  | 0 => b
  | t + 1 => S t

theorem bitFn_double_eq_cons (x : Nat) : bitFn (2 * x) = consStream false (bitFn x) := by
  funext t; cases t with
  | zero => exact bitFn_double_zero x
  | succ t => exact bitFn_double_succ x t

theorem bitFn_double_succ_eq_cons (x : Nat) : bitFn (2 * x + 1) = consStream true (bitFn x) := by
  funext t; cases t with
  | zero => exact bitFn_double_succ_zero x
  | succ t => exact bitFn_double_succ_succ x t

theorem tailStream_cons (b : Bool) (S : Nat → Bool) : tailStream (consStream b S) = S := by
  funext t; rfl

theorem avgSum_split_x (rx ry : Nat) (F : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum (rx + 1) ry F =
    avgSum rx ry (fun x y => F (consStream false x) y) +
    avgSum rx ry (fun x y => F (consStream true x) y) := by
  unfold avgSum
  rw [finSumInt_two_pow_succ]
  congr 1
  · apply finSumInt_congr; intro x _; rw [bitFn_double_eq_cons]
  · apply finSumInt_congr; intro x _; rw [bitFn_double_succ_eq_cons]

theorem avgSum_split_y (rx ry : Nat) (F : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum rx (ry + 1) F =
    avgSum rx ry (fun x y => F x (consStream false y)) +
    avgSum rx ry (fun x y => F x (consStream true y)) := by
  unfold avgSum
  have hinner : ∀ x,
      finSumInt (2 ^ (ry + 1)) (fun y => F (bitFn x) (bitFn y)) =
      finSumInt (2 ^ ry) (fun y => F (bitFn x) (consStream false (bitFn y))) +
      finSumInt (2 ^ ry) (fun y => F (bitFn x) (consStream true (bitFn y))) := by
    intro x
    rw [finSumInt_two_pow_succ]
    congr 1
    · apply finSumInt_congr; intro y _; rw [bitFn_double_eq_cons]
    · apply finSumInt_congr; intro y _; rw [bitFn_double_succ_eq_cons]
  rw [finSumInt_congr _ _ _ (fun x _ => hinner x), finSumInt_add]

theorem avgSum_split_xy (rx ry : Nat) (F : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum (rx + 1) (ry + 1) F =
    avgSum rx ry (fun x y => F (consStream false x) (consStream false y)) +
    avgSum rx ry (fun x y => F (consStream false x) (consStream true y)) +
    avgSum rx ry (fun x y => F (consStream true x) (consStream false y)) +
    avgSum rx ry (fun x y => F (consStream true x) (consStream true y)) := by
  rw [avgSum_split_x, avgSum_split_y, avgSum_split_y]
  omega

/-- Finite Cauchy-Schwarz on `avgSum rx ry`: `(avgSum F)^2 ≤ 2^(rx+ry) * avgSum (F^2)`. -/
theorem avgSum_cauchy_schwarz (rx ry : Nat) (F : (Nat → Bool) → (Nat → Bool) → Int) :
    avgSum rx ry F * avgSum rx ry F ≤
    ((2 ^ (rx + ry) : Nat) : Int) * avgSum rx ry (fun x y => F x y * F x y) := by
  unfold avgSum
  -- Apply 1D Cauchy-Schwarz on outer sum (size 2^rx), then on each inner sum (size 2^ry)
  have h1 := finSumInt_cauchy_schwarz (2 ^ rx) (fun x => finSumInt (2 ^ ry) (fun y => F (bitFn x) (bitFn y)))
  have h2 : finSumInt (2 ^ rx) (fun x =>
      finSumInt (2 ^ ry) (fun y => F (bitFn x) (bitFn y)) *
      finSumInt (2 ^ ry) (fun y => F (bitFn x) (bitFn y))) ≤
      ((2 ^ ry : Nat) : Int) * finSumInt (2 ^ rx) (fun x => finSumInt (2 ^ ry) (fun y => F (bitFn x) (bitFn y) * F (bitFn x) (bitFn y))) := by
    rw [← finSumInt_mul_left]
    apply finSumInt_le; intro x _
    exact finSumInt_cauchy_schwarz (2 ^ ry) (fun y => F (bitFn x) (bitFn y))
  have hpos : (0 : Int) ≤ ((2 ^ rx : Nat) : Int) := Int.natCast_nonneg _
  have hmul := Int.mul_le_mul_of_nonneg_left h2 hpos
  have hpow : ((2 ^ (rx + ry) : Nat) : Int) = ((2 ^ rx : Nat) : Int) * ((2 ^ ry : Nat) : Int) := by
    have : 2 ^ (rx + ry) = 2 ^ rx * 2 ^ ry := Nat.pow_add 2 rx ry
    omega
  rw [← Int.mul_assoc, ← hpow] at hmul
  exact Int.le_trans h1 hmul

/-! ### Helper: Permutation of 2 or 4 Outcomes under Symmetry `g` -/

private theorem sum2_flip (g : Nat) (f : Nat → Int) :
    f (boolIdx (flipBool g false)) + f (boolIdx (flipBool g true)) = f 0 + f 1 := by
  unfold flipBool boolIdx
  by_cases h : g % 2 == 1 <;> simp [h] <;> omega

private theorem sum4_sym (g : Nat) (f : Nat → Int) :
    let idx := fun bx by_ => 2 * boolIdx (flipBool g (if g % 4 ≥ 2 then by_ else bx)) +
                             boolIdx (flipBool g (if g % 4 ≥ 2 then bx else by_))
    f (idx false false) + f (idx false true) + f (idx true false) + f (idx true true) =
    f 0 + f 1 + f 2 + f 3 := by
  dsimp only [flipBool, boolIdx]
  by_cases hsw : g % 4 ≥ 2 <;> by_cases hfl : g % 2 == 1 <;> simp [hsw, hfl] <;> omega

/-! ### Theorem 1: Exact Bellman Telescoping Bound on `cost` -/

theorem bellman_telescope (M : CertAuto) :
    ∀ budget rx ry s g, budget ≤ rx → budget ≤ ry → s < M.R →
      2 * (M.Q : Int) * avgSum rx ry (fun x y => (exec M s g budget x y).cost) +
      2 * avgSum rx ry (fun x y => M.VOf (exec M s g budget x y).endS - M.VOf s) ≤
      (M.PV : Int) * (budget : Int) * ((2 ^ (rx + ry) : Nat) : Int) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro rx ry s g hrx hry hs
    match budget with
    | 0 =>
      simp only [exec, Int.sub_self, avgSum_const]; omega
    | 1 =>
      simp only [exec, Int.sub_self, avgSum_const, Int.mul_zero, Int.add_zero]
      have hnn : (0 : Int) ≤ (M.PV : Int) * ((1 : Nat) : Int) * ((2 ^ (rx + ry) : Nat) : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)) (Int.natCast_nonneg _)
      exact hnn
    | k + 2 =>
      by_cases ha0 : M.actOf s == 0
      · -- BOTH action: splits into 4 outcomes on (rx - 1, ry - 1), budget drops k + 2 -> k
        have ha0' : M.actOf s = 0 := by simpa using ha0
        have hb := M.hBoth s hs ha0'
        cases rx with
        | zero => omega
        | succ rx' =>
          cases ry with
          | zero => omega
          | succ ry' =>
            let idxOf := fun bx by_ =>
              2 * boolIdx (flipBool g (if g % 4 ≥ 2 then by_ else bx)) +
              boolIdx (flipBool g (if g % 4 ≥ 2 then bx else by_))
            have hstep_b : ∀ bx by_,
                2 * (M.Q : Int) * avgSum rx' ry' (fun x y => (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).cost) +
                2 * avgSum rx' ry' (fun x y => M.VOf (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).endS - M.VOf s) ≤
                (2 * (M.Q : Int) * M.costOf s (idxOf bx by_) +
                 2 * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s) +
                 (M.PV : Int) * (k : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) := by
              intro bx by_
              have hidx : idxOf bx by_ < 4 := boolIdx_pair_lt_four _ _
              have hnxt := (hb.1 (idxOf bx by_) hidx).1
              have hrec := ih k (by omega) rx' ry' (M.nxtOf s (idxOf bx by_))
                (compSym g (M.symOf s (idxOf bx by_))) (by omega) (by omega) hnxt
              have heq_c : avgSum rx' ry' (fun x y => (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).cost) =
                  ((2 ^ (rx' + ry') : Nat) : Int) * M.costOf s (idxOf bx by_) +
                  avgSum rx' ry' (fun x y => (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).cost) := by
                rw [avgSum_congr rx' ry' _ (fun x y => M.costOf s (idxOf bx by_) +
                    (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).cost)]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, consStream, tailStream_cons, idxOf]
              have heq_v : avgSum rx' ry' (fun x y => M.VOf (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).endS - M.VOf s) =
                  avgSum rx' ry' (fun x y => M.VOf (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).endS -
                    M.VOf (M.nxtOf s (idxOf bx by_))) +
                  ((2 ^ (rx' + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s) := by
                rw [avgSum_congr rx' ry' _ (fun x y =>
                    (M.VOf (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).endS -
                      M.VOf (M.nxtOf s (idxOf bx by_))) +
                    (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s))]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, consStream, tailStream_cons, idxOf]; omega
              rw [heq_c, heq_v]
              have hmul : (2 * (M.Q : Int) * M.costOf s (idxOf bx by_) +
                  2 * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s) + (M.PV : Int) * (k : Int)) *
                  ((2 ^ (rx' + ry') : Nat) : Int) =
                  2 * (M.Q : Int) * (((2 ^ (rx' + ry') : Nat) : Int) * M.costOf s (idxOf bx by_)) +
                  2 * (((2 ^ (rx' + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s)) +
                  (M.PV : Int) * (k : Int) * ((2 ^ (rx' + ry') : Nat) : Int) := by
                rw [Int.add_mul, Int.add_mul]
                have e1 : 2 * (M.Q : Int) * M.costOf s (idxOf bx by_) * ((2 ^ (rx' + ry') : Nat) : Int) =
                    2 * (M.Q : Int) * (((2 ^ (rx' + ry') : Nat) : Int) * M.costOf s (idxOf bx by_)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.costOf s (idxOf bx by_)) ((2 ^ (rx' + ry') : Nat) : Int)]
                have e2 : 2 * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s) * ((2 ^ (rx' + ry') : Nat) : Int) =
                    2 * (((2 ^ (rx' + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.VOf (M.nxtOf s (idxOf bx by_)) - M.VOf s)]
                rw [e1, e2]
              rw [hmul, Int.mul_add, Int.mul_add]; omega
            rw [avgSum_split_xy rx' ry', avgSum_split_xy rx' ry']
            have h00 := hstep_b false false
            have h01 := hstep_b false true
            have h10 := hstep_b true false
            have h11 := hstep_b true true
            have hsum4_c := sum4_sym g (fun i => M.costOf s i)
            have hsum4_v := sum4_sym g (fun i => M.VOf (M.nxtOf s i))
            dsimp only at hsum4_c hsum4_v
            have hbell := hb.2.1
            have hpow : ((2 ^ ((rx' + 1) + (ry' + 1)) : Nat) : Int) = 4 * ((2 ^ (rx' + ry') : Nat) : Int) := by
              have : 2 ^ ((rx' + 1) + (ry' + 1)) = 4 * 2 ^ (rx' + ry') := by
                have h1 : (rx' + 1) + (ry' + 1) = (rx' + ry') + 2 := by omega
                rw [h1, Nat.pow_add]; omega
              omega
            rw [hpow]
            have hcomb :
                (2 * (M.Q : Int) * M.costOf s (idxOf false false) + 2 * (M.VOf (M.nxtOf s (idxOf false false)) - M.VOf s) + (M.PV : Int) * (k : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) +
                (2 * (M.Q : Int) * M.costOf s (idxOf false true) + 2 * (M.VOf (M.nxtOf s (idxOf false true)) - M.VOf s) + (M.PV : Int) * (k : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) +
                (2 * (M.Q : Int) * M.costOf s (idxOf true false) + 2 * (M.VOf (M.nxtOf s (idxOf true false)) - M.VOf s) + (M.PV : Int) * (k : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) +
                (2 * (M.Q : Int) * M.costOf s (idxOf true true) + 2 * (M.VOf (M.nxtOf s (idxOf true true)) - M.VOf s) + (M.PV : Int) * (k : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) ≤
                (M.PV : Int) * ((k + 2 : Nat) : Int) * (4 * ((2 ^ (rx' + ry') : Nat) : Int)) := by
              have hfac : ∀ a b c d p : Int, a * p + b * p + c * p + d * p = (a + b + c + d) * p := by
                intro a b c d p; rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul]
              rw [hfac]
              have hrhs : (M.PV : Int) * ((k + 2 : Nat) : Int) * (4 * ((2 ^ (rx' + ry') : Nat) : Int)) =
                  (4 * (M.PV : Int) * ((k + 2 : Nat) : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) := by
                ac_rfl
              rw [hrhs]
              apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
              have hqsum :
                  2 * (M.Q : Int) * M.costOf s (idxOf false false) + 2 * (M.Q : Int) * M.costOf s (idxOf false true) +
                  2 * (M.Q : Int) * M.costOf s (idxOf true false) + 2 * (M.Q : Int) * M.costOf s (idxOf true true) =
                  2 * ((M.Q : Int) * (M.costOf s 0 + M.costOf s 1 + M.costOf s 2 + M.costOf s 3)) := by
                rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hsum4_c, Int.mul_assoc]
              have hk2 : 4 * (M.PV : Int) * ((k + 2 : Nat) : Int) = 4 * ((M.PV : Int) * (k : Int)) + 8 * (M.PV : Int) := by
                have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
                rw [this, Int.mul_add, Int.mul_assoc]; omega
              dsimp only [idxOf] at hqsum hsum4_v ⊢
              omega
            simp only [Int.mul_add]
            omega
      · -- Single-bit step (X or Y): splits into 2 outcomes, budget drops k + 2 -> k + 1
        have ha0' : M.actOf s ≠ 0 := by simpa using ha0
        have hbell1 : (M.Q : Int) * (M.costOf s 0 + M.costOf s 1) +
            (M.VOf (M.nxtOf s 0) + M.VOf (M.nxtOf s 1)) - 2 * M.VOf s ≤ (M.PV : Int) ∧
            (∀ i < 2, M.nxtOf s i < M.R) := by
          by_cases ha1 : M.actOf s = 1
          · exact ⟨(M.hX s hs ha1).2.1, fun i hi => ((M.hX s hs ha1).1 i hi).1⟩
          · exact ⟨(M.hY s hs ha0' ha1).2.1, fun i hi => ((M.hY s hs ha0' ha1).1 i hi).1⟩
        by_cases hbranch : ((M.actOf s == 1) && !(decide (g % 4 ≥ 2))) || ((M.actOf s != 1) && decide (g % 4 ≥ 2))
        · -- Real X step: split rx = rx' + 1
          cases rx with
          | zero => omega
          | succ rx' =>
            let idxOf := fun b => boolIdx (flipBool g b)
            have hstep_1 : ∀ b,
                2 * (M.Q : Int) * avgSum rx' ry (fun x y => (exec M s g (k + 2) (consStream b x) y).cost) +
                2 * avgSum rx' ry (fun x y => M.VOf (exec M s g (k + 2) (consStream b x) y).endS - M.VOf s) ≤
                (2 * (M.Q : Int) * M.costOf s (idxOf b) +
                 2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) +
                 (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx' + ry) : Nat) : Int) := by
              intro b
              have hidx : idxOf b < 2 := by dsimp only [idxOf]; cases flipBool g b <;> decide
              have hnxt := hbell1.2 (idxOf b) hidx
              have hrec := ih (k + 1) (by omega) rx' ry (M.nxtOf s (idxOf b))
                (compSym g (M.symOf s (idxOf b))) (by omega) (by omega) hnxt
              have heq_c : avgSum rx' ry (fun x y => (exec M s g (k + 2) (consStream b x) y).cost) =
                  ((2 ^ (rx' + ry) : Nat) : Int) * M.costOf s (idxOf b) +
                  avgSum rx' ry (fun x y => (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).cost) := by
                rw [avgSum_congr rx' ry _ (fun x y => M.costOf s (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).cost)]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf]
              have heq_v : avgSum rx' ry (fun x y => M.VOf (exec M s g (k + 2) (consStream b x) y).endS - M.VOf s) =
                  avgSum rx' ry (fun x y => M.VOf (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).endS -
                    M.VOf (M.nxtOf s (idxOf b))) +
                  ((2 ^ (rx' + ry) : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) := by
                rw [avgSum_congr rx' ry _ (fun x y =>
                    (M.VOf (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).endS -
                      M.VOf (M.nxtOf s (idxOf b))) +
                    (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s))]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf]; omega
              rw [heq_c, heq_v]
              have hmul : (2 * (M.Q : Int) * M.costOf s (idxOf b) +
                  2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) *
                  ((2 ^ (rx' + ry) : Nat) : Int) =
                  2 * (M.Q : Int) * (((2 ^ (rx' + ry) : Nat) : Int) * M.costOf s (idxOf b)) +
                  2 * (((2 ^ (rx' + ry) : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)) +
                  (M.PV : Int) * ((k + 1 : Nat) : Int) * ((2 ^ (rx' + ry) : Nat) : Int) := by
                rw [Int.add_mul, Int.add_mul]
                have e1 : 2 * (M.Q : Int) * M.costOf s (idxOf b) * ((2 ^ (rx' + ry) : Nat) : Int) =
                    2 * (M.Q : Int) * (((2 ^ (rx' + ry) : Nat) : Int) * M.costOf s (idxOf b)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.costOf s (idxOf b))]
                have e2 : 2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) * ((2 ^ (rx' + ry) : Nat) : Int) =
                    2 * (((2 ^ (rx' + ry) : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)]
                rw [e1, e2]
              rw [hmul, Int.mul_add, Int.mul_add]; omega
            rw [avgSum_split_x rx' ry, avgSum_split_x rx' ry]
            have h0 := hstep_1 false
            have h1 := hstep_1 true
            have hsum2_c := sum2_flip g (fun i => M.costOf s i)
            have hsum2_v := sum2_flip g (fun i => M.VOf (M.nxtOf s i))
            have hpow : ((2 ^ ((rx' + 1) + ry) : Nat) : Int) = 2 * ((2 ^ (rx' + ry) : Nat) : Int) := by
              have : 2 ^ ((rx' + 1) + ry) = 2 * 2 ^ (rx' + ry) := by
                have : (rx' + 1) + ry = (rx' + ry) + 1 := by omega
                rw [this, Nat.pow_succ]; omega
              omega
            rw [hpow]
            have hcomb :
                (2 * (M.Q : Int) * M.costOf s (idxOf false) + 2 * (M.VOf (M.nxtOf s (idxOf false)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx' + ry) : Nat) : Int) +
                (2 * (M.Q : Int) * M.costOf s (idxOf true) + 2 * (M.VOf (M.nxtOf s (idxOf true)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx' + ry) : Nat) : Int) ≤
                (M.PV : Int) * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx' + ry) : Nat) : Int)) := by
              rw [← Int.add_mul]
              have hrhs : (M.PV : Int) * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx' + ry) : Nat) : Int)) =
                  (2 * (M.PV : Int) * ((k + 2 : Nat) : Int)) * ((2 ^ (rx' + ry) : Nat) : Int) := by
                ac_rfl
              rw [hrhs]
              apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
              have hqsum : 2 * (M.Q : Int) * M.costOf s (idxOf false) + 2 * (M.Q : Int) * M.costOf s (idxOf true) =
                  2 * ((M.Q : Int) * (M.costOf s 0 + M.costOf s 1)) := by
                rw [← Int.mul_add, hsum2_c, Int.mul_assoc]
              have hk2 : 2 * (M.PV : Int) * ((k + 2 : Nat) : Int) = 2 * ((M.PV : Int) * ((k + 1 : Nat) : Int)) + 2 * (M.PV : Int) := by
                have : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
                rw [this, Int.mul_add, Int.mul_assoc]; omega
              have hbi := hbell1.1
              dsimp only [idxOf] at hqsum hsum2_v ⊢
              omega
            simp only [Int.mul_add]
            omega
        · -- Real Y step: split ry = ry' + 1
          cases ry with
          | zero => omega
          | succ ry' =>
            let idxOf := fun b => boolIdx (flipBool g b)
            have hstep_1 : ∀ b,
                2 * (M.Q : Int) * avgSum rx ry' (fun x y => (exec M s g (k + 2) x (consStream b y)).cost) +
                2 * avgSum rx ry' (fun x y => M.VOf (exec M s g (k + 2) x (consStream b y)).endS - M.VOf s) ≤
                (2 * (M.Q : Int) * M.costOf s (idxOf b) +
                 2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) +
                 (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx + ry') : Nat) : Int) := by
              intro b
              have hidx : idxOf b < 2 := by dsimp only [idxOf]; cases flipBool g b <;> decide
              have hnxt := hbell1.2 (idxOf b) hidx
              have hrec := ih (k + 1) (by omega) rx ry' (M.nxtOf s (idxOf b))
                (compSym g (M.symOf s (idxOf b))) (by omega) (by omega) hnxt
              have heq_c : avgSum rx ry' (fun x y => (exec M s g (k + 2) x (consStream b y)).cost) =
                  ((2 ^ (rx + ry') : Nat) : Int) * M.costOf s (idxOf b) +
                  avgSum rx ry' (fun x y => (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).cost) := by
                rw [avgSum_congr rx ry' _ (fun x y => M.costOf s (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).cost)]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf]
              have heq_v : avgSum rx ry' (fun x y => M.VOf (exec M s g (k + 2) x (consStream b y)).endS - M.VOf s) =
                  avgSum rx ry' (fun x y => M.VOf (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).endS -
                    M.VOf (M.nxtOf s (idxOf b))) +
                  ((2 ^ (rx + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) := by
                rw [avgSum_congr rx ry' _ (fun x y =>
                    (M.VOf (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).endS -
                      M.VOf (M.nxtOf s (idxOf b))) +
                    (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s))]
                · rw [avgSum_add, avgSum_const]
                · intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf]; omega
              rw [heq_c, heq_v]
              have hmul : (2 * (M.Q : Int) * M.costOf s (idxOf b) +
                  2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) *
                  ((2 ^ (rx + ry') : Nat) : Int) =
                  2 * (M.Q : Int) * (((2 ^ (rx + ry') : Nat) : Int) * M.costOf s (idxOf b)) +
                  2 * (((2 ^ (rx + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)) +
                  (M.PV : Int) * ((k + 1 : Nat) : Int) * ((2 ^ (rx + ry') : Nat) : Int) := by
                rw [Int.add_mul, Int.add_mul]
                have e1 : 2 * (M.Q : Int) * M.costOf s (idxOf b) * ((2 ^ (rx + ry') : Nat) : Int) =
                    2 * (M.Q : Int) * (((2 ^ (rx + ry') : Nat) : Int) * M.costOf s (idxOf b)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.costOf s (idxOf b))]
                have e2 : 2 * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s) * ((2 ^ (rx + ry') : Nat) : Int) =
                    2 * (((2 ^ (rx + ry') : Nat) : Int) * (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)) := by
                  rw [Int.mul_assoc, Int.mul_comm (M.VOf (M.nxtOf s (idxOf b)) - M.VOf s)]
                rw [e1, e2]
              rw [hmul, Int.mul_add, Int.mul_add]; omega
            rw [avgSum_split_y rx ry', avgSum_split_y rx ry']
            have h0 := hstep_1 false
            have h1 := hstep_1 true
            have hsum2_c := sum2_flip g (fun i => M.costOf s i)
            have hsum2_v := sum2_flip g (fun i => M.VOf (M.nxtOf s i))
            have hpow : ((2 ^ (rx + (ry' + 1)) : Nat) : Int) = 2 * ((2 ^ (rx + ry') : Nat) : Int) := by
              have : 2 ^ (rx + (ry' + 1)) = 2 * 2 ^ (rx + ry') := by
                have : rx + (ry' + 1) = (rx + ry') + 1 := by omega
                rw [this, Nat.pow_succ]; omega
              omega
            rw [hpow]
            have hcomb :
                (2 * (M.Q : Int) * M.costOf s (idxOf false) + 2 * (M.VOf (M.nxtOf s (idxOf false)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx + ry') : Nat) : Int) +
                (2 * (M.Q : Int) * M.costOf s (idxOf true) + 2 * (M.VOf (M.nxtOf s (idxOf true)) - M.VOf s) + (M.PV : Int) * ((k + 1 : Nat) : Int)) * ((2 ^ (rx + ry') : Nat) : Int) ≤
                (M.PV : Int) * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx + ry') : Nat) : Int)) := by
              rw [← Int.add_mul]
              have hrhs : (M.PV : Int) * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx + ry') : Nat) : Int)) =
                  (2 * (M.PV : Int) * ((k + 2 : Nat) : Int)) * ((2 ^ (rx + ry') : Nat) : Int) := by
                ac_rfl
              rw [hrhs]
              apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
              have hqsum : 2 * (M.Q : Int) * M.costOf s (idxOf false) + 2 * (M.Q : Int) * M.costOf s (idxOf true) =
                  2 * ((M.Q : Int) * (M.costOf s 0 + M.costOf s 1)) := by
                rw [← Int.mul_add, hsum2_c, Int.mul_assoc]
              have hk2 : 2 * (M.PV : Int) * ((k + 2 : Nat) : Int) = 2 * ((M.PV : Int) * ((k + 1 : Nat) : Int)) + 2 * (M.PV : Int) := by
                have : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
                rw [this, Int.mul_add, Int.mul_assoc]; omega
              have hbi := hbell1.1
              dsimp only [idxOf] at hqsum hsum2_v ⊢
              omega
            simp only [Int.mul_add]
            omega

/-! ### Theorem 2: Exact Martingale Mean-Zero & Second-Moment Bound on `mart4` -/

/-- Step increment bound `B4 = 4 * Q + 8 * H_MAX + 8 * EPS_H` so `|xi4| ≤ B4` at every step. -/
def stepBound4 (M : CertAuto) : Int :=
  4 * (M.Q : Int) + 8 * M.H_MAX + 8 * (M.EPS_H : Int)

private theorem sq_le_of_abs_le {x B : Int} (_hB : 0 ≤ B) (hlo : -B ≤ x) (hhi : x ≤ B) :
    x * x ≤ B * B := by
  have h1 : 0 ≤ B - x := by omega
  have h2 : 0 ≤ B + x := by omega
  have hprod : 0 ≤ (B - x) * (B + x) := Int.mul_nonneg h1 h2
  have hexp : (B - x) * (B + x) = B * B - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x B]; omega
  omega

theorem mart4_mean_and_var (M : CertAuto) :
    ∀ budget rx ry s g, budget ≤ rx → budget ≤ ry → s < M.R →
      avgSum rx ry (fun x y => (exec M s g budget x y).mart4) = 0 ∧
      avgSum rx ry (fun x y => (exec M s g budget x y).mart4 * (exec M s g budget x y).mart4) ≤
        stepBound4 M * stepBound4 M * (budget : Int) * ((2 ^ (rx + ry) : Nat) : Int) := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro rx ry s g hrx hry hs
    have hB_nn : 0 ≤ stepBound4 M := by
      unfold stepBound4; have := M.hH_MAX; omega
    match budget with
    | 0 =>
      simp only [exec]
      rw [avgSum_const, avgSum_const]; simp
    | 1 =>
      simp only [exec, Int.mul_zero, avgSum_const]
      refine ⟨by simp, ?_⟩
      have hsq : 0 ≤ stepBound4 M * stepBound4 M := Int.mul_nonneg hB_nn hB_nn
      have hnn := Int.mul_nonneg (Int.mul_nonneg hsq (by omega : (0 : Int) ≤ 1)) (Int.natCast_nonneg (2 ^ (rx + ry)))
      omega
    | k + 2 =>
      -- Helper: for any constant xi and zero-mean Z, E[(xi + Z)^2] = xi^2 + E[Z^2]
      have hvar_split : ∀ (r1 r2 : Nat) (xi : Int) (Z : (Nat → Bool) → (Nat → Bool) → Int),
          avgSum r1 r2 Z = 0 →
          avgSum r1 r2 (fun x y => (xi + Z x y) * (xi + Z x y)) =
            ((2 ^ (r1 + r2) : Nat) : Int) * (xi * xi) + avgSum r1 r2 (fun x y => Z x y * Z x y) := by
        intro r1 r2 xi Z hZ0
        have hexp : ∀ x y, (xi + Z x y) * (xi + Z x y) = xi * xi + (2 * xi) * Z x y + Z x y * Z x y := by
          intro x y
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (Z x y) xi, Int.mul_assoc 2]; omega
        rw [avgSum_congr r1 r2 _ _ hexp, avgSum_add, avgSum_add, avgSum_const, avgSum_mul_left, hZ0]
        omega
      by_cases ha0 : M.actOf s == 0
      · have ha0' : M.actOf s = 0 := by simpa using ha0
        have hb := M.hBoth s hs ha0'
        cases rx with
        | zero => omega
        | succ rx' =>
          cases ry with
          | zero => omega
          | succ ry' =>
            let idxOf := fun bx by_ =>
              2 * boolIdx (flipBool g (if g % 4 ≥ 2 then by_ else bx)) +
              boolIdx (flipBool g (if g % 4 ≥ 2 then bx else by_))
            let xiOf := fun i =>
              4 * (swapSign (compSym g (M.symOf s i)) * M.HOf (M.nxtOf s i) - swapSign g * M.HOf s) -
              stepBias4 M s g
            have hxi_sum : xiOf 0 + xiOf 1 + xiOf 2 + xiOf 3 = 0 := by
              dsimp only [xiOf, stepBias4]
              simp only [ha0, ↓reduceIte, swapSign_compSym]
              have hsw : swapSign g = 1 ∨ swapSign g = -1 := by unfold swapSign; split <;> omega
              rcases hsw with hsg | hsg <;>
                simp only [hsg, Int.one_mul, Int.neg_mul] <;> omega
            have hxi_sq : ∀ i < 4, xiOf i * xiOf i ≤ stepBound4 M * stepBound4 M := by
              intro i hi
              have h1 := swapSign_abs_bound g (M.hH_bounds s hs)
              have h2 := swapSign_abs_bound (compSym g (M.symOf s i)) (M.hH_bounds (M.nxtOf s i) (hb.1 i hi).1)
              have h3 := stepBias4_bound_both M (g := g) hs ha0'
              apply sq_le_of_abs_le hB_nn <;> (dsimp only [xiOf, stepBound4]; omega)
            have hbranch_res : ∀ bx by_,
                avgSum rx' ry' (fun x y => (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).mart4) =
                  ((2 ^ (rx' + ry') : Nat) : Int) * xiOf (idxOf bx by_) ∧
                avgSum rx' ry' (fun x y => (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).mart4 *
                    (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).mart4) ≤
                  (stepBound4 M * stepBound4 M * ((k + 1 : Nat) : Int)) * ((2 ^ (rx' + ry') : Nat) : Int) := by
              intro bx by_
              have hidx : idxOf bx by_ < 4 := boolIdx_pair_lt_four _ _
              have hrec := ih k (by omega) rx' ry' (M.nxtOf s (idxOf bx by_))
                (compSym g (M.symOf s (idxOf bx by_))) (by omega) (by omega) (hb.1 _ hidx).1
              have hfun : ∀ x y, (exec M s g (k + 2) (consStream bx x) (consStream by_ y)).mart4 =
                  xiOf (idxOf bx by_) + (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).mart4 := by
                intro x y; simp [exec, ha0, consStream, tailStream_cons, idxOf, xiOf]
              refine ⟨?_, ?_⟩
              · rw [avgSum_congr rx' ry' _ _ hfun, avgSum_add, avgSum_const, hrec.1, Int.add_zero]
              · rw [avgSum_congr rx' ry' _ (fun x y => (xiOf (idxOf bx by_) +
                    (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).mart4) *
                    (xiOf (idxOf bx by_) +
                    (exec M (M.nxtOf s (idxOf bx by_)) (compSym g (M.symOf s (idxOf bx by_))) k x y).mart4))
                    (fun x y => by rw [hfun])]
                rw [hvar_split rx' ry' _ _ hrec.1]
                have hsq := Int.mul_le_mul_of_nonneg_left (hxi_sq _ hidx) (Int.natCast_nonneg (2 ^ (rx' + ry')))
                have hrhs : stepBound4 M * stepBound4 M * ((k + 1 : Nat) : Int) * ((2 ^ (rx' + ry') : Nat) : Int) =
                    ((2 ^ (rx' + ry') : Nat) : Int) * (stepBound4 M * stepBound4 M) +
                    stepBound4 M * stepBound4 M * (k : Int) * ((2 ^ (rx' + ry') : Nat) : Int) := by
                  have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
                  rw [hk1, Int.mul_add, Int.mul_one, Int.add_mul]
                  rw [Int.mul_comm ((2 ^ (rx' + ry') : Nat) : Int)]; omega
                rw [hrhs]; omega
            have h00 := hbranch_res false false
            have h01 := hbranch_res false true
            have h10 := hbranch_res true false
            have h11 := hbranch_res true true
            have hsum4 := sum4_sym g xiOf
            dsimp only at hsum4
            refine ⟨?_, ?_⟩
            · rw [avgSum_split_xy rx' ry', h00.1, h01.1, h10.1, h11.1]
              rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hsum4, hxi_sum, Int.mul_zero]
            · rw [avgSum_split_xy rx' ry']
              have hpow : ((2 ^ ((rx' + 1) + (ry' + 1)) : Nat) : Int) = 4 * ((2 ^ (rx' + ry') : Nat) : Int) := by
                have : 2 ^ ((rx' + 1) + (ry' + 1)) = 4 * 2 ^ (rx' + ry') := by
                  have : (rx' + 1) + (ry' + 1) = (rx' + ry') + 2 := by omega
                  rw [this, Nat.pow_add]; omega
                omega
              rw [hpow]
              have hsq_nn : 0 ≤ stepBound4 M * stepBound4 M := Int.mul_nonneg hB_nn hB_nn
              have hle : stepBound4 M * stepBound4 M * ((k + 1 : Nat) : Int) * ((2 ^ (rx' + ry') : Nat) : Int) ≤
                  stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx' + ry') : Nat) : Int) := by
                apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
                apply Int.mul_le_mul_of_nonneg_left (by omega) hsq_nn
              have h4eq : stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * (4 * ((2 ^ (rx' + ry') : Nat) : Int)) =
                  4 * (stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx' + ry') : Nat) : Int)) := by
                rw [Int.mul_comm 4, ← Int.mul_assoc, Int.mul_comm _ 4]
              rw [h4eq]; omega
      · -- Single-bit step (X or Y): splits into 2 outcomes, budget drops k + 2 -> k + 1
        have ha0' : M.actOf s ≠ 0 := by simpa using ha0
        by_cases hbranch : ((M.actOf s == 1) && !(decide (g % 4 ≥ 2))) || ((M.actOf s != 1) && decide (g % 4 ≥ 2))
        · -- Real X step (`delta_real = +1`)
          cases rx with
          | zero => omega
          | succ rx' =>
            let idxOf := fun b => boolIdx (flipBool g b)
            let xiOf := fun i =>
              4 * ((M.Q : Int) + swapSign (compSym g (M.symOf s i)) * M.HOf (M.nxtOf s i) - swapSign g * M.HOf s) -
              stepBias4 M s g
            have hdelta_sign : (M.actOf s = 1 ∧ swapSign g = 1) ∨ (M.actOf s ≠ 1 ∧ swapSign g = -1) := by
              unfold swapSign
              by_cases hsw : g % 4 ≥ 2
              · right; refine ⟨?_, by simp [hsw]⟩; intro h1; simp [h1, hsw] at hbranch
              · left; refine ⟨?_, by simp [hsw]⟩
                by_cases h1 : M.actOf s = 1
                · exact h1
                · have hb1 : (M.actOf s == 1) = false := by simp [h1]
                  simp [hb1, hsw] at hbranch
            have hxi_sum : xiOf 0 + xiOf 1 = 0 := by
              dsimp only [xiOf, stepBias4]
              simp only [ha0, Bool.false_eq_true, ↓reduceIte, swapSign_compSym]
              rcases hdelta_sign with ⟨ha1, hsg⟩ | ⟨ha1, hsg⟩
              · simp only [ha1, beq_self_eq_true, ↓reduceIte, hsg, Int.one_mul, Int.mul_one]; omega
              · have ha1b : (M.actOf s == 1) = false := by simp [ha1]
                simp only [ha1b, Bool.false_eq_true, ↓reduceIte, hsg, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]; omega
            have hnxt_ok : ∀ i < 2, M.nxtOf s i < M.R := by
              rcases hdelta_sign with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact fun i hi => ((M.hX s hs ha1).1 i hi).1
              · exact fun i hi => ((M.hY s hs ha0' ha1).1 i hi).1
            have hxi_sq : ∀ i < 2, xiOf i * xiOf i ≤ stepBound4 M * stepBound4 M := by
              intro i hi
              have h1 := swapSign_abs_bound g (M.hH_bounds s hs)
              have h2 := swapSign_abs_bound (compSym g (M.symOf s i)) (M.hH_bounds (M.nxtOf s i) (hnxt_ok i hi))
              have h3 := stepBias4_bound_xy M (g := g) hs ha0'
              apply sq_le_of_abs_le hB_nn <;> (dsimp only [xiOf, stepBound4]; omega)
            have hbranch_res : ∀ b,
                avgSum rx' ry (fun x y => (exec M s g (k + 2) (consStream b x) y).mart4) =
                  ((2 ^ (rx' + ry) : Nat) : Int) * xiOf (idxOf b) ∧
                avgSum rx' ry (fun x y => (exec M s g (k + 2) (consStream b x) y).mart4 *
                    (exec M s g (k + 2) (consStream b x) y).mart4) ≤
                  (stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int)) * ((2 ^ (rx' + ry) : Nat) : Int) := by
              intro b
              have hidx : idxOf b < 2 := by dsimp only [idxOf]; cases flipBool g b <;> decide
              have hrec := ih (k + 1) (by omega) rx' ry (M.nxtOf s (idxOf b))
                (compSym g (M.symOf s (idxOf b))) (by omega) (by omega) (hnxt_ok _ hidx)
              have hfun : ∀ x y, (exec M s g (k + 2) (consStream b x) y).mart4 =
                  xiOf (idxOf b) + (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4 := by
                intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf, xiOf]
              refine ⟨?_, ?_⟩
              · rw [avgSum_congr rx' ry _ _ hfun, avgSum_add, avgSum_const, hrec.1, Int.add_zero]
              · rw [avgSum_congr rx' ry _ (fun x y => (xiOf (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4) *
                    (xiOf (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4))
                    (fun x y => by rw [hfun])]
                rw [hvar_split rx' ry _ _ hrec.1]
                have hsq := Int.mul_le_mul_of_nonneg_left (hxi_sq _ hidx) (Int.natCast_nonneg (2 ^ (rx' + ry)))
                have hrhs : stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx' + ry) : Nat) : Int) =
                    ((2 ^ (rx' + ry) : Nat) : Int) * (stepBound4 M * stepBound4 M) +
                    stepBound4 M * stepBound4 M * ((k + 1 : Nat) : Int) * ((2 ^ (rx' + ry) : Nat) : Int) := by
                  have hk2 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
                  rw [hk2, Int.mul_add, Int.mul_one, Int.add_mul]
                  rw [Int.mul_comm ((2 ^ (rx' + ry) : Nat) : Int)]; omega
                rw [hrhs]; omega
            have h0 := hbranch_res false
            have h1 := hbranch_res true
            have hsum2 := sum2_flip g xiOf
            refine ⟨?_, ?_⟩
            · rw [avgSum_split_x rx' ry, h0.1, h1.1, ← Int.mul_add, hsum2, hxi_sum, Int.mul_zero]
            · rw [avgSum_split_x rx' ry]
              have hpow : ((2 ^ ((rx' + 1) + ry) : Nat) : Int) = 2 * ((2 ^ (rx' + ry) : Nat) : Int) := by
                have : 2 ^ ((rx' + 1) + ry) = 2 * 2 ^ (rx' + ry) := by
                  have : (rx' + 1) + ry = (rx' + ry) + 1 := by omega
                  rw [this, Nat.pow_succ]; omega
                omega
              rw [hpow]
              have h2eq : stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx' + ry) : Nat) : Int)) =
                  2 * (stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx' + ry) : Nat) : Int)) := by
                rw [Int.mul_comm 2, ← Int.mul_assoc, Int.mul_comm _ 2]
              rw [h2eq]; omega
        · -- Real Y step (`delta_real = -1`)
          cases ry with
          | zero => omega
          | succ ry' =>
            let idxOf := fun b => boolIdx (flipBool g b)
            let xiOf := fun i =>
              4 * (-(M.Q : Int) + swapSign (compSym g (M.symOf s i)) * M.HOf (M.nxtOf s i) - swapSign g * M.HOf s) -
              stepBias4 M s g
            have hdelta_sign : (M.actOf s = 1 ∧ swapSign g = -1) ∨ (M.actOf s ≠ 1 ∧ swapSign g = 1) := by
              unfold swapSign
              by_cases hsw : g % 4 ≥ 2
              · left; refine ⟨?_, by simp [hsw]⟩
                by_cases h1 : M.actOf s = 1
                · exact h1
                · have hb1 : (M.actOf s != 1) = true := by simp [h1]
                  simp [hb1, hsw] at hbranch
              · right; refine ⟨?_, by simp [hsw]⟩; intro h1; simp [h1, hsw] at hbranch
            have hxi_sum : xiOf 0 + xiOf 1 = 0 := by
              dsimp only [xiOf, stepBias4]
              simp only [ha0, Bool.false_eq_true, ↓reduceIte, swapSign_compSym]
              rcases hdelta_sign with ⟨ha1, hsg⟩ | ⟨ha1, hsg⟩
              · simp only [ha1, beq_self_eq_true, ↓reduceIte, hsg, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]; omega
              · have ha1b : (M.actOf s == 1) = false := by simp [ha1]
                simp only [ha1b, Bool.false_eq_true, ↓reduceIte, hsg, Int.one_mul, Int.mul_one]; omega
            have hnxt_ok : ∀ i < 2, M.nxtOf s i < M.R := by
              rcases hdelta_sign with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact fun i hi => ((M.hX s hs ha1).1 i hi).1
              · exact fun i hi => ((M.hY s hs ha0' ha1).1 i hi).1
            have hxi_sq : ∀ i < 2, xiOf i * xiOf i ≤ stepBound4 M * stepBound4 M := by
              intro i hi
              have h1 := swapSign_abs_bound g (M.hH_bounds s hs)
              have h2 := swapSign_abs_bound (compSym g (M.symOf s i)) (M.hH_bounds (M.nxtOf s i) (hnxt_ok i hi))
              have h3 := stepBias4_bound_xy M (g := g) hs ha0'
              apply sq_le_of_abs_le hB_nn <;> (dsimp only [xiOf, stepBound4]; omega)
            have hbranch_res : ∀ b,
                avgSum rx ry' (fun x y => (exec M s g (k + 2) x (consStream b y)).mart4) =
                  ((2 ^ (rx + ry') : Nat) : Int) * xiOf (idxOf b) ∧
                avgSum rx ry' (fun x y => (exec M s g (k + 2) x (consStream b y)).mart4 *
                    (exec M s g (k + 2) x (consStream b y)).mart4) ≤
                  (stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int)) * ((2 ^ (rx + ry') : Nat) : Int) := by
              intro b
              have hidx : idxOf b < 2 := by dsimp only [idxOf]; cases flipBool g b <;> decide
              have hrec := ih (k + 1) (by omega) rx ry' (M.nxtOf s (idxOf b))
                (compSym g (M.symOf s (idxOf b))) (by omega) (by omega) (hnxt_ok _ hidx)
              have hfun : ∀ x y, (exec M s g (k + 2) x (consStream b y)).mart4 =
                  xiOf (idxOf b) + (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4 := by
                intro x y; simp [exec, ha0, hbranch, consStream, tailStream_cons, idxOf, xiOf]
              refine ⟨?_, ?_⟩
              · rw [avgSum_congr rx ry' _ _ hfun, avgSum_add, avgSum_const, hrec.1, Int.add_zero]
              · rw [avgSum_congr rx ry' _ (fun x y => (xiOf (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4) *
                    (xiOf (idxOf b) +
                    (exec M (M.nxtOf s (idxOf b)) (compSym g (M.symOf s (idxOf b))) (k + 1) x y).mart4))
                    (fun x y => by rw [hfun])]
                rw [hvar_split rx ry' _ _ hrec.1]
                have hsq := Int.mul_le_mul_of_nonneg_left (hxi_sq _ hidx) (Int.natCast_nonneg (2 ^ (rx + ry')))
                have hrhs : stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx + ry') : Nat) : Int) =
                    ((2 ^ (rx + ry') : Nat) : Int) * (stepBound4 M * stepBound4 M) +
                    stepBound4 M * stepBound4 M * ((k + 1 : Nat) : Int) * ((2 ^ (rx + ry') : Nat) : Int) := by
                  have hk2 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
                  rw [hk2, Int.mul_add, Int.mul_one, Int.add_mul]
                  rw [Int.mul_comm ((2 ^ (rx + ry') : Nat) : Int)]; omega
                rw [hrhs]; omega
            have h0 := hbranch_res false
            have h1 := hbranch_res true
            have hsum2 := sum2_flip g xiOf
            refine ⟨?_, ?_⟩
            · rw [avgSum_split_y rx ry', h0.1, h1.1, ← Int.mul_add, hsum2, hxi_sum, Int.mul_zero]
            · rw [avgSum_split_y rx ry']
              have hpow : ((2 ^ (rx + (ry' + 1)) : Nat) : Int) = 2 * ((2 ^ (rx + ry') : Nat) : Int) := by
                have : 2 ^ (rx + (ry' + 1)) = 2 * 2 ^ (rx + ry') := by
                  have : rx + (ry' + 1) = (rx + ry') + 1 := by omega
                  rw [this, Nat.pow_succ]; omega
                omega
              rw [hpow]
              have h2eq : stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * (2 * ((2 ^ (rx + ry') : Nat) : Int)) =
                  2 * (stepBound4 M * stepBound4 M * ((k + 2 : Nat) : Int) * ((2 ^ (rx + ry') : Nat) : Int)) := by
                rw [Int.mul_comm 2, ← Int.mul_assoc, Int.mul_comm _ 2]
              rw [h2eq]; omega

/-! ### Theorem 3: Master Unconditional Finite-`n` & Asymptotic `C_91` Upper Bound -/

private theorem int_le_of_sq_le {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hgt : b < a := by omega
    have h1 : 0 < a - b := by omega
    have h2 : 0 < a + b := by omega
    have hprod : 0 < (a - b) * (a + b) := Int.mul_pos h1 h2
    have hexp : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega

/-- Explicit finite-`n` constant error term `errConst M`. -/
def errConst (M : CertAuto) : Nat :=
  Int.toNat (M.V_MAX - M.V_MIN) + Int.toNat (2 * M.H_MAX) + Int.toNat (stepBound4 M)

/-- **Master Finite-`n` Upper Bound Theorem (`C_91`)**:
    For ANY certified automaton `M` and EVERY string length `n >= 1`:
      `M.Q * sumEd n ≤ (M.PV + 2 * M.EPS_H) * n * 4^n + errConst M * (Nat.sqrt (2 * n) + 1) * 4^n`. -/
theorem master_finite_n_bound (M : CertAuto) (n : Nat) :
    M.Q * sumEd n ≤
      (M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n := by
  have hpow4 : 2 ^ (2 * n + 2 * n) = 4 ^ n * 4 ^ n := by
    have h4 : 4 ^ n = 2 ^ (2 * n) := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_mul]
    rw [Nat.pow_add, ← h4]
  have h4pos : (0 : Int) < ((4 ^ n : Nat) : Int) := by
    have : 0 < 4 ^ n := Nat.pow_pos (by omega)
    omega
  have hed_sum : ((4 ^ n : Nat) : Int) * (sumEd n : Int) ≤
      avgSum (2 * n) (2 * n) (fun x y => (exec M 0 0 (2 * n) x y).cost) +
      avgSum (2 * n) (2 * n) (fun x y =>
        (Int.natAbs (((exec M 0 0 (2 * n) x y).di : Int) - ((exec M 0 0 (2 * n) x y).dj : Int)) : Int)) := by
    rw [← sumEd_lift_2n n]
    change avgSum (2 * n) (2 * n) (fun x y => (ed x y n n : Int)) ≤ _
    rw [← avgSum_add]
    exact avgSum_le (2 * n) (2 * n) _ _ (fun x y => ed_le_exec_2n M x y n)
  have hbell := bellman_telescope M (2 * n) (2 * n) (2 * n) 0 0 (Nat.le_refl _) (Nat.le_refl _) M.hR
  have hV_diff : -((M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int)) ≤
      avgSum (2 * n) (2 * n) (fun x y => M.VOf (exec M 0 0 (2 * n) x y).endS - M.VOf 0) := by
    have hpt : ∀ x y, -(M.V_MAX - M.V_MIN) ≤ M.VOf (exec M 0 0 (2 * n) x y).endS - M.VOf 0 := by
      intro x y
      have hinv := exec_invariants M (2 * n) 0 0 x y M.hR
      have h1 := M.hV_bounds _ hinv.1
      have h2 := M.hV_bounds 0 M.hR
      omega
    have hle := avgSum_le (2 * n) (2 * n) (fun _ _ => -(M.V_MAX - M.V_MIN)) _ hpt
    rw [avgSum_const] at hle
    have hcomm : ((2 ^ (2 * n + 2 * n) : Nat) : Int) * -(M.V_MAX - M.V_MIN) =
        -((M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int)) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega
  have hcost_bound :
      (M.Q : Int) * avgSum (2 * n) (2 * n) (fun x y => (exec M 0 0 (2 * n) x y).cost) ≤
      (M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
      (M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
    have h2n : ((2 * n : Nat) : Int) = 2 * (n : Int) := by omega
    rw [h2n, Int.mul_assoc 2 (M.Q : Int)] at hbell
    have hmul2 : (M.PV : Int) * (2 * (n : Int)) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) =
        2 * ((M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int)) := by
      ac_rfl
    omega
  have hmart := (mart4_mean_and_var M (2 * n) (2 * n) (2 * n) 0 0 (Nat.le_refl _) (Nat.le_refl _) M.hR).2
  have hcs := avgSum_cauchy_schwarz (2 * n) (2 * n)
    (fun x y => (Int.natAbs (exec M 0 0 (2 * n) x y).mart4 : Int))
  have hsq_eq : avgSum (2 * n) (2 * n) (fun x y =>
        (Int.natAbs (exec M 0 0 (2 * n) x y).mart4 : Int) *
        (Int.natAbs (exec M 0 0 (2 * n) x y).mart4 : Int)) =
      avgSum (2 * n) (2 * n) (fun x y =>
        (exec M 0 0 (2 * n) x y).mart4 * (exec M 0 0 (2 * n) x y).mart4) := by
    apply avgSum_congr; intro x y
    have : ∀ z : Int, (Int.natAbs z : Int) * (Int.natAbs z : Int) = z * z := by
      intro z; cases z with
      | ofNat k => simp
      | negSucc k =>
        have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [hneg]; simp [Int.neg_mul, Int.mul_neg]
    exact this _
  rw [hsq_eq] at hcs
  have hsqrt_ge : 2 * n ≤ (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) :=
    Nat.le_of_lt (Nat.lt_succ_sqrt (2 * n))
  have hB_nn : 0 ≤ stepBound4 M := by unfold stepBound4; have := M.hH_MAX; omega
  have hmart_abs :
      avgSum (2 * n) (2 * n) (fun x y => (Int.natAbs (exec M 0 0 (2 * n) x y).mart4 : Int)) ≤
      stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
    let S := ((Nat.sqrt (2 * n) + 1 : Nat) : Int)
    let P := ((2 ^ (2 * n + 2 * n) : Nat) : Int)
    have hP_nn : 0 ≤ P := Int.natCast_nonneg _
    have hS_nn : 0 ≤ S := Int.natCast_nonneg _
    have hrhs_nn : 0 ≤ stepBound4 M * S * P := Int.mul_nonneg (Int.mul_nonneg hB_nn hS_nn) hP_nn
    apply int_le_of_sq_le hrhs_nn
    have h1 : P * avgSum (2 * n) (2 * n) (fun x y =>
        (exec M 0 0 (2 * n) x y).mart4 * (exec M 0 0 (2 * n) x y).mart4) ≤
        P * (stepBound4 M * stepBound4 M * ((2 * n : Nat) : Int) * P) :=
      Int.mul_le_mul_of_nonneg_left hmart hP_nn
    have h2 : P * (stepBound4 M * stepBound4 M * ((2 * n : Nat) : Int) * P) ≤
        (stepBound4 M * S * P) * (stepBound4 M * S * P) := by
      have heq1 : P * (stepBound4 M * stepBound4 M * ((2 * n : Nat) : Int) * P) =
          ((2 * n : Nat) : Int) * ((stepBound4 M * P) * (stepBound4 M * P)) := by
        ac_rfl
      have heq2 : (stepBound4 M * S * P) * (stepBound4 M * S * P) =
          (S * S) * ((stepBound4 M * P) * (stepBound4 M * P)) := by
        ac_rfl
      rw [heq1, heq2]
      have hsq_nn : 0 ≤ (stepBound4 M * P) * (stepBound4 M * P) :=
        Int.mul_nonneg (Int.mul_nonneg hB_nn hP_nn) (Int.mul_nonneg hB_nn hP_nn)
      have h2n_le : ((2 * n : Nat) : Int) ≤ S * S := by
        dsimp only [S]; omega
      exact Int.mul_le_mul_of_nonneg_right h2n_le hsq_nn
    exact Int.le_trans hcs (Int.le_trans h1 h2)
  have hdrift_pt : ∀ x y,
      4 * (M.Q : Int) * (Int.natAbs (((exec M 0 0 (2 * n) x y).di : Int) - ((exec M 0 0 (2 * n) x y).dj : Int)) : Int) ≤
      8 * M.H_MAX + 8 * (M.EPS_H : Int) * (n : Int) + (Int.natAbs (exec M 0 0 (2 * n) x y).mart4 : Int) := by
    intro x y
    have hinv := exec_invariants M (2 * n) 0 0 x y M.hR
    have hH1 := M.hH_bounds _ hinv.1
    have hH0 := M.hH_bounds 0 M.hR
    have hdeq := hinv.2.2.1
    have hblo := hinv.2.2.2.1
    have hbhi := hinv.2.2.2.2
    have hsw1 : -M.H_MAX ≤ swapSign (exec M 0 0 (2 * n) x y).endG * M.HOf (exec M 0 0 (2 * n) x y).endS ∧
        swapSign (exec M 0 0 (2 * n) x y).endG * M.HOf (exec M 0 0 (2 * n) x y).endS ≤ M.H_MAX :=
      swapSign_abs_bound _ hH1
    have hsw0 : swapSign 0 * M.HOf 0 = M.HOf 0 := by simp [swapSign]
    rw [hsw0] at hdeq
    let d := ((exec M 0 0 (2 * n) x y).di : Int) - ((exec M 0 0 (2 * n) x y).dj : Int)
    have hmul_abs : 4 * (M.Q : Int) * (Int.natAbs d : Int) = (Int.natAbs (4 * (M.Q : Int) * d) : Int) := by
      by_cases hd : 0 ≤ d
      · have hpos : 0 ≤ 4 * (M.Q : Int) * d := Int.mul_nonneg (by have := M.hQ; omega) hd
        have h1 : (Int.natAbs d : Int) = d := by omega
        have h2 : (Int.natAbs (4 * (M.Q : Int) * d) : Int) = 4 * (M.Q : Int) * d := by omega
        rw [h1, h2]
      · have hneg : 4 * (M.Q : Int) * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by have := M.hQ; omega) (by omega)
        have h1 : (Int.natAbs d : Int) = -d := by omega
        have h2 : (Int.natAbs (4 * (M.Q : Int) * d) : Int) = -(4 * (M.Q : Int) * d) := by omega
        rw [h1, h2, Int.mul_neg]
    rw [hmul_abs]
    have h4q : 4 * (M.Q : Int) * d = (exec M 0 0 (2 * n) x y).bias4 + (exec M 0 0 (2 * n) x y).mart4 +
        4 * (M.HOf 0 - swapSign (exec M 0 0 (2 * n) x y).endG * M.HOf (exec M 0 0 (2 * n) x y).endS) := by
      have hdeq' : 4 * ((M.Q : Int) * d + swapSign (exec M 0 0 (2 * n) x y).endG * M.HOf (exec M 0 0 (2 * n) x y).endS - M.HOf 0) =
          (exec M 0 0 (2 * n) x y).bias4 + (exec M 0 0 (2 * n) x y).mart4 := hdeq
      rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc] at hdeq'
      omega
    have h2n_eq : 4 * (M.EPS_H : Int) * ((2 * n : Nat) : Int) = 8 * (M.EPS_H : Int) * (n : Int) := by
      have hcast : ((2 * n : Nat) : Int) = 2 * (n : Int) := by omega
      have h42 : (4 : Int) * 2 = 8 := rfl
      rw [hcast, ← h42]
      ac_rfl
    omega
  have hdrift_sum := avgSum_le (2 * n) (2 * n) _ _ hdrift_pt
  rw [avgSum_mul_left, avgSum_add, avgSum_add, avgSum_const, avgSum_const] at hdrift_sum
  have h4Q_ed : 4 * (M.Q : Int) * (((4 ^ n : Nat) : Int) * (sumEd n : Int)) ≤
      4 * ((M.PV + 2 * M.EPS_H : Nat) : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
      (4 * (M.V_MAX - M.V_MIN) + 8 * M.H_MAX + stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) *
        ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
    have hmul_ed := Int.mul_le_mul_of_nonneg_left hed_sum (by have := M.hQ; omega : (0 : Int) ≤ 4 * (M.Q : Int))
    rw [Int.mul_add] at hmul_ed
    have h4cost : 4 * (M.Q : Int) * avgSum (2 * n) (2 * n) (fun x y => (exec M 0 0 (2 * n) x y).cost) ≤
        4 * (M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
        4 * (M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
      have : 4 * (M.Q : Int) * avgSum (2 * n) (2 * n) (fun x y => (exec M 0 0 (2 * n) x y).cost) =
          4 * ((M.Q : Int) * avgSum (2 * n) (2 * n) (fun x y => (exec M 0 0 (2 * n) x y).cost)) := by
        ac_rfl
      have r1 : 4 * (M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) =
          4 * ((M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int)) := by
        ac_rfl
      have r2 : 4 * (M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) =
          4 * ((M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int)) := by
        ac_rfl
      omega
    have hdist_rhs :
        4 * ((M.PV + 2 * M.EPS_H : Nat) : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) =
        4 * (M.PV : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
        ((2 ^ (2 * n + 2 * n) : Nat) : Int) * (8 * (M.EPS_H : Int) * (n : Int)) := by
      have hcast : ((M.PV + 2 * M.EPS_H : Nat) : Int) = (M.PV : Int) + 2 * (M.EPS_H : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul, Int.add_mul]
      congr 1
      have h42 : (4 : Int) * 2 = 8 := rfl
      rw [← h42]
      ac_rfl
    have hdist_err :
        (4 * (M.V_MAX - M.V_MIN) + 8 * M.H_MAX + stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) *
          ((2 ^ (2 * n + 2 * n) : Nat) : Int) =
        4 * (M.V_MAX - M.V_MIN) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
        ((2 ^ (2 * n + 2 * n) : Nat) : Int) * (8 * M.H_MAX) +
        stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_comm ((2 ^ (2 * n + 2 * n) : Nat) : Int) (8 * M.H_MAX)]
    rw [hdist_rhs, hdist_err]
    omega
  have herr_le :
      4 * (M.V_MAX - M.V_MIN) + 8 * M.H_MAX + stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) ≤
      4 * ((errConst M : Int) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) := by
    have hS : (1 : Int) ≤ ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := by omega
    have hV_nn : 0 ≤ M.V_MAX - M.V_MIN := by have := M.hV_range; omega
    have hH_nn : 0 ≤ M.H_MAX := M.hH_MAX
    have hec : (errConst M : Int) = (M.V_MAX - M.V_MIN) + 2 * M.H_MAX + stepBound4 M := by
      unfold errConst; omega
    rw [hec]
    have hmul : 4 * (((M.V_MAX - M.V_MIN) + 2 * M.H_MAX + stepBound4 M) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) =
        4 * (M.V_MAX - M.V_MIN) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) +
        8 * M.H_MAX * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) +
        4 * (stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : 4 * ((M.V_MAX - M.V_MIN) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) =
          4 * (M.V_MAX - M.V_MIN) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := by ac_rfl
      have e2 : 4 * (2 * M.H_MAX * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) =
          8 * M.H_MAX * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := by
        have h42 : (4 : Int) * 2 = 8 := rfl
        rw [← h42]; ac_rfl
      rw [e1, e2]
    rw [hmul]
    have a1 : 4 * (M.V_MAX - M.V_MIN) ≤ 4 * (M.V_MAX - M.V_MIN) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ 4 * (M.V_MAX - M.V_MIN))
      simpa using this
    have a2 : 8 * M.H_MAX ≤ 8 * M.H_MAX * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ 8 * M.H_MAX)
      simpa using this
    have a3 : 0 ≤ stepBound4 M * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) := Int.mul_nonneg hB_nn (by omega)
    omega
  have hfinal_4 :
      4 * ((4 ^ n : Nat) : Int) * ((M.Q * sumEd n : Nat) : Int) ≤
      4 * ((4 ^ n : Nat) : Int) *
        (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int) := by
    have h2pow : ((2 ^ (2 * n + 2 * n) : Nat) : Int) = ((4 ^ n : Nat) : Int) * ((4 ^ n : Nat) : Int) := by
      rw [hpow4, Int.natCast_mul]
    have hL : 4 * ((4 ^ n : Nat) : Int) * ((M.Q * sumEd n : Nat) : Int) =
        4 * (M.Q : Int) * (((4 ^ n : Nat) : Int) * (sumEd n : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have hR : 4 * ((4 ^ n : Nat) : Int) *
        (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int) =
        4 * ((M.PV + 2 * M.EPS_H : Nat) : Int) * (n : Int) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) +
        4 * ((errConst M : Int) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int)) * ((2 ^ (2 * n + 2 * n) : Nat) : Int) := by
      rw [h2pow]
      have hc : (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int) =
          ((M.PV + 2 * M.EPS_H : Nat) : Int) * (n : Int) * ((4 ^ n : Nat) : Int) +
          (errConst M : Int) * ((Nat.sqrt (2 * n) + 1 : Nat) : Int) * ((4 ^ n : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      rw [hc, Int.mul_add]
      congr 1 <;> ac_rfl
    rw [hL, hR]
    have hmul_err := Int.mul_le_mul_of_nonneg_right herr_le (Int.natCast_nonneg (2 ^ (2 * n + 2 * n)))
    omega
  have hpos4 : (0 : Int) < 4 * ((4 ^ n : Nat) : Int) := by omega
  have hle_int : ((M.Q * sumEd n : Nat) : Int) ≤
      (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int) := by
    by_cases hle : ((M.Q * sumEd n : Nat) : Int) ≤
        (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int)
    · exact hle
    · exfalso
      have hgt : (((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n : Nat) : Int) <
          ((M.Q * sumEd n : Nat) : Int) := by omega
      have := Int.mul_lt_mul_of_pos_left hgt hpos4
      omega
  exact Int.ofNat_le.mp hle_int

/-- **Strict Asymptotic Upper Bound**:
    For ANY strict rational target `p / q > (M.PV + 2 * M.EPS_H) / M.Q`, there exists an explicit
    threshold `N0` such that for ALL `n >= N0`, `q * sumEd n < p * n * 4^n`
    (which by subadditivity `C_91 ≤ e_n / n` immediately yields `C_91 < p / q`). -/
theorem strict_asymptotic_bound (M : CertAuto) (p q : Nat)
    (hstrict : (M.PV + 2 * M.EPS_H) * q < p * M.Q) :
    ∃ N0 : Nat, 0 < N0 ∧ ∀ n, N0 ≤ n → q * sumEd n < p * n * 4 ^ n := by
  let gap := p * M.Q - (M.PV + 2 * M.EPS_H) * q
  have hgap : 0 < gap := by omega
  let K := q * errConst M + 1
  let N0 := 8 * (K * K) + 4
  refine ⟨N0, by omega, ?_⟩
  intro n hn
  have hfin := master_finite_n_bound M n
  have hqfin : q * (M.Q * sumEd n) ≤
      q * ((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n) :=
    Nat.mul_le_mul_left q hfin
  have hsqrt_bound : K * (Nat.sqrt (2 * n) + 1) < n := by
    have hs2 : (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) ≤ 5 * n := by
      have hsq := Nat.sqrt_le (2 * n)
      have h2s : 2 * Nat.sqrt (2 * n) ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) + 1 := by
        cases h : Nat.sqrt (2 * n) with
        | zero => omega
        | succ m =>
          have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
      have hexp : (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) =
          Nat.sqrt (2 * n) * Nat.sqrt (2 * n) + 2 * Nat.sqrt (2 * n) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hsq_lt : (K * (Nat.sqrt (2 * n) + 1)) * (K * (Nat.sqrt (2 * n) + 1)) < n * n := by
      have hre : (K * (Nat.sqrt (2 * n) + 1)) * (K * (Nat.sqrt (2 * n) + 1)) =
          (K * K) * ((Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1)) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (Nat.sqrt (2 * n) + 1) K, Nat.mul_comm (Nat.sqrt (2 * n) + 1) K,
            Nat.mul_assoc K, ← Nat.mul_assoc]
      rw [hre]
      calc (K * K) * ((Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1))
          ≤ (K * K) * (5 * n) := Nat.mul_le_mul_left (K * K) hs2
        _ = (5 * (K * K)) * n := by ac_rfl
        _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    by_cases hlt : K * (Nat.sqrt (2 * n) + 1) < n
    · exact hlt
    · exfalso
      have hle : n ≤ K * (Nat.sqrt (2 * n) + 1) := by omega
      have hle2 := Nat.mul_le_mul hle hle
      omega
  have herr_lt : q * errConst M * (Nat.sqrt (2 * n) + 1) < gap * n := by
    have h1 : q * errConst M * (Nat.sqrt (2 * n) + 1) ≤ K * (Nat.sqrt (2 * n) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : n ≤ gap * n := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ ≤ gap * n := Nat.mul_le_mul_right n (by omega)
    omega
  have h4pos : 0 < 4 ^ n := Nat.pow_pos (by omega)
  have hmul_strict :
      M.Q * (q * sumEd n) < M.Q * (p * n * 4 ^ n) := by
    have hL : M.Q * (q * sumEd n) = q * (M.Q * sumEd n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M.Q q, Nat.mul_assoc]
    rw [hL]
    have hdist :
        q * ((M.PV + 2 * M.EPS_H) * n * 4 ^ n + errConst M * (Nat.sqrt (2 * n) + 1) * 4 ^ n) =
        ((M.PV + 2 * M.EPS_H) * q * n + q * errConst M * (Nat.sqrt (2 * n) + 1)) * 4 ^ n := by
      rw [Nat.mul_add, Nat.add_mul _ _ (4 ^ n)]
      congr 1 <;> ac_rfl
    have hR : M.Q * (p * n * 4 ^ n) = (p * M.Q * n) * 4 ^ n := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm M.Q p]
    rw [hdist] at hqfin
    rw [hR]
    have hcoef_lt : (M.PV + 2 * M.EPS_H) * q * n + q * errConst M * (Nat.sqrt (2 * n) + 1) < p * M.Q * n := by
      have hgap_eq : (M.PV + 2 * M.EPS_H) * q * n + gap * n = p * M.Q * n := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    exact Nat.lt_of_le_of_lt hqfin (Nat.mul_lt_mul_of_pos_right hcoef_lt h4pos)
  exact Nat.lt_of_mul_lt_mul_left hmul_strict

end C91a
