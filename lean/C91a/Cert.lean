/-
  C91a/Cert.lean: Assembly of all 15 verified certificate shards (60854 states)
  into `c91aAuto : CertAuto`, certifying the C_91 upper bound
  30833172 / 100000000 < 308332 / 1000000 < 315514 / 1000000 ([R2024]).
-/

import C91a.Checker
import C91a.Check00
import C91a.Check01
import C91a.Check02
import C91a.Check03
import C91a.Check04
import C91a.Check05
import C91a.Check06
import C91a.Check07
import C91a.Check08
import C91a.Check09
import C91a.Check10
import C91a.Check11
import C91a.Check12
import C91a.Check13
import C91a.Check14

namespace C91a

theorem all_checkIdx_ok (i : Nat) (hi : i < CERT_R) : checkIdx i (rowAt i) = true := by
  have hq : i / 4096 < 15 := by unfold CERT_R at hi; omega
  have hdm := Nat.div_add_mod i 4096
  have hmod : i % 4096 < 4096 := Nat.mod_lt i (by omega)
  match hblk : i / 4096 with
  | 0 => exact Check00.block_ok i (by omega) (by omega)
  | 1 => exact Check01.block_ok i (by omega) (by omega)
  | 2 => exact Check02.block_ok i (by omega) (by omega)
  | 3 => exact Check03.block_ok i (by omega) (by omega)
  | 4 => exact Check04.block_ok i (by omega) (by omega)
  | 5 => exact Check05.block_ok i (by omega) (by omega)
  | 6 => exact Check06.block_ok i (by omega) (by omega)
  | 7 => exact Check07.block_ok i (by omega) (by omega)
  | 8 => exact Check08.block_ok i (by omega) (by omega)
  | 9 => exact Check09.block_ok i (by omega) (by omega)
  | 10 => exact Check10.block_ok i (by omega) (by omega)
  | 11 => exact Check11.block_ok i (by omega) (by omega)
  | 12 => exact Check12.block_ok i (by omega) (by omega)
  | 13 => exact Check13.block_ok i (by omega) (by omega)
  | 14 => exact Check14.block_ok i (by omega) (by omega)
  | b + 15 => omega

theorem all_rows_ok (i : Nat) (hi : i < CERT_R) : checkRow (rowAt i) = true := by
  have h := all_checkIdx_ok i hi
  unfold checkIdx at h
  have hlt : Nat.ble CERT_R i = false := by
    cases hb : Nat.ble CERT_R i with
    | false => rfl
    | true => have := Nat.ble_eq.mp hb; omega
  simpa [hlt] using h

/-- Concrete certified `CertAuto` instance backed by all verified states. -/
def c91aAuto : CertAuto := mkCertAuto all_rows_ok

/-- **Certified Finite-`n` Upper Bound (`C_91`)**:
    Explicit, unconditional finite-`n` inequality for EVERY `n : Nat`. -/
theorem c91a_finite_n_record (n : Nat) :
    CERT_Q * sumEd n ≤
      CERT_TOTAL_NUM * n * 4 ^ n + errConst c91aAuto * (Nat.sqrt (2 * n) + 1) * 4 ^ n := by
  exact master_finite_n_bound c91aAuto n

/-- **Certified Asymptotic Upper Bound on `C_91`**:
    There exists an explicit `N0 > 0` such that for ALL `n ≥ N0`,
      `1000000 * sumEd n < 308332 * n * 4^n`,
    proving `e_n / n < 308332/1000000 = 0.308332` (hence `C_91 < 0.308332`). -/
theorem c91a_strict_upper_bound :
    ∃ N0 : Nat, 0 < N0 ∧ ∀ n, N0 ≤ n → CERT_TARGET_Q * sumEd n < CERT_TARGET_P * n * 4 ^ n := by
  exact strict_asymptotic_bound c91aAuto CERT_TARGET_P CERT_TARGET_Q (by decide)

/-- **Strict Margin Over Prior Upper Bound `[R2024]` (`0.315514`)** (zero-axiom arithmetic). -/
theorem beats_r2024_record :
    CERT_TOTAL_NUM * CERT_R2024_Q < CERT_R2024_P * CERT_Q ∧
    CERT_TARGET_P * CERT_R2024_Q < CERT_R2024_P * CERT_TARGET_Q := by
  decide

end C91a
