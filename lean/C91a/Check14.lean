/- C91a/Check14.lean: Pure kernel `Eq.refl true` certificate shard 14 (indices 57344..61439). -/

import C91a.Checker

namespace C91a.Check14

private theorem q_0_0 : checkQuad64 checkIdx Data14.l_0_0 Data14.l_0_1 Data14.l_0_2 Data14.l_0_3 57344 = true := Eq.refl true
private theorem q_0_1 : checkQuad64 checkIdx Data14.l_0_4 Data14.l_0_5 Data14.l_0_6 Data14.l_0_7 57408 = true := Eq.refl true
private theorem q_0_2 : checkQuad64 checkIdx Data14.l_0_8 Data14.l_0_9 Data14.l_0_10 Data14.l_0_11 57472 = true := Eq.refl true
private theorem q_0_3 : checkQuad64 checkIdx Data14.l_0_12 Data14.l_0_13 Data14.l_0_14 Data14.l_0_15 57536 = true := Eq.refl true
theorem sub_0_ok (i : Nat) (hlo : 57344 ≤ i) (hhi : i < 57600) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 0 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_0_0 Data14.l_0_1 Data14.l_0_2 Data14.l_0_3 Data14.l_0_4 Data14.l_0_5 Data14.l_0_6 Data14.l_0_7 Data14.l_0_8 Data14.l_0_9 Data14.l_0_10 Data14.l_0_11 Data14.l_0_12 Data14.l_0_13 Data14.l_0_14 Data14.l_0_15 57344 q_0_0 q_0_1 q_0_2 q_0_3) i hlo hhi

private theorem q_1_0 : checkQuad64 checkIdx Data14.l_1_0 Data14.l_1_1 Data14.l_1_2 Data14.l_1_3 57600 = true := Eq.refl true
private theorem q_1_1 : checkQuad64 checkIdx Data14.l_1_4 Data14.l_1_5 Data14.l_1_6 Data14.l_1_7 57664 = true := Eq.refl true
private theorem q_1_2 : checkQuad64 checkIdx Data14.l_1_8 Data14.l_1_9 Data14.l_1_10 Data14.l_1_11 57728 = true := Eq.refl true
private theorem q_1_3 : checkQuad64 checkIdx Data14.l_1_12 Data14.l_1_13 Data14.l_1_14 Data14.l_1_15 57792 = true := Eq.refl true
theorem sub_1_ok (i : Nat) (hlo : 57600 ≤ i) (hhi : i < 57856) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 1 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_1_0 Data14.l_1_1 Data14.l_1_2 Data14.l_1_3 Data14.l_1_4 Data14.l_1_5 Data14.l_1_6 Data14.l_1_7 Data14.l_1_8 Data14.l_1_9 Data14.l_1_10 Data14.l_1_11 Data14.l_1_12 Data14.l_1_13 Data14.l_1_14 Data14.l_1_15 57600 q_1_0 q_1_1 q_1_2 q_1_3) i hlo hhi

private theorem q_2_0 : checkQuad64 checkIdx Data14.l_2_0 Data14.l_2_1 Data14.l_2_2 Data14.l_2_3 57856 = true := Eq.refl true
private theorem q_2_1 : checkQuad64 checkIdx Data14.l_2_4 Data14.l_2_5 Data14.l_2_6 Data14.l_2_7 57920 = true := Eq.refl true
private theorem q_2_2 : checkQuad64 checkIdx Data14.l_2_8 Data14.l_2_9 Data14.l_2_10 Data14.l_2_11 57984 = true := Eq.refl true
private theorem q_2_3 : checkQuad64 checkIdx Data14.l_2_12 Data14.l_2_13 Data14.l_2_14 Data14.l_2_15 58048 = true := Eq.refl true
theorem sub_2_ok (i : Nat) (hlo : 57856 ≤ i) (hhi : i < 58112) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 2 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_2_0 Data14.l_2_1 Data14.l_2_2 Data14.l_2_3 Data14.l_2_4 Data14.l_2_5 Data14.l_2_6 Data14.l_2_7 Data14.l_2_8 Data14.l_2_9 Data14.l_2_10 Data14.l_2_11 Data14.l_2_12 Data14.l_2_13 Data14.l_2_14 Data14.l_2_15 57856 q_2_0 q_2_1 q_2_2 q_2_3) i hlo hhi

private theorem q_3_0 : checkQuad64 checkIdx Data14.l_3_0 Data14.l_3_1 Data14.l_3_2 Data14.l_3_3 58112 = true := Eq.refl true
private theorem q_3_1 : checkQuad64 checkIdx Data14.l_3_4 Data14.l_3_5 Data14.l_3_6 Data14.l_3_7 58176 = true := Eq.refl true
private theorem q_3_2 : checkQuad64 checkIdx Data14.l_3_8 Data14.l_3_9 Data14.l_3_10 Data14.l_3_11 58240 = true := Eq.refl true
private theorem q_3_3 : checkQuad64 checkIdx Data14.l_3_12 Data14.l_3_13 Data14.l_3_14 Data14.l_3_15 58304 = true := Eq.refl true
theorem sub_3_ok (i : Nat) (hlo : 58112 ≤ i) (hhi : i < 58368) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 3 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_3_0 Data14.l_3_1 Data14.l_3_2 Data14.l_3_3 Data14.l_3_4 Data14.l_3_5 Data14.l_3_6 Data14.l_3_7 Data14.l_3_8 Data14.l_3_9 Data14.l_3_10 Data14.l_3_11 Data14.l_3_12 Data14.l_3_13 Data14.l_3_14 Data14.l_3_15 58112 q_3_0 q_3_1 q_3_2 q_3_3) i hlo hhi

private theorem q_4_0 : checkQuad64 checkIdx Data14.l_4_0 Data14.l_4_1 Data14.l_4_2 Data14.l_4_3 58368 = true := Eq.refl true
private theorem q_4_1 : checkQuad64 checkIdx Data14.l_4_4 Data14.l_4_5 Data14.l_4_6 Data14.l_4_7 58432 = true := Eq.refl true
private theorem q_4_2 : checkQuad64 checkIdx Data14.l_4_8 Data14.l_4_9 Data14.l_4_10 Data14.l_4_11 58496 = true := Eq.refl true
private theorem q_4_3 : checkQuad64 checkIdx Data14.l_4_12 Data14.l_4_13 Data14.l_4_14 Data14.l_4_15 58560 = true := Eq.refl true
theorem sub_4_ok (i : Nat) (hlo : 58368 ≤ i) (hhi : i < 58624) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 4 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_4_0 Data14.l_4_1 Data14.l_4_2 Data14.l_4_3 Data14.l_4_4 Data14.l_4_5 Data14.l_4_6 Data14.l_4_7 Data14.l_4_8 Data14.l_4_9 Data14.l_4_10 Data14.l_4_11 Data14.l_4_12 Data14.l_4_13 Data14.l_4_14 Data14.l_4_15 58368 q_4_0 q_4_1 q_4_2 q_4_3) i hlo hhi

private theorem q_5_0 : checkQuad64 checkIdx Data14.l_5_0 Data14.l_5_1 Data14.l_5_2 Data14.l_5_3 58624 = true := Eq.refl true
private theorem q_5_1 : checkQuad64 checkIdx Data14.l_5_4 Data14.l_5_5 Data14.l_5_6 Data14.l_5_7 58688 = true := Eq.refl true
private theorem q_5_2 : checkQuad64 checkIdx Data14.l_5_8 Data14.l_5_9 Data14.l_5_10 Data14.l_5_11 58752 = true := Eq.refl true
private theorem q_5_3 : checkQuad64 checkIdx Data14.l_5_12 Data14.l_5_13 Data14.l_5_14 Data14.l_5_15 58816 = true := Eq.refl true
theorem sub_5_ok (i : Nat) (hlo : 58624 ≤ i) (hhi : i < 58880) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 5 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_5_0 Data14.l_5_1 Data14.l_5_2 Data14.l_5_3 Data14.l_5_4 Data14.l_5_5 Data14.l_5_6 Data14.l_5_7 Data14.l_5_8 Data14.l_5_9 Data14.l_5_10 Data14.l_5_11 Data14.l_5_12 Data14.l_5_13 Data14.l_5_14 Data14.l_5_15 58624 q_5_0 q_5_1 q_5_2 q_5_3) i hlo hhi

private theorem q_6_0 : checkQuad64 checkIdx Data14.l_6_0 Data14.l_6_1 Data14.l_6_2 Data14.l_6_3 58880 = true := Eq.refl true
private theorem q_6_1 : checkQuad64 checkIdx Data14.l_6_4 Data14.l_6_5 Data14.l_6_6 Data14.l_6_7 58944 = true := Eq.refl true
private theorem q_6_2 : checkQuad64 checkIdx Data14.l_6_8 Data14.l_6_9 Data14.l_6_10 Data14.l_6_11 59008 = true := Eq.refl true
private theorem q_6_3 : checkQuad64 checkIdx Data14.l_6_12 Data14.l_6_13 Data14.l_6_14 Data14.l_6_15 59072 = true := Eq.refl true
theorem sub_6_ok (i : Nat) (hlo : 58880 ≤ i) (hhi : i < 59136) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 6 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_6_0 Data14.l_6_1 Data14.l_6_2 Data14.l_6_3 Data14.l_6_4 Data14.l_6_5 Data14.l_6_6 Data14.l_6_7 Data14.l_6_8 Data14.l_6_9 Data14.l_6_10 Data14.l_6_11 Data14.l_6_12 Data14.l_6_13 Data14.l_6_14 Data14.l_6_15 58880 q_6_0 q_6_1 q_6_2 q_6_3) i hlo hhi

private theorem q_7_0 : checkQuad64 checkIdx Data14.l_7_0 Data14.l_7_1 Data14.l_7_2 Data14.l_7_3 59136 = true := Eq.refl true
private theorem q_7_1 : checkQuad64 checkIdx Data14.l_7_4 Data14.l_7_5 Data14.l_7_6 Data14.l_7_7 59200 = true := Eq.refl true
private theorem q_7_2 : checkQuad64 checkIdx Data14.l_7_8 Data14.l_7_9 Data14.l_7_10 Data14.l_7_11 59264 = true := Eq.refl true
private theorem q_7_3 : checkQuad64 checkIdx Data14.l_7_12 Data14.l_7_13 Data14.l_7_14 Data14.l_7_15 59328 = true := Eq.refl true
theorem sub_7_ok (i : Nat) (hlo : 59136 ≤ i) (hhi : i < 59392) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 7 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_7_0 Data14.l_7_1 Data14.l_7_2 Data14.l_7_3 Data14.l_7_4 Data14.l_7_5 Data14.l_7_6 Data14.l_7_7 Data14.l_7_8 Data14.l_7_9 Data14.l_7_10 Data14.l_7_11 Data14.l_7_12 Data14.l_7_13 Data14.l_7_14 Data14.l_7_15 59136 q_7_0 q_7_1 q_7_2 q_7_3) i hlo hhi

private theorem q_8_0 : checkQuad64 checkIdx Data14.l_8_0 Data14.l_8_1 Data14.l_8_2 Data14.l_8_3 59392 = true := Eq.refl true
private theorem q_8_1 : checkQuad64 checkIdx Data14.l_8_4 Data14.l_8_5 Data14.l_8_6 Data14.l_8_7 59456 = true := Eq.refl true
private theorem q_8_2 : checkQuad64 checkIdx Data14.l_8_8 Data14.l_8_9 Data14.l_8_10 Data14.l_8_11 59520 = true := Eq.refl true
private theorem q_8_3 : checkQuad64 checkIdx Data14.l_8_12 Data14.l_8_13 Data14.l_8_14 Data14.l_8_15 59584 = true := Eq.refl true
theorem sub_8_ok (i : Nat) (hlo : 59392 ≤ i) (hhi : i < 59648) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 8 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_8_0 Data14.l_8_1 Data14.l_8_2 Data14.l_8_3 Data14.l_8_4 Data14.l_8_5 Data14.l_8_6 Data14.l_8_7 Data14.l_8_8 Data14.l_8_9 Data14.l_8_10 Data14.l_8_11 Data14.l_8_12 Data14.l_8_13 Data14.l_8_14 Data14.l_8_15 59392 q_8_0 q_8_1 q_8_2 q_8_3) i hlo hhi

private theorem q_9_0 : checkQuad64 checkIdx Data14.l_9_0 Data14.l_9_1 Data14.l_9_2 Data14.l_9_3 59648 = true := Eq.refl true
private theorem q_9_1 : checkQuad64 checkIdx Data14.l_9_4 Data14.l_9_5 Data14.l_9_6 Data14.l_9_7 59712 = true := Eq.refl true
private theorem q_9_2 : checkQuad64 checkIdx Data14.l_9_8 Data14.l_9_9 Data14.l_9_10 Data14.l_9_11 59776 = true := Eq.refl true
private theorem q_9_3 : checkQuad64 checkIdx Data14.l_9_12 Data14.l_9_13 Data14.l_9_14 Data14.l_9_15 59840 = true := Eq.refl true
theorem sub_9_ok (i : Nat) (hlo : 59648 ≤ i) (hhi : i < 59904) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 9 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_9_0 Data14.l_9_1 Data14.l_9_2 Data14.l_9_3 Data14.l_9_4 Data14.l_9_5 Data14.l_9_6 Data14.l_9_7 Data14.l_9_8 Data14.l_9_9 Data14.l_9_10 Data14.l_9_11 Data14.l_9_12 Data14.l_9_13 Data14.l_9_14 Data14.l_9_15 59648 q_9_0 q_9_1 q_9_2 q_9_3) i hlo hhi

private theorem q_10_0 : checkQuad64 checkIdx Data14.l_10_0 Data14.l_10_1 Data14.l_10_2 Data14.l_10_3 59904 = true := Eq.refl true
private theorem q_10_1 : checkQuad64 checkIdx Data14.l_10_4 Data14.l_10_5 Data14.l_10_6 Data14.l_10_7 59968 = true := Eq.refl true
private theorem q_10_2 : checkQuad64 checkIdx Data14.l_10_8 Data14.l_10_9 Data14.l_10_10 Data14.l_10_11 60032 = true := Eq.refl true
private theorem q_10_3 : checkQuad64 checkIdx Data14.l_10_12 Data14.l_10_13 Data14.l_10_14 Data14.l_10_15 60096 = true := Eq.refl true
theorem sub_10_ok (i : Nat) (hlo : 59904 ≤ i) (hhi : i < 60160) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 10 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_10_0 Data14.l_10_1 Data14.l_10_2 Data14.l_10_3 Data14.l_10_4 Data14.l_10_5 Data14.l_10_6 Data14.l_10_7 Data14.l_10_8 Data14.l_10_9 Data14.l_10_10 Data14.l_10_11 Data14.l_10_12 Data14.l_10_13 Data14.l_10_14 Data14.l_10_15 59904 q_10_0 q_10_1 q_10_2 q_10_3) i hlo hhi

private theorem q_11_0 : checkQuad64 checkIdx Data14.l_11_0 Data14.l_11_1 Data14.l_11_2 Data14.l_11_3 60160 = true := Eq.refl true
private theorem q_11_1 : checkQuad64 checkIdx Data14.l_11_4 Data14.l_11_5 Data14.l_11_6 Data14.l_11_7 60224 = true := Eq.refl true
private theorem q_11_2 : checkQuad64 checkIdx Data14.l_11_8 Data14.l_11_9 Data14.l_11_10 Data14.l_11_11 60288 = true := Eq.refl true
private theorem q_11_3 : checkQuad64 checkIdx Data14.l_11_12 Data14.l_11_13 Data14.l_11_14 Data14.l_11_15 60352 = true := Eq.refl true
theorem sub_11_ok (i : Nat) (hlo : 60160 ≤ i) (hhi : i < 60416) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 11 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_11_0 Data14.l_11_1 Data14.l_11_2 Data14.l_11_3 Data14.l_11_4 Data14.l_11_5 Data14.l_11_6 Data14.l_11_7 Data14.l_11_8 Data14.l_11_9 Data14.l_11_10 Data14.l_11_11 Data14.l_11_12 Data14.l_11_13 Data14.l_11_14 Data14.l_11_15 60160 q_11_0 q_11_1 q_11_2 q_11_3) i hlo hhi

private theorem q_12_0 : checkQuad64 checkIdx Data14.l_12_0 Data14.l_12_1 Data14.l_12_2 Data14.l_12_3 60416 = true := Eq.refl true
private theorem q_12_1 : checkQuad64 checkIdx Data14.l_12_4 Data14.l_12_5 Data14.l_12_6 Data14.l_12_7 60480 = true := Eq.refl true
private theorem q_12_2 : checkQuad64 checkIdx Data14.l_12_8 Data14.l_12_9 Data14.l_12_10 Data14.l_12_11 60544 = true := Eq.refl true
private theorem q_12_3 : checkQuad64 checkIdx Data14.l_12_12 Data14.l_12_13 Data14.l_12_14 Data14.l_12_15 60608 = true := Eq.refl true
theorem sub_12_ok (i : Nat) (hlo : 60416 ≤ i) (hhi : i < 60672) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 12 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_12_0 Data14.l_12_1 Data14.l_12_2 Data14.l_12_3 Data14.l_12_4 Data14.l_12_5 Data14.l_12_6 Data14.l_12_7 Data14.l_12_8 Data14.l_12_9 Data14.l_12_10 Data14.l_12_11 Data14.l_12_12 Data14.l_12_13 Data14.l_12_14 Data14.l_12_15 60416 q_12_0 q_12_1 q_12_2 q_12_3) i hlo hhi

private theorem q_13_0 : checkQuad64 checkIdx Data14.l_13_0 Data14.l_13_1 Data14.l_13_2 Data14.l_13_3 60672 = true := Eq.refl true
private theorem q_13_1 : checkQuad64 checkIdx Data14.l_13_4 Data14.l_13_5 Data14.l_13_6 Data14.l_13_7 60736 = true := Eq.refl true
private theorem q_13_2 : checkQuad64 checkIdx Data14.l_13_8 Data14.l_13_9 Data14.l_13_10 Data14.l_13_11 60800 = true := Eq.refl true
private theorem q_13_3 : checkQuad64 checkIdx Data14.l_13_12 Data14.l_13_13 Data14.l_13_14 Data14.l_13_15 60864 = true := Eq.refl true
theorem sub_13_ok (i : Nat) (hlo : 60672 ≤ i) (hhi : i < 60928) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 14 13 (by decide) (by decide) (sub256_of_quads checkIdx Data14.l_13_0 Data14.l_13_1 Data14.l_13_2 Data14.l_13_3 Data14.l_13_4 Data14.l_13_5 Data14.l_13_6 Data14.l_13_7 Data14.l_13_8 Data14.l_13_9 Data14.l_13_10 Data14.l_13_11 Data14.l_13_12 Data14.l_13_13 Data14.l_13_14 Data14.l_13_15 60672 q_13_0 q_13_1 q_13_2 q_13_3) i hlo hhi

theorem sub_14_ok (i : Nat) (hlo : 60928 ≤ i) (_hhi : i < 61184) : checkIdx i (rowAt i) = true := by
  unfold checkIdx
  have hge : Nat.ble CERT_R i = true := Nat.ble_eq.mpr (by unfold CERT_R; omega)
  simp [hge]

theorem sub_15_ok (i : Nat) (hlo : 61184 ≤ i) (_hhi : i < 61440) : checkIdx i (rowAt i) = true := by
  unfold checkIdx
  have hge : Nat.ble CERT_R i = true := Nat.ble_eq.mpr (by unfold CERT_R; omega)
  simp [hge]

theorem block_ok (i : Nat) (hlo : 57344 ≤ i) (hhi : i < 61440) : checkIdx i (rowAt i) = true := by
  apply block4K_of_subs checkIdx rowTable 14 _ i hlo hhi
  intro sub hsub j hjlo hjhi
  match sub with
  | 0 => exact sub_0_ok j hjlo hjhi
  | 1 => exact sub_1_ok j hjlo hjhi
  | 2 => exact sub_2_ok j hjlo hjhi
  | 3 => exact sub_3_ok j hjlo hjhi
  | 4 => exact sub_4_ok j hjlo hjhi
  | 5 => exact sub_5_ok j hjlo hjhi
  | 6 => exact sub_6_ok j hjlo hjhi
  | 7 => exact sub_7_ok j hjlo hjhi
  | 8 => exact sub_8_ok j hjlo hjhi
  | 9 => exact sub_9_ok j hjlo hjhi
  | 10 => exact sub_10_ok j hjlo hjhi
  | 11 => exact sub_11_ok j hjlo hjhi
  | 12 => exact sub_12_ok j hjlo hjhi
  | 13 => exact sub_13_ok j hjlo hjhi
  | 14 => exact sub_14_ok j hjlo hjhi
  | 15 => exact sub_15_ok j hjlo hjhi
  | s + 16 => omega

end C91a.Check14
