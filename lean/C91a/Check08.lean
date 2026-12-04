/- C91a/Check08.lean: Pure kernel `Eq.refl true` certificate shard 8 (indices 32768..36863). -/

import C91a.Checker

namespace C91a.Check08

private theorem q_0_0 : checkQuad64 checkIdx Data08.l_0_0 Data08.l_0_1 Data08.l_0_2 Data08.l_0_3 32768 = true := Eq.refl true
private theorem q_0_1 : checkQuad64 checkIdx Data08.l_0_4 Data08.l_0_5 Data08.l_0_6 Data08.l_0_7 32832 = true := Eq.refl true
private theorem q_0_2 : checkQuad64 checkIdx Data08.l_0_8 Data08.l_0_9 Data08.l_0_10 Data08.l_0_11 32896 = true := Eq.refl true
private theorem q_0_3 : checkQuad64 checkIdx Data08.l_0_12 Data08.l_0_13 Data08.l_0_14 Data08.l_0_15 32960 = true := Eq.refl true
theorem sub_0_ok (i : Nat) (hlo : 32768 ≤ i) (hhi : i < 33024) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 0 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_0_0 Data08.l_0_1 Data08.l_0_2 Data08.l_0_3 Data08.l_0_4 Data08.l_0_5 Data08.l_0_6 Data08.l_0_7 Data08.l_0_8 Data08.l_0_9 Data08.l_0_10 Data08.l_0_11 Data08.l_0_12 Data08.l_0_13 Data08.l_0_14 Data08.l_0_15 32768 q_0_0 q_0_1 q_0_2 q_0_3) i hlo hhi

private theorem q_1_0 : checkQuad64 checkIdx Data08.l_1_0 Data08.l_1_1 Data08.l_1_2 Data08.l_1_3 33024 = true := Eq.refl true
private theorem q_1_1 : checkQuad64 checkIdx Data08.l_1_4 Data08.l_1_5 Data08.l_1_6 Data08.l_1_7 33088 = true := Eq.refl true
private theorem q_1_2 : checkQuad64 checkIdx Data08.l_1_8 Data08.l_1_9 Data08.l_1_10 Data08.l_1_11 33152 = true := Eq.refl true
private theorem q_1_3 : checkQuad64 checkIdx Data08.l_1_12 Data08.l_1_13 Data08.l_1_14 Data08.l_1_15 33216 = true := Eq.refl true
theorem sub_1_ok (i : Nat) (hlo : 33024 ≤ i) (hhi : i < 33280) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 1 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_1_0 Data08.l_1_1 Data08.l_1_2 Data08.l_1_3 Data08.l_1_4 Data08.l_1_5 Data08.l_1_6 Data08.l_1_7 Data08.l_1_8 Data08.l_1_9 Data08.l_1_10 Data08.l_1_11 Data08.l_1_12 Data08.l_1_13 Data08.l_1_14 Data08.l_1_15 33024 q_1_0 q_1_1 q_1_2 q_1_3) i hlo hhi

private theorem q_2_0 : checkQuad64 checkIdx Data08.l_2_0 Data08.l_2_1 Data08.l_2_2 Data08.l_2_3 33280 = true := Eq.refl true
private theorem q_2_1 : checkQuad64 checkIdx Data08.l_2_4 Data08.l_2_5 Data08.l_2_6 Data08.l_2_7 33344 = true := Eq.refl true
private theorem q_2_2 : checkQuad64 checkIdx Data08.l_2_8 Data08.l_2_9 Data08.l_2_10 Data08.l_2_11 33408 = true := Eq.refl true
private theorem q_2_3 : checkQuad64 checkIdx Data08.l_2_12 Data08.l_2_13 Data08.l_2_14 Data08.l_2_15 33472 = true := Eq.refl true
theorem sub_2_ok (i : Nat) (hlo : 33280 ≤ i) (hhi : i < 33536) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 2 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_2_0 Data08.l_2_1 Data08.l_2_2 Data08.l_2_3 Data08.l_2_4 Data08.l_2_5 Data08.l_2_6 Data08.l_2_7 Data08.l_2_8 Data08.l_2_9 Data08.l_2_10 Data08.l_2_11 Data08.l_2_12 Data08.l_2_13 Data08.l_2_14 Data08.l_2_15 33280 q_2_0 q_2_1 q_2_2 q_2_3) i hlo hhi

private theorem q_3_0 : checkQuad64 checkIdx Data08.l_3_0 Data08.l_3_1 Data08.l_3_2 Data08.l_3_3 33536 = true := Eq.refl true
private theorem q_3_1 : checkQuad64 checkIdx Data08.l_3_4 Data08.l_3_5 Data08.l_3_6 Data08.l_3_7 33600 = true := Eq.refl true
private theorem q_3_2 : checkQuad64 checkIdx Data08.l_3_8 Data08.l_3_9 Data08.l_3_10 Data08.l_3_11 33664 = true := Eq.refl true
private theorem q_3_3 : checkQuad64 checkIdx Data08.l_3_12 Data08.l_3_13 Data08.l_3_14 Data08.l_3_15 33728 = true := Eq.refl true
theorem sub_3_ok (i : Nat) (hlo : 33536 ≤ i) (hhi : i < 33792) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 3 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_3_0 Data08.l_3_1 Data08.l_3_2 Data08.l_3_3 Data08.l_3_4 Data08.l_3_5 Data08.l_3_6 Data08.l_3_7 Data08.l_3_8 Data08.l_3_9 Data08.l_3_10 Data08.l_3_11 Data08.l_3_12 Data08.l_3_13 Data08.l_3_14 Data08.l_3_15 33536 q_3_0 q_3_1 q_3_2 q_3_3) i hlo hhi

private theorem q_4_0 : checkQuad64 checkIdx Data08.l_4_0 Data08.l_4_1 Data08.l_4_2 Data08.l_4_3 33792 = true := Eq.refl true
private theorem q_4_1 : checkQuad64 checkIdx Data08.l_4_4 Data08.l_4_5 Data08.l_4_6 Data08.l_4_7 33856 = true := Eq.refl true
private theorem q_4_2 : checkQuad64 checkIdx Data08.l_4_8 Data08.l_4_9 Data08.l_4_10 Data08.l_4_11 33920 = true := Eq.refl true
private theorem q_4_3 : checkQuad64 checkIdx Data08.l_4_12 Data08.l_4_13 Data08.l_4_14 Data08.l_4_15 33984 = true := Eq.refl true
theorem sub_4_ok (i : Nat) (hlo : 33792 ≤ i) (hhi : i < 34048) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 4 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_4_0 Data08.l_4_1 Data08.l_4_2 Data08.l_4_3 Data08.l_4_4 Data08.l_4_5 Data08.l_4_6 Data08.l_4_7 Data08.l_4_8 Data08.l_4_9 Data08.l_4_10 Data08.l_4_11 Data08.l_4_12 Data08.l_4_13 Data08.l_4_14 Data08.l_4_15 33792 q_4_0 q_4_1 q_4_2 q_4_3) i hlo hhi

private theorem q_5_0 : checkQuad64 checkIdx Data08.l_5_0 Data08.l_5_1 Data08.l_5_2 Data08.l_5_3 34048 = true := Eq.refl true
private theorem q_5_1 : checkQuad64 checkIdx Data08.l_5_4 Data08.l_5_5 Data08.l_5_6 Data08.l_5_7 34112 = true := Eq.refl true
private theorem q_5_2 : checkQuad64 checkIdx Data08.l_5_8 Data08.l_5_9 Data08.l_5_10 Data08.l_5_11 34176 = true := Eq.refl true
private theorem q_5_3 : checkQuad64 checkIdx Data08.l_5_12 Data08.l_5_13 Data08.l_5_14 Data08.l_5_15 34240 = true := Eq.refl true
theorem sub_5_ok (i : Nat) (hlo : 34048 ≤ i) (hhi : i < 34304) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 5 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_5_0 Data08.l_5_1 Data08.l_5_2 Data08.l_5_3 Data08.l_5_4 Data08.l_5_5 Data08.l_5_6 Data08.l_5_7 Data08.l_5_8 Data08.l_5_9 Data08.l_5_10 Data08.l_5_11 Data08.l_5_12 Data08.l_5_13 Data08.l_5_14 Data08.l_5_15 34048 q_5_0 q_5_1 q_5_2 q_5_3) i hlo hhi

private theorem q_6_0 : checkQuad64 checkIdx Data08.l_6_0 Data08.l_6_1 Data08.l_6_2 Data08.l_6_3 34304 = true := Eq.refl true
private theorem q_6_1 : checkQuad64 checkIdx Data08.l_6_4 Data08.l_6_5 Data08.l_6_6 Data08.l_6_7 34368 = true := Eq.refl true
private theorem q_6_2 : checkQuad64 checkIdx Data08.l_6_8 Data08.l_6_9 Data08.l_6_10 Data08.l_6_11 34432 = true := Eq.refl true
private theorem q_6_3 : checkQuad64 checkIdx Data08.l_6_12 Data08.l_6_13 Data08.l_6_14 Data08.l_6_15 34496 = true := Eq.refl true
theorem sub_6_ok (i : Nat) (hlo : 34304 ≤ i) (hhi : i < 34560) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 6 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_6_0 Data08.l_6_1 Data08.l_6_2 Data08.l_6_3 Data08.l_6_4 Data08.l_6_5 Data08.l_6_6 Data08.l_6_7 Data08.l_6_8 Data08.l_6_9 Data08.l_6_10 Data08.l_6_11 Data08.l_6_12 Data08.l_6_13 Data08.l_6_14 Data08.l_6_15 34304 q_6_0 q_6_1 q_6_2 q_6_3) i hlo hhi

private theorem q_7_0 : checkQuad64 checkIdx Data08.l_7_0 Data08.l_7_1 Data08.l_7_2 Data08.l_7_3 34560 = true := Eq.refl true
private theorem q_7_1 : checkQuad64 checkIdx Data08.l_7_4 Data08.l_7_5 Data08.l_7_6 Data08.l_7_7 34624 = true := Eq.refl true
private theorem q_7_2 : checkQuad64 checkIdx Data08.l_7_8 Data08.l_7_9 Data08.l_7_10 Data08.l_7_11 34688 = true := Eq.refl true
private theorem q_7_3 : checkQuad64 checkIdx Data08.l_7_12 Data08.l_7_13 Data08.l_7_14 Data08.l_7_15 34752 = true := Eq.refl true
theorem sub_7_ok (i : Nat) (hlo : 34560 ≤ i) (hhi : i < 34816) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 7 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_7_0 Data08.l_7_1 Data08.l_7_2 Data08.l_7_3 Data08.l_7_4 Data08.l_7_5 Data08.l_7_6 Data08.l_7_7 Data08.l_7_8 Data08.l_7_9 Data08.l_7_10 Data08.l_7_11 Data08.l_7_12 Data08.l_7_13 Data08.l_7_14 Data08.l_7_15 34560 q_7_0 q_7_1 q_7_2 q_7_3) i hlo hhi

private theorem q_8_0 : checkQuad64 checkIdx Data08.l_8_0 Data08.l_8_1 Data08.l_8_2 Data08.l_8_3 34816 = true := Eq.refl true
private theorem q_8_1 : checkQuad64 checkIdx Data08.l_8_4 Data08.l_8_5 Data08.l_8_6 Data08.l_8_7 34880 = true := Eq.refl true
private theorem q_8_2 : checkQuad64 checkIdx Data08.l_8_8 Data08.l_8_9 Data08.l_8_10 Data08.l_8_11 34944 = true := Eq.refl true
private theorem q_8_3 : checkQuad64 checkIdx Data08.l_8_12 Data08.l_8_13 Data08.l_8_14 Data08.l_8_15 35008 = true := Eq.refl true
theorem sub_8_ok (i : Nat) (hlo : 34816 ≤ i) (hhi : i < 35072) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 8 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_8_0 Data08.l_8_1 Data08.l_8_2 Data08.l_8_3 Data08.l_8_4 Data08.l_8_5 Data08.l_8_6 Data08.l_8_7 Data08.l_8_8 Data08.l_8_9 Data08.l_8_10 Data08.l_8_11 Data08.l_8_12 Data08.l_8_13 Data08.l_8_14 Data08.l_8_15 34816 q_8_0 q_8_1 q_8_2 q_8_3) i hlo hhi

private theorem q_9_0 : checkQuad64 checkIdx Data08.l_9_0 Data08.l_9_1 Data08.l_9_2 Data08.l_9_3 35072 = true := Eq.refl true
private theorem q_9_1 : checkQuad64 checkIdx Data08.l_9_4 Data08.l_9_5 Data08.l_9_6 Data08.l_9_7 35136 = true := Eq.refl true
private theorem q_9_2 : checkQuad64 checkIdx Data08.l_9_8 Data08.l_9_9 Data08.l_9_10 Data08.l_9_11 35200 = true := Eq.refl true
private theorem q_9_3 : checkQuad64 checkIdx Data08.l_9_12 Data08.l_9_13 Data08.l_9_14 Data08.l_9_15 35264 = true := Eq.refl true
theorem sub_9_ok (i : Nat) (hlo : 35072 ≤ i) (hhi : i < 35328) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 9 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_9_0 Data08.l_9_1 Data08.l_9_2 Data08.l_9_3 Data08.l_9_4 Data08.l_9_5 Data08.l_9_6 Data08.l_9_7 Data08.l_9_8 Data08.l_9_9 Data08.l_9_10 Data08.l_9_11 Data08.l_9_12 Data08.l_9_13 Data08.l_9_14 Data08.l_9_15 35072 q_9_0 q_9_1 q_9_2 q_9_3) i hlo hhi

private theorem q_10_0 : checkQuad64 checkIdx Data08.l_10_0 Data08.l_10_1 Data08.l_10_2 Data08.l_10_3 35328 = true := Eq.refl true
private theorem q_10_1 : checkQuad64 checkIdx Data08.l_10_4 Data08.l_10_5 Data08.l_10_6 Data08.l_10_7 35392 = true := Eq.refl true
private theorem q_10_2 : checkQuad64 checkIdx Data08.l_10_8 Data08.l_10_9 Data08.l_10_10 Data08.l_10_11 35456 = true := Eq.refl true
private theorem q_10_3 : checkQuad64 checkIdx Data08.l_10_12 Data08.l_10_13 Data08.l_10_14 Data08.l_10_15 35520 = true := Eq.refl true
theorem sub_10_ok (i : Nat) (hlo : 35328 ≤ i) (hhi : i < 35584) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 10 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_10_0 Data08.l_10_1 Data08.l_10_2 Data08.l_10_3 Data08.l_10_4 Data08.l_10_5 Data08.l_10_6 Data08.l_10_7 Data08.l_10_8 Data08.l_10_9 Data08.l_10_10 Data08.l_10_11 Data08.l_10_12 Data08.l_10_13 Data08.l_10_14 Data08.l_10_15 35328 q_10_0 q_10_1 q_10_2 q_10_3) i hlo hhi

private theorem q_11_0 : checkQuad64 checkIdx Data08.l_11_0 Data08.l_11_1 Data08.l_11_2 Data08.l_11_3 35584 = true := Eq.refl true
private theorem q_11_1 : checkQuad64 checkIdx Data08.l_11_4 Data08.l_11_5 Data08.l_11_6 Data08.l_11_7 35648 = true := Eq.refl true
private theorem q_11_2 : checkQuad64 checkIdx Data08.l_11_8 Data08.l_11_9 Data08.l_11_10 Data08.l_11_11 35712 = true := Eq.refl true
private theorem q_11_3 : checkQuad64 checkIdx Data08.l_11_12 Data08.l_11_13 Data08.l_11_14 Data08.l_11_15 35776 = true := Eq.refl true
theorem sub_11_ok (i : Nat) (hlo : 35584 ≤ i) (hhi : i < 35840) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 11 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_11_0 Data08.l_11_1 Data08.l_11_2 Data08.l_11_3 Data08.l_11_4 Data08.l_11_5 Data08.l_11_6 Data08.l_11_7 Data08.l_11_8 Data08.l_11_9 Data08.l_11_10 Data08.l_11_11 Data08.l_11_12 Data08.l_11_13 Data08.l_11_14 Data08.l_11_15 35584 q_11_0 q_11_1 q_11_2 q_11_3) i hlo hhi

private theorem q_12_0 : checkQuad64 checkIdx Data08.l_12_0 Data08.l_12_1 Data08.l_12_2 Data08.l_12_3 35840 = true := Eq.refl true
private theorem q_12_1 : checkQuad64 checkIdx Data08.l_12_4 Data08.l_12_5 Data08.l_12_6 Data08.l_12_7 35904 = true := Eq.refl true
private theorem q_12_2 : checkQuad64 checkIdx Data08.l_12_8 Data08.l_12_9 Data08.l_12_10 Data08.l_12_11 35968 = true := Eq.refl true
private theorem q_12_3 : checkQuad64 checkIdx Data08.l_12_12 Data08.l_12_13 Data08.l_12_14 Data08.l_12_15 36032 = true := Eq.refl true
theorem sub_12_ok (i : Nat) (hlo : 35840 ≤ i) (hhi : i < 36096) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 12 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_12_0 Data08.l_12_1 Data08.l_12_2 Data08.l_12_3 Data08.l_12_4 Data08.l_12_5 Data08.l_12_6 Data08.l_12_7 Data08.l_12_8 Data08.l_12_9 Data08.l_12_10 Data08.l_12_11 Data08.l_12_12 Data08.l_12_13 Data08.l_12_14 Data08.l_12_15 35840 q_12_0 q_12_1 q_12_2 q_12_3) i hlo hhi

private theorem q_13_0 : checkQuad64 checkIdx Data08.l_13_0 Data08.l_13_1 Data08.l_13_2 Data08.l_13_3 36096 = true := Eq.refl true
private theorem q_13_1 : checkQuad64 checkIdx Data08.l_13_4 Data08.l_13_5 Data08.l_13_6 Data08.l_13_7 36160 = true := Eq.refl true
private theorem q_13_2 : checkQuad64 checkIdx Data08.l_13_8 Data08.l_13_9 Data08.l_13_10 Data08.l_13_11 36224 = true := Eq.refl true
private theorem q_13_3 : checkQuad64 checkIdx Data08.l_13_12 Data08.l_13_13 Data08.l_13_14 Data08.l_13_15 36288 = true := Eq.refl true
theorem sub_13_ok (i : Nat) (hlo : 36096 ≤ i) (hhi : i < 36352) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 13 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_13_0 Data08.l_13_1 Data08.l_13_2 Data08.l_13_3 Data08.l_13_4 Data08.l_13_5 Data08.l_13_6 Data08.l_13_7 Data08.l_13_8 Data08.l_13_9 Data08.l_13_10 Data08.l_13_11 Data08.l_13_12 Data08.l_13_13 Data08.l_13_14 Data08.l_13_15 36096 q_13_0 q_13_1 q_13_2 q_13_3) i hlo hhi

private theorem q_14_0 : checkQuad64 checkIdx Data08.l_14_0 Data08.l_14_1 Data08.l_14_2 Data08.l_14_3 36352 = true := Eq.refl true
private theorem q_14_1 : checkQuad64 checkIdx Data08.l_14_4 Data08.l_14_5 Data08.l_14_6 Data08.l_14_7 36416 = true := Eq.refl true
private theorem q_14_2 : checkQuad64 checkIdx Data08.l_14_8 Data08.l_14_9 Data08.l_14_10 Data08.l_14_11 36480 = true := Eq.refl true
private theorem q_14_3 : checkQuad64 checkIdx Data08.l_14_12 Data08.l_14_13 Data08.l_14_14 Data08.l_14_15 36544 = true := Eq.refl true
theorem sub_14_ok (i : Nat) (hlo : 36352 ≤ i) (hhi : i < 36608) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 14 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_14_0 Data08.l_14_1 Data08.l_14_2 Data08.l_14_3 Data08.l_14_4 Data08.l_14_5 Data08.l_14_6 Data08.l_14_7 Data08.l_14_8 Data08.l_14_9 Data08.l_14_10 Data08.l_14_11 Data08.l_14_12 Data08.l_14_13 Data08.l_14_14 Data08.l_14_15 36352 q_14_0 q_14_1 q_14_2 q_14_3) i hlo hhi

private theorem q_15_0 : checkQuad64 checkIdx Data08.l_15_0 Data08.l_15_1 Data08.l_15_2 Data08.l_15_3 36608 = true := Eq.refl true
private theorem q_15_1 : checkQuad64 checkIdx Data08.l_15_4 Data08.l_15_5 Data08.l_15_6 Data08.l_15_7 36672 = true := Eq.refl true
private theorem q_15_2 : checkQuad64 checkIdx Data08.l_15_8 Data08.l_15_9 Data08.l_15_10 Data08.l_15_11 36736 = true := Eq.refl true
private theorem q_15_3 : checkQuad64 checkIdx Data08.l_15_12 Data08.l_15_13 Data08.l_15_14 Data08.l_15_15 36800 = true := Eq.refl true
theorem sub_15_ok (i : Nat) (hlo : 36608 ≤ i) (hhi : i < 36864) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 8 15 (by decide) (by decide) (sub256_of_quads checkIdx Data08.l_15_0 Data08.l_15_1 Data08.l_15_2 Data08.l_15_3 Data08.l_15_4 Data08.l_15_5 Data08.l_15_6 Data08.l_15_7 Data08.l_15_8 Data08.l_15_9 Data08.l_15_10 Data08.l_15_11 Data08.l_15_12 Data08.l_15_13 Data08.l_15_14 Data08.l_15_15 36608 q_15_0 q_15_1 q_15_2 q_15_3) i hlo hhi

theorem block_ok (i : Nat) (hlo : 32768 ≤ i) (hhi : i < 36864) : checkIdx i (rowAt i) = true := by
  apply block4K_of_subs checkIdx rowTable 8 _ i hlo hhi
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

end C91a.Check08
