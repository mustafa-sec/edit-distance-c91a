/- C91a/Check13.lean: Pure kernel `Eq.refl true` certificate shard 13 (indices 53248..57343). -/

import C91a.Checker

namespace C91a.Check13

private theorem q_0_0 : checkQuad64 checkIdx Data13.l_0_0 Data13.l_0_1 Data13.l_0_2 Data13.l_0_3 53248 = true := Eq.refl true
private theorem q_0_1 : checkQuad64 checkIdx Data13.l_0_4 Data13.l_0_5 Data13.l_0_6 Data13.l_0_7 53312 = true := Eq.refl true
private theorem q_0_2 : checkQuad64 checkIdx Data13.l_0_8 Data13.l_0_9 Data13.l_0_10 Data13.l_0_11 53376 = true := Eq.refl true
private theorem q_0_3 : checkQuad64 checkIdx Data13.l_0_12 Data13.l_0_13 Data13.l_0_14 Data13.l_0_15 53440 = true := Eq.refl true
theorem sub_0_ok (i : Nat) (hlo : 53248 ≤ i) (hhi : i < 53504) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 0 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_0_0 Data13.l_0_1 Data13.l_0_2 Data13.l_0_3 Data13.l_0_4 Data13.l_0_5 Data13.l_0_6 Data13.l_0_7 Data13.l_0_8 Data13.l_0_9 Data13.l_0_10 Data13.l_0_11 Data13.l_0_12 Data13.l_0_13 Data13.l_0_14 Data13.l_0_15 53248 q_0_0 q_0_1 q_0_2 q_0_3) i hlo hhi

private theorem q_1_0 : checkQuad64 checkIdx Data13.l_1_0 Data13.l_1_1 Data13.l_1_2 Data13.l_1_3 53504 = true := Eq.refl true
private theorem q_1_1 : checkQuad64 checkIdx Data13.l_1_4 Data13.l_1_5 Data13.l_1_6 Data13.l_1_7 53568 = true := Eq.refl true
private theorem q_1_2 : checkQuad64 checkIdx Data13.l_1_8 Data13.l_1_9 Data13.l_1_10 Data13.l_1_11 53632 = true := Eq.refl true
private theorem q_1_3 : checkQuad64 checkIdx Data13.l_1_12 Data13.l_1_13 Data13.l_1_14 Data13.l_1_15 53696 = true := Eq.refl true
theorem sub_1_ok (i : Nat) (hlo : 53504 ≤ i) (hhi : i < 53760) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 1 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_1_0 Data13.l_1_1 Data13.l_1_2 Data13.l_1_3 Data13.l_1_4 Data13.l_1_5 Data13.l_1_6 Data13.l_1_7 Data13.l_1_8 Data13.l_1_9 Data13.l_1_10 Data13.l_1_11 Data13.l_1_12 Data13.l_1_13 Data13.l_1_14 Data13.l_1_15 53504 q_1_0 q_1_1 q_1_2 q_1_3) i hlo hhi

private theorem q_2_0 : checkQuad64 checkIdx Data13.l_2_0 Data13.l_2_1 Data13.l_2_2 Data13.l_2_3 53760 = true := Eq.refl true
private theorem q_2_1 : checkQuad64 checkIdx Data13.l_2_4 Data13.l_2_5 Data13.l_2_6 Data13.l_2_7 53824 = true := Eq.refl true
private theorem q_2_2 : checkQuad64 checkIdx Data13.l_2_8 Data13.l_2_9 Data13.l_2_10 Data13.l_2_11 53888 = true := Eq.refl true
private theorem q_2_3 : checkQuad64 checkIdx Data13.l_2_12 Data13.l_2_13 Data13.l_2_14 Data13.l_2_15 53952 = true := Eq.refl true
theorem sub_2_ok (i : Nat) (hlo : 53760 ≤ i) (hhi : i < 54016) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 2 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_2_0 Data13.l_2_1 Data13.l_2_2 Data13.l_2_3 Data13.l_2_4 Data13.l_2_5 Data13.l_2_6 Data13.l_2_7 Data13.l_2_8 Data13.l_2_9 Data13.l_2_10 Data13.l_2_11 Data13.l_2_12 Data13.l_2_13 Data13.l_2_14 Data13.l_2_15 53760 q_2_0 q_2_1 q_2_2 q_2_3) i hlo hhi

private theorem q_3_0 : checkQuad64 checkIdx Data13.l_3_0 Data13.l_3_1 Data13.l_3_2 Data13.l_3_3 54016 = true := Eq.refl true
private theorem q_3_1 : checkQuad64 checkIdx Data13.l_3_4 Data13.l_3_5 Data13.l_3_6 Data13.l_3_7 54080 = true := Eq.refl true
private theorem q_3_2 : checkQuad64 checkIdx Data13.l_3_8 Data13.l_3_9 Data13.l_3_10 Data13.l_3_11 54144 = true := Eq.refl true
private theorem q_3_3 : checkQuad64 checkIdx Data13.l_3_12 Data13.l_3_13 Data13.l_3_14 Data13.l_3_15 54208 = true := Eq.refl true
theorem sub_3_ok (i : Nat) (hlo : 54016 ≤ i) (hhi : i < 54272) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 3 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_3_0 Data13.l_3_1 Data13.l_3_2 Data13.l_3_3 Data13.l_3_4 Data13.l_3_5 Data13.l_3_6 Data13.l_3_7 Data13.l_3_8 Data13.l_3_9 Data13.l_3_10 Data13.l_3_11 Data13.l_3_12 Data13.l_3_13 Data13.l_3_14 Data13.l_3_15 54016 q_3_0 q_3_1 q_3_2 q_3_3) i hlo hhi

private theorem q_4_0 : checkQuad64 checkIdx Data13.l_4_0 Data13.l_4_1 Data13.l_4_2 Data13.l_4_3 54272 = true := Eq.refl true
private theorem q_4_1 : checkQuad64 checkIdx Data13.l_4_4 Data13.l_4_5 Data13.l_4_6 Data13.l_4_7 54336 = true := Eq.refl true
private theorem q_4_2 : checkQuad64 checkIdx Data13.l_4_8 Data13.l_4_9 Data13.l_4_10 Data13.l_4_11 54400 = true := Eq.refl true
private theorem q_4_3 : checkQuad64 checkIdx Data13.l_4_12 Data13.l_4_13 Data13.l_4_14 Data13.l_4_15 54464 = true := Eq.refl true
theorem sub_4_ok (i : Nat) (hlo : 54272 ≤ i) (hhi : i < 54528) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 4 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_4_0 Data13.l_4_1 Data13.l_4_2 Data13.l_4_3 Data13.l_4_4 Data13.l_4_5 Data13.l_4_6 Data13.l_4_7 Data13.l_4_8 Data13.l_4_9 Data13.l_4_10 Data13.l_4_11 Data13.l_4_12 Data13.l_4_13 Data13.l_4_14 Data13.l_4_15 54272 q_4_0 q_4_1 q_4_2 q_4_3) i hlo hhi

private theorem q_5_0 : checkQuad64 checkIdx Data13.l_5_0 Data13.l_5_1 Data13.l_5_2 Data13.l_5_3 54528 = true := Eq.refl true
private theorem q_5_1 : checkQuad64 checkIdx Data13.l_5_4 Data13.l_5_5 Data13.l_5_6 Data13.l_5_7 54592 = true := Eq.refl true
private theorem q_5_2 : checkQuad64 checkIdx Data13.l_5_8 Data13.l_5_9 Data13.l_5_10 Data13.l_5_11 54656 = true := Eq.refl true
private theorem q_5_3 : checkQuad64 checkIdx Data13.l_5_12 Data13.l_5_13 Data13.l_5_14 Data13.l_5_15 54720 = true := Eq.refl true
theorem sub_5_ok (i : Nat) (hlo : 54528 ≤ i) (hhi : i < 54784) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 5 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_5_0 Data13.l_5_1 Data13.l_5_2 Data13.l_5_3 Data13.l_5_4 Data13.l_5_5 Data13.l_5_6 Data13.l_5_7 Data13.l_5_8 Data13.l_5_9 Data13.l_5_10 Data13.l_5_11 Data13.l_5_12 Data13.l_5_13 Data13.l_5_14 Data13.l_5_15 54528 q_5_0 q_5_1 q_5_2 q_5_3) i hlo hhi

private theorem q_6_0 : checkQuad64 checkIdx Data13.l_6_0 Data13.l_6_1 Data13.l_6_2 Data13.l_6_3 54784 = true := Eq.refl true
private theorem q_6_1 : checkQuad64 checkIdx Data13.l_6_4 Data13.l_6_5 Data13.l_6_6 Data13.l_6_7 54848 = true := Eq.refl true
private theorem q_6_2 : checkQuad64 checkIdx Data13.l_6_8 Data13.l_6_9 Data13.l_6_10 Data13.l_6_11 54912 = true := Eq.refl true
private theorem q_6_3 : checkQuad64 checkIdx Data13.l_6_12 Data13.l_6_13 Data13.l_6_14 Data13.l_6_15 54976 = true := Eq.refl true
theorem sub_6_ok (i : Nat) (hlo : 54784 ≤ i) (hhi : i < 55040) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 6 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_6_0 Data13.l_6_1 Data13.l_6_2 Data13.l_6_3 Data13.l_6_4 Data13.l_6_5 Data13.l_6_6 Data13.l_6_7 Data13.l_6_8 Data13.l_6_9 Data13.l_6_10 Data13.l_6_11 Data13.l_6_12 Data13.l_6_13 Data13.l_6_14 Data13.l_6_15 54784 q_6_0 q_6_1 q_6_2 q_6_3) i hlo hhi

private theorem q_7_0 : checkQuad64 checkIdx Data13.l_7_0 Data13.l_7_1 Data13.l_7_2 Data13.l_7_3 55040 = true := Eq.refl true
private theorem q_7_1 : checkQuad64 checkIdx Data13.l_7_4 Data13.l_7_5 Data13.l_7_6 Data13.l_7_7 55104 = true := Eq.refl true
private theorem q_7_2 : checkQuad64 checkIdx Data13.l_7_8 Data13.l_7_9 Data13.l_7_10 Data13.l_7_11 55168 = true := Eq.refl true
private theorem q_7_3 : checkQuad64 checkIdx Data13.l_7_12 Data13.l_7_13 Data13.l_7_14 Data13.l_7_15 55232 = true := Eq.refl true
theorem sub_7_ok (i : Nat) (hlo : 55040 ≤ i) (hhi : i < 55296) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 7 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_7_0 Data13.l_7_1 Data13.l_7_2 Data13.l_7_3 Data13.l_7_4 Data13.l_7_5 Data13.l_7_6 Data13.l_7_7 Data13.l_7_8 Data13.l_7_9 Data13.l_7_10 Data13.l_7_11 Data13.l_7_12 Data13.l_7_13 Data13.l_7_14 Data13.l_7_15 55040 q_7_0 q_7_1 q_7_2 q_7_3) i hlo hhi

private theorem q_8_0 : checkQuad64 checkIdx Data13.l_8_0 Data13.l_8_1 Data13.l_8_2 Data13.l_8_3 55296 = true := Eq.refl true
private theorem q_8_1 : checkQuad64 checkIdx Data13.l_8_4 Data13.l_8_5 Data13.l_8_6 Data13.l_8_7 55360 = true := Eq.refl true
private theorem q_8_2 : checkQuad64 checkIdx Data13.l_8_8 Data13.l_8_9 Data13.l_8_10 Data13.l_8_11 55424 = true := Eq.refl true
private theorem q_8_3 : checkQuad64 checkIdx Data13.l_8_12 Data13.l_8_13 Data13.l_8_14 Data13.l_8_15 55488 = true := Eq.refl true
theorem sub_8_ok (i : Nat) (hlo : 55296 ≤ i) (hhi : i < 55552) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 8 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_8_0 Data13.l_8_1 Data13.l_8_2 Data13.l_8_3 Data13.l_8_4 Data13.l_8_5 Data13.l_8_6 Data13.l_8_7 Data13.l_8_8 Data13.l_8_9 Data13.l_8_10 Data13.l_8_11 Data13.l_8_12 Data13.l_8_13 Data13.l_8_14 Data13.l_8_15 55296 q_8_0 q_8_1 q_8_2 q_8_3) i hlo hhi

private theorem q_9_0 : checkQuad64 checkIdx Data13.l_9_0 Data13.l_9_1 Data13.l_9_2 Data13.l_9_3 55552 = true := Eq.refl true
private theorem q_9_1 : checkQuad64 checkIdx Data13.l_9_4 Data13.l_9_5 Data13.l_9_6 Data13.l_9_7 55616 = true := Eq.refl true
private theorem q_9_2 : checkQuad64 checkIdx Data13.l_9_8 Data13.l_9_9 Data13.l_9_10 Data13.l_9_11 55680 = true := Eq.refl true
private theorem q_9_3 : checkQuad64 checkIdx Data13.l_9_12 Data13.l_9_13 Data13.l_9_14 Data13.l_9_15 55744 = true := Eq.refl true
theorem sub_9_ok (i : Nat) (hlo : 55552 ≤ i) (hhi : i < 55808) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 9 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_9_0 Data13.l_9_1 Data13.l_9_2 Data13.l_9_3 Data13.l_9_4 Data13.l_9_5 Data13.l_9_6 Data13.l_9_7 Data13.l_9_8 Data13.l_9_9 Data13.l_9_10 Data13.l_9_11 Data13.l_9_12 Data13.l_9_13 Data13.l_9_14 Data13.l_9_15 55552 q_9_0 q_9_1 q_9_2 q_9_3) i hlo hhi

private theorem q_10_0 : checkQuad64 checkIdx Data13.l_10_0 Data13.l_10_1 Data13.l_10_2 Data13.l_10_3 55808 = true := Eq.refl true
private theorem q_10_1 : checkQuad64 checkIdx Data13.l_10_4 Data13.l_10_5 Data13.l_10_6 Data13.l_10_7 55872 = true := Eq.refl true
private theorem q_10_2 : checkQuad64 checkIdx Data13.l_10_8 Data13.l_10_9 Data13.l_10_10 Data13.l_10_11 55936 = true := Eq.refl true
private theorem q_10_3 : checkQuad64 checkIdx Data13.l_10_12 Data13.l_10_13 Data13.l_10_14 Data13.l_10_15 56000 = true := Eq.refl true
theorem sub_10_ok (i : Nat) (hlo : 55808 ≤ i) (hhi : i < 56064) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 10 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_10_0 Data13.l_10_1 Data13.l_10_2 Data13.l_10_3 Data13.l_10_4 Data13.l_10_5 Data13.l_10_6 Data13.l_10_7 Data13.l_10_8 Data13.l_10_9 Data13.l_10_10 Data13.l_10_11 Data13.l_10_12 Data13.l_10_13 Data13.l_10_14 Data13.l_10_15 55808 q_10_0 q_10_1 q_10_2 q_10_3) i hlo hhi

private theorem q_11_0 : checkQuad64 checkIdx Data13.l_11_0 Data13.l_11_1 Data13.l_11_2 Data13.l_11_3 56064 = true := Eq.refl true
private theorem q_11_1 : checkQuad64 checkIdx Data13.l_11_4 Data13.l_11_5 Data13.l_11_6 Data13.l_11_7 56128 = true := Eq.refl true
private theorem q_11_2 : checkQuad64 checkIdx Data13.l_11_8 Data13.l_11_9 Data13.l_11_10 Data13.l_11_11 56192 = true := Eq.refl true
private theorem q_11_3 : checkQuad64 checkIdx Data13.l_11_12 Data13.l_11_13 Data13.l_11_14 Data13.l_11_15 56256 = true := Eq.refl true
theorem sub_11_ok (i : Nat) (hlo : 56064 ≤ i) (hhi : i < 56320) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 11 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_11_0 Data13.l_11_1 Data13.l_11_2 Data13.l_11_3 Data13.l_11_4 Data13.l_11_5 Data13.l_11_6 Data13.l_11_7 Data13.l_11_8 Data13.l_11_9 Data13.l_11_10 Data13.l_11_11 Data13.l_11_12 Data13.l_11_13 Data13.l_11_14 Data13.l_11_15 56064 q_11_0 q_11_1 q_11_2 q_11_3) i hlo hhi

private theorem q_12_0 : checkQuad64 checkIdx Data13.l_12_0 Data13.l_12_1 Data13.l_12_2 Data13.l_12_3 56320 = true := Eq.refl true
private theorem q_12_1 : checkQuad64 checkIdx Data13.l_12_4 Data13.l_12_5 Data13.l_12_6 Data13.l_12_7 56384 = true := Eq.refl true
private theorem q_12_2 : checkQuad64 checkIdx Data13.l_12_8 Data13.l_12_9 Data13.l_12_10 Data13.l_12_11 56448 = true := Eq.refl true
private theorem q_12_3 : checkQuad64 checkIdx Data13.l_12_12 Data13.l_12_13 Data13.l_12_14 Data13.l_12_15 56512 = true := Eq.refl true
theorem sub_12_ok (i : Nat) (hlo : 56320 ≤ i) (hhi : i < 56576) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 12 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_12_0 Data13.l_12_1 Data13.l_12_2 Data13.l_12_3 Data13.l_12_4 Data13.l_12_5 Data13.l_12_6 Data13.l_12_7 Data13.l_12_8 Data13.l_12_9 Data13.l_12_10 Data13.l_12_11 Data13.l_12_12 Data13.l_12_13 Data13.l_12_14 Data13.l_12_15 56320 q_12_0 q_12_1 q_12_2 q_12_3) i hlo hhi

private theorem q_13_0 : checkQuad64 checkIdx Data13.l_13_0 Data13.l_13_1 Data13.l_13_2 Data13.l_13_3 56576 = true := Eq.refl true
private theorem q_13_1 : checkQuad64 checkIdx Data13.l_13_4 Data13.l_13_5 Data13.l_13_6 Data13.l_13_7 56640 = true := Eq.refl true
private theorem q_13_2 : checkQuad64 checkIdx Data13.l_13_8 Data13.l_13_9 Data13.l_13_10 Data13.l_13_11 56704 = true := Eq.refl true
private theorem q_13_3 : checkQuad64 checkIdx Data13.l_13_12 Data13.l_13_13 Data13.l_13_14 Data13.l_13_15 56768 = true := Eq.refl true
theorem sub_13_ok (i : Nat) (hlo : 56576 ≤ i) (hhi : i < 56832) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 13 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_13_0 Data13.l_13_1 Data13.l_13_2 Data13.l_13_3 Data13.l_13_4 Data13.l_13_5 Data13.l_13_6 Data13.l_13_7 Data13.l_13_8 Data13.l_13_9 Data13.l_13_10 Data13.l_13_11 Data13.l_13_12 Data13.l_13_13 Data13.l_13_14 Data13.l_13_15 56576 q_13_0 q_13_1 q_13_2 q_13_3) i hlo hhi

private theorem q_14_0 : checkQuad64 checkIdx Data13.l_14_0 Data13.l_14_1 Data13.l_14_2 Data13.l_14_3 56832 = true := Eq.refl true
private theorem q_14_1 : checkQuad64 checkIdx Data13.l_14_4 Data13.l_14_5 Data13.l_14_6 Data13.l_14_7 56896 = true := Eq.refl true
private theorem q_14_2 : checkQuad64 checkIdx Data13.l_14_8 Data13.l_14_9 Data13.l_14_10 Data13.l_14_11 56960 = true := Eq.refl true
private theorem q_14_3 : checkQuad64 checkIdx Data13.l_14_12 Data13.l_14_13 Data13.l_14_14 Data13.l_14_15 57024 = true := Eq.refl true
theorem sub_14_ok (i : Nat) (hlo : 56832 ≤ i) (hhi : i < 57088) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 14 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_14_0 Data13.l_14_1 Data13.l_14_2 Data13.l_14_3 Data13.l_14_4 Data13.l_14_5 Data13.l_14_6 Data13.l_14_7 Data13.l_14_8 Data13.l_14_9 Data13.l_14_10 Data13.l_14_11 Data13.l_14_12 Data13.l_14_13 Data13.l_14_14 Data13.l_14_15 56832 q_14_0 q_14_1 q_14_2 q_14_3) i hlo hhi

private theorem q_15_0 : checkQuad64 checkIdx Data13.l_15_0 Data13.l_15_1 Data13.l_15_2 Data13.l_15_3 57088 = true := Eq.refl true
private theorem q_15_1 : checkQuad64 checkIdx Data13.l_15_4 Data13.l_15_5 Data13.l_15_6 Data13.l_15_7 57152 = true := Eq.refl true
private theorem q_15_2 : checkQuad64 checkIdx Data13.l_15_8 Data13.l_15_9 Data13.l_15_10 Data13.l_15_11 57216 = true := Eq.refl true
private theorem q_15_3 : checkQuad64 checkIdx Data13.l_15_12 Data13.l_15_13 Data13.l_15_14 Data13.l_15_15 57280 = true := Eq.refl true
theorem sub_15_ok (i : Nat) (hlo : 57088 ≤ i) (hhi : i < 57344) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 13 15 (by decide) (by decide) (sub256_of_quads checkIdx Data13.l_15_0 Data13.l_15_1 Data13.l_15_2 Data13.l_15_3 Data13.l_15_4 Data13.l_15_5 Data13.l_15_6 Data13.l_15_7 Data13.l_15_8 Data13.l_15_9 Data13.l_15_10 Data13.l_15_11 Data13.l_15_12 Data13.l_15_13 Data13.l_15_14 Data13.l_15_15 57088 q_15_0 q_15_1 q_15_2 q_15_3) i hlo hhi

theorem block_ok (i : Nat) (hlo : 53248 ≤ i) (hhi : i < 57344) : checkIdx i (rowAt i) = true := by
  apply block4K_of_subs checkIdx rowTable 13 _ i hlo hhi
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

end C91a.Check13
