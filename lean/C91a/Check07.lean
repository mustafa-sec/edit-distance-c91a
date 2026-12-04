/- C91a/Check07.lean: Pure kernel `Eq.refl true` certificate shard 7 (indices 28672..32767). -/

import C91a.Checker

namespace C91a.Check07

private theorem q_0_0 : checkQuad64 checkIdx Data07.l_0_0 Data07.l_0_1 Data07.l_0_2 Data07.l_0_3 28672 = true := Eq.refl true
private theorem q_0_1 : checkQuad64 checkIdx Data07.l_0_4 Data07.l_0_5 Data07.l_0_6 Data07.l_0_7 28736 = true := Eq.refl true
private theorem q_0_2 : checkQuad64 checkIdx Data07.l_0_8 Data07.l_0_9 Data07.l_0_10 Data07.l_0_11 28800 = true := Eq.refl true
private theorem q_0_3 : checkQuad64 checkIdx Data07.l_0_12 Data07.l_0_13 Data07.l_0_14 Data07.l_0_15 28864 = true := Eq.refl true
theorem sub_0_ok (i : Nat) (hlo : 28672 ≤ i) (hhi : i < 28928) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 0 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_0_0 Data07.l_0_1 Data07.l_0_2 Data07.l_0_3 Data07.l_0_4 Data07.l_0_5 Data07.l_0_6 Data07.l_0_7 Data07.l_0_8 Data07.l_0_9 Data07.l_0_10 Data07.l_0_11 Data07.l_0_12 Data07.l_0_13 Data07.l_0_14 Data07.l_0_15 28672 q_0_0 q_0_1 q_0_2 q_0_3) i hlo hhi

private theorem q_1_0 : checkQuad64 checkIdx Data07.l_1_0 Data07.l_1_1 Data07.l_1_2 Data07.l_1_3 28928 = true := Eq.refl true
private theorem q_1_1 : checkQuad64 checkIdx Data07.l_1_4 Data07.l_1_5 Data07.l_1_6 Data07.l_1_7 28992 = true := Eq.refl true
private theorem q_1_2 : checkQuad64 checkIdx Data07.l_1_8 Data07.l_1_9 Data07.l_1_10 Data07.l_1_11 29056 = true := Eq.refl true
private theorem q_1_3 : checkQuad64 checkIdx Data07.l_1_12 Data07.l_1_13 Data07.l_1_14 Data07.l_1_15 29120 = true := Eq.refl true
theorem sub_1_ok (i : Nat) (hlo : 28928 ≤ i) (hhi : i < 29184) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 1 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_1_0 Data07.l_1_1 Data07.l_1_2 Data07.l_1_3 Data07.l_1_4 Data07.l_1_5 Data07.l_1_6 Data07.l_1_7 Data07.l_1_8 Data07.l_1_9 Data07.l_1_10 Data07.l_1_11 Data07.l_1_12 Data07.l_1_13 Data07.l_1_14 Data07.l_1_15 28928 q_1_0 q_1_1 q_1_2 q_1_3) i hlo hhi

private theorem q_2_0 : checkQuad64 checkIdx Data07.l_2_0 Data07.l_2_1 Data07.l_2_2 Data07.l_2_3 29184 = true := Eq.refl true
private theorem q_2_1 : checkQuad64 checkIdx Data07.l_2_4 Data07.l_2_5 Data07.l_2_6 Data07.l_2_7 29248 = true := Eq.refl true
private theorem q_2_2 : checkQuad64 checkIdx Data07.l_2_8 Data07.l_2_9 Data07.l_2_10 Data07.l_2_11 29312 = true := Eq.refl true
private theorem q_2_3 : checkQuad64 checkIdx Data07.l_2_12 Data07.l_2_13 Data07.l_2_14 Data07.l_2_15 29376 = true := Eq.refl true
theorem sub_2_ok (i : Nat) (hlo : 29184 ≤ i) (hhi : i < 29440) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 2 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_2_0 Data07.l_2_1 Data07.l_2_2 Data07.l_2_3 Data07.l_2_4 Data07.l_2_5 Data07.l_2_6 Data07.l_2_7 Data07.l_2_8 Data07.l_2_9 Data07.l_2_10 Data07.l_2_11 Data07.l_2_12 Data07.l_2_13 Data07.l_2_14 Data07.l_2_15 29184 q_2_0 q_2_1 q_2_2 q_2_3) i hlo hhi

private theorem q_3_0 : checkQuad64 checkIdx Data07.l_3_0 Data07.l_3_1 Data07.l_3_2 Data07.l_3_3 29440 = true := Eq.refl true
private theorem q_3_1 : checkQuad64 checkIdx Data07.l_3_4 Data07.l_3_5 Data07.l_3_6 Data07.l_3_7 29504 = true := Eq.refl true
private theorem q_3_2 : checkQuad64 checkIdx Data07.l_3_8 Data07.l_3_9 Data07.l_3_10 Data07.l_3_11 29568 = true := Eq.refl true
private theorem q_3_3 : checkQuad64 checkIdx Data07.l_3_12 Data07.l_3_13 Data07.l_3_14 Data07.l_3_15 29632 = true := Eq.refl true
theorem sub_3_ok (i : Nat) (hlo : 29440 ≤ i) (hhi : i < 29696) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 3 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_3_0 Data07.l_3_1 Data07.l_3_2 Data07.l_3_3 Data07.l_3_4 Data07.l_3_5 Data07.l_3_6 Data07.l_3_7 Data07.l_3_8 Data07.l_3_9 Data07.l_3_10 Data07.l_3_11 Data07.l_3_12 Data07.l_3_13 Data07.l_3_14 Data07.l_3_15 29440 q_3_0 q_3_1 q_3_2 q_3_3) i hlo hhi

private theorem q_4_0 : checkQuad64 checkIdx Data07.l_4_0 Data07.l_4_1 Data07.l_4_2 Data07.l_4_3 29696 = true := Eq.refl true
private theorem q_4_1 : checkQuad64 checkIdx Data07.l_4_4 Data07.l_4_5 Data07.l_4_6 Data07.l_4_7 29760 = true := Eq.refl true
private theorem q_4_2 : checkQuad64 checkIdx Data07.l_4_8 Data07.l_4_9 Data07.l_4_10 Data07.l_4_11 29824 = true := Eq.refl true
private theorem q_4_3 : checkQuad64 checkIdx Data07.l_4_12 Data07.l_4_13 Data07.l_4_14 Data07.l_4_15 29888 = true := Eq.refl true
theorem sub_4_ok (i : Nat) (hlo : 29696 ≤ i) (hhi : i < 29952) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 4 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_4_0 Data07.l_4_1 Data07.l_4_2 Data07.l_4_3 Data07.l_4_4 Data07.l_4_5 Data07.l_4_6 Data07.l_4_7 Data07.l_4_8 Data07.l_4_9 Data07.l_4_10 Data07.l_4_11 Data07.l_4_12 Data07.l_4_13 Data07.l_4_14 Data07.l_4_15 29696 q_4_0 q_4_1 q_4_2 q_4_3) i hlo hhi

private theorem q_5_0 : checkQuad64 checkIdx Data07.l_5_0 Data07.l_5_1 Data07.l_5_2 Data07.l_5_3 29952 = true := Eq.refl true
private theorem q_5_1 : checkQuad64 checkIdx Data07.l_5_4 Data07.l_5_5 Data07.l_5_6 Data07.l_5_7 30016 = true := Eq.refl true
private theorem q_5_2 : checkQuad64 checkIdx Data07.l_5_8 Data07.l_5_9 Data07.l_5_10 Data07.l_5_11 30080 = true := Eq.refl true
private theorem q_5_3 : checkQuad64 checkIdx Data07.l_5_12 Data07.l_5_13 Data07.l_5_14 Data07.l_5_15 30144 = true := Eq.refl true
theorem sub_5_ok (i : Nat) (hlo : 29952 ≤ i) (hhi : i < 30208) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 5 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_5_0 Data07.l_5_1 Data07.l_5_2 Data07.l_5_3 Data07.l_5_4 Data07.l_5_5 Data07.l_5_6 Data07.l_5_7 Data07.l_5_8 Data07.l_5_9 Data07.l_5_10 Data07.l_5_11 Data07.l_5_12 Data07.l_5_13 Data07.l_5_14 Data07.l_5_15 29952 q_5_0 q_5_1 q_5_2 q_5_3) i hlo hhi

private theorem q_6_0 : checkQuad64 checkIdx Data07.l_6_0 Data07.l_6_1 Data07.l_6_2 Data07.l_6_3 30208 = true := Eq.refl true
private theorem q_6_1 : checkQuad64 checkIdx Data07.l_6_4 Data07.l_6_5 Data07.l_6_6 Data07.l_6_7 30272 = true := Eq.refl true
private theorem q_6_2 : checkQuad64 checkIdx Data07.l_6_8 Data07.l_6_9 Data07.l_6_10 Data07.l_6_11 30336 = true := Eq.refl true
private theorem q_6_3 : checkQuad64 checkIdx Data07.l_6_12 Data07.l_6_13 Data07.l_6_14 Data07.l_6_15 30400 = true := Eq.refl true
theorem sub_6_ok (i : Nat) (hlo : 30208 ≤ i) (hhi : i < 30464) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 6 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_6_0 Data07.l_6_1 Data07.l_6_2 Data07.l_6_3 Data07.l_6_4 Data07.l_6_5 Data07.l_6_6 Data07.l_6_7 Data07.l_6_8 Data07.l_6_9 Data07.l_6_10 Data07.l_6_11 Data07.l_6_12 Data07.l_6_13 Data07.l_6_14 Data07.l_6_15 30208 q_6_0 q_6_1 q_6_2 q_6_3) i hlo hhi

private theorem q_7_0 : checkQuad64 checkIdx Data07.l_7_0 Data07.l_7_1 Data07.l_7_2 Data07.l_7_3 30464 = true := Eq.refl true
private theorem q_7_1 : checkQuad64 checkIdx Data07.l_7_4 Data07.l_7_5 Data07.l_7_6 Data07.l_7_7 30528 = true := Eq.refl true
private theorem q_7_2 : checkQuad64 checkIdx Data07.l_7_8 Data07.l_7_9 Data07.l_7_10 Data07.l_7_11 30592 = true := Eq.refl true
private theorem q_7_3 : checkQuad64 checkIdx Data07.l_7_12 Data07.l_7_13 Data07.l_7_14 Data07.l_7_15 30656 = true := Eq.refl true
theorem sub_7_ok (i : Nat) (hlo : 30464 ≤ i) (hhi : i < 30720) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 7 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_7_0 Data07.l_7_1 Data07.l_7_2 Data07.l_7_3 Data07.l_7_4 Data07.l_7_5 Data07.l_7_6 Data07.l_7_7 Data07.l_7_8 Data07.l_7_9 Data07.l_7_10 Data07.l_7_11 Data07.l_7_12 Data07.l_7_13 Data07.l_7_14 Data07.l_7_15 30464 q_7_0 q_7_1 q_7_2 q_7_3) i hlo hhi

private theorem q_8_0 : checkQuad64 checkIdx Data07.l_8_0 Data07.l_8_1 Data07.l_8_2 Data07.l_8_3 30720 = true := Eq.refl true
private theorem q_8_1 : checkQuad64 checkIdx Data07.l_8_4 Data07.l_8_5 Data07.l_8_6 Data07.l_8_7 30784 = true := Eq.refl true
private theorem q_8_2 : checkQuad64 checkIdx Data07.l_8_8 Data07.l_8_9 Data07.l_8_10 Data07.l_8_11 30848 = true := Eq.refl true
private theorem q_8_3 : checkQuad64 checkIdx Data07.l_8_12 Data07.l_8_13 Data07.l_8_14 Data07.l_8_15 30912 = true := Eq.refl true
theorem sub_8_ok (i : Nat) (hlo : 30720 ≤ i) (hhi : i < 30976) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 8 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_8_0 Data07.l_8_1 Data07.l_8_2 Data07.l_8_3 Data07.l_8_4 Data07.l_8_5 Data07.l_8_6 Data07.l_8_7 Data07.l_8_8 Data07.l_8_9 Data07.l_8_10 Data07.l_8_11 Data07.l_8_12 Data07.l_8_13 Data07.l_8_14 Data07.l_8_15 30720 q_8_0 q_8_1 q_8_2 q_8_3) i hlo hhi

private theorem q_9_0 : checkQuad64 checkIdx Data07.l_9_0 Data07.l_9_1 Data07.l_9_2 Data07.l_9_3 30976 = true := Eq.refl true
private theorem q_9_1 : checkQuad64 checkIdx Data07.l_9_4 Data07.l_9_5 Data07.l_9_6 Data07.l_9_7 31040 = true := Eq.refl true
private theorem q_9_2 : checkQuad64 checkIdx Data07.l_9_8 Data07.l_9_9 Data07.l_9_10 Data07.l_9_11 31104 = true := Eq.refl true
private theorem q_9_3 : checkQuad64 checkIdx Data07.l_9_12 Data07.l_9_13 Data07.l_9_14 Data07.l_9_15 31168 = true := Eq.refl true
theorem sub_9_ok (i : Nat) (hlo : 30976 ≤ i) (hhi : i < 31232) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 9 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_9_0 Data07.l_9_1 Data07.l_9_2 Data07.l_9_3 Data07.l_9_4 Data07.l_9_5 Data07.l_9_6 Data07.l_9_7 Data07.l_9_8 Data07.l_9_9 Data07.l_9_10 Data07.l_9_11 Data07.l_9_12 Data07.l_9_13 Data07.l_9_14 Data07.l_9_15 30976 q_9_0 q_9_1 q_9_2 q_9_3) i hlo hhi

private theorem q_10_0 : checkQuad64 checkIdx Data07.l_10_0 Data07.l_10_1 Data07.l_10_2 Data07.l_10_3 31232 = true := Eq.refl true
private theorem q_10_1 : checkQuad64 checkIdx Data07.l_10_4 Data07.l_10_5 Data07.l_10_6 Data07.l_10_7 31296 = true := Eq.refl true
private theorem q_10_2 : checkQuad64 checkIdx Data07.l_10_8 Data07.l_10_9 Data07.l_10_10 Data07.l_10_11 31360 = true := Eq.refl true
private theorem q_10_3 : checkQuad64 checkIdx Data07.l_10_12 Data07.l_10_13 Data07.l_10_14 Data07.l_10_15 31424 = true := Eq.refl true
theorem sub_10_ok (i : Nat) (hlo : 31232 ≤ i) (hhi : i < 31488) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 10 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_10_0 Data07.l_10_1 Data07.l_10_2 Data07.l_10_3 Data07.l_10_4 Data07.l_10_5 Data07.l_10_6 Data07.l_10_7 Data07.l_10_8 Data07.l_10_9 Data07.l_10_10 Data07.l_10_11 Data07.l_10_12 Data07.l_10_13 Data07.l_10_14 Data07.l_10_15 31232 q_10_0 q_10_1 q_10_2 q_10_3) i hlo hhi

private theorem q_11_0 : checkQuad64 checkIdx Data07.l_11_0 Data07.l_11_1 Data07.l_11_2 Data07.l_11_3 31488 = true := Eq.refl true
private theorem q_11_1 : checkQuad64 checkIdx Data07.l_11_4 Data07.l_11_5 Data07.l_11_6 Data07.l_11_7 31552 = true := Eq.refl true
private theorem q_11_2 : checkQuad64 checkIdx Data07.l_11_8 Data07.l_11_9 Data07.l_11_10 Data07.l_11_11 31616 = true := Eq.refl true
private theorem q_11_3 : checkQuad64 checkIdx Data07.l_11_12 Data07.l_11_13 Data07.l_11_14 Data07.l_11_15 31680 = true := Eq.refl true
theorem sub_11_ok (i : Nat) (hlo : 31488 ≤ i) (hhi : i < 31744) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 11 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_11_0 Data07.l_11_1 Data07.l_11_2 Data07.l_11_3 Data07.l_11_4 Data07.l_11_5 Data07.l_11_6 Data07.l_11_7 Data07.l_11_8 Data07.l_11_9 Data07.l_11_10 Data07.l_11_11 Data07.l_11_12 Data07.l_11_13 Data07.l_11_14 Data07.l_11_15 31488 q_11_0 q_11_1 q_11_2 q_11_3) i hlo hhi

private theorem q_12_0 : checkQuad64 checkIdx Data07.l_12_0 Data07.l_12_1 Data07.l_12_2 Data07.l_12_3 31744 = true := Eq.refl true
private theorem q_12_1 : checkQuad64 checkIdx Data07.l_12_4 Data07.l_12_5 Data07.l_12_6 Data07.l_12_7 31808 = true := Eq.refl true
private theorem q_12_2 : checkQuad64 checkIdx Data07.l_12_8 Data07.l_12_9 Data07.l_12_10 Data07.l_12_11 31872 = true := Eq.refl true
private theorem q_12_3 : checkQuad64 checkIdx Data07.l_12_12 Data07.l_12_13 Data07.l_12_14 Data07.l_12_15 31936 = true := Eq.refl true
theorem sub_12_ok (i : Nat) (hlo : 31744 ≤ i) (hhi : i < 32000) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 12 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_12_0 Data07.l_12_1 Data07.l_12_2 Data07.l_12_3 Data07.l_12_4 Data07.l_12_5 Data07.l_12_6 Data07.l_12_7 Data07.l_12_8 Data07.l_12_9 Data07.l_12_10 Data07.l_12_11 Data07.l_12_12 Data07.l_12_13 Data07.l_12_14 Data07.l_12_15 31744 q_12_0 q_12_1 q_12_2 q_12_3) i hlo hhi

private theorem q_13_0 : checkQuad64 checkIdx Data07.l_13_0 Data07.l_13_1 Data07.l_13_2 Data07.l_13_3 32000 = true := Eq.refl true
private theorem q_13_1 : checkQuad64 checkIdx Data07.l_13_4 Data07.l_13_5 Data07.l_13_6 Data07.l_13_7 32064 = true := Eq.refl true
private theorem q_13_2 : checkQuad64 checkIdx Data07.l_13_8 Data07.l_13_9 Data07.l_13_10 Data07.l_13_11 32128 = true := Eq.refl true
private theorem q_13_3 : checkQuad64 checkIdx Data07.l_13_12 Data07.l_13_13 Data07.l_13_14 Data07.l_13_15 32192 = true := Eq.refl true
theorem sub_13_ok (i : Nat) (hlo : 32000 ≤ i) (hhi : i < 32256) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 13 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_13_0 Data07.l_13_1 Data07.l_13_2 Data07.l_13_3 Data07.l_13_4 Data07.l_13_5 Data07.l_13_6 Data07.l_13_7 Data07.l_13_8 Data07.l_13_9 Data07.l_13_10 Data07.l_13_11 Data07.l_13_12 Data07.l_13_13 Data07.l_13_14 Data07.l_13_15 32000 q_13_0 q_13_1 q_13_2 q_13_3) i hlo hhi

private theorem q_14_0 : checkQuad64 checkIdx Data07.l_14_0 Data07.l_14_1 Data07.l_14_2 Data07.l_14_3 32256 = true := Eq.refl true
private theorem q_14_1 : checkQuad64 checkIdx Data07.l_14_4 Data07.l_14_5 Data07.l_14_6 Data07.l_14_7 32320 = true := Eq.refl true
private theorem q_14_2 : checkQuad64 checkIdx Data07.l_14_8 Data07.l_14_9 Data07.l_14_10 Data07.l_14_11 32384 = true := Eq.refl true
private theorem q_14_3 : checkQuad64 checkIdx Data07.l_14_12 Data07.l_14_13 Data07.l_14_14 Data07.l_14_15 32448 = true := Eq.refl true
theorem sub_14_ok (i : Nat) (hlo : 32256 ≤ i) (hhi : i < 32512) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 14 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_14_0 Data07.l_14_1 Data07.l_14_2 Data07.l_14_3 Data07.l_14_4 Data07.l_14_5 Data07.l_14_6 Data07.l_14_7 Data07.l_14_8 Data07.l_14_9 Data07.l_14_10 Data07.l_14_11 Data07.l_14_12 Data07.l_14_13 Data07.l_14_14 Data07.l_14_15 32256 q_14_0 q_14_1 q_14_2 q_14_3) i hlo hhi

private theorem q_15_0 : checkQuad64 checkIdx Data07.l_15_0 Data07.l_15_1 Data07.l_15_2 Data07.l_15_3 32512 = true := Eq.refl true
private theorem q_15_1 : checkQuad64 checkIdx Data07.l_15_4 Data07.l_15_5 Data07.l_15_6 Data07.l_15_7 32576 = true := Eq.refl true
private theorem q_15_2 : checkQuad64 checkIdx Data07.l_15_8 Data07.l_15_9 Data07.l_15_10 Data07.l_15_11 32640 = true := Eq.refl true
private theorem q_15_3 : checkQuad64 checkIdx Data07.l_15_12 Data07.l_15_13 Data07.l_15_14 Data07.l_15_15 32704 = true := Eq.refl true
theorem sub_15_ok (i : Nat) (hlo : 32512 ≤ i) (hhi : i < 32768) : checkIdx i (rowAt i) = true := by
  exact table64K_of_sub256 checkIdx rowTable 7 15 (by decide) (by decide) (sub256_of_quads checkIdx Data07.l_15_0 Data07.l_15_1 Data07.l_15_2 Data07.l_15_3 Data07.l_15_4 Data07.l_15_5 Data07.l_15_6 Data07.l_15_7 Data07.l_15_8 Data07.l_15_9 Data07.l_15_10 Data07.l_15_11 Data07.l_15_12 Data07.l_15_13 Data07.l_15_14 Data07.l_15_15 32512 q_15_0 q_15_1 q_15_2 q_15_3) i hlo hhi

theorem block_ok (i : Nat) (hlo : 28672 ≤ i) (hhi : i < 32768) : checkIdx i (rowAt i) = true := by
  apply block4K_of_subs checkIdx rowTable 7 _ i hlo hhi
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

end C91a.Check07
