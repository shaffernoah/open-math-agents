import OMAReductions.R_oeis_a370394_R1

/-!
For n = 9 (mod 54), 24 of the 27 subclasses modulo 1458 drop below n
within ten iterations. Split the remaining three classes into independent
descent goals. This is a refinement of the existing affine-iteration reduction.
-/

namespace OMA.R_oeis_a370394_R1_H1_R1
open OMA.S_oeis_a370394

lemma step_affine (x y : ℕ)
    (h : (x % 2 = 1 ∧ y = 5*x+1) ∨ (x%2=0 ∧ y=x/3)) : f x=y := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · simp [f,h]
  · simp [f,h]

lemma piece9 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 9) < (1458 * t + 9) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 9) (7290 * t + 46) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 46) (2430 * t + 15) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 15) (12150 * t + 76) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 76) (4050 * t + 25) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 25) (20250 * t + 126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 126) (6750 * t + 42) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 42) (2250 * t + 14) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 14) (750 * t + 4) (by right; constructor <;> omega)]
  omega

lemma piece63 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 63) < (1458 * t + 63) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 63) (7290 * t + 316) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 316) (2430 * t + 105) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 105) (12150 * t + 526) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 526) (4050 * t + 175) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 175) (20250 * t + 876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 876) (6750 * t + 292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 292) (2250 * t + 97) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 97) (11250 * t + 486) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 486) (3750 * t + 162) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 162) (1250 * t + 54) (by right; constructor <;> omega)]
  omega

lemma piece117 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 117) < (1458 * t + 117) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 117) (7290 * t + 586) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 586) (2430 * t + 195) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 195) (12150 * t + 976) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 976) (4050 * t + 325) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 325) (20250 * t + 1626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 1626) (6750 * t + 542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 542) (2250 * t + 180) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 180) (750 * t + 60) (by right; constructor <;> omega)]
  omega

lemma piece171 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 171) < (1458 * t + 171) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 171) (7290 * t + 856) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 856) (2430 * t + 285) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 285) (12150 * t + 1426) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 1426) (4050 * t + 475) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 475) (20250 * t + 2376) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 2376) (6750 * t + 792) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 792) (2250 * t + 264) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 264) (750 * t + 88) (by right; constructor <;> omega)]
  omega

lemma piece225 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 225) < (1458 * t + 225) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 225) (7290 * t + 1126) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 1126) (2430 * t + 375) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 375) (12150 * t + 1876) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 1876) (4050 * t + 625) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 625) (20250 * t + 3126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 3126) (6750 * t + 1042) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 1042) (2250 * t + 347) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 347) (11250 * t + 1736) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 1736) (3750 * t + 578) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 578) (1250 * t + 192) (by right; constructor <;> omega)]
  omega

lemma piece279 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 279) < (1458 * t + 279) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 279) (7290 * t + 1396) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 1396) (2430 * t + 465) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 465) (12150 * t + 2326) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 2326) (4050 * t + 775) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 775) (20250 * t + 3876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 3876) (6750 * t + 1292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 1292) (2250 * t + 430) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 430) (750 * t + 143) (by right; constructor <;> omega)]
  omega

lemma piece333 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 333) < (1458 * t + 333) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 333) (7290 * t + 1666) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 1666) (2430 * t + 555) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 555) (12150 * t + 2776) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 2776) (4050 * t + 925) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 925) (20250 * t + 4626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 4626) (6750 * t + 1542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 1542) (2250 * t + 514) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 514) (750 * t + 171) (by right; constructor <;> omega)]
  omega

lemma piece441 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 441) < (1458 * t + 441) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 441) (7290 * t + 2206) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 2206) (2430 * t + 735) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 735) (12150 * t + 3676) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 3676) (4050 * t + 1225) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1225) (20250 * t + 6126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 6126) (6750 * t + 2042) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 2042) (2250 * t + 680) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 680) (750 * t + 226) (by right; constructor <;> omega)]
  omega

lemma piece495 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 495) < (1458 * t + 495) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 495) (7290 * t + 2476) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 2476) (2430 * t + 825) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 825) (12150 * t + 4126) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 4126) (4050 * t + 1375) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1375) (20250 * t + 6876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 6876) (6750 * t + 2292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 2292) (2250 * t + 764) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 764) (750 * t + 254) (by right; constructor <;> omega)]
  omega

lemma piece549 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 549) < (1458 * t + 549) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 549) (7290 * t + 2746) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 2746) (2430 * t + 915) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 915) (12150 * t + 4576) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 4576) (4050 * t + 1525) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1525) (20250 * t + 7626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 7626) (6750 * t + 2542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 2542) (2250 * t + 847) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 847) (11250 * t + 4236) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 4236) (3750 * t + 1412) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 1412) (1250 * t + 470) (by right; constructor <;> omega)]
  omega

lemma piece603 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 603) < (1458 * t + 603) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 603) (7290 * t + 3016) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 3016) (2430 * t + 1005) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1005) (12150 * t + 5026) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 5026) (4050 * t + 1675) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1675) (20250 * t + 8376) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 8376) (6750 * t + 2792) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 2792) (2250 * t + 930) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 930) (750 * t + 310) (by right; constructor <;> omega)]
  omega

lemma piece657 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 657) < (1458 * t + 657) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 657) (7290 * t + 3286) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 3286) (2430 * t + 1095) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1095) (12150 * t + 5476) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 5476) (4050 * t + 1825) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1825) (20250 * t + 9126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 9126) (6750 * t + 3042) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 3042) (2250 * t + 1014) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1014) (750 * t + 338) (by right; constructor <;> omega)]
  omega

lemma piece711 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 711) < (1458 * t + 711) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 711) (7290 * t + 3556) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 3556) (2430 * t + 1185) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1185) (12150 * t + 5926) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 5926) (4050 * t + 1975) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 1975) (20250 * t + 9876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 9876) (6750 * t + 3292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 3292) (2250 * t + 1097) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1097) (11250 * t + 5486) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 5486) (3750 * t + 1828) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 1828) (1250 * t + 609) (by right; constructor <;> omega)]
  omega

lemma piece765 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 765) < (1458 * t + 765) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 765) (7290 * t + 3826) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 3826) (2430 * t + 1275) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1275) (12150 * t + 6376) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 6376) (4050 * t + 2125) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 2125) (20250 * t + 10626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 10626) (6750 * t + 3542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 3542) (2250 * t + 1180) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1180) (750 * t + 393) (by right; constructor <;> omega)]
  omega

lemma piece819 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 819) < (1458 * t + 819) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 819) (7290 * t + 4096) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 4096) (2430 * t + 1365) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1365) (12150 * t + 6826) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 6826) (4050 * t + 2275) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 2275) (20250 * t + 11376) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 11376) (6750 * t + 3792) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 3792) (2250 * t + 1264) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1264) (750 * t + 421) (by right; constructor <;> omega)]
  omega

lemma piece927 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 927) < (1458 * t + 927) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 927) (7290 * t + 4636) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 4636) (2430 * t + 1545) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1545) (12150 * t + 7726) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 7726) (4050 * t + 2575) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 2575) (20250 * t + 12876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 12876) (6750 * t + 4292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 4292) (2250 * t + 1430) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1430) (750 * t + 476) (by right; constructor <;> omega)]
  omega

lemma piece981 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 981) < (1458 * t + 981) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 981) (7290 * t + 4906) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 4906) (2430 * t + 1635) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1635) (12150 * t + 8176) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 8176) (4050 * t + 2725) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 2725) (20250 * t + 13626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 13626) (6750 * t + 4542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 4542) (2250 * t + 1514) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1514) (750 * t + 504) (by right; constructor <;> omega)]
  omega

lemma piece1035 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1035) < (1458 * t + 1035) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1035) (7290 * t + 5176) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 5176) (2430 * t + 1725) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1725) (12150 * t + 8626) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 8626) (4050 * t + 2875) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 2875) (20250 * t + 14376) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 14376) (6750 * t + 4792) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 4792) (2250 * t + 1597) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1597) (11250 * t + 7986) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 7986) (3750 * t + 2662) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 2662) (1250 * t + 887) (by right; constructor <;> omega)]
  omega

lemma piece1089 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1089) < (1458 * t + 1089) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1089) (7290 * t + 5446) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 5446) (2430 * t + 1815) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1815) (12150 * t + 9076) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 9076) (4050 * t + 3025) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3025) (20250 * t + 15126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 15126) (6750 * t + 5042) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 5042) (2250 * t + 1680) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1680) (750 * t + 560) (by right; constructor <;> omega)]
  omega

lemma piece1143 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1143) < (1458 * t + 1143) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1143) (7290 * t + 5716) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 5716) (2430 * t + 1905) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1905) (12150 * t + 9526) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 9526) (4050 * t + 3175) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3175) (20250 * t + 15876) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 15876) (6750 * t + 5292) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 5292) (2250 * t + 1764) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1764) (750 * t + 588) (by right; constructor <;> omega)]
  omega

lemma piece1197 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1197) < (1458 * t + 1197) := by
  refine ⟨10, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1197) (7290 * t + 5986) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 5986) (2430 * t + 1995) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 1995) (12150 * t + 9976) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 9976) (4050 * t + 3325) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3325) (20250 * t + 16626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 16626) (6750 * t + 5542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 5542) (2250 * t + 1847) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1847) (11250 * t + 9236) (by left; constructor <;> omega)]
  rw [step_affine (11250 * t + 9236) (3750 * t + 3078) (by right; constructor <;> omega)]
  rw [step_affine (3750 * t + 3078) (1250 * t + 1026) (by right; constructor <;> omega)]
  omega

lemma piece1251 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1251) < (1458 * t + 1251) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1251) (7290 * t + 6256) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 6256) (2430 * t + 2085) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 2085) (12150 * t + 10426) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 10426) (4050 * t + 3475) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3475) (20250 * t + 17376) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 17376) (6750 * t + 5792) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 5792) (2250 * t + 1930) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 1930) (750 * t + 643) (by right; constructor <;> omega)]
  omega

lemma piece1305 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1305) < (1458 * t + 1305) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1305) (7290 * t + 6526) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 6526) (2430 * t + 2175) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 2175) (12150 * t + 10876) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 10876) (4050 * t + 3625) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3625) (20250 * t + 18126) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 18126) (6750 * t + 6042) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 6042) (2250 * t + 2014) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 2014) (750 * t + 671) (by right; constructor <;> omega)]
  omega

lemma piece1413 (t : Nat) : ∃ k : Nat, k ≤ 10 ∧ f^[k] (1458 * t + 1413) < (1458 * t + 1413) := by
  refine ⟨8, by decide, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_affine (1458 * t + 1413) (7290 * t + 7066) (by left; constructor <;> omega)]
  rw [step_affine (7290 * t + 7066) (2430 * t + 2355) (by right; constructor <;> omega)]
  rw [step_affine (2430 * t + 2355) (12150 * t + 11776) (by left; constructor <;> omega)]
  rw [step_affine (12150 * t + 11776) (4050 * t + 3925) (by right; constructor <;> omega)]
  rw [step_affine (4050 * t + 3925) (20250 * t + 19626) (by left; constructor <;> omega)]
  rw [step_affine (20250 * t + 19626) (6750 * t + 6542) (by right; constructor <;> omega)]
  rw [step_affine (6750 * t + 6542) (2250 * t + 2180) (by right; constructor <;> omega)]
  rw [step_affine (2250 * t + 2180) (750 * t + 726) (by right; constructor <;> omega)]
  omega

def H1 : Prop := ∀ n : ℕ, n % 1458 = 387 → ∃ k : ℕ, f^[k] n < n

def H2 : Prop := ∀ n : ℕ, n % 1458 = 873 → ∃ k : ℕ, f^[k] n < n

def H3 : Prop := ∀ n : ℕ, n % 1458 = 1359 → ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1.H1 := by
  intro h1 h2 h3 n hn
  let s := n / 54
  have hs : s % 27 < 27 := Nat.mod_lt _ (by decide)
  have hbase : n = 54 * s + 9 := by dsimp [s]; omega
  have hd := Nat.mod_add_div s 27
  have hcases : s % 27 = 0 ∨ s % 27 = 1 ∨ s % 27 = 2 ∨ s % 27 = 3 ∨ s % 27 = 4 ∨ s % 27 = 5 ∨ s % 27 = 6 ∨ s % 27 = 7 ∨ s % 27 = 8 ∨ s % 27 = 9 ∨ s % 27 = 10 ∨ s % 27 = 11 ∨ s % 27 = 12 ∨ s % 27 = 13 ∨ s % 27 = 14 ∨ s % 27 = 15 ∨ s % 27 = 16 ∨ s % 27 = 17 ∨ s % 27 = 18 ∨ s % 27 = 19 ∨ s % 27 = 20 ∨ s % 27 = 21 ∨ s % 27 = 22 ∨ s % 27 = 23 ∨ s % 27 = 24 ∨ s % 27 = 25 ∨ s % 27 = 26 := by omega
  rcases hcases with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
  · have hval : n = 1458 * (s / 27) + 9 := by omega
    obtain ⟨k, _, hk⟩ := piece9 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 63 := by omega
    obtain ⟨k, _, hk⟩ := piece63 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 117 := by omega
    obtain ⟨k, _, hk⟩ := piece117 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 171 := by omega
    obtain ⟨k, _, hk⟩ := piece171 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 225 := by omega
    obtain ⟨k, _, hk⟩ := piece225 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 279 := by omega
    obtain ⟨k, _, hk⟩ := piece279 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 333 := by omega
    obtain ⟨k, _, hk⟩ := piece333 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 387 := by omega
    exact h1 n (by rw [hval]; omega)
  · have hval : n = 1458 * (s / 27) + 441 := by omega
    obtain ⟨k, _, hk⟩ := piece441 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 495 := by omega
    obtain ⟨k, _, hk⟩ := piece495 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 549 := by omega
    obtain ⟨k, _, hk⟩ := piece549 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 603 := by omega
    obtain ⟨k, _, hk⟩ := piece603 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 657 := by omega
    obtain ⟨k, _, hk⟩ := piece657 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 711 := by omega
    obtain ⟨k, _, hk⟩ := piece711 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 765 := by omega
    obtain ⟨k, _, hk⟩ := piece765 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 819 := by omega
    obtain ⟨k, _, hk⟩ := piece819 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 873 := by omega
    exact h2 n (by rw [hval]; omega)
  · have hval : n = 1458 * (s / 27) + 927 := by omega
    obtain ⟨k, _, hk⟩ := piece927 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 981 := by omega
    obtain ⟨k, _, hk⟩ := piece981 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1035 := by omega
    obtain ⟨k, _, hk⟩ := piece1035 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1089 := by omega
    obtain ⟨k, _, hk⟩ := piece1089 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1143 := by omega
    obtain ⟨k, _, hk⟩ := piece1143 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1197 := by omega
    obtain ⟨k, _, hk⟩ := piece1197 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1251 := by omega
    obtain ⟨k, _, hk⟩ := piece1251 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1305 := by omega
    obtain ⟨k, _, hk⟩ := piece1305 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩
  · have hval : n = 1458 * (s / 27) + 1359 := by omega
    exact h3 n (by rw [hval]; omega)
  · have hval : n = 1458 * (s / 27) + 1413 := by omega
    obtain ⟨k, _, hk⟩ := piece1413 (s / 27)
    exact ⟨k, by rw [hval]; exact hk⟩

end OMA.R_oeis_a370394_R1_H1_R1
