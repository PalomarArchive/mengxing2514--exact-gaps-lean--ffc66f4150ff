module

public import FixedCover

@[expose] public section

/-! A supply of sum-of-two-square anchors.
This is the split-prime version of FCPrime.window and FCPrime.manyInert.
The sign of the character is reversed in the comparison. -/

open Finset Filter
noncomputable section
namespace ExactGaps.Fixed
open scoped ArithmeticFunction

def SplitPrime (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1

def splitBin (A N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc A N).filter SplitPrime

lemma splitBin_mem {A N p : ℕ} :
    p ∈ splitBin A N ↔ (A < p ∧ p ≤ N) ∧ SplitPrime p := by
  classical
  simp [splitBin]

lemma split_window {A N : ℕ} (ha : 4 ≤ A) (hn : A ≤ N) :
    (∑ d ∈ Ioc 0 N, Λ d / d) - (∑ d ∈ Ioc 0 A, Λ d / d) ≤
       48 + (4 * Real.sqrt N + 2 * (splitBin A N).card) * Real.log N / A := by
  classical
  let f := fun d : ℕ => -(ch d * Λ d / d)
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  have hchi : ∑ d ∈ Ioc A N, f d ≤ 48 := by
    have he := sum_Ioc_consecutive (fun d : ℕ => ch d * Λ d / d) (Nat.zero_le A) hn
    have h1 := (abs_le.mp (chiMean ha)).2
    have h2 := (abs_le.mp (chiMean (ha.trans hn))).1
    unfold f
    rw [sum_neg_distrib]
    linarith
  have he : ∑ d ∈ (Ioc A N).filter (fun d => ¬d.Prime), Λ d ≤ 2 * Real.sqrt N * Real.log N := by
    have hh := Chebyshev.psi_sub_theta_le
      (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hh
    apply le_trans _ hh
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
    intro i hi
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨⟨lt_trans (by omega) hi.1.1,hi.1.2⟩,hi.2⟩
  let err := fun (d : ℕ) => (if ¬d.Prime then Λ d else 0) +
    (if SplitPrime d then Real.log N else 0)
  have hsum : ∑ d ∈ Ioc A N, err d ≤
      2 * Real.sqrt N * Real.log N + (splitBin A N).card * Real.log N := by
    simp only [err, sum_add_distrib, ← sum_filter]
    exact add_le_add he (by simp [splitBin])
  have hp : ∀ d ∈ Ioc A N, Λ d / d ≤ f d + 2 * err d / A := by
    intro d hd
    obtain ⟨had,hdn⟩ := mem_Ioc.mp hd
    have hd' : (A:ℝ) ≤ d := by exact_mod_cast had.le
    have hnn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have h : Λ d + ch d * Λ d ≤ 2 * err d := by
      by_cases hprime : d.Prime
      · have hodd := hprime.odd_of_ne_two (by omega)
        have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨k,hk⟩ := hodd; omega
        have hlog := (ArithmeticFunction.vonMangoldt_le_log (n := d)).trans
          (Real.log_le_log (by linarith : (0:ℝ) < d) (by exact_mod_cast hdn : (d:ℝ) ≤ N))
        rcases hmod with h|h <;> norm_num [ch,h,err,SplitPrime,hprime]; linarith
      · simp [err,SplitPrime,hprime]
        nlinarith [(abs_le.mp (ch_abs d)).2]
    unfold f
    rw [← sub_le_iff_le_add', sub_neg_eq_add, ← add_div]
    exact div_le_div₀ (by unfold err; split_ifs <;> positivity) h hA hd'
  rw [← sum_Ioc_consecutive _ (Nat.zero_le A) hn,add_sub_cancel_left]
  apply le_trans (sum_le_sum hp)
  rw [sum_add_distrib,←sum_div,←mul_sum]
  exact add_le_add hchi (div_le_div_of_nonneg_right
    (by linarith only [hsum]) hA.le)

/-- There are enough split primes even in power windows with endpoints as
close on the logarithmic scale as desired. -/
lemma manySplit {W r : ℕ} (hr : 2 ≤ r) (hw : 100 * (r+4) ≤ W)
    (hlog : 256 ≤ Real.log W) :
    W ^ r ≤ (splitBin (W ^ (r+2)) (W ^ (r+4))).card := by
  let A := W ^ (r+2)
  let H := W ^ (r+3)
  let N := W ^ (r+4)
  have hW : 0 < W := by omega
  have hWW : 1 ≤ (W:ℝ) := by exact_mod_cast hW
  have hw' : 100 * ((r:ℝ)+4) ≤ W := by exact_mod_cast hw
  have ha : 4 ≤ A := by
    exact le_trans (show 4 ≤ W by omega) (Nat.le_self_pow (by omega : r+2 ≠ 0) _)
  have hah : A ≤ H := Nat.pow_le_pow_right hW (by omega)
  have hhn : H ≤ N := Nat.pow_le_pow_right hW (by omega)
  have hn := hah.trans hhn
  have hN : (N:ℝ) = H * (W:ℝ) := by rw [show N = H*W by exact pow_succ W (r+3)]; norm_cast
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le hA (by exact_mod_cast hah)
  have hNp : 0 < (N:ℝ) := lt_of_lt_of_le hA (by exact_mod_cast hn)
  have hln : 0 ≤ Real.log W := by linarith
  have hlA : Real.log A = ((r:ℝ)+2) * Real.log W := by simp [A,Real.log_pow]
  have hlH : Real.log H = ((r:ℝ)+3) * Real.log W := by simp [H,Real.log_pow]
  have hlN : Real.log N = ((r:ℝ)+4) * Real.log W := by simp [N,Real.log_pow]
  have low : ((r:ℝ) + 3 - 1/4) * Real.log W ≤ ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [← mul_le_mul_iff_left₀ hNp]
    refine le_trans ?_ (totalLower (by omega : 0 < H) hhn)
    rw [hN,hlH]
    have hh : (r:ℝ)+3 ≤ (W:ℝ)/4 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hH.le hln)]
  have sq : Real.sqrt N * W ≤ (A:ℝ) := by
    apply le_of_sq_le_sq _ hA.le
    rw [mul_pow,Real.sq_sqrt hNp.le]
    exact_mod_cast (show N * W^2 ≤ A^2 by
      unfold N A
      rw [←pow_add,←pow_mul]
      apply Nat.pow_le_pow_right hW; omega)
  by_contra! h
  have hcard : ((splitBin A N).card:ℝ) * W ≤ A := by
    exact_mod_cast (show (splitBin A N).card * W ≤ A by
      apply le_trans (Nat.mul_le_mul_right W (le_of_lt h))
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hW (by omega))
  have ub : (4 * Real.sqrt N + 2 * (splitBin A N).card) * Real.log N / A ≤
      Real.log W / 4 := by
    rw [div_le_iff₀ hA,hlN]
    have hterm : (4 * Real.sqrt N + 2 * (splitBin A N).card) * ((r:ℝ)+4) ≤ A / (4:ℝ) := by
      have nonneg : 0 ≤ 4 * Real.sqrt N + 2 * (splitBin A N).card := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hw' nonneg,sq,hcard,hA]
    linarith only [mul_le_mul_of_nonneg_right hterm hln]
  linarith only [totalUpper (show 0 < A by omega),low,hlA,split_window ha hn,ub,hlog]

end ExactGaps.Fixed
end
