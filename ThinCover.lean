module

public import SmallFactors

@[expose] public section

/-! A smaller list of positions to be covered by the prime pools.
Write 4s - 1 = p v with p > z an inert prime. If there is no obstruction
at a prime at most z, the odd cofactor v must be a sum of two squares. -/

open Finset Filter
noncomputable section
namespace ExactGaps.Fixed

def shortList (z k : ℕ) : Finset ℕ :=
  let F := fun v : ℕ => ((range (4*k*z/v+1)).filter Nat.Prime).image
    (fun p => (p*v+1)/4)
  ((oddNorms (4*k)).biUnion F).filter (fun s => 0 < s ∧ s < k*z)

theorem shortList_small {z k n s : ℕ} (hk : 4*k ≤ z)
    (hm : 4*n ≡ 1 [MOD modulus z]) (hs : s ∈ Ico 1 (k*z)) (hsn : s ≤ n)
    (hleft : s ∉ shortList z k) : ¬ TwoSquares (n-s) := by
  obtain ⟨hs1,hs2⟩ := mem_Ico.mp hs
  have hbound : 4*(k*z) ≤ z^2 := by
    rw [←mul_assoc,sq]; exact Nat.mul_le_mul_right _ hk
  have step (p e : ℕ) (hp : Inert p) (he : Odd e) (ho : ExactOrder p e (4*s-1))
      (hz : p ≤ z) : ¬ TwoSquares (n-s) := by
    have hf := modulus_lock hp hz (by omega) (by omega) ho
    have hcong := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4*n)).mp hm.symm
    apply obstruction hp he
    apply transfer hp ho
    rw [show 4*(n-s)+(4*s-1) = 4*n-1 by omega]
    exact hf.trans hcong
  obtain ⟨p,e,hp,he,ho⟩ := odd_inert_divisor (r := 4*s-1) (by omega)
  by_cases hpz : p ≤ z
  · exact step p e hp he ho hpz
  have hl := lt_of_not_ge hpz
  obtain ⟨v,hv⟩ := (dvd_pow_self p (by obtain ⟨a, ha⟩ := he; omega : e ≠ 0)).trans ho.1
  have hvp : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    rw [this,mul_zero] at hv
    omega
  have hvle : v ≤ 4*k := by
    by_contra! h
    have : 4*k*z < v*p := lt_of_le_of_lt (Nat.mul_le_mul_right z h.le)
      (Nat.mul_lt_mul_of_pos_left hl hvp)
    rw [mul_comm v p,mul_assoc 4 k z] at this
    omega
  have hodd : Odd v := by
    by_contra heven
    have hh : Even v := not_not.mp (mt Nat.not_even_iff_odd.mp heven)
    have hd : 2 ∣ 4*s-1 := hv.symm ▸ dvd_mul_of_dvd_right (even_iff_two_dvd.mp hh) p
    omega
  have hvnot : ¬ TwoSquares v := by
    intro ht
    apply hleft
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,mem_oddNorms.mpr ⟨⟨hvp,hvle⟩,hodd,ht⟩,
      mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr ?_,hp.1⟩,?_⟩⟩,hs1,hs2⟩
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le hvp).mpr
      rw [mul_assoc 4 k z]
      omega
    · omega
  have hf : ¬ ∀ q ∈ v.primeFactors, q % 4 = 3 → Even (padicValNat q v) :=
    fun H => hvnot (Nat.eq_sq_add_sq_iff.mpr H)
  push Not at hf
  obtain ⟨q,hq,hmod,hqodd⟩ := hf
  obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hqz : q ≤ z := (Nat.le_of_dvd hvp hqd).trans (hvle.trans hk)
  have hqp' : ¬q ∣ p := fun h => (by have := (Nat.prime_dvd_prime_iff_eq hqp hp.1).mp h; omega)
  have hval : (4*s-1).factorization q = padicValNat q v := by
    rw [hv,Nat.factorization_mul hp.1.ne_zero hvp.ne',Finsupp.add_apply,
       Nat.factorization_eq_zero_of_not_dvd hqp',zero_add,Nat.factorization_def v hqp,Nat.padicValNat_def]
  have hodd' : Odd ((4*s-1).factorization q) := hval.symm ▸ hqodd
  exact step q _ ⟨hqp,hmod⟩ hodd'
    ⟨Nat.ordProj_dvd _ _, Nat.pow_succ_factorization_not_dvd (by omega) hqp⟩ hqz

def coverSize (k : ℕ) : ℝ := k * Real.sqrt (1 + 2 * Real.log (4*k:ℕ))

lemma coverSize_ge (k : ℕ) : (k:ℝ) ≤ coverSize k := by
  have h := Real.log_natCast_nonneg (4*k)
  have h₁ : (1:ℝ) ≤ Real.sqrt (1 + 2 * Real.log (4*k:ℕ)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact le_mul_of_one_le_right (Nat.cast_nonneg k) h₁

theorem shortList_cost {k z : ℕ} (hk : 0 < k) (hz : 1 ≤ z)
    (hc : ∀ m : ℕ, z ≤ m → (m.primeCounting : ℝ) * Real.log m ≤ 4*m) :
    ((shortList z k).card : ℝ) * Real.log z ≤ 32 * coverSize k * z := by
  let F := fun v : ℕ => ((range (4*k*z/v+1)).filter Nat.Prime).image
    (fun p => (p*v+1)/4)
  let V := oddNorms (4*k)
  have hcard : (shortList z k).card ≤ ∑ v ∈ V, (4*k*z/v).primeCounting := by
    apply le_trans (card_le_card (filter_subset _ (V.biUnion F)))
    apply le_trans card_biUnion_le
    refine sum_le_sum fun v _ => ?_
    have hp : ((range (4*k*z/v+1)).filter Nat.Prime).card = (4*k*z/v).primeCounting :=
      (Nat.count_eq_card_filter_range Nat.Prime _).symm
    exact card_image_le.trans hp.le
  have hcard' : ((shortList z k).card : ℝ) ≤ ∑ v ∈ V, ((4*k*z/v).primeCounting:ℝ) := by
    exact_mod_cast hcard
  have hterm (v : ℕ) (hv : v ∈ V) :
      ((4*k*z/v).primeCounting:ℝ) * Real.log z ≤
      (16*k*z:ℝ) * (1/(v:ℝ)) := by
    obtain ⟨hv₁,hv₂⟩ := (mem_oddNorms.mp hv).1
    have hlo : z ≤ 4*k*z/v := (Nat.le_div_iff_mul_le hv₁).mpr
      (by rw [mul_comm z v]; exact Nat.mul_le_mul_right _ hv₂)
    have hlog := Real.log_le_log (by positivity : 0 < (z:ℝ))
      (by exact_mod_cast hlo : (z:ℝ) ≤ ((4*k*z/v:ℕ):ℝ))
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (4*k*z/v).primeCounting)
      _ ≤ _ := hc _ hlo
      _ ≤ 4 * (↑(4*k*z:ℕ) / (v:ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
      _ = _ := by push_cast; ring
  calc
    _ ≤ (∑ v ∈ V, ((4*k*z/v).primeCounting:ℝ)) * Real.log z :=
          mul_le_mul_of_nonneg_right hcard' (Real.log_natCast_nonneg _)
    _ = _ := sum_mul _ _ _
    _ ≤ ∑ v ∈ V, (16*k*z:ℝ) * (1/(v:ℝ)) := sum_le_sum hterm
    _ = (16*k*z:ℝ) * (∑ v ∈ V, 1/(v:ℝ)) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (oddNorms_harmonic (by omega : 0 < 4*k))
      (show (0:ℝ) ≤ 16*k*z by positivity)
    _ = _ := by unfold coverSize; ring

end ExactGaps.Fixed
end

#print axioms ExactGaps.Fixed.shortList_small
#print axioms ExactGaps.Fixed.shortList_cost
