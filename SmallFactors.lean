module

public import FixedCover

@[expose] public section

/-! A half-dimensional bound for the harmonic weight of odd sums of two squares.
The character and its cancellation on intervals are those of FCPrime. -/
open Finset Filter
open scoped ArithmeticFunction
noncomputable section
namespace ExactGaps.Fixed

lemma recip_bound {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Ioc 0 n, 1 / (m:ℝ) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div hn'.ne' (by positivity)] at h
    have he : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by
      rw [← add_div,div_self (by positivity)]
    rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    linarith only [ih,h,he]

lemma square_recip_bound (n : ℕ) :
    ∑ m ∈ Ioc 0 n, 1 / (m:ℝ)^2 ≤ 2 := by
  have h : ∑ m ∈ Ioc 0 n, 1 / (m:ℝ)^2 ≤ 2 - 2 / (n+1:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
      have h : 1 / ((n:ℝ)+1)^2 ≤ 2 / ((n:ℝ)+1) - 2 / ((n:ℝ)+1+1) := by
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
  exact h.trans (sub_le_self _ (by positivity))

def divisorChar (n : ℕ) := ∑ d ∈ n.divisors, ch d

lemma divisorChar_nonneg (n : ℕ) : 0 ≤ divisorChar n := by
  let f : ArithmeticFunction ℝ := ⟨ch,by norm_num [ch]⟩
  have hf : f.IsMultiplicative := ⟨by change ch 1 = 1; norm_num [ch],
    fun {m n} _ => ch_mul m n⟩
  have hh (m : ℕ) : divisorChar m = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) m := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [divisorChar]
  | one => norm_num [divisorChar,ch]
  | coprime a b _ _ hab h₁ h₂ =>
    rw [hh, (hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime hab,
      ← hh,← hh]
    exact mul_nonneg h₁ h₂
  | prime_pow p k hp _ =>
    rw [divisorChar, Nat.sum_divisors_prime_pow hp]
    have hpw (j : ℕ) : ch (p^j) = ch p ^ j := by
      induction j with
      | zero => norm_num [ch]
      | succ j ih => rw [pow_succ,ch_mul,ih,pow_succ]
    simp_rw [hpw]
    by_cases h : 0 ≤ ch p
    · exact sum_nonneg (fun i _ => pow_nonneg h i)
    have hc : ch p = -1 := by unfold ch at *; split_ifs at * <;> linarith
    have hsum (j : ℕ) : 0 ≤ ∑ i ∈ range j, ch p ^ i ∧ ∑ i ∈ range j, ch p ^ i ≤ 1 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ']
        simp only [pow_succ,← sum_mul,pow_zero]
        rw [hc] at *
        constructor <;> linarith
    exact (hsum (k+1)).1

/-- A divisor convolution regrouped by the complementary divisor. -/
lemma divisorChar_sum (N : ℕ) :
    ∑ n ∈ Ioc 0 N, divisorChar n / n =
    ∑ m ∈ Ioc 0 N, chiSum (N / m) / m := by
  have h : ∀ n ∈ Ioc 0 N, divisorChar n / n =
      ∑ m ∈ Ioc 0 N, (if m ∣ n then ch (n/m) / n else 0) := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
    have hd : (Ioc 0 N).filter (· ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun a => ⟨a.2, hn.ne'⟩,
        fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1 hn,(Nat.le_of_dvd hn a.1).trans hn'⟩,a.1⟩⟩
    rw [← sum_filter,hd,divisorChar,← sum_div]
    congr 1
    exact (Nat.sum_divisorsAntidiagonal (fun d _ => ch d) (n := n)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => ch d))
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm' := (mem_Ioc.mp hm).1
  rw [← sum_filter, chiSum, sum_div]
  symm
  refine sum_bij (fun d _ => d*m) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hd'⟩ := mem_Ioc.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hm',
      (Nat.le_div_iff_mul_le hm').mp hd'⟩,dvd_mul_left _ _⟩
  · exact fun d _ d' _ h => Nat.eq_of_mul_eq_mul_right hm' h
  · intro n hn
    obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
    have ht := Nat.div_mul_cancel hdiv
    exact ⟨n/m,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdiv) hm',
       (Nat.le_div_iff_mul_le hm').mpr (ht.le.trans hn')⟩,ht⟩
  · intro d _
    rw [Nat.mul_div_cancel _ hm',Nat.cast_mul,div_div]

lemma divisorChar_bound {N : ℕ} (hn : 0 < N) :
    ∑ n ∈ Ioc 0 N, divisorChar n / n ≤ 1 + Real.log N := by
  rw [divisorChar_sum]
  apply le_trans _ (recip_bound hn)
  refine sum_le_sum fun m _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have ht := (abs_le.mp (chiTail (Nat.zero_le (N/m)))).2
  simpa [show chiSum 0 = 0 by simp [chiSum]] using ht

def splitCore (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter fun n => ∀ d : ℕ, d ∣ n → ch d = 1

lemma mem_core {n N : ℕ} : n ∈ splitCore N ↔
    (0 < n ∧ n ≤ N) ∧ ∀ d : ℕ, d ∣ n → ch d = 1 := by
  classical
  simp only [splitCore,mem_filter,mem_Ioc]


lemma core_bound {N : ℕ} (hn : 0 < N) :
    ∑ m ∈ splitCore N, 1/(m:ℝ) ≤ Real.sqrt (1 + 2*Real.log N) := by
  classical
  let A := splitCore N
  let T := A ×ˢ A
  let g := fun p : ℕ × ℕ => p.1 * p.2
  have hT : ∀ p ∈ T, g p ∈ Ioc 0 (N^2) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have ha' := (mem_core.mp ha).1
    have hb' := (mem_core.mp hb).1
    exact mem_Ioc.mpr ⟨Nat.mul_pos ha'.1 hb'.1, by simpa only [g,sq] using (Nat.mul_le_mul ha'.2 hb'.2)⟩
  have hc (n : ℕ) :
      ((T.filter (fun p => g p = n)).card : ℝ) ≤ divisorChar n := by
    by_cases h : (T.filter (fun p => g p = n)).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      exact divisorChar_nonneg n
    obtain ⟨p,hp⟩ := h
    obtain ⟨ht,he⟩ := mem_filter.mp hp
    have hn0 : 0 < n := he ▸ (mem_Ioc.mp (hT p ht)).1
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have hh : ∀ d ∈ n.divisors, ch d = 1 := by
      intro d hd
      have hd' := Nat.dvd_of_mem_divisors hd
      rw [←he] at hd'
      obtain ⟨a,b,h₁,h₂,h₃⟩ := Nat.dvd_mul.mp hd'
      rw [←h₃,ch_mul,(mem_core.mp ha).2 a h₁,(mem_core.mp hb).2 b h₂,one_mul]
    rw [divisorChar,sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2 ▸ dvd_mul_right q.1 q.2, hn0.ne'⟩
    · intro p₁ h₁ p₂ h₂ e
      obtain ⟨hh₁,ee₁⟩ := mem_filter.mp h₁
      have eq : p₁.1 * p₁.2 = p₂.1 * p₂.2 := ee₁.trans (mem_filter.mp h₂).2.symm
      have hpos := (mem_core.mp (mem_product.mp hh₁).1).1.1
      rw [←e] at eq
      exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hpos eq)
  have hs : (∑ m ∈ A, 1/(m:ℝ))^2 =
      ∑ p ∈ T, 1 / (g p:ℝ) := by
    rw [sq,show T = A ×ˢ A from rfl,sum_product,sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp [g,div_eq_mul_inv,mul_comm]
  apply (Real.le_sqrt (sum_nonneg (fun i _ => by positivity))
    (by linarith [Real.log_natCast_nonneg N])).mpr
  rw [hs,← sum_fiberwise_of_maps_to hT (fun p => 1 / (g p:ℝ))]
  have hlast := divisorChar_bound (pow_pos hn 2)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hlast
  apply le_trans _ hlast
  refine sum_le_sum fun n _ => ?_
  have he : ∀ p ∈ T.filter (fun p => g p = n), 1 / (g p:ℝ) = 1 / (n:ℝ) := by
    intro p hp
    rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (hc n) (Nat.cast_nonneg _)

def oddNorms (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter fun n => Odd n ∧ TwoSquares n

lemma mem_oddNorms {n N : ℕ} : n ∈ oddNorms N ↔
    (0 < n ∧ n ≤ N) ∧ Odd n ∧ TwoSquares n := by
  classical
  simp only [oddNorms,mem_filter,mem_Ioc]

lemma oddNorms_factor {n N : ℕ} (h : n ∈ oddNorms N) :
    ∃ a ∈ Ioc 0 N, ∃ b ∈ splitCore N, a^2*b = n := by
  obtain ⟨⟨h₁,h₂⟩,ho,ht⟩ := mem_oddNorms.mp h
  obtain ⟨a,b,he,hs⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp ht
  have ha : a^2 ∣ n := by rw [he]; exact dvd_mul_right _ _
  have hb : b ∣ n := by rw [he]; exact dvd_mul_left _ _
  have ha' := (dvd_pow_self a (by decide : (2:ℕ) ≠ 0)).trans ha
  have hbp := Nat.pos_of_dvd_of_pos hb h₁
  refine ⟨a,mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos ha' h₁,(Nat.le_of_dvd h₁ ha').trans h₂⟩,
    b, mem_core.mpr ⟨⟨hbp,(Nat.le_of_dvd h₁ hb).trans h₂⟩,?_⟩,he.symm⟩
  intro d hd
  have hdodd : Odd d := by
    have hno : ¬ 2 ∣ d := fun hh => (Nat.not_even_iff_odd.mpr ho)
      (even_iff_two_dvd.mpr (hh.trans (hd.trans hb)))
    exact Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hno)
  have hdne : d%4 ≠ 3 := by
    intro hh
    obtain ⟨p,e,hp,he',ho'⟩ := odd_inert_divisor hh
    have ep : e ≠ 0 := by obtain ⟨m,hm⟩ := he'; omega
    have hdv := (dvd_pow_self p ep).trans (ho'.1.trans hd)
    exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp.1,hdv,hbp.ne'⟩) hs hp.2
  have hd1 : d%4 = 1 := by obtain ⟨r,hr⟩ := hdodd; omega
  simp [ch,hd1]

theorem oddNorms_harmonic {N : ℕ} (hn : 0 < N) :
    ∑ m ∈ oddNorms N, 1 / (m:ℝ) ≤ 2 * Real.sqrt (1 + 2 * Real.log N) := by
  classical
  let T := (Ioc 0 N) ×ˢ splitCore N
  let f := fun p : ℕ × ℕ => p.1^2 * p.2
  have hsub : oddNorms N ⊆ T.image f := by
    intro n h
    obtain ⟨a,ha,b,hb,he⟩ := oddNorms_factor h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩
  calc
    _ ≤ ∑ m ∈ T.image f, 1 / (m:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ p ∈ T, 1 / (f p:ℝ) := sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ a ∈ Ioc 0 N, 1/(a:ℝ)^2) * (∑ b ∈ splitCore N, 1/(b:ℝ)) := by
      rw [show T = (Ioc 0 N) ×ˢ splitCore N from rfl,sum_product,sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp [f,div_eq_mul_inv,mul_comm]
    _ ≤ _ := mul_le_mul (square_recip_bound N) (core_bound hn)
      (sum_nonneg fun _ _ => by positivity) (by norm_num)

end ExactGaps.Fixed
end
#print axioms ExactGaps.Fixed.oddNorms_harmonic
