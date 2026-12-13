module

public import ExactGaps

@[expose] public section
open Finset Filter

noncomputable section

namespace ExactGaps.Fixed
open scoped ArithmeticFunction

/-! ### Inert primes in polynomial windows
Only the elementary Chebyshev bound is needed.  We convolve the identity
`Λ * ζ = log` against both 1 and the real character modulo four. -/

def ch (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private def pre (n : ℕ) : ℝ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

lemma ch_abs (n : ℕ) : |ch n| ≤ 1 := by
  unfold ch; split_ifs <;> norm_num

lemma ch_mul (n m : ℕ) : ch (n * m) = ch n * ch m := by
  unfold ch
  rw [Nat.mul_mod]
  have u := Nat.mod_lt n (by decide : 0 < 4)
  have v := Nat.mod_lt m (by decide : 0 < 4)
  interval_cases hn : n % 4 <;> interval_cases hm : m % 4 <;> norm_num

private lemma ch_step (n : ℕ) : ch (n + 1) = pre (n + 1) - pre n := by
  unfold ch pre
  split_ifs <;> first | omega | norm_num

lemma ch_tail (c : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n)
    (hc : ∀ k > m, 0 ≤ c k) (hdec : ∀ k > m, c (k + 1) ≤ c k) :
    |∑ j ∈ Ioc m n, ch j * c j| ≤ c (m + 1) := by
  have H : 0 ≤ (∑ j ∈ Ioc m n, ch j * c j) + pre m * c (m + 1) - pre n * c (n + 1) ∧
      (∑ j ∈ Ioc m n, ch j * c j) + pre m * c (m + 1) - pre n * c (n + 1) ≤
        c (m + 1) - c (n + 1) := by
    induction n, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, ch_step]
      have ht := hdec (n + 1) (by omega)
      have hd : pre (n + 1) = 0 ∨ pre (n + 1) = 1 := by unfold pre; split <;> simp
      rcases hd with h|h <;> rw [h] <;> constructor <;> linarith only [ih.1,ih.2,ht]
  have hu := hc (m+1) (by omega)
  have hv := hc (n+1) (by omega)
  unfold pre at H
  split_ifs at H <;> rw [abs_le] <;> constructor <;> linarith [H.1,H.2]

lemma reindex (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 0 N, f n * Real.log n =
    ∑ d ∈ Ioc 0 N, Λ d * ∑ j ∈ Ioc 0 (N / d), f (j*d) := by
  have h : ∀ n ∈ Ioc 0 N, f n * Real.log n =
      ∑ d ∈ Ioc 0 N, (if d ∣ n then Λ d * f n else 0) := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
    rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum, mul_comm, sum_mul]
    have hh : (Ioc 0 N).filter (· ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun a => ⟨a.2, hn.ne'⟩,
        fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1 hn,(Nat.le_of_dvd hn a.1).trans hn'⟩,a.1⟩⟩
    rw [hh]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  rw [← sum_filter, mul_sum]
  symm
  refine sum_bij (fun j _ => j*d) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hj hd',
      (Nat.le_div_iff_mul_le hd').mp hj'⟩,dvd_mul_left _ _⟩
  · exact fun j _ k _ h => Nat.eq_of_mul_eq_mul_right hd' h
  · intro n hn
    obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
    have ht := Nat.div_mul_cancel hdiv
    exact ⟨n/d,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdiv) hd',
       (Nat.le_div_iff_mul_le hd').mpr (ht.le.trans hn')⟩,ht⟩

def chiSum (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, ch n / n

lemma chiTail {M N : ℕ} (hl : M ≤ N) :
    |chiSum N - chiSum M| ≤ ((M:ℝ)+1)⁻¹ := by
  unfold chiSum
  rw [← sum_Ioc_consecutive _ (Nat.zero_le M) hl, add_sub_cancel_left]
  simp only [div_eq_mul_inv]
  simpa only [Nat.cast_add,Nat.cast_one] using
    ch_tail (fun n => (n:ℝ)⁻¹) hl (by intros; positivity) (by
      intro k hk
      have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      exact inv_anti₀ h (by norm_cast; omega))

lemma chiPos {N : ℕ} (hn : 0 < N) : 1/2 ≤ chiSum N := by
  have h := (abs_le.mp (chiTail (show 1 ≤ N by omega))).1
  have h1 : chiSum 1 = 1 := by
    unfold chiSum
    rw [show (1:ℕ) = 0 + 1 by rfl,Nat.Ioc_succ_singleton]
    norm_num [ch]
  rw [h1] at h
  norm_num at h
  linarith

lemma chiLog {N : ℕ} (hn : 4 ≤ N) :
    |∑ n ∈ Ioc 0 N, (ch n / n) * Real.log n| ≤ 5 := by
  let c := fun n : ℕ => Real.log n / n
  have hc : ∀ n > 0, 0 ≤ c n ∧ c n ≤ 1 := by
    intro n hn
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    constructor
    · exact div_nonneg (Real.log_nonneg h) (by linarith)
    · exact (div_le_one (by linarith : 0 < (n:ℝ))).mpr
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hd : ∀ k > 4, c (k+1) ≤ c k := by
    intro k hk
    have hk' : 4 ≤ (k:ℝ) := by exact_mod_cast hk.le
    have h : 1 ≤ Real.log k := by
      have hu := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
      rw [Real.log_inv] at hu
      apply le_trans _ (Real.log_le_log (by norm_num) hk')
      rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      norm_num at hu
      linarith
    have h0 : 0 < (k:ℝ) := by linarith
    have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1) / k)
    rw [Real.log_div (by positivity) h0.ne'] at ht
    dsimp [c]
    push_cast
    rw [div_le_div_iff₀ (by positivity) h0]
    field_simp at ht
    linarith
  have he : ∀ n : ℕ, ch n / n * Real.log n = ch n * c n := fun n => by unfold c; ring
  simp_rw [he]
  rw [← sum_Ioc_consecutive _ (show 0 ≤ 4 by decide) hn]
  refine le_trans (abs_add_le _ _) (add_le_add (b := ∑ _j ∈ Ioc (0:ℕ) 4, (1:ℝ)) ?_ (le_trans
    (ch_tail c hn (fun k hk => (hc k (by omega)).1) hd) (hc 5 (by decide)).2) |>.trans ?_)
  · refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (g := fun _ => (1:ℝ)) ?_)
    intro n h
    have hh := hc n (mem_Ioc.mp h).1
    rw [abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left hh.1 (ch_abs n)).trans hh.2
  · norm_num [Nat.card_Ioc]

lemma psi (N : ℕ) : (∑ d ∈ Ioc 0 N, Λ d) ≤ 7 * (N:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (by positivity)
  rw [Chebyshev.psi,Nat.floor_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (x := 4) (by norm_num)]) (by positivity))

lemma chiMean {N : ℕ} (hn : 4 ≤ N) :
    |∑ d ∈ Ioc 0 N, ch d * Λ d / d| ≤ 24 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ident : (∑ n ∈ Ioc 0 N, ch n / n * Real.log n) =
      ∑ d ∈ Ioc 0 N, ch d * Λ d / d * chiSum (N/d) := by
    rw [reindex N (fun n => ch n / n)]
    refine sum_congr rfl fun d _ => ?_
    unfold chiSum
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ch_mul,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have er : |(∑ d ∈ Ioc 0 N, ch d * Λ d / d) * chiSum N -
      (∑ n ∈ Ioc 0 N, ch n / n * Real.log n)| ≤ 7 := by
    rw [ident, sum_mul, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b := ∑ d ∈ Ioc 0 N, Λ d / N)
    · refine sum_le_sum fun d hd => ?_
      have ht := (mem_Ioc.mp hd).1
      have hd' : 0 < (d:ℝ) := by exact_mod_cast ht
      have hnn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      have hb : (N:ℝ) ≤ ((↑(N/d) : ℝ) + 1) * d := by
        exact_mod_cast (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _ ) |>.le
      rw [← mul_sub,abs_mul,abs_div,abs_mul,abs_of_nonneg hd'.le,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      apply le_trans (mul_le_mul_of_nonneg_left (chiTail (Nat.div_le_self N d)) (by positivity))
      rw [← div_eq_mul_inv, div_div]
      rw [div_le_div_iff₀ (by positivity) hN]
      calc
        _ ≤ 1 * Λ d * (N:ℝ) := by gcongr; exact ch_abs d
        _ ≤ _ := by rw [one_mul, mul_comm (d:ℝ)]; gcongr
    · rw [← sum_div,div_le_iff₀ hN]
      exact psi N
  have he : |(∑ d ∈ Ioc 0 N, ch d * Λ d / d) * chiSum N| ≤ 12 := by
    have h := chiLog hn
    rw [abs_le] at er h ⊢
    constructor <;> linarith
  have hh := chiPos (show 0 < N by omega)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ chiSum N)] at he
  exact le_trans (b := 2 * (|(∑ d ∈ Ioc 0 N, ch d * Λ d / d)| * chiSum N))
    (by nlinarith [abs_nonneg (∑ d ∈ Ioc 0 N, ch d * Λ d / d)]) (by linarith)

lemma totalSum (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, Λ d * (↑(N/d):ℝ) := by
  simpa [Nat.card_Ioc] using reindex N (fun _ => 1)

lemma totalUpper {N : ℕ} (hn : 0 < N) :
    (∑ d ∈ Ioc 0 N, Λ d / d) ≤ Real.log N + 7 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [← mul_le_mul_iff_left₀ hN, sum_mul,add_mul]
  apply le_trans (b := (∑ n ∈ Ioc 0 N, Real.log n) + (∑ d ∈ Ioc 0 N, Λ d))
  · rw [totalSum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have ht := (mem_Ioc.mp hd).1
    have hd' : 0 < (d:ℝ) := by exact_mod_cast ht
    rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    rw [div_le_iff₀ hd']
    exact_mod_cast (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _) |>.le
  · refine add_le_add ?_ (psi N)
    apply le_trans (b := ∑ _j ∈ Ioc 0 N, Real.log N)
    · refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hdn⟩ := mem_Ioc.mp hd
      exact Real.log_le_log (by positivity) (by exact_mod_cast hdn)
    · simp [Nat.card_Ioc,mul_comm]

lemma totalLower {N H : ℕ} (hh : 0 < H) (hn : H ≤ N) :
    ((N:ℝ)-H) * Real.log H ≤ (∑ d ∈ Ioc 0 N, Λ d / d) * (N:ℝ) := by
  calc
    _ = ∑ _j ∈ Ioc H N, Real.log H := by simp [Nat.card_Ioc,Nat.cast_sub hn]
    _ ≤ ∑ n ∈ Ioc H N, Real.log n := by
      refine sum_le_sum fun d hd => ?_
      exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp hd).1.le)
    _ ≤ ∑ n ∈ Ioc 0 N, Real.log n := by
      rw [← sum_Ioc_consecutive _ (Nat.zero_le H) hn]
      exact le_add_of_nonneg_left (sum_nonneg fun n hn =>
        Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hn).1))
    _ ≤ _ := by
      rw [totalSum,sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg

def inertBin (A N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc A N).filter Inert

lemma inertBin_mem {A N p : ℕ} :
    p ∈ inertBin A N ↔ (A < p ∧ p ≤ N) ∧ Inert p := by
  classical
  simp [inertBin]

lemma window {A N : ℕ} (ha : 4 ≤ A) (hn : A ≤ N) :
    (∑ d ∈ Ioc 0 N, Λ d / d) - (∑ d ∈ Ioc 0 A, Λ d / d) ≤
       48 + (4 * Real.sqrt N + 2 * (inertBin A N).card) * Real.log N / A := by
  classical
  let f := fun d : ℕ => ch d * Λ d / d
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
  have hchi : ∑ d ∈ Ioc A N, f d ≤ 48 := by
    have he := sum_Ioc_consecutive f (Nat.zero_le A) hn
    have h1 := (abs_le.mp (chiMean ha)).1
    have h2 := (abs_le.mp (chiMean (ha.trans hn))).2
    unfold f at *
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
    (if Inert d then Real.log N else 0)
  have hsum : ∑ d ∈ Ioc A N, err d ≤
      2 * Real.sqrt N * Real.log N + (inertBin A N).card * Real.log N := by
    simp only [err, sum_add_distrib, ← sum_filter]
    exact add_le_add he (by simp [inertBin])
  have hp : ∀ d ∈ Ioc A N, Λ d / d ≤ f d + 2 * err d / A := by
    intro d hd
    obtain ⟨had,hdn⟩ := mem_Ioc.mp hd
    have hd' : (A:ℝ) ≤ d := by exact_mod_cast had.le
    have hnn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have h : Λ d - ch d * Λ d ≤ 2 * err d := by
      by_cases hprime : d.Prime
      · have hodd := hprime.odd_of_ne_two (by omega)
        have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨k,hk⟩ := hodd; omega
        have hlog := (ArithmeticFunction.vonMangoldt_le_log (n := d)).trans
          (Real.log_le_log (by linarith : (0:ℝ) < d) (by exact_mod_cast hdn : (d:ℝ) ≤ N))
        rcases hmod with h|h <;> norm_num [ch,h,err,Inert,hprime]; linarith
      · simp [err,Inert,hprime]
        nlinarith [(abs_le.mp (ch_abs d)).1]
    unfold f
    rw [← sub_le_iff_le_add', ← sub_div]
    exact div_le_div₀ (by unfold err; split_ifs <;> positivity) h hA hd'
  rw [← sum_Ioc_consecutive _ (Nat.zero_le A) hn,add_sub_cancel_left]
  apply le_trans (sum_le_sum hp)
  rw [sum_add_distrib,←sum_div,←mul_sum]
  exact add_le_add hchi (div_le_div_of_nonneg_right
    (by linarith only [hsum]) hA.le)

/-- There are enough inert primes even in power windows with endpoints as
close on the logarithmic scale as desired. -/
lemma manyInert {W r : ℕ} (hr : 2 ≤ r) (hw : 100 * (r+4) ≤ W)
    (hlog : 256 ≤ Real.log W) :
    W ^ r ≤ (inertBin (W ^ (r+2)) (W ^ (r+4))).card := by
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
  have hcard : ((inertBin A N).card:ℝ) * W ≤ A := by
    exact_mod_cast (show (inertBin A N).card * W ≤ A by
      apply le_trans (Nat.mul_le_mul_right W (le_of_lt h))
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hW (by omega))
  have ub : (4 * Real.sqrt N + 2 * (inertBin A N).card) * Real.log N / A ≤
      Real.log W / 4 := by
    rw [div_le_iff₀ hA,hlN]
    have hterm : (4 * Real.sqrt N + 2 * (inertBin A N).card) * ((r:ℝ)+4) ≤ A / (4:ℝ) := by
      have nonneg : 0 ≤ 4 * Real.sqrt N + 2 * (inertBin A N).card := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hw' nonneg,sq,hcard,hA]
    linarith only [mul_le_mul_of_nonneg_right hterm hln]
  linarith only [totalUpper (show 0 < A by omega),low,hlA,window ha hn,ub,hlog]

end ExactGaps.Fixed
end
