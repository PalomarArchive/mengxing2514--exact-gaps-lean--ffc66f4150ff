module

public import Erdos222.Foundation

@[expose] public section

/-! Short Fourier expansions, mass on residue classes and the choice of shifts. -/

section ShortKernel

open Finset
open scoped ComplexConjugate
noncomputable section
namespace ExactGaps.Fast

/-! A finite Fejér kernel and a separated geometric progression. -/

@[simp] lemma e_zero : e 0 = 1 := by simp [e]

@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul, mul_neg]

lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

@[simp] lemma e_int (z : ℤ) : e z = 1 := by
  unfold e
  rw [← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast
  ring

lemma e_sub_int (x : ℝ) (z : ℤ) : e (x - z) = e x := by
  rw [e_sub, e_int, map_one, mul_one]

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma K_nonneg (T : ℕ) (x : ℝ) : 0 ≤ K T x := by
  unfold K
  positivity

lemma K_lower {T : ℕ} (hT : 0 < T) {x : ℝ}
    (hx : ∃ z : ℤ, |x - z| ≤ 1 / (100 * (T : ℝ))) : (T : ℝ) / 4 ≤ K T x := by
  obtain ⟨z, hz⟩ := hx
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hreal (n : ℕ) (hn : n ∈ range T) : 1 / 2 ≤ (e (n * x)).re := by
    have hnT : (n : ℝ) ≤ T := by exact_mod_cast (mem_range.mp hn).le
    have hnx : |(n : ℝ) * (x - z)| ≤ 1 / 100 := by
      rw [abs_mul, Nat.abs_cast]
      calc
        _ ≤ T * (1 / (100 * (T : ℝ))) :=
          mul_le_mul hnT hz (abs_nonneg _) hTr.le
        _ = 1 / 100 := by field_simp
    rw [e_nat_mul, ← e_sub_int x z, ← e_nat_mul, e, Complex.exp_ofReal_mul_I_re,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hnx Real.pi_pos.le]
  have hsum : (T : ℝ) / 2 ≤ ‖∑ n ∈ range T, e (n * x)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc
      _ = ∑ _n ∈ range T, (1 / 2 : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum hreal
  rw [K, le_div_iff₀ hTr]
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (T : ℝ) / 2) (norm_nonneg _) |>.mpr hsum]

private lemma norm_diff_lower {x δ : ℝ}
    (hx : ∀ z : ℤ, δ ≤ |x - z|) : 4 * δ ≤ ‖e x - 1‖ := by
  let y : ℝ := x - round x
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hd : δ ≤ |y| := hx (round x)
  have hsin := Real.le_sin_mul (show 0 ≤ 2 * |y| by positivity) (by linarith)
  rw [show Real.pi / 2 * (2 * |y|) = Real.pi * |y| by ring] at hsin
  have hs : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    rcases le_total 0 y with hp | hp
    · rw [abs_of_nonneg hp] at hsin
      rw [abs_of_nonneg hp]
      exact hsin.trans (le_abs_self _)
    · rw [abs_of_nonpos hp, mul_neg Real.pi, Real.sin_neg] at hsin
      rw [abs_of_nonpos hp]
      exact hsin.trans (neg_le_abs _)
  rw [← e_sub_int x (round x), e, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * (x - round x) / 2 = Real.pi * y by dsimp [y]; ring]
  linarith

lemma norm_sum_e_le {N : ℕ} {x δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ z : ℤ, δ ≤ |x - z|) :
    ‖∑ n ∈ range N, e (n * x)‖ ≤ 1 / δ := by
  simp_rw [e_nat_mul]
  have hgeom : ‖∑ n ∈ range N, e x ^ n‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_e, one_pow, norm_one]
    norm_num
  rw [le_div_iff₀ hδ]
  have hmul := mul_le_mul_of_nonneg_left (norm_diff_lower hx)
    (norm_nonneg (∑ n ∈ range N, e x ^ n))
  linarith

lemma norm_mean_e_le {N : ℕ} (hN : 0 < N) {x δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ z : ℤ, δ ≤ |x - z|) :
    ‖(∑ n ∈ range N, e (n * x)) / (N : ℂ)‖ ≤ 1 / ((N : ℝ) * δ) := by
  rw [norm_div, Complex.norm_natCast, mul_comm (N : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (norm_sum_e_le hδ hx) (by positivity)

lemma coeff_nonneg (T : ℕ) (j : Fin (2 * T - 1)) : 0 ≤ coeff T j := by
  unfold coeff
  positivity

private lemma pairs_card_le (T : ℕ) (j : Fin (2 * T - 1)) : (pairs T j).card ≤ T := by
  suffices h : (pairs T j).card ≤ (univ : Finset (Fin T)).card by simpa using h
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  intro a ha b hb hab
  have he : pairIndex a = pairIndex b :=
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hd := congrArg (freq (T := T)) he
  rw [freq_pairIndex, freq_pairIndex, hab] at hd
  exact Prod.ext hab (Fin.ext (by omega))

lemma coeff_le_one {T : ℕ} (hT : 0 < T) (j : Fin (2 * T - 1)) : coeff T j ≤ 1 := by
  rw [coeff, div_le_iff₀ (by positivity : (0 : ℝ) < T), one_mul]
  exact_mod_cast pairs_card_le T j

lemma coeff_zero {T : ℕ} (hT : 0 < T) {j : Fin (2 * T - 1)} (hj : freq j = 0) :
    coeff T j = 1 := by
  have h : (univ : Finset (Fin T)).card ≤ (pairs T j).card := by
    apply card_le_card_of_injOn (fun i : Fin T => (i, i))
    · intro i _
      refine mem_filter.mpr ⟨mem_univ _, freq_injective ?_⟩
      rw [freq_pairIndex, hj, sub_self]
    · exact fun _ _ _ _ he => congrArg Prod.fst he
  have hc : (pairs T j).card = T := le_antisymm (pairs_card_le T j) (by simpa using h)
  rw [coeff, hc, div_self (by positivity : (T : ℝ) ≠ 0)]

lemma K_expand {T : ℕ} (_hT : 0 < T) (x : ℝ) :
    (K T x : ℂ) = ∑ j : Fin (2 * T - 1), (coeff T j : ℂ) * e ((freq j : ℝ) * x) := by
  let f : Fin T × Fin T → ℂ := fun p =>
    e ((p.1.val : ℝ) * x) * conj (e ((p.2.val : ℝ) * x))
  have hf (j : Fin (2 * T - 1)) (p : Fin T × Fin T) (hp : p ∈ pairs T j) :
      f p = e ((freq j : ℝ) * x) := by
    have he : pairIndex p = j := (mem_filter.mp hp).2
    rw [← he, freq_pairIndex, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul, e_sub]
  have hd : ((‖∑ n ∈ range T, e (n * x)‖ ^ 2 : ℝ) : ℂ) = ∑ p, f p := by
    rw [Complex.sq_norm, ← Complex.mul_conj, sum_range, map_sum, sum_mul_sum,
      Fintype.sum_prod_type]
  rw [K, Complex.ofReal_div, Complex.ofReal_natCast, hd,
    ← sum_fiberwise univ pairIndex f, sum_div]
  refine sum_congr rfl fun j _ => ?_
  change (∑ p ∈ pairs T j, f p) / (T : ℂ) = _
  rw [sum_congr rfl (hf j), sum_const, nsmul_eq_mul, coeff, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  field_simp

end ExactGaps.Fast
end

end ShortKernel

section MaskExpand

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

/-- The product majorant for the translated tests on `T`. -/
def mask (T : Finset A) (p : A → Pr) (offset : A → ℝ) (b x : ℕ) : ℝ :=
  ∏ a : ↥T, ((s.W : ℝ) ^ 8 *
    (1 + K (r.m a.val) (offset a.val + (b : ℝ) * x / (p a.val).val)))

def phase (T : Finset A) (p : A → Pr) (b : ℕ) (t : r.Modes T) : ℝ :=
  ∑ a : ↥T, (b : ℝ) * freq (t a) / (p a.val).val

lemma mask_nonneg (T : Finset A) (p : A → Pr) (offset : A → ℝ) (b x : ℕ) :
    0 ≤ r.mask T p offset b x := by
  unfold mask
  exact prod_nonneg fun _ _ => mul_nonneg (by positivity) (add_nonneg zero_le_one (K_nonneg _ _))

include r in
private lemma subcard_le (T : Finset A) : Fintype.card (↥T) ≤ s.D * s.b := by
  rw [Fintype.card_coe]
  exact (card_le_univ T).trans r.total

/-- Each factor has at most `W ^ (R / D)` possible frequencies. -/
lemma modes_card_le [DecidableEq A] (T : Finset A) : (Fintype.card (r.Modes T) : ℝ) ≤ s.G ^ s.R := by
  unfold Modes
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _a : ↥T, (s.W : ℝ) ^ (s.R / s.D) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a _ => ?_
      rw [Fintype.card_fin]
      calc
        _ ≤ (↑(2 * r.m a.val : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ ≤ s.B (r.band a.val) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact s.B_ge _
        _ ≤ _ := pow_le_pow_right₀ s.w1 ((Nat.le_div_iff_mul_le s.hD).mpr
          (by rw [Nat.mul_comm]; exact s.hr _))
    _ ≤ s.G ^ s.R := by
      rw [prod_const, card_univ, ← pow_mul, Scale.G, ← pow_mul]
      apply pow_le_pow_right₀ s.w1
      apply le_trans (Nat.mul_le_mul_left _ (r.subcard_le T))
      rw [← Nat.mul_assoc, Nat.mul_comm s.b]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

private def atom (W m : ℕ) (off : ℝ) (j : Fin (2 * m - 1)) : ℂ :=
  (((W : ℝ) ^ 8 : ℝ) : ℂ) *
    ((if freq j = 0 then 1 else 0) + (coeff m j : ℂ) * e ((freq j : ℝ) * off))

private lemma atom_norm {m : ℕ} (hm : 0 < m) (off : ℝ) (j : Fin (2 * m - 1)) :
    ‖atom s.W m off j‖ ≤ (s.W : ℝ) ^ 9 := by
  have hd : ‖(if freq j = 0 then (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
  rw [atom, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    pow_succ _ 8]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (coeff_nonneg m j)]
  linarith [coeff_le_one hm j, s.w2]

private lemma atom_expand {m : ℕ} (hm : 0 < m) (W : ℕ) (off y : ℝ) :
    (((W : ℝ) ^ 8 * (1 + K m (off + y)) : ℝ) : ℂ) =
      ∑ j : Fin (2 * m - 1), atom W m off j * e ((freq j : ℝ) * y) := by
  let j₀ : Fin (2 * m - 1) := ⟨m - 1, by omega⟩
  have hz : freq j₀ = 0 := (freq_zero_iff _).mpr rfl
  have hzero : (∑ j : Fin (2 * m - 1),
      (if freq j = 0 then (1 : ℂ) else 0) * e ((freq j : ℝ) * y)) = 1 := by
    rw [sum_eq_single j₀]
    · simp [hz]
    · intro j _ hj
      have hne : freq j ≠ 0 := fun he => hj (freq_injective (he.trans hz.symm))
      simp [hne]
    · simp
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, K_expand hm, ← hzero,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [atom, mul_add (freq j : ℝ), e_add]
  ring

private lemma e_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ S, f i) = ∏ i ∈ S, e (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, e_add, ih]

lemma mask_expand [DecidableEq A] (T : Finset A) (p : A → Pr) (offset : A → ℝ) (b : ℕ) :
    ∃ c : r.Modes T → ℂ, (∀ t, ‖c t‖ ≤ s.G ^ (10 * s.D)) ∧
      ∀ x : ℕ, (r.mask T p offset b x : ℂ) = ∑ t, c t * e (x * r.phase T p b t) := by
  have hm (a : A) : 0 < r.m a := pow_pos s.wp _
  let c : r.Modes T → ℂ := fun t => ∏ a : ↥T, atom s.W (r.m a.val) (offset a.val) (t a)
  refine ⟨c, ?_, ?_⟩
  · intro t
    dsimp [c]
    rw [norm_prod]
    calc
      _ ≤ ∏ _a : ↥T, (s.W : ℝ) ^ 9 :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => atom_norm (s := s) (hm _) _ _)
      _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, Scale.G, ← pow_mul]
        apply pow_le_pow_right₀ s.w1
        calc
          _ ≤ 10 * (s.D * s.b) := Nat.mul_le_mul (by decide) (r.subcard_le T)
          _ = _ := by ring
  · intro x
    rw [mask, Complex.ofReal_prod]
    simp_rw [atom_expand (hm _)]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [phase, mul_sum, e_sum, show c t =
      ∏ a : ↥T, atom s.W (r.m a.val) (offset a.val) (t a) from rfl, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    congr 2
    ring

private def waveMean (H : ℕ) (θ : ℝ) : ℂ :=
  (∑ x ∈ range H, e (x * θ)) / (H : ℂ)

private lemma waveMean_le {H : ℕ} (hH : 0 < H) (θ : ℝ) : ‖waveMean H θ‖ ≤ 1 := by
  rw [waveMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < H),
    one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, card_range, nsmul_eq_mul, mul_one, le_refl]

private lemma waveMean_far (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr)
    {P N : ℕ} (hP : 0 < P) (hPQ : P ≤ s.Q ^ s.b)
    (hcop : ∀ a ∈ T, ∀ q ∈ r.pool a, P.Coprime q.val)
    (hN : 0 < N) (hNG : s.G ^ (33 * s.R) ≤ (N : ℝ))
    (t : r.Modes T) (ht : ¬ r.Near T d p t) :
    ‖waveMean N (r.phase T p (P * d p) t)‖ ≤ 1 / s.G ^ s.R := by
  have hG := s.gp
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hP1 : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hh : r.phase T p (P * d p) t = P * r.phase T p (d p) t := by
    rw [phase, phase, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    ring
  have hsep (z : ℤ) :
      1 / s.G ^ (32 * s.R) ≤ |r.phase T p (P * d p) t - z| := by
    have hdist : 1 / s.G ^ (32 * s.R) ≤ |r.phase T p (d p) t - z / (P : ℝ)| := by
      by_contra! h
      exact ht ⟨P, hP, hPQ, hcop, z, h.le⟩
    apply hdist.trans
    rw [hh, show (P : ℝ) * r.phase T p (d p) t - z =
        P * (r.phase T p (d p) t - z / (P : ℝ)) by rw [mul_sub, mul_div_cancel₀ _ hPr.ne'],
      abs_mul, abs_of_pos hPr]
    exact le_mul_of_one_le_left (abs_nonneg _) hP1
  refine (norm_mean_e_le hN (by positivity) hsep).trans ?_
  apply one_div_le_one_div_of_le (pow_pos hG _)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add,
    show s.R + 32 * s.R = 33 * s.R by omega]
  exact hNG

/-- Any progression long enough for cancellation, with admissible step. -/
lemma mask_progression_le [DecidableEq A] (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr)
    (offset : A → ℝ) {P N : ℕ} (hP : 0 < P) (hPQ : P ≤ s.Q ^ s.b)
    (hcop : ∀ a ∈ T, ∀ q ∈ r.pool a, P.Coprime q.val)
    (hN : 0 < N) (hNG : s.G ^ (33 * s.R) ≤ (N : ℝ)) :
    (𝔼 x : Fin N, r.mask T p offset (P * d p) x.val) ≤
      s.G ^ (10 * s.D) * (1 + r.Z T d p) := by
  classical
  obtain ⟨c, hc, hcx⟩ := r.mask_expand T p offset (P * d p)
  have hG := s.gp
  let F := fun t : r.Modes T => waveMean N (r.phase T p (P * d p) t)
  have hexp : ((𝔼 x : Fin N, r.mask T p offset (P * d p) x.val : ℝ) : ℂ) =
      ∑ t, c t * F t := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [hcx]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun t _ => ?_
    dsimp [F, waveMean]
    rw [← mul_sum, mul_div_assoc, sum_range]
  have hfreq (t : r.Modes T) :
      ‖F t‖ ≤ 1 / s.G ^ s.R + (if r.Near T d p t then 1 else 0) := by
    by_cases ht : r.Near T d p t
    · rw [ite_eq_left ht]
      exact (waveMean_le hN _).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right ht, add_zero]
      exact r.waveMean_far T d p hP hPQ hcop hN hNG t ht
  calc
    _ ≤ ‖∑ t, c t * F t‖ := by
      rw [← hexp, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ∑ t, s.G ^ (10 * s.D) * (1 / s.G ^ s.R + (if r.Near T d p t then 1 else 0)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hc t) (hfreq t) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul,
        ← mul_div_assoc, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_left
      rw [div_le_iff₀ (by positivity), one_mul]
      exact r.modes_card_le T

lemma mask_mean_le [DecidableEq A] (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr)
    (offset : A → ℝ) :
    (𝔼 x : Fin s.H, r.mask T p offset (d p) x.val) ≤
      s.G ^ (10 * s.D) * (1 + r.Z T d p) := by
  have hH : 0 < s.H := pow_pos (pow_pos s.wp _) _
  have hHG : s.G ^ (33 * s.R) ≤ (s.H : ℝ) := by
    rw [s.castH]
    exact pow_le_pow_right₀ s.g1 (by omega)
  simpa only [one_mul] using r.mask_progression_le T d p offset
    (P := 1) (by decide) (one_le_pow₀ s.qpos)
    (fun _ _ _ _ => Nat.coprime_one_left _) hH hHG

private lemma residue_sum_le {H P : ℕ} (y : Fin P) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ range H, if x % P = y.val then f x else 0) ≤
      ∑ k ∈ range (H / P + 1), f (y.val + P * k) := by
  rw [← sum_filter]
  have hi : ((range H).filter fun x => x % P = y.val) ⊆
      (range (H / P + 1)).image (fun k => y.val + P * k) := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x / P, mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx).le)
    · rw [← he, Nat.mod_add_div]
  exact (sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => hf x)).trans
    (sum_image_le_of_nonneg (fun x _ => hf x))

private lemma progression_size {P : ℕ} (hP : 0 < P) (hPQ : P ≤ s.Q ^ s.b) :
    s.G ^ (33 * s.R) ≤ ((s.H / P + 1 : ℕ) : ℝ) ∧ (s.H / P + 1) * P ≤ 2 * s.H := by
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hPG : (P : ℝ) ≤ s.G ^ (4 * s.R) := by
    refine le_trans (Nat.cast_le.mpr hPQ) ?_
    rw [Nat.cast_pow, s.castQ, Scale.G, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hPH : P ≤ s.H := by
    suffices (P : ℝ) ≤ s.H by exact_mod_cast this
    rw [s.castH]
    exact hPG.trans (pow_le_pow_right₀ s.g1 (by omega))
  constructor
  · have hu : s.H ≤ (s.H / P + 1) * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      have := Nat.mod_add_div s.H P
      have := Nat.mod_lt s.H hP
      omega
    apply (mul_le_mul_iff_left₀ hPr).mp
    calc
      _ ≤ s.G ^ (33 * s.R) * s.G ^ (4 * s.R) :=
        mul_le_mul_of_nonneg_left hPG (pow_nonneg s.gp.le _)
      _ ≤ (s.H : ℝ) := by
        rw [← pow_add, s.castH]
        exact pow_le_pow_right₀ s.g1 (by omega)
      _ ≤ _ := by exact_mod_cast hu
  · rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self s.H P
    omega

/-- Restricting to one residue class costs a factor `1/P` up to endpoint rounding. -/
lemma mask_residue_le [DecidableEq A] (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr)
    (offset : A → ℝ) {P : ℕ} (hP : 0 < P) (hPQ : P ≤ s.Q ^ s.b)
    (hcop : ∀ a ∈ T, ∀ q ∈ r.pool a, P.Coprime q.val) (y : Fin P) :
    (𝔼 x : Fin s.H, if x.val % P = y.val then r.mask T p offset (d p) x.val else 0) ≤
      s.G ^ (11 * s.D) * (1 + r.Z T d p) / (P : ℝ) := by
  let N := s.H / P + 1
  have hN : 0 < N := Nat.succ_pos _
  have hH : 0 < s.H := pow_pos (pow_pos s.wp _) _
  have hHr : 0 < (s.H : ℝ) := by exact_mod_cast hH
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hG := s.gp
  have hZ : 0 ≤ 1 + r.Z T d p := by
    unfold Z
    positivity
  obtain ⟨hNG, hNH⟩ := progression_size hP hPQ
  have hNH' : (N : ℝ) * P ≤ 2 * s.H := by exact_mod_cast hNH
  let off : A → ℝ := fun a => offset a + (d p : ℝ) * y.val / (p a).val
  have hs (k : ℕ) :
      r.mask T p offset (d p) (y.val + P * k) = r.mask T p off (P * d p) k := by
    unfold mask
    refine prod_congr rfl fun a _ => ?_
    dsimp [off]
    push_cast
    congr 3
    ring
  have hblock := r.mask_progression_le T d p off hP hPQ hcop hN hNG
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (r.mask T p off (P * d p)) N,
    div_le_iff₀ (by positivity : (0 : ℝ) < N)] at hblock
  have hc : 2 * s.G ^ (10 * s.D) ≤ s.G ^ (11 * s.D) := by
    apply le_trans (mul_le_mul_of_nonneg_right s.g2 (pow_nonneg hG.le _))
    rw [← pow_succ']
    exact pow_le_pow_right₀ s.g1 (by have := s.hD; omega)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun x => if x % P = y.val then r.mask T p offset (d p) x else 0) s.H]
  refine le_trans (div_le_div_of_nonneg_right
    (residue_sum_le y _ (r.mask_nonneg T p offset (d p))) hHr.le) ?_
  simp_rw [hs]
  refine le_trans (div_le_div_of_nonneg_right hblock hHr.le) ?_
  rw [div_le_div_iff₀ hHr hPr, mul_assoc _ (N : ℝ)]
  calc
    _ ≤ s.G ^ (10 * s.D) * (1 + r.Z T d p) * (2 * s.H) :=
      mul_le_mul_of_nonneg_left hNH' (by positivity)
    _ = (2 * s.G ^ (10 * s.D)) * (1 + r.Z T d p) * s.H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hZ) hHr.le

end ExactGaps.Fast.Rack
end

end MaskExpand

section MaskSum

open Finset
open scoped BigOperators Classical
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

/-- Sum estimates for individual Fourier modes against the product majorant.
    The uniform error pays for every mode, while gains are counted only on `Near`. -/
lemma mask_sum_le [DecidableEq A] (T : Finset A) (d : (A → Pr) → ℕ) (p : A → Pr)
    (offset : A → ℝ) (F : ℕ → ℝ) (gain : r.Modes T → ℝ) (hgain : ∀ t, 0 ≤ gain t)
    (hF : ∀ t : r.Modes T,
      ‖𝔼 u : Fin s.H, (F u.val : ℂ) * e (u.val * r.phase T p (d p) t)‖ ≤
        1 / s.G ^ (22 * s.R) + (if r.Near T d p t then gain t else 0)) :
    |𝔼 u : Fin s.H, r.mask T p offset (d p) u.val * F u.val| ≤
      1 / s.G ^ (19 * s.R) +
        s.G ^ (10 * s.D) * ∑ t ∈ univ.filter (r.Near T d p), gain t := by
  obtain ⟨c, hc, hcx⟩ := r.mask_expand T p offset (d p)
  let M := fun t : r.Modes T =>
    𝔼 u : Fin s.H, (F u.val : ℂ) * e (u.val * r.phase T p (d p) t)
  have hexp : ((𝔼 u : Fin s.H, r.mask T p offset (d p) u.val * F u.val : ℝ) : ℂ) =
      ∑ t, c t * M t := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hcx, sum_mul]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun t _ => ?_
    dsimp [M]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← mul_div_assoc, mul_sum]
    refine congrArg (fun z : ℂ => z / (s.H : ℂ)) (sum_congr rfl fun u _ => ?_)
    ring
  have hG := s.gp
  have hcost : s.G ^ (10 * s.D) * ((Fintype.card (r.Modes T) : ℝ) *
      (1 / s.G ^ (22 * s.R))) ≤ 1 / s.G ^ (19 * s.R) := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one]
    refine pay (a := 10 * s.D + s.R) s.g1 ?_ ?_
    · rw [pow_add]
      exact mul_le_mul_of_nonneg_left (r.modes_card_le T) (by positivity)
    · have := s.hR
      omega
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hexp]
  calc
    _ ≤ ∑ t, s.G ^ (10 * s.D) *
        (1 / s.G ^ (22 * s.R) + (if r.Near T d p t then gain t else 0)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hF t) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hc t) (add_nonneg (by positivity) ?_))
      split
      · exact hgain t
      · exact le_rfl
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul,
        mul_add]
      exact add_le_add_left hcost _

end ExactGaps.Fast.Rack
end

end MaskSum

section BohrGrid

open Finset
noncomputable section
namespace ExactGaps.Fast

private def bohrBin (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨⌊Int.fract x * m⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg m))]
    exact mul_lt_of_lt_one_left (by exact_mod_cast hm) (Int.fract_lt_one x)⟩

private lemma bohrBin_close {m : ℕ} {hm : 0 < m} {x y : ℝ}
    (h : bohrBin m hm x = bohrBin m hm y) :
    ∃ z : ℤ, |x - y - z| ≤ 1 / (m : ℝ) := by
  have he : ⌊Int.fract x * m⌋₊ = ⌊Int.fract y * m⌋₊ := congrArg Fin.val h
  have lower (t : ℝ) := Nat.floor_le (mul_nonneg (Int.fract_nonneg t) (Nat.cast_nonneg m))
  have upper (t : ℝ) := Nat.lt_floor_add_one (Int.fract t * m)
  have xl := lower x
  have xu := upper x
  rw [he] at xl xu
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
  rw [Int.cast_sub, show x - y - ((⌊x⌋ : ℝ) - ⌊y⌋) = Int.fract x - Int.fract y by
    unfold Int.fract; ring]
  rw [le_div_iff₀ hm', ← abs_of_pos hm', ← abs_mul, sub_mul, abs_le]
  constructor <;> linarith only [xl, xu, lower y, upper y]

/-- The differences from the first point in a largest grid cell are distinct
nonnegative shifts. They satisfy all the simultaneous bounds at once. -/
theorem bohr_grid {A : Type} [Fintype A] (q m : A → ℕ) (d H : ℕ)
    (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) (hH : 0 < H) :
    ∃ S : Finset (Fin H), S.Nonempty ∧ H ≤ S.card * ∏ i, m i ∧
      ∀ h ∈ S, ∀ i, ∃ z : ℤ, |(d : ℝ) * h.val / q i - z| ≤ 1 / (m i : ℝ) := by
  classical
  let label (a : Fin H) (i : A) := bohrBin (m i) (hm i) ((d : ℝ) * a.val / q i)
  let cell (j : (i : A) → Fin (m i)) := univ.filter (fun a => label a = j)
  obtain ⟨j, _, hmax⟩ := exists_max_image univ (fun j => (cell j).card)
    ⟨label ⟨0, hH⟩, mem_univ _⟩
  let T := cell j
  have hsize : H ≤ T.card * ∏ i, m i := by
    have h := card_bands label univ (fun _ => T.card) (fun k => hmax k (mem_univ k))
    simpa [Fintype.card_pi, mul_comm] using h
  have ht : T.Nonempty := by
    rw [← card_pos]
    exact Nat.pos_of_mul_pos_right (hH.trans_le hsize)
  let b := T.min' ht
  have hb (a : Fin H) (ha : a ∈ T) : b.val ≤ a.val := T.min'_le a ha
  let shift (a : Fin H) : Fin H := ⟨a.val - b.val, (Nat.sub_le _ _).trans_lt a.isLt⟩
  have hinj : Set.InjOn shift ↑T := by
    intro a ha c hc h
    have e : a.val - b.val = c.val - b.val := congrArg Fin.val h
    have := hb a ha
    have := hb c hc
    omega
  refine ⟨T.image shift, ht.image _, by rw [card_image_of_injOn hinj]; exact hsize, ?_⟩
  intro h hh i
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
  have hl (c : Fin H) (hc : c ∈ T) : label c = j := (mem_filter.mp hc).2
  have e := congrFun ((hl a ha).trans (hl b (T.min'_mem ht)).symm) i
  have eqn : (d : ℝ) * (shift a).val / q i =
      (d : ℝ) * a.val / q i - (d : ℝ) * b.val / q i := by
    have hp : 0 < (q i : ℝ) := by exact_mod_cast hq i
    dsimp [shift]
    rw [Nat.cast_sub (hb a ha)]
    field_simp
  rw [eqn]
  exact bohrBin_close e

namespace Scale

variable (s : Scale)

private lemma bohr_budget (m : ℕ) (hm : 0 < m) :
    (s.D + 1 : ℝ) / ((s.W * m : ℕ) : ℝ) ≤ 1 / (100 * (m : ℝ)) := by
  have hw := s.wp'
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : ((s.D : ℝ) + 1) * 100 ≤ s.W := by
    exact_mod_cast (show (s.D + 1) * 100 ≤ s.W by have := s.hw'; have := s.hR; omega)
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, one_mul]
  exact mul_le_mul_of_nonneg_right hc hm'.le

lemma bohr_relax (m : ℕ) (y : ℝ)
    (hy : ∃ z : ℤ, |y - z| ≤ 1 / ((s.W * m : ℕ) : ℝ)) :
    ∃ z : ℤ, |y - z| ≤ 1 / (100 * (m : ℝ)) := by
  obtain ⟨z, hz⟩ := hy
  refine ⟨z, hz.trans ?_⟩
  rcases m.eq_zero_or_pos with hm | hm
  · simp [hm]
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg s.D))
    (Nat.cast_nonneg _)).trans (s.bohr_budget m hm)

/-- A small representative after translation forces the original point
to lie within the wider arc. Each direction and the representative use
one share of the total error bound. -/
lemma bohr_support (i : s.I) (p : ℕ) (hp : s.W^(s.R + s.u i + 2) < p)
    (M a x : ℕ) (d h : s.I → ℕ)
    (hh : ∀ j, ∃ z : ℤ, |((M * d j : ℕ) : ℝ) * h j / p - z| ≤
      1 / ((s.W * s.W^s.u i : ℕ) : ℝ))
    (ht : ∃ t ≤ s.W^(s.R + 1), a + M * (x + ∑ j, d j * h j) ≡ t [MOD p]) :
    ∃ z : ℤ, |((a + M * x : ℕ) : ℝ) / p - z| ≤ 1 / (100 * ((s.W^s.u i : ℕ) : ℝ)) := by
  obtain ⟨t, ht, hc⟩ := ht
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hc.symm
  choose z hz using hh
  let m := s.W^s.u i
  have hm : 0 < m := pow_pos s.wp _
  have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hw := s.wp
  let δ := 1 / ((s.W * m : ℕ) : ℝ)
  have hsmall : |(t : ℝ) / p| ≤ δ := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) / p)]
    unfold δ
    rw [div_le_div_iff₀ hp' (by positivity), one_mul]
    have ht' : t * (s.W * m) ≤ p := by
      refine (Nat.mul_le_mul_right _ ht).trans ?_
      calc
        _ = s.W^(s.R + s.u i + 2) := by
          unfold m
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        _ ≤ p := hp.le
    exact_mod_cast ht'
  let e (j : s.I) := ((M * d j : ℕ) : ℝ) * h j / p - z j
  have he : |∑ j, e j| ≤ s.D * δ := by
    apply (abs_sum_le_sum_abs e univ).trans
    have hsum := sum_le_sum (s := univ) (fun j _ => (show |e j| ≤ δ from hz j))
    simpa [I] using hsum
  refine ⟨k - ∑ j, z j, ?_⟩
  have identity : ((a + M * x : ℕ) : ℝ) / p - ((k - ∑ j, z j : ℤ) : ℝ) =
      (t : ℝ) / p - ∑ j, e j := by
    have hk' := congrArg (fun n : ℤ => (n : ℝ)) hk
    dsimp [e]
    rw [sum_sub_distrib, ← sum_div]
    push_cast at hk' ⊢
    simp_rw [mul_assoc (M : ℝ) (↑(d _)) (↑(h _))]
    rw [← mul_sum]
    field_simp
    linarith only [hk']
  rw [identity]
  refine (abs_sub _ _).trans ((add_le_add hsmall he).trans ?_)
  calc
    δ + s.D * δ = (s.D + 1 : ℝ) / ((s.W * m : ℕ) : ℝ) := by unfold δ; ring
    _ ≤ _ := s.bohr_budget m hm

end Scale

end ExactGaps.Fast
end

end BohrGrid

section BohrWeights

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast.Rack
open ExactGaps.Fixed
attribute [local instance] prNZ

variable {s : Scale} {A : Type} [Fintype A] (r : Rack s A)

private lemma mask_unattach (T : Finset A) (p : A → Pr) (offset : A → ℝ) (b u : ℕ) :
    r.mask T p offset b u = ∏ a ∈ T, ((s.W : ℝ)^8 *
      (1 + K (r.m a) (offset a + (b : ℝ) * u / (p a).val))) :=
  prod_attach T (fun a => (s.W : ℝ)^8 *
    (1 + K (r.m a) (offset a + (b : ℝ) * u / (p a).val)))

lemma mask_prod (T : Finset A) (p : A → Pr) (offset : A → ℝ) (b u : ℕ) :
    ∏ j, r.mask (T.filter (fun a => r.band a = j)) p offset b u =
      r.mask T p offset b u := by
  simp_rw [r.mask_unattach]
  exact prod_fiberwise T r.band _

private lemma factor_large (a : A) (x : ℝ)
    (hx : ∃ z : ℤ, |x - z| ≤ 1 / (100 * (r.m a : ℝ))) :
    s.B (r.band a) ≤ (s.W : ℝ)^8 * (1 + K (r.m a) x) := by
  have hK := K_lower (show 0 < r.m a from pow_pos s.wp _) hx
  have hw : (4 : ℝ) ≤ (s.W : ℝ)^2 := by nlinarith only [s.w2]
  calc
    s.B (r.band a) = (s.W : ℝ)^6 * 4 * ((r.m a : ℝ) / 4) := by
      rw [Scale.B, m, Nat.cast_pow, pow_add]
      ring
    _ ≤ (s.W : ℝ)^6 * (s.W : ℝ)^2 * (1 + K (r.m a) x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity))
        (by linarith only [hK]) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]

private lemma weight_one (T : Finset A) (p : A → Pr) (b : ℕ) :
    ∃ w : Fin s.H → ℝ, (∀ h, 0 ≤ w h) ∧ (𝔼 h, w h) = 1 ∧
      (∀ h, w h ≤ r.mask T p (fun _ => 0) b h.val) ∧
      ∀ h, w h ≠ 0 → ∀ a ∈ T, ∃ z : ℤ, |(b : ℝ) * h.val / (p a).val - z| ≤
        1 / ((s.W * r.m a : ℕ) : ℝ) := by
  have hH : 0 < s.H := pow_pos (pow_pos s.wp _) _
  obtain ⟨S, hne, hsize, hclose⟩ := bohr_grid (fun a : ↥T => (p a.val).val)
    (fun a => s.W * r.m a.val) b s.H (fun a => (p a.val).property.pos)
    (fun _ => Nat.mul_pos s.wp (pow_pos s.wp _)) hH
  let w (h : Fin s.H) := if h ∈ S then (s.H : ℝ) / S.card else 0
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hH' : 0 < (s.H : ℝ) := by exact_mod_cast hH
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold w
    split <;> positivity
  · unfold w
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_filter,
      show univ.filter (fun h => h ∈ S) = S by ext; simp, sum_const, nsmul_eq_mul]
    field_simp
  · intro h
    by_cases hh : h ∈ S
    · rw [show w h = (s.H : ℝ) / S.card by simp [w, hh]]
      calc
        _ ≤ (↑(∏ a : ↥T, s.W * r.m a.val) : ℝ) := by
          rw [div_le_iff₀ hcard, mul_comm]
          exact_mod_cast hsize
        _ ≤ _ := by
          rw [Nat.cast_prod, mask]
          refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a _ => ?_
          rw [zero_add]
          apply le_trans _ (r.factor_large a.val _ (s.bohr_relax _ _ (hclose h hh a)))
          rw [Nat.cast_mul, m, Nat.cast_pow, Scale.B, pow_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ s.w1 (by decide : (6 : ℕ) ≠ 0))
            (by positivity)
    · rw [show w h = 0 by simp [w, hh]]
      exact r.mask_nonneg _ _ _ _ _
  · intro h hh a ha
    have hs : h ∈ S := by by_contra hn; simp [w, hn] at hh
    exact hclose h hs ⟨a, ha⟩

private lemma periodic_close {p d : ℕ} (hp : 0 < p) (hd : p ∣ d)
    (M h m : ℕ) :
    ∃ z : ℤ, |((M * d : ℕ) : ℝ) * h / p - z| ≤ 1 / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨↑(M * k * h), ?_⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have e : ((M * (p * k) : ℕ) : ℝ) * h / p = ((↑(M * k * h) : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [e, sub_self, abs_zero]
  positivity

/-- Each direction samples shifts that are small at every slot outside
its band. Slots in that band have exact periodicity in that direction. -/
theorem bohr_weights [DecidableEq A] {f : Signal} {M a0 : ℕ} {p : A → Pr}
    (hp : r.Pick p) (hf : r.Good f) (hs : r.Supported f M a0)
    (T : Finset A) (d : s.I → ℕ)
    (hd : ∀ j, period p (T.filter (fun a => r.band a = j)) ∣ d j) :
    ∃ w : s.I → Fin s.H → ℝ, (∀ j h, 0 ≤ w j h) ∧
      (∀ j, (𝔼 h, w j h) = 1) ∧
      (∀ j h, w j h ≤ r.mask (T \ T.filter (fun a => r.band a = j)) p
        (fun _ => 0) (M * d j) h.val) ∧
      ∀ (c d0 u : ℕ) (t : s.I → Fin s.H), (∏ j, w j (t j)) ≠ 0 → ∀ j,
        |block f p (T.filter (fun a => r.band a = j)) (c + d0 * u + move d t)| ≤
          r.mask (T.filter (fun a => r.band a = j)) p
            (fun a => ((a0 + M * c : ℕ) : ℝ) / (p a).val) (M * d0) u := by
  let U (j : s.I) := T.filter (fun a => r.band a = j)
  choose w hw using fun j => r.weight_one (T \ U j) p (M * d j)
  refine ⟨w, fun j => (hw j).1, fun j => (hw j).2.1, fun j => (hw j).2.2.1, ?_⟩
  intro c d0 u t ht j
  rw [block, abs_prod, r.mask_unattach]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => ?_
  let x := c + d0 * u + move d t
  let y := ((a0 + M * c : ℕ) : ℝ) / (p a).val + ((M * d0 : ℕ) : ℝ) * u / (p a).val
  by_cases hx : |f (p a) (x : Res (p a))| ≤ 1
  · exact hx.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.w1)
      (le_add_of_nonneg_right (K_nonneg _ _)))
  have hclose (i : s.I) : ∃ z : ℤ, |((M * d i : ℕ) : ℝ) * (t i).val / (p a).val - z| ≤
      1 / ((s.W * r.m a : ℕ) : ℝ) := by
    by_cases hi : a ∈ U i
    · have hsq : (p a).val^2 ∣ d i :=
        dvd_trans (dvd_prod_of_mem (fun b => (p b).val^2) hi) (hd i)
      exact periodic_close (p a).property.pos
        (dvd_trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)) hsq) _ _ _
    · exact (hw i).2.2.2 (t i) (prod_ne_zero_iff.mp ht i (mem_univ i)) a
        (mem_sdiff.mpr ⟨(mem_filter.mp ha).1, hi⟩)
  have hsmall := hs.support a (p a) (hp a) x (lt_of_not_ge hx)
  have hbase := s.bohr_support (r.band a) (p a).val (hs.lower a (p a) (hp a))
    M a0 (c + d0 * u) d (fun i => (t i).val) hclose hsmall
  have hy : ((a0 + M * (c + d0 * u) : ℕ) : ℝ) / (p a).val = y := by
    unfold y
    push_cast
    ring
  rw [hy] at hbase
  exact (hf.bounded a _ (hp a) _).trans (r.factor_large a y hbase)

end ExactGaps.Fast.Rack
end

end BohrWeights
