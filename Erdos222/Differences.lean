module

public import Erdos222.Foundation

@[expose] public section

/-! Weighted box inequalities, shifts, normalization and the power budget. -/

section WeightedBox

open Finset
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
open scoped BigOperators

section Jensen
variable {Z : Type} [Fintype Z]

private lemma mass_sq (M F : Z → ℝ) (hM : ∀ z, 0 ≤ M z) :
    (𝔼 z, M z * F z)^2 ≤ (𝔼 z, M z) * 𝔼 z, M z * (F z)^2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (M z))
    (fun z => Real.sqrt (M z) * F z)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hM _)] at h
  exact h

lemma weighted_pow_expect (M F : Z → ℝ) (hM : ∀ z, 0 ≤ M z) (n : ℕ) :
    |𝔼 z, M z * F z| ^ (2^n) ≤
      (𝔼 z, M z) ^ (2^n - 1) * 𝔼 z, M z * |F z| ^ (2^n) := by
  have hm : 0 ≤ 𝔼 z, M z := expect_nonneg fun z _ => hM z
  induction n generalizing F with
  | zero =>
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul]
    apply (abs_expect_le _ _).trans
    exact le_of_eq (expect_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (hM z)])
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    have he : 2 * 2^n - 1 = 2^n + (2^n - 1) := by omega
    rw [pow_succ', pow_mul, sq_abs, he, pow_add, mul_assoc]
    apply (pow_le_pow_left₀ (sq_nonneg _) (mass_sq M F hM) (2^n)).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
    have ht := ih (fun z => (F z)^2)
    have hs (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg x)
    simp only [hs] at ht
    simp only [pow_mul, sq_abs]
    exact (pow_le_pow_left₀ (expect_nonneg (fun z _ => mul_nonneg (hM z) (sq_nonneg _)))
      (le_abs_self _) _).trans ht

end Jensen

section Box
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

private lemma weighted_change (w : I → A → ℝ) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (i : I) (F : (I → A) → ℝ) :
    (𝔼 h, (∏ j, w j (h j)) * F h) =
      𝔼 h, (∏ j, w j (h j)) * 𝔼 z, w i z * F (Function.update h i z) := by
  rw [mean_change i (fun h => (∏ j, w j (h j)) * F h),
      mean_change i (fun h => (∏ j, w j (h j)) * 𝔼 z, w i z * F (Function.update h i z))]
  apply expect_congr rfl
  intro h _
  let B := ∏ j ∈ univ.erase i, w j (h j)
  have he (z : A) : (∏ j, w j (Function.update h i z j)) = B * w i z := by
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    exact congrArg (· * w i z) (prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp hj).1])
  simp_rw [he, Function.update_idem, mul_assoc]
  rw [← mul_expect, ← mul_expect, ← expect_mul, hw1 i, one_mul]

omit [Fintype I] [DecidableEq I] [Nonempty A] in
private lemma pair_unit (w : I → A → ℝ) (hw1 : ∀ i, (𝔼 x, w i x) = 1) (i : I) :
    (𝔼 z : A × A, w i z.1 * w i z.2) = 1 := by
  rw [mean_pair]
  simp only [← mul_expect, hw1, mul_one]

omit [Nonempty A] in
private lemma weighted_fst (w : I → A → ℝ) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (F : (I → A) → ℝ) :
    (𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) * F (fun i => (h i).1)) =
      𝔼 t, (∏ i, w i (t i)) * F t := by
  have h := Fintype.expect_equiv
    (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => A))
    (fun x => (∏ i, w i (x i).1 * w i (x i).2) * F (fun i => (x i).1))
    (fun z => (∏ i, w i (z.1 i) * w i (z.2 i)) * F z.1) (fun _ => rfl)
  rw [h, mean_pair]
  apply expect_congr rfl
  intro t _
  simp only [prod_mul_distrib, ← expect_mul, ← mul_expect, mean_pi w, hw1, prod_const_one,
    mul_one]

private lemma weighted_cube_step (w : I → A → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    {a : I} {s : Finset I} (ha : a ∉ s) (f g : (I → A) → ℝ)
    (hg : ∀ h, |g h| ≤ 1) (hfix : ∀ h y, g (Function.update h a y) = g h) :
    (𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) *
      cube s (fun t => f t * g t) h) ^ 2 ≤
    𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) * cube (insert a s) f h := by
  let P := fun (i : I) (z : A × A) => w i z.1 * w i z.2
  let W := fun h : I → A × A => ∏ i, P i (h i)
  have hW (h : I → A × A) : 0 ≤ W h :=
    prod_nonneg fun i _ => mul_nonneg (hw i _) (hw i _)
  have hW1 : (𝔼 h, W h) = 1 := by
    unfold W
    rw [mean_pi P]
    exact prod_eq_one (fun i _ => pair_unit w hw1 i)
  let Z := fun h : I → A × A => fun x : A =>
    ∏ u ∈ s.powerset, f (Function.update (corner h u) a x)
  let X := fun h => 𝔼 x, w a x * Z h x
  have no : ∀ u ∈ s.powerset, a ∉ u := fun u hu hh => ha (mem_powerset.mp hu hh)
  have h1 (h : I → A × A) :
      (𝔼 z, P a z * cube s (fun t => f t * g t) (Function.update h a z)) =
      X h * cube s g h := by
    unfold X
    rw [mean_pair, expect_mul]
    refine expect_congr rfl fun x _ => ?_
    have hc (y : A) : cube s (fun t => f t * g t) (Function.update h a (x,y)) =
        Z h x * cube s g h := by
      dsimp [Z, cube]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun u hu => ?_
      rw [corner_update (no u hu),hfix]
    calc
      _ = 𝔼 y, (w a x * Z h x * cube s g h) * w a y := by
        refine expect_congr rfl fun y _ => ?_
        rw [hc]
        dsimp [P]
        ring
      _ = _ := by rw [← mul_expect, hw1, mul_one]
  have h2 (h : I → A × A) :
      (𝔼 z, P a z * cube (insert a s) f (Function.update h a z)) = (X h)^2 := by
    unfold X
    rw [mean_pair, sq, Fintype.expect_mul_expect]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    have hc : cube (insert a s) f (Function.update h a (x,y)) = Z h x * Z h y := by
      dsimp [cube,Z]
      rw [prod_powerset_insert ha]
      congr 1
      · exact prod_congr rfl fun u hu => by rw [corner_update (no u hu)]
      · exact prod_congr rfl fun u _ => by rw [corner_insert]
    rw [hc]
    dsimp [P]
    ring
  change (𝔼 h, (∏ i, P i (h i)) * cube s (fun t => f t * g t) h)^2 ≤
    𝔼 h, (∏ i, P i (h i)) * cube (insert a s) f h
  rw [weighted_change P (pair_unit w hw1) a (cube s _),
    weighted_change P (pair_unit w hw1) a (cube (insert a s) _)]
  simp_rw [h1, h2]
  have hc := mass_sq W (fun h => X h * cube s g h) hW
  rw [hW1, one_mul] at hc
  apply hc.trans
  apply expect_le_expect
  intro h _
  apply mul_le_mul_of_nonneg_left _ (hW h)
  rw [mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  have hh : |cube s g h| ≤ 1 := by
    rw [cube, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun u _ => hg _)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2

/-- Box Cauchy--Schwarz under independent coordinate densities of mean one.
The last squaring ensures that the cube average itself is nonnegative. -/
lemma weighted_box_cs [Nonempty I] (w : I → A → ℝ)
    (f : (I → A) → ℝ) (g : I → (I → A) → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (hg : ∀ i h, |g i h| ≤ 1)
    (hfix : ∀ i h y, g i (Function.update h i y) = g i h) :
    |𝔼 t : I → A, (∏ i, w i (t i)) * (f t * ∏ i, g i t)| ^ (2 ^ Fintype.card I) ≤
      𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) * cube univ f h := by
  let C := fun (s : Finset I) (F : (I → A) → ℝ) =>
    𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) * cube s F h
  have aux (s : Finset I) (F : (I → A) → ℝ) :
      |𝔼 t : I → A, (∏ i, w i (t i)) * (F t * ∏ i ∈ s, g i t)| ^ (2 ^ s.card) ≤
        |C s F| ∧ (s.Nonempty → 0 ≤ C s F) := by
    induction s using Finset.induction_on generalizing F with
    | empty =>
      have hc (h : I → A × A) : corner h ∅ = fun i => (h i).1 := by funext i; simp [corner]
      refine ⟨?_, by simp⟩
      simpa [C, cube, hc] using (congrArg abs (weighted_fst w hw1 F)).symm.le
    | @insert a s ha ih =>
      have hd := (ih (fun t => F t * g a t)).1
      have hp := pow_le_pow_left₀ (by positivity) hd 2
      rw [sq_abs] at hp
      have hs := hp.trans (weighted_cube_step w hw hw1 ha F (g a) (hg a) (hfix a))
      refine ⟨?_, fun _ => (sq_nonneg _).trans hs⟩
      rw [card_insert_of_notMem ha, pow_succ, pow_mul]
      simp_rw [prod_insert ha, ← mul_assoc (F _) (g a _)]
      exact hs.trans (le_abs_self _)
  have h := aux univ f
  simpa only [card_univ, abs_of_nonneg (h.2 univ_nonempty)] using h.1

/-- The outer mass may be arbitrary, including zero. -/
lemma weighted_box_cs_avg [Nonempty I] {Z : Type} [Fintype Z] (w : I → A → ℝ) (M : Z → ℝ)
    (f : Z → (I → A) → ℝ) (g : Z → I → (I → A) → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1) (hM : ∀ z, 0 ≤ M z)
    (hg : ∀ z i h, |g z i h| ≤ 1)
    (hfix : ∀ z i h y, g z i (Function.update h i y) = g z i h) :
    |𝔼 z, M z * 𝔼 t : I → A, (∏ i, w i (t i)) * (f z t * ∏ i, g z i t)| ^
      (2 ^ Fintype.card I) ≤
    (𝔼 z, M z) ^ (2 ^ Fintype.card I - 1) *
      𝔼 z, M z * 𝔼 h : I → A × A, (∏ i, w i (h i).1 * w i (h i).2) * cube univ (f z) h := by
  apply (weighted_pow_expect M
    (fun z => 𝔼 t : I → A, (∏ i, w i (t i)) * (f z t * ∏ i, g z i t)) hM (Fintype.card I)).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (expect_nonneg (fun z _ => hM z)) _)
  exact expect_le_expect fun z _ => mul_le_mul_of_nonneg_left
    (weighted_box_cs w (f z) (g z) hw hw1 (hg z) (hfix z)) (hM z)

end Box
end ExactGaps.Fast
end

end WeightedBox

section ClampBox

open Finset
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
open scoped BigOperators

private def clamped (a b : ℝ) := if |a| ≤ b then a / b else 0

private lemma clamped_le (a b : ℝ) : |clamped a b| ≤ 1 := by
  unfold clamped
  split
  next h =>
    rcases ((abs_nonneg a).trans h).eq_or_lt with hb | hb
    · simp [← hb]
    · rwa [abs_div, abs_of_pos hb, div_le_one hb]
  next => simp

private lemma clamped_mul {a b : ℝ} (h : |a| ≤ b) : b * clamped a b = a := by
  rw [clamped, ite_eq_left h]
  by_cases hb : b = 0
  · rw [hb] at h
    simp [abs_nonpos_iff.mp h]
  · exact mul_div_cancel₀ a hb

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {H : ℕ} [NeZero H]

/-- Periodicity lets us normalize independently of each factor's own coordinate.
The bounds on the factors are only needed on the support of the product weight. -/
lemma clamp_box (d : I → ℕ) (d0 c : ℕ) (w : I → Fin H → ℝ)
    (F : ℕ → ℝ) (g : I → ℕ → ℝ) (mask : I → Fin H → ℝ) (M : Fin H → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (hg : ∀ i, Periodic (d i) (g i)) (hm : ∀ i u, 0 ≤ mask i u)
    (hM : ∀ u, M u = ∏ i, mask i u)
    (hs : ∀ u : Fin H, ∀ t : I → Fin H, (∏ i, w i (t i)) ≠ 0 →
      ∀ i, |g i (c + d0 * u.val + move d t)| ≤ mask i u) :
    |𝔼 u : Fin H, 𝔼 t : I → Fin H, (∏ i, w i (t i)) *
      (F (c + d0 * u.val + move d t) * ∏ i, g i (c + d0 * u.val + move d t))| ^
      (2 ^ Fintype.card I) ≤
    (𝔼 u, M u) ^ (2 ^ Fintype.card I - 1) * 𝔼 u, M u *
      𝔼 h : I → Fin H × Fin H, (∏ i, w i (h i).1 * w i (h i).2) *
        cube univ (fun t => F (c + d0 * u.val + move d t)) h := by
  let f := fun (u : Fin H) (t : I → Fin H) => F (c + d0 * u.val + move d t)
  let G := fun (u : Fin H) (i : I) (t : I → Fin H) =>
    clamped (g i (c + d0 * u.val + move d t)) (mask i u)
  have hM0 (u : Fin H) : 0 ≤ M u := by
    rw [hM]
    exact prod_nonneg fun i _ => hm i u
  have hG (u : Fin H) (i : I) (t : I → Fin H) : |G u i t| ≤ 1 :=
    clamped_le _ _
  have hfix (u : Fin H) (i : I) (t : I → Fin H) (y : Fin H) :
      G u i (Function.update t i y) = G u i t := by
    let base := c + d0 * u.val + ∑ j ∈ univ.erase i, d j * (t j).val
    have ht (z : Fin H) : c + d0 * u.val + move d (Function.update t i z) =
        base + d i * z.val := by
      unfold move base
      rw [← sum_erase_add _ _ (mem_univ i), ← add_assoc, Function.update_self]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    have ht' := ht (t i)
    rw [Function.update_eq_self] at ht'
    unfold G
    rw [ht, ht', hg i base, hg i base]
  have heq (u : Fin H) :
      (𝔼 t : I → Fin H, (∏ i, w i (t i)) *
        (F (c + d0 * u.val + move d t) * ∏ i, g i (c + d0 * u.val + move d t))) =
      M u * 𝔼 t : I → Fin H, (∏ i, w i (t i)) * (f u t * ∏ i, G u i t) := by
    rw [mul_expect]
    refine expect_congr rfl fun t _ => ?_
    by_cases ht : (∏ i, w i (t i)) = 0
    · simp only [ht, zero_mul, mul_zero]
    have hp : (∏ i, g i (c + d0 * u.val + move d t)) = M u * ∏ i, G u i t := by
      rw [hM, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => (clamped_mul (hs u t ht i)).symm
    rw [hp]
    unfold f
    ring
  simp_rw [heq]
  exact weighted_box_cs_avg w M f G hw hw1 hM0 hG hfix

end ExactGaps.Fast
end

end ClampBox

section WeightedShift

open Finset
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {H N : ℕ} [NeZero H] [NeZero N]

/-- Average over one uniform shift and independent weighted shifts. Periodicity
keeps the outer factor fixed, and each coordinate costs at most D * H at the boundary. -/
lemma weighted_shift_bound (d : I → ℕ) (d0 : ℕ) (w : I → Fin H → ℝ)
    (F W : ℕ → ℝ) (g : I → ℕ → ℝ) {D : ℕ} {ε U R : ℝ}
    (hd : ∀ i, d i ≤ D) (hd0 : d0 ≤ D)
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (hu : 0 ≤ U) (hs : ∀ x, |W x * (F x * ∏ i, g i x)| ≤ U)
    (hW : (𝔼 x : Fin N, |W x.val|) ≤ R)
    (hwp : ∀ i, Periodic (d i) W) (hwp0 : Periodic d0 W) (he : 0 ≤ ε)
    (hbox : ∀ c : ℕ, |𝔼 u : Fin H, 𝔼 t : I → Fin H, (∏ i, w i (t i)) *
      (F (c + d0 * u.val + move d t) * ∏ i, g i (c + d0 * u.val + move d t))| ≤ ε) :
    |𝔼 x : Fin N, W x.val * (F x.val * ∏ i, g i x.val)| ≤
      2 * U * (((Fintype.card I + 1) * (D * H) : ℕ) : ℝ) / N + R * ε := by
  let A := fun x : ℕ => W x * (F x * ∏ i, g i x)
  let P := fun t : I → Fin H => ∏ i, w i (t i)
  let v := fun (u : Fin H) (t : I → Fin H) => d0 * u.val + move d t
  let L := fun (x : Fin N) (u : Fin H) (t : I → Fin H) => A (x.val + v u t)
  let E := 2 * U * (((Fintype.card I + 1) * (D * H) : ℕ) : ℝ) / N
  have hP (t : I → Fin H) : 0 ≤ P t := prod_nonneg fun i _ => hw i _
  have hP1 : (𝔼 t, P t) = 1 := by
    unfold P
    rw [mean_pi w]
    exact prod_eq_one fun i _ => hw1 i
  have low (u : Fin H) (t : I → Fin H) : v u t ≤ (Fintype.card I + 1) * (D * H) := by
    have hm : move d t ≤ Fintype.card I * (D * H) := by
      apply le_trans (sum_le_sum (g := fun _ => D * H)
        (fun i _ => Nat.mul_le_mul (hd i) (t i).isLt.le))
      simp
    rw [Nat.add_mul, one_mul, add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul hd0 u.isLt.le) hm
  have boundary (u : Fin H) :
      |(𝔼 x : Fin N, A x.val) - 𝔼 t, P t * 𝔼 x, L x u t| ≤ E := by
    rw [← one_mul (𝔼 x : Fin N, A x.val), ← hP1, expect_mul, ← expect_sub_distrib]
    apply (abs_expect_le _ _).trans
    apply le_trans (b := 𝔼 t, P t * E)
    · apply expect_le_expect
      intro t _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hP t), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (shift1 A hu hs (low u t)) (hP t)
    · rw [← expect_mul, hP1, one_mul]
  refine abs_total (y := 𝔼 u, 𝔼 t, P t * 𝔼 x, L x u t) ?_ ?_
  · change |(𝔼 x : Fin N, A x.val) - _| ≤ E
    rw [← Fintype.expect_const (ι := Fin H) (𝔼 x : Fin N, A x.val), ← expect_sub_distrib]
    exact mean_abs boundary
  · have fixed (c : ℕ) (s : Finset I) (t : I → Fin H) :
        W (c + ∑ i ∈ s, d i * (t i).val) = W c := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, add_comm (d a * _), ← add_assoc, hwp a]
        exact ih
    have point (x : Fin N) (u : Fin H) (t : I → Fin H) :
        P t * L x u t = W x.val * (P t * (F (x.val + d0 * u.val + move d t) *
          ∏ i, g i (x.val + d0 * u.val + move d t))) := by
      simp only [L, A, v, ← add_assoc, move, fixed, hwp0 x.val]
      ring
    have swap (u : Fin H) : (𝔼 t, P t * 𝔼 x, L x u t) = 𝔼 x, 𝔼 t, P t * L x u t := by
      simp_rw [mul_expect]
      rw [expect_comm]
    simp_rw [swap]
    rw [expect_comm]
    apply (abs_expect_le _ _).trans
    apply le_trans (b := 𝔼 x : Fin N, |W x.val| * ε)
    · apply expect_le_expect
      intro x _
      simp_rw [point, ← mul_expect]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbox x.val) (abs_nonneg _)
    · rw [← expect_mul]
      exact mul_le_mul_of_nonneg_right hW he

end ExactGaps.Fast
end

end WeightedShift

section FastPrice

noncomputable section
namespace ExactGaps.Fast.Scale
open ExactGaps.Fixed

variable (s : Scale)

private lemma price_budget (i : s.I) :
    8*s.v + s.v * (62*s.D*s.v + 1) ≤ s.u i := by
  have h : 100000 * s.D * s.v ^ 2 ≤ s.u i := s.hs i
  have hv : s.v ≤ s.D * s.v^2 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ s.hD)
  nlinarith only [h,hv,Nat.zero_le s.v]

private lemma price_saving (i : s.I) :
    saving (s.B i) (s.W ^ s.u i) s.v ^ s.l ≤ 1 / s.G^(62*s.D*s.v+1) := by
  have p := s.wp'
  have hv : 1 ≤ s.v := pow_pos (by decide : 0 < (2:ℕ)) _
  have hb : saving (s.B i) (s.W^s.u i) s.v ≤
      (s.W:ℝ) ^ (8*s.v) / (s.W:ℝ) ^ s.u i := by
    unfold saving B
    rw [Nat.cast_pow,pow_add,mul_div_cancel_left₀ _ (pow_pos p _).ne',
      ←mul_div_assoc,←pow_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (s.W:ℝ)^(6*s.v) * (s.W:ℝ)^(s.v+1) := by gcongr; exact_mod_cast s.vmax
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ s.w1 (by omega)
  apply le_trans (pow_le_pow_left₀ (by unfold saving B; positivity) hb _)
  unfold G
  rw [div_pow,←pow_mul,←pow_mul,←pow_mul]
  apply pay s.w1 le_rfl
  unfold b
  convert Nat.mul_le_mul_right s.l (s.price_budget i) using 1
  ring

/-- The two contributions fit in the same budget after collecting at most
    twice the number of vertices in powers of the loss factor. -/
lemma cube_price (i : s.I) {U : ℝ} (hU : 1 ≤ U) :
    (s.G^(11*s.D)*U)^(s.v-1) *
      (1/s.G^(19*s.R) + (s.G^(11*s.D)*U) * (s.G^(11*s.D)*U)^(2*s.D) *
        saving (s.B i) (s.W ^ s.u i) s.v ^ s.l) ≤
      (U^2 / s.G^(40*s.D)) ^ s.v := by
  have hv : 1 ≤ s.v := pow_pos (by decide : 0 < (2:ℕ)) _
  have hD : 2*s.D ≤ s.v := by
    have h := Nat.lt_two_pow_self (n := s.D-1)
    have h' : s.D ≤ 2^(s.D-1) := by omega
    have e : 2 * 2^(s.D-1) = s.v := by
      rw [←pow_succ',Nat.sub_add_cancel s.hD]
    exact (Nat.mul_le_mul_left 2 h').trans e.le
  have hr : 62*s.D*s.v+1 ≤ 19*s.R := by
    have h := Nat.le_mul_of_pos_left (62*s.D*s.v+1) hv
    have h' := s.price_budget i
    have h'' := s.hU i
    omega
  have hg := s.gp
  let T := s.G^(11*s.D)*U
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.g1) hU
  have ht : 0 < T := by linarith
  have ht1 : T^(s.v-1) ≤ T^(2*s.v) := pow_le_pow_right₀ hT (by omega)
  have ht2 : T^(s.v-1) * (T * T^(2*s.D)) ≤ T^(2*s.v) := by
    rw [←mul_assoc,←pow_succ,←pow_add]
    exact pow_le_pow_right₀ hT (by omega)
  have hd : 1/s.G^(19*s.R) ≤ 1/s.G^(62*s.D*s.v+1) :=
    one_div_le_one_div_of_le (pow_pos hg _) (pow_le_pow_right₀ s.g1 hr)
  rw [mul_add, ←mul_assoc (T^(s.v-1)) (T * T^(2*s.D))]
  calc
    _ ≤ T^(2*s.v) * (1/s.G^(62*s.D*s.v+1)) +
        T^(2*s.v) * (1/s.G^(62*s.D*s.v+1)) := by
      exact add_le_add (mul_le_mul ht1 hd (by positivity) (by positivity))
        (mul_le_mul ht2 (s.price_saving i) (by unfold saving B; positivity) (by positivity))
    _ ≤ T^(2*s.v) * (1/s.G^(62*s.D*s.v)) := by
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (half_pay s.g2 _) (by positivity)
    _ = _ := by
      unfold T
      rw [mul_pow, div_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←mul_div_assoc, mul_one,
        show 62*s.D*s.v = 11*s.D*(2*s.v) + 40*s.D*s.v by ring, pow_add]
      exact mul_div_mul_left _ _ (pow_pos hg _).ne'

end ExactGaps.Fast.Scale
end

end FastPrice
