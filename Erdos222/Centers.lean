module

public import Erdos222.Masks
public import Erdos222.Collisions

@[expose] public section

/-! Cancellation of isolated prime labels and the bound for the central cube. -/

section PeriodicFourier

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast

/-! Split the interval into complete periods and a remainder. On the complete
periods the same local sum is multiplied by a geometric progression. -/

private def wave (F : ℕ → ℝ) (α : ℝ) (x : ℕ) : ℂ :=
  (F x : ℂ) * e (x * α)

private lemma wave_mean (F : ℕ → ℝ) (α : ℝ) (H : ℕ) :
    ‖𝔼 x : Fin H, (F x.val : ℂ) * e (x.val * α)‖ =
      ‖∑ x ∈ range H, wave F α x‖ / H := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range (wave F α), norm_div, Complex.norm_natCast]
  rfl

private lemma range_norm_bound {f : ℕ → ℂ} {N : ℕ} {B : ℝ}
    (h : ∀ x ∈ range N, ‖f x‖ ≤ B) :
    ‖∑ x ∈ range N, f x‖ ≤ N * B := by
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    norm_sum_le_of_le (range N) (n := fun _ => B) h

private lemma wave_bound {F : ℕ → ℝ} {B : ℝ} (h : ∀ x, |F x| ≤ B)
    (α : ℝ) (x : ℕ) : ‖wave F α x‖ ≤ B := by
  simpa only [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one] using h x

private lemma complete_periods {P : ℕ} {F : ℕ → ℝ} (hF : Fixed.Periodic P F)
    (α : ℝ) (k : ℕ) :
    (∑ x ∈ range (P * k), wave F α x) =
      (∑ x ∈ range P, wave F α x) * ∑ j ∈ range k, e (j * (P * α)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.add_comm, wave, hF x k, wave, Nat.cast_add, Nat.cast_mul,
      show ((x : ℝ) + P * k) * α = x * α + k * (P * α) by ring, e_add, mul_assoc]

private lemma period_bound {P : ℕ} {F : ℕ → ℝ} {B : ℝ} (hP : 0 < P)
    (hB : 0 ≤ B) (hF : Fixed.Periodic P F) (hbound : ∀ x, |F x| ≤ B)
    (α : ℝ) (H : ℕ) :
    ‖∑ x ∈ range H, wave F α x‖ ≤ ‖∑ x ∈ range P, wave F α x‖ *
      ‖∑ j ∈ range (H / P), e (j * (P * α))‖ + P * B := by
  conv_lhs => rw [← Nat.div_add_mod H P, sum_range_add, complete_periods hF]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  apply add_le_add_right
  exact (range_norm_bound (fun x _ => wave_bound hbound α (P * (H / P) + x))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt H hP).le) hB)

/-- Outside every δ-neighborhood of a multiple of 1/P, cancellation of
the progression over the complete periods bounds the interval average. -/
lemma periodic_fourier_far {P H : ℕ} {α δ B : ℝ} {F : ℕ → ℝ}
    (hP : 0 < P) (hH : 0 < H) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hF : Fixed.Periodic P F) (hbound : ∀ x, |F x| ≤ B)
    (hfar : ∀ z : ℤ, δ < |α - z / (P : ℝ)|) :
    ‖𝔼 x : Fin H, (F x.val : ℂ) * e (x.val * α)‖ ≤ 4 * P * B / (H * δ) := by
  have hPr : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hsep (z : ℤ) : δ ≤ |(P : ℝ) * α - z| := by
    rw [show (P : ℝ) * α - z = P * (α - z / (P : ℝ)) by
      rw [mul_sub, mul_div_cancel₀ _ (by positivity : (P : ℝ) ≠ 0)], abs_mul, Nat.abs_cast]
    exact (hfar z).le.trans (le_mul_of_one_le_left (abs_nonneg _) hPr)
  have hδ' : δ ≤ 1 := by
    exact (hsep (round (P * α))).trans ((abs_sub_round _).trans (by norm_num))
  rw [wave_mean, mul_comm (H : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (period_bound hP hB hF hbound α H).trans
  have hp := range_norm_bound (N := P) (f := wave F α) (fun x _ => wave_bound hbound α x)
  refine (add_le_add_left (mul_le_mul hp (norm_sum_e_le hδ hsep)
    (norm_nonneg _) (by positivity)) _).trans ?_
  rw [le_div_iff₀ hδ, add_mul, mul_assoc _ (1 / δ), div_mul_cancel₀ _ hδ.ne']
  have hb : 0 ≤ (P : ℝ) * B := by positivity
  nlinarith only [hb, mul_le_mul_of_nonneg_left hδ' hb]

private lemma e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x - y| := by
  rw [show e x - e y = (e (x - y) - 1) * e y by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel], norm_mul, norm_e, mul_one,
    e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [show 2 * Real.pi * (x - y) / 2 = Real.pi * (x - y) by ring,
    abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

private lemma local_sum_stability {F : ℕ → ℝ} {α β δ B : ℝ} {P : ℕ}
    (hbound : ∀ x, |F x| ≤ B) (hnear : |α - β| ≤ δ) :
    ‖∑ x ∈ range P, wave F α x‖ ≤
      ‖∑ x ∈ range P, wave F β x‖ + P * (8 * P * B * δ) := by
  rw [← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← sum_sub_distrib]
  apply range_norm_bound
  intro x hx
  have hxP : (x : ℝ) ≤ P := by exact_mod_cast (mem_range.mp hx).le
  have hB := (abs_nonneg _).trans (hbound x)
  rw [wave, wave, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul (hbound x) (e_lipschitz _ _) (norm_nonneg _) hB).trans
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  have h := mul_le_mul hxP hnear (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 8)) hB).trans_eq (by ring)

/-- Close to z/P, only one period needs a phase comparison. The other
complete periods are bounded by the triangle inequality. -/
lemma periodic_fourier_near {P H : ℕ} {α δ B : ℝ} {F : ℕ → ℝ} {z : ℤ}
    (hP : 0 < P) (hH : 0 < H) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hF : Fixed.Periodic P F) (hbound : ∀ x, |F x| ≤ B)
    (hnear : |α - z / (P : ℝ)| ≤ δ) :
    ‖𝔼 x : Fin H, (F x.val : ℂ) * e (x.val * α)‖ ≤
      ‖𝔼 x : Fin P, (F x.val : ℂ) * e (x.val * (z / (P : ℝ)))‖ +
        20 * P * B * (δ + 1 / (H : ℝ)) := by
  have hk : ‖∑ j ∈ range (H / P), e (j * (P * α))‖ ≤ (H : ℝ) / P := by
    apply (range_norm_bound (N := H / P) (f := fun j => e (j * (P * α)))
      (fun j _ => (norm_e _).le)).trans
    rw [mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self H P
  have hs := local_sum_stability (P := P) hbound hnear
  rw [wave_mean, wave_mean]
  refine (div_le_div_of_nonneg_right (period_bound hP hB hF hbound α H)
    (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right (add_le_add_left
    (mul_le_mul hs hk (norm_nonneg _) (by positivity)) _) (by positivity)).trans ?_
  calc
    _ = ‖∑ x ∈ range P, wave F (z / (P : ℝ)) x‖ / P +
        (8 * P * B * δ + 1 * P * B * (1 / (H : ℝ))) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_add (20 * (P : ℝ) * B)]
      gcongr <;> norm_num

end ExactGaps.Fast
end

end PeriodicFourier

section CancelRaw

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

private lemma phase_translate {n : ℕ} (hn : 0 < n) {β : ℝ} {z : ℤ}
    (hz : β = (z : ℝ) / n) (u k : ℕ) :
    e (((u + n * k : ℕ) : ℝ) * β) = e (u * β) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he : (n : ℝ) * k * β = ((k * z : ℤ) : ℝ) := by
    rw [hz]
    push_cast
    field_simp
  rw [Nat.cast_add, Nat.cast_mul, add_mul, he, e_add, e_int, mul_one]

private lemma mean_translate {n : ℕ} (hn : 0 < n) (F : ℕ → ℂ)
    (hf : ∀ u l, F (u + n * l) = F u) (k : ℕ) :
    (𝔼 u : Fin n, F (u.val + k)) = 𝔼 u : Fin n, F u.val := by
  let : NeZero n := ⟨hn.ne'⟩
  apply Fintype.expect_equiv (Equiv.addRight (Fin.ofNat n k))
  intro u
  change F (u.val + k) = F (u + (Fin.ofNat n k)).val
  rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  exact (congrArg F (Nat.mod_add_div (u.val + k) n).symm).trans (hf _ _)

private lemma single_orbit {B : Type} [Fintype B] (q : B → Pr)
    (f : (i : B) → Res (q i) → ℝ) (j : B) (hf : (𝔼 z, f j z) = 0)
    (x : B → ℕ) (d J : ℕ) (hd : (d * J).Coprime (q j).val)
    (hJ : ∀ i, i ≠ j → (q i).val ^ 2 ∣ J) (u : ℕ) :
    (𝔼 t : Res (q j), ∏ i, f i ((x i + d * (u + J * t.val) : ℕ) : Res (q i))) = 0 := by
  classical
  let b (i : B) : Res (q i) := ((x i + d * u : ℕ) : Res (q i))
  let T := (ZMod.unitOfCoprime (d * J) (hd.pow_right 2)).mulLeft.trans (Equiv.addLeft (b j))
  let C := ∏ i ∈ univ.erase j, f i (b i)
  have hi (t : Res (q j)) :
      (∏ i, f i ((x i + d * (u + J * t.val) : ℕ) : Res (q i))) = f j (T t) * C := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    · apply congrArg (f j)
      change _ = b j + (ZMod.unitOfCoprime (d * J) (hd.pow_right 2)).mulLeft t
      rw [Units.mulLeft_apply, ZMod.coe_unitOfCoprime]
      dsimp only [b]
      rw [show x j + d * (u + J * t.val) = x j + d * u + d * J * t.val by ring,
        Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    · refine prod_congr rfl fun i hi => ?_
      have hz : (J : Res (q i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        (hJ i (mem_erase.mp hi).1)
      simp [hz, b]
  simp_rw [hi]
  rw [← expect_mul, Fintype.expect_equiv T (fun t => f j (T t)) (f j) (fun _ => rfl),
    hf, zero_mul]

private lemma orbit_mean_zero {n : ℕ} (hn : 0 < n) {I : Type} [Fintype I] [Nonempty I]
    (F : ℕ → ℂ) (hf : ∀ u l, F (u + n * l) = F u)
    (k : I → ℕ) (hmean : ∀ u, (𝔼 i, F (u + k i)) = 0) :
    (𝔼 u : Fin n, F u.val) = 0 := by
  calc
    _ = 𝔼 _i : I, 𝔼 u : Fin n, F u.val := (expect_const univ_nonempty _).symm
    _ = 𝔼 i : I, 𝔼 u : Fin n, F (u.val + k i) :=
      expect_congr rfl fun i _ => (mean_translate hn F hf (k i)).symm
    _ = 0 := by rw [expect_comm]; exact expect_eq_zero fun u _ => hmean u.val

/-- If a slot is used once and not by the reference assignment, its square
modulus can be averaged out while both rational phases stay fixed. -/
theorem cancel_raw {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    {P : A → Type} [∀ a, DecidableEq (P a)]
    (q : (a : A) → P a → Pr) (hq : Function.Injective (Sigma.uncurry q))
    (f : (a : A) → (p : P a) → Res (q a p) → ℝ) (hf : ∀ a p, (𝔼 z, f a p z) = 0)
    (d0 : ℕ) (hd0 : ∀ a p, d0.Coprime (q a p).val)
    (r ref : Assign P V) (hr : ¬ Rare r ref) (x : A → V → ℕ) (z : ℤ) (β : ℝ)
    (hz : β = (z : ℝ) / denom q ref) (hy : ∃ y : ℤ, β = (y : ℝ) / denom q r) :
    (𝔼 u : Fin (denom q r), (raw q f r d0 x u.val : ℂ) * e (u.val * β)) = 0 := by
  classical
  unfold Rare at hr
  push Not at hr
  obtain ⟨a, v, hu, hmiss⟩ := hr
  let ξ : Sigma P := ⟨a, r a v⟩
  let Q : Sigma P → Pr := Sigma.uncurry q
  let p := q a (r a v)
  have href : ξ ∉ used ref := by
    intro h
    obtain ⟨⟨i, w⟩, _, he⟩ := mem_image.mp h
    change (⟨i, ref i w⟩ : Sigma P) = ⟨a, r a v⟩ at he
    obtain ⟨hi, hw⟩ := Sigma.mk.inj he
    subst i
    exact hmiss (mem_image.mpr ⟨w, mem_univ _, eq_of_heq hw⟩)
  let L := (used r).erase ξ
  let J := denom q ref * period Q L
  have hcop (S : Finset (Sigma P)) (hS : ξ ∉ S) : (period Q S).Coprime p.val := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.pow_left
    apply (Nat.coprime_primes (Q i).property p.property).mpr
    intro he
    exact hS ((show i = ξ from hq (Subtype.ext he)) ▸ hi)
  have hd : (d0 * J).Coprime p.val := (hd0 _ _).mul_left
    ((hcop (used ref) href).mul_left (hcop L (notMem_erase _ _)))
  let q' (i : A × V) := q i.1 (r i.1 i.2)
  have hJ (i : A × V) (hi : i ≠ (a, v)) : (q' i).val ^ 2 ∣ J := by
    rcases i with ⟨b, w⟩
    have hne : (⟨b, r b w⟩ : Sigma P) ≠ ξ := by
      intro he
      obtain ⟨hb, hw⟩ := Sigma.mk.inj he
      subst b
      exact hi (Prod.ext rfl (hu w (eq_of_heq hw)))
    have hmem : (⟨b, r b w⟩ : Sigma P) ∈ L :=
      mem_erase.mpr ⟨hne, mem_image.mpr ⟨(b,w), mem_univ _, rfl⟩⟩
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => (Q t).val ^ 2) hmem) _
  have hperiod (u l : ℕ) :
      (raw q f r d0 x (u + denom q r * l) : ℂ) *
        e (((u + denom q r * l : ℕ) : ℝ) * β) =
      (raw q f r d0 x u : ℂ) * e (u * β) := by
    obtain ⟨y, hy'⟩ := hy
    rw [phase_translate (denom_pos q r) hy']
    have he : raw q f r d0 x (u + denom q r * l) = raw q f r d0 x u := by
      refine prod_congr rfl fun i _ => prod_congr rfl fun w _ => ?_
      have hzero : (denom q r : Res (q i (r i w))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (denom_dvd q r i w)
      simp [hzero]
    rw [he]
  refine orbit_mean_zero (denom_pos q r)
    (fun u => (raw q f r d0 x u : ℂ) * e (u * β)) hperiod (fun t : Res p => J * t.val) ?_
  intro u
  have hraw : (𝔼 t : Res p, raw q f r d0 x (u + J * t.val)) = 0 := by
    have hs := single_orbit q' (fun i => f i.1 (r i.1 i.2)) (a,v) (hf a (r a v))
      (fun i => x i.1 i.2) d0 J hd hJ u
    simp_rw [Fintype.prod_prod_type] at hs
    exact hs
  have hp (t : Res p) : e (((u + J * t.val : ℕ) : ℝ) * β) = e (u * β) := by
    unfold J
    rw [Nat.mul_assoc, phase_translate (denom_pos q ref) hz]
  simp_rw [hp]
  rw [← expect_mul, ← Complex.ofReal_expect, hraw, Complex.ofReal_zero, zero_mul]

end ExactGaps.Fast
end

end CancelRaw

section RawBound

open Finset
open scoped BigOperators Classical
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

/-! A rational reference identifies the only local Fourier coefficient
that can survive averaging over an interval of length H. -/

private lemma denom_cast_bound (s : Scale) {d : ℕ} (hd : d ≤ s.Q ^ s.b) :
    (d : ℝ) ≤ s.G ^ (4 * s.R) := by
  calc
    _ ≤ (s.Q : ℝ)^s.b := by exact_mod_cast hd
    _ = _ := by rw [s.castQ, Scale.G, ← pow_mul, ← pow_mul, mul_comm (4 * s.R)]

private lemma raw_error (s : Scale) {d : ℕ} (hd : d ≤ s.Q ^ s.b) :
    40 * (d : ℝ) * s.G^s.R / s.G^(32*s.R) ≤ 1 / s.G^(22*s.R) := by
  have hg := s.gp
  have h40 : 40 ≤ s.G := by
    apply le_trans _ s.wg
    exact_mod_cast (show 40 ≤ s.W by have := s.hw'; omega)
  refine pay s.g1 (a := 1 + 4 * s.R + s.R) ?_ (by have := s.rpos; omega)
  rw [pow_add, pow_add, pow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h40 (denom_cast_bound s hd) (by positivity) hg.le) (by positivity)

private lemma raw_error_near (s : Scale) {d : ℕ} (hd : d ≤ s.Q ^ s.b) :
    20 * (d : ℝ) * s.G^s.R * (1 / s.G^(32*s.R) + 1 / (s.H : ℝ)) ≤
      1 / s.G^(22*s.R) := by
  have hg := s.gp
  have hh : 1 / (s.H : ℝ) ≤ 1 / s.G^(32*s.R) := by
    rw [s.castH]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ s.g1 (by omega))
  apply le_trans _ (raw_error s hd)
  apply (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity)).trans
  exact le_of_eq (by ring)

private lemma raw_error_far (s : Scale) {d : ℕ} (hd : d ≤ s.Q ^ s.b) :
    4 * (d : ℝ) * s.G^s.R / ((s.H : ℝ) * (1 / s.G^(32*s.R))) ≤
      1 / s.G^(22*s.R) := by
  have hg := s.gp
  have he : (s.H : ℝ) * (1 / s.G^(32*s.R)) = s.G^(32*s.R) := by
    rw [s.castH, show 64*s.R = 32*s.R + 32*s.R by omega, pow_add,
      mul_assoc, mul_one_div, div_self (by positivity), mul_one]
  rw [he]
  apply le_trans _ (raw_error s hd)
  gcongr
  norm_num

private lemma unique_reference (s : Scale) {d c : ℕ} {α : ℝ} {y z : ℤ}
    (hd : 0 < d) (hc : 0 < c) (hds : d ≤ s.Q^s.b) (hcs : c ≤ s.Q^s.b)
    (hy : |α - y / (d : ℝ)| ≤ 1 / s.G^(32*s.R))
    (hz : |α - z / (c : ℝ)| ≤ 1 / s.G^(32*s.R)) :
    y / (d : ℝ) = z / (c : ℝ) := by
  have hg := s.gp
  have hgap : 2 * (d : ℝ) * c < s.G^(32*s.R) := by
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ (show 1 < s.G by linarith [s.g2])
      (show 1 + 4 * s.R + 4 * s.R < 32 * s.R by have := s.rpos; omega))
    rw [pow_add, pow_add, pow_one]
    exact mul_le_mul (mul_le_mul s.g2 (denom_cast_bound s hds) (by positivity) hg.le)
      (denom_cast_bound s hcs) (by positivity) (by positivity)
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  obtain ⟨hzl, hzu⟩ := abs_le.mp hz
  have he : |y / (d : ℝ) - z / (c : ℝ)| ≤ 2 * (1 / s.G^(32*s.R)) :=
    abs_le.mpr ⟨by linarith only [hyu, hzl], by linarith only [hyl, hzu]⟩
  have ht : |((y * c - z * d : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [show (y : ℝ) * c - z * d =
      (y / (d : ℝ) - z / (c : ℝ)) * d * c by field_simp,
      abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
    convert (div_lt_one (by positivity : 0 < s.G^(32*s.R))).mpr hgap using 1
    ring
  have hi := Int.abs_lt_one_iff.mp (show |y * c - z * d| < 1 by exact_mod_cast ht)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast sub_eq_zero.mp hi

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] {P : A → Type}
    [∀ a, DecidableEq (P a)]

private lemma raw_period (q : (a : A) → P a → Pr)
    (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    (r : Assign P V) (d0 : ℕ) (x : A → V → ℕ) :
    Periodic (denom q r) (raw q f r d0 x) := by
  intro u k
  refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => ?_
  apply congrArg (f a (r a v))
  have hz : (denom q r : Res (q a (r a v))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (denom_dvd q r a v)
  simp [hz]

/-- With no rational approximation at the period of this assignment, the
entire correlation is bounded by the error term. -/
lemma raw_bound_far (s : Scale) (q : (a : A) → P a → Pr)
    (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    (r : Assign P V) (d0 : ℕ) (x : A → V → ℕ) {α : ℝ}
    (hd : denom q r ≤ s.Q^s.b) (hbound : ∀ u, |raw q f r d0 x u| ≤ s.G^s.R)
    (hfar : ∀ z : ℤ, 1 / s.G^(32*s.R) < |α - z / (denom q r : ℝ)|) :
    ‖𝔼 u : Fin s.H, (raw q f r d0 x u.val : ℂ) * e (u.val * α)‖ ≤
      1 / s.G^(22*s.R) := by
  have hg := s.gp
  have hh : 0 < s.H := pow_pos (pow_pos s.wp _) _
  exact (periodic_fourier_far (denom_pos q r) hh (by positivity) (by positivity)
    (raw_period q f r d0 x) hbound hfar).trans (raw_error_far s hd)

/-- Near a reference assignment, a coefficient at the period of r is zero
unless every prime appearing only once in r is present in the reference. -/
lemma raw_bound_near (s : Scale) (q : (a : A) → P a → Pr)
    (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    (r ref : Assign P V) (d0 : ℕ) (x : A → V → ℕ) {α : ℝ}
    (hq : Function.Injective (Sigma.uncurry q))
    (hd0 : ∀ a p, d0.Coprime (q a p).val) (hf : ∀ a p, (𝔼 z, f a p z) = 0)
    (hd : denom q r ≤ s.Q^s.b) (hdref : denom q ref ≤ s.Q^s.b)
    (hbound : ∀ u, |raw q f r d0 x u| ≤ s.G^s.R)
    (hnear : ∃ z : ℤ, |α - z / (denom q ref : ℝ)| ≤ 1 / s.G^(32*s.R)) :
    ‖𝔼 u : Fin s.H, (raw q f r d0 x u.val : ℂ) * e (u.val * α)‖ ≤
      1 / s.G^(22*s.R) +
        if Rare r ref then (𝔼 u : Fin (denom q r), |raw q f r d0 x u.val|) else 0 := by
  by_cases hlocal : ∃ y : ℤ, |α - y / (denom q r : ℝ)| ≤ 1 / s.G^(32*s.R)
  · obtain ⟨y, hy⟩ := hlocal
    obtain ⟨z, hz⟩ := hnear
    have hg := s.gp
    have hh : 0 < s.H := pow_pos (pow_pos s.wp _) _
    apply (periodic_fourier_near (denom_pos q r) hh (by positivity) (by positivity)
      (raw_period q f r d0 x) hbound hy).trans
    rw [add_comm]
    refine add_le_add (raw_error_near s hd) ?_
    split_ifs with hr
    · apply le_trans (RCLike.norm_expect_le (K := ℂ))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one, le_refl]
    · have he := unique_reference s (denom_pos q r) (denom_pos q ref) hd hdref hy hz
      rw [cancel_raw q hq f hf d0 hd0 r ref hr x z _ he ⟨y, rfl⟩, norm_zero]
  · push Not at hlocal
    apply (raw_bound_far s q f r d0 x hd hbound hlocal).trans
    apply le_add_of_nonneg_right
    split_ifs
    · exact expect_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl

end ExactGaps.Fast
end

end RawBound

section RawMask

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

open scoped Classical
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)

variable {s : Scale} {J : Type} [Fintype J] [DecidableEq J]
  (R : Rack s J) (T : Finset J) (D : (J → Pr) → ℕ) (p : J → Pr)
  [∀ a, Nonempty (P a)]

omit [∀ a, Fintype (P a)] [DecidableEq J] in
/-- One assignment can be chosen for a given frequency, regardless of the
point of the box. Its prime labels contain every isolated label contributing
a nonzero complete Fourier coefficient at that frequency. -/
lemma mask_reference (hq : Function.Injective (Sigma.uncurry q))
    (c d0 : ℕ) (d : I → ℕ)
    (hd0 : ∀ a p, d0.Coprime (q a p).val) (hf : ∀ a p, (𝔼 z, f a p z) = 0)
    (hd : ∀ r : Assign P (Finset I), denom q r ≤ s.Q^s.b)
    (hcp : ∀ r : Assign P (Finset I), ∀ a ∈ T, ∀ b ∈ R.pool a, (denom q r).Coprime b.val)
    (hb : ∀ (r : Assign P (Finset I)) (x : A → Finset I → ℕ) u,
      |raw q f r d0 x u| ≤ s.G^s.R)
    (t : R.Modes T) :
    ∃ ref : Assign P (Finset I), ∀ (r : Assign P (Finset I)) (y : I × Bool → Fin s.H),
      ‖𝔼 u : Fin s.H, (raw q f r d0 (grid A c d y) u.val : ℂ) *
        e (u.val * R.phase T p (D p) t)‖ ≤ 1 / s.G^(22*s.R) +
        (if R.Near T D p t then charge q f r ref c d0 d y else 0) := by
  by_cases h : ∃ r : Assign P (Finset I), ∃ z : ℤ,
      |R.phase T p (D p) t - z / (denom q r : ℝ)| ≤ 1 / s.G^(32*s.R)
  · obtain ⟨ref,hr⟩ := h
    have hn : R.Near T D p t := ⟨denom q ref,denom_pos q ref,hd ref,hcp ref,hr⟩
    refine ⟨ref,fun r y => ?_⟩
    rw [ite_eq_left hn]
    exact raw_bound_near s q f r ref d0 _ hq hd0 hf (hd r) (hd ref) (hb r _) hr
  · push Not at h
    refine ⟨Classical.arbitrary _,fun r y => ?_⟩
    apply (raw_bound_far s q f r d0 _ (hd r) (hb r (grid A c d y)) (h r)).trans
    apply le_add_of_nonneg_right
    split
    · exact charge_nonneg _ _ _ _ _ _ _ _
    · exact le_rfl

omit [∀ a, Fintype (P a)] in
lemma mask_charge (hq : Function.Injective (Sigma.uncurry q))
    (c d0 : ℕ) (d : I → ℕ)
    (hd0 : ∀ a p, d0.Coprime (q a p).val) (hf : ∀ a p, (𝔼 z, f a p z) = 0)
    (hd : ∀ r : Assign P (Finset I), denom q r ≤ s.Q^s.b)
    (hcp : ∀ r : Assign P (Finset I), ∀ a ∈ T, ∀ b ∈ R.pool a, (denom q r).Coprime b.val)
    (hb : ∀ (r : Assign P (Finset I)) (x : A → Finset I → ℕ) u,
      |raw q f r d0 x u| ≤ s.G^s.R)
    (offset : J → ℝ) :
    ∃ ref : R.Modes T → Assign P (Finset I), ∀ (r : Assign P (Finset I))
        (y : I × Bool → Fin s.H),
      |𝔼 u : Fin s.H, R.mask T p offset (D p) u.val *
        raw q f r d0 (grid A c d y) u.val| ≤
      1 / s.G ^ (19 * s.R) + s.G ^ (10 * s.D) *
        ∑ t ∈ univ.filter (R.Near T D p), charge q f r (ref t) c d0 d y := by
  choose ref href using mask_reference q f R T D p hq c d0 d hd0 hf hd hcp hb
  refine ⟨ref, fun r y => ?_⟩
  exact R.mask_sum_le T D p offset _ (fun t => charge q f r (ref t) c d0 d y)
    (fun _ => charge_nonneg _ _ _ _ _ _ _ _) (fun t => href t r y)

section
variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Nonempty X]

omit [Nonempty X] in
lemma mix_weight (a : U → ℝ) (w : Y → ℝ) (g : X → Y → U → ℝ) :
    (𝔼 u, a u * 𝔼 y, w y * 𝔼 x, g x y u) =
    (𝔼 x, 𝔼 y, w y * 𝔼 u, a u * g x y u) := by
  simp_rw [mul_expect, show ∀ u y x, a u * (w y * g x y u) =
    w y * (a u * g x y u) from fun u y x => mul_left_comm _ _ _]
  rw [expect_comm]
  rw [expect_comm (f := fun x y => 𝔼 u, w y * (a u * g x y u))]
  exact expect_congr rfl fun y _ => expect_comm _ _ _

lemma bound_charges (w : Y → ℝ) (g : X → Y → ℝ) (F : X → Y → V → ℝ)
    (S : Finset V) {e c B : ℝ} (hw : ∀ y, 0 ≤ w y) (hw1 : (𝔼 y, w y) = 1)
    (hc : 0 ≤ c) (hg : ∀ x y, |g x y| ≤ e + c * ∑ t ∈ S, F x y t)
    (hF : ∀ t, (𝔼 x, 𝔼 y, w y * F x y t) ≤ B) :
    (𝔼 x, 𝔼 y, w y * g x y) ≤ e + c * S.card * B := by
  calc
    _ ≤ 𝔼 x, 𝔼 y, w y * (e + c * ∑ t ∈ S, F x y t) :=
      expect_le_expect fun x _ => expect_le_expect fun y _ =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg x y)) (hw y)
    _ = e + c * ∑ t ∈ S, 𝔼 x, 𝔼 y, w y * F x y t := by
      have hi (x : X) : (𝔼 y, w y * (e + c * ∑ t ∈ S, F x y t)) =
          e + c * ∑ t ∈ S, 𝔼 y, w y * F x y t := by
        simp only [mul_add, expect_add_distrib, ← expect_mul, hw1, one_mul,
          mul_left_comm (w _) c, ← mul_expect, mul_sum, expect_sum_comm]
      simp only [hi,expect_add_distrib,Fintype.expect_const,← mul_expect,expect_sum_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      have h := sum_le_card_nsmul S (fun t => 𝔼 x, 𝔼 y, w y * F x y t) B (fun t _ => hF t)
      rw [nsmul_eq_mul] at h
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hc)

end

end ExactGaps.Fast
end

end RawMask

section CubeBound

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

open scoped Classical
attribute [local instance] Scale.nzH
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)

variable {s : Scale} {J : Type} [Fintype J] [DecidableEq J]
  (R : Rack s J) (T : Finset J) (D : (J → Pr) → ℕ) (p : J → Pr)
  [∀ a, Nonempty (P a)]

variable [Nonempty I]

/-- The weighted cube has a saving for each of its centre slots.
The main term pays the number of close frequencies and the coordinate
mass bound. The remaining frequencies share a single error. -/
lemma weighted_center (hq : Function.Injective (Sigma.uncurry q))
    (c d0 : ℕ) (d : I → ℕ)
    (hd0 : ∀ a p, d0.Coprime (q a p).val) (hf : ∀ a p, (𝔼 z, f a p z) = 0)
    (hd : ∀ r : Assign P (Finset I), denom q r ≤ s.Q^s.b)
    (hcp : ∀ r : Assign P (Finset I), ∀ a ∈ T, ∀ b ∈ R.pool a, (denom q r).Coprime b.val)
    (hb : ∀ (r : Assign P (Finset I)) (x : A → Finset I → ℕ) u,
      |raw q f r d0 x u| ≤ s.G^s.R)
    (offset : J → ℝ)

    (hdir : ∀ a b i, (d i).Coprime (q a b).val)
    (w : I → Fin s.H → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    {L : ℝ} (hL : 0 ≤ L) (hZ : s.G ^ (10 * s.D) * R.Z T D p ≤ L)
    (hm : ∀ r : Assign P (Finset I), ∀ i (z : Fin (denom q r)),
      (𝔼 x : Fin s.H, if x.val % denom q r = z.val then w i x else 0) ≤ L / (denom q r : ℝ))
    {m : ℕ} (hc : ∀ a, Fintype.card (P a) = m)
    {B : ℝ} (hB : 2 * (m:ℝ) ≤ B)
    (hs : ∀ a p z, |f a p z| ≤ B) (h1 : ∀ a p, (𝔼 z, |f a p z|) ≤ 2) :
    (𝔼 u : Fin s.H, R.mask T p offset (D p) u.val *
      𝔼 h : I → Fin s.H × Fin s.H, (∏ i, w i (h i).1 * w i (h i).2) *
        cube univ (fun t => center q f (c + d0*u.val + move d t)) h) ≤
      1 / s.G^(19*s.R) + L * L ^ (2 * Fintype.card I) *
        saving B m (vertices I) ^ Fintype.card A := by
  obtain ⟨ref,href⟩ := mask_charge q f R T D p hq c d0 d hd0 hf hd hcp hb offset
  let a := fun u : Fin s.H => R.mask T p offset (D p) u.val
  let g := fun (r : Assign P (Finset I)) (y : I × Bool → Fin s.H) (u : Fin s.H) =>
    raw q f r d0 (grid A c d y) u.val
  let F := fun r (y : I × Bool → Fin s.H) t => charge q f r (ref t) c d0 d y
  have hx (u : Fin s.H) :
      (𝔼 h : I → Fin s.H × Fin s.H, (∏ i, w i (h i).1 * w i (h i).2) *
        cube univ (fun t => center q f (c + d0*u.val + move d t)) h) =
      𝔼 y, mass w y * 𝔼 r, g r y u := by
    rw [flat]
    refine expect_congr rfl fun y _ => ?_
    rw [split_mass, raw_cube]
    rfl
  simp_rw [hx]
  rw [mix_weight a (mass w) g]
  have hh := bound_charges (mass w) (fun r y => 𝔼 u, a u * g r y u) F
    (univ.filter (R.Near T D p)) (mass_nonneg hw) (mass_mean hw1)
    (pow_nonneg s.gp.le (10 * s.D)) href
    (fun t => charge_bound q f hq c d0 d hdir w hw hL hm hc hB hs h1 (ref t))
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_assoc L]
  have hBp : 0 ≤ B := (by positivity : 0 ≤ 2 * (m:ℝ)).trans hB
  exact mul_le_mul_of_nonneg_right hZ (by unfold saving; positivity)

end ExactGaps.Fast
end

end CubeBound
