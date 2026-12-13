module

public import Erdos222.Foundation

@[expose] public section

/-! Expansion of a cube and the saving from a short list of exceptional primes in each slot. -/

section CenterCube

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {H : ℕ} [NeZero H]
    (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)

def grid (A : Type) (c : ℕ) (d : I → ℕ) (y : I × Bool → Fin H) : A → Finset I → ℕ :=
  fun _ v => c + ∑ i, d i * (y (i,decide (i ∈ v))).val

def absoluteArg (c : ℕ) (d : I → ℕ) (a : A) (p : P a) (v : Finset I)
    (z : I × Bool → Res (q a p)) : ℝ := |f a p (arg c d v z)|

omit [DecidableEq I] [NeZero H] in
lemma split_mass (w : I → Fin H → ℝ) (y : I × Bool → Fin H) :
    (∏ i, w i (y (i,false)) * w i (y (i,true))) = ∏ j : I × Bool, w j.1 (y j) := by
  rw [Fintype.prod_prod_type]
  simp [mul_comm]

omit [∀ a, DecidableEq (P a)] [NeZero H] in
lemma raw_cube (c d0 : ℕ) (d : I → ℕ) (y : I × Bool → Fin H) (u : ℕ) :
    cube univ (fun t => center q f (c + d0*u + move d t))
        (fun i => (y (i,false),y (i,true))) =
      𝔼 r : Assign P (Finset I), raw q f r d0 (grid A c d y) u := by
  let F := fun a (v : Finset I) (p : P a) => f a p (grid A c d y a v + d0*u : ℕ)
  have h : (𝔼 r : Assign P (Finset I), raw q f r d0 (grid A c d y) u) =
      ∏ a, ∏ v, 𝔼 p, F a v p := by
    rw [show (𝔼 r : Assign P (Finset I), raw q f r d0 (grid A c d y) u) =
         ∏ a, 𝔼 r : Finset I → P a, ∏ v, F a v (r v) from
      mean_pi (fun a (r : Finset I → P a) => ∏ v, F a v (r v))]
    exact prod_congr rfl fun a _ => mean_pi (F a)
  rw [h,cube,powerset_univ]
  unfold center
  rw [Finset.prod_comm]
  refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => expect_congr rfl fun p _ => ?_
  unfold F grid
  apply congrArg (f a p)
  congr 1
  rw [add_right_comm]
  apply congrArg (c + · + d0 * u)
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ v <;> simp [corner,hi]

omit [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)] [DecidableEq A] [NeZero H] in
lemma raw_absolute (r : Assign P (Finset I)) (c d0 : ℕ) (d : I → ℕ) (y : I × Bool → Fin H)
    (u : ℕ) :
    |raw q f r d0 (grid A c d y) u| =
      testAbs q (absoluteArg q f (c + d0*u) d) r
        (castModel (Sigma.uncurry q) (fun i => (y i).val)) := by
  simp only [raw,abs_prod,testAbs]
  refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => ?_
  unfold absoluteArg grid
  rw [add_right_comm]
  simp only [arg,castModel,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  rfl

/-- Translating the intercept is absorbed by both copies of one coordinate. -/
lemma absolute_mean [Nonempty I] (r : Assign P (Finset I)) (c t : ℕ)
    (d : I → ℕ) (hd : ∀ a p i, (d i).Coprime (q a p).val) :
    (𝔼 z, testAbs q (absoluteArg q f (c+t) d) r z) =
      𝔼 z, testAbs q (absoluteArg q f c d) r z := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hx (a : A) (p : P a) : ∃ b : Res (q a p), (d i : Res (q a p)) * b = t := by
    have h : IsUnit (d i : Res (q a p)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((hd a p i).pow_right 2)
    exact (Units.mulLeft h.unit).surjective t
  choose b hb using hx
  let u : Model (Sigma.uncurry q) (I × Bool) := fun a j =>
    if j.1 = i then b a.1 a.2 else 0
  refine Fintype.expect_equiv (Equiv.addLeft u) _ _ fun z => ?_
  refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => ?_
  let p := r a v
  have he : arg (c+t) d v (z ⟨a,p⟩) = arg c d v ((u + z) ⟨a,p⟩) := by
    simp only [arg,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
    rw [add_assoc]
    congr 2
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [u]
      exact (hb a p).symm
    · intro j _ hji
      simp [u, hji]
  exact congrArg (fun x => |f a p x|) he

end ExactGaps.Fast
end

end CenterCube

section WeightedCRT

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A bound on each coordinate's mass above a point gives a product bound
for every nonnegative function of the projected vector. -/
private lemma weighted_projection {T U : Type} [Fintype T] [Fintype U] [DecidableEq U]
    (π : T → U) (w : I → T → ℝ) (hw : ∀ i t, 0 ≤ w i t)
    (F : (I → U) → ℝ) (hf : ∀ y, 0 ≤ F y) {L : ℝ}
    (hm : ∀ i y, (𝔼 t, if π t = y then w i t else 0) ≤ L / (Fintype.card U : ℝ)) :
    (𝔼 x : I → T, (∏ i, w i (x i)) * F (fun i => π (x i))) ≤
      L ^ Fintype.card I * (𝔼 y, F y) := by
  let z := fun (x : I → T) (i : I) => π (x i)
  let f := fun (y : I → U) (i : I) (t : T) => if π t = y i then w i t else 0
  have hx (x : I → T) : (∏ i, w i (x i)) * F (z x) =
      ∑ y : I → U, (∏ i, f y i (x i)) * F y := by
    rw [sum_eq_single_of_mem (z x) (mem_univ _)]
    · simp [f,z]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      rw [prod_eq_zero (mem_univ i) (show f y i (x i) = 0 from ite_eq_right hi.symm),zero_mul]
  change (𝔼 x : I → T, (∏ i, w i (x i)) * F (z x)) ≤ _
  simp_rw [hx]
  rw [expect_sum_comm]
  calc
    _ = ∑ y, (∏ i, 𝔼 t, f y i t) * F y := by
      refine sum_congr rfl fun y _ => ?_
      rw [← expect_mul,mean_pi (f y)]
    _ ≤ ∑ y, (L / Fintype.card U) ^ Fintype.card I * F y := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (hf y)
      rw [← card_univ (α := I),← prod_const]
      apply prod_le_prod₀ _ (fun i _ => hm i (y i))
      intro i _
      exact expect_nonneg fun t _ => by split <;> simp [hw]
    _ = _ := by
      rw [← mul_sum,div_pow,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
      ring

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {q : (a : A) → P a → Pr}

/-- For a complete period, translation by any model vector can be realized
on all the entries used by the assignment, including repeated primes. -/
private lemma testAbs_uniform (hq : Function.Injective (Sigma.uncurry q))
    (g : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (r : Assign P V) [NeZero (denom q r)] :
    (𝔼 x : I → ZMod (denom q r), testAbs q g r
      (castModel (Sigma.uncurry q) (fun i => (x i).val))) = 𝔼 z, testAbs q g r z := by
  let Φ := fun (x : I → ZMod (denom q r)) =>
    castModel (Sigma.uncurry q) (fun i => (x i).val)
  let F := testAbs q g r
  let shifted := fun (z : Model (Sigma.uncurry q) I) (x : I → ZMod (denom q r)) =>
    F (Φ x + z)
  have h1 : (𝔼 z, 𝔼 x, shifted z x) = 𝔼 z, F z := by
    rw [expect_comm]
    have hh (x : I → ZMod (denom q r)) : (𝔼 z, shifted z x) = 𝔼 z, F z :=
      Fintype.expect_equiv (Equiv.addLeft (Φ x)) _ _ (fun _ => rfl)
    simp_rw [hh,Fintype.expect_const]
  have h2 (z : Model (Sigma.uncurry q) I) : (𝔼 x, shifted z x) = 𝔼 x, F (Φ x) := by
    obtain ⟨v,_,hz⟩ := realize hq (used r) z
    let u : I → ZMod (denom q r) := fun i => v i
    refine Fintype.expect_equiv (Equiv.addRight u) _ _ ?_
    intro x
    change F (Φ x + z) = F (Φ (x + u))
    unfold F testAbs
    refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
    apply congrArg (g a (r a b) b)
    have hu : (⟨a,r a b⟩ : Sigma P) ∈ used r := mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩
    rw [Pi.add_apply,← hz _ hu]
    funext i
    change ((x i).val : Res (q a (r a b))) + (v i : Res (q a (r a b))) =
      (((x + u) i).val : Res (q a (r a b)))
    rw [← Nat.cast_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    apply Nat.ModEq.of_dvd (denom_dvd q r a b)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rfl
  simp_rw [h2,Fintype.expect_const] at h1
  exact h1

/-- A weighted box average is controlled by the independent residue model
whenever each coordinate has mass at most L / denom on each residue class. -/
theorem weighted_crt (hq : Function.Injective (Sigma.uncurry q))
    (g : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (hg : ∀ a p v z, 0 ≤ g a p v z) (r : Assign P V)
    {H : ℕ} [NeZero H] (w : I → Fin H → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ i (y : Fin (denom q r)),
      (𝔼 x : Fin H, if x.val % denom q r = y.val then w i x else 0) ≤ L / (denom q r : ℝ)) :
    (𝔼 x : I → Fin H, (∏ i, w i (x i)) * testAbs q g r
      (castModel (Sigma.uncurry q) (fun i => (x i).val))) ≤
      L ^ Fintype.card I * (𝔼 z, testAbs q g r z) := by
  let : NeZero (denom q r) := ⟨(denom_pos q r).ne'⟩
  let π : Fin H → ZMod (denom q r) := fun x => x.val
  let F := fun x : I → ZMod (denom q r) =>
    testAbs q g r (castModel (Sigma.uncurry q) (fun i => (x i).val))
  have hf (x) : 0 ≤ F x :=
    prod_nonneg fun a _ => prod_nonneg fun v _ => hg a _ v _
  have hmass (i : I) (y : ZMod (denom q r)) :
      (𝔼 t, if π t = y then w i t else 0) ≤ L / (Fintype.card (ZMod (denom q r)) : ℝ) := by
    rw [ZMod.card]
    have he (t : Fin H) : π t = y ↔ t.val % denom q r = y.val := by
      rw [← ZMod.val_natCast]
      exact ZMod.val_injective _ |>.eq_iff.symm
    simp_rw [he]
    exact hm i ⟨y.val,ZMod.val_lt y⟩
  have he (x : I → Fin H) : testAbs q g r
      (castModel (Sigma.uncurry q) (fun i => (x i).val)) = F (fun i => π (x i)) := by
    unfold F testAbs
    refine prod_congr rfl fun a _ => prod_congr rfl fun v _ => ?_
    apply congrArg (g a (r a v) v)
    funext i
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    apply Nat.ModEq.of_dvd (denom_dvd q r a v)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
  simp_rw [he]
  refine (weighted_projection π w hw F hf hmass).trans ?_
  exact mul_le_mul_of_nonneg_left (testAbs_uniform hq g r).le (pow_nonneg hL _)

end ExactGaps.Fast
end

end WeightedCRT

section RareSlot

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast

/-! A singleton fibre is allowed only over a short exceptional list. -/

private lemma rare_fiber {V T : Type} [Fintype T] [DecidableEq V]
    (g : V → T → ℝ) {m B : ℝ} (hm : 1 ≤ m) (hb : 2*m ≤ B)
    (h0 : ∀ v z, 0 ≤ g v z) (hs : ∀ v z, g v z ≤ B)
    (ha : ∀ v, (𝔼 z, g v z) ≤ 2)
    (hp : ∀ v w, v ≠ w → (𝔼 z, g v z * g w z) ≤ 4)
    (s : Finset V) (hne : s.Nonempty) {d : ℝ}
    (hd : d = 1 ∨ d = m⁻¹ ∧ 1 < s.card) :
    (𝔼 z, ∏ v ∈ s, g v z) ≤ B ^ s.card / m * d := by
  have hmp : 0 < m := by linarith
  have hbp : 0 < B := by linarith
  rcases eq_or_lt_of_le (show 1 ≤ s.card from card_pos.mpr hne) with he | he
  · have hd1 : d = 1 := hd.resolve_right (fun h => (ne_of_lt h.2) he)
    obtain ⟨v,rfl⟩ := card_eq_one.mp he.symm
    simp only [prod_singleton, card_singleton, pow_one, hd1, mul_one]
    exact (ha v).trans ((le_div_iff₀ hmp).mpr hb)
  obtain ⟨v,hv,w,hw,hn⟩ := one_lt_card.mp he
  have h : w ∈ s.erase v := mem_erase.mpr ⟨hn.symm,hw⟩
  let t := (s.erase v).erase w
  have ht : s.card = 2 + t.card := by
    unfold t; rw [card_erase_of_mem h,card_erase_of_mem hv]; omega
  apply le_trans (b := 𝔼 z, (g v z * g w z) * B ^ t.card)
  · apply expect_le_expect
    intro z _
    rw [← mul_prod_erase _ _ hv,← mul_prod_erase _ _ h,←mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h0 _ _) (h0 _ _))
    rw [←prod_const]
    exact prod_le_prod₀ (fun x _ => h0 x z) (fun x _ => hs x z)
  · rw [← expect_mul]
    calc
      _ ≤ 4 * B ^ t.card := mul_le_mul_of_nonneg_right (hp v w hn) (by positivity)
      _ ≤ (B ^ 2 / m ^ 2) * B ^ t.card := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      _ = B ^ s.card / m * m⁻¹ := by rw [ht,pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases hd with rfl | ⟨rfl, _⟩
        · exact inv_le_one_of_one_le₀ hm
        · exact le_rfl

private lemma rare_assignment {P V : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V]
    {T : P → Type} [∀ p, Fintype (T p)] [∀ p, Nonempty (T p)]
    (g : (p : P) → V → T p → ℝ) {B : ℝ}
    (hb : 2 * (Fintype.card P : ℝ) ≤ B) (h0 : ∀ p v z, 0 ≤ g p v z)
    (hs : ∀ p v z, g p v z ≤ B) (hm : ∀ p v, (𝔼 z, g p v z) ≤ 2)
    (hp : ∀ p v w, v ≠ w → (𝔼 z, g p v z * g p w z) ≤ 4) (r : V → P) :
    (∏ p : P, (𝔼 z : T p, ∏ w ∈ univ.filter (fun u => r u = p), g p w z)) ≤
      B ^ Fintype.card V / (Fintype.card P : ℝ) ^ #(univ.image r) *
        (if #(univ.image r) < Fintype.card V then (Fintype.card P : ℝ)⁻¹ else 1) := by
  let m : ℝ := Fintype.card P
  let n := Fintype.card V
  let A := univ.image r
  let S := fun p => univ.filter (fun w : V => r w = p)
  let G := fun p => 𝔼 z : T p, ∏ w ∈ S p, g p w z
  let H := fun p => B ^ (S p).card / m
  let d := if A.card < n then m⁻¹ else 1
  have hm1 : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := P)
  have hbp : 0 < B := by change 2*m ≤ B at hb; linarith
  have hne (p : P) (h : p ∈ A) : (S p).Nonempty := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  have hprod : (∏ p ∈ A, H p) = B^n / m^A.card := by
    dsimp only [H]
    rw [prod_div_distrib,prod_const]
    congr 1
    simp only [← prod_const]
    rw [prod_fiberwise_of_maps_to (fun v hv => mem_image_of_mem r hv) (fun _ => B)]
    exact prod_const _
  have hex : ∃ p ∈ A, d = 1 ∨ d = m⁻¹ ∧ 1 < (S p).card := by
    by_cases h : A.card < n
    · obtain ⟨v,hv,w,hw,hvw,hvw'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (show A.card < #(univ : Finset V) by rw [card_univ]; exact h)
        (f := r) (fun _ hi => mem_image_of_mem r hi)
      exact ⟨r w,mem_image_of_mem r hw,Or.inr ⟨ite_eq_left h,one_lt_card.mpr
        ⟨v,mem_filter.mpr ⟨hv,hvw'⟩,w,mem_filter.mpr ⟨hw,rfl⟩,hvw⟩⟩⟩
    · obtain ⟨p,hp'⟩ := univ_nonempty.image r
      exact ⟨p,hp',Or.inl (ite_eq_right h)⟩
  obtain ⟨p,hp',hd⟩ := hex
  have hG (q : P) : 0 ≤ G q := expect_nonneg fun z _ =>
    prod_nonneg fun v _ => h0 q v z
  have hH (q : P) : 0 ≤ H q := by unfold H m; positivity
  change (∏ q, G q) ≤ B^n / m^A.card * d
  rw [← hprod,← prod_subset (subset_univ A) (f := G)]
  · rw [← prod_erase_mul _ G hp',← prod_erase_mul _ H hp',mul_assoc]
    apply mul_le_mul _ _ (hG _) (prod_nonneg fun q _ => hH q)
    · refine prod_le_prod₀ (fun q _ => hG q) ?_
      intro q hq
      simpa only [mul_one] using rare_fiber (g q) hm1 hb (h0 q) (hs q) (hm q)
        (hp q) (S q) (hne q (mem_erase.mp hq).2) (d := 1) (Or.inl rfl)
    · exact rare_fiber (g p) hm1 hb (h0 p) (hs p) (hm p) (hp p) (S p) (hne p hp') hd
  · intro q _ hq
    have h : S q = ∅ := eq_empty_of_forall_notMem fun v hv =>
      hq (mem_image.mpr ⟨v,mem_univ _,(mem_filter.mp hv).2⟩)
    simp [G,h]

private lemma rare_count {P V : Type} [Fintype P] [DecidableEq P]
    [Fintype V] [DecidableEq V] (E : Finset P) (hE : E.card ≤ Fintype.card V)
    (D : Finset (V → P))
    (hd : ∀ r ∈ D, ∀ w, (∀ u, r u = r w → u = w) → r w ∈ E)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    #(D.filter (fun r => #(univ.image r) = k)) ≤
      Fintype.card V ^ Fintype.card V * (if k < Fintype.card V then Fintype.card P ^ k else 1) := by
  let A := D.filter (fun r => #(univ.image r) = k)
  let n := Fintype.card V
  have aux (U : Finset (V → P)) (s : Finset P) (hs : s.card ≤ n)
      (h : ∀ r ∈ U, ∀ w, r w ∈ s) : U.card ≤ n^n := by
    apply le_trans (b := #(Fintype.piFinset (fun _ : V => s)))
    · exact card_le_card fun r hr => Fintype.mem_piFinset.mpr (h r hr)
    · rw [Fintype.card_piFinset, prod_const, card_univ]
      exact Nat.pow_le_pow_left hs n
  split
  next h =>
    have ht : ∀ r ∈ A, univ.image r ∈ powersetCard k univ := fun r hr =>
      mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hr).2⟩
    change A.card ≤ _
    rw [show A.card = ∑ _r ∈ A, (1:ℕ) by simp, ← sum_fiberwise_of_maps_to ht]
    apply le_trans (b := ∑ _s ∈ powersetCard k (univ : Finset P), n^n)
    · refine sum_le_sum fun s hs => ?_
      rw [sum_const, smul_eq_mul, mul_one]
      apply aux _ s ((mem_powersetCard.mp hs).2.le.trans hk)
      intro r hr w
      rw [← (mem_filter.mp hr).2]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  next h =>
    rw [mul_one]
    apply aux _ E hE
    intro r hr w
    obtain ⟨hr',hrk⟩ := mem_filter.mp hr
    have hi : Set.InjOn r ↑(univ : Finset V) :=
      card_image_iff.mp (hrk.trans ((le_antisymm hk (le_of_not_gt h)).trans card_univ.symm))
    exact hd r hr' w (fun u hu => hi (mem_univ u) (mem_univ w) hu)

lemma rare_slot {P V : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V]
    {T : P → Type} [∀ p, Fintype (T p)] [∀ p, Nonempty (T p)]
    (g : (p : P) → V → T p → ℝ) {B : ℝ}
    (hb : 2 * (Fintype.card P : ℝ) ≤ B) (h0 : ∀ p v z, 0 ≤ g p v z)
    (hs : ∀ p v z, g p v z ≤ B) (hm : ∀ p v, (𝔼 z, g p v z) ≤ 2)
    (hp : ∀ p v w, v ≠ w → (𝔼 z, g p v z * g p w z) ≤ 4)
    (E : Finset P) (hE : E.card ≤ Fintype.card V) :
    (𝔼 r : V → P, if (∀ w, (∀ u, r u = r w → u = w) → r w ∈ E) then
      ∏ p : P, (𝔼 z : T p, ∏ w ∈ univ.filter (fun u => r u = p), g p w z)
      else 0) ≤ Fixed.saving B (Fintype.card P) (Fintype.card V) := by
  let n := Fintype.card V
  let m := Fintype.card P
  let D := univ.filter (fun r : V → P => ∀ w, (∀ u, r u = r w → u = w) → r w ∈ E)
  have hd : ∀ r ∈ D, ∀ w, (∀ u, r u = r w → u = w) → r w ∈ E :=
    fun _ hr => (mem_filter.mp hr).2
  have hmp : 0 < (m:ℝ) := by exact_mod_cast Fintype.card_pos (α := P)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast Fintype.card_pos (α := P)
  have hbp : 0 < B := by unfold m at hmp; linarith
  have h : ∀ r ∈ D, #(univ.image r) ∈ Ioc 0 n := fun r _ =>
    mem_Ioc.mpr ⟨card_pos.mpr (univ_nonempty.image r), card_image_le.trans card_univ.le⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,←sum_filter,
    Fixed.saving,div_pow,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans (b := ∑ _k ∈ Ioc 0 n, (n:ℝ)^n * (B^n / m))
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨hk,hkn⟩ := mem_Ioc.mp hk
    let Z := B ^ n / (m:ℝ) ^ k * (if k < n then (m:ℝ)⁻¹ else 1)
    have hz : 0 ≤ Z := by unfold Z; split <;> positivity
    apply le_trans (b := ∑ _r ∈ D.filter (fun r => #(univ.image r) = k), Z)
    · refine sum_le_sum fun r hr => ?_
      have hh := rare_assignment g hb h0 hs hm hp r
      rw [(mem_filter.mp hr).2] at hh
      exact hh
    rw [sum_const,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (rare_count E hE D hd k hkn)) hz)
    dsimp only [Z, n, m]
    by_cases hlt : k < Fintype.card V
    · simp only [ite_eq_left hlt,Nat.cast_mul,Nat.cast_pow]
      have hmk : (Fintype.card P : ℝ)^k ≠ 0 := by positivity
      exact le_of_eq (by field_simp)
    · simp only [ite_eq_right hlt,mul_one,Nat.cast_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hmp (le_self_pow₀ hm1 hk.ne')
  · simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,n,m,pow_succ]
    exact le_of_eq (by ring)

end ExactGaps.Fast
end

end RareSlot

section RareModel

open Finset
open scoped BigOperators Classical
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

/-- Each pool gets its own exceptional list from the reference assignment. -/
lemma rare_model {A V I : Type} [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I] [DecidableEq I]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)] [∀ a, Nonempty (P a)]
    (q : (a : A) → P a → Pr)
    (g : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    {m : ℕ} (hc : ∀ a, Fintype.card (P a) = m)
    {B : ℝ} (hb : 2 * (m:ℝ) ≤ B) (h0 : ∀ a p v z, 0 ≤ g a p v z)
    (hs : ∀ a p v z, g a p v z ≤ B) (hm : ∀ a p v, (𝔼 z, g a p v z) ≤ 2)
    (hp : ∀ a p v w, v ≠ w → (𝔼 z, g a p v z * g a p w z) ≤ 4)
    (ref : Assign P V) :
    (𝔼 r : Assign P V, if Rare r ref then (𝔼 z, testAbs q g r z) else 0) ≤
      saving B m (Fintype.card V) ^ Fintype.card A := by
  let G := fun (a : A) (u : V → P a) (p : P a) (z : I → Res (q a p)) =>
    ∏ w ∈ univ.filter (fun v => u v = p), g a p w z
  let M := fun (a : A) (u : V → P a) => ∏ p, 𝔼 z, G a u p z
  let W := fun (a : A) (u : V → P a) =>
    if (∀ w, (∀ v, u v = u w → v = w) → u w ∈ univ.image (ref a)) then M a u else 0
  have hex (r : Assign P V) (z : Model (Sigma.uncurry q) I) :
      testAbs q g r z = ∏ t : Sigma P, G t.1 (r t.1) t.2 (z t) := by
    rw [testAbs,Fintype.prod_sigma]
    refine prod_congr rfl fun a _ => ?_
    rw [← prod_fiberwise univ (r a)]
    refine prod_congr rfl fun p _ => prod_congr rfl fun v hv => ?_
    rw [(mem_filter.mp hv).2]
  have he (r : Assign P V) : (𝔼 z, testAbs q g r z) = ∏ a, M a (r a) := by
    simp_rw [hex]
    refine (mean_pi (fun t : Sigma P => G t.1 (r t.1) t.2)).trans ?_
    rw [Fintype.prod_sigma]
  have hw (r : Assign P V) :
      (if Rare r ref then (𝔼 z, testAbs q g r z) else 0) = ∏ a, W a (r a) := by
    rw [he]
    dsimp only [W]
    rw [Fintype.prod_ite_zero]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hn (a : A) (u : V → P a) : 0 ≤ W a u := by
    dsimp only [W]
    split
    · exact prod_nonneg fun p _ => expect_nonneg fun z _ => prod_nonneg fun v _ => h0 a p v z
    · exact le_rfl
  simp_rw [hw]
  rw [mean_pi W,←card_univ (α := A),←prod_const]
  refine prod_le_prod₀ (fun a _ => expect_nonneg fun u _ => hn a u) ?_
  intro a _
  have h := rare_slot (g a) (B := B) (by rw [hc]; exact hb) (h0 a) (hs a) (hm a) (hp a)
    (univ.image (ref a)) (card_image_le.trans card_univ.le)
  rw [hc] at h
  exact h

end ExactGaps.Fast
end

end RareModel

section RareBound

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

open scoped Classical
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {H : ℕ} [NeZero H]
    (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)

variable [Nonempty I] [∀ a, Nonempty (P a)]

def charge (r ref : Assign P (Finset I)) (c d0 : ℕ) (d : I → ℕ)
    (y : I × Bool → Fin H) : ℝ :=
  if Rare r ref then
    (𝔼 u : Fin (denom q r), |raw q f r d0 (grid A c d y) u.val|) else 0

def mass (w : I → Fin H → ℝ) (y : I × Bool → Fin H) :=
  ∏ i : I × Bool, w i.1 (y i)

omit [DecidableEq I] [NeZero H] [Nonempty I] in
lemma mass_nonneg {w : I → Fin H → ℝ} (hw : ∀ i x, 0 ≤ w i x) (y : I × Bool → Fin H) :
    0 ≤ mass w y := prod_nonneg fun _ _ => hw _ _

omit [Nonempty I] [NeZero H] in
lemma mass_mean {w : I → Fin H → ℝ} (hw1 : ∀ i, (𝔼 x, w i x) = 1) :
    (𝔼 y, mass w y) = 1 := by
  rw [show (𝔼 y, mass w y) = ∏ j : I × Bool, 𝔼 x, w j.1 x from
    mean_pi (fun j : I × Bool => w j.1)]
  simp [hw1]

omit [Nonempty I] [NeZero H] [∀ a, Nonempty (P a)] [∀ a, Fintype (P a)] in
lemma charge_nonneg (r ref : Assign P (Finset I)) (c d0 : ℕ) (d : I → ℕ)
    (y : I × Bool → Fin H) : 0 ≤ charge q f r ref c d0 d y := by
  unfold charge
  split
  · exact expect_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

omit [∀ a, Nonempty (P a)] in
lemma charged_model (hq : Function.Injective (Sigma.uncurry q)) (c d0 : ℕ) (d : I → ℕ)
    (hd : ∀ a p i, (d i).Coprime (q a p).val)
    (w : I → Fin H → ℝ) (hw : ∀ i x, 0 ≤ w i x) {L : ℝ} (hL : 0 ≤ L)
    (r ref : Assign P (Finset I)) (hm : ∀ i (z : Fin (denom q r)),
      (𝔼 x : Fin H, if x.val % denom q r = z.val then w i x else 0) ≤ L / (denom q r : ℝ)) :
    (𝔼 y, mass w y * charge q f r ref c d0 d y) ≤
      L ^ (2 * Fintype.card I) * (if Rare r ref then
        (𝔼 z, testAbs q (absoluteArg q f c d) r z) else 0) := by
  by_cases hr : Rare r ref
  · simp only [charge,ite_eq_left hr]
    simp_rw [mul_expect]
    rw [expect_comm]
    apply expect_le (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (denom_pos q r)))
    intro u _
    simp_rw [raw_absolute]
    have hh := weighted_crt hq (absoluteArg q f (c+d0*u.val) d)
      (fun _ _ _ _ => abs_nonneg _) r (fun j : I × Bool => w j.1)
      (fun j => hw j.1) hL (fun j => hm j.1)
    rw [absolute_mean q f r c _ d hd, Fintype.card_prod,Fintype.card_bool,mul_comm _ 2] at hh
    rw [mul_expect] at hh
    exact hh

  · simp [charge,hr]
lemma charge_bound (hq : Function.Injective (Sigma.uncurry q)) (c d0 : ℕ) (d : I → ℕ)
    (hd : ∀ a p i, (d i).Coprime (q a p).val)
    (w : I → Fin H → ℝ) (hw : ∀ i x, 0 ≤ w i x) {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ r : Assign P (Finset I), ∀ i (z : Fin (denom q r)),
      (𝔼 x : Fin H, if x.val % denom q r = z.val then w i x else 0) ≤ L / (denom q r : ℝ))
    {m : ℕ} (hc : ∀ a, Fintype.card (P a) = m)
    {B : ℝ} (hb : 2 * (m:ℝ) ≤ B)
    (hs : ∀ a p z, |f a p z| ≤ B) (h1 : ∀ a p, (𝔼 z, |f a p z|) ≤ 2)
    (ref : Assign P (Finset I)) :
    (𝔼 r, 𝔼 y, mass w y * charge q f r ref c d0 d y) ≤
      L ^ (2 * Fintype.card I) * saving B m (vertices I) ^ Fintype.card A := by
  have hpair (a : A) (p : P a) (v t : Finset I) (hvt : v ≠ t) :
      (𝔼 z, absoluteArg q f c d a p v z * absoluteArg q f c d a p t z) ≤ 4 := by
    have h := pair_arg c d (hd a p) v t hvt (fun z => |f a p z|)
    have ha := pow_le_pow_left₀ (expect_nonneg fun _ _ => abs_nonneg _) (h1 a p) 2
    exact h.le.trans (ha.trans_eq (by norm_num))
  have he := rare_model q (absoluteArg q f c d) hc hb (fun _ _ _ _ => abs_nonneg _)
    (fun a p _ _ => hs a p _) (fun a p v =>
      (single_arg c d (hd a p) v (fun z => |f a p z|)).le.trans (h1 a p)) hpair ref
  rw [Fintype.card_finset] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hL _))
  rw [mul_expect]
  exact expect_le_expect fun r _ => charged_model q f hq c d0 d hd w hw hL r ref (hm r)

end ExactGaps.Fast
end

end RareBound
