module

public import ExactGaps

@[expose] public section
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed
open scoped ArithmeticFunction

/-! ### Finite product averages and box Cauchy--Schwarz -/

open scoped BigOperators

section Averages
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

lemma mean_pair (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul,← sum_div,div_div,mul_comm]

lemma mean_pi [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
    (f : (i : I) → T i → ℝ) :
    (𝔼 a : ((i : I) → T i), ∏ i, f i (a i)) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.card_pi,
      Nat.cast_prod,Fintype.prod_sum]

lemma mean_change [Nonempty A] [DecidableEq I] (i : I) (f : (I → A) → ℝ) :
    (𝔼 h, f h) = 𝔼 h, 𝔼 z, f (Function.update h i z) := by
  let p : ((I → A) × A) → ((I → A) × A) := fun s => (Function.update s.1 i s.2,s.1 i)
  have hp : Function.Involutive p := by
    intro z; simp [p]
  have hd := Fintype.expect_equiv hp.toPerm
    (fun z => f (Function.update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [mean_pair,mean_pair] at hd
  simpa only [Fintype.expect_const] using hd.symm

lemma mean_fst [Nonempty A] [DecidableEq I] (f : (I → A) → ℝ) :
    (𝔼 h : I → A × A, f (fun i => (h i).1)) = 𝔼 h, f h := by
  have h := Fintype.expect_equiv
    (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => A))
    (fun x => f (fun i => (x i).1)) (fun z => f z.1) (fun _ => rfl)
  rw [h,mean_pair]
  simp

def corner [DecidableEq I] (h : I → A × A) (w : Finset I) : I → A :=
  fun i => if i ∈ w then (h i).2 else (h i).1

def cube [DecidableEq I] (s : Finset I) (f : (I → A) → ℝ) (h : I → A × A) : ℝ :=
  ∏ w ∈ s.powerset, f (corner h w)

omit [Fintype I] [Fintype A] in
lemma corner_update [DecidableEq I] {s : Finset I} {a : I} (ha : a ∉ s)
    (h : I → A × A) (x y : A) :
    corner (Function.update h a (x,y)) s = Function.update (corner h s) a x := by
  funext i
  by_cases hi : i = a
  · subst i; simp [corner,ha]
  · simp [corner,hi]

omit [Fintype I] [Fintype A] in
lemma corner_insert [DecidableEq I] (s : Finset I) (a : I)
    (h : I → A × A) (x y : A) :
    corner (Function.update h a (x,y)) (insert a s) = Function.update (corner h s) a y := by
  funext i
  by_cases hi : i = a
  · subst i; simp [corner]
  · simp [corner,hi]

variable [DecidableEq I] [Nonempty A]

lemma cube_step {a : I} {s : Finset I} (ha : a ∉ s) (f g : (I → A) → ℝ)
    (hg : ∀ h, |g h| ≤ 1) (hfix : ∀ h y, g (Function.update h a y) = g h) :
    (𝔼 h, cube s (fun x => f x * g x) h) ^ 2 ≤
      𝔼 h, cube (insert a s) f h := by
  let Z := fun h : I → A × A => fun x : A =>
    ∏ w ∈ s.powerset, f (Function.update (corner h w) a x)
  have no : ∀ w ∈ s.powerset, a ∉ w := fun w hw hh => ha (mem_powerset.mp hw hh)
  have h1 (h : I → A × A) :
      (𝔼 z, cube s (fun t => f t * g t) (Function.update h a z)) =
      (𝔼 x, Z h x) * cube s g h := by
    rw [mean_pair, expect_mul]
    refine expect_congr rfl fun x _ => ?_
    rw [← Fintype.expect_const (ι := A) (Z h x * cube s g h)]
    refine expect_congr rfl fun y _ => ?_
    dsimp [Z, cube]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun w hw => ?_
    rw [corner_update (no w hw),hfix]
  have h2 (h : I → A × A) :
      (𝔼 z, cube (insert a s) f (Function.update h a z)) = (𝔼 x, Z h x) ^ 2 := by
    rw [mean_pair,sq,Fintype.expect_mul_expect]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    dsimp [cube,Z]
    rw [prod_powerset_insert ha]
    congr 1
    · exact prod_congr rfl fun w hw => by rw [corner_update (no w hw)]
    · exact prod_congr rfl fun w _ => by rw [corner_insert]
  rw [mean_change a (cube s _), mean_change a (cube (insert a s) _)]
  simp_rw [h1,h2]
  refine le_trans (expect_mul_sq_le_sq_mul_sq _ _ _) ?_
  apply mul_le_of_le_one_right (expect_nonneg (by intros; positivity))
  apply expect_le univ_nonempty
  intro h _
  have hh : |cube s g h| ≤ 1 := by
    rw [cube, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun w _ => hg _)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

lemma box_cs (s : Finset I) (f : (I → A) → ℝ) (g : I → (I → A) → ℝ)
    (hg : ∀ i ∈ s, ∀ h, |g i h| ≤ 1)
    (hfix : ∀ i ∈ s, ∀ h y, g i (Function.update h i y) = g i h) :
    |𝔼 h, f h * ∏ i ∈ s, g i h| ^ (2 ^ s.card) ≤ |𝔼 h, cube s f h| := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc (h : I → A × A) : corner h ∅ = fun i => (h i).1 := by funext i; simp [corner]
    simpa [cube,hc] using (congrArg abs (mean_fst f)).symm.le
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,pow_succ,pow_mul]
    simp_rw [prod_insert ha,← mul_assoc]
    have hd := ih (fun x => f x * g a x)
      (fun i hi => hg i (mem_insert_of_mem hi)) (fun i hi => hfix i (mem_insert_of_mem hi))
    apply le_trans (pow_le_pow_left₀ (by positivity) hd 2)
    rw [sq_abs]
    exact (cube_step ha f (g a) (hg _ (mem_insert_self _ _))
       (hfix _ (mem_insert_self _ _))).trans (le_abs_self _)

omit [Nonempty A] in
lemma flat (F : (I → A × A) → ℝ) :
    (𝔼 h, F h) = 𝔼 y : I × Bool → A, F (fun i => (y (i,false),y (i,true))) :=
  (Fintype.expect_equiv ((Equiv.curry I Bool A).trans
    (Equiv.piCongrRight (fun _ => Equiv.boolArrowEquivProd A))) _ F (fun _ => rfl)).symm

lemma mean_coord (i : I) (g : A → ℝ) :
    (𝔼 h : I → A, g (h i)) = 𝔼 z, g z := by
  rw [mean_change i (fun h => g (h i))]
  simp

lemma mean_abs {f : A → ℝ} {u : ℝ} (h : ∀ a, |f a| ≤ u) :
    |𝔼 a, f a| ≤ u :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty (fun i _ => h i))

end Averages

section Boundary
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℕ} [NeZero H]

lemma wrap (H : ℕ) [NeZero H] (v : ℕ) :
    (𝔼 x : Fin H, if H ≤ x.val + v then (1:ℝ) else 0) ≤ (v:ℝ) / H := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin, sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  apply le_trans (b := #(Ico (H-v) H))
  · apply card_le_card_of_injOn Fin.val
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨by omega,x.isLt⟩
    · exact Fin.val_injective.injOn
  · rw [Nat.card_Ico]; omega

lemma shift {Q : ℕ} {B : ℝ} (g : (I → ℕ) → ℝ) (hb : 0 ≤ B)
    (hs : ∀ u, |g u| ≤ B) (v : I → ℕ) (hv : ∀ i, v i ≤ Q) :
    |(𝔼 x : I → Fin H, g (fun i => (x i).val + v i)) -
       (𝔼 x : I → Fin H, g (fun i => (x i).val))| ≤
     2 * B * Fintype.card I * Q / H := by
  let w := fun i => Fin.ofNat H (v i)
  let bad := fun i (x : Fin H) => if H ≤ x.val + v i then (1:ℝ) else 0
  have he : (𝔼 x : I → Fin H, g (fun i => ((x+w) i).val)) =
      (𝔼 x : I → Fin H, g (fun i => (x i).val)) :=
    Fintype.expect_equiv (Equiv.addRight w) _ _ (fun _ => rfl)
  rw [← he,← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  refine le_trans (b := 𝔼 x : I → Fin H, 2*B * ∑ i, bad i (x i)) ?_ ?_
  · apply expect_le_expect
    intro x _
    by_cases hh : ∃ i, H ≤ (x i).val + v i
    · obtain ⟨i,hi⟩ := hh
      have hz : 1 ≤ ∑ j, bad j (x j) := by
        apply le_trans _ (single_le_sum (f := fun j => bad j (x j))
          (fun j _ => by unfold bad; split <;> simp) (mem_univ i))
        simp [bad,hi]
      exact (abs_sub _ _).trans <| (add_le_add (hs _) (hs _)).trans
        (by nlinarith only [hb,hz,mul_le_mul_of_nonneg_left hz hb])
    · push Not at hh
      have h : (fun i => (x i).val + v i) = fun i => ((x+w) i).val := by
        funext i
        have hi := hh i
        simp only [w,Pi.add_apply,Fin.val_add,Fin.val_ofNat,
          Nat.mod_eq_of_lt (show v i < H by omega),Nat.mod_eq_of_lt hi]
      rw [h,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun j _ => by unfold bad; split <;> simp)
  · rw [← mul_expect,expect_sum_comm]
    apply le_trans (b := 2 * B * ∑ _i : I, (Q:ℝ)/H)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i _
      rw [mean_coord i (bad i)]
      exact (wrap H (v i)).trans (div_le_div_of_nonneg_right
        (by exact_mod_cast hv i) (by positivity))
    · simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)

lemma shift1 {Q : ℕ} {B : ℝ} (f : ℕ → ℝ) (hb : 0 ≤ B)
    (hs : ∀ u, |f u| ≤ B) {v : ℕ} (hv : v ≤ Q) :
    |(𝔼 x : Fin H, f (x.val + v)) - (𝔼 x : Fin H, f x.val)| ≤ 2 * B * Q / H := by
  have h := shift (H := H) (fun u : Unit → ℕ => f (u ())) hb (fun _ => hs _)
    (fun _ => v) (fun _ => hv)
  rw [mean_coord () (fun x : Fin H => f (x.val + v)),mean_coord () (fun x : Fin H => f x.val)] at h
  simpa using h
end Boundary

/-! ### CRT transfer for bounded functions of a small set of coordinates

The full product probability space need **not** have small period.  We apply
the following estimate separately to each summand after expanding the prime
choices. Only the primes actually selected in that summand count. -/

abbrev Pr := Nat.Primes
abbrev Res (p : Pr) := ZMod (p.val ^ 2)
local instance prNZ (p : Pr) : NeZero p.val := ⟨p.property.ne_zero⟩

section CRT
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

abbrev Model (q : T → Pr) (I : Type) := (a : T) → I → Res (q a)

def castModel (q : T → Pr) (u : I → ℕ) : Model q I :=
  fun _ i => (u i : ℕ)

def period (q : T → Pr) (s : Finset T) := ∏ i ∈ s, (q i).val^2

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
lemma realize {q : T → Pr} (hq : Function.Injective q) (s : Finset T) (z : Model q I) :
    ∃ v : I → ℕ, (∀ i, v i ≤ period q s) ∧
      ∀ a ∈ s, castModel q v a = z a := by
  let m := fun a : s => (q a).val ^ 2
  have hcop : Pairwise (Function.onFun Nat.Coprime m) := by
    intro a b h
    have hp : (q a).val ≠ (q b).val :=
      fun eq => h (Subtype.ext (hq (Subtype.ext eq)))
    exact (((Nat.coprime_primes (q a).property (q b).property).mpr hp).pow_left 2).pow_right 2
  have : NeZero (∏ a, m a) :=
    ⟨ne_of_gt (prod_pos fun a _ => pow_pos (q a).property.pos 2)⟩
  let e := ZMod.prodEquivPi m hcop
  let w := fun i => e.symm (fun a => z a i)
  refine ⟨fun i => (w i).val, fun i => ?_, fun a ha => ?_⟩
  · have ht : ∏ a, m a = period q s := by
      unfold period
      exact prod_attach s (fun a => (q a).val^2)
    exact (ZMod.val_lt (w i)).le.trans ht.le
  · funext i
    have he := congrArg (fun f => f (⟨a,ha⟩ : s))
      (e.apply_symm_apply (fun b => z b i))
    change e (w i) ⟨a,ha⟩ = z a i at he
    rw [← ZMod.natCast_zmod_val (w i),map_natCast] at he
    exact he

lemma model_transfer {q : T → Pr} (hq : Function.Injective q)
    {A : ℝ} (ha : 0 ≤ A) (s : Finset T)
    (F : Model q I → ℝ) (hf : ∀ z, |F z| ≤ A)
    (hs : ∀ z z' : Model q I, (∀ t ∈ s, z t = z' t) → F z = F z')
    (H : ℕ) [NeZero H] :
    |(𝔼 x : I → Fin H, F (castModel q (fun i => (x i).val))) - (𝔼 z, F z)| ≤
       2 * A * Fintype.card I * period q s / H := by
  let G := fun u : I → ℕ => F (castModel q u)
  let a := 𝔼 x : I → Fin H, G (fun i => (x i).val)
  let many := fun (z : Model q I) (x : I → Fin H) =>
    F (castModel q (fun i => (x i).val) + z)
  have h0 : (𝔼 z, 𝔼 x, many z x) = 𝔼 z, F z := by
    rw [expect_comm]
    have hh (x : I → Fin H) : (𝔼 z, many z x) = 𝔼 z, F z :=
      Fintype.expect_equiv (Equiv.addLeft (castModel q (fun i => (x i).val))) _ _ (fun _ => rfl)
    simp_rw [hh,Fintype.expect_const]
  change |a - (𝔼 z, F z)| ≤ _
  rw [abs_sub_comm,←h0,←Fintype.expect_const (ι := Model q I) a,←expect_sub_distrib]
  apply mean_abs
  intro z
  obtain ⟨v,hv,hz⟩ := realize hq s z
  have hx (x : I → Fin H) : many z x = G (fun i => (x i).val + v i) := by
    apply hs
    intro t ht
    rw [Pi.add_apply,← hz t ht]
    funext i; simp [castModel]
  simp_rw [hx]
  exact shift G ha (fun u => hf _) v hv
end CRT

lemma prod_bound {A : Type} [Fintype A] {f : A → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∏ i, f i| ≤ B ^ (Fintype.card A) := by
  rw [abs_prod,←card_univ,←prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)

section Products
variable {A V I : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {P : A → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
  (q : (a : A) → P a → Pr)

abbrev Slot (q : (a : A) → P a → Pr) (I : Type) (a : A) :=
  (p : P a) → I → Res (q a p)

def slotTest (f : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (a : A) (z : Slot q I a) :=
  ∏ v, 𝔼 p, f a p v (z p)

def modelTest (f : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (z : Model (Sigma.uncurry q) I) :=
  ∏ a, slotTest q f a (fun p => z ⟨a,p⟩)

lemma product_transfer [∀ a, Nonempty (P a)]
    (hq : Function.Injective (Sigma.uncurry q))
    {B : ℝ} (hb : 0 ≤ B) {Q : ℕ} (hQ : 1 ≤ Q)
    (hsize : ∀ a p, (q a p).val^2 ≤ Q)
    (f : (a : A) → (p : P a) → V → (I → Res (q a p)) → ℝ)
    (hs : ∀ a p v u, |f a p v u| ≤ B) (H : ℕ) [NeZero H] :
    |(𝔼 x : I → Fin H, ∏ a, ∏ v, 𝔼 p, f a p v (fun i => ((x i).val : ℕ))) -
      ∏ a, 𝔼 z, slotTest q f a z| ≤
       2 * B ^ (Fintype.card V * Fintype.card A) * Fintype.card I *
       (Q:ℝ) ^ (Fintype.card V * Fintype.card A) / H := by
  let F := fun (r : (a : A) → V → P a) (z : Model (Sigma.uncurry q) I) =>
    ∏ a, ∏ v, f a (r a v) v (z ⟨a,r a v⟩)
  have ex (z : Model (Sigma.uncurry q) I) :
      modelTest q f z = 𝔼 r, F r z := by
    dsimp only [modelTest,slotTest,F]
    rw [mean_pi (fun a (u : V → P a) => ∏ v, f a (u v) v (z ⟨a,u v⟩))]
    exact prod_congr rfl fun a _ => (mean_pi
      (fun v (p : P a) => f a p v (z ⟨a,p⟩))).symm
  have eq : (𝔼 z, modelTest q f z) = ∏ a, 𝔼 z, slotTest q f a z := by
    rw [← mean_pi (slotTest q f)]
    exact Fintype.expect_equiv
      (Equiv.piCurry (fun a p => I → Res (q a p))) _ _ (fun _ => rfl)
  change |(𝔼 x : I → Fin H, modelTest q f
      (castModel (Sigma.uncurry q) (fun i => (x i).val))) - _| ≤ _
  rw [← eq]
  simp_rw [ex]
  rw [expect_comm,expect_comm (f := fun z r => F r z),←expect_sub_distrib]
  apply mean_abs
  intro r
  let s : Finset (Sigma P) := univ.image (fun t : A × V => ⟨t.1,r t.1 t.2⟩)
  have hF (z : Model (Sigma.uncurry q) I) :
      |F r z| ≤ B ^ (Fintype.card V * Fintype.card A) := by
    dsimp only [F]
    rw [pow_mul]
    exact prod_bound fun a => prod_bound fun v => hs _ _ _ _
  have hz (z z' : Model (Sigma.uncurry q) I) (he : ∀ t ∈ s, z t = z' t) :
      F r z = F r z' := by
    apply prod_congr rfl
    intro a _
    refine prod_congr rfl fun v _ => ?_
    rw [he _ (mem_image.mpr ⟨(a,v),mem_univ _,rfl⟩)]
  have hp : period (Sigma.uncurry q) s ≤ Q ^ (Fintype.card V * Fintype.card A) := by
    unfold period
    refine le_trans (prod_le_pow_card _ _ Q (fun t _ => hsize t.1 t.2)) ?_
    apply Nat.pow_le_pow_right hQ
    apply le_trans card_image_le
    simp [Fintype.card_prod,mul_comm]
  apply le_trans (model_transfer hq (by positivity) s (F r) hF hz H)
  gcongr
  exact_mod_cast hp

end Products

/-! ### One box in the independent-residue model

A singleton fibre of a prime assignment vanishes.  In every other nonempty
fibre, two distinct vertices have independent arguments modulo that prime
square.  The two first moments save the square of the pool size. -/

section Sampling
variable {P V : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Nonempty P] [Nonempty V]

lemma assignment_count :
    (∑ r : V → P, ((Fintype.card P : ℝ) ^ 2)⁻¹ ^ #(univ.image r)) ≤
      (Fintype.card V:ℝ) ^ (Fintype.card V + 1) / Fintype.card P := by
  let n := Fintype.card V
  let m := Fintype.card P
  have hm := Fintype.card_pos (α := P)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h : ∀ r ∈ (univ : Finset (V → P)), #(univ.image r) ∈ Ioc 0 n := by
    intro r _
    exact mem_Ioc.mpr ⟨card_pos.mpr (univ_nonempty.image r),
      card_image_le.trans (le_of_eq card_univ)⟩
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans (b := ∑ _k ∈ Ioc 0 n, (n:ℝ)^n / m)
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨hk,hkn⟩ := mem_Ioc.mp hk
    have ht : ∀ r ∈ univ.filter (fun r : V → P => #(univ.image r) = k),
        univ.image r ∈ powersetCard k univ := fun r hr =>
      mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hr).2⟩
    rw [← sum_fiberwise_of_maps_to ht]
    apply le_trans (b := ∑ _s ∈ powersetCard k (univ : Finset P),
      (n:ℝ)^n * ((m:ℝ)^2)⁻¹^k)
    · refine sum_le_sum fun s hs => ?_
      have hsk := (mem_powersetCard.mp hs).2
      apply le_trans (b := ∑ _r ∈ Fintype.piFinset (fun _ : V => s), ((m:ℝ)^2)⁻¹^k)
      · apply le_trans (b := ∑ _r ∈ (univ.filter (fun r : V → P => #(univ.image r) = k)).filter
            (fun r => univ.image r = s), ((m:ℝ)^2)⁻¹^k)
        · apply le_of_eq
          exact sum_congr rfl fun r hr => by rw [(mem_filter.mp (mem_filter.mp hr).1).2]
        · refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
          intro r hr
          rw [Fintype.mem_piFinset,←(mem_filter.mp hr).2]
          exact fun i => mem_image_of_mem _ (mem_univ i)
      · simp only [sum_const,nsmul_eq_mul,Fintype.card_piFinset,hsk,prod_const,card_univ,
          Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hkn : (k:ℝ) ≤ n) n) (by positivity)
    · rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
      apply le_trans (b := (m:ℝ)^k * ((n:ℝ)^n * ((m:ℝ)^2)⁻¹^k))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow m k) (by positivity)
      · calc
          _ = (n:ℝ)^n / (m:ℝ)^k := by
            rw [inv_pow,pow_right_comm]
            have hmk : (m:ℝ)^k ≠ 0 := by positivity
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hm' hk.ne')
  · simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc, Nat.sub_zero, n,m,pow_succ]
    exact le_of_eq (by ring)

end Sampling

lemma fiber_saving {V T : Type} [Fintype T] [Nonempty T] [DecidableEq V]
    (g : V → T → ℝ) {m B : ℝ} (hm : 0 < m) (hb : 2*m ≤ B)
    (hs : ∀ v z, |g v z| ≤ B) (hz : ∀ v, (𝔼 z, g v z) = 0)
    (hp : ∀ v w, v ≠ w → (𝔼 z, |g v z * g w z|) ≤ 4)
    (s : Finset V) (hne : s.Nonempty) :
    |𝔼 z, ∏ v ∈ s, g v z| ≤ B ^ s.card * (m^2)⁻¹ := by
  have hb' : 0 < B := by linarith
  rcases eq_or_lt_of_le (show 1 ≤ s.card from card_pos.mpr hne) with he|he
  · obtain ⟨v,rfl⟩ := card_eq_one.mp he.symm
    simp only [prod_singleton,hz,abs_zero]; positivity
  obtain ⟨v,hv,w,hw,hn⟩ := one_lt_card.mp he
  have h : w ∈ s.erase v := mem_erase.mpr ⟨hn.symm,hw⟩
  let t := (s.erase v).erase w
  have ht : s.card = 2 + t.card := by
    unfold t; rw [card_erase_of_mem h,card_erase_of_mem hv]; omega
  apply le_trans (abs_expect_le _ _)
  apply le_trans (b := 𝔼 z, |g v z * g w z| * B ^ t.card)
  · apply expect_le_expect
    intro z _
    rw [← mul_prod_erase _ _ hv,← mul_prod_erase _ _ h,←mul_assoc,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_prod,←prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun x _ => hs x z)
  · rw [← expect_mul,ht,pow_add,mul_right_comm (B^2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (hp v w hn)
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith

lemma averaged_slot {P V : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V]
    {T : P → Type} [∀ p, Fintype (T p)] [∀ p, Nonempty (T p)]
    (f : (p : P) → V → T p → ℝ) {B : ℝ}
    (hb : 2 * (Fintype.card P:ℝ) ≤ B)
    (hs : ∀ p v z, |f p v z| ≤ B) (hz : ∀ p v, (𝔼 z, f p v z) = 0)
    (hp : ∀ p v w, v ≠ w → (𝔼 z, |f p v z * f p w z|) ≤ 4) :
    |𝔼 z : ((p : P) → T p), ∏ v, 𝔼 p, f p v (z p)| ≤
      (B / Fintype.card P) ^ Fintype.card V *
        ((Fintype.card V:ℝ) ^ (Fintype.card V + 1) / Fintype.card P) := by
  let n := Fintype.card V
  let m := Fintype.card P
  have hmp : 0 < (m:ℝ) := by exact_mod_cast Fintype.card_pos (α := P)
  have hbp : 0 < B := by unfold m at hmp; linarith
  have aux (r : V → P) : |𝔼 z : ((p : P) → T p), ∏ v, f (r v) v (z (r v))| ≤
      B ^ n * ((m:ℝ)^2)⁻¹ ^ #(univ.image r) := by
    let S := fun p => univ.filter (fun v : V => r v = p)
    let G := fun p (x : T p) => ∏ v ∈ S p, f p v x
    have hrr (z : (p : P) → T p) : ∏ v, f (r v) v (z (r v)) = ∏ p, G p (z p) := by
      rw [←prod_fiberwise univ r]
      refine prod_congr rfl fun p _ => prod_congr rfl fun v hv => ?_
      rw [(mem_filter.mp hv).2]
    simp_rw [hrr]
    rw [mean_pi G,abs_prod]
    have hprod : (∏ p ∈ univ.image r, B^(S p).card) = B^n := by
      simp only [← prod_const]
      rw [prod_fiberwise_of_maps_to (fun v hv => mem_image_of_mem r hv) (fun _ => B)]
      exact prod_const _
    rw [← hprod,← prod_const,← prod_mul_distrib]
    rw [← prod_subset (subset_univ (univ.image r)) (f := fun p => |𝔼 z, G p z|)]
    · apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p h
      have hh : (S p).Nonempty := by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
      exact fiber_saving (f p) hmp hb (hs p) (hz p) (hp p) (S p) hh
    · intro p _ h
      have h0 : S p = ∅ := eq_empty_of_forall_notMem fun v hv =>
        h (mem_image.mpr ⟨v,mem_univ _,(mem_filter.mp hv).2⟩)
      simp [G,h0]
  have he (z : (p : P) → T p) :
      ∏ v, 𝔼 p, f p v (z p) = 𝔼 r : V → P, ∏ v, f (r v) v (z (r v)) :=
    (mean_pi (fun v (p : P) => f p v (z p))).symm
  simp_rw [he]
  rw [expect_comm]
  apply le_trans (abs_expect_le _ _)
  apply le_trans (expect_le_expect (fun r _ => aux r))
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,←mul_sum,div_pow,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left assignment_count (by positivity)) (by positivity)

section Linear
variable {I : Type} [Fintype I] [DecidableEq I]

def arg (c : ℕ) (d : I → ℕ) (w : Finset I) {p : Pr} (z : I × Bool → Res p) : Res p :=
  (c:ℕ) + ∑ i, d i * z (i,decide (i ∈ w))

lemma affine {p : Pr} {a : ℕ} (ha : a.Coprime p.val) (b : Res p) (f : Res p → ℝ) :
    (𝔼 y : Res p, f (b + a * y)) = 𝔼 y, f y := by
  have ht := (ZMod.isUnit_iff_coprime _ _).mpr (ha.pow_right 2)
  exact Fintype.expect_equiv ((Units.mulLeft ht.unit).trans (Equiv.addLeft b)) _ _
    (fun _ => rfl)

lemma independent {p : Pr} (c : ℕ) (d : I → ℕ) (hd : ∀ i, (d i).Coprime p.val)
    (w : Finset I) (i : I) (f : Res p → ℝ) (g : (I × Bool → Res p) → ℝ)
    (hg : ∀ z y, g (Function.update z (i,decide (i ∈ w)) y) = g z) :
    (𝔼 z, f (arg c d w z) * g z) = (𝔼 y, f y) * 𝔼 z, g z := by
  let j := (i,decide (i ∈ w))
  rw [mean_change j (fun z => f (arg c d w z) * g z),mul_expect]
  refine expect_congr rfl fun z _ => ?_
  let b : Res p := (c:ℕ) + ∑ k ∈ univ.erase i, d k * z (k,decide (k ∈ w))
  have he (y : Res p) : arg c d w (Function.update z j y) = b + d i * y := by
    dsimp [arg,b]
    rw [←sum_erase_add _ _ (mem_univ i),←add_assoc]
    congr 1
    · apply congrArg ((c:Res p) + ·)
      refine sum_congr rfl fun k hk => ?_
      have hk' := (mem_erase.mp hk).1
      rw [Function.update_of_ne (by simp [j,hk'] : (k,decide (k ∈ w)) ≠ j)]
    · simp [j]
  simp_rw [he,show ∀ y, g (Function.update z j y) = g z from hg z]
  rw [←expect_mul,affine (hd i)]

lemma single_arg [Nonempty I] {p : Pr} (c : ℕ) (d : I → ℕ)
    (hd : ∀ i, (d i).Coprime p.val) (w : Finset I) (f : Res p → ℝ) :
    (𝔼 z, f (arg c d w z)) = 𝔼 y, f y := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  simpa using independent c d hd w i f (fun _ => 1) (by intros; rfl)

lemma pair_arg [Nonempty I] {p : Pr} (c : ℕ) (d : I → ℕ)
    (hd : ∀ i, (d i).Coprime p.val) (w t : Finset I) (hwt : w ≠ t) (f : Res p → ℝ) :
    (𝔼 z, f (arg c d w z) * f (arg c d t z)) = (𝔼 y, f y)^2 := by
  obtain ⟨i,hi⟩ : ∃ i, decide (i ∈ w) ≠ decide (i ∈ t) := by
    by_contra! h
    exact hwt (Finset.ext (fun a => by simpa using h a))
  rw [independent c d hd w i f (fun z => f (arg c d t z)), single_arg c d hd, sq (𝔼 y, f y)]
  intro z y
  apply congrArg f
  unfold arg
  apply congrArg ((c:Res p) + ·)
  refine sum_congr rfl fun k _ => ?_
  rw [Function.update_of_ne (show (k,decide (k ∈ t)) ≠ (i,decide (i ∈ w)) from
    by intro h; have e : k = i := congrArg Prod.fst h; subst k; exact hi (congrArg Prod.snd h).symm)]

end Linear

lemma abs_total {x y a b : ℝ} (h : |x-y| ≤ a) (h' : |y| ≤ b) : |x| ≤ a + b := by
  have hh := abs_sub_le x y 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add h h')

section Central
variable {A I : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {P : A → Type} [∀ a, Fintype (P a)]
    [∀ a, DecidableEq (P a)] [∀ a, Nonempty (P a)]
    {H : ℕ} [NeZero H]

def move (d : I → ℕ) (h : I → Fin H) : ℕ := ∑ i, d i * (h i).val

def center (q : (a : A) → P a → Pr) (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    (x : ℕ) := ∏ a, 𝔼 p, f a p x

abbrev vertices (I : Type) [Fintype I] := 2 ^ Fintype.card I

def defect (B : ℝ) (Q n t H : ℕ) :=
  2 * B ^ t * n * (Q:ℝ) ^ t / H

def saving (B : ℝ) (m v : ℕ) :=
  (B / m)^v * ((v:ℝ)^(v+1) / m)

lemma center_box [Nonempty I] (c : ℕ) (d : I → ℕ)
    (q : (a : A) → P a → Pr) (hq : Function.Injective (Sigma.uncurry q))
    (hd : ∀ a p i, (d i).Coprime (q a p).val)
    {m Q : ℕ} (hQ : 1 ≤ Q) (hsize : ∀ a p, (q a p).val^2 ≤ Q)
    (hm : ∀ a, Fintype.card (P a) = m)
    (f : (a : A) → (p : P a) → Res (q a p) → ℝ)
    {B : ℝ} (hb : 2 * (m:ℝ) ≤ B)
    (hs : ∀ a p z, |f a p z| ≤ B) (hz : ∀ a p, (𝔼 z, f a p z) = 0)
    (h1 : ∀ a p, (𝔼 z, |f a p z|) ≤ 2) :
    |𝔼 h : I → Fin H × Fin H, cube univ
        (fun t => center q f (c + move d t)) h| ≤
       defect B Q (Fintype.card I * 2) (vertices I * Fintype.card A) H +
       saving B m (vertices I) ^ Fintype.card A := by
  let F := fun a p (w : Finset I) (z : I × Bool → Res (q a p)) =>
    f a p (arg c d w z)
  have ht (a : A) : |𝔼 z, slotTest q F a z| ≤ saving B m (vertices I) := by
    have P1 : ∀ p w, (𝔼 z, F a p w z) = 0 := by
      intro p w
      exact (single_arg c d (hd a p) w (f a p)).trans (hz a p)
    have P2 : ∀ p w t, w ≠ t → (𝔼 z, |F a p w z * F a p t z|) ≤ 4 := by
      intro p w t hwt
      simp_rw [abs_mul]
      have P' := pair_arg c d (hd a p) w t hwt (fun z => |f a p z|)
      have hm0 : 0 ≤ 𝔼 z, |f a p z| := expect_nonneg fun _ _ => abs_nonneg _
      exact P'.le.trans (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ hm0 (h1 a p) 2)
    unfold saving vertices
    rw [← hm a,← Fintype.card_finset]
    exact averaged_slot (F a) (by rw [hm]; exact hb) (fun p _ _ => hs a p _) P1 P2
  have ha (x : I × Bool → Fin H) : cube univ
      (fun t => center q f (c + move d t)) (fun i => (x (i,false),x (i,true))) =
      ∏ a, ∏ w, 𝔼 p, F a p w (fun i => ((x i).val:ℕ)) := by
    dsimp only [cube,center]
    rw [powerset_univ,Finset.prod_comm]
    refine prod_congr rfl fun a _ => prod_congr rfl fun w _ => expect_congr rfl fun p _ => ?_
    unfold F
    apply congrArg (f a p)
    simp only [move,arg,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
    apply congrArg ((c : Res (q a p)) + ·)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ w <;> simp [corner,hi]
  rw [flat]
  simp_rw [ha]
  have hh := product_transfer q hq (show 0 ≤ B by linarith [Nat.cast_nonneg (α := ℝ) m])
    hQ hsize F (fun a p _ _ => hs a p _) H
  rw [Fintype.card_finset,Fintype.card_prod,Fintype.card_bool] at hh
  exact abs_total hh (prod_bound ht)
end Central

/-! ### Removing a bounded number of periodic blocks -/
section Tails
variable {I : Type} [Fintype I] [DecidableEq I] {H N : ℕ} [NeZero H] [NeZero N]

def Periodic (d : ℕ) (g : ℕ → ℝ) := ∀ x k, g (x+d*k) = g x

lemma box_test (d : I → ℕ) (F : ℕ → ℝ) (g : I → ℕ → ℝ)
    {Y ε : ℝ} (hy : 0 < Y) (he : 0 ≤ ε)
    (hg : ∀ i x, |g i x| ≤ Y) (hp : ∀ i, Periodic (d i) (g i))
    (c : ℕ) (hbox : |𝔼 h : I → Fin H × Fin H, cube univ
        (fun t => F (c + move d t)) h| ≤ ε ^ vertices I) :
    |𝔼 t : I → Fin H, F (c + move d t) * ∏ i, g i (c + move d t)| ≤
      ε * Y ^ Fintype.card I := by
  let G := fun i (t : I → Fin H) => g i (c + move d t) / Y
  have hG (i : I) (t : I → Fin H) : |G i t| ≤ 1 := by
    unfold G
    rw [abs_div,abs_of_pos hy,div_le_one hy]
    exact hg i _
  have hG' (i : I) (t : I → Fin H) (u : Fin H) : G i (Function.update t i u) = G i t := by
    let base := c + ∑ j ∈ univ.erase i, d j * (t j).val
    have ht (w : Fin H) : c + move d (Function.update t i w) = base + d i * w.val := by
      unfold move base
      rw [← sum_erase_add _ _ (mem_univ i),←add_assoc,Function.update_self]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    have ht' := ht (t i)
    rw [Function.update_eq_self] at ht'
    unfold G
    rw [ht,ht',hp i base,hp i base]
  have hh := box_cs univ (fun t => F (c + move d t)) G
    (fun i _ => hG i) (fun i _ => hG' i)
  rw [card_univ] at hh
  have hk := le_of_pow_le_pow_left₀ (by positivity) he (hh.trans hbox)
  simp only [G,prod_div_distrib,prod_const,card_univ,←mul_div_assoc,←expect_div,
      abs_div,abs_of_pos (pow_pos hy (Fintype.card I))] at hk
  exact (div_le_iff₀ (by positivity)).mp hk

lemma shift_bound (d : I → ℕ) (F W : ℕ → ℝ) (g : I → ℕ → ℝ)
    {Y ε U R : ℝ} {D : ℕ} (hy : 0 < Y) (he : 0 ≤ ε)
    (hd : ∀ i, d i ≤ D) (hu : 0 ≤ U)
    (hs : ∀ x, |W x * (F x * ∏ i, g i x)| ≤ U)
    (hw : (𝔼 x : Fin N, |W x.val|) ≤ R)
    (hwp : ∀ i, Periodic (d i) W)
    (hg : ∀ i x, |g i x| ≤ Y) (hp : ∀ i, Periodic (d i) (g i))
    (hbox : ∀ c, |𝔼 h : I → Fin H × Fin H, cube univ
        (fun t => F (c + move d t)) h| ≤ ε ^ vertices I) :
    |𝔼 x : Fin N, W x.val * (F x.val * ∏ i, g i x.val)| ≤
      2 * U * ((Fintype.card I * (D * H) : ℕ):ℝ) / N + R * (ε * Y ^ Fintype.card I) := by
  let A := fun x : ℕ => W x * (F x * ∏ i, g i x)
  have low (t : I → Fin H) : move d t ≤ Fintype.card I * (D*H) := by
    apply le_trans (sum_le_sum (g := fun _ => D*H) (fun i _ =>
      Nat.mul_le_mul (hd i) (t i).isLt.le))
    simp
  refine abs_total (y := 𝔼 t : I → Fin H, 𝔼 x : Fin N, A (x.val+move d t)) ?_ ?_
  · change |(𝔼 x : Fin N, A x.val) - _| ≤ _
    rw [← Fintype.expect_const (ι := I → Fin H) (𝔼 x : Fin N, A x.val),←expect_sub_distrib]
    apply mean_abs
    intro t
    rw [abs_sub_comm]
    exact shift1 A hu hs (low t)
  · have fixed (c : ℕ) (s : Finset I) (t : I → Fin H) :
        W (c + ∑ i ∈ s, d i * (t i).val) = W c := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha,add_comm (d a * _),←add_assoc,hwp a]
        exact ih
    rw [expect_comm]
    apply le_trans (abs_expect_le _ _)
    apply le_trans (b := 𝔼 x : Fin N, |W x.val| * (ε * Y ^ Fintype.card I))
    · apply expect_le_expect
      intro x _
      simp only [A,move, fixed]
      rw [←mul_expect,abs_mul]
      exact mul_le_mul_of_nonneg_left (box_test d F g hy he hg hp x.val (hbox x.val))
        (abs_nonneg _)
    · rw [←expect_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
end Tails

end ExactGaps.Fixed
end
