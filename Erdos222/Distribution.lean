module

public import Erdos222.Recovery
public import Erdos222.Centers
public import Erdos222.Differences
public import Erdos222.Supply

@[expose] public section

/-! The averaged estimate after all differences and the resulting distribution theorem. -/

section FastClosing

open Finset Filter
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (Pr sum_error)
attribute [local instance] ExactGaps.Fixed.prNZ Scale.nonemptyI Scale.nzH Scale.nzN

/-- The absolute error for a large set of slots is averaged over independent
prime choices on the two remaining parts. -/
def Heavy : Prop :=
  ∀ {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)
    {i : s.I} {C E T : Finset A},
    C.card = s.l → (∀ a ∈ C, r.band a = i) →
    E.card ≤ 2*s.b → (∀ a ∈ T, i < r.band a) →
    Disjoint C E → Disjoint C T → Disjoint E T →
    E.card + (C.card + T.card) ≤ s.D*s.b →
    ∀ {f : Signal}, r.Good f → ∀ {M a0 : ℕ}, r.Supported f M a0 →
      (𝔼 p ∈ Fintype.piFinset r.pool,
        |𝔼 x : Fin s.N, block f p E x.val * (r.event f C x.val * block f p T x.val)|) ≤ s.err

namespace Rack
variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)

/-- Uniform smallness for every nonempty set of centred slots. -/
lemma centered (h : Heavy) {f : Signal} (hf : r.Good f) {M a0 : ℕ}
    (hsp : r.Supported f M a0) (S : Finset A) (hs : S.Nonempty) :
    |𝔼 x : Fin s.N, r.event f S x.val| ≤ s.err := by
  let bandSet := fun i => S.filter (fun a => r.band a = i)
  let hot := univ.filter (fun i => s.l ≤ (bandSet i).card)
  have cold (E : Finset A) (h : E ⊆ S) (hc : ∀ a ∈ E, r.band a ∉ hot) :
      E.card ≤ s.b := by
    apply le_trans (card_bands r.band E (fun _ => s.l) ?_)
    · simp only [sum_const,card_univ,Scale.I,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ s.vk
    · intro j
      by_cases hj : j ∈ hot
      · have hh : E.filter (fun a => r.band a = j) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨h1,h2⟩ := mem_filter.mp ha
          exact hc a h1 (h2.symm ▸ hj)
        simp [hh]
      · have ht : (bandSet j).card < s.l := lt_of_not_ge
          (fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩))
        exact (card_le_card (filter_subset_filter _ h)).trans ht.le
  by_cases hh : hot.Nonempty
  case neg =>
    have hc := cold S (Subset.refl _) (fun a _ h => hh ⟨_,h⟩)
    exact r.light (by omega) hs hf
  let i := hot.min' hh
  have hi : i ∈ hot := hot.min'_mem hh
  obtain ⟨C,hc,hcard⟩ := exists_subset_card_eq (show s.l ≤ (bandSet i).card from
    (mem_filter.mp hi).2)
  have hcs : C ⊆ S := hc.trans (filter_subset _ _)
  have hic : ∀ a ∈ C, r.band a = i := fun a ha => (mem_filter.mp (hc ha)).2
  let small := S.filter (fun a => r.band a < i)
  have hsmall : small.card ≤ s.b := by
    refine cold small (filter_subset _ _) ?_
    intro a ha h
    exact (not_lt_of_ge (hot.min'_le _ h)) (mem_filter.mp ha).2
  let B := S \ C
  let E := B.filter (fun a => r.band a ≤ i)
  let T := B.filter (fun a => ¬r.band a ≤ i)
  have he : E.card ≤ 2*s.b := by
    have sub : E ⊆ small ∪ bandSet i := by
      intro a ha
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      have h' := (mem_sdiff.mp ha).1
      rcases lt_or_eq_of_le h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h',h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h',h⟩)
    have hb : (bandSet i).card ≤ s.b := r.bound (i := i) (fun _ h => (mem_filter.mp h).2)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  have ht : ∀ a ∈ T, i < r.band a := fun _ h => lt_of_not_ge (mem_filter.mp h).2
  have ds : Disjoint C B := disjoint_sdiff_self_right
  have hsize : E.card + (C.card + T.card) ≤ s.D*s.b := by
    have hET : E.card + T.card = B.card := card_filter_add_card_filter_not _
    have hB : B.card = S.card - C.card := card_sdiff_of_subset hcs
    have h1 := card_le_card hcs
    have h2 := (card_le_univ S).trans r.total
    omega
  let G := fun (p : A → Pr) (x : Fin s.N) =>
    block f p E x.val * (r.event f C x.val * block f p T x.val)
  have eq (x : Fin s.N) : r.event f S x.val =
      𝔼 p ∈ Fintype.piFinset r.pool, G p x := by
    have h : r.event f S x.val = r.event f B x.val * r.event f C x.val :=
      (prod_sdiff hcs).symm
    rw [h,r.expand f B,expect_mul]
    apply expect_congr rfl
    intro p _
    have hb : block f p B x.val = block f p E x.val * block f p T x.val :=
      (prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hb]
    unfold G
    ring
  simp_rw [eq]
  rw [expect_comm]
  have hET : Disjoint E T := by
    refine disjoint_left.mpr fun a ha ha' => ?_
    exact (mem_filter.mp ha').2 (mem_filter.mp ha).2
  exact (abs_expect_le _ _).trans (h r hcard hic he ht
    (ds.mono_right (filter_subset _ _)) (ds.mono_right (filter_subset _ _)) hET hsize hf hsp)

end Rack

/-- Centering the signal preserves support. Expand over subsets of slots and
use the large-set estimate only when one band reaches the threshold. -/
theorem distribution_of_heavy (h : Heavy) : Distribution := by
  intro s A instF instD r g μ M a0 h0 h1 hg hm hsp
  let f : Signal := fun p z => g p z - μ
  have hf : r.Good f := by
    constructor
    · intro a p hp z
      have hb : 1 ≤ s.B (r.band a) := one_le_pow₀ s.w1
      obtain ⟨hu,hv⟩ := hg a p hp z
      unfold f; rw [abs_le]; constructor <;> linarith
    · intro a p hp
      simp only [f,expect_sub_distrib,Fintype.expect_const,hm a p hp,sub_self]
    · intro a p hp
      apply le_trans (b := 𝔼 z, (g p z + μ))
      · apply expect_le_expect
        intro z _
        apply le_trans (abs_sub _ _)
        rw [abs_of_nonneg (hg a p hp z).1,abs_of_nonneg h0]
      rw [expect_add_distrib,Fintype.expect_const,hm a p hp]
      linarith
  let b := fun S : Finset A => μ ^ (univ \ S).card
  let terms := fun S : Finset A => (𝔼 x : Fin s.N, r.event f S x.val) * b S
  have ex (n : ℕ) : r.event g univ n =
      ∑ S : Finset A, r.event f S n * b S := by
    have e (a : A) : (𝔼 p ∈ r.pool a, g p n) = (𝔼 p ∈ r.pool a, f p n) + μ := by
      rw [show (𝔼 p ∈ r.pool a, f p n) = (𝔼 p ∈ r.pool a, g p n) - μ by
        simp only [f,expect_sub_distrib,expect_const (r.nonempty a)]]
      ring
    unfold Rack.event b
    simp_rw [e]
    rw [prod_add,powerset_univ]
    simp only [prod_const]
  have he : (𝔼 x : Fin s.N, r.event g univ x.val) = ∑ S, terms S := by
    simp_rw [ex]
    rw [expect_sum_comm]
    exact sum_congr rfl (fun S _ => (expect_mul _ _ _).symm)
  rw [he,←sum_erase_add _ _ (mem_univ (∅ : Finset A)),
    show terms ∅ = μ ^ Fintype.card A by simp [terms,b,Rack.event], add_sub_cancel_right]
  apply le_trans (b := (↑((univ.erase (∅ : Finset A)).card):ℝ) * s.err)
  · apply sum_error
    intro S hS
    have hn := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
    unfold terms b
    rw [abs_mul,abs_of_nonneg (pow_nonneg h0 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (r.centered h hf (hsp.centered h0 h1 hg) S hn)
  · apply mul_le_mul_of_nonneg_right _ s.err_pos.le
    exact_mod_cast (show (univ.erase (∅ : Finset A)).card ≤ 2 ^ Fintype.card A by
      simp)

end ExactGaps.Fast
end

end FastClosing

section FinishHeavy

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (Pr period move)
attribute [local instance] ExactGaps.Fixed.prNZ Scale.nonemptyI Scale.nzH Scale.nzN

/-- The local estimate uses one common unweighted shift and one weighted
shift per band. Its cost may vary with the independent prime choices. -/
def ShiftCore : Prop :=
  ∀ {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)
    {i : s.I} {C E T : Finset A},
    C.card = s.l → (∀ a ∈ C, r.band a = i) →
    E.card ≤ 2*s.b → (∀ a ∈ T, i < r.band a) →
    Disjoint C E → Disjoint C T → Disjoint E T →
    E.card + (C.card + T.card) ≤ s.D*s.b →
    ∀ {f : Signal}, r.Good f → ∀ {M a0 : ℕ}, r.Supported f M a0 →
    ∀ p : A → Pr, r.Pick p →
      let U := fun j => T.filter (fun a => r.band a = j)
      let d0 := period p E
      let d := fun j => d0 * period p (U j)
      ∃ w : s.I → Fin s.H → ℝ, (∀ j x, 0 ≤ w j x) ∧ (∀ j, (𝔼 x, w j x) = 1) ∧
        ∀ c : ℕ, |𝔼 u : Fin s.H, 𝔼 t : s.I → Fin s.H, (∏ j, w j (t j)) *
          (r.event f C (c + d0 * u.val + move d t) *
            ∏ j, block f p (U j) (c + d0 * u.val + move d t))| ≤
          (r.bulk E T M p)^2 / s.G^(40*s.D)

namespace Scale
variable (s : Scale)

/-- Including the extra common shift increases the boundary count to D + 1. -/
lemma shift_est_extra :
    2 * s.G^s.R * (↑((s.D+1) * (s.J * s.H)):ℝ) / s.N ≤ 1 / s.G^(10*s.D+1) := by
  push_cast
  rw [s.castH,s.castJ,s.castN]
  refine pay s.g1 (a := 1+s.R+12*s.R+64*s.R) ?_ (by have := s.hR; omega)
  rw [pow_add,pow_add,pow_add,pow_one]
  calc
    _ = (2*((s.D:ℝ)+1))*s.G^s.R*s.G^(12*s.R)*s.G^(64*s.R) := by ring
    _ ≤ _ := by have := s.gp; gcongr; linarith [s.cap, s.g2, show (1:ℝ) ≤ s.D by exact_mod_cast s.hD]

end Scale

namespace Rack
variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)

lemma price (i : s.I) :
    s.B i ≤ (s.W:ℝ)^(s.R/s.D) := by
  apply pow_le_pow_right₀ s.w1
  rw [Nat.le_div_iff_mul_le s.hD,mul_comm]
  exact s.hr i

omit [DecidableEq A] in
lemma simultaneous {p : A → Pr} (hp : r.Pick p) {C E T : Finset A}
    (h : E.card + (C.card + T.card) ≤ s.D*s.b)
    {f : Signal} (hf : r.Good f) (x : ℕ) :
    |block f p E x * (r.event f C x * block f p T x)| ≤ s.G^s.R := by
  have hp1 (F : Finset A) : |block f p F x| ≤ ((s.W:ℝ)^(s.R/s.D))^F.card :=
    prod_bound' fun a _ => (hf.bounded a _ (hp a) x).trans (price _)
  have hp2 : |r.event f C x| ≤ ((s.W:ℝ)^(s.R/s.D))^C.card := by
    apply prod_bound'
    intro a _
    exact mean_abs' (r.nonempty a) (fun q hq => (hf.bounded a _ hq x).trans (price _))
  rw [abs_mul,abs_mul]
  apply le_trans (mul_le_mul (hp1 E) (mul_le_mul hp2 (hp1 T) (by positivity)
    (by positivity)) (by positivity) (by positivity))
  rw [←pow_add,←pow_add,←pow_mul,Scale.G,←pow_mul]
  apply pow_le_pow_right₀ s.w1
  apply le_trans (Nat.mul_le_mul_left _ h)
  rw [←mul_assoc,mul_comm s.b s.R]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

end Rack

/-- The second moment of the local cost absorbs the weighted contribution.
Only the uniform error for the finite boundary is paid separately. -/
theorem heavy_of_shiftCore (hh : ShiftCore) : Heavy := by
  intro s A instF instD r i C E T hc hi he ht hx hx' hET hsize f hf M a0 hsp
  refine le_trans (b := 𝔼 p ∈ Fintype.piFinset r.pool,
    (1 / s.G^(10*s.D+1) + s.G^3 * ((r.bulk E T M p)^2 / s.G^(40*s.D)))) ?_ ?_
  · apply expect_le_expect
    intro p hp'
    have hp : r.Pick p := Fintype.mem_piFinset.mp hp'
    obtain ⟨w,hw,hw1,hbox⟩ := hh r hc hi he ht hx hx' hET hsize hf hsp p hp
    let U := fun j => T.filter (fun a => r.band a = j)
    let d := fun j => period p E * period p (U j)
    let g := fun j => block f p (U j)
    have hU (j : s.I) : (U j).card ≤ s.b := r.bound (i := j) (fun a h => (mem_filter.mp h).2)
    have ha (j : s.I) : d j ≤ s.J := by
      apply le_trans (Nat.mul_le_mul (r.picked hp E) (r.picked hp (U j)))
      rw [←pow_add,Scale.Q,Scale.J,←pow_mul,←pow_mul]
      apply Nat.pow_le_pow_right s.wp
      nlinarith only [Nat.mul_le_mul_left s.R he,Nat.mul_le_mul_left s.R (hU j)]
    have hd0 : period p E ≤ s.J := by
      apply le_trans (r.picked hp E)
      rw [Scale.Q,Scale.J,← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right s.wp
      nlinarith only [Nat.mul_le_mul_left s.R he]
    have e (x : ℕ) : ∏ j, g j x = block f p T x :=
      prod_fiberwise T r.band (fun a => f (p a) x)
    have hz (x : ℕ) : |block f p E x * (r.event f C x * ∏ j, g j x)| ≤ s.G^s.R := by
      rw [e]
      exact r.simultaneous hp hsize hf x
    have h := weighted_shift_bound d (period p E) w (r.event f C) (block f p E) g
      ha hd0 hw hw1 (pow_nonneg s.gp.le _) hz (r.early hp he hf)
      (fun _ => periodic_block _ _ (dvd_mul_right _ _)) (periodic_block _ _ dvd_rfl)
      (div_nonneg (sq_nonneg _) (pow_nonneg s.gp.le _)) hbox
    simp_rw [e] at h
    rw [Fintype.card_fin] at h
    exact h.trans (add_le_add s.shift_est_extra le_rfl)
  · rw [expect_add_distrib,expect_const (Fintype.piFinset_nonempty.mpr r.nonempty),
      ← mul_expect,← expect_div,← mul_div_assoc]
    refine le_trans (add_le_add le_rfl ?_) (half_pay s.g2 (10*s.D))
    refine pay s.g1 (a := 3 + 14*s.D) ?_ (by have := s.hD; omega)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (r.bulk_second hET hsp) (pow_nonneg s.gp.le _)

end ExactGaps.Fast
end

end FinishHeavy

section RackCube

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

attribute [local instance] Scale.nonemptyI Scale.nzH Scale.nzN
namespace Rack

variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)

def cost (E T : Finset A) (M : ℕ) (p : A → Pr) :=
  s.G^(11*s.D) * r.bulk E T M p

lemma cost_one (E T : Finset A) (M : ℕ) (p : A → Pr) :
    1 ≤ r.cost E T M p :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.g1) (r.bulk_one E T M p)

lemma bulk_base (E T : Finset A) (M : ℕ) (p : A → Pr) :
    s.G^(10*s.D) * (1 + r.Z T (fun q => M * period q E) p) ≤ r.cost E T M p := by
  unfold cost bulk
  apply mul_le_mul (pow_le_pow_right₀ s.g1 (by omega)) (le_add_of_nonneg_right ?_) ?_
    (pow_nonneg s.gp.le _)
  · unfold Z; positivity
  · unfold Z; positivity

lemma bulk_dir (E T : Finset A) (M : ℕ) (p : A → Pr) (j : s.I) :
    let U := fun j => T.filter (fun a => r.band a = j)
    s.G^(11*s.D) * (1 + r.Z (T \ U j) (fun q => M * (period q E * period q (U j))) p)
      ≤ r.cost E T M p := by
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg s.gp.le _)
  unfold bulk
  exact add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (single_le_sum (f := fun i => r.Z (T \ T.filter (fun a => r.band a = i))
        (fun q => M * (period q E * period q (T.filter (fun a => r.band a = i)))) p)
      (fun _ _ => Nat.cast_nonneg _) (mem_univ j))

lemma cost_class (E T : Finset A) (M : ℕ) (p : A → Pr) (w : s.I → Fin s.H → ℝ)
    (hb : ∀ j x, w j x ≤ r.mask (T \ T.filter (fun a => r.band a = j)) p (fun _ => 0)
      (M * (period p E * period p (T.filter (fun a => r.band a = j)))) x.val)
    {P : ℕ} (hp : 0 < P) (hs : P ≤ s.Q^s.b)
    (hc : ∀ a ∈ T, ∀ b ∈ r.pool a, P.Coprime b.val) (j : s.I) (z : Fin P) :
    (𝔼 x : Fin s.H, if x.val % P = z.val then w j x else 0) ≤
      r.cost E T M p / (P:ℝ) := by
  let U := T.filter (fun a => r.band a = j)
  have h := r.mask_residue_le (T \ U) (fun q => M * (period q E * period q U)) p
    (fun _ => 0) hp hs (fun a ha => hc a (mem_sdiff.mp ha).1) z
  apply le_trans _ (h.trans (div_le_div_of_nonneg_right (r.bulk_dir E T M p j)
    (Nat.cast_nonneg _)))
  refine expect_le_expect fun x _ => ?_
  split
  · exact hb j x
  · exact le_rfl

lemma rack_cube {i : s.I} {C E T : Finset A}
    (hc : C.card = s.l) (hi : ∀ a ∈ C, r.band a = i)
    (he : Disjoint C E) (ht : Disjoint C T)
    {f : Signal} (hf : r.Good f) {p : A → Pr} (hp : r.Pick p)
    (M : ℕ) (w : s.I → Fin s.H → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hw1 : ∀ i, (𝔼 x, w i x) = 1)
    (hwB : ∀ j x, w j x ≤ r.mask (T \ T.filter (fun a => r.band a = j)) p (fun _ => 0)
      (M * (period p E * period p (T.filter (fun a => r.band a = j)))) x.val)
    (offset : A → ℝ) (c : ℕ) :
    let d0 := period p E
    let d := fun j => d0 * period p (T.filter (fun a => r.band a = j))
    let L := r.cost E T M p
    (𝔼 u : Fin s.H, r.mask T p offset (M*d0) u.val *
      𝔼 h : s.I → Fin s.H × Fin s.H, (∏ j, w j (h j).1 * w j (h j).2) *
        cube univ (fun t => r.event f C (c + d0*u.val + move d t)) h) ≤
      1 / s.G^(19*s.R) + L * L ^ (2 * s.D) *
        saving (s.B i) (s.W ^ s.u i) s.v ^ s.l := by
  intro d0 d L
  let P := fun a : C => ↥(r.pool a)
  let q := fun (a : C) (p : P a) => p.val
  let F := fun (a : C) (p : P a) => f (q a p)
  have : ∀ a, Nonempty (P a) := fun a => (r.nonempty _).to_subtype
  have hq : Function.Injective (Sigma.uncurry q) := by
    rintro ⟨a,p⟩ ⟨b,t⟩ h
    change p.val = t.val at h
    have ha : a = b := Subtype.ext (r.disj a b t.val (h ▸ p.property) t.property)
    subst b
    rw [show p = t from Subtype.ext h]
  have hG : r.event f C = center q F := by
    funext x
    unfold event center
    rw [←prod_attach C (fun a => 𝔼 p ∈ r.pool a, f p x)]
    exact prod_congr rfl fun a _ => expect_attach _ (fun p => f p x)
  rw [hG]
  have hper (b : Assign P (Finset s.I)) : denom q b ≤ s.Q^s.b := by
    have h := denom_le q b s.qpos (fun a u => r.small a _ u.property)
    simpa only [Fintype.card_finset,Fintype.card_fin,Fintype.card_coe,hc,Scale.b,Scale.v,
      Scale.I] using h
  have hcper (b : Assign P (Finset s.I)) (a : A) (ha : a ∈ T) (v : Pr) (hv : v ∈ r.pool a) :
      (denom q b).Coprime v.val := by
    apply Nat.Coprime.prod_left
    intro t _
    apply Nat.Coprime.pow_left
    change (q t.1 t.2).val.Coprime v.val
    rw [Nat.coprime_primes (q t.1 t.2).property v.property]
    intro eq
    have hqv : q t.1 t.2 = v := Subtype.ext eq
    have hmem : v ∈ r.pool t.1 := hqv ▸ t.2.property
    have hta := r.disj t.1 a v hmem hv
    exact disjoint_left.mp ht t.1.property (hta.symm ▸ ha)
  have hB (a : C) (b : P a) (z : Res (q a b)) : |F a b z| ≤ s.B i := by
    simpa only [hi a a.property] using hf.bounded a _ b.property z
  have hfprod (b : Assign P (Finset s.I)) (x : C → Finset s.I → ℕ) (u : ℕ) :
      |raw q F b d0 x u| ≤ s.G ^ s.R := by
    have hb : |raw q F b d0 x u| ≤ (s.B i) ^ (Fintype.card (Finset s.I) * Fintype.card C) := by
      rw [pow_mul]
      exact prod_bound fun a => prod_bound fun v => hB _ _ _
    rw [Fintype.card_finset,Fintype.card_fin,Fintype.card_coe,hc] at hb
    apply hb.trans
    rw [Scale.G,←pow_mul,mul_comm s.b]
    exact (pow_le_pow_left₀ (s.B_pos i).le (s.B_le i) _).trans_eq (pow_mul _ _ _).symm
  have hd0 (a : C) (b : P a) : d0.Coprime (q a b).val :=
    r.outside hp E he a.property b.property
  have hd (a : C) (b : P a) (j : s.I) : (d j).Coprime (q a b).val :=
    Nat.Coprime.mul_left (hd0 a b) (r.outside hp _
      (ht.mono_right (filter_subset _ _)) a.property b.property)
  have hL : 0 ≤ L := zero_le_one.trans (r.cost_one E T M p)
  have hZ : s.G ^ (10 * s.D) * r.Z T (fun q => M * period q E) p ≤ L :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (pow_nonneg s.gp.le _)).trans (r.bulk_base E T M p)
  have hh := weighted_center q F r T (fun q => M * period q E) p hq c d0 d hd0
    (fun a b => hf.zero a _ b.property) hper hcper hfprod offset hd w hw hw1 hL hZ
    (fun b => r.cost_class E T M p w hwB (denom_pos q b) (hper b) (hcper b))
    (m := s.W ^ s.u i)
    (fun a => by dsimp [P]; rw [Fintype.card_coe,r.count,hi a a.property])
    (s.B_ge i) hB (fun a b => hf.l1 a _ b.property)
  rw [Fintype.card_coe,hc,Fintype.card_fin] at hh
  simpa only [vertices,Scale.I,Scale.v,Fintype.card_fin] using hh

end Rack

end ExactGaps.Fast
end

end RackCube

section ShiftCore

open Finset
open scoped BigOperators
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed
attribute [local instance] prNZ

attribute [local instance] Scale.nonemptyI Scale.nzH Scale.nzN

/-- Apply all the band differences under one base mask. The individual
sample bound is quadratic in the combined near-frequency count. -/
theorem shiftCore : ShiftCore := by
  intro s A _ _ r i C E T hc hi _ _ he ht _ _ f hf M a0 hsp p hp
  let U := fun j => T.filter (fun a => r.band a = j)
  let d0 := period p E
  let d := fun j => d0 * period p (U j)
  obtain ⟨w,hw,hw1,hwB,hblock⟩ := r.bohr_weights hp hf hsp T d (fun _ => dvd_mul_left _ _)
  refine ⟨w,hw,hw1,fun c => ?_⟩
  let offset := fun a : A => ((a0 + M*c : ℕ):ℝ) / (p a).val
  let base := fun u : Fin s.H => r.mask T p offset (M*d0) u.val
  let part := fun j (u : Fin s.H) => r.mask (U j) p offset (M*d0) u.val
  let g := fun j => block f p (U j)
  let L := r.cost E T M p
  have hL : 0 ≤ L := zero_le_one.trans (r.cost_one E T M p)
  have hbase : (𝔼 u, base u) ≤ L :=
    (r.mask_mean_le T (fun q => M * period q E) p offset).trans (r.bulk_base E T M p)
  have hpos : 0 ≤ 𝔼 u, base u := expect_nonneg fun _ _ => r.mask_nonneg _ _ _ _ _
  have h := clamp_box d d0 c w (r.event f C) g part base hw hw1
    (fun _ => periodic_block _ _ (dvd_mul_left _ _))
    (fun _ _ => r.mask_nonneg _ _ _ _ _)
    (fun u => (r.mask_prod T p offset (M*d0) u.val).symm)
    (fun u t ht j => hblock c d0 u.val t ht j)
  rw [Fintype.card_fin] at h
  have hcube := r.rack_cube hc hi he ht hf hp M w hw hw1 hwB offset c
  have hg := s.gp
  have hB := s.B_pos i
  refine le_of_pow_le_pow_left₀ (n := s.v) (by unfold Scale.v; positivity) (by positivity) ?_
  apply h.trans
  apply le_trans _ (s.cube_price i (r.bulk_one E T M p))
  exact (mul_le_mul_of_nonneg_left hcube (pow_nonneg hpos _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hbase _) (by
      change 0 ≤ 1 / s.G ^ (19 * s.R) + L * L ^ (2 * s.D) *
        saving (s.B i) (s.W ^ s.u i) s.v ^ s.l
      unfold saving
      positivity))

end ExactGaps.Fast
end

end ShiftCore

section FullGaps

open Finset Filter
noncomputable section

namespace ExactGaps.Fast

theorem heavy : Heavy := heavy_of_shiftCore shiftCore

theorem distribution : Distribution := distribution_of_heavy heavy

end ExactGaps.Fast
end

end FullGaps
