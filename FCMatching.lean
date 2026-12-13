module

public import FCDistribution

@[expose] public section
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed
open scoped ArithmeticFunction
open scoped BigOperators
attribute [local instance] prNZ

attribute [local instance] Scale.nzN

namespace Scale
variable (s : Scale)

def Y : ℝ := (s.W:ℝ)^s.R
lemma yp : 0 < s.Y := pow_pos s.wp' _

lemma factor_budget {n : ℕ} (hn : n ≤ s.D*s.b) :
    (2:ℝ)^n * (2^n * s.err) < n.factorial / s.Y^n := by
  have hw := s.wp'
  have hg := s.gp
  have hn' : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hs : ((s.W:ℝ)^(s.R-1))^n ≤ s.G * n.factorial := by
    rw [←div_le_iff₀ hn']
    apply le_trans (Real.pow_div_factorial_le_exp _ (by positivity) n)
    rw [←Real.exp_log s.gp,Real.exp_le_exp,G,Real.log_pow]
    have hl : 1 ≤ Real.log s.W := by linarith [s.hlog]
    exact le_trans (by exact_mod_cast s.small : (s.W:ℝ)^(s.R-1) ≤ (s.b:ℝ))
      (le_mul_of_one_le_right (by positivity) hl)
  have hp : (4 * (s.W:ℝ))^n ≤ s.G^(2*s.D) := by
    have h4 : 4 ≤ (s.W:ℝ) := by exact_mod_cast (show 4 ≤ s.W by have := s.hw'; omega)
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith : 4 * (s.W:ℝ) ≤ (s.W:ℝ)^2) n)
    rw [G,←pow_mul,←pow_mul]
    apply pow_le_pow_right₀ s.w1
    nlinarith
  have hx : s.Y = s.W * (s.W:ℝ)^(s.R-1) := by
    unfold Y
    rw [←pow_succ',Nat.sub_add_cancel s.rpos]
  unfold err
  rw [←mul_assoc,←mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (pow_pos s.yp _),hx]
  calc
    _ = (4 * (s.W:ℝ))^n * ((s.W:ℝ)^(s.R-1))^n := by
      rw [←mul_pow,show (2:ℝ)*2 = 4 by norm_num,mul_pow,mul_pow]; ring
    _ ≤ s.G^(2*s.D) * (s.G * n.factorial) :=
      mul_le_mul hp hs (by positivity) (by positivity)
    _ = n.factorial * s.G^(2*s.D+1) := by rw [pow_succ]; ring
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ hn'
      exact pow_lt_pow_right₀ (by linarith [s.g2]) (by have := s.hD; omega)
end Scale

section Matching
variable {A : Type} [Fintype A] [DecidableEq A]
lemma const_assignments (A : Type) [Fintype A] [DecidableEq A] (Y : ℝ) :
    assignments (fun _ _ : A => 1/Y) = (Fintype.card A).factorial / Y ^ Fintype.card A := by
  simp [assignments, Fintype.card_perm,div_eq_mul_inv]

lemma omit_sum (f : A → ℝ) (D : Finset A) :
    (∑ a, if a ∉ D then f a else 0) = ∑ a ∈ univ \ D, f a := by
  rw [←sum_filter, show univ.filter (fun a => a ∉ D) = univ \ D by ext; simp]

lemma matching (s : Scale) (w : Fin s.N → A → A → ℝ) (hn : Fintype.card A ≤ s.D*s.b)
    (h : ∀ V : Finset A, |(𝔼 x, ∏ i, ∑ j ∈ V, w x i j) -
       ((V.card:ℝ)/s.Y) ^ Fintype.card A| ≤ 2 ^ Fintype.card A * s.err) :
    ∃ x, ∀ j, ∃ i, w x i j ≠ 0 := by
  have h0 : (𝔼 x, assignments (w x)) ≠ 0 := by
    have est : |(𝔼 x, assignments (w x)) - assignments (fun _ _ : A => 1/s.Y)| ≤
        (2:ℝ)^Fintype.card A * (2^Fintype.card A * s.err) := by
      simp_rw [ryser,omit_sum]
      rw [expect_sum_comm,←sum_sub_distrib]
      have hc : (↑(univ : Finset A).powerset.card : ℝ) = 2 ^ Fintype.card A := by
        simp
      nth_rw 1 [←hc]
      apply sum_error
      intro D _
      rw [← mul_expect,←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      simpa only [sum_const,nsmul_eq_mul,prod_const,card_univ,mul_one_div] using h (univ \ D)
    rw [const_assignments] at est
    intro hz
    rw [hz,zero_sub,abs_neg] at est
    exact (not_le.mpr (s.factor_budget hn)) ((le_abs_self _).trans est)
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_expect_ne_zero h0
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hx
  refine ⟨x,fun j => ⟨σ.symm j,?_⟩⟩
  simpa using (prod_ne_zero_iff.mp hσ (σ.symm j) (mem_univ _))
end Matching

/-! ### From residue hits to a positive matching

The slots have disjoint prime pools. A label t is hit at p precisely on
the p−1 classes t + jp modulo p² with 0 < j < p. We weight these classes
so each label has mean 1/Y, independently of which prime was chosen.
-/

def marks (p : Pr) (t : ℕ) : Finset (Res p) :=
  (Ico 1 p.val).image (fun j => ((t+j*p.val:ℕ):Res p))

lemma marks_val {p : Pr} {t j : ℕ} (ht : t < p.val) (hj : j < p.val) :
    ((↑(t + j*p.val : ℕ)):Res p).val = t + j * p.val := by
  apply ZMod.val_natCast_of_lt
  nlinarith only [ht,Nat.mul_le_mul_right p.val hj]

lemma marks_card {p : Pr} {t : ℕ} (ht : t < p.val) : (marks p t).card = p.val-1 := by
  rw [marks,card_image_of_injOn, Nat.card_Ico]
  intro j hj k hk e
  have hv := congrArg ZMod.val e
  rw [marks_val ht (mem_Ico.mp hj).2, marks_val ht (mem_Ico.mp hk).2] at hv
  exact Nat.mul_right_cancel p.property.pos (Nat.add_left_cancel hv)

lemma marks_unique {p : Pr} {t u : ℕ} (ht : t < p.val) (hu : u < p.val) {z : Res p}
    (h : z ∈ marks p t) (h' : z ∈ marks p u) : t = u := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨k,hk,hz⟩ := mem_image.mp h'
  have hv := congrArg (fun w : Res p => w.val % p.val) hz
  rw [marks_val hu (mem_Ico.mp hk).2, marks_val ht (mem_Ico.mp hj).2,
    Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hu] at hv
  exact hv.symm

lemma marks_hit {p : Pr} {n t : ℕ} (hnt : t ≤ n) (h : (n : Res p) ∈ marks p t) :
    p.val ∣ n-t ∧ ¬p.val^2 ∣ n-t := by
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  obtain ⟨jp,hj⟩ := mem_Ico.mp hj
  have he : ((n-t:ℕ):Res p) = (↑(j*p.val:ℕ)) := by
    rw [Nat.cast_sub hnt,←e, Nat.cast_add, add_sub_cancel_left]
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  refine ⟨Nat.modEq_zero_iff_dvd.mp ((hh.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))),?_⟩
  intro hd
  have hpd := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (not_le.mpr (show j*p.val < p.val^2 by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hj p.property.pos))
    (Nat.le_of_dvd (Nat.mul_pos jp p.property.pos) hpd)

def reward (s : Scale) (p : Pr) := (p.val:ℝ)^2 / ((p.val:ℝ)-1) / s.Y

def score (s : Scale) (a M t : ℕ) : Signal :=
  fun p z => if (a:Res p) + M*z ∈ marks p t then reward s p else 0

lemma reward_pos (s : Scale) (p : Pr) : 0 < reward s p := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  exact div_pos (div_pos (pow_pos (by linarith) _) (by linarith)) s.yp

lemma reward_le (s : Scale) (i : s.I) {p : Pr} (hp : p.val ≤ s.W^(s.R+s.u i+4)) :
    reward s p ≤ s.B i := by
  have hp' : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.property.two_le
  have hy : (p.val:ℝ) ≤ (s.W:ℝ)^(s.R+s.u i+4) := by exact_mod_cast hp
  rw [reward,div_le_iff₀ s.yp]
  apply le_trans (b := 2*(p.val:ℝ))
  · rw [div_le_iff₀ (by linarith : (0:ℝ) < p.val-1)]
    nlinarith
  · apply le_trans (mul_le_mul s.w2 hy (by positivity) (by positivity))
    rw [Scale.B,Scale.Y,←pow_succ',←pow_add]
    exact pow_le_pow_right₀ s.w1 (by omega)

lemma score_mean (s : Scale) (a : ℕ) {M t : ℕ} {p : Pr}
    (hc : M.Coprime p.val) (ht : t < p.val) :
    (𝔼 z, score s a M t p z) = 1/s.Y := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  have hy := s.yp
  unfold score
  rw [affine hc (a:Res p) (fun y => if y ∈ marks p t then reward s p else 0),
    Fintype.expect_eq_sum_div_card, ←sum_filter, show univ.filter (fun z => z ∈ marks p t) = marks p t by ext; simp, sum_const,nsmul_eq_mul,
    marks_card ht,Nat.cast_sub p.property.one_lt.le,Nat.cast_one]
  have ec : Fintype.card (Res p) = p.val^2 := ZMod.card _
  rw [ec,Nat.cast_pow,reward]
  have h1 : (p.val:ℝ) - 1 ≠ 0 := by linarith
  field_simp

namespace Rack
variable {s : Scale} {A : Type} [Fintype A] [DecidableEq A] (r : Rack s A)

structure Admissible (M : ℕ) (label : A → ℕ) : Prop where
  inert : ∀ i p, p ∈ r.pool i → Inert p.val
  coprime : ∀ i p, p ∈ r.pool i → M.Coprime p.val
  lower : ∀ i p, p ∈ r.pool i → ∀ j, label j < p.val
  upper : ∀ i p, p ∈ r.pool i → p.val ≤ s.W^(s.R+s.u (r.band i)+4)

variable {M : ℕ} {label : A → ℕ} (hr : r.Admissible M label)

omit [DecidableEq A] in
include hr in
lemma score_bound (hi : Function.Injective label) (a : ℕ) (V : Finset A)
    (i : A) (p : Pr) (hp : p ∈ r.pool i) (z : Res p) :
    0 ≤ (∑ j ∈ V, score s a M (label j) p z) ∧
    (∑ j ∈ V, score s a M (label j) p z) ≤ s.B (r.band i) := by
  have hb := reward_le s (r.band i) (hr.upper i p hp)
  have h0 := reward_pos s p
  constructor
  · exact sum_nonneg fun j _ => by unfold score; split <;> linarith
  by_cases h : ∃ j ∈ V, (a:Res p) + M*z ∈ marks p (label j)
  · obtain ⟨j,hj,he⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · simpa [score,he] using hb
    · intro k _ hkj
      apply ite_eq_right
      exact fun hk => hkj (hi (marks_unique (hr.lower i p hp k) (hr.lower i p hp j) hk he))
  · rw [sum_eq_zero (f := fun j => score s a M (label j) p z) (fun j hj => ite_eq_right (fun he => h ⟨j,hj,he⟩))]
    exact (s.B_pos _).le

include hr in
lemma cover (hi : Function.Injective label) (a : ℕ) (ha : ∀ j, label j ≤ a) :
    ∃ x : Fin s.N, ∀ j, ∃ q, Inert q ∧
     q ∣ a + M*x.val - label j ∧ ¬q^2 ∣ a + M*x.val - label j := by
  let w := fun (x : Fin s.N) (i j : A) => 𝔼 p ∈ r.pool i, score s a M (label j) p x.val
  have est (V : Finset A) : |(𝔼 x, ∏ i, ∑ j ∈ V, w x i j) -
       ((V.card:ℝ)/s.Y) ^ Fintype.card A| ≤ 2 ^ Fintype.card A * s.err := by
    let g : Signal := fun p z => ∑ j ∈ V, score s a M (label j) p z
    have hx (x : Fin s.N) : (∏ i, ∑ j ∈ V, w x i j) = r.event g univ x.val :=
      prod_congr rfl (fun i _ => (expect_sum_comm (r.pool i) V
        (fun p j => score s a M (label j) p x.val)).symm)
    simp_rw [hx]
    have hh : V.card ≤ s.W^s.R := (card_le_univ _).trans (r.total.trans s.slots)
    have hm : (V.card:ℝ) ≤ s.Y := by unfold Scale.Y; exact_mod_cast hh
    apply r.distribution g (div_nonneg (by positivity) s.yp.le) ((div_le_one s.yp).mpr hm)
      (r.score_bound hr hi a V)
    intro i p hp
    unfold g
    rw [expect_sum_comm]
    simp only [score_mean s a (hr.coprime i p hp) (hr.lower i p hp _),
      sum_const,nsmul_eq_mul,mul_one_div]
  obtain ⟨x,hx⟩ := matching s w r.total est
  refine ⟨x,fun j => ?_⟩
  obtain ⟨i,hij⟩ := hx j
  obtain ⟨p,hp,he⟩ := exists_ne_zero_of_expect_ne_zero hij
  have hm : (a:Res p)+M*(x.val:Res p) ∈ marks p (label j) := by
    by_contra hz
    exact he (ite_eq_right hz)
  refine ⟨p.val,hr.inert i p hp,marks_hit (p := p) ((ha j).trans (Nat.le_add_right _ _)) ?_⟩
  simpa using hm
end Rack

end ExactGaps.Fixed
end
