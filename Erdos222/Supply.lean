module

public import Erdos222.Foundation

@[expose] public section

/-! From a distribution estimate to matching, disjoint prime pools and a growing covering budget. -/

section FastLayout

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (power_window round_slots avoid_cost)

structure Valid (s : Scale) (K L : ℝ) : Prop where
  depth : 2 ≤ s.D
  size : 4000*K ≤ s.D
  lower : (s.W:ℝ)^s.R ≤ L
  upper : L ≤ 2*(s.W:ℝ)^s.R
  width : 2*K ≤ s.W
  room : 1000 * (s.R:ℝ) * s.b * Real.log s.W ≤ (s.W:ℝ)^s.R
  hosts : (s.W:ℝ)^s.R ≤ 2000 * s.R * (s.b:ℝ) * Real.log s.W

namespace Valid
variable {s : Scale} {K L : ℝ} (h : Valid s K L)

include h in
lemma size_bound (hK : 0 < K) {S : Finset ℕ}
    (hc : S.card * Real.log L ≤ K * L) : S.card ≤ s.D*s.b := by
  have hy : 0 < (s.W:ℝ)^s.R := pow_pos s.wp' _
  have hlog := Real.log_le_log hy h.lower
  rw [Real.log_pow] at hlog
  have hr : 0 < (s.R:ℝ) := by exact_mod_cast s.rpos
  have hl : 0 < Real.log s.W := by linarith [s.hlog]
  have hp := mul_pos hr hl
  have hb : 0 ≤ (s.b:ℝ) := by positivity
  have hh : (S.card:ℝ) * (s.R * Real.log s.W) ≤
      (s.D:ℝ) * s.b * (s.R * Real.log s.W) := calc
    _ ≤ K * L := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hc
    _ ≤ K * (2*(s.W:ℝ)^s.R) := mul_le_mul_of_nonneg_left h.upper hK.le
    _ ≤ K * (2*(2000*s.R*s.b*Real.log s.W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.hosts (by norm_num)) hK.le
    _ = (4000*K) * s.b * (s.R * Real.log s.W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.size hb) hp.le
  exact_mod_cast le_of_mul_le_mul_right hh hp

include h in
lemma label_bound (hK : 0 < K) {t : ℕ} (ht : t ≤ K*L) : t ≤ s.W^(s.R+1) := by
  have he : (t:ℝ) ≤ (s.W:ℝ)^(s.R+1) := calc
    _ ≤ K * (2*(s.W:ℝ)^s.R) := ht.trans (mul_le_mul_of_nonneg_left h.upper hK.le)
    _ = (2*K)*(s.W:ℝ)^s.R := by ring
    _ ≤ (s.W:ℝ)*(s.W:ℝ)^s.R := mul_le_mul_of_nonneg_right h.width (by positivity)
    _ = _ := (pow_succ' _ _).symm
  exact_mod_cast he

include h in
lemma number_bound {M : ℕ} (hm : 0 < M) (hc : Real.log M ≤ L/8) :
    M.primeFactors.card ≤ s.W^s.R := by
  have he : (M.primeFactors.card:ℝ) ≤ (s.W:ℝ)^s.R := by
    linarith only [avoid_cost hm,h.upper,hc,pow_nonneg s.wp'.le s.R]
  exact_mod_cast he

include h in
lemma modulus_bound {M X : ℕ} (hm : 0 < M) (hx : 0 < X) (he : L = Real.log X)
    (hc : Real.log M ≤ L/8) (hbig : 2*Real.log 100 < L) : 100*M*s.N < X := by
  have hn : 0 < (s.N:ℝ) := by rw [Scale.castN]; exact pow_pos s.gp _
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hl : Real.log s.N ≤ L/4 := by
    rw [Scale.castN,Real.log_pow,Scale.G,Real.log_pow]
    rw [Nat.cast_mul (128:ℕ) s.R, Nat.cast_ofNat]
    have hy : 0 < L := (pow_pos s.wp' _).trans_le h.lower
    linarith only [h.room,h.lower,hy]
  have H : (100:ℝ)*M*s.N < X := by
    apply (Real.log_lt_log_iff (by positivity) hx').mp
    rw [Real.log_mul (by positivity) hn.ne',Real.log_mul (by norm_num) hm'.ne',←he]
    linarith only [hl,hbig,hc,(pow_pos s.wp' _).trans_le h.lower]
  exact_mod_cast H
end Valid

end ExactGaps.Fast
end

end FastLayout

section FastMatching

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (Pr Res prNZ const_assignments omit_sum sum_error marks marks_hit
  marks_card marks_unique affine)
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

/-- A marked residue modulo p² reduces to the label modulo p. -/
private lemma marks_reduce {p : Pr} {n t : ℕ} (h : (n : Res p) ∈ marks p t) :
    n ≡ t [MOD p.val] := by
  obtain ⟨j, _, he⟩ := mem_image.mp h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp he.symm
  exact (hc.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
    (by simp [Nat.ModEq])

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
  lower : ∀ i p, p ∈ r.pool i → s.W^(s.R+s.u (r.band i)+2) < p.val
  labels : ∀ j, label j ≤ s.W^(s.R+1)
  upper : ∀ i p, p ∈ r.pool i → p.val ≤ s.W^(s.R+s.u (r.band i)+4)

variable {M : ℕ} {label : A → ℕ} (hr : r.Admissible M label)

section
variable {r}
omit [DecidableEq A] in
include hr in
lemma Admissible.label_lt (i : A) (p : Pr) (hp : p ∈ r.pool i) (j : A) :
    label j < p.val :=
  (hr.labels j).trans_lt ((Nat.pow_le_pow_right s.wp (by omega)).trans_lt (hr.lower i p hp))
end

omit [DecidableEq A] in
include hr in
lemma score_supported (a : ℕ) (V : Finset A) :
    r.Supported (fun p z => ∑ j ∈ V, score s a M (label j) p z) M a := by
  refine ⟨hr.coprime,hr.lower,hr.upper,?_⟩
  intro i p hp x hx
  have hne : (∑ j ∈ V, score s a M (label j) p (x : Res p)) ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hx
    norm_num at hx
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h : (a:Res p) + M*(x:Res p) ∈ marks p (label j) := by
    by_contra h
    exact hj (ite_eq_right h)
  exact ⟨label j, hr.labels j, marks_reduce (p := p) (by simpa using h)⟩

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
      exact fun hk => hkj (hi (marks_unique (hr.label_lt i p hp k) (hr.label_lt i p hp j) hk he))
  · rw [sum_eq_zero (f := fun j => score s a M (label j) p z) (fun j hj => ite_eq_right (fun he => h ⟨j,hj,he⟩))]
    exact (s.B_pos _).le

include hr in
lemma cover (hd : Distribution) (hi : Function.Injective label) (a : ℕ) (ha : ∀ j, label j ≤ a) :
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
    refine hd r g (div_nonneg (by positivity) s.yp.le) ((div_le_one s.yp).mpr hm)
      (r.score_bound hr hi a V) ?_ (r.score_supported hr a V)
    intro i p hp
    unfold g
    rw [expect_sum_comm]
    simp only [score_mean s a (hr.coprime i p hp) (hr.label_lt i p hp _),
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

end ExactGaps.Fast
end

end FastMatching

section FastPools

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (Pr prNZ inertBin inertBin_mem manyInert translated_base)
open scoped ArithmeticFunction
open scoped BigOperators
attribute [local instance] prNZ

/-! ### Disjoint prime pools, avoiding all divisors of M -/
namespace Scale
variable (s : Scale)

def raw (i : s.I) :=
  inertBin (s.W^(s.R+s.u i+2)) (s.W^(s.R+s.u i+4))

def supply (M : ℕ) (i : s.I) := s.raw i \ M.primeFactors

lemma supply_mem {M p : ℕ} {i : s.I} :
    p ∈ s.supply M i ↔
    ((s.W^(s.R+s.u i+2) < p ∧ p ≤ s.W^(s.R+s.u i+4)) ∧ Inert p) ∧ p ∉ M.primeFactors :=
  mem_sdiff.trans (and_congr_left' inertBin_mem)

lemma supply_card (M : ℕ) (hM : M.primeFactors.card ≤ s.W^s.R) (hD : 2 ≤ s.D) (i : s.I) :
    s.b * s.W^s.u i ≤ (s.supply M i).card := by
  have hN : 2 ≤ s.R+s.u i := by have := s.hR; omega
  have hW : 100 * (s.R+s.u i+4) ≤ s.W := by have := s.hU i; linarith [s.hw']
  have hc : s.W^(s.R+s.u i) ≤ (s.raw i).card := manyInert hN hW s.hlog
  apply le_trans _ (le_card_sdiff _ _)
  apply Nat.le_sub_of_add_le
  apply le_trans _ hc
  rw [pow_add]
  have he : 2*s.b ≤ s.W^s.R := by
    exact (Nat.mul_le_mul_right _ hD).trans s.slots
  have hu : 2 ≤ s.W^s.u i := by
    have hi := s.umin i
    exact le_trans (by have := s.hw'; omega : 2 ≤ s.W)
      (Nat.le_self_pow (by omega) _)
  exact le_trans (Nat.add_le_add_left hM _) (by nlinarith)
end Scale

namespace Scale
variable (s : Scale)

lemma same_bin {M p : ℕ} {i j : s.I} (hi : p ∈ s.supply M i) (hj : p ∈ s.supply M j) :
    i = j := by
  have aux {i j : s.I} (hi : p ∈ s.supply M i) (hj : p ∈ s.supply M j) : ¬ i < j := by
    intro hij
    have ht := s.hn i j hij
    exact not_le.mpr (s.supply_mem.mp hi).1.1.1
      ((s.supply_mem.mp hj).1.1.2.trans (Nat.pow_le_pow_right s.wp (by omega)))
  exact le_antisymm (le_of_not_gt (aux hj hi)) (le_of_not_gt (aux hi hj))

lemma pools (M : ℕ) (hM : M.primeFactors.card ≤ s.W^s.R) (hD : 2 ≤ s.D) :
    ∃ F : s.I → Fin s.b → Finset Pr,
      (∀ i k, (F i k).card = s.W^s.u i) ∧
      (∀ i k p, p ∈ F i k → p.val ∈ s.supply M i) ∧
      (∀ i k k' p, p ∈ F i k → p ∈ F i k' → k = k') := by
  have h (i : s.I) : Nonempty ((Fin s.b × Fin (s.W^s.u i)) ↪ ↥(s.supply M i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using s.supply_card M hM hD i)
  let f (i : s.I) := Classical.choice (h i)
  let P (i : s.I) (k : Fin s.b) (t : Fin (s.W^s.u i)) : Pr :=
    ⟨(f i (k,t)).val, (s.supply_mem.mp (f i (k,t)).property).1.2.1⟩
  have he (i : s.I) {k l : Fin s.b} {t u : Fin (s.W^s.u i)}
      (e : P i k t = P i l u) : (k,t) = (l,u) :=
    (f i).injective (Subtype.ext (congrArg (fun p : Pr => p.val) e))
  refine ⟨fun i k => univ.image (P i k),?_,?_,?_⟩
  · intro i k
    rw [card_image_of_injOn,card_univ,Fintype.card_fin]
    exact fun _ _ _ _ e => congrArg Prod.snd (he i e)
  · intro i k p hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact (f i (k,t)).property
  · intro i k l p hp hp'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    obtain ⟨u,_,e⟩ := mem_image.mp hp'
    exact congrArg Prod.fst (he i e.symm)

lemma allot {A : Type} [Fintype A] {M : ℕ} (hm : M ≠ 0)
    (hM : M.primeFactors.card ≤ s.W^s.R) (hD : 2 ≤ s.D)
    (count : Fintype.card A ≤ s.D * s.b) {label : A → ℕ}
    (hl : ∀ j, label j ≤ s.W^(s.R+1)) :
    ∃ r : Rack s A, r.Admissible M label := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := s.I × Fin s.b)
    (by simpa [I] using count)
  obtain ⟨F,hcard,hmem,hk⟩ := s.pools M hM hD
  let f := fun a => F (e a).1 (e a).2
  have hcap (i : s.I) : (univ.filter (fun a => (e a).1 = i)).card ≤ s.b := by
    apply le_trans _ (by simp : (univ : Finset (Fin s.b)).card ≤ s.b)
    apply card_le_card_of_injOn (fun a => (e a).2) (fun _ _ => mem_univ _)
    intro a ha a' ha' h
    exact e.injective (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm) h)
  have hd (a b : A) (p : Pr) (ha : p ∈ f a) (hb : p ∈ f b) : a = b := by
    have he := s.same_bin (hmem _ _ _ ha) (hmem _ _ _ hb)
    apply e.injective
    refine Prod.ext he (hk _ _ _ p ha ?_)
    rwa [he]
  have hu (a : A) (p : Pr) (ha : p ∈ f a) : p.val ≤ s.W^(s.R+s.u (e a).1+4) :=
    (s.supply_mem.mp (hmem _ _ _ ha)).1.1.2
  have hs (a : A) (p : Pr) (ha : p ∈ f a) : p.val^2 ≤ s.Q := by
    apply le_trans (Nat.pow_le_pow_left (hu a p ha) 2)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right s.wp (by have := s.hU (e a).1; omega)
  refine ⟨⟨fun a => (e a).1,hcap,f,fun a => hcard _ _,hd,hs⟩,
    fun a p ha => (s.supply_mem.mp (hmem _ _ _ ha)).1.2,?_,?_,hl,hu⟩
  · intro a p ha
    apply Nat.Coprime.symm
    exact p.property.coprime_iff_not_dvd.mpr fun h =>
      (s.supply_mem.mp (hmem _ _ _ ha)).2 (Nat.mem_primeFactors.mpr ⟨p.property,h,hm⟩)
  · intro a p ha
    exact (s.supply_mem.mp (hmem _ _ _ ha)).1.1.1
end Scale

theorem translated_scale (hd : Distribution) (y : ℕ) (s : Scale) {X M : ℕ} (S : Finset ℕ) (hm : Odd M)
    (hD : 2 ≤ s.D) (hM : M.primeFactors.card ≤ s.W^s.R)
    (hx : 100*M*s.N < X) (hc : S.card ≤ s.D * s.b)
    (ht : ∀ t ∈ S, t ≤ s.W^(s.R+1)) :
    ∃ n, 2 * X + 3*y < 3 * n ∧ 4 * n < 3 * X + 4*y ∧ 4 * n ≡ 1 [MOD M] ∧
      ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n-t ∧ ¬q^2 ∣ n-t := by
  have hn : s.W^(s.R+1) ≤ s.N := by
    rw [Scale.N,←pow_mul]
    apply Nat.pow_le_pow_right s.wp
    exact le_trans (by have := s.rpos; omega : s.R+1 ≤ 128*s.R)
      (Nat.le_mul_of_pos_left _ s.bpos)
  obtain ⟨a,ha,hb⟩ := translated_base y hm ((pow_pos s.wp _).trans_le hn) hx
  obtain ⟨r,hr⟩ := s.allot (A := ↥S) hm.pos.ne' hM hD
    (by simpa using hc) (label := Subtype.val) (fun j => ht j j.property)
  obtain ⟨x,hs⟩ := r.cover hr hd Subtype.val_injective a
    (fun j => (ht j j.property).trans (hn.trans ha))
  exact ⟨a + M*x.val,(hb x).1,(hb x).2.1,(hb x).2.2,fun t h => hs ⟨t,h⟩⟩

end ExactGaps.Fast
end

end FastPools

section SharpLayout

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed (power_window round_slots)

private def sharpR (D : ℕ) : ℕ := 2^18 * D^2 * 2^(6*D)

private lemma sharpR_lower (D : ℕ) (hD : 2 ≤ D) :
    32 * (D+1) ≤ sharpR D ∧ 2^D ≤ sharpR D := by
  have hd : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have he : 2^D ≤ (2:ℕ)^(6*D) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^18 * D^2 := by positivity
  unfold sharpR
  exact ⟨le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity)),
    he.trans (Nat.le_mul_of_pos_left _ hp)⟩

/-- Subtracting seven from a geometric progression absorbs the offset in
    the separation condition while retaining the exact ratio sixteen. -/
private lemma sharp_layout (D : ℕ) (hD : 2 ≤ D) :
    ∃ d : Layout, d.D = D ∧ d.R = sharpR D := by
  let a := 2^17 * D * (2^D)^2
  let t (i : Fin D) := a * 16^(D-1-i.val)
  let u (i : Fin D) := t i - 7
  have ha (i : Fin D) : a ≤ t i := Nat.le_mul_of_pos_right _ (by positivity)
  have hs (i : Fin D) : 100000 * D * (2^D)^2 ≤ u i := by
    have hi := ha i
    have hv : 0 < D * (2^D)^2 := by positivity
    unfold a at hi
    rw [mul_assoc] at hi
    rw [mul_assoc]
    unfold u
    omega
  have ht (i : Fin D) : 7 ≤ t i := by
    have hi := ha i
    have hv : 0 < D * (2^D)^2 := by positivity
    unfold a at hi
    rw [mul_assoc] at hi
    omega
  have hn (i j : Fin D) (hij : i < j) : 16 * (u j + 6) ≤ u i := by
    have he : 16 * t j ≤ t i := by
      calc
        _ = a * 16^(D-1-j.val+1) := by unfold t; rw [pow_succ]; ring
        _ ≤ t i := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega))
    have hj := ht j
    unfold u
    omega
  have hr (i : Fin D) : D*(u i+6) ≤ sharpR D := by
    have hi : u i + 6 ≤ t i := by have := ht i; unfold u; omega
    calc
      _ ≤ D * (a * 16^D) := Nat.mul_le_mul_left D (hi.trans
        (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega))))
      _ = 2^17 * D^2 * 2^(6*D) := by
        change D * ((2^17 * D * (2^D)^2) * (2^4)^D) = _
        rw [show 6*D = D*2 + 4*D by ring,pow_add,pow_mul,pow_mul]
        ring
      _ ≤ sharpR D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact ⟨⟨D,sharpR D,u,by omega,hD,(sharpR_lower D hD).1,hs,hn,hr⟩, rfl, rfl⟩

private lemma sharp_log {D : ℕ} (hD : 2 ≤ D) :
    Real.log (sharpR D) =
      18 * Real.log 2 + 2 * Real.log D + 6 * (D:ℝ) * Real.log 2 := by
  unfold sharpR
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma sharp_width {L : ℝ} (hL : 1 < L) (d : Layout) (hD : 2 ≤ d.D)
    (hR : d.R = sharpR d.D)
    (hA : Real.log (100000 * (d.R:ℝ) * d.D) ≤ Real.log (Real.log L)) :
    ∃ W : ℕ, W = ⌊Real.exp (Real.log L / d.R)⌋₊ ∧
      4*(2^d.D+d.D) ≤ W ∧ 100*(2*d.R+4) ≤ W ∧ 256 ≤ Real.log W ∧
      2000 * (d.R:ℝ) * (↑(2^d.D : ℕ) : ℝ) * Real.log W ≤ W := by
  have hr : 0 < d.R := by have := d.hR; omega
  have hr1 : (1:ℝ) ≤ d.R := by exact_mod_cast hr
  have hrp : (0:ℝ) < d.R := by linarith
  have hd : (2:ℝ) ≤ d.D := by exact_mod_cast hD
  have hv : (2:ℕ)^d.D ≤ d.R := hR ▸ (sharpR_lower d.D hD).2
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlogR : Real.log d.R ≤ 18 + 8 * (d.D : ℝ) := by
    rw [hR,sharp_log hD]
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (d.D:ℝ)),
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) d.D),hlog2]
  let t := Real.log L / d.R
  let W := ⌊Real.exp t⌋₊
  have ht : 100000*(d.D:ℝ) ≤ t := by
    have hj := (Real.log_le_log_iff (by positivity) (Real.log_pos hL)).mp hA
    exact (le_div_iff₀ hrp).mpr (by linarith only [hj])
  have ht' : 100000 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hf : Real.exp t < (W:ℝ) + 1 := Nat.lt_floor_add_one _
  have hr2 : (d.R:ℝ) ≤ (d.R:ℝ)^2 := by nlinarith
  have he : 4000 * (d.R:ℝ)^2 ≤ Real.exp (t/2) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4000),hlogR,ht,hd]
  have hw : 2000*(d.R:ℝ)^2 * t ≤ W := by
    have hm := mul_le_mul he (Real.add_one_le_exp (t/2)) (by positivity) (Real.exp_pos _).le
    rw [←Real.exp_add,add_halves] at hm
    linarith only [hf,hm,hr2,hr1]
  have hwr : 2000*(d.R:ℝ)^2 ≤ W :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ t)).trans hw
  have hwt : t ≤ W :=
    (le_mul_of_one_le_left ht0.le (by linarith : 1 ≤ 2000*(d.R:ℝ)^2)).trans hw
  have hwp : 0 < (W:ℝ) := ht0.trans_le hwt
  have hwR : 100*(2*d.R+4) ≤ W := by
    have : 100*(2*(d.R:ℝ)+4) ≤ W := by linarith only [hr1,hr2,hwr]
    exact_mod_cast this
  have hwv : 4*(2^d.D+d.D) ≤ W := by
    have := Nat.lt_two_pow_self (n := d.D)
    omega
  have huw : Real.log W ≤ t :=
    (Real.log_le_log hwp (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hlw : 256 ≤ Real.log W := by
    have hu : Real.exp t ≤ 2*(W:ℝ) := by linarith
    have hb := Real.log_le_log (Real.exp_pos _) hu
    rw [Real.log_exp,Real.log_mul (by norm_num) hwp.ne'] at hb
    linarith
  refine ⟨W,rfl,hwv,hwR,hlw,?_⟩
  have hv' : (↑(2^d.D : ℕ) : ℝ) ≤ d.R := by exact_mod_cast hv
  have hmul : 2000 * (d.R:ℝ) * (↑(2^d.D : ℕ) : ℝ) ≤ 2000 * (d.R:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hv' hrp.le]
  exact (mul_le_mul hmul huw (by linarith) (by positivity)).trans hw

private lemma sharp_vary {L K : ℝ} (hL : 1 < L) {D : ℕ} (hd : 2 ≤ D)
    (hk : 4000*K ≤ D)
    (hA : Real.log (100000 * (sharpR D:ℝ) * D) ≤ Real.log (Real.log L)) :
    ∃ s : Scale, Valid s K L := by
  obtain ⟨d,he,hR⟩ := sharp_layout D hd
  subst D
  rw [← hR] at hA
  obtain ⟨W,hW,hw,hw',hl,hsmall⟩ := sharp_width hL d hd hR hA
  let v := 2^d.D
  have hv : (0:ℕ) < v := by unfold v; positivity
  have hr : 0 < d.R := by have := d.hR; omega
  have hr' : 0 < (d.R:ℝ) := by exact_mod_cast hr
  have kw : 2*K ≤ (W:ℝ) := by
    have hdw : (d.D:ℝ) ≤ W := by exact_mod_cast (show d.D ≤ W by omega)
    linarith
  obtain ⟨lo,hi⟩ := power_window hr (by linarith : 0 < L) (by omega : 2*d.R ≤ W) hW
  obtain ⟨l,h1,hs,he,hf⟩ := round_slots hr hv (by omega : 1 ≤ W) hl hsmall
  have hx : d.D * (v*l) ≤ W^d.R := by
    have h0 : (d.D:ℝ) ≤ d.R := by exact_mod_cast (show d.D ≤ d.R by have := d.hR; omega)
    have hm : (d.D:ℝ) ≤ 1000 * d.R * Real.log W := by
      nlinarith only [h0,hr',hl]
    have hn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (v*l))
    have hc : (d.D:ℝ) * (↑(v*l:ℕ):ℝ) ≤ (W:ℝ)^d.R := by linarith only [he,hn]
    exact_mod_cast hc
  exact ⟨⟨d,W,l,h1,hw,hw',hl,hs,hx⟩,hd,hk,lo,hi,kw,he,hf⟩

/-- The logarithmic cost is bounded by (6 log 2 + 3δ) D plus a constant
    depending on δ. Thus every strictly smaller slope is admissible. -/
theorem sharp_scales {c : ℝ} (hc : 0 < c) (hb : 24000 * Real.log 2 * c < 1) :
    ∀ᶠ X : ℕ in atTop, ∃ s : Scale, Valid s (c * logThree X) (Real.log X) := by
  let C := 4000*c
  have hC : 0 < C := by unfold C; positivity
  let δ := (1 - 6 * Real.log 2 * C) / (6*C)
  have hδ : 0 < δ := by
    refine div_pos ?_ (by positivity)
    unfold C
    linarith
  let a := Real.log 100000 + 18 * Real.log 2 - 3 * Real.log δ
  let b := 6 * Real.log 2 + 3 * δ
  have hb0 : 0 < b := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); unfold b; positivity
  have hbc : 0 < 1-b*C := by
    have he : δ * (6*C) = 1 - 6 * Real.log 2 * C := div_mul_cancel₀ _ (by positivity)
    unfold b
    linarith only [he,mul_pos hδ hC]
  have tl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ta : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tl)
  filter_upwards [tl.eventually (eventually_gt_atTop 1), ta.eventually (eventually_ge_atTop (2/C)),
    ta.eventually (eventually_ge_atTop ((a+b)/(1-b*C)))] with X hL hX hA
  have hx : 2 ≤ C * logThree X := (div_le_iff₀' hC).mp hX
  let D := ⌈C * logThree X⌉₊
  have hl : C * logThree X ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < C * logThree X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd : 2 ≤ D := by exact_mod_cast hx.trans hl
  have hp : (0:ℝ) < sharpR D := by unfold sharpR; positivity
  have hlog : Real.log D ≤ δ * D - Real.log δ := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < δ * (D:ℝ))
    rw [Real.log_mul hδ.ne' (by positivity)] at h
    linarith
  apply sharp_vary hL hd
  · unfold C at hl
    linarith
  · change Real.log (100000 * (sharpR D:ℝ) * D) ≤ logThree X
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne',
      sharp_log hd]
    calc
      _ ≤ a + b * D := by unfold a b; linarith only [hlog]
      _ ≤ logThree X := by
        have ha : a+b ≤ (1-b*C)*logThree X := (div_le_iff₀' hbc).mp hA
        linarith only [ha,mul_le_mul_of_nonneg_left hu.le hb0.le]

theorem sharp_linear (hd : Distribution) {c : ℝ} (hc : 0 < c)
    (hb : 24000 * Real.log 2 * c < 1) : LinearCover c := by
  have tl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ta : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tl)
  unfold LinearCover
  filter_upwards [sharp_scales hc hb, eventually_gt_atTop (0:ℕ),
    ta.eventually (eventually_gt_atTop 0),
    tl.eventually (eventually_gt_atTop (2*Real.log 100))] with X hs hX hA hbig
  obtain ⟨s,h⟩ := hs
  intro y M hm hM S ht hcard
  have hK : 0 < c * logThree X := mul_pos hc hA
  exact translated_scale hd y s S hm h.depth (h.number_bound hm.pos hM)
    (h.modulus_bound hm.pos hX rfl hM hbig) (h.size_bound hK hcard)
    (fun t hu => h.label_bound hK (ht t hu).2)

end ExactGaps.Fast
end

end SharpLayout
