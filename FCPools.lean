module

public import FCMatching
public import FCPrime

@[expose] public section
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed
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

lemma τ_le (i : s.I) : s.τ i ≤ s.u i := by
  have h := s.hs i
  have h1 : 0 < (2^s.D)^2 := by positivity
  have hd : s.τ i ≤ s.D * s.τ i := Nat.le_mul_of_pos_left _ s.hD
  apply le_trans _ h
  exact le_trans (by linarith : s.τ i ≤ 8*s.D*s.τ i+10)
    (Nat.le_mul_of_pos_left _ h1)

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
    have hi := (s.ht i).trans (s.τ_le i)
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
    have ht := (s.hn i j hij).trans (s.τ_le i)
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
    fun a p ha => (s.supply_mem.mp (hmem _ _ _ ha)).1.2,?_,?_,hu⟩
  · intro a p ha
    apply Nat.Coprime.symm
    exact p.property.coprime_iff_not_dvd.mpr fun h =>
      (s.supply_mem.mp (hmem _ _ _ ha)).2 (Nat.mem_primeFactors.mpr ⟨p.property,h,hm⟩)
  · intro a p ha j
    exact (hl j).trans_lt (lt_of_le_of_lt (Nat.pow_le_pow_right s.wp (by omega))
      (s.supply_mem.mp (hmem _ _ _ ha)).1.1.1)
end Scale

lemma ln2b : 1/2 ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at this
  linarith

lemma avoid_cost {M : ℕ} (hm : 0 < M) :
    (M.primeFactors.card:ℝ) ≤ 2*Real.log M := by
  have hp : 2^M.primeFactors.card ≤ M := by
    apply le_trans _ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^M.primeFactors.card)
    (by exact_mod_cast hp : (2:ℝ)^M.primeFactors.card ≤ M)
  rw [Real.log_pow] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left ln2b (Nat.cast_nonneg (α := ℝ) M.primeFactors.card)]

lemma choose_base {M X N : ℕ} (hm : Odd M) (hn : 0 < N) (hx : 100*M*N < X) :
    ∃ a : ℕ, N ≤ a ∧ ∀ x : Fin N,
      2 * X < 3 * (a + M * x.val) ∧ 4 * (a + M * x.val) < 3 * X ∧
      4 * (a + M * x.val) ≡ 1 [MOD M] := by
  have hp := hm.pos
  let : NeZero M := ⟨hp.ne'⟩
  have hc : Nat.Coprime 4 M := (Nat.coprime_two_left.mpr hm).pow_left 2
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 4 M).mpr hc
  let b := 2*X/3 + 1
  let z : ZMod M := ↑u⁻¹ - b
  have hz : z.val < M := ZMod.val_lt z
  have hb : N ≤ b := by
    have he : N ≤ M*N := Nat.le_mul_of_pos_left _ hp
    unfold b
    rw [mul_assoc] at hx
    omega
  refine ⟨b+z.val,hb.trans (Nat.le_add_right _ _),fun x => ?_⟩
  have hl := Nat.mul_le_mul_left M x.isLt
  rw [Nat.mul_succ] at hl
  rw [mul_assoc] at hx
  have hm1 := Nat.le_mul_of_pos_right M hn
  refine ⟨by unfold b; omega, by unfold b; omega,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← hu, Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    Nat.cast_add, ZMod.natCast_zmod_val]
  simp [z]

/-- A finitary criterion with room for arbitrary odd progression moduli,
including ones sharing prime factors with our supplies. -/
theorem cover_of_scale (s : Scale) {X M : ℕ} (S : Finset ℕ) (hm : Odd M)
    (hD : 2 ≤ s.D) (hM : M.primeFactors.card ≤ s.W^s.R)
    (hx : 100*M*s.N < X) (hc : S.card ≤ s.D * s.b)
    (ht : ∀ t ∈ S, t ≤ s.W^(s.R+1)) :
    ∃ n, 2 * X < 3 * n ∧ 4 * n < 3 * X ∧ 4 * n ≡ 1 [MOD M] ∧
      ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n-t ∧ ¬q^2 ∣ n-t := by
  have hn : s.W^(s.R+1) ≤ s.N := by
    rw [Scale.N,←pow_mul]
    apply Nat.pow_le_pow_right s.wp
    exact le_trans (by have := s.rpos; omega : s.R+1 ≤ 128*s.R)
      (Nat.le_mul_of_pos_left _ s.bpos)
  obtain ⟨a,ha,hb⟩ := choose_base hm ((pow_pos s.wp _).trans_le hn) hx
  obtain ⟨r,hr⟩ := s.allot (A := ↥S) hm.pos.ne' hM hD
    (by simpa using hc) (label := Subtype.val) (fun j => ht j j.property)
  obtain ⟨x,hs⟩ := r.cover hr Subtype.val_injective a
    (fun j => (ht j j.property).trans (hn.trans ha))
  exact ⟨a + M*x.val,(hb x).1,(hb x).2.1,(hb x).2.2,fun t h => hs ⟨t,h⟩⟩

end ExactGaps.Fixed
end
