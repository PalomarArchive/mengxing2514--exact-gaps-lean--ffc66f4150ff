module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Tactic

@[expose] public section

/-!
# Prescribing gaps between sums of two squares

Wenxuan Chen. ORCID 0009-0007-1108-7147.
Selected lemmas for the 13 December 2026 manuscript, ported to Lean and Mathlib 4.36.0.

This file proves finite steps in the two-frequency argument, differencing,
conditional sampling, the treatment of collisions, and the iteration.
It also proves the implication from FixedCover to divergence of the
normalized largest gap for natural cutoffs. The hypothesis FixedCover is proved
in FixedCover.lean. Erdos222.lean gives the unconditional quantitative bound.
-/

section FrequenciesPart

/-!
Recovery of the early part of a Fourier sample (Section 3.1).
All frequencies are real representatives. Nearness modulo one is witnessed by
an integer translate, so the two arcs may cross zero independently.
-/
open Finset
namespace ExactGaps

/-- A finite sum of rational local frequencies. -/
noncomputable def localFrequency (S : Finset ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑ p ∈ S, (a p : ℝ) / (p : ℝ)

/-- The local indices are extended by zero at primes absent from the sample. -/
def zeroIndex (S : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ∈ S then a p else 0

def inFreqArc (θ r x : ℝ) : Prop := ∃ m : ℤ, |x - θ - (m:ℝ)| ≤ r

theorem clear_frequency {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (a : ℕ → ℤ) :
    ∃ z : ℤ, (↑(S.prod id) : ℝ) * localFrequency S a = (z : ℝ) := by
  refine ⟨∑ p ∈ S, (↑((S.erase p).prod id) : ℤ) * a p, ?_⟩
  unfold localFrequency
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl fun p h => ?_
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
  have he : (↑(S.prod id) : ℝ) = (↑((S.erase p).prod id) : ℝ) * (p:ℝ) := by
    exact_mod_cast (S.prod_erase_mul id h).symm
  rw [he, Int.cast_mul, Int.cast_natCast]
  field_simp

/-- An integer sum has every local numerator divisible by its own prime. -/
theorem frequency_integral_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {a : ℕ → ℤ} {k : ℤ} (h : localFrequency S a = (k:ℝ)) {p : ℕ} (hmem : p ∈ S) :
    (p:ℤ) ∣ a p := by
  let R := S.erase p
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p hmem).ne_zero
  have hf : localFrequency R a + (a p:ℝ) / p = (k:ℝ) := by
    rw [← h]
    exact S.sum_erase_add (fun q => (a q:ℝ) / q) hmem
  obtain ⟨z,hz⟩ := clear_frequency (S := R) (fun q hq => hp q (mem_of_mem_erase hq)) a
  have hd : (p:ℤ) ∣ (↑(R.prod id) : ℤ) * a p := by
    refine ⟨(↑(R.prod id) : ℤ) * k - z, ?_⟩
    have hreal : (↑(R.prod id) : ℝ) * (a p:ℝ) =
        (p:ℝ) * ((↑(R.prod id) : ℝ) * (k:ℝ) - (z:ℝ)) := by
      rw [← hz, ← hf]
      field_simp
      ring
    exact_mod_cast hreal
  refine ((Nat.prime_iff_prime_int.mp (hp p hmem)).dvd_or_dvd hd).resolve_left ?_
  intro hdiv
  obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff.mp (hp p hmem)).dvd_finsetProd_iff id).mp
    (Int.natCast_dvd_natCast.mp hdiv)
  have he : p = q := (Nat.prime_dvd_prime_iff_eq (hp p hmem) (hp q (mem_of_mem_erase hq))).mp hpq
  exact (mem_erase.mp hq).1 he.symm

/-- Separation of rational frequencies by multiplying the arc width by a
common denominator. A short arc contains at most one such class modulo one. -/
theorem frequency_arc_integral {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (a : ℕ → ℤ) {k : ℤ} {w : ℝ} (hsmall : (↑(S.prod id) : ℝ) * w < 1)
    (h : |localFrequency S a - (k:ℝ)| ≤ w) :
    localFrequency S a = (k:ℝ) := by
  have hpos : (0:ℝ) < (↑(S.prod id) : ℝ) := by
    exact_mod_cast (show 0 < S.prod id from prod_pos fun p hm => (hp p hm).pos)
  obtain ⟨z,hz⟩ := clear_frequency hp a
  have hi : |(z:ℝ) - (↑(S.prod id) : ℝ) * (k:ℝ)| < 1 := by
    rw [← hz, ← mul_sub, abs_mul, abs_of_pos hpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hpos.le) hsmall
  have hz' : |z - (↑(S.prod id) : ℤ)*k| < 1 := by exact_mod_cast hi
  have he := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz')
  apply mul_left_cancel₀ hpos.ne'
  rw [hz]
  exact_mod_cast he

theorem extend_frequency {S U : Finset ℕ} (hs : S ⊆ U) (a : ℕ → ℕ) :
    localFrequency S (fun q => (a q:ℤ)) =
      localFrequency U (fun q => (zeroIndex S a q:ℤ)) := by
  unfold localFrequency
  apply sum_subset_zero_on_sdiff hs
  · intro q h
    simp [zeroIndex,(mem_sdiff.mp h).2]
  · intro q h
    simp [zeroIndex,h]

/-- For one common arc, zero extension makes the local indices identical even
when the two prime sets differ. The denominator budget is the product of the
two sample products, so there is no coprimality assumption between samples. -/
theorem single_frequency_recovery {S T : Finset ℕ} {a b : ℕ → ℕ} {r θ : ℝ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a p < p)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ b p < p)
    (hsep : (↑(S.prod id) : ℝ) * (↑(T.prod id) : ℝ) * (2*r) < 1)
    (ha : inFreqArc θ r (localFrequency S (fun p => (a p:ℤ))))
    (hb : inFreqArc θ r (localFrequency T (fun p => (b p:ℤ)))) :
    ∀ p ∈ S ∪ T, zeroIndex S a p = zeroIndex T b p := by
  let U := S ∪ T
  have hp : ∀ p ∈ U, Nat.Prime p := by
    intro p h
    rcases mem_union.mp h with h' | h'
    · exact (hs p h').1
    · exact (ht p h').1
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  have hr : 0 ≤ r := le_trans (abs_nonneg _) hm
  have hi : 1 ≤ (S ∩ T).prod id :=
    prod_pos fun p h => (hs p (mem_inter.mp h).1).1.pos
  have hbound : U.prod id ≤ S.prod id * T.prod id := by
    rw [← prod_union_inter]
    exact Nat.le_mul_of_pos_right _ hi
  have hlim : (↑(U.prod id) : ℝ) * (2*r) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsep
    exact_mod_cast hbound
  let c := fun p => (zeroIndex S a p:ℤ) - (zeroIndex T b p:ℤ)
  have heq : localFrequency U c =
      localFrequency S (fun p => (a p:ℤ)) - localFrequency T (fun p => (b p:ℤ)) := by
    rw [extend_frequency (U := U) subset_union_left a,
      extend_frequency (U := U) subset_union_right b]
    simp only [localFrequency, c, Int.cast_sub, sub_div, sum_sub_distrib]
  have hclose : |localFrequency U c - (↑(m-n:ℤ) : ℝ)| ≤ 2*r := by
    rw [heq, Int.cast_sub]
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
    obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he := frequency_arc_integral hp c hlim hclose
  intro p h
  have hcong : zeroIndex T b p ≡ zeroIndex S a p [MOD p] :=
    Nat.modEq_iff_dvd.mpr (frequency_integral_dvd hp he h)
  have hpos := (hp p h).pos
  symm
  apply hcong.eq_of_lt_of_lt
  · unfold zeroIndex
    split
    · exact (ht _ ‹_›).2
    · exact hpos
  · unfold zeroIndex
    split
    · exact (hs _ ‹_›).2
    · exact hpos

/-- Two prescribed arcs determine the active prime set and both local
indices. A prime is allowed to be invisible to either individual frequency. -/
theorem two_frequency_recovery {S T : Finset ℕ} {a a' b b' : ℕ → ℕ} {r θ θ' : ℝ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a p < p ∧ a' p < p ∧ (a p ≠ 0 ∨ a' p ≠ 0))
    (ht : ∀ p ∈ T, Nat.Prime p ∧ b p < p ∧ b' p < p ∧ (b p ≠ 0 ∨ b' p ≠ 0))
    (hsep : (↑(S.prod id) : ℝ) * (↑(T.prod id) : ℝ) * (2*r) < 1)
    (ha : inFreqArc θ r (localFrequency S (fun p => (a p:ℤ))))
    (hb : inFreqArc θ r (localFrequency T (fun p => (b p:ℤ))))
    (ha' : inFreqArc θ' r (localFrequency S (fun p => (a' p:ℤ))))
    (hb' : inFreqArc θ' r (localFrequency T (fun p => (b' p:ℤ)))) :
    S = T ∧ ∀ p ∈ S, a p = b p ∧ a' p = b' p := by
  have h := single_frequency_recovery (a:=a) (b:=b)
    (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
    (fun p h => ⟨(ht p h).1,(ht p h).2.1⟩) hsep ha hb
  have h' := single_frequency_recovery (a:=a') (b:=b')
    (fun p h => ⟨(hs p h).1,(hs p h).2.2.1⟩)
    (fun p h => ⟨(ht p h).1,(ht p h).2.2.1⟩) hsep ha' hb'
  have he : S = T := by
    ext p
    constructor
    · intro hS
      by_contra hT
      have hU : p ∈ S ∪ T := mem_union.mpr (Or.inl hS)
      have e := h p hU
      have e' := h' p hU
      simp only [zeroIndex, ite_eq_left hS, ite_eq_right hT] at e e'
      exact (hs p hS).2.2.2.elim (fun hn => hn e) (fun hn => hn e')
    · intro hT
      by_contra hS
      have hU : p ∈ S ∪ T := mem_union.mpr (Or.inr hT)
      have e := h p hU
      have e' := h' p hU
      simp only [zeroIndex, ite_eq_left hT, ite_eq_right hS] at e e'
      exact (ht p hT).2.2.2.elim (fun hn => hn e.symm) (fun hn => hn e'.symm)
  refine ⟨he, ?_⟩
  intro p hS
  have hT : p ∈ T := he ▸ hS
  have hU : p ∈ S ∪ T := mem_union.mpr (Or.inl hS)
  simpa only [zeroIndex, ite_eq_left hS, ite_eq_left hT] using And.intro (h p hU) (h' p hU)


/-- With at most 16b slots and primes at most L², the paper's inequality
2r < L^(-64b) is sufficient for both samples. -/
theorem early_denominator_budget {S T : Finset ℕ} {b : ℕ} {L r : ℝ}
    (hL : 1 ≤ L) (hr : 0 ≤ r)
    (hs : S.card ≤ 16*b) (ht : T.card ≤ 16*b)
    (hp : ∀ p ∈ S ∪ T, (p:ℝ) ≤ L^2)
    (hshort : 2*r < 1 / (L ^ (64*b))) :
    (↑(S.prod id):ℝ) * (↑(T.prod id):ℝ) * (2*r) < 1 := by
  have aux (U : Finset ℕ) (hu : U ⊆ S ∪ T) (hc : U.card ≤ 16*b) :
      (↑(U.prod id):ℝ) ≤ (L^2)^(16*b) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ U, L^2 := prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
        (fun p h => hp p (hu h))
      _ = (L^2)^U.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hL) hc
  have h : (↑(S.prod id):ℝ) * (↑(T.prod id):ℝ) ≤ L ^ (64*b) := by
    calc
      _ ≤ (L^2)^(16*b) * (L^2)^(16*b) :=
        mul_le_mul (aux S subset_union_left hs) (aux T subset_union_right ht)
          (by positivity) (by positivity)
      _ = L ^ (64*b) := by rw [← pow_add, ← pow_mul]; congr 1; omega
  have hpos : 0 < L := by linarith
  rw [mul_comm _ (2*r)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity))
    ((lt_div_iff₀ (by positivity : 0 < L^(64*b))).mp hshort)


/-- On disjoint slot pools, the recovered prime set identifies the ordered
sample. The functions a, a', b, b' index the two frequencies by sample prime. -/
theorem early_slot_recovery {ι : Type*} (I : Finset ι) (pool : ι → Finset ℕ)
    (q u : ι → ℕ) (a a' b b' : ℕ → ℕ) {r θ θ' L : ℝ} {B : ℕ}
    (hmem : ∀ i ∈ I, q i ∈ pool i ∧ u i ∈ pool i)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ pool i, p ∈ pool j → i = j)
    (hq : ∀ i ∈ I, Nat.Prime (q i) ∧ (q i:ℝ) ≤ L^2 ∧
      a (q i) < q i ∧ a' (q i) < q i ∧ (a (q i) ≠ 0 ∨ a' (q i) ≠ 0))
    (hu : ∀ i ∈ I, Nat.Prime (u i) ∧ (u i:ℝ) ≤ L^2 ∧
      b (u i) < u i ∧ b' (u i) < u i ∧ (b (u i) ≠ 0 ∨ b' (u i) ≠ 0))
    (hL : 1 ≤ L) (hr : 0 ≤ r) (hslots : I.card ≤ 16*B)
    (hshort : 2*r < 1 / (L ^ (64*B)))
    (ha : inFreqArc θ r (∑ i ∈ I, (a (q i):ℝ) / q i))
    (hb : inFreqArc θ r (∑ i ∈ I, (b (u i):ℝ) / u i))
    (ha' : inFreqArc θ' r (∑ i ∈ I, (a' (q i):ℝ) / q i))
    (hb' : inFreqArc θ' r (∑ i ∈ I, (b' (u i):ℝ) / u i)) :
    ∀ i ∈ I, q i = u i ∧ a (q i) = b (u i) ∧ a' (q i) = b' (u i) := by
  have hs : ∀ p ∈ I.image q, Nat.Prime p ∧ a p < p ∧ a' p < p ∧ (a p ≠ 0 ∨ a' p ≠ 0) := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hq i hi).1,(hq i hi).2.2⟩
  have ht : ∀ p ∈ I.image u, Nat.Prime p ∧ b p < p ∧ b' p < p ∧ (b p ≠ 0 ∨ b' p ≠ 0) := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hu i hi).1,(hu i hi).2.2⟩
  have hp : ∀ p ∈ I.image q ∪ I.image u, (p:ℝ) ≤ L^2 := by
    intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hq i hi).2.1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hu i hi).2.1
  have hbudget := early_denominator_budget hL hr (card_image_le.trans hslots)
    (card_image_le.trans hslots) hp hshort
  have hinj (v : ι → ℕ) (hv : ∀ i ∈ I, v i ∈ pool i) :
      Set.InjOn v (↑I : Set ι) := by
    intro i hi j hj h
    exact hdis i hi j hj (v i) (hv i hi) (h.symm ▸ hv j hj)
  have hiq := hinj q (fun i h => (hmem i h).1)
  have hiu := hinj u (fun i h => (hmem i h).2)
  have he := two_frequency_recovery hs ht hbudget (θ := θ) (θ' := θ')
    (by simpa [localFrequency, sum_image hiq] using ha)
    (by simpa [localFrequency, sum_image hiu] using hb)
    (by simpa [localFrequency, sum_image hiq] using ha')
    (by simpa [localFrequency, sum_image hiu] using hb')
  intro i hi
  have hqi : q i ∈ I.image q := mem_image_of_mem _ hi
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (show q i ∈ I.image u by rw [← he.1]; exact hqi)
  have hij := hdis i hi j hj (q i) (hmem i hi).1 (hj' ▸ (hmem j hj).2)
  subst j
  rw [hj']
  exact ⟨rfl, he.2 _ hqi⟩

end ExactGaps

end FrequenciesPart

section EnvelopePart

/-!
The absolute Fourier majorant used simultaneously over all residue classes.
Only the finite character expansion and the individual geometric sum estimates
are input. Translation parameters can be chosen after the coefficients.
-/
open Finset
namespace ExactGaps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]

noncomputable def fourierEnvelope (a : (i : ι) → τ i → ℂ) (B : ((i : ι) → τ i) → ℝ) :=
  ∑ t : (i : ι) → τ i, (∏ i, ‖a i (t i)‖) * B t

/-- An arbitrary translate of each factor is dominated by the same absolute sum.
    The bound holds for all translated intervals satisfying the geometric estimate. -/
theorem uniform_fourier_majorant
    (a : (i : ι) → τ i → ℂ) (χ : (i : ι) → τ i → ℤ → ℂ)
    (hχ : ∀ i t x y, χ i t (x+y) = χ i t x * χ i t y)
    (hu : ∀ i t y, ‖χ i t y‖ = 1)
    (f : ι → ℤ → ℂ) (hf : ∀ i z, f i z = ∑ t, a i t * χ i t z)
    (H : ℝ) (B : ((i : ι) → τ i) → ℝ)
    (I : Finset ℤ)
    (hg : ∀ t : (i : ι) → τ i, ‖∑ z ∈ I, ∏ i, χ i (t i) z‖ ≤ H * B t)
    (v : ι → ℤ) :
    ‖∑ z ∈ I, ∏ i, f i (z + v i)‖ ≤ H * fourierEnvelope a B := by
  let c := fun t : (i : ι) → τ i => ∏ i, a i (t i) * χ i (t i) (v i)
  have hc (t : (i : ι) → τ i) : ‖c t‖ = ∏ i, ‖a i (t i)‖ := by
    simp [c, norm_prod, hu]
  have he (z : ℤ) : (∏ i, f i (z+v i)) =
      ∑ t : (i : ι) → τ i, c t * ∏ i, χ i (t i) z := by
    simp_rw [hf, hχ]
    rw [Fintype.prod_sum (κ := τ)
      (fun i t => a i t * (χ i t z * χ i t (v i)))]
    apply sum_congr rfl
    intro t _
    unfold c
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum]
  unfold fourierEnvelope
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro t _
  rw [norm_mul, hc]
  calc
    _ ≤ (∏ i, ‖a i (t i)‖) * (H * B t) :=
      mul_le_mul_of_nonneg_left (hg t) (by positivity)
    _ = _ := by ring

/-- A single majorant controls every residue. Squaring the maximum incurs
    the normalization factor four, with no factor for the number of residues. -/
theorem maximal_second_moment {Ω V : Type*} (S : Finset Ω) (R : Finset V)
    (hR : R.Nonempty) (C : Ω → V → ℝ) (M : Ω → ℝ)
    (hc : ∀ ω ∈ S, ∀ v ∈ R, 0 ≤ C ω v ∧ C ω v ≤ 2 * M ω) :
    (∑ ω ∈ S, (R.sup' hR (C ω))^2) ≤ 4 * ∑ ω ∈ S, (M ω)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro ω hω
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup' hR (C ω)
  rw [he]
  obtain ⟨h₀,h₁⟩ := hc ω hω v hv
  nlinarith [sq_le_sq₀ h₀ (h₀.trans h₁) |>.mpr h₁]

end ExactGaps

end EnvelopePart

section CollisionsPart

/-!
Collision averages in the differencing argument. The coefficient of the shift
is a unit modulo the relevant period. Products over an empty set are included.
-/
open Finset
namespace ExactGaps

section Single

variable {m : ℕ} [NeZero m] {A : Type*} [NormedRing A] [NormMulClass A]

/-- Absolute correlation, including the shift zero. -/
noncomputable def collisionFactor (a : ℕ) (f : ZMod m → A) (k : ZMod m) : ℝ :=
  (∑ v : ZMod m, ‖f v * f (v + (a : ZMod m) * k)‖) / (m : ℝ)

omit [NormMulClass A] in
theorem collision_nonneg (a : ℕ) (f : ZMod m → A) (k : ZMod m) :
    0 ≤ collisionFactor a f k := by
  unfold collisionFactor
  positivity

/-- The mean correlation over one period is exactly the square of the mean norm. -/
theorem collision_mean {a : ℕ} (ha : a.Coprime m) (f : ZMod m → A) :
    (∑ k, collisionFactor a f k) / (m : ℝ) =
      ((∑ v, ‖f v‖) / (m : ℝ)) ^ 2 := by
  have perm (v : ZMod m) :
      (∑ k : ZMod m, ‖f (v + (a : ZMod m) * k)‖) = ∑ w, ‖f w‖ := by
    let u := ZMod.unitOfCoprime a ha
    let e := u.mulLeft.trans (Equiv.addLeft v)
    have he := e.sum_comp (fun w => ‖f w‖)
    change (∑ k : ZMod m, ‖f (v + (u : ZMod m) * k)‖) = _ at he
    simpa only [u, ZMod.coe_unitOfCoprime] using he
  unfold collisionFactor
  rw [← sum_div, sum_comm]
  simp_rw [norm_mul, ← mul_sum, perm]
  rw [← sum_mul]
  ring

theorem collision_mean_le {a : ℕ} (ha : a.Coprime m) (f : ZMod m → A)
    (hf : (∑ v, ‖f v‖) / (m : ℝ) ≤ 2) :
    (∑ k, collisionFactor a f k) / (m : ℝ) ≤ 4 := by
  rw [collision_mean ha]
  have h : 0 ≤ (∑ v, ‖f v‖) / (m : ℝ) := by positivity
  nlinarith

end Single

/-- Uniform residues modulo the product become independent coordinates. -/
theorem crt_product_mean {ι : Type*} [Fintype ι] (m : ι → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i, m i)]
    (hc : Pairwise (fun i j => (m i).Coprime (m j))) (g : ∀ i, ZMod (m i) → ℝ) :
    (∑ r : ZMod (∏ i, m i), ∏ i, g i (ZMod.prodEquivPi m hc r i)) / (↑(∏ i, m i) : ℝ) =
      ∏ i, ((∑ v, g i v) / (m i : ℝ)) := by
  classical
  rw [prod_div_distrib, Nat.cast_prod, Fintype.prod_sum]
  exact congrArg (fun s : ℝ => s / ∏ i, (m i : ℝ))
    ((ZMod.prodEquivPi m hc).toEquiv.sum_comp (fun r => ∏ i, g i (r i)))

/-- In an interval of radius K each residue occurs at most 2K/Q + 1 times. -/
theorem collision_residue_count {Q : ℕ} [NeZero Q] (K : ℝ) (hQ : (Q : ℝ) ≤ K)
    (r : ZMod Q) :
    (((Icc (-⌊K⌋) ⌊K⌋).filter (fun k : ℤ => (k : ZMod Q) = r)).card : ℝ) * Q ≤
      2*K + Q := by
  let L : ℤ := ⌊K⌋
  let S := (Icc (-L) L).filter (fun k : ℤ => (k : ZMod Q) = r)
  let t := (2*L) / (Q : ℤ)
  have hq : (0 : ℤ) < Q := by exact_mod_cast NeZero.pos Q
  have hL : (Q : ℤ) ≤ L := Int.le_floor.mpr (by exact_mod_cast hQ)
  have ht : 0 ≤ t := Int.ediv_nonneg (by omega) hq.le
  have hs : S.card ≤ (Icc 0 t).card := by
    apply card_le_card_of_injOn (fun k : ℤ => (k+L)/(Q:ℤ))
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hq.le, Int.ediv_le_ediv hq (by omega)⟩
    · intro x hx y hy hxy
      have hr : ((x+L : ℤ) : ZMod Q) = ((y+L : ℤ) : ZMod Q) := by
        rw [Int.cast_add, Int.cast_add, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
      have he := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hr
      change (x+L)/(Q:ℤ) = (y+L)/(Q:ℤ) at hxy
      have hx' := Int.mul_ediv_add_emod (x+L) (Q:ℤ)
      rw [hxy, he, Int.mul_ediv_add_emod] at hx'
      omega
  rw [Int.card_Icc] at hs
  have hs' : (S.card : ℤ) ≤ t + 1 := by omega
  have hm : t * (Q:ℤ) ≤ 2*L := Int.ediv_mul_le (2*L) hq.ne'
  have hz : (S.card : ℤ) * Q ≤ 2*L + Q := by
    linarith [mul_le_mul_of_nonneg_right hs' hq.le]
  have hr : (S.card : ℝ) * Q ≤ 2 * (L:ℝ) + Q := by exact_mod_cast hz
  exact hr.trans (by have h : (L:ℝ) ≤ K := Int.floor_le K; linarith)

/-- Completing the symmetric sum to whole periods costs at most a factor three. -/
theorem collision_complete {Q : ℕ} [NeZero Q] (K : ℝ) (hQ : (Q : ℝ) ≤ K)
    (g : ZMod Q → ℝ) (hg : ∀ v, 0 ≤ g v) :
    (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋, g (k : ZMod Q)) / K ≤ 3 * ((∑ v, g v) / (Q : ℝ)) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hK := hp.trans_le hQ
  let I := Icc (-⌊K⌋) ⌊K⌋
  apply (div_le_iff₀ hK).2
  calc
    _ = ∑ r : ZMod Q, ∑ k ∈ I with ((k : ℤ) : ZMod Q) = r, g ((k : ℤ) : ZMod Q) :=
      (sum_fiberwise I (fun k : ℤ => (k : ZMod Q)) (fun k => g k)).symm
    _ ≤ ∑ r : ZMod Q, (3*K/(Q:ℝ)) * g r := by
      apply sum_le_sum
      intro r _
      let S := I.filter (fun k : ℤ => (k : ZMod Q) = r)
      have hc : (S.card : ℝ) ≤ 3*K/(Q:ℝ) := by
        apply (le_div_iff₀ hp).2
        exact (collision_residue_count K hQ r).trans (by linarith)
      calc
        _ = ∑ _k ∈ S, g r := by
          exact sum_congr rfl fun k hk => congrArg g (mem_filter.mp hk).2
        _ = (S.card : ℝ) * g r := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (hg _)
    _ = _ := by rw [← mul_sum]; ring

/-- The collision estimate for a family of arbitrary pairwise coprime periods. -/
theorem collision_product_bound {ι A : Type*} [Fintype ι] [NormedRing A] [NormMulClass A]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (a : ℕ) (ha : ∀ i, a.Coprime (m i)) (f : ∀ i, ZMod (m i) → A)
    (hf : ∀ i, (∑ v, ‖f i v‖) / (m i : ℝ) ≤ 2)
    (K : ℝ) (hQ : (↑(∏ i, m i) : ℝ) ≤ K) :
    (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋, ∏ i, collisionFactor a (f i) (k : ZMod (m i))) / K ≤
      3 * 4 ^ Fintype.card ι := by
  have hprod : 0 < ∏ i, m i := prod_pos (fun i _ => NeZero.pos (m i))
  let : NeZero (∏ i, m i) := ⟨hprod.ne'⟩
  let g := fun i => collisionFactor a (f i)
  let H := fun r : ZMod (∏ i, m i) => ∏ i, g i (ZMod.prodEquivPi m hc r i)
  have hH (r : ZMod (∏ i, m i)) : 0 ≤ H r :=
    prod_nonneg fun _ _ => collision_nonneg _ _ _
  have he (k : ℤ) : H (k : ZMod (∏ i, m i)) = ∏ i, collisionFactor a (f i) (k : ZMod (m i)) := by
    simp only [H, map_intCast, Pi.intCast_apply, g]
  calc
    _ = (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋, H (k : ZMod (∏ i, m i))) / K := by simp_rw [he]
    _ ≤ 3 * ((∑ r, H r) / (↑(∏ i, m i) : ℝ)) := collision_complete K hQ H hH
    _ = 3 * ∏ i, ((∑ v, g i v) / (m i : ℝ)) := by rw [← crt_product_mean m hc g]
    _ ≤ 3 * ∏ _i : ι, (4:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply prod_le_prod₀
      · exact fun i _ => div_nonneg (sum_nonneg (fun _ _ => collision_nonneg _ _ _)) (by positivity)
      · exact fun i _ => collision_mean_le (ha i) (f i) (hf i)
    _ = _ := by simp

/-- The interval bound for the set E of repeated prime choices, with a = MB. -/
theorem collision_prime_bound {ι A : Type*} [NormedRing A] [NormMulClass A]
    (E : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, (q i).Prime) (hsep : Function.Injective q)
    (a : ℕ) (ha : ∀ i, a.Coprime (q i)) (f : ∀ i, ZMod (q i ^ 2) → A)
    (hf : ∀ i, (∑ v, ‖f i v‖) / (↑(q i ^ 2 : ℕ) : ℝ) ≤ 2)
    (K : ℝ) (hQ : (↑(∏ i ∈ E, q i ^ 2) : ℝ) ≤ K) :
    (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋, ∏ i ∈ E, collisionFactor a (f i) (k : ZMod (q i ^ 2))) / K ≤
      4 * 4 ^ E.card := by
  let m : E → ℕ := fun i => q i ^ 2
  have hc : Pairwise (fun i j => (m i).Coprime (m j)) := by
    intro i j hij
    exact ((Nat.coprime_primes (hq i) (hq j)).mpr
      (fun h => hij (Subtype.ext (hsep h)))).pow 2 2
  let : ∀ i, NeZero (m i) := fun i => by unfold m; infer_instance
  have hm : (↑(∏ i, m i) : ℝ) ≤ K := by
    have he : (∏ i, m i) = ∏ i ∈ E, q i ^ 2 := prod_coe_sort E (fun i => q i ^ 2)
    rwa [he]
  have h := collision_product_bound m hc a (fun i => (ha i).pow_right 2)
    (fun i => f i) (fun i => hf i) K hm
  have he (k : ℤ) :
      (∏ i : E, collisionFactor a (f i) (k : ZMod (q i ^ 2))) =
        ∏ i ∈ E, collisionFactor a (f i) (k : ZMod (q i ^ 2)) :=
    prod_coe_sort E (fun i => collisionFactor a (f i) (k : ZMod (q i ^ 2)))
  apply le_trans _ (show (3:ℝ) * 4 ^ E.card ≤ 4 * 4 ^ E.card from
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  simpa only [m, he, Fintype.card_coe] using h

end ExactGaps

end CollisionsPart

section DifferencingPart

/-!
A finite form of differencing on one arithmetic progression.
The normalization uses the ambient length Y even after the overlap is taken.
The scalar field can be either ℝ or ℂ.
-/
open Finset
open scoped ComplexConjugate
namespace ExactGaps

variable {𝕂 : Type*} [RCLike 𝕂]

private theorem diff_square_expansion {α : Type*} (T : Finset α) (P : α → 𝕂) :
    ‖∑ n ∈ T, P n‖ ^ 2 =
      ∑ n ∈ T, ∑ m ∈ T, RCLike.re (P n * conj (P m)) := by
  calc
    _ = RCLike.re ((∑ n ∈ T, P n) * conj (∑ n ∈ T, P n)) := by
      rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    _ = _ := by
      simp only [map_sum, sum_mul, mul_sum]
      exact sum_comm

/-- Cauchy--Schwarz over fibers. Only the first factor must be constant
on each fiber, and no pointwise bound on the second factor is needed. -/
theorem differencing_weighted_fibers {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β)
    (G P : α → 𝕂) (w : β → ℝ) (hr : ∀ n ∈ S, r n ∈ T)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hb : ∀ n ∈ S, ‖G n‖ ≤ w (r n))
    {C : ℝ} (hC : (∑ j ∈ T, w j ^ 2) ≤ C)
    (hc : ∀ n ∈ S, ∀ m ∈ S, r m = r n → G m = G n) :
    ‖∑ n ∈ S, G n * P n‖ ^ 2 ≤
      C * ∑ n ∈ S, ∑ m ∈ S with r m = r n, RCLike.re (P n * conj (P m)) := by
  let F := fun j => S.filter (fun n => r n = j)
  have hlocal (j : β) : ‖∑ n ∈ F j, G n * P n‖ ≤ w j * ‖∑ n ∈ F j, P n‖ := by
    by_cases h : (F j).Nonempty
    · obtain ⟨n, hn⟩ := h
      obtain ⟨hnS, hn'⟩ := mem_filter.mp hn
      have he : (∑ m ∈ F j, G m * P m) = G n * (∑ m ∈ F j, P m) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨hmS, hm'⟩ := mem_filter.mp hm
        rw [hc n hnS m hmS (hm'.trans hn'.symm)]
      rw [he, norm_mul]
      exact mul_le_mul_of_nonneg_right (hn' ▸ hb n hnS) (norm_nonneg _)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have he : (∑ j ∈ T, ‖∑ n ∈ F j, P n‖ ^ 2) =
      ∑ n ∈ S, ∑ m ∈ S with r m = r n, RCLike.re (P n * conj (P m)) := by
    rw [← sum_fiberwise_of_maps_to hr (fun n => ∑ m ∈ S with r m = r n,
      RCLike.re (P n * conj (P m)))]
    refine sum_congr rfl fun j _ => ?_
    rw [diff_square_expansion]
    refine sum_congr rfl fun n hn => ?_
    rw [(mem_filter.mp hn).2]
  calc
    _ = ‖∑ j ∈ T, ∑ n ∈ F j, G n * P n‖ ^ 2 := by
        unfold F
        rw [sum_fiberwise_of_maps_to hr]
    _ ≤ (∑ j ∈ T, w j * ‖∑ n ∈ F j, P n‖) ^ 2 := by
        apply (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun j hj =>
          mul_nonneg (hw j hj) (norm_nonneg _))).mpr
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hlocal j)
    _ ≤ (∑ j ∈ T, w j ^ 2) * ∑ j ∈ T, ‖∑ n ∈ F j, P n‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq T w (fun j => ‖∑ n ∈ F j, P n‖)
    _ ≤ C * ∑ j ∈ T, ‖∑ n ∈ F j, P n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [he]

/-- The special case of a factor bounded by one. -/
theorem differencing_fibers {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (r : α → β)
    (G P : α → 𝕂) (hr : ∀ n ∈ S, r n ∈ T) (hb : ∀ n ∈ S, ‖G n‖ ≤ 1)
    (hc : ∀ n ∈ S, ∀ m ∈ S, r m = r n → G m = G n) :
    ‖∑ n ∈ S, G n * P n‖ ^ 2 ≤
      (T.card : ℝ) * ∑ n ∈ S, ∑ m ∈ S with r m = r n, RCLike.re (P n * conj (P m)) := by
  simpa using differencing_weighted_fibers S T r G P (fun _ => 1) hr
    (fun _ _ => zero_le_one) hb (C := (T.card:ℝ)) (by simp) hc

/-- The exact change of variables from ordered pairs in one residue class
to signed shifts. The filter includes both members of each pair. -/
theorem differencing_reindex (S : Finset ℤ) (L : ℤ) (Y : ℝ)
    (hL : 0 < L) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(y:ℝ) - x| ≤ Y) (f : ℤ → ℤ → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S with L ∣ y-x, f x y) =
      ∑ k ∈ Icc (-⌊Y / L⌋) ⌊Y / L⌋,
        ∑ x ∈ S with x + L*k ∈ S, f x (x + L*k) := by
  let T := Icc (-⌊Y / L⌋) ⌊Y / L⌋
  have hwindow (x : ℤ) (hx : x ∈ S) (k : ℤ) (hk : x + L*k ∈ S) : k ∈ T := by
    have h := hdiam x hx (x+L*k) hk
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    rw [Int.cast_add, Int.cast_mul, add_sub_cancel_left, abs_mul, abs_of_pos hL'] at h
    unfold T
    rw [mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs, le_div_iff₀ hL', mul_comm]
    exact h
  have he (x : ℤ) (hx : x ∈ S) :
      (∑ k ∈ T with x + L*k ∈ S, f x (x + L*k)) =
        ∑ y ∈ S with L ∣ y-x, f x y := by
    apply sum_bij (fun k _ => x + L*k)
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).2, by simp⟩
    · intro k _ k' _ h
      exact mul_left_cancel₀ hL.ne' (add_left_cancel h)
    · intro y hy
      obtain ⟨hyS,k,hk⟩ := mem_filter.mp hy
      have hyk : x + L*k = y := by rw [← hk]; ring
      have hmem : x + L*k ∈ S := hyk.symm ▸ hyS
      exact ⟨k,mem_filter.mpr ⟨hwindow x hx k hmem,hmem⟩,hyk⟩
    · intros; rfl
  calc
    _ = ∑ x ∈ S, ∑ k ∈ T with x + L*k ∈ S, f x (x + L*k) :=
      sum_congr rfl fun x hx => (he x hx).symm
    _ = _ := by
      simp only [sum_filter]
      exact sum_comm

/-- Given n ≡ a (mod M), the fibers of (n-a)/M modulo B are exactly
the progressions with spacing M B. -/
theorem differencing_residue {M B : ℕ} {a x y : ℤ} (hM : 0 < M)
    (hx : x ≡ a [ZMOD (M:ℤ)]) (hy : y ≡ a [ZMOD (M:ℤ)]) :
    ((y-a)/(M:ℤ)) % (B:ℤ) = ((x-a)/(M:ℤ)) % (B:ℤ) ↔ (M:ℤ)*B ∣ y-x := by
  have he : y-x = (M:ℤ) * ((y-a)/(M:ℤ) - (x-a)/(M:ℤ)) := by
    rw [mul_sub, Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp hy.symm),
      Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp hx.symm)]
    ring
  rw [eq_comm]
  change ((x-a)/(M:ℤ) ≡ (y-a)/(M:ℤ) [ZMOD (B:ℤ)]) ↔ _
  rw [Int.modEq_iff_dvd, he, mul_dvd_mul_iff_left (by positivity : (M:ℤ) ≠ 0)]

/-- The normalized differencing inequality on an arbitrary finite part of a
progression. Its diameter may be smaller than Y. -/
theorem differencing_weighted {M B : ℕ} {a : ℤ} {Y : ℝ} (S : Finset ℤ) (G P : ℤ → 𝕂)
    (hM : 0 < M) (hB : 0 < B) (hY : 0 < Y)
    (hprog : ∀ x ∈ S, x ≡ a [ZMOD (M:ℤ)])
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(y:ℝ) - x| ≤ Y)
    (hG : Function.Periodic G (B:ℤ)) (w : ℤ → ℝ) {H : ℝ}
    (hw : ∀ j ∈ Ico (0:ℤ) (B:ℤ), 0 ≤ w j)
    (hw₂ : (∑ j ∈ Ico (0:ℤ) (B:ℤ), w j ^ 2) ≤ B * H)
    (hbound : ∀ x ∈ S, ‖G x‖ ≤ w (((x-a)/(M:ℤ)) % (B:ℤ))) :
    ((M:ℝ)/Y * ‖∑ x ∈ S, G x * P x‖)^2 ≤
      H * (∑ k ∈ Icc (-⌊Y / ((M:ℝ)*B)⌋) ⌊Y / ((M:ℝ)*B)⌋,
          (M:ℝ)/Y * ∑ x ∈ S with x + (M:ℤ)*B*k ∈ S,
            RCLike.re (P x * conj (P (x + (M:ℤ)*B*k)))) / (Y / ((M:ℝ)*B)) := by
  let r := fun x : ℤ => ((x-a)/(M:ℤ)) % (B:ℤ)
  let T := Ico (0:ℤ) (B:ℤ)
  have hr (x : ℤ) (_ : x ∈ S) : r x ∈ T := mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have hf (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) :
      r y = r x ↔ (M:ℤ)*B ∣ y-x :=
    differencing_residue hM (hprog x hx) (hprog y hy)
  have hconst (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) (he : r y = r x) : G y = G x := by
    obtain ⟨k,hk⟩ := (hf x hx y hy).mp he
    have hyk : y = x + (k*(M:ℤ)) * (B:ℤ) := by
      linear_combination hk
    rw [hyk]
    simpa using (hG.int_mul (k * (M:ℤ))) x
  have hcs := differencing_weighted_fibers S T r G P w hr hw hbound hw₂ hconst
  have he : (∑ x ∈ S, ∑ y ∈ S with r y = r x, RCLike.re (P x * conj (P y))) =
      ∑ x ∈ S, ∑ y ∈ S with (M:ℤ)*B ∣ y-x, RCLike.re (P x * conj (P y)) := by
    apply sum_congr rfl
    intro x hx
    rw [filter_congr (hf x hx)]
  rw [he, differencing_reindex S ((M:ℤ)*B) Y (by positivity) hdiam] at hcs
  push_cast at hcs
  rw [mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg ((M:ℝ)/Y))).trans ?_
  apply le_of_eq
  field_simp

/-- Bounded version of the differencing inequality. -/
theorem differencing {M B : ℕ} {a : ℤ} {Y : ℝ} (S : Finset ℤ) (G P : ℤ → 𝕂)
    (hM : 0 < M) (hB : 0 < B) (hY : 0 < Y)
    (hprog : ∀ x ∈ S, x ≡ a [ZMOD (M:ℤ)])
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(y:ℝ) - x| ≤ Y)
    (hG : Function.Periodic G (B:ℤ)) (hbound : ∀ x ∈ S, ‖G x‖ ≤ 1) :
    ((M:ℝ)/Y * ‖∑ x ∈ S, G x * P x‖)^2 ≤
      (∑ k ∈ Icc (-⌊Y / ((M:ℝ)*B)⌋) ⌊Y / ((M:ℝ)*B)⌋,
          (M:ℝ)/Y * ∑ x ∈ S with x + (M:ℤ)*B*k ∈ S,
            RCLike.re (P x * conj (P (x + (M:ℤ)*B*k)))) / (Y / ((M:ℝ)*B)) := by
  simpa using differencing_weighted (a := a) S G P hM hB hY hprog hdiam hG
    (fun _ => 1) (H := 1) (fun _ _ => zero_le_one) (by simp [Int.card_Ico]) hbound

/-- Average on one progression, normalized by the length scale fixed at the start. -/
noncomputable def diffAverage (Y : ℝ) (M : ℕ) (a : ℤ) (I : Finset ℤ)
    (f : ℤ → 𝕂) : 𝕂 :=
  ((M:ℝ)/Y) • ∑ x ∈ I with x ≡ a [ZMOD (M:ℤ)], f x

/-- The finite set corresponding to I ∩ (I - h). -/
def diffOverlap (I : Finset ℤ) (h : ℤ) : Finset ℤ := I.filter (fun x => x+h ∈ I)

theorem diffOverlap_Icc (l u h : ℤ) :
    diffOverlap (Icc l u) h = Icc (max l (l-h)) (min u (u-h)) := by
  ext x
  simp only [diffOverlap, mem_filter, mem_Icc, max_le_iff, le_min_iff]
  omega

/-- Weighted differencing with the same scale in every overlap. The real part is
taken only on the right, so the theorem applies to complex functions. -/
theorem differencing_progression_weighted {M B : ℕ} (a : ℤ) {Y : ℝ} (I : Finset ℤ)
    (G P : ℤ → 𝕂) (hM : 0 < M) (hB : 0 < B) (hY : 0 < Y)
    (hdiam : ∀ x ∈ I, ∀ y ∈ I, |(y:ℝ) - x| ≤ Y)
    (hG : Function.Periodic G (B:ℤ)) (w : ℤ → ℝ) {H : ℝ}
    (hw : ∀ j ∈ Ico (0:ℤ) (B:ℤ), 0 ≤ w j)
    (hw₂ : (∑ j ∈ Ico (0:ℤ) (B:ℤ), w j ^ 2) ≤ B * H)
    (hbound : ∀ x ∈ I, x ≡ a [ZMOD (M:ℤ)] → ‖G x‖ ≤ w (((x-a)/(M:ℤ)) % (B:ℤ))) :
    ‖diffAverage Y M a I (fun x => G x * P x)‖^2 ≤
      H * (∑ k ∈ Icc (-⌊Y / ((M:ℝ)*B)⌋) ⌊Y / ((M:ℝ)*B)⌋,
        RCLike.re (diffAverage Y M a (diffOverlap I ((M:ℤ)*B*k))
          (fun x => P x * conj (P (x + (M:ℤ)*B*k))))) / (Y / ((M:ℝ)*B)) := by
  let S := I.filter fun x => x ≡ a [ZMOD (M:ℤ)]
  have hs (x : ℤ) (hx : x ∈ S) := mem_filter.mp hx
  have hset (k : ℤ) :
      (S.filter fun x => x + (M:ℤ)*B*k ∈ S) =
      ((diffOverlap I ((M:ℤ)*B*k)).filter fun x => x ≡ a [ZMOD (M:ℤ)]) := by
    ext x
    simp only [S, diffOverlap, mem_filter]
    constructor
    · rintro ⟨⟨hi,ha⟩,hx,_⟩
      exact ⟨⟨hi,hx⟩,ha⟩
    · rintro ⟨⟨hi,hx⟩,ha⟩
      have ht : (M:ℤ)*B*k ≡ 0 [ZMOD (M:ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr ⟨(B:ℤ)*k, mul_assoc _ _ _⟩
      exact ⟨⟨hi,ha⟩,hx,by simpa only [add_zero] using ha.add ht⟩
  have hd := differencing_weighted S G P hM hB hY (fun x hx => (hs x hx).2)
    (fun x hx y hy => hdiam x (hs x hx).1 y (hs y hy).1) hG
    w hw hw₂ (fun x hx => hbound x (hs x hx).1 (hs x hx).2)
  simp only [hset] at hd
  simp only [diffAverage, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (M:ℝ)/Y), RCLike.smul_re, map_sum]
  exact hd

/-- The bounded special case, with the same scale in every overlap. The real part is
taken only on the right, so the theorem applies to complex functions. -/
theorem differencing_progression {M B : ℕ} (a : ℤ) {Y : ℝ} (I : Finset ℤ)
    (G P : ℤ → 𝕂) (hM : 0 < M) (hB : 0 < B) (hY : 0 < Y)
    (hdiam : ∀ x ∈ I, ∀ y ∈ I, |(y:ℝ) - x| ≤ Y)
    (hG : Function.Periodic G (B:ℤ)) (hbound : ∀ x ∈ I, ‖G x‖ ≤ 1) :
    ‖diffAverage Y M a I (fun x => G x * P x)‖^2 ≤
      (∑ k ∈ Icc (-⌊Y / ((M:ℝ)*B)⌋) ⌊Y / ((M:ℝ)*B)⌋,
        RCLike.re (diffAverage Y M a (diffOverlap I ((M:ℤ)*B*k))
          (fun x => P x * conj (P (x + (M:ℤ)*B*k))))) / (Y / ((M:ℝ)*B)) := by
  simpa using differencing_progression_weighted a I G P hM hB hY hdiam hG
    (fun _ => 1) (H := 1) (fun _ _ => zero_le_one) (by simp [Int.card_Ico])
    (fun x hx _ => hbound x hx)

/-- The integer-interval specialization, with exact closed endpoints. -/
theorem differencing_Icc {M B : ℕ} (a l u : ℤ) {Y : ℝ} (G P : ℤ → 𝕂)
    (hM : 0 < M) (hB : 0 < B) (hY : 0 < Y) (hlen : (u:ℝ)-l ≤ Y)
    (hG : Function.Periodic G (B:ℤ)) (hbound : ∀ x ∈ Icc l u, ‖G x‖ ≤ 1) :
    ‖diffAverage Y M a (Icc l u) (fun x => G x * P x)‖^2 ≤
      (∑ k ∈ Icc (-⌊Y / ((M:ℝ)*B)⌋) ⌊Y / ((M:ℝ)*B)⌋,
        RCLike.re (diffAverage Y M a
          (Icc (max l (l-(M:ℤ)*B*k)) (min u (u-(M:ℤ)*B*k)))
          (fun x => P x * conj (P (x + (M:ℤ)*B*k))))) / (Y / ((M:ℝ)*B)) := by
  have hdiam (x : ℤ) (hx : x ∈ Icc l u) (y : ℤ) (hy : y ∈ Icc l u) :
      |(y:ℝ) - x| ≤ Y := by
    obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx
    obtain ⟨hyl,hyu⟩ := mem_Icc.mp hy
    have hx' : (l:ℝ) ≤ x ∧ (x:ℝ) ≤ u :=
      ⟨Int.cast_le.mpr hxl, Int.cast_le.mpr hxu⟩
    have hy' : (l:ℝ) ≤ y ∧ (y:ℝ) ≤ u :=
      ⟨Int.cast_le.mpr hyl, Int.cast_le.mpr hyu⟩
    rw [abs_le]
    constructor <;> linarith
  simpa only [diffOverlap_Icc] using
    differencing_progression a (Icc l u) G P hM hB hY hdiam hG hbound

/-- The affine parameter visits every class exactly once because M is invertible modulo B. -/
theorem diff_affine_sum {B M : ℕ} [NeZero B] (hc : M.Coprime B) (a : ℤ)
    (f : ZMod B → ℝ) :
    (∑ j ∈ Ico (0:ℤ) (B:ℤ), f ((a:ZMod B) + M * (j:ZMod B))) = ∑ y, f y := by
  let T := Ico (0:ℤ) (B:ℤ)
  let σ := fun j : ℤ => (a:ZMod B) + M * (j:ZMod B)
  have hinj : Set.InjOn σ ↑T := by
    intro x hx y hy he
    have hxy : (x:ZMod B) = (y:ZMod B) :=
      ((ZMod.isUnit_iff_coprime M B).mpr hc).mul_right_inj.mp (add_left_cancel he)
    obtain ⟨xl,xu⟩ := mem_Ico.mp hx
    obtain ⟨yl,yu⟩ := mem_Ico.mp hy
    have ht := (ZMod.intCast_eq_intCast_iff x y B).mp hxy
    unfold Int.ModEq at ht
    rwa [Int.emod_eq_of_lt xl xu, Int.emod_eq_of_lt yl yu] at ht
  have him : T.image σ = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_image_of_injOn hinj, card_univ, ZMod.card]
      simp [T, Int.card_Ico])
  calc
    _ = ∑ y ∈ T.image σ, f y := (sum_image hinj).symm
    _ = _ := by rw [him]

/-- The full second moment of the removed factor suffices, even when its
pointwise norm can be much larger. This is the differencing step in (13). -/
theorem differencing_moment {M B : ℕ} [NeZero B] (a : ℤ) {N H : ℝ} (I : Finset ℤ)
    (g : ZMod B → 𝕂) (P : ℤ → 𝕂) (hM : 0 < M) (hc : M.Coprime B) (hN : 0 < N)
    (hdiam : ∀ x ∈ I, ∀ y ∈ I, |(y:ℝ) - x| ≤ N)
    (hsecond : (∑ r : ZMod B, ‖g r‖^2) / (B:ℝ) ≤ H) :
    ‖diffAverage N M a I (fun x => g (x:ZMod B) * P x)‖^2 ≤
      H * (∑ k ∈ Icc (-⌊N / ((M:ℝ)*B)⌋) ⌊N / ((M:ℝ)*B)⌋,
        RCLike.re (diffAverage N M a (diffOverlap I ((M:ℤ)*B*k))
          (fun x => P x * conj (P (x + (M:ℤ)*B*k))))) / (N / ((M:ℝ)*B)) := by
  have hB : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hp : Function.Periodic (fun x : ℤ => g (x:ZMod B)) (B:ℤ) := by
    intro x
    simp
  let w := fun j : ℤ => ‖g ((a:ZMod B) + M * (j:ZMod B))‖
  have hs : (∑ j ∈ Ico (0:ℤ) (B:ℤ), w j ^ 2) ≤ B * H := by
    unfold w
    rw [diff_affine_sum hc a (fun r => ‖g r‖ ^ 2), mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<B)).mp hsecond
  refine differencing_progression_weighted a I (fun x => g (x:ZMod B)) P
    hM hB hN hdiam hp w (fun _ _ => norm_nonneg _) hs ?_
  intro x _ hx
  let y : ℤ := (x-a)/(M:ℤ)
  have hy : a + (M:ℤ)*y = x := by
    unfold y
    rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp hx.symm)]
    ring
  have hy' : ((y % (B:ℤ) : ℤ) : ZMod B) = (y:ZMod B) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.emod_emod _ _)
  have hp' := congrArg (fun z : ℤ => (z:ZMod B)) hy
  simp only [Int.cast_add,Int.cast_mul, Int.cast_natCast] at hp'
  change ‖g (x:ZMod B)‖ ≤ ‖g ((a:ZMod B) + M * ((y % (B:ℤ) : ℤ) : ZMod B))‖
  rw [hy', hp']

/-- A subset of at most L J² classes modulo q has at most q times as many
lifts modulo q². The support need not be an interval. -/
theorem diff_slot_moment {q : ℕ} [NeZero q] {L U J : ℝ} (hU : 0 ≤ U)
    (hq : L * U ≤ q) (D : Finset (ZMod q)) (hD : (D.card:ℝ) ≤ L * J^2)
    (g : ZMod (q^2) → 𝕂) (hb : ∀ x, ‖g x‖ ≤ U)
    (hs : ∀ x, g x ≠ 0 → (x.val:ZMod q) ∈ D) :
    (∑ x, ‖g x‖^2) / (↑(q^2 : ℕ) : ℝ) ≤ J^2 * U := by
  classical
  have hq₀ : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let T := univ.filter (fun x => g x ≠ 0)
  have hn : T.card ≤ D.card * q := by
    have hcard : (D ×ˢ range q).card = D.card * q := by rw [card_product,card_range]
    rw [← hcard]
    apply card_le_card_of_injOn (fun x : ZMod (q^2) => ((x.val:ZMod q), x.val/q))
    · intro x hx
      refine mem_product.mpr ⟨hs x (mem_filter.mp hx).2, mem_range.mpr ?_⟩
      exact (Nat.div_lt_iff_lt_mul hq₀).mpr (by simpa [sq] using x.val_lt)
    · intro x _ y _ he
      have h₁ := congrArg ZMod.val (congrArg Prod.fst he)
      have h₂ : x.val / q = y.val / q := congrArg Prod.snd he
      simp only [ZMod.val_natCast] at h₁
      apply ZMod.val_injective
      rw [← Nat.mod_add_div x.val q, ← Nat.mod_add_div y.val q, h₁, h₂]
  have he : (∑ x, ‖g x‖ ^ 2) = ∑ x ∈ T, ‖g x‖ ^ 2 := by
    refine (sum_subset (subset_univ T) ?_).symm
    intro x hx h
    have hz : g x = 0 := by simpa [T] using h
    simp [hz]
  rw [he,div_le_iff₀ (by positivity : (0:ℝ) < ↑(q^2:ℕ))]
  calc
    _ ≤ ∑ _x ∈ T, U ^ 2 :=
      sum_le_sum fun x _ => (sq_le_sq₀ (norm_nonneg _) hU).mpr (hb x)
    _ = (T.card:ℝ) * U^2 := by simp
    _ ≤ ((D.card:ℝ) * q) * U^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)
    _ ≤ (L*J^2 * q) * U^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by positivity)) (sq_nonneg _)
    _ = (L * U) * (J^2 * U * q) := by ring
    _ ≤ (q:ℝ) * (J^2 * U * q) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by push_cast; ring

/-- Complete the last block by CRT, retaining its local support saving.
There is no assumption of a pointwise bound by one. -/
theorem diff_block_moment {ι : Type*} [Fintype ι] {b : ℕ}
    {L U J : ℝ} (hU : 0 ≤ U) (hJU : 1 ≤ J^2 * U) (hb : Fintype.card ι ≤ b)
    (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, (q i)^2)]
    (hc : Pairwise fun i j => ((q i)^2).Coprime ((q j)^2))
    (hq : ∀ i, L * U ≤ q i)
    (D : (i : ι) → Finset (ZMod (q i))) (hD : ∀ i, ((D i).card:ℝ) ≤ L * J^2)
    (g : (i : ι) → ZMod ((q i)^2) → 𝕂)
    (hbound : ∀ i x, ‖g i x‖ ≤ U)
    (hs : ∀ i x, g i x ≠ 0 → (x.val:ZMod (q i)) ∈ D i) :
    (∑ r : ZMod (∏ i, (q i)^2),
      ‖∏ i, g i ((ZMod.prodEquivPi (fun i => (q i)^2) hc) r i)‖^2) /
        (↑(∏ i, (q i)^2) : ℝ) ≤ (J^2 * U)^b := by
  simp only [norm_prod, ← prod_pow]
  rw [crt_product_mean (fun i => (q i)^2) hc (fun i x => ‖g i x‖^2)]
  refine le_trans (prod_le_prod₀ (g := fun _ => J^2 * U)
    (fun _ _ => by positivity) (fun i _ =>
      diff_slot_moment hU (hq i) (D i) (hD i) (g i) (hbound i) (hs i))) ?_
  rw [prod_const, card_univ]
  exact pow_le_pow_right₀ hJU hb

/-- Formula (13) for an arbitrary last block with B = ∏ qᵢ².
The complete second moment gives the coefficient (J² U)^b.
The shifts include k = 0 and both signs up to the exact cutoff. -/
theorem differencing_block {ι : Type*} [Fintype ι] {b M : ℕ}
    {N L U J : ℝ} (hU : 0 ≤ U) (hJU : 1 ≤ J^2 * U) (hb : Fintype.card ι ≤ b)
    (q : ι → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, (q i)^2)]
    (hc : Pairwise fun i j => ((q i)^2).Coprime ((q j)^2))
    (hq : ∀ i, L * U ≤ q i)
    (D : (i : ι) → Finset (ZMod (q i))) (hD : ∀ i, ((D i).card:ℝ) ≤ L * J^2)
    (g : (i : ι) → ZMod ((q i)^2) → 𝕂)
    (hbound : ∀ i x, ‖g i x‖ ≤ U)
    (hs : ∀ i x, g i x ≠ 0 → (x.val:ZMod (q i)) ∈ D i)
    (a : ℤ) (I : Finset ℤ) (P : ℤ → 𝕂) (hM : 0 < M)
    (hcop : M.Coprime (∏ i, (q i)^2)) (hN : 0 < N)
    (hdiam : ∀ x ∈ I, ∀ y ∈ I, |(y:ℝ)-x| ≤ N) :
    let B := ∏ i, (q i)^2
    let K := N / ((M:ℝ)*B)
    ‖diffAverage N M a I (fun x => (∏ i, g i (x:ZMod ((q i)^2))) * P x)‖^2 ≤
      (J^2 * U)^b * (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋,
        RCLike.re (diffAverage N M a (diffOverlap I ((M:ℤ)*B*k))
          (fun x => P x * conj (P (x + (M:ℤ)*B*k))))) / K := by
  have ht := diff_block_moment hU hJU hb q hc hq D hD g hbound hs
  have hd := differencing_moment a I (fun r => ∏ i, g i
      ((ZMod.prodEquivPi (fun i => (q i)^2) hc) r i)) P hM hcop hN hdiam ht
  simpa only [map_intCast, Pi.intCast_apply] using hd

end ExactGaps

end DifferencingPart

section ForkCollisionPart

/-!
In the branching argument the absolute correlation of the repeated centers
may depend on the tail sample. The pointwise estimate below uses only the
largest normalized tail sum in a residue class. There is no factor Q.
-/
open Finset
namespace ExactGaps

/-- Arbitrary mean norm allowance for the coincident centers. -/
theorem fork_collision_mean {ι A : Type*} [Fintype ι] [NormedRing A] [NormMulClass A]
    (m : ι → ℕ) [∀ i, NeZero (m i)] [NeZero (∏ i, m i)]
    (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (a : ℕ) (ha : ∀ i, a.Coprime (m i)) (f : ∀ i, ZMod (m i) → A)
    (H : ℝ) (hf : ∀ i, (∑ v, ‖f i v‖) / (m i : ℝ) ≤ H) :
    (∑ r : ZMod (∏ i, m i), ∏ i, collisionFactor a (f i) (ZMod.prodEquivPi m hc r i)) /
      (↑(∏ i, m i) : ℝ) ≤ (H ^ 2) ^ Fintype.card ι := by
  rw [crt_product_mean m hc (fun i => collisionFactor a (f i))]
  calc
    _ ≤ ∏ _i : ι, H ^ 2 := by
      apply prod_le_prod₀
      · exact fun i _ => div_nonneg (sum_nonneg (fun _ _ => collision_nonneg _ _ _)) (by positivity)
      · intro i _
        rw [collision_mean (ha i)]
        exact pow_le_pow_left₀ (by positivity) (hf i) 2
    _ = _ := by simp

/-- A weighted periodic sum is at most the mean over one period times the
largest class cost. The factors Q and 1/Q cancel before summing over classes. -/
theorem weighted_residue_bound {Q : ℕ} [NeZero Q] (S : Finset ℤ) (K : ℝ) (hK : 0 < K)
    (c : ZMod Q → ℝ) (hc : ∀ v, 0 ≤ c v)
    (C : ℤ → ℝ) (Cstar : ℝ)
    (hstar : ∀ v : ZMod Q,
      (Q : ℝ) / K * (∑ k ∈ S with ((k : ℤ) : ZMod Q) = v, C k) ≤ Cstar) :
    (∑ k ∈ S, c (k : ZMod Q) * C k) / K ≤ ((∑ v, c v) / (Q : ℝ)) * Cstar := by
  have hq : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  rw [← sum_fiberwise S (fun k : ℤ => (k : ZMod Q)) (fun k => c k * C k),
    sum_div, sum_div, sum_mul]
  apply sum_le_sum
  intro v _
  let F := S.filter (fun k : ℤ => (k : ZMod Q) = v)
  have he : (∑ k ∈ F, c (k : ZMod Q) * C k) = c v * ∑ k ∈ F, C k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [(mem_filter.mp hk).2]
  calc
    _ = c v / (Q : ℝ) * ((Q : ℝ) / K * ∑ k ∈ F, C k) := by
      rw [he]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hstar v) (div_nonneg (hc v) hq.le)

/-- Section 4.1. Index by the set of coincidences,
take m i = pᵢ² and a = MB. The bound holds for every fixed tail sample. -/
theorem fork_collision_cost {ι A : Type*} [Fintype ι] [NormedRing A] [NormMulClass A]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => (m i).Coprime (m j)))
    (a : ℕ) (ha : ∀ i, a.Coprime (m i)) (f : ∀ i, ZMod (m i) → A)
    (J : ℝ) (hf : ∀ i, (∑ v, ‖f i v‖) / (m i : ℝ) ≤ 2*J^2)
    (K : ℝ) (hK : 0 < K) (C : ℤ → ℝ) (hC : ∀ k, 0 ≤ C k) (Cstar : ℝ)
    (hstar : ∀ v : ZMod (∏ i, m i),
      (↑(∏ i, m i) : ℝ) / K *
        (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋ with ((k : ℤ) : ZMod (∏ i, m i)) = v, C k) ≤ Cstar) :
    (∑ k ∈ Icc (-⌊K⌋) ⌊K⌋, (∏ i, collisionFactor a (f i) (k : ZMod (m i))) * C k) / K ≤
      (4 * J^4) ^ Fintype.card ι * Cstar := by
  have hprod : 0 < ∏ i, m i := prod_pos (fun i _ => NeZero.pos (m i))
  let : NeZero (∏ i, m i) := ⟨hprod.ne'⟩
  let c := fun r : ZMod (∏ i, m i) => ∏ i, collisionFactor a (f i) (ZMod.prodEquivPi m hc r i)
  have hnonneg (r : ZMod (∏ i, m i)) : 0 ≤ c r := prod_nonneg fun _ _ => collision_nonneg _ _ _
  have hs : 0 ≤ Cstar := le_trans
    (mul_nonneg (by positivity) (sum_nonneg fun k _ => hC k)) (hstar 0)
  have he (k : ℤ) : c (k : ZMod (∏ i, m i)) = ∏ i, collisionFactor a (f i) (k : ZMod (m i)) := by
    simp only [c, map_intCast, Pi.intCast_apply]
  have hm : (∑ r, c r) / (↑(∏ i, m i) : ℝ) ≤ (4*J^4)^Fintype.card ι := by
    have h := fork_collision_mean m hc a ha f (2*J^2) hf
    rw [show (2*J^2)^2 = 4*J^4 by ring] at h
    exact h
  have h := weighted_residue_bound (Icc (-⌊K⌋) ⌊K⌋) K hK c hnonneg C Cstar hstar
  simp_rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right hm hs)

end ExactGaps

end ForkCollisionPart

section CollisionLawPart

/-! The exact law of the set of coincidences for the two independent samples. -/
open Finset
namespace ExactGaps

section Sampling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- The set of slots in which two samples coincide. -/
def collisions (u v : ι → α) : Finset ι := univ.filter (fun i => v i = u i)

/-- In each remaining slot the first choice is deleted. -/
def collisionSlice (P : ι → Finset α) (u : ι → α) (E : Finset ι) (i : ι) : Finset α :=
  if i ∈ E then {u i} else (P i).erase (u i)

theorem collision_fiber {P : ι → Finset α} {u : ι → α} (hu : u ∈ Fintype.piFinset P)
    (E : Finset ι) :
    (Fintype.piFinset P).filter (fun v => collisions u v = E) =
      Fintype.piFinset (collisionSlice P u E) := by
  ext v
  rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hv,rfl⟩ i
    by_cases h : v i = u i
    · simp [collisionSlice, collisions, h]
    · simp [collisionSlice, collisions, h, hv i]
  · intro hv
    constructor
    · intro i
      have hi := hv i
      by_cases hj : i ∈ E
      · have he : v i = u i := by simpa [collisionSlice,hj] using hi
        rw [he]
        exact Fintype.mem_piFinset.mp hu i
      · exact (mem_erase.mp (by simpa [collisionSlice,hj] using hi : v i ∈ (P i).erase (u i))).2
    · ext i
      have hi := hv i
      by_cases hj : i ∈ E
      · have he : v i = u i := by simpa [collisionSlice,hj] using hi
        simp [collisions,he,hj]
      · have he : v i ≠ u i :=
          (mem_erase.mp (by simpa [collisionSlice,hj] using hi : v i ∈ (P i).erase (u i))).1
        simp [collisions,he,hj]

/-- The average is defined as zero on an empty set, including empty fibers. -/
noncomputable def sampleMean {β : Type*} (s : Finset β) (f : β → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / s.card

noncomputable def collisionMass (P : ι → Finset α) (u : ι → α) (E : Finset ι) : ℝ :=
  ((Fintype.piFinset (collisionSlice P u E)).card : ℝ) / (Fintype.piFinset P).card

theorem conditional_sampling {P : ι → Finset α} {u : ι → α}
    (hu : u ∈ Fintype.piFinset P) (f : (ι → α) → ℝ) :
    sampleMean (Fintype.piFinset P) f =
      ∑ E ∈ (univ : Finset ι).powerset, collisionMass P u E *
        sampleMean (Fintype.piFinset (collisionSlice P u E)) f := by
  have hmap : ∀ v ∈ Fintype.piFinset P, collisions u v ∈ (univ : Finset ι).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  unfold sampleMean collisionMass
  rw [← sum_fiberwise_of_maps_to hmap f, sum_div]
  refine sum_congr rfl fun E _ => ?_
  rw [collision_fiber hu E]
  let Q := Fintype.piFinset (collisionSlice P u E)
  change (∑ x ∈ Q, f x) / _ = (Q.card:ℝ) / _ * ((∑ x ∈ Q, f x) / Q.card)
  by_cases hn : Q = ∅
  · simp [hn]
  · have hq : (Q.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hn)
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hq]

omit [DecidableEq α] in
/-- The conditional law is a product of the uniform laws on the reduced sets. -/
theorem sampleMean_prod (P : ι → Finset α) (g : ι → α → ℝ) :
    sampleMean (Fintype.piFinset P) (fun v => ∏ i, g i (v i)) =
      ∏ i, sampleMean (P i) (g i) := by
  unfold sampleMean
  rw [← prod_univ_sum P g, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib]

theorem collisionMass_le {P : ι → Finset α} {u : ι → α}
    (hu : u ∈ Fintype.piFinset P) {t : ℝ}
    (hsize : ∀ i, 1 / ((P i).card : ℝ) ≤ t) (E : Finset ι) :
    collisionMass P u E ≤ t ^ E.card := by
  unfold collisionMass
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  calc
    _ ≤ ∏ i : ι, if i ∈ E then t else 1 := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
      have hm := Fintype.mem_piFinset.mp hu i
      by_cases hi : i ∈ E
      · simpa [collisionSlice, hi] using hsize i
      · simp only [collisionSlice, hi, ite_false]
        have hpos : 0 < ((P i).card:ℝ) :=
          by exact_mod_cast card_pos.mpr (show (P i).Nonempty from ⟨u i,hm⟩)
        exact (div_le_one hpos).mpr (by exact_mod_cast (card_erase_le : ((P i).erase (u i)).card ≤ _))
    _ = _ := by rw [prod_ite]; simp

theorem sampleMean_le_of_forall {β : Type*} {s : Finset β} {f : β → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ s, |f x| ≤ B) : |sampleMean s f| ≤ B := by
  by_cases h : s = ∅
  · simpa [sampleMean,h] using hB
  have hs : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  unfold sampleMean
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm]
  apply (abs_sum_le_sum_abs f s).trans
  simpa [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |f i|) B hf

theorem independent_pair_bound (P : ι → Finset α) (f : (ι → α) → (ι → α) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hsize : ∀ i, 1 / ((P i).card : ℝ) ≤ t)
    (B : Finset ι → ℝ) (hB : ∀ E, 0 ≤ B E)
    (hcond : ∀ u ∈ Fintype.piFinset P, ∀ E,
      |sampleMean (Fintype.piFinset (collisionSlice P u E)) (f u)| ≤ B E) :
    |sampleMean (Fintype.piFinset P) (fun u => sampleMean (Fintype.piFinset P) (f u))| ≤
      ∑ E ∈ (univ : Finset ι).powerset, t^E.card * B E := by
  apply sampleMean_le_of_forall (sum_nonneg (fun E _ => mul_nonneg (pow_nonneg ht _) (hB E)))
  intro u hu
  rw [conditional_sampling hu]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun E _ => ?_
  have hm : 0 ≤ collisionMass P u E := by unfold collisionMass; positivity
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_mul (collisionMass_le hu hsize E) (hcond u hu E) (abs_nonneg _) (pow_nonneg ht _)

end Sampling
end ExactGaps

end CollisionLawPart

section ForkSamplingPart

/-!
Balanced splitting of the surviving center pools.
Averaging over fixed-size ordered splits and then sampling independently
from each side is exactly uniform on ordered distinct pairs.
-/
open Finset
namespace ExactGaps

section ForkSampling
variable {α : Type*} [DecidableEq α]

/-- Ordered pairs from a pool, conditioned to be different. -/
def distinctDraws (P : Finset α) : Finset (α × α) :=
  (P ×ˢ P).filter fun p => p.1 ≠ p.2

theorem distinctDraws_mem {P : Finset α} {x y : α} :
    (x,y) ∈ distinctDraws P ↔ x ∈ P ∧ y ∈ P ∧ x ≠ y := by
  simp [distinctDraws, and_assoc]

theorem fork_subset {P S : Finset α} (hS : S ⊆ P) :
    S ×ˢ (P \ S) ⊆ distinctDraws P := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hy',hy''⟩ := mem_sdiff.mp hy
  refine distinctDraws_mem.mpr ⟨hS hx,hy',?_⟩
  intro he
  exact hy'' (show y ∈ S by rw [← he]; exact hx)

/-- For a prescribed ordered distinct pair, remove its first member from the
chosen left half. This bijects the favorable splits with (m-1)-subsets of
the pool with the two prescribed members removed. -/
theorem fork_multiplicity {P : Finset α} {m : ℕ} (hm : 0 < m) {x y : α}
    (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    ((P.powersetCard m).filter fun S => (x,y) ∈ S ×ˢ (P \ S)).card =
      (P.card-2).choose (m-1) := by
  have hy' := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
  have hc : (((P.erase x).erase y).powersetCard (m-1)).card =
      (P.card-2).choose (m-1) := by
    rw [card_powersetCard, card_erase_of_mem hy', card_erase_of_mem hx, Nat.sub_sub]
  rw [← hc]
  refine card_bij' (fun S _ => S.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hs,ht⟩ := mem_filter.mp hS
    obtain ⟨hsp,hsm⟩ := mem_powersetCard.mp hs
    obtain ⟨hsx,hsy⟩ := mem_product.mp ht
    refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hsx,hsm]⟩
    intro z hz
    obtain ⟨hzx,hzs⟩ := mem_erase.mp hz
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨hzx,hsp hzs⟩⟩
    rintro rfl
    exact (mem_sdiff.mp hsy).2 hzs
  · intro T hT
    obtain ⟨ht,hc'⟩ := mem_powersetCard.mp hT
    have hxt : x ∉ T := fun h => (mem_erase.mp (mem_erase.mp (ht h)).2).1 rfl
    have hyt : y ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
    have htP : T ⊆ P := (ht.trans (erase_subset _ _)).trans (erase_subset _ _)
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨insert_subset hx htP,?_⟩,?_⟩
    · rw [card_insert_of_notMem hxt,hc']; omega
    · exact mem_product.mpr ⟨mem_insert_self _ _,
        mem_sdiff.mpr ⟨hy,by simp [Ne.symm hxy,hyt]⟩⟩
  · intro S hS
    exact insert_erase (mem_product.mp (mem_filter.mp hS).2).1
  · intro T hT
    have ht := (mem_powersetCard.mp hT).1
    exact erase_insert (fun h => (mem_erase.mp (mem_erase.mp (ht h)).2).1 rfl)

/-- Unnormalized identity over all ordered splits with prescribed left size. -/
theorem fork_sum {P : Finset α} {m : ℕ} (hm : 0 < m) {R : Type*} [Semiring R]
    (f : α × α → R) :
    (∑ S ∈ P.powersetCard m, ∑ p ∈ S ×ˢ (P \ S), f p) =
      ↑((P.card-2).choose (m-1)) * ∑ p ∈ distinctDraws P, f p := by
  calc
    _ = ∑ S ∈ P.powersetCard m, ∑ p ∈ distinctDraws P,
          if p ∈ S ×ˢ (P \ S) then f p else 0 := by
      apply sum_congr rfl
      intro S hs
      rw [← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (fork_subset (mem_powersetCard.mp hs).1)]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,hxy⟩ := distinctDraws_mem.mp hp
      rw [← sum_filter, sum_const, nsmul_eq_mul, fork_multiplicity hm hx hy hxy]

/-- Normalization of the double count by applying it to the constant function. -/
theorem fork_count {P : Finset α} {m : ℕ} (hm : 0 < m) :
    (P.powersetCard m).card * (m*(P.card-m)) =
      (P.card-2).choose (m-1) * (distinctDraws P).card := by
  have h := fork_sum (P := P) hm (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, Nat.cast_id, mul_one] at h
  rw [← h]
  calc
    _ = ∑ _S ∈ P.powersetCard m, m * (P.card-m) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      simp only [card_product, card_sdiff_of_subset hs,hc]

/-- Uniform finite average. All denominators in the splitting theorem are positive. -/
noncomputable def forkMean {β 𝕜 : Type*} [Field 𝕜] (s : Finset β) (f : β → 𝕜) : 𝕜 :=
  (∑ x ∈ s, f x) / s.card

/-- The precise distributional identity, for any fixed nontrivial ordered
split sizes and any test function over a characteristic zero field. -/
theorem fork_average {P : Finset α} {m : ℕ} (hm : 0 < m) (hm' : m < P.card)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (f : α × α → 𝕜) :
    forkMean (P.powersetCard m) (fun S => forkMean (S ×ˢ (P \ S)) f) =
      forkMean (distinctDraws P) f := by
  have hpos : 0 < (P.powersetCard m).card * (m*(P.card-m)) :=
    Nat.mul_pos (card_pos.mpr (powersetCard_nonempty.mpr hm'.le))
      (Nat.mul_pos hm (by omega))
  have hcount := fork_count (P := P) hm
  have hc : (P.card-2).choose (m-1) ≠ 0 := by
    intro h; rw [hcount,h,zero_mul] at hpos; omega
  have hc' : (↑((P.card-2).choose (m-1)) : 𝕜) ≠ 0 := by exact_mod_cast hc
  unfold forkMean
  calc
    _ = (∑ S ∈ P.powersetCard m, (∑ p ∈ S ×ˢ (P \ S), f p) / (↑(m*(P.card-m)) : 𝕜))
          / (P.powersetCard m).card := by
      congr 1
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hS
      simp only [card_product,card_sdiff_of_subset hs,hcard]
    _ = _ := by
      rw [← sum_div, div_div, mul_comm (↑(m*(P.card-m)):𝕜),
        ← Nat.cast_mul,hcount,Nat.cast_mul,fork_sum hm, mul_div_mul_left _ _ hc']

/-- Independent choices on opposite sides, with the left side of size ⌊n/2⌋. -/
theorem balanced_fork_average {P : Finset α} (hp : 2 ≤ P.card)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (f : α → α → 𝕜) :
    forkMean (P.powersetCard (P.card/2))
      (fun S => forkMean S fun x => forkMean (P \ S) (f x)) =
        forkMean (distinctDraws P) (fun p => f p.1 p.2) := by
  rw [← fork_average (P := P) (m := P.card/2) (by omega) (by omega)]
  apply congrArg (forkMean _)
  funext S
  unfold forkMean
  rw [← sum_div,div_div,mul_comm (↑(P \ S).card : 𝕜),sum_product' _ _ f,card_product,
    Nat.cast_mul]

/-- The floor in (9) is preserved even for pools of odd size. -/
theorem fork_pool_sizes {P S : Finset α} {r j : ℕ} (hj : 1 ≤ j) (hr : j ≤ r)
    {U J : ℝ} (hu : 0 ≤ U) (hJ : 0 < J)
    (hP : ⌊U / (J * 2^(r-j))⌋₊ ≤ P.card)
    (hS : S ∈ P.powersetCard (P.card / 2)) :
    Disjoint S (P \ S) ∧ S ∪ (P \ S) = P ∧
    S.card ≤ (P \ S).card ∧ (P \ S).card ≤ S.card+1 ∧
    ⌊U / (J * 2^(r-(j-1)))⌋₊ ≤ S.card ∧
    ⌊U / (J * 2^(r-(j-1)))⌋₊ ≤ (P \ S).card := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  have hd : Disjoint S (P \ S) := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  refine ⟨hd, union_sdiff_of_subset hs, ?_⟩
  have hw : U / (J * 2^(r-(j-1))) = U / (J * 2^(r-j)) / 2 := by
    rw [show r-(j-1) = r-j+1 by omega,pow_succ,← mul_assoc,div_div]
  have hle : 2 * ⌊U / (J * 2^(r-j)) / 2⌋₊ ≤ ⌊U / (J * 2^(r-j))⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ U / (J * 2^(r-j)) / 2)]
  rw [hw,card_sdiff_of_subset hs,hc]
  omega


section JointLaw
variable {ι β 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

private theorem forkMean_product (T : ι → Finset β) (f : ι → β → 𝕜) :
    forkMean (Fintype.piFinset T) (fun p => ∏ i, f i (p i)) =
      ∏ i, forkMean (T i) (f i) := by
  unfold forkMean
  rw [← prod_univ_sum T f, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib]

omit [DecidableEq ι] in
private theorem forkMean_atoms [DecidableEq β] {T U : Finset (ι → β)}
    (h : T ⊆ U) (f : (ι → β) → 𝕜) :
    forkMean T f = ∑ y ∈ U, f y *
      forkMean T (fun x => ∏ i, if x i = y i then (1:𝕜) else 0) := by
  unfold forkMean
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hprod (y : ι → β) :
      (∏ i, if x i = y i then (1:𝕜) else 0) = if x = y then 1 else 0 := by
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  simp_rw [hprod, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left (h hx)]

/-- Apply the partition identity simultaneously to all surviving slots.
The test function may depend jointly on every ordered pair. In particular,
the identity does not require its value to factor over the slots. -/
theorem fork_joint_average [CharZero 𝕜] (P : ι → Finset α)
    (hp : ∀ i, 2 ≤ (P i).card) (f : (ι → α × α) → 𝕜) :
    forkMean (Fintype.piFinset (fun i => (P i).powersetCard ((P i).card/2)))
      (fun S => forkMean (Fintype.piFinset (fun i => S i ×ˢ (P i \ S i))) f) =
      forkMean (Fintype.piFinset (fun i => distinctDraws (P i))) f := by
  let D := fun i => (P i).powersetCard ((P i).card/2)
  let B := fun (S : ι → Finset α) i => S i ×ˢ (P i \ S i)
  let T := fun i => distinctDraws (P i)
  have hsub (S : ι → Finset α) (hS : S ∈ Fintype.piFinset D) :
      Fintype.piFinset (B S) ⊆ Fintype.piFinset T := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hS i)).1
    exact fork_subset h (Fintype.mem_piFinset.mp hz i)
  have htest (g : ι → α × α → 𝕜) :
      forkMean (Fintype.piFinset D) (fun S =>
        forkMean (Fintype.piFinset (B S)) (fun z => ∏ i, g i (z i))) =
        forkMean (Fintype.piFinset T) (fun z => ∏ i, g i (z i)) := by
    simp_rw [forkMean_product]
    rw [forkMean_product D (fun i A => forkMean (A ×ˢ (P i \ A)) (g i))]
    refine prod_congr rfl fun i _ => ?_
    have hi := hp i
    exact fork_average (P := P i) (m := (P i).card/2) (by omega) (by omega) (g i)
  let atom := fun (y : ι → α × α) i (p : α × α) => if p = y i then (1:𝕜) else 0
  let a := fun y (z : ι → α × α) => ∏ i, atom y i (z i)
  calc
    _ = forkMean (Fintype.piFinset D) (fun S =>
        ∑ y ∈ Fintype.piFinset T, f y * forkMean (Fintype.piFinset (B S)) (a y)) := by
      unfold forkMean
      congr 1
      apply sum_congr rfl
      intro S hS
      exact forkMean_atoms (hsub S hS) f
    _ = ∑ y ∈ Fintype.piFinset T, f y * forkMean (Fintype.piFinset D)
        (fun S => forkMean (Fintype.piFinset (B S)) (a y)) := by
      unfold forkMean
      rw [sum_comm,sum_div]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum,mul_div_assoc]
    _ = ∑ y ∈ Fintype.piFinset T, f y * forkMean (Fintype.piFinset T) (a y) := by
      exact sum_congr rfl fun y _ => congrArg (f y * ·) (htest (atom y))
    _ = _ := (forkMean_atoms (Subset.refl (Fintype.piFinset T)) f).symm

end JointLaw

end ForkSampling

end ExactGaps

end ForkSamplingPart

section ForkRecurrencePart

/-!
The branching recurrence in Section 4.2. The analytic recurrence is a hypothesis.
Write J = log L, ρ = ρᵢ, ρᵢ₊ᵥ = ρ / 32^v, U = δ log X / 2 and E = T J^(2/3).
The slot constraint is written as ℓ * 2^j ≤ b in natural numbers.
-/
open Finset
namespace ExactGaps

/-- The positive correction in (15). The term indexed by v here is
the term indexed by v + 1 in the paper. -/
noncomputable def forkTail (ρ : ℝ) (b j : ℕ) : ℝ :=
  (b:ℝ) / 2^j * ∑ v ∈ range j, (2:ℝ)^v * (ρ / 32^(v+1))

theorem forkTail_succ (ρ : ℝ) (b j : ℕ) :
    forkTail ρ b (j+1) = (forkTail ρ b j + b * (ρ / 32^(j+1))) / 2 := by
  unfold forkTail
  rw [sum_range_succ, pow_succ (2:ℝ) j]
  field_simp
  ring_nf

/-- Exact geometric sum, including j = 0. -/
theorem forkTail_exact (ρ : ℝ) (b j : ℕ) :
    forkTail ρ b j = (b:ℝ) / 2^j * (ρ / 30 * (1 - 1 / 16^j)) := by
  induction j with
  | zero => simp [forkTail]
  | succ j ih =>
    rw [forkTail_succ, ih, pow_succ (32:ℝ) j, pow_succ (16:ℝ) j, pow_succ (2:ℝ) j]
    rw [show (32:ℝ)^j = (2:ℝ)^j * 16^j by rw [← mul_pow]; norm_num]
    field_simp
    ring

theorem forkTail_le {ρ : ℝ} (hρ : 0 ≤ ρ) (b j : ℕ) :
    forkTail ρ b j ≤ (b:ℝ) / 2^j * (ρ / 30) := by
  rw [forkTail_exact]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- The loss from d coincident choices cancels exactly against the
reduction in the number of independent centers. -/
theorem fork_collision_identity (J ρ A B : ℝ) {d ℓ : ℕ} (hd : d ≤ ℓ) :
    Real.exp (-J * ρ * d) * Real.exp (2*A + J * (-ρ * (↑(2*ℓ-2*d : ℕ) : ℝ) / 2 + B))
      = Real.exp (2*A + J * (-ρ * ℓ + B)) := by
  rw [← Real.exp_add, Nat.cast_sub (by omega : 2*d ≤ 2*ℓ)]
  push_cast
  congr 1
  ring

/-- Equation (12), in exponential notation. The height parameter is j + 1. -/
def ForkRecurrence (Z : ℕ → ℕ → ℝ) (b r : ℕ) (A J ρ : ℝ) : Prop :=
  ∀ j : ℕ, j < r → ∀ ℓ : ℕ, ℓ * 2^(j+1) ≤ b →
    (Z (j+1) ℓ)^2 ≤ Real.exp (A + J * b * (ρ / 32^(j+1))) *
      ∑ d ∈ range (ℓ+1), Real.exp (-J * ρ * d) * Z j (2*ℓ-2*d)

/-- Equations (11) and (12) imply (15). The two scale conditions ensure
the initial complete-period estimate and the absorption of ℓ+1. -/
theorem fork_recurrence_bound {Z : ℕ → ℕ → ℝ} {b r : ℕ} {A J ρ U : ℝ}
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hρ : 0 ≤ ρ)
    (hsize : (b:ℝ)+1 ≤ Real.exp A) (hbase : J*ρ*b ≤ 2*U)
    (hzero : Z 0 0 ≤ 2)
    (hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ b → Z 0 ℓ ≤ Real.exp (-U))
    (hrec : ForkRecurrence Z b r A J ρ)
    (j : ℕ) (hj : j ≤ r) (ℓ : ℕ) (hℓ : ℓ * 2^j ≤ b) :
    Z j ℓ ≤ Real.exp (2*A + J * (-ρ * ℓ / 2 + forkTail ρ b j)) := by
  induction j generalizing ℓ with
  | zero =>
    have hℓb : ℓ ≤ b := by simpa using hℓ
    rw [show forkTail ρ b 0 = 0 by simp [forkTail]]
    by_cases h0 : ℓ = 0
    · subst ℓ
      simpa using hzero.trans (show (2:ℝ) ≤ Real.exp (2*A) by
        linarith only [hA,Real.add_one_le_exp (2*A)])
    · apply (hpos ℓ (by omega) hℓb).trans
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left (show (ℓ:ℝ) ≤ b by exact_mod_cast hℓb)
        (show 0 ≤ J*ρ by positivity)
      linarith only [hA,hbase,hm]
  | succ j ih =>
    have hℓb : ℓ ≤ b :=
      (Nat.le_mul_of_pos_right ℓ (show 0 < 2^(j+1) by positivity)).trans hℓ
    have hcount : (↑(ℓ+1 : ℕ) : ℝ) ≤ Real.exp A := by
      exact le_trans (by exact_mod_cast Nat.add_le_add_right hℓb 1) hsize
    have hterm (d : ℕ) (hd : d ∈ range (ℓ+1)) :
        Real.exp (-J * ρ * d) * Z j (2*ℓ-2*d) ≤
          Real.exp (2*A + J * (-ρ * ℓ + forkTail ρ b j)) := by
      have hd' : d ≤ ℓ := Nat.le_of_lt_succ (mem_range.mp hd)
      have hnew : (2*ℓ-2*d) * 2^j ≤ b := by
        calc
          _ ≤ 2*ℓ * 2^j := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = ℓ * 2^(j+1) := by ring
          _ ≤ b := hℓ
      exact (mul_le_mul_of_nonneg_left (ih (by omega) _ hnew) (Real.exp_nonneg _)).trans_eq
        (fork_collision_identity J ρ A (forkTail ρ b j) hd')
    have hs := sum_le_card_nsmul (range (ℓ+1))
      (fun d => Real.exp (-J * ρ * d) * Z j (2*ℓ-2*d)) _ hterm
    rw [card_range,nsmul_eq_mul] at hs
    have hsum := hs.trans (mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _))
    apply le_of_sq_le_sq _ (Real.exp_nonneg _)
    refine (hrec j (by omega) ℓ hℓ).trans ?_
    refine (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add, forkTail_succ]
    congr 1
    ring

/-- With u = b / 2^r ≥ 4, the floor error and geometric tail together
leave at least one third of ρu in the negative exponent. -/
theorem fork_floor_gain {ρ : ℝ} (hρ : 0 ≤ ρ) (b r : ℕ)
    (hu : (4:ℝ) ≤ (b:ℝ) / 2^r) :
    -ρ * (↑(b / 2^r : ℕ) : ℝ) / 2 + forkTail ρ b r ≤
      -ρ * ((b:ℝ) / 2^r) / 3 := by
  have hp : 0 < (2:ℕ)^r := by positivity
  have hlt : b < (b / 2^r + 1) * 2^r := by
    rw [add_mul,one_mul,mul_comm (b / 2^r)]
    have hm := Nat.mod_lt b hp
    have hm' := Nat.div_add_mod b (2^r)
    omega
  have hl : (b:ℝ) / 2^r ≤ (↑(b / 2^r : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^r)).mpr
    exact_mod_cast hlt.le
  linarith only [forkTail_le hρ b r, mul_le_mul_of_nonneg_left hl hρ,
    mul_le_mul_of_nonneg_left hu hρ, hρ]

/-- At the selected number of centers, the stated explicit margin
implies the saving exp(-10E) in (16). -/
theorem fork_final {Z : ℕ → ℕ → ℝ} {b r : ℕ} {A J ρ U E : ℝ}
    (hA : 1 ≤ A) (hJ : 0 ≤ J) (hρ : 0 ≤ ρ)
    (hsize : (b:ℝ)+1 ≤ Real.exp A) (hbase : J*ρ*b ≤ 2*U)
    (hzero : Z 0 0 ≤ 2)
    (hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ b → Z 0 ℓ ≤ Real.exp (-U))
    (hrec : ForkRecurrence Z b r A J ρ)
    (hu : (4:ℝ) ≤ (b:ℝ) / 2^r)
    (hmargin : 6*A + 30*E ≤ J*ρ*((b:ℝ) / 2^r)) :
    Z r (b / 2^r) ≤ Real.exp (-10*E) := by
  refine (fork_recurrence_bound hA hJ hρ hsize hbase hzero hpos hrec
    r le_rfl (b / 2^r) (Nat.div_mul_le_self _ _)).trans ?_
  apply Real.exp_le_exp.mpr
  linarith only [hmargin, mul_le_mul_of_nonneg_left (fork_floor_gain hρ b r hu) hJ]

end ExactGaps

end ForkRecurrencePart

section PermutationPart

/-! The permanent identity used to average over possible assignments. -/
open Finset
namespace ExactGaps
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def assignments (w : ι → ι → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm ι, ∏ i, w i (σ i)

omit [Fintype ι] in
private theorem alternating (S : Finset ι) :
    (∑ D ∈ S.powerset, (-1:ℝ)^D.card) = if S = ∅ then 1 else 0 := by
  have h := (prod_add (fun _ : ι => (-1:ℝ)) (fun _ => 1) S).symm
  by_cases he : S = ∅
  · simp [he]
  · have hn : S.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
    simpa [he, hn, zero_pow] using h

private theorem missing_sum (f : ι → ι) (a : ℝ) :
    (∑ D ∈ (univ : Finset ι).powerset,
      (-1:ℝ)^D.card * (if ∀ i, f i ∉ D then a else 0)) =
      (if Function.Surjective f then a else 0) := by
  classical
  let S := univ.filter (fun j => ∀ i, f i ≠ j)
  have he : S = ∅ ↔ Function.Surjective f := by
    simp [S, Finset.ext_iff, Function.Surjective]
  have ht : (univ.powerset.filter (fun D : Finset ι => ∀ i, f i ∉ D)) = S.powerset := by
    ext D
    rw [mem_filter, mem_powerset, mem_powerset, and_iff_right (subset_univ D)]
    constructor
    · intro h j hj
      exact mem_filter.mpr ⟨mem_univ _,fun i hij => h i (hij.symm ▸ hj)⟩
    · intro h i hi
      exact (mem_filter.mp (h hi)).2 i rfl
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, ht, ← sum_mul, alternating]
  by_cases h : S = ∅
  · simp [h, he.mp h]
  · simp [h, mt he.mpr h]

/-- Ryser's identity, with the set of omitted labels as summation variable. -/
theorem ryser (w : ι → ι → ℝ) :
    assignments w = ∑ D ∈ (univ : Finset ι).powerset,
      (-1:ℝ)^D.card * ∏ i, ∑ j, (if j ∉ D then w i j else 0) := by
  classical
  calc
    assignments w = ∑ f ∈ univ.filter (fun f : ι → ι => Function.Surjective f),
        ∏ i, w i (f i) := by
      unfold assignments
      apply sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
      · exact fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.surjective⟩
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro f hf
        have h := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨(mem_filter.mp hf).2,rfl⟩
        exact ⟨Equiv.ofBijective f h, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ f : ι → ι, ∑ D ∈ (univ : Finset ι).powerset,
        (-1:ℝ)^D.card * (if ∀ i, f i ∉ D then ∏ i, w i (f i) else 0) := by
      rw [sum_filter]
      exact sum_congr rfl fun f _ => (missing_sum f _).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun D _ => ?_
      rw [← mul_sum, Fintype.prod_sum (fun i j : ι => if j ∉ D then w i j else 0)]
      congr 1
      exact sum_congr rfl fun f _ => Fintype.prod_ite_zero.symm

/-- The constant term after centering is t!, including the case t=0. -/
theorem assignments_ones (ι : Type*) [Fintype ι] [DecidableEq ι] :
    assignments (fun _ _ : ι => 1) = (Fintype.card ι).factorial := by
  simp [assignments, Fintype.card_perm]

theorem row_center (D : Finset ι) (w : ι → ℝ) :
    (∑ j, if j ∉ D then w j else 0) =
      ((univ \ D).card : ℝ) + ∑ j ∈ univ \ D, (w j-1) := by
  have hf : univ.filter (fun j : ι => j ∉ D) = univ \ D := by ext; simp
  rw [← sum_filter, hf, sum_sub_distrib]
  simp

/-- Full expansion, with A the slots in which the centered term was chosen. -/
theorem centered_assignments (w : ι → ι → ℝ) :
    assignments w = ∑ D ∈ (univ : Finset ι).powerset,
      (-1:ℝ)^D.card * ∑ A ∈ (univ : Finset ι).powerset,
        (∏ i ∈ A, ∑ j ∈ univ \ D, (w i j-1)) * ((univ \ D).card : ℝ)^(univ \ A).card := by
  rw [ryser]
  refine sum_congr rfl fun D _ => ?_
  congr 1
  simp_rw [row_center D, add_comm ((↑(univ \ D).card) : ℝ)]
  rw [prod_add]
  simp only [prod_const]

theorem assignments_nonneg {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ assignments w := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _

/-- Conditional on the primes, disjoint residues support at most one permutation. -/
theorem sparse_assignments {w : ι → ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ B)
    (hdis : ∀ i j k, w i j ≠ 0 → w i k ≠ 0 → j = k) :
    assignments w ≤ B ^ Fintype.card ι := by
  by_cases hex : ∃ σ : Equiv.Perm ι, (∏ i, w i (σ i)) ≠ 0
  · obtain ⟨σ,hσ⟩ := hex
    have hn : ∀ i, w i (σ i) ≠ 0 := by
      intro i he
      exact hσ (prod_eq_zero (mem_univ i) he)
    unfold assignments
    rw [sum_eq_single_of_mem σ (mem_univ _)]
    · simpa using prod_le_prod₀ (s := (univ : Finset ι)) (f := fun i => w i (σ i))
        (g := fun _ => B) (fun i _ => (hw i (σ i)).1) (fun i _ => (hw i (σ i)).2)
    · intro τ _ hτ
      by_contra hne
      apply hτ
      ext i
      exact hdis i (τ i) (σ i) (fun h => hne (prod_eq_zero (mem_univ i) h)) (hn i)
  · push Not at hex
    unfold assignments
    rw [sum_eq_zero (fun σ _ => hex σ)]
    exact pow_nonneg hB _

end ExactGaps

end PermutationPart

section ObstructionPart

/-! Odd valuations, the first congruence, and a finite bound on the remaining shifts. -/
open Finset Filter
namespace ExactGaps

def TwoSquares (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

def Inert (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

def ExactOrder (p e w : ℕ) : Prop := p ^ e ∣ w ∧ ¬ p ^ (e + 1) ∣ w

theorem order_eq {p e w : ℕ} (hp : p.Prime) (h : ExactOrder p e w) :
    w.factorization p = e := by
  have hn : w ≠ 0 := by
    intro hz
    exact h.2 (hz ▸ dvd_zero _)
  have hlo := (hp.pow_dvd_iff_le_factorization hn).mp h.1
  have hhi := mt (hp.pow_dvd_iff_le_factorization hn).mpr h.2
  omega

theorem obstruction {p e w : ℕ} (hp : Inert p) (he : Odd e)
    (h : ExactOrder p e w) : ¬ TwoSquares w := by
  intro ht
  have hn : w ≠ 0 := fun h0 => h.2 (by simp [h0])
  have hpos : 1 ≤ e := by obtain ⟨k, hk⟩ := he; omega
  have hd : p ∣ w := (dvd_pow_self p (by omega : e ≠ 0)).trans h.1
  have hv := Nat.eq_sq_add_sq_iff.mp ht p (Nat.mem_primeFactors.mpr ⟨hp.1, hd, hn⟩) hp.2
  rw [Nat.padicValNat_def, ← Nat.factorization_def w hp.1, order_eq hp.1 h] at hv
  exact Nat.not_even_iff_odd.mpr he hv

theorem once_obstruction {p w : ℕ} (hp : Inert p)
    (h₁ : p ∣ w) (h₂ : ¬p ^ 2 ∣ w) : ¬TwoSquares w :=
  obstruction (e := 1) hp (by decide) ⟨by simpa, h₂⟩

theorem inert_coprime_four {p : ℕ} (hp : Inert p) : p.Coprime 4 := by
  have h := hp.2
  have ho : Odd p := hp.1.odd_of_ne_two (by omega)
  exact (Nat.coprime_two_left.mpr ho).symm.pow_right 2

/-- If p^(e+1) divides 4w+r, the exact p-order e of r transfers to w. -/
theorem transfer {p e r w : ℕ} (hp : Inert p) (hr : ExactOrder p e r)
    (h : p^(e+1) ∣ 4*w+r) : ExactOrder p e w := by
  have hlow : p^e ∣ 4*w := (Nat.dvd_add_left hr.1).mp
    ((pow_dvd_pow p (by omega : e ≤ e+1)).trans h)
  refine ⟨((inert_coprime_four hp).pow_left e).dvd_of_dvd_mul_left hlow, ?_⟩
  intro hd
  exact hr.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd 4)).mp h)

theorem mod_four_obstruction {r : ℕ} (hr : r % 4 = 3) : ¬TwoSquares r := by
  have sq (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have : a % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases a % 4 <;> decide
  rintro ⟨x, y, rfl⟩
  rw [Nat.add_mod] at hr
  rcases sq x with hx | hx <;> rcases sq y with hy | hy <;> omega

theorem odd_inert_divisor {r : ℕ} (hr : r % 4 = 3) :
    ∃ p e, Inert p ∧ Odd e ∧ ExactOrder p e r := by
  have h := mt Nat.eq_sq_add_sq_iff.mpr (mod_four_obstruction hr)
  push Not at h
  obtain ⟨p, hmem, hm, hodd⟩ := h
  obtain ⟨hp, _, hr0⟩ := Nat.mem_primeFactors.mp hmem
  rw [Nat.padicValNat_def, ← Nat.factorization_def r hp] at hodd
  refine ⟨p, r.factorization p, ⟨hp,hm⟩, hodd, ?_⟩
  unfold ExactOrder
  rw [hp.pow_dvd_iff_le_factorization hr0, hp.pow_dvd_iff_le_factorization hr0]
  omega

/-- The odd modulus is deliberately independent of the requested constant multiple. -/
def smallPrimes (z : ℕ) : Finset ℕ :=
  ((range (z+1)).filter Nat.Prime).filter (fun p => p % 4 = 3)

def powerFactor (z p : ℕ) : ℕ := (p ^ (Nat.log p z + 1)) ^ 2

def modulus (z : ℕ) : ℕ := ∏ p ∈ smallPrimes z, powerFactor z p

theorem mem_small {z p : ℕ} : p ∈ smallPrimes z ↔ p ≤ z ∧ Inert p := by
  simp only [smallPrimes, mem_filter, mem_range, Inert, Nat.lt_succ_iff, and_assoc]

theorem modulus_odd (z : ℕ) : Odd (modulus z) := by
  apply Nat.coprime_two_left.mp
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨_, hpr, hm⟩ := mem_small.mp hp
  exact ((Nat.coprime_two_left.mpr (hpr.odd_of_ne_two (by omega))).pow_right _).pow_right _

theorem modulus_lock {p e r z : ℕ} (hp : Inert p) (hz : p ≤ z)
    (hr : 0 < r) (hrz : r ≤ z^2) (ho : ExactOrder p e r) :
    p^(e+1) ∣ modulus z := by
  have hlt : z < p ^ (Nat.log p z + 1) := Nat.lt_pow_succ_log_self hp.1.one_lt _
  have hle := Nat.le_of_dvd hr ho.1
  have hb : p ^ e < p ^ ((Nat.log p z + 1) * 2) := by
    rw [pow_mul]
    exact hle.trans_lt (hrz.trans_lt (Nat.pow_lt_pow_left hlt (by decide)))
  have hexp : e + 1 ≤ (Nat.log p z + 1) * 2 := by
    exact (pow_lt_pow_iff_right₀ hp.1.one_lt).mp hb
  have hdiv : p^(e+1) ∣ powerFactor z p := by
    unfold powerFactor
    rw [← pow_mul]
    exact pow_dvd_pow p hexp
  exact hdiv.trans (dvd_prod_of_mem (powerFactor z) (mem_small.mpr ⟨hz,hp⟩))

/-- We leave a harmless superset of the shifts which survive the small primes. -/
def leftovers (z d : ℕ) : Finset ℕ :=
  (Ico 1 d).filter fun s => ∃ p ∈ (range (4*d+1)).filter Nat.Prime, z < p ∧ p ∣ 4*s-1

theorem remaining_card (z k : ℕ) :
    (leftovers z (k*z)).card ≤ (4*(k*z)).primeCounting * (4*k) := by
  let P := (range (4*(k*z)+1)).filter Nat.Prime
  have hc : P.card = (4*(k*z)).primeCounting := by
    exact (Nat.count_eq_card_filter_range Nat.Prime _).symm
  have hc' : (P ×ˢ range (4*k)).card = (4*(k*z)).primeCounting * (4*k) := by
    rw [card_product, hc, card_range]
  rw [← hc']
  apply card_le_card_of_surjOn (fun t : ℕ × ℕ => (t.1 * (t.2+1) + 1) / 4)
  intro s hs
  obtain ⟨hs, p, hp, hpz, v, hv⟩ := mem_filter.mp hs
  obtain ⟨hs1, hs2⟩ := mem_Ico.mp hs
  have hvpos : 0 < v := by
    by_contra! h0
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  have hvle : v ≤ 4*k := by
    by_contra! h
    have : 4*k*z < v*p := lt_of_le_of_lt (Nat.mul_le_mul_right z h.le)
      (Nat.mul_lt_mul_of_pos_left hpz hvpos)
    rw [mul_comm v p, mul_assoc 4 k z] at this
    omega
  refine ⟨(p, v-1), mem_product.mpr ⟨hp, mem_range.mpr (by omega)⟩, ?_⟩
  simp only [Nat.sub_add_cancel hvpos, ← hv]
  omega

theorem covered_small {z d n s : ℕ} (hd : 4*d ≤ z^2)
    (hm : 4*n ≡ 1 [MOD modulus z]) (hs : s ∈ Ico 1 d) (hsn : s ≤ n)
    (hleft : s ∉ leftovers z d) : ¬TwoSquares (n-s) := by
  obtain ⟨hs1, hs2⟩ := mem_Ico.mp hs
  obtain ⟨p,e,hp,he,ho⟩ := odd_inert_divisor (r := 4*s-1) (by omega)
  have hz : p ≤ z := by
    by_contra! h
    have hpd : p ∣ 4*s-1 := (dvd_pow_self p (by obtain ⟨a, ha⟩ := he; omega : e ≠ 0)).trans ho.1
    have hle := Nat.le_of_dvd (by omega : 0 < 4*s-1) hpd
    exact hleft (mem_filter.mpr ⟨hs,p,mem_filter.mpr ⟨mem_range.mpr (by omega), hp.1⟩,h,hpd⟩)
  have hf := modulus_lock hp hz (by omega) (by omega) ho
  have hcong := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4*n)).mp hm.symm
  apply obstruction hp he
  apply transfer hp ho
  rw [show 4*(n-s)+(4*s-1) = 4*n-1 by omega]
  exact hf.trans hcong

end ExactGaps

end ObstructionPart

section AdjacencyPart

/-! From an empty open interval to a consecutive gap with both ends in (X/2, X). -/
open Finset Filter
namespace ExactGaps

def Gap (a b : ℕ) : Prop :=
  a < b ∧ TwoSquares a ∧ TwoSquares b ∧ ∀ m : ℕ, a < m → m < b → ¬TwoSquares m

def EmptyInterior (n d : ℕ) : Prop := ∀ s ∈ Ico 1 d, ¬TwoSquares (n-s)

noncomputable def maxGap (X : ℕ) : ℕ := by
  classical
  exact (((range X) ×ˢ (range X)).filter fun p : ℕ × ℕ =>
    X < 2*p.1 ∧ Gap p.1 p.2).sup fun p => p.2-p.1

theorem gap_le_max {X a b : ℕ} (ha : X < 2*a) (hb : b < X)
    (hg : Gap a b) : b-a ≤ maxGap X := by
  classical
  unfold maxGap
  apply Finset.le_sup (b := (a,b)) (f := fun p : ℕ × ℕ => p.2 - p.1)
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (hg.1.trans hb),mem_range.mpr hb⟩,ha,hg⟩

theorem exact_gap {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hl : TwoSquares (n-d)) (hr : TwoSquares n)
    (h : EmptyInterior n d) : Gap (n-d) n := by
  refine ⟨by omega,hl,hr,?_⟩
  intro m hm hmn
  have ht := h (n-m) (mem_Ico.mpr (by omega))
  rwa [Nat.sub_sub_self hmn.le] at ht

theorem bracket {X n d l r : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hl : X < 2*l) (hl' : l ≤ n-d) (hr : n ≤ r) (hr' : r < X)
    (hs : TwoSquares l) (ht : TwoSquares r) (h : EmptyInterior n d) :
    d ≤ maxGap X := by
  classical
  let U := (Icc l (n-d)).filter TwoSquares
  let V := (Icc n r).filter TwoSquares
  have hu : U.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hl'⟩,hs⟩⟩
  have hv : V.Nonempty := ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, le_rfl⟩,ht⟩⟩
  let a := U.max' hu
  let b := V.min' hv
  obtain ⟨ha,has⟩ := mem_filter.mp (show a ∈ U from max'_mem U hu)
  obtain ⟨hb,hbs⟩ := mem_filter.mp (show b ∈ V from min'_mem V hv)
  obtain ⟨hal, hau⟩ := mem_Icc.mp ha
  obtain ⟨hbl, hbu⟩ := mem_Icc.mp hb
  have hab : Gap a b := by
    refine ⟨by omega,has,hbs,?_⟩
    intro m hm hm' hmB
    by_cases h₁ : m ≤ n-d
    · have hmU : m ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₁⟩,hmB⟩
      exact hm.not_ge (le_max' U m hmU)
    by_cases h₂ : n ≤ m
    · have hmV : m ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,by omega⟩,hmB⟩
      exact hm'.not_ge (min'_le V m hmV)
    have ht' := h (n-m) (mem_Ico.mpr (by omega))
    rw [Nat.sub_sub_self (by omega : m ≤ n)] at ht'
    exact ht' hmB
  exact (show d ≤ b-a by omega).trans
    (gap_le_max (by omega : X < 2*a) (by omega : b < X) hab)

/-- Squares strictly on either side of the middle subinterval suffice. -/
theorem interior_to_gap {X n d : ℕ} (hX : 10000 ≤ X) (hd : 0 < d)
    (hsmall : 30*d ≤ X) (hn : 2*X < 3*n) (hn' : 4*n < 3*X)
    (h : EmptyInterior n d) : d ≤ maxGap X := by
  let j := Nat.sqrt X
  have hj : 100 ≤ j := Nat.le_sqrt.mpr hX
  have hj₁ : j*j ≤ X := Nat.sqrt_le X
  have hj₂ : X < (j+1)*(j+1) := Nat.lt_succ_sqrt X
  let a := 3*j/4
  let b := j-1
  have ha₁ : 4*a ≤ 3*j := by unfold a; omega
  have ha₂ : 3*j ≤ 4*a+3 := by unfold a; omega
  have hb : b+1 = j := by unfold b; omega
  have hl : X < 2*a^2 := by
    have hq : (3*j)^2 ≤ (4*a+3)^2 := Nat.pow_le_pow_left ha₂ 2
    nlinarith [Nat.mul_le_mul_right j hj, Nat.mul_le_mul_left j hj]
  have hl' : a^2 ≤ n-d := by
    have hq : (4*a)^2 ≤ (3*j)^2 := Nat.pow_le_pow_left ha₁ 2
    have : a^2+d ≤ n := by nlinarith
    omega
  have hr : n ≤ b^2 := by nlinarith [Nat.mul_le_mul_left j hj]
  have hr' : b^2 < X := by nlinarith
  have sq (i : ℕ) : TwoSquares (i^2) := ⟨i,0,by simp⟩
  exact bracket hd (by omega) hl hl' hr hr' (sq a) (sq b) h

end ExactGaps

end AdjacencyPart

section EstimatesPart

/-! A quantitative estimate for the shorter argument, using Chebyshev's bound from Mathlib. -/
open Finset Filter
namespace ExactGaps

theorem modulus_pos (z : ℕ) : 0 < modulus z := by
  have h := modulus_odd z
  obtain ⟨a,ha⟩ := h
  omega

theorem smallPrimes_card (z : ℕ) : (smallPrimes z).card ≤ z.primeCounting := by
  have h : ((range (z+1)).filter Nat.Prime).card = z.primeCounting :=
    (Nat.count_eq_card_filter_range Nat.Prime _).symm
  rw [← h]
  exact card_le_card (filter_subset _ _)

theorem modulus_le (z : ℕ) : modulus z ≤ (z^4)^z.primeCounting := by
  by_cases hz : z = 0
  · subst z
    decide
  have h : ∀ p ∈ smallPrimes z, powerFactor z p ≤ z^4 := by
    intro p hp
    have hpz := (mem_small.mp hp).1
    have ht : p^(Nat.log p z+1) ≤ z^2 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul (Nat.pow_log_le_self p hz) hpz
    unfold powerFactor
    calc
      _ ≤ (z^2)^2 := Nat.pow_le_pow_left ht _
      _ = z^4 := by ring
  exact (prod_le_pow_card _ _ _ h).trans (Nat.pow_le_pow_right (by positivity) (smallPrimes_card z))

theorem chebyshev_bound :
    ∀ᶠ z : ℕ in atTop, (z.primeCounting : ℝ) * Real.log z ≤ 4*z := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  filter_upwards [ht, eventually_gt_atTop 1] with z h hz
  simp only [Nat.floor_natCast] at h
  have hl : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hp : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  exact ((le_div_iff₀ hl).mp h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem modulus_cost {z : ℕ}
    (hc : (z.primeCounting : ℝ) * Real.log z ≤ 4*z) :
    Real.log (modulus z) ≤ 16*z := by
  have ht := Real.log_le_log (by exact_mod_cast modulus_pos z)
    (show (modulus z : ℝ) ≤ ↑((z^4)^z.primeCounting) by exact_mod_cast modulus_le z)
  push_cast at ht
  rw [Real.log_pow, Real.log_pow] at ht
  norm_num at ht
  linarith

theorem leftover_cost {k z : ℕ} (hk : 0 < k) (hz : 1 ≤ z)
    (hc : ((4*(k*z)).primeCounting : ℝ) * Real.log (↑(4*(k*z) : ℕ)) ≤
      4 * (↑(4*(k*z) : ℕ) : ℝ)) :
    ((leftovers z (k*z)).card : ℝ) * Real.log z ≤ 64*(k:ℝ)^2*z := by
  let w := 4*(k*z)
  have hzw : z ≤ w := by unfold w; nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < (z:ℝ))
    (by exact_mod_cast hzw : (z:ℝ) ≤ w)
  calc
    _ ≤ (↑(w.primeCounting) * ↑(4*k : ℕ) : ℝ) * Real.log w := by
        apply mul_le_mul _ hlog (Real.log_natCast_nonneg z) (by positivity)
        exact_mod_cast remaining_card z k
    _ = (↑w.primeCounting * Real.log w) * (↑(4*k : ℕ) : ℝ) := by ring
    _ ≤ (4 * (w:ℝ)) * (↑(4*k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold w; push_cast; ring

theorem eventually_small_window (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (30:ℝ) * k * Real.log X ≤ X := by
  let c : ℝ := 30*(k:ℝ)
  have hε : 0 < 1/(c+1) := by unfold c; positivity
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hε)
  filter_upwards [hr] with X h
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg X),
    abs_of_nonneg (show 0 ≤ (X:ℝ) by positivity)] at h
  rw [one_div, inv_mul_eq_div] at h
  have h' := (le_div_iff₀ (show 0 < c+1 by unfold c; positivity)).mp h
  unfold c at h'
  linarith [Real.log_natCast_nonneg X]

end ExactGaps

end EstimatesPart

section SuperlogPart

/-!
A single explicit analytic input for superlogarithmic gaps. Its conclusion refers
only to a simultaneous system of divisibility conditions in a progression.
-/
open Finset Filter
namespace ExactGaps

/-- The fixed-constant specialization of Theorem 3. -/
def FixedCover : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ X : ℕ in atTop,
    ∀ M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ K * Real.log X) →
      (S.card:ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
    ∃ n : ℕ, 2*X < 3*n ∧ 4*n < 3*X ∧ 4*n ≡ 1 [MOD M] ∧
      ∀ s ∈ S, ∃ q, Inert q ∧ q ∣ n-s ∧ ¬ q^2 ∣ n-s

theorem gap_from_cover_data {X k z n : ℕ} (hX : 10000 ≤ X) (hk : 0 < k)
    (hz : 4*k ≤ z) (hd : 30*(k*z) ≤ X) (hn : 2*X < 3*n) (hn' : 4*n < 3*X)
    (hm : 4*n ≡ 1 [MOD modulus z])
    (hc : ∀ s ∈ leftovers z (k*z), ∃ q, Inert q ∧ q ∣ n-s ∧ ¬ q^2 ∣ n-s) :
    k*z ≤ maxGap X := by
  have hzpos : 0 < z := by omega
  have hdz : 4*(k*z) ≤ z^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right _ hz
  apply interior_to_gap hX (Nat.mul_pos hk hzpos) hd hn hn'
  intro s hs
  by_cases he : s ∈ leftovers z (k*z)
  · obtain ⟨q,hq,h₁,h₂⟩ := hc s he
    exact once_obstruction hq h₁ h₂
  · exact covered_small hdz hm hs (by have := (mem_Ico.mp hs).2; omega) he

theorem eventual_gap (cover : FixedCover) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, (k:ℝ) / 1024 * Real.log X ≤ maxGap X := by
  let K := 128*(k:ℝ)^2
  have hK : 0 < K := by unfold K; positivity
  have hKk : (k:ℝ) ≤ K := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold K
    nlinarith
  let Z := fun X : ℕ => ⌊Real.log X / 512⌋₊
  have hZ : Tendsto Z atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
        (by norm_num : (0:ℝ) < 512))
  obtain ⟨P,hP⟩ := eventually_atTop.1 chebyshev_bound
  filter_upwards [cover K hK, eventually_small_window k, eventually_ge_atTop 10000,
    hZ.eventually (eventually_ge_atTop (P+1024+4*k))] with X hav hwin hX hz0
  let z := Z X
  change P+1024+4*k ≤ z at hz0
  have hz : 1024 ≤ z := by omega
  have hz' : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have logpos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlow : (z:ℝ) ≤ Real.log X / 512 := Nat.floor_le (by positivity)
  have hhi : Real.log X / 512 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hzoom : Real.log X ≤ 1024 * (z:ℝ) := by linarith
  have hcost : Real.log (modulus z) ≤ Real.log X / 8 := by
    linarith [modulus_cost (hP z (by omega))]
  have hle : (z:ℝ) ≤ Real.log X := by linarith
  have hsize : 30*(k*z) ≤ X := by
    have ht := mul_le_mul_of_nonneg_left hle (show 0 ≤ (30:ℝ)*k by positivity)
    have : (30:ℝ)*((k:ℝ)*z) ≤ X := by linarith
    exact_mod_cast this
  have hll : Real.log (Real.log X) ≤ 2 * Real.log z := by
    have hsq : Real.log X ≤ (z:ℝ)^2 := by nlinarith
    have ht := Real.log_le_log logpos hsq
    rw [Real.log_pow] at ht
    norm_num at ht
    exact ht
  have hlarge : P ≤ 4*(k*z) := by
    have : z ≤ 4*(k*z) := by nlinarith
    omega
  have hc := leftover_cost hk (show 1 ≤ z by omega) (hP _ hlarge)
  let S := leftovers z (k*z)
  have hcard : (S.card:ℝ) * Real.log (Real.log X) ≤ K * Real.log X := by
    calc
      _ ≤ (S.card:ℝ) * (2 * Real.log z) :=
        mul_le_mul_of_nonneg_left hll (by positivity)
      _ ≤ K * z := by unfold K S; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hK.le
  have hshifts : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ K * Real.log X := by
    intro s hs
    obtain ⟨hs1,hs2⟩ := mem_Ico.mp (mem_filter.mp hs).1
    refine ⟨hs1, le_trans ?_ (mul_le_mul hKk hle (by positivity) hK.le)⟩
    exact_mod_cast hs2.le
  obtain ⟨n,hn,hn',hm,hcov⟩ := hav (modulus z) (modulus_odd z) hcost S hshifts hcard
  have hg := gap_from_cover_data hX hk (by omega : 4*k ≤ z) hsize hn hn' hm hcov
  have hu : (k:ℝ)*z ≤ maxGap X := by exact_mod_cast hg
  have := mul_le_mul_of_nonneg_left hzoom (show (0:ℝ) ≤ k by positivity)
  linarith

/-- The normalized dyadic maximum tends to infinity, conditional only on FixedCover. -/
theorem superlog_of_fixedCover (cover : FixedCover) :
    Tendsto (fun X : ℕ => (maxGap X:ℝ) / Real.log X) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (1024*C)
  filter_upwards [eventual_gap cover (k+1) (by omega), eventually_gt_atTop 1] with X h hX
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ) < X)
  have hC : C ≤ (↑(k+1 : ℕ) : ℝ)/1024 := by push_cast; linarith
  exact hC.trans ((le_div_iff₀ hl).mpr h)

end ExactGaps

end SuperlogPart
