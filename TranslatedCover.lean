module

public import FixedCover

@[expose] public section

/-!
A simultaneous cover in every translate, with no restriction on the
translation. The explicit starting residue in FCPools.choose_base is
chosen anew for each translate. All prime pools and estimates are unchanged.
-/
open Finset Filter
noncomputable section
namespace ExactGaps.Fixed

lemma translated_base (y : ℕ) {M X N : ℕ} (hm : Odd M) (hn : 0 < N) (hx : 100*M*N < X) :
    ∃ a : ℕ, N ≤ a ∧ ∀ x : Fin N,
      2 * X + 3*y < 3 * (a + M * x.val) ∧ 4 * (a + M * x.val) < 3 * X + 4*y ∧
      4 * (a + M * x.val) ≡ 1 [MOD M] := by
  have hp := hm.pos
  let : NeZero M := ⟨hp.ne'⟩
  have hc : Nat.Coprime 4 M := (Nat.coprime_two_left.mpr hm).pow_left 2
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 4 M).mpr hc
  let b := y + 2*X/3 + 1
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

theorem translated_scale (y : ℕ) (s : Scale) {X M : ℕ} (S : Finset ℕ) (hm : Odd M)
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
  obtain ⟨x,hs⟩ := r.cover hr Subtype.val_injective a
    (fun j => (ht j j.property).trans (hn.trans ha))
  exact ⟨a + M*x.val,(hb x).1,(hb x).2.1,(hb x).2.2,fun t h => hs ⟨t,h⟩⟩

theorem translated (K : ℝ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ K * Real.log X) →
    (S.card : ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
    ∃ n, 2 * X + 3*y < 3 * n ∧ 4 * n < 3 * X + 4*y ∧ 4 * n ≡ 1 [MOD M] ∧
      ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n-t ∧ ¬q^2 ∣ n-t := by
  have tl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tl.eventually (big_scales K), eventually_gt_atTop (0:ℕ),
    tl.eventually (eventually_gt_atTop (2*Real.log 100))] with X hs hX hbig
  obtain ⟨s,h⟩ := hs
  intro y M hm hM S ht hc
  exact translated_scale y s S hm h.depth (h.number_bound hm.pos hM)
    (h.modulus_bound hm.pos hX rfl hM hbig) (h.size_bound hK hc)
    (fun t hu => h.label_bound hK (ht t hu).2)

/-- Every interval of W consecutive integers has an empty interior of length
at least (k/1024) log W between the two bounding positions. No hypothesis on
the distribution of sums of two squares in the translated interval is used. -/
theorem translated_empty (k : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+X ∧ 0 < d ∧
      (k:ℝ) / 1024 * Real.log X ≤ d ∧ EmptyInterior n d := by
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
  filter_upwards [translated K hK, eventually_small_window k, eventually_ge_atTop 10000,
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
  intro y
  obtain ⟨n,hn,hn',hm,hcov⟩ := hav y (modulus z) (modulus_odd z) hcost S hshifts hcard
  have hn0 : y + k*z ≤ n := by omega
  refine ⟨n,k*z,hn0,by omega,Nat.mul_pos hk (by omega),?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left hzoom (show 0 ≤ (k:ℝ) by positivity)
    rw [Nat.cast_mul]
    linarith only [hu]
  · intro t ht
    by_cases h : t ∈ leftovers z (k*z)
    · obtain ⟨q,hq,hq₁,hq₂⟩ := hcov t h
      exact once_obstruction hq hq₁ hq₂
    · have hs : 4*(k*z) ≤ z^2 := by
        rw [← mul_assoc,sq]
        exact Nat.mul_le_mul_right _ (by omega : 4*k ≤ z)
      exact covered_small hs hm ht (by have := (mem_Ico.mp ht).2; omega) h

/-- An arbitrarily large fixed multiple of the logarithm of the window
width. The endpoints here are bounding positions, not assumed represented. -/
theorem empty_everywhere (C : ℝ) :
    ∀ᶠ W : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+W ∧ 0 < d ∧
      C * Real.log W < d ∧ EmptyInterior n d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1024*C)
  filter_upwards [translated_empty (k+1) (by omega), eventually_gt_atTop (1:ℕ)] with W h hw
  intro y
  obtain ⟨n,d,hn,hn',hd,hg,he⟩ := h y
  have hc : C < ((↑(k+1) : ℝ) / 1024) := by push_cast; linarith
  exact ⟨n,d,hn,hn',hd,(mul_lt_mul_of_pos_right hc
    (Real.log_pos (by exact_mod_cast hw : 1 < (W:ℝ)))).trans_le hg,he⟩

end ExactGaps.Fixed
end
#print axioms ExactGaps.Fixed.empty_everywhere
