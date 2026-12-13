module

public import VaryingScale
public import ThinCover
public import TranslatedCover

@[expose] public section

/-!
A growing multiple of the logarithm. All the eventual quantifiers below
are uniform in the translation. No use is made of a variable constant
in the fixed-constant theorem.
-/
open Finset Filter
noncomputable section
namespace ExactGaps

/-- The third iterated natural logarithm. -/
def logThree (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))

/-- The explicit scale obtained from the finite-box argument. -/
def gapScale (x : ℝ) : ℝ :=
  Real.log x * Real.sqrt (logThree x / Real.log (logThree x))

namespace Fixed

lemma admissible_depth {A : ℝ} (ha : 16 ≤ A) (hb : 1 ≤ Real.log A)
    (hbig : 4000000000000 * Real.log A ≤ A) :
    ∃ k D : ℕ, 0 < k ∧ (k:ℝ) ≤ A ∧
      Real.sqrt (A / Real.log A) ≤ 2000000 * k ∧
      2 ≤ D ∧ 4000 * coverSize k ≤ D ∧ 1000 * (D:ℝ)^2 ≤ A := by
  let t := Real.sqrt (A / Real.log A)
  have ha' : 0 < A := by linarith
  have hb' : 0 < Real.log A := by linarith
  have ht2 : t^2 * Real.log A = A := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hb'.ne']
  have ht : 2000000 ≤ t := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    rw [le_div_iff₀ hb']
    norm_num
    exact hbig
  have hta : t ≤ A := by
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
    nlinarith only [h,ht2,ha,ht]
  let k := ⌊t / 1000000⌋₊
  have hk : (k:ℝ) ≤ t/1000000 := Nat.floor_le (by linarith)
  have hk' : t/1000000 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk1 : (1:ℝ) ≤ k := by linarith
  have hkp : 0 < k := by exact_mod_cast hk1
  have hv : (↑(4*k:ℕ) : ℝ) ≤ A := by push_cast; linarith
  have hlog := Real.log_le_log (by positivity) hv
  have hk2 : 1000000000000*(k:ℝ)^2 ≤ t^2 := by
    have hl : 1000000*(k:ℝ) ≤ t := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) hl 2]
  have hcost : 1000000000000 * (coverSize k)^2 ≤ 3*A := by
    rw [coverSize,mul_pow,Real.sq_sqrt (by linarith [Real.log_natCast_nonneg (4*k)])]
    have hm := mul_le_mul hk2 (by linarith : 1 + 2 * Real.log (4*k:ℕ) ≤ 3 * Real.log A)
      (by linarith [Real.log_natCast_nonneg (4*k)]) (sq_nonneg t)
    linarith only [hm,ht2]
  let D := ⌈4000 * coverSize k⌉₊
  have hc1 := hk1.trans (coverSize_ge k)
  have hd : 4000 * coverSize k ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) < 4000 * coverSize k + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd2 : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  refine ⟨k,D,hkp,by linarith,by linarith,hd2,hd,?_⟩
  have hds := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D)
    (by linarith : (D:ℝ) ≤ 4001*coverSize k) 2
  linarith only [hds,hcost,ha]

lemma log_square_room {x : ℝ} (hx : 0 < x) (hl : 16 ≤ Real.log x) :
    (Real.log x)^2 ≤ x := by
  have h := Real.add_one_le_exp (Real.log x / 4)
  have h₁ : Real.exp (Real.log x / 4) ^ 2 = Real.exp (Real.log x / 2) := by
    rw [sq,← Real.exp_add]; congr 1; ring
  have h₂ : Real.log x ≤ Real.exp (Real.log x/2) := by
    rw [← h₁]
    nlinarith only [h,hl,Real.exp_pos (Real.log x / 4)]
  apply le_trans (pow_le_pow_left₀ (by linarith) h₂ 2)
  rw [sq,← Real.exp_add,add_halves,Real.exp_log hx]

/-- A quantitative empty stretch strictly longer than gapScale(X) / (3 · 10^9),
between the bounding positions n-d and n of each translated interval.
No representability at these two positions is required. -/
theorem rate_everywhere :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+X ∧ 0 < d ∧
      gapScale X / 3000000000 < d ∧ EmptyInterior n d := by
  let L := fun X : ℕ => Real.log X
  let Z := fun X : ℕ => ⌊L X / 512⌋₊
  have tl : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ta : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tl)
  have tz : Tendsto Z atTop atTop :=
    tendsto_nat_floor_atTop.comp (tl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  obtain ⟨P,hP⟩ := eventually_atTop.1 chebyshev_bound
  filter_upwards [eventually_gt_atTop (1:ℕ),tz.eventually (eventually_ge_atTop (P+1024)),
    tl.eventually (eventually_ge_atTop 16),tl.eventually (eventually_gt_atTop (2*Real.log 100)),
    tl.eventually (log_vanish 4096 (by norm_num)), ta.eventually (eventually_ge_atTop 16),
    (Real.tendsto_log_atTop.comp ta).eventually (eventually_ge_atTop 1),
    ta.eventually (log_vanish 4000000000000 (by norm_num))] with X hx hz0 hL h100 hroom hA hB hbig
  change 16 ≤ Real.log X at hL
  change 4096 * Real.log (Real.log X) ≤ Real.log X at hroom
  have hx' : 0 < (X:ℝ) := by positivity
  have hl : 1 < Real.log X := by linarith
  have hLL := Real.log_pos hl
  have ha : logThree X ≤ Real.log (Real.log X) := Real.log_le_self hLL.le
  obtain ⟨k,D,hk,hka,hklo,hd,hs,hcost⟩ := admissible_depth hA hB hbig
  obtain ⟨s,h⟩ := scales_vary hl hd hs hcost
  let z := Z X
  change P+1024 ≤ z at hz0
  have hz : 1024 ≤ z := by omega
  have hz' : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hlow : (z:ℝ) ≤ Real.log X / 512 := Nat.floor_le (by linarith)
  have hhi : Real.log X / 512 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hzoom : Real.log X ≤ 1024 * (z:ℝ) := by linarith
  have h4 : 4*k ≤ z := by
    have hu : (4:ℝ)*k ≤ z := by linarith only [hzoom,hka,ha,hroom]
    exact_mod_cast hu
  have hm : Real.log (modulus z) ≤ Real.log X / 8 := by
    linarith only [hlow,modulus_cost (hP z (by omega))]
  have hsize : 30*(k*z) ≤ X := by
    have h1 : (k:ℝ) ≤ Real.log X := by linarith
    have h2 : 30*(z:ℝ) ≤ Real.log X := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
    have : (30:ℝ)*((k:ℝ)*z) ≤ X := by
      linarith only [h3,log_square_room hx' hL]
    exact_mod_cast this
  have hll : Real.log (Real.log X) ≤ 2 * Real.log z := by
    have hsq : Real.log X ≤ (z:ℝ)^2 := by nlinarith only [hzoom,hz']
    have ht := Real.log_le_log (by linarith) hsq
    simpa only [Real.log_pow,Nat.cast_ofNat] using ht
  have hk' : 0 < coverSize k := lt_of_lt_of_le (by exact_mod_cast hk) (coverSize_ge k)
  let S := shortList z k
  have hc := shortList_cost hk (show 1 ≤ z by omega) (fun m hzm => hP m (by omega))
  have hcard : (S.card:ℝ) * Real.log (Real.log X) ≤ coverSize k * Real.log X := by
    calc
      _ ≤ (S.card:ℝ) * (2 * Real.log z) :=
        mul_le_mul_of_nonneg_left hll (by positivity)
      _ ≤ coverSize k * (64*z) := by unfold S; linarith only [hc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk'.le
  have hshifts : ∀ t ∈ S, (t:ℝ) ≤ coverSize k*Real.log X := by
    intro t ht
    have ht' : (t:ℝ) ≤ (k:ℝ)*z := by exact_mod_cast (mem_filter.mp ht).2.2.le
    exact ht'.trans (mul_le_mul (coverSize_ge k) (by linarith) (by positivity) hk'.le)
  intro y
  obtain ⟨n,hn,hn',hm',hcov⟩ := translated_scale y s S (modulus_odd z) h.depth
    (h.number_bound (modulus_pos z) hm) (h.modulus_bound (modulus_pos z) (by omega) rfl hm h100)
    (h.size_bound hk' hcard) (fun t ht => h.label_bound hk' (hshifts t ht))
  refine ⟨n,k*z,by omega,by omega,Nat.mul_pos hk (by omega),?_,?_⟩
  · unfold gapScale
    have h1 := mul_le_mul_of_nonneg_left hklo (show 0 ≤ Real.log X by linarith)
    have h2 := mul_le_mul_of_nonneg_left hzoom (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_pos (show 0 < (k:ℝ) by exact_mod_cast hk)
      (show 0 < (z:ℝ) by linarith)
    rw [Nat.cast_mul]
    linarith only [h1,h2,h3]
  · intro t ht
    by_cases he : t ∈ S
    · obtain ⟨q,hq,hq₁,hq₂⟩ := hcov t he
      exact once_obstruction hq hq₁ hq₂
    · exact shortList_small h4 hm' ht (by have := (mem_Ico.mp ht).2; omega) he

end Fixed
end ExactGaps
end

#print axioms ExactGaps.Fixed.rate_everywhere
