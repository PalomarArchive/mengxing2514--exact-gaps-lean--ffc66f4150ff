module

public import Erdos222.Supply
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Explicit constants in the small prime sieve, translated intervals and counts of distinct pairs. -/

section ExplicitWindows

open Finset Filter
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed

theorem linear_numeric (hd : Distribution) : LinearCover (1/17000) := by
  apply sharp_linear hd (by norm_num)
  linarith only [Real.log_two_lt_d9]

private theorem count_primes :
    ∀ᶠ z : ℕ in atTop, (z.primeCounting : ℝ) * Real.log z ≤ 7/5*z := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1/100) (by norm_num))
  filter_upwards [ht, eventually_gt_atTop 1] with z h hz
  simp only [Nat.floor_natCast] at h
  have hl : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hp : Real.log 4 < 139/100 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  exact ((le_div_iff₀ hl).mp h).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem shortList_strong {k z : ℕ} (hk : 0 < k) (hz : 1 ≤ z)
    (hc : ∀ m : ℕ, z ≤ m → (m.primeCounting : ℝ) * Real.log m ≤ 7/5*m) :
    ((shortList z k).card : ℝ) * Real.log z ≤ 56/5 * coverSize k * z := by
  let F := fun v : ℕ => ((range (4*k*z/v+1)).filter Nat.Prime).image
    (fun p => (p*v+1)/4)
  let V := oddNorms (4*k)
  have hcard : (shortList z k).card ≤ ∑ v ∈ V, (4*k*z/v).primeCounting := by
    apply le_trans (card_le_card (filter_subset _ (V.biUnion F)))
    apply le_trans card_biUnion_le
    refine sum_le_sum fun v _ => ?_
    have hp : ((range (4*k*z/v+1)).filter Nat.Prime).card = (4*k*z/v).primeCounting :=
      (Nat.count_eq_card_filter_range Nat.Prime _).symm
    exact card_image_le.trans hp.le
  have hcard' : ((shortList z k).card : ℝ) ≤ ∑ v ∈ V, ((4*k*z/v).primeCounting:ℝ) := by
    exact_mod_cast hcard
  have hterm (v : ℕ) (hv : v ∈ V) :
      ((4*k*z/v).primeCounting:ℝ) * Real.log z ≤
      (28/5*k*z:ℝ) * (1/(v:ℝ)) := by
    obtain ⟨hv₁,hv₂⟩ := (mem_oddNorms.mp hv).1
    have hlo : z ≤ 4*k*z/v := (Nat.le_div_iff_mul_le hv₁).mpr
      (by rw [mul_comm z v]; exact Nat.mul_le_mul_right _ hv₂)
    have hlog := Real.log_le_log (by positivity : 0 < (z:ℝ))
      (by exact_mod_cast hlo : (z:ℝ) ≤ ((4*k*z/v:ℕ):ℝ))
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (4*k*z/v).primeCounting)
      _ ≤ _ := hc _ hlo
      _ ≤ 7/5 * (↑(4*k*z:ℕ) / (v:ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
      _ = _ := by push_cast; ring
  calc
    _ ≤ (∑ v ∈ V, ((4*k*z/v).primeCounting:ℝ)) * Real.log z :=
          mul_le_mul_of_nonneg_right hcard' (Real.log_natCast_nonneg _)
    _ = _ := sum_mul _ _ _
    _ ≤ ∑ v ∈ V, (28/5*k*z:ℝ) * (1/(v:ℝ)) := sum_le_sum hterm
    _ = (28/5*k*z:ℝ) * (∑ v ∈ V, 1/(v:ℝ)) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (oddNorms_harmonic (by omega : 0 < 4*k))
      (show (0:ℝ) ≤ 28/5*k*z by positivity)
    _ = _ := by unfold coverSize; ring

/-- Round down the multiplier of the small-prime cutoff, retaining the
factor 3/2 in the upper bound for the cost of the remaining shifts. -/
private lemma sharp_length {A : ℝ} (hl : 4 ≤ Real.log A)
    (hbig : 50000 * Real.log A ≤ A) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ A ∧ coverSize k ≤ 3 * A / 1150 ∧
      A / Real.sqrt (Real.log A) ≤ 584 * k := by
  let u := Real.sqrt (Real.log A)
  have hu : 1 ≤ u :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hu' : 0 < u := by linarith
  have hlu : u ≤ Real.log A :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  let t := A / u
  have ht : 50000 ≤ t := (le_div_iff₀ hu').mpr (by linarith only [hbig,hlu])
  let k := ⌊t / 575⌋₊
  have hk : (k : ℝ) ≤ t / 575 := Nat.floor_le (by linarith)
  have hk' : t / 575 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkp : 0 < k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hcost : 575 * (k : ℝ) * u ≤ A :=
    (le_div_iff₀ hu').mp (by change 575 * (k : ℝ) ≤ t; linarith)
  have hkA : 575 * (k : ℝ) ≤ A :=
    (le_mul_of_one_le_right (by positivity) hu).trans hcost
  have hv : ((4*k : ℕ) : ℝ) ≤ A := by push_cast; linarith
  have hlog := Real.log_le_log (by positivity) hv
  have hs : Real.sqrt (1 + 2 * Real.log (4*k : ℕ)) ≤ 3 / 2 * u := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold u
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  refine ⟨k,hkp,by linarith,?_,by change t ≤ 584 * (k : ℝ); linarith⟩
  unfold coverSize
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k), hcost]

/-- The explicit translated empty interval obtained at a linear cover
budget of 1/17000. -/
theorem explicit_everywhere (hcov : LinearCover (1/17000)) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+X ∧ 0 < d ∧
      fullScale X / 299600 < d ∧ EmptyInterior n d := by
  let L := fun X : ℕ => Real.log X
  let Z := fun X : ℕ => ⌊L X / 512⌋₊
  have tl : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ta : Tendsto (fun X : ℕ => logThree X) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tl)
  have tz : Tendsto Z atTop atTop :=
    tendsto_nat_floor_atTop.comp (tl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have tzlog : Tendsto (fun X : ℕ => Real.log (Z X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tz)
  obtain ⟨P,hP⟩ := eventually_atTop.1 count_primes
  unfold LinearCover at hcov
  filter_upwards [hcov, eventually_gt_atTop (1:ℕ),tz.eventually (eventually_ge_atTop (P+1024)),
    tl.eventually (eventually_ge_atTop 16), tl.eventually (log_vanish 4096 (by norm_num)),
    ta.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp ta).eventually (eventually_ge_atTop 4),
    ta.eventually (log_vanish 50000 (by norm_num)),
    tzlog.eventually (eventually_ge_atTop (50 * Real.log 513))]
    with X hav hx hz0 hL hroom hA hB hbig hzlog
  change 16 ≤ Real.log X at hL
  change 4096 * Real.log (Real.log X) ≤ Real.log X at hroom
  have hx' : 0 < (X:ℝ) := by positivity
  have hl : 1 < Real.log X := by linarith
  have hLL := Real.log_pos hl
  have ha : logThree X ≤ Real.log (Real.log X) := Real.log_le_self hLL.le
  obtain ⟨k,hk,hka,hsizek,hklo⟩ := sharp_length hB hbig
  let z := Z X
  change P+1024 ≤ z at hz0
  have hz : 1024 ≤ z := by omega
  have hz' : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hlow : (z:ℝ) ≤ Real.log X / 512 := Nat.floor_le (by linarith)
  have hhi : Real.log X / 512 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hzoom : Real.log X ≤ 513 * (z:ℝ) := by linarith
  have h4 : 4*k ≤ z := by
    have hu : (4:ℝ)*k ≤ z := by linarith only [hzoom,hka,ha,hroom]
    exact_mod_cast hu
  have hm : Real.log (modulus z) ≤ Real.log X / 8 := by
    linarith only [hlow,modulus_cost (z := z) (by linarith [hP z (by omega),Nat.cast_nonneg (α := ℝ) z])]
  have hsize : 30*(k*z) ≤ X := by
    have h1 : (k:ℝ) ≤ Real.log X := by linarith
    have h2 : 30*(z:ℝ) ≤ Real.log X := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
    have : (30:ℝ)*((k:ℝ)*z) ≤ X := by
      linarith only [h3,log_square_room hx' hL]
    exact_mod_cast this
  have hll : Real.log (Real.log X) ≤ 51 / 50 * Real.log z := by
    change 50 * Real.log 513 ≤ Real.log z at hzlog
    have ht := Real.log_le_log (by linarith) hzoom
    rw [Real.log_mul (by norm_num) (by linarith : (z : ℝ) ≠ 0)] at ht
    linarith only [hzlog,ht]
  have hk' : 0 < coverSize k := lt_of_lt_of_le (by exact_mod_cast hk) (coverSize_ge k)
  let S := shortList z k
  have hc := shortList_strong hk (show 1 ≤ z by omega) (fun m hzm => hP m (by omega))
  have hbudget : 1428 / 125 * coverSize k * z ≤ 1 / 17000 * logThree X * Real.log X := by
    have hp := mul_le_mul hsizek hlow (Nat.cast_nonneg _) (hk'.le.trans hsizek)
    have hpos : 0 < logThree X * Real.log X := mul_pos hA (by linarith)
    linarith only [hp,hpos]
  have hcard : (S.card:ℝ) * Real.log (Real.log X) ≤ 1 / 17000 * logThree X * Real.log X := by
    refine le_trans (mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg _)) (le_trans ?_ hbudget)
    unfold S
    linarith only [hc]
  have hshifts : ∀ t ∈ S, (t:ℝ) ≤ 1 / 17000 * logThree X * Real.log X := by
    intro t ht
    have ht' : (t:ℝ) ≤ (k:ℝ)*z := by exact_mod_cast (mem_filter.mp ht).2.2.le
    have hkc : (k:ℝ) ≤ 1428 / 125 * coverSize k := by linarith only [coverSize_ge k,hk']
    exact ht'.trans ((mul_le_mul_of_nonneg_right hkc (Nat.cast_nonneg _)).trans hbudget)
  intro y
  obtain ⟨n,hn,hn',hm',hcov'⟩ := hav y (modulus z) (modulus_odd z) hm S
    (fun t ht => ⟨(mem_filter.mp ht).2.1, hshifts t ht⟩) hcard
  refine ⟨n,k*z,by omega,by omega,Nat.mul_pos hk (by omega),?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hklo (show 0 ≤ Real.log X by linarith)
    have h2 := mul_le_mul_of_nonneg_left hzoom (Nat.cast_nonneg (α := ℝ) k)
    have h3 := mul_pos (show 0 < (k:ℝ) by exact_mod_cast hk)
      (show 0 < (z:ℝ) by linarith)
    rw [Nat.cast_mul]
    rw [fullScale,mul_div_assoc]
    linarith only [h1,h2,h3]
  · intro t ht
    by_cases he : t ∈ S
    · obtain ⟨q,hq,hq₁,hq₂⟩ := hcov' t he
      exact once_obstruction hq hq₁ hq₂
    · exact shortList_small h4 hm' ht (by have := (mem_Ico.mp ht).2; omega) he

end ExactGaps.Fast
end

end ExplicitWindows

section PowerCount

open Finset
noncomputable section
namespace ExactGaps.Fast
open ExactGaps.Fixed

/-- Windows of length W^k allow at most W^k distinct anchors for any gap.
Use W^(r+k) split primes to retain at least W^r distinct consecutive pairs. -/
theorem power_count {r k W : ℕ} {X T : ℝ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hw : 100*(r+k+4) ≤ W) (hl : 256 ≤ Real.log W)
    (hx : (W:ℝ)^(r+k+6) ≤ X) (hx' : X ≤ (W:ℝ)^(r+k+7))
    (holes : ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+W^k ∧ 0 < d ∧ T < d ∧ EmptyInterior n d) :
    W^r ≤ (longPairs X T).card := by
  classical
  let N := ⌊X⌋₊
  let P := splitBin (W^(r+k+2)) (W^(r+k+4))
  have hwp : 0 < W := by omega
  have hw2 : 10000 ≤ W^2 := by nlinarith [show 100 ≤ W by omega]
  have hN : W^(r+k+6) ≤ N := Nat.le_floor (by push_cast; exact hx)
  have h0 : 0 ≤ X := le_trans (by positivity) hx
  have hN' : N ≤ W^(r+k+7) := by exact_mod_cast (Nat.floor_le h0).trans hx'
  have ht : 10000*W^k ≤ N := by
    apply le_trans (Nat.mul_le_mul_right _ hw2)
    rw [←pow_add]
    exact (Nat.pow_le_pow_right hwp (by omega : 2+k ≤ r+k+6)).trans hN
  have hwin : 0 < W^k := pow_pos hwp k
  have hbig : 10000 ≤ N := by omega
  have hp (p : ↥P) : SplitPrime p.val := (splitBin_mem.mp p.property).2
  have hps (p : ↥P) : 10000 * p.val ≤ N := by
    have ha := (splitBin_mem.mp p.property).1.2
    apply le_trans (Nat.mul_le_mul hw2 ha)
    rw [←pow_add]
    exact (Nat.pow_le_pow_right hwp (by omega : 2 + (r+k+4) ≤ r+k+6)).trans hN
  have hi : Function.Injective (fun p : ↥P => anchor N p.val) := by
    intro p q he
    by_contra hpq
    have hpq' : N ≤ p.val * q.val := by
      have hp' := (splitBin_mem.mp p.property).1.1.le
      have hq' := (splitBin_mem.mp q.property).1.1.le
      apply le_trans _ (Nat.mul_le_mul hp' hq')
      rw [←pow_add]
      exact hN'.trans (Nat.pow_le_pow_right hwp (by omega))
    exact anchor_ne (hp p) (hp q) (hps p) (hps q) hpq' (fun e => hpq (Subtype.ext e)) he
  let y := fun p : ↥P => anchor N p.val
  have choose_pair (p : ↥P) :
      ∃ a b : ℕ, N < 2*a ∧ b < N ∧ Gap a b ∧ T < (b:ℝ)-a ∧
         y p ≤ a ∧ a < y p+W^k := by
    obtain ⟨h₁,h₂,_,hs⟩ := anchor_spec (hp p) (hps p)
    exact from_anchor (by omega) hbig h₁ h₂ hs (holes (y p))
  choose a b ha hb hg hd hy hy' using choose_pair
  let f := fun p : ↥P => (a p,b p)
  have hmap : ∀ p ∈ (univ : Finset ↥P), f p ∈ longPairs X T := by
    intro p _
    have hal : X < ((2*a p:ℕ):ℝ) := (Nat.floor_lt h0).mp (ha p)
    have hbl : (b p:ℝ) < (⌊X⌋₊:ℝ) := by exact_mod_cast hb p
    push_cast at hal
    exact mem_longPairs.mpr ⟨by linarith only [hal],hbl.trans_le (Nat.floor_le h0),hg p,hd p⟩
  have hfib (z : ℕ × ℕ) (_ : z ∈ longPairs X T) :
      (univ.filter (fun p : ↥P => f p = z)).card ≤ W^k := by
    let B := univ.filter (fun p : ↥P => f p = z)
    have hz (p : ↥P) (h : p ∈ B) : y p ≤ z.1 ∧ z.1 < y p+W^k := by
      rw [← (mem_filter.mp h).2]
      exact ⟨hy p,hy' p⟩
    rw [← card_range (W^k)]
    apply card_le_card_of_injOn (fun p : ↥P => z.1 - y p)
    · intro p h
      apply mem_range.mpr
      change z.1 - y p < W^k
      have := hz p h
      omega
    · intro p h q h' he
      apply hi
      change y p = y q
      change z.1 - y p = z.1 - y q at he
      have := (hz p h).1
      have := (hz q h').1
      omega
  have hcount := card_le_mul_card_image_of_maps_to hmap (W^k) hfib
  rw [card_univ,Fintype.card_coe] at hcount
  have hresult : W^(r+k) ≤ W^k * (longPairs X T).card :=
    (manySplit (by omega : 2 ≤ r+k) hw hl).trans hcount
  rw [pow_add, Nat.mul_comm (W^r) (W^k)] at hresult
  exact Nat.le_of_mul_le_mul_left hresult hwin

end ExactGaps.Fast
end

end PowerCount

section PowerLift

open Finset Filter
noncomputable section
namespace ExactGaps.Fast

/-- Comparing the scale between the ambient interval and a smaller
power window. The logarithm in the denominator is monotone. -/
private lemma compare_power {X Y a k ε β c : ℝ} (ha : 1 ≤ a) (hk : 2 ≤ k)
    (hε : 0 < ε) (hβ : 0 < β) (hc : 0 < c) (hY : 1 < Y)
    (h₁ : Real.log Y ≤ Real.log X) (h₂ : Real.log X ≤ a * Real.log Y)
    (hb : Real.log a ≤ Real.log (Real.log Y)) (hA : k ≤ logThree Y)
    (hj : 0 < Real.log (Real.log Y))
    (hscale : β * ε * a * (k+1) ≤ c*k) :
    β * ε * fullScale X ≤ c * fullScale Y := by
  have hp := Real.log_pos hY
  have hap : 0 < a := by linarith
  have hl := Real.log_le_log hp h₁
  have hu := Real.log_le_log (hp.trans_le h₁) h₂
  rw [Real.log_mul hap.ne' hp.ne'] at hu
  have ht : logThree Y ≤ logThree X := Real.log_le_log hj hl
  have htx : logThree X ≤ logThree Y + 1 := by
    have ht' := Real.log_le_log (hj.trans_le hl)
      (by linarith : Real.log (Real.log X) ≤ 2 * Real.log (Real.log Y))
    rw [Real.log_mul (by norm_num) hj.ne'] at ht'
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold logThree at *
    linarith
  have hwa : 0 < logThree Y := by linarith
  have hwb : 0 < Real.log (logThree Y) := Real.log_pos (by linarith)
  unfold fullScale
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (Real.sqrt_le_sqrt (Real.log_le_log hwa ht))
  have hcost : β * ε * a * (logThree Y+1) ≤ c * logThree Y := by
    have hg : β * ε * a ≤ c := by
      apply le_of_mul_le_mul_right _ (show 0 < k by linarith)
      linarith only [hscale,mul_pos (mul_pos hβ hε) hap]
    linarith only [hscale,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hA)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₂ htx (hwa.le.trans ht) (by positivity)) (mul_pos hβ hε).le)
  linarith only [mul_le_mul_of_nonneg_left hcost hp.le]

private lemma choose_powers {β c ε : ℝ} (hβ : 0 < β) (hlt : β < c)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ k r : ℕ, 2 ≤ k ∧ 2 ≤ r ∧ (k : ℝ) + 7 ≤ ε * ((r:ℝ)+k+7) ∧
      β * ε * (((r:ℝ)+k+7) / k) * ((k:ℝ)+1) ≤ c*k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (21*β/(c-β)))
  have hkp := (le_max_left _ _).trans hk.le
  have hkp' : 2 ≤ k := by exact_mod_cast hkp
  have hkβ : 21*β ≤ (k:ℝ) * (c-β) :=
    (div_le_iff₀ (by linarith : 0 < c-β)).mp ((le_max_right _ _).trans hk.le)
  let t := ⌈((k:ℝ)+7)/ε⌉₊
  have hlo : (k:ℝ)+7 ≤ (t:ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have hhi : ((t:ℝ)-1)*ε ≤ (k:ℝ)+7 := by
    have h : (t:ℝ) < ((k:ℝ)+7)/ε + 1 := Nat.ceil_lt_add_one (by positivity)
    exact ((lt_div_iff₀ hε).mp (by linarith)).le
  have ht : k+7 ≤ t := by
    have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t) h1
    exact_mod_cast (show (k:ℝ)+7 ≤ t by linarith)
  let r := t+2-(k+7)
  have heq : (r:ℝ)+k+7 = (t:ℝ)+2 := by exact_mod_cast (show r+k+7 = t+2 by omega)
  refine ⟨k,r,hkp',by omega,?_,?_⟩
  · rw [heq]
    linarith
  rw [heq,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  have hp : ε * ((t:ℝ)+2) ≤ (k:ℝ)+10 := by linarith
  calc
    _ = β * (ε * ((t:ℝ)+2)) * ((k:ℝ)+1) := by ring
    _ ≤ β * ((k:ℝ)+10) * ((k:ℝ)+1) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hkβ (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_left hkp hβ.le, hβ]

/-- A bound available uniformly in every translated interval gives
a multiplicity bound without a fixed loss in the coefficient. -/
theorem count_from_windows {β c : ℝ} (hβ : 0 < β) (hlt : β < c)
    (windows : ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ,
      y+d ≤ n ∧ n < y+Y ∧ 0 < d ∧ c * fullScale Y < d ∧ EmptyInterior n d)
    (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1-ε) ≤ (longPairs X (β * ε * fullScale X)).card := by
  obtain ⟨k,r,hk,hr,her,hscale⟩ := choose_powers hβ hlt hε h1
  let R := r+k+6
  have hrp : 0 < R := by unfold R; omega
  have hrp' : 0 < (R:ℝ) := by exact_mod_cast hrp
  let W := fun X : ℝ => ⌊Real.exp (Real.log X / R)⌋₊
  let Y := fun X => W X ^ k
  let a := ((r:ℝ)+k+7)/k
  have hkp : 0 < (k:ℝ) := by positivity
  have ha : 1 ≤ a := (one_le_div hkp).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have tw : Tendsto W atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_div_const hrp'))
  have ty : Tendsto Y atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_self_pow (by omega : k ≠ 0) (W X)) tw
  have tl : Tendsto (fun X : ℝ => Real.log (W X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tw)
  have tj : Tendsto (fun X : ℝ => Real.log (Real.log (Y X))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ty))
  have ta := Real.tendsto_log_atTop.comp tj
  filter_upwards [eventually_gt_atTop (1:ℝ), tw.eventually (eventually_ge_atTop (2*R)),
    tw.eventually (eventually_ge_atTop (100*(r+k+4))),
    tl.eventually (eventually_ge_atTop 256), ty.eventually windows,
    tj.eventually (eventually_ge_atTop (Real.log a)),
    ta.eventually (eventually_ge_atTop (k:ℝ)),tj.eventually (eventually_gt_atTop 0),
    ty.eventually (eventually_gt_atTop 1)] with X hX hw' hw hlog hempty hbj hA hj hY
  have hx : 0 < X := by linarith
  have hw0 : 2 ≤ (W X : ℝ) := by exact_mod_cast (by omega : 2 ≤ W X)
  have hw1 : 0 < (W X : ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := Fixed.power_window hrp hx hw' rfl
  have h₃ : X ≤ (W X:ℝ)^(r+k+7) := by
    rw [show r+k+7 = R+1 by unfold R; omega, pow_succ']
    exact h₂.trans (mul_le_mul_of_nonneg_right hw0 (by positivity))
  have hhi : Real.log X ≤ ((r:ℝ)+k+7)*Real.log (W X) := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using Real.log_le_log hx h₃
  have hYp : 1 < (Y X : ℝ) := by exact_mod_cast hY
  have hlo : Real.log (Y X) ≤ Real.log X := by
    apply Real.log_le_log (by linarith : 0 < (Y X:ℝ))
    rw [show (Y X : ℝ) = (W X:ℝ)^k by simp [Y]]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ (W X:ℝ)) (show k ≤ R by unfold R; omega)).trans h₁
  have hhi' : Real.log X ≤ a * Real.log (Y X) := by
    unfold Y a
    rw [Nat.cast_pow,Real.log_pow,← mul_assoc,div_mul_cancel₀ _ hkp.ne']
    exact hhi
  have ht := compare_power ha (by exact_mod_cast hk : (2:ℝ) ≤ k)
    hε hβ (hβ.trans hlt) hYp hlo hhi' hbj hA hj hscale
  have holes (y : ℕ) : ∃ n d : ℕ, y+d ≤ n ∧ n < y+W X^k ∧ 0 < d ∧
      β * ε * fullScale X < d ∧ EmptyInterior n d := by
    obtain ⟨n,d,h1,h2,h3,h4,h5⟩ := hempty y
    exact ⟨n,d,h1,h2,h3,ht.trans_lt h4,h5⟩
  have hcount := power_count hr (by omega : 1 ≤ k) hw hlog h₁ h₃ holes
  have hupper : X ^ (1-ε) ≤ (W X:ℝ)^r := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (pow_pos hw1 _)).mp
    rw [Real.log_rpow hx,Real.log_pow]
    have hlogw : 0 ≤ Real.log (W X) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_right her hlogw]
  exact hupper.trans (by exact_mod_cast hcount)

end ExactGaps.Fast
end

end PowerLift
