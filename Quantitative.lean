module

public import GrowingGaps
public import GapCount

@[expose] public section

open Finset Filter
noncomputable section
namespace ExactGaps

lemma scale_compare {X W a : ℝ} (ha : 1 ≤ a) (hW : 1 < W)
    (h₁ : Real.log W ≤ Real.log X) (h₂ : Real.log X ≤ a * Real.log W)
    (hb : Real.log a ≤ Real.log (Real.log W)) (hA : 2 ≤ logThree W)
    (hj : 0 < Real.log (Real.log W)) :
    gapScale X ≤ 2 * a * gapScale W := by
  have hp := Real.log_pos hW
  have hap : 0 < a := by linarith
  have hl := Real.log_le_log hp h₁
  have hu := Real.log_le_log (hp.trans_le h₁) h₂
  rw [Real.log_mul hap.ne' hp.ne'] at hu
  have ht : logThree W ≤ logThree X := Real.log_le_log hj hl
  have htx : logThree X ≤ 2 * logThree W := by
    have ht' := Real.log_le_log (hj.trans_le hl)
      (by linarith : Real.log (Real.log X) ≤ 2 * Real.log (Real.log W))
    rw [Real.log_mul (by norm_num) hj.ne'] at ht'
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold logThree at *
    linarith
  have hwa : 0 < logThree W := by linarith
  have hwb : 0 < Real.log (logThree W) := Real.log_pos (by linarith)
  have hfrac : logThree X / Real.log (logThree X) ≤
      4 * (logThree W / Real.log (logThree W)) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith) hwb (Real.log_le_log hwa ht)
  have hr : Real.sqrt (logThree X / Real.log (logThree X)) ≤
      2 * Real.sqrt (logThree W / Real.log (logThree W)) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by norm_num; exact hfrac⟩
  unfold gapScale
  exact (mul_le_mul h₂ hr (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

/-- A uniform count for a growing logarithmic multiplier. -/
theorem many_quantitative (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (1 - ε) ≤ (longPairs X (ε * gapScale X / 120000000000)).card := by
  let r := ⌈8/ε⌉₊
  have hr : 8/ε ≤ (r:ℝ) := Nat.le_ceil _
  have her : 8 ≤ (r:ℝ) * ε := (div_le_iff₀ hε).mp hr
  have hr2 : 2 ≤ r := by
    have h := mul_le_mul_of_nonneg_left hε' (Nat.cast_nonneg (α := ℝ) r)
    exact_mod_cast (show (2:ℝ) ≤ r by linarith)
  have hru : (r:ℝ) < 8/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hru' : ((r:ℝ)+8) * ε ≤ 20 := by
    have h := (lt_div_iff₀ hε).mp (show (r:ℝ)-1 < 8/ε by linarith)
    linarith
  let R := r+7
  have hrp : 0 < R := by unfold R; omega
  have hrp' : 0 < (R:ℝ) := by exact_mod_cast hrp
  let W := fun X : ℝ => ⌊Real.exp (Real.log X / R)⌋₊
  have tw : Tendsto W atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_div_const hrp'))
  have tl : Tendsto (fun X : ℝ => Real.log (W X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tw)
  have tj := Real.tendsto_log_atTop.comp tl
  have ta := Real.tendsto_log_atTop.comp tj
  filter_upwards [eventually_gt_atTop (1:ℝ), tw.eventually (eventually_ge_atTop (2*R)),
    tw.eventually (eventually_ge_atTop (100*(r+1+4))),
    tl.eventually (eventually_ge_atTop 256), tw.eventually Fixed.rate_everywhere,
    tj.eventually (eventually_ge_atTop (Real.log ((r:ℝ)+8))),
    ta.eventually (eventually_ge_atTop 2),tj.eventually (eventually_gt_atTop 0)]
    with X hX hw' hw hlog hempty hbj ha hj
  have hx : 0 < X := by linarith
  have hw0 : 2 ≤ (W X : ℝ) := by exact_mod_cast (by omega : 2 ≤ W X)
  have hw1 : 0 < (W X : ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := Fixed.power_window hrp hx hw' rfl
  have h₃ : X ≤ (W X:ℝ)^(r+8) := by
    rw [show r+8 = R+1 by unfold R; omega, pow_succ']
    exact h₂.trans (mul_le_mul_of_nonneg_right hw0 (by positivity))
  have hlo : ((r:ℝ)+7)*Real.log (W X) ≤ Real.log X := by
    simpa only [R,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using
      Real.log_le_log (pow_pos hw1 R) h₁
  have hhi : Real.log X ≤ ((r:ℝ)+8)*Real.log (W X) := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using Real.log_le_log hx h₃
  change 256 ≤ Real.log (W X) at hlog
  have hwlarge : Real.log (W X) ≤ Real.log X := by
    have h₀ : 0 ≤ Real.log (W X) := by linarith
    nlinarith only [hlo,h₀,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h₀]
  have hs := scale_compare (by linarith [Nat.cast_nonneg (α := ℝ) r] : 1 ≤ (r:ℝ)+8)
    (by linarith : 1 < (W X:ℝ)) hwlarge hhi hbj ha hj
  have hgp : 0 ≤ gapScale (W X) := mul_nonneg (by linarith : 0 ≤ Real.log (W X)) (Real.sqrt_nonneg _)
  have ht : ε * gapScale X / 120000000000 ≤ gapScale (W X) / 3000000000 := by
    linarith only [mul_le_mul_of_nonneg_left hs hε.le,
      mul_le_mul_of_nonneg_right hru' hgp]
  have holes (y : ℕ) : ∃ n d : ℕ, y+d ≤ n ∧ n < y+W X ∧ 0 < d ∧
      ε * gapScale X / 120000000000 < d ∧ EmptyInterior n d := by
    obtain ⟨n,d,h1,h2,h3,h4,h5⟩ := hempty y
    exact ⟨n,d,h1,h2,h3,ht.trans_lt h4,h5⟩
  have hcount := Fixed.count_finite hr2 hw hlog h₁ h₃ holes
  have hupper : X ^ (1-ε) ≤ (W X:ℝ)^r := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (pow_pos hw1 _)).mp
    rw [Real.log_rpow hx,Real.log_pow]
    have hlogw : 0 ≤ Real.log (W X) := by linarith
    have hεr : 8 ≤ ((r:ℝ)+7) * ε := by linarith
    linarith only [hhi,mul_le_mul_of_nonneg_right hεr hlogw,
      mul_le_mul_of_nonneg_left hlo hε.le]
  exact hupper.trans (by exact_mod_cast hcount)


theorem maximum_quantitative :
    ∀ᶠ X : ℝ in atTop, gapScale X / 120000000000 < (maxGapReal X:ℝ) := by
  filter_upwards [many_quantitative 1 zero_lt_one le_rfl] with X h
  rw [sub_self, Real.rpow_zero, one_mul] at h
  have hp : 1 ≤ (longPairs X (gapScale X / 120000000000)).card := by exact_mod_cast h
  obtain ⟨⟨a,b⟩,hm⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,hb,hg,hd⟩ := mem_longPairs.mp hm
  have hle : b-a ≤ maxGapReal X :=
    Finset.le_sup (f := fun p : ℕ × ℕ => p.2 - p.1) (b := (a,b))
      (mem_realPairs.mpr ⟨ha,hb,hg⟩)
  have hbc : (b:ℝ) - a ≤ maxGapReal X := by
    rw [← Nat.cast_sub hg.1.le]
    exact_mod_cast hle
  exact hd.trans_le hbc

end ExactGaps
end

#print axioms ExactGaps.many_quantitative
#print axioms ExactGaps.maximum_quantitative
