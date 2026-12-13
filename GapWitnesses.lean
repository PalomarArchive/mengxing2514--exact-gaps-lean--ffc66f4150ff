module

public import FixedCover

@[expose] public section

/-!
Dyadic gaps with real cutoffs and integer coordinates.
The input is ExactGaps.superlog from FixedCover.lean.
-/

open Finset Filter
noncomputable section
namespace ExactGaps

/-- The integer-coordinate version of the two-square predicate. -/
def TwoSquaresZ (n : ℕ) : Prop := ∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2

theorem twoSquaresZ_iff (n : ℕ) : TwoSquaresZ n ↔ TwoSquares n := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have e : (n : ℤ) = (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_pow_two, Int.natAbs_pow_two]
      exact h
    exact_mod_cast e
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,by exact_mod_cast h⟩

/-- The actual set of consecutive pairs in the open interval (X/2,X). -/
def realPairs (X : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (⌊X⌋₊+1)) ×ˢ (range (⌊X⌋₊+1))).filter fun p =>
    X / 2 < (p.1 : ℝ) ∧ (p.2 : ℝ) < X ∧ Gap p.1 p.2

theorem mem_realPairs {X : ℝ} {a b : ℕ} :
    (a,b) ∈ realPairs X ↔ X / 2 < (a : ℝ) ∧ (b : ℝ) < X ∧ Gap a b := by
  classical
  unfold realPairs
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_, hb, hg⟩
  have h : b ≤ ⌊X⌋₊ := Nat.le_floor hb.le
  exact mem_product.mpr ⟨mem_range.mpr (by have := hg.1; omega),
    mem_range.mpr (by omega)⟩

def maxGapReal (X : ℝ) : ℕ := (realPairs X).sup fun p => p.2 - p.1

theorem nat_gap_le_real {X : ℝ} (hX : 0 ≤ X) : maxGap ⌊X⌋₊ ≤ maxGapReal X := by
  classical
  unfold maxGap maxGapReal
  apply Finset.sup_le
  rintro ⟨a,b⟩ hp
  obtain ⟨hm,ha,hg⟩ := mem_filter.mp hp
  have hb : b < ⌊X⌋₊ := mem_range.mp (mem_product.mp hm).2
  have hac : X < ((2*a:ℕ) : ℝ) := (Nat.floor_lt hX).mp ha
  push_cast at hac
  have hbc : (b:ℝ) < (⌊X⌋₊:ℝ) := by exact_mod_cast hb
  exact Finset.le_sup (b := (a,b)) (f := fun p : ℕ × ℕ => p.2 - p.1)
    (mem_realPairs.mpr ⟨by linarith,hbc.trans_le (Nat.floor_le hX),hg⟩)

/-- For every real C the bound holds for every sufficiently large real X. -/
theorem real_eventual_gap (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X < (maxGapReal X : ℝ) := by
  have h := (superlog.eventually (eventually_gt_atTop (2 * max C 0)))
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually h,
    eventually_ge_atTop (4 : ℝ)] with X hX hx
  have h0 : 0 ≤ X := by linarith
  have h1 := Nat.lt_floor_add_one X
  have h2 : 2 ≤ (⌊X⌋₊ : ℝ) := by linarith
  have hlog : 0 < Real.log (⌊X⌋₊ : ℝ) := Real.log_pos (by linarith)
  have h3 : Real.log X ≤ 2 * Real.log (⌊X⌋₊ : ℝ) := by
    have g := Real.log_le_log (by linarith : 0 < X)
      (by nlinarith : X ≤ (⌊X⌋₊ : ℝ)^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using g
  have hg : 2 * max C 0 * Real.log (⌊X⌋₊ : ℝ) < (maxGap ⌊X⌋₊ : ℝ) :=
    (lt_div_iff₀ hlog).mp hX
  calc
    _ ≤ max C 0 * Real.log X := mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by linarith))
    _ ≤ max C 0 * (2 * Real.log (⌊X⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    _ = 2 * max C 0 * Real.log (⌊X⌋₊ : ℝ) := by ring
    _ < (maxGap ⌊X⌋₊ : ℝ) := hg
    _ ≤ _ := by exact_mod_cast nat_gap_le_real h0

theorem superlog_real :
    Tendsto (fun X : ℝ => (maxGapReal X : ℝ) / Real.log X) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [real_eventual_gap C, eventually_gt_atTop (1:ℝ)] with X h h1
  exact ((lt_div_iff₀ (Real.log_pos h1)).mpr h).le

/-- Explicit consecutive endpoints. This statement uses no project-specific
predicates or implicit maximum and allows arbitrary integer coordinates. -/
theorem erdos222_superlog (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, X/2 < (a:ℝ) ∧ a < b ∧ (b:ℝ) < X ∧
      (∃ i j : ℤ, (a:ℤ) = i^2 + j^2) ∧
      (∃ i j : ℤ, (b:ℤ) = i^2 + j^2) ∧
      (∀ m : ℕ, a < m → m < b → ∀ i j : ℤ, (m:ℤ) ≠ i^2 + j^2) ∧
      C * Real.log X < (b:ℝ) - (a:ℝ) := by
  filter_upwards [real_eventual_gap C, real_eventual_gap 0] with X hg hp
  rw [zero_mul] at hp
  have h : 0 < maxGapReal X := by exact_mod_cast hp
  unfold maxGapReal at h
  obtain ⟨p,hp',_⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨⟨a,b⟩,hm,he⟩ := Finset.exists_mem_eq_sup (realPairs X) ⟨p,hp'⟩
    (fun p => p.2 - p.1)
  obtain ⟨ha,hb,hab,haS,hbS,hh⟩ := mem_realPairs.mp hm
  refine ⟨a,b,ha,hab,hb,(twoSquaresZ_iff a).mpr haS,(twoSquaresZ_iff b).mpr hbS,?_,?_⟩
  · exact fun m hm₁ hm₂ i j hij => hh m hm₁ hm₂ ((twoSquaresZ_iff m).mp ⟨i,j,hij⟩)
  · have hdist : maxGapReal X = b-a := he
    rwa [hdist,Nat.cast_sub hab.le] at hg

end ExactGaps
end

#print axioms ExactGaps.superlog_real
#print axioms ExactGaps.erdos222_superlog
