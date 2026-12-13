module

public import Erdos222.Distribution
public import Erdos222.Windows

@[expose] public section

/-!
# Long gaps between consecutive sums of two squares

All constants in this file are absolute. The size threshold for the count may
depend on ε. The endpoints are distinct values, without representation weights.
-/
open Filter Finset
noncomputable section

namespace ExactGaps
open Fast

/-- Covering a list with a budget linear in the third iterated logarithm. -/
theorem linear_cover_numeric : Fast.LinearCover (1/17000) :=
  Fast.linear_numeric Fast.distribution

/-- In every translated window of sufficient length, place a long empty interior. -/
theorem uniform_windows :
    ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+Y ∧ 0 < d ∧
      fullScale Y / 299600 < d ∧ EmptyInterior n d :=
  Fast.explicit_everywhere linear_cover_numeric

/-- Count distinct pairs for all sufficiently large real cutoffs. -/
theorem many_full_rate (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1-ε) ≤ (longPairs X (ε * fullScale X / 300000)).card := by
  have h := count_from_windows (β := 1/300000) (c := 1/299600)
    (by norm_num) (by norm_num) (by simpa only [one_div,inv_mul_eq_div] using uniform_windows)
    ε hε hε'
  filter_upwards [h] with X h
  rwa [show ε * fullScale X / 300000 = 1/300000 * ε * fullScale X by ring]

theorem maximum_full_rate :
    ∀ᶠ X : ℝ in atTop, fullScale X / 300000 < (maxGapReal X:ℝ) := by
  filter_upwards [many_full_rate 1 zero_lt_one le_rfl] with X h
  rw [sub_self, Real.rpow_zero, one_mul] at h
  have hp : 1 ≤ (longPairs X (fullScale X / 300000)).card := by exact_mod_cast h
  obtain ⟨⟨a,b⟩,hm⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,hb,hg,hd⟩ := mem_longPairs.mp hm
  have hle : b-a ≤ maxGapReal X :=
    Finset.le_sup (f := fun p : ℕ × ℕ => p.2 - p.1) (b := (a,b))
      (mem_realPairs.mpr ⟨ha,hb,hg⟩)
  have hbc : (b:ℝ) - a ≤ maxGapReal X := by
    rw [← Nat.cast_sub hg.1.le]
    exact_mod_cast hle
  exact hd.trans_le hbc

/-- Explicit consecutive endpoints. This statement uses no project-specific
predicates or implicit maximum and allows arbitrary integer coordinates. -/
theorem erdos222_full_rate :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, X/2 < (a:ℝ) ∧ a < b ∧ (b:ℝ) < X ∧
      (∃ i j : ℤ, (a:ℤ) = i^2 + j^2) ∧
      (∃ i j : ℤ, (b:ℤ) = i^2 + j^2) ∧
      (∀ m : ℕ, a < m → m < b → ∀ i j : ℤ, (m:ℤ) ≠ i^2 + j^2) ∧
      (Real.log X * Real.log (Real.log (Real.log X)) /
        Real.sqrt (Real.log (Real.log (Real.log (Real.log X))))) / 300000 < (b:ℝ) - (a:ℝ) := by
  filter_upwards [many_full_rate 1 zero_lt_one le_rfl] with X h
  rw [sub_self,Real.rpow_zero,one_mul] at h
  have hp : 1 ≤ (longPairs X (fullScale X / 300000)).card := by exact_mod_cast h
  obtain ⟨⟨a,b⟩,hm⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,hb,⟨hab,haS,hbS,hh⟩,hd⟩ := mem_longPairs.mp hm
  refine ⟨a,b,ha,hab,hb,(twoSquaresZ_iff a).mpr haS,(twoSquaresZ_iff b).mpr hbS,?_,hd⟩
  exact fun m hm₁ hm₂ i j hij => hh m hm₁ hm₂ ((twoSquaresZ_iff m).mp ⟨i,j,hij⟩)

end ExactGaps
end
