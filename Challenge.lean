module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Long gaps between consecutive sums of two squares

The values are counted once, regardless of how many representations they have.
The first statement writes out the endpoints, adjacency and length bound using
only standard mathematical symbols. All logarithms are natural. The scales
below are used only for sufficiently large arguments.

The proofs of these ten declarations are imported by or given in Erdos222.
This module states the claims independently for comparison.
-/

open Finset Filter
noncomputable section
namespace ExactGaps

/-- For all sufficiently large real X there are consecutive sums of two squares
in (X/2, X) more than F(X)/300000 apart, with integer coordinates. -/
theorem erdos222_full_rate :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, X/2 < (a:ℝ) ∧ a < b ∧ (b:ℝ) < X ∧
      (∃ i j : ℤ, (a:ℤ) = i^2 + j^2) ∧
      (∃ i j : ℤ, (b:ℤ) = i^2 + j^2) ∧
      (∀ m : ℕ, a < m → m < b → ∀ i j : ℤ, (m:ℤ) ≠ i^2 + j^2) ∧
      (Real.log X * Real.log (Real.log (Real.log X)) /
        Real.sqrt (Real.log (Real.log (Real.log (Real.log X))))) / 300000 < (b:ℝ) - (a:ℝ) := by
  sorry

/-- A sum of two squares. Taking absolute values allows natural coordinates. -/
def TwoSquares (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

/-- The endpoints are represented and no intervening integer is represented. -/
def Gap (a b : ℕ) : Prop :=
  a < b ∧ TwoSquares a ∧ TwoSquares b ∧ ∀ m : ℕ, a < m → m < b → ¬TwoSquares m

/-- All consecutive pairs with both endpoints strictly between X/2 and X. -/
def realPairs (X : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (⌊X⌋₊+1)) ×ˢ (range (⌊X⌋₊+1))).filter fun p =>
    X / 2 < (p.1 : ℝ) ∧ (p.2 : ℝ) < X ∧ Gap p.1 p.2

/-- Greatest difference among these pairs, with zero for the empty set. -/
def maxGapReal (X : ℝ) : ℕ := (realPairs X).sup fun p => p.2 - p.1

/-- Pairs with difference strictly greater than T. Equal lengths may recur. -/
def longPairs (X T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (realPairs X).filter fun p => T < (p.2 : ℝ) - (p.1 : ℝ)

/-- Third iterated logarithm. -/
def logThree (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))

namespace Fast

/-- The scale F(X) is log X times the third iterated logarithm divided by
the square root of the fourth iterated logarithm. -/
def fullScale (X : ℝ) : ℝ :=
  Real.log X * logThree X / Real.sqrt (Real.log (logThree X))

end Fast
open Fast

/-- The dyadic maximum exceeds F(X)/300000 for every sufficiently large X. -/
theorem maximum_full_rate :
    ∀ᶠ X : ℝ in atTop, fullScale X / 300000 < (maxGapReal X : ℝ) := by
  sorry

/-- For each fixed ε in (0,1], at least X^(1-ε) pairs exceed ε F(X)/300000
for all sufficiently large X depending on ε. -/
theorem many_full_rate (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1-ε) ≤ (longPairs X (ε * fullScale X / 300000)).card := by
  sorry

/-- The ratio of the dyadic maximum to log X tends to infinity. -/
theorem superlog_real :
    Tendsto (fun X : ℝ => (maxGapReal X : ℝ) / Real.log X) atTop atTop := by
  sorry

/-- For any fixed C and ε > 0, at least X^(1-ε) pairs eventually exceed C log X. -/
theorem many_superlog (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (1 - ε) ≤ (longPairs X (C * Real.log X)).card := by
  sorry

/-- When d ≤ n, no integer strictly between n-d and n is represented.
The boundary points are unrestricted. -/
def EmptyInterior (n d : ℕ) : Prop := ∀ s ∈ Ico 1 d, ¬TwoSquares (n-s)

/-- Every sufficiently long integer window [y,y+Y) with y ≥ 0 contains
two points more than F(Y)/299600 apart with an empty interior. -/
theorem uniform_windows :
    ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ, y+d ≤ n ∧ n < y+Y ∧ 0 < d ∧
      fullScale Y / 299600 < d ∧ EmptyInterior n d := by
  sorry

/-- A uniform empty interval estimate with coefficient c implies a pair
count at every smaller positive coefficient β, with the length scaled by ε. -/
theorem Fast.count_from_windows {β c : ℝ} (hβ : 0 < β) (hlt : β < c)
    (windows : ∀ᶠ Y : ℕ in atTop, ∀ y : ℕ, ∃ n d : ℕ,
      y+d ≤ n ∧ n < y+Y ∧ 0 < d ∧ c * fullScale Y < d ∧ EmptyInterior n d)
    (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1-ε) ≤ (longPairs X (β * ε * fullScale X)).card := by
  sorry

/-- A prime congruent to 3 modulo 4. -/
def Inert (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

/-- For each fixed K > 0, simultaneously force a prime of valuation one
in each n-s for a short list S. Here M is odd and at most X^(1/8). -/
def FixedCover : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ X : ℕ in atTop,
    ∀ M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ K * Real.log X) →
      (S.card:ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
    ∃ n : ℕ, 2*X < 3*n ∧ 4*n < 3*X ∧ 4*n ≡ 1 [MOD M] ∧
      ∀ s ∈ S, ∃ q, Inert q ∧ q ∣ n-s ∧ ¬ q^2 ∣ n-s

/-- Proposition 4 with natural cutoffs and the residue condition 4n ≡ 1 mod M. -/
theorem fixedCover : FixedCover := by
  sorry

/-- The same fixed K works in every nonnegative integer translate of
(2X/3, 3X/4), with the congruence imposed on n itself. -/
theorem Fixed.translated (K : ℝ) (hK : 0 < K) :
    ∀ᶠ X : ℕ in atTop, ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ K * Real.log X) →
    (S.card : ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
    ∃ n, 2 * X + 3*y < 3 * n ∧ 4 * n < 3 * X + 4*y ∧ 4 * n ≡ 1 [MOD M] ∧
      ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n-t ∧ ¬q^2 ∣ n-t := by
  sorry

namespace Fast

/-- Translated covering with the growing coefficient K = c log log log X.
The size constraint and the upper bound on individual shifts both use K. -/
def LinearCover (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ t ∈ S, 0 < t ∧ (t : ℝ) ≤ c * logThree X * Real.log X) →
      (S.card : ℝ) * Real.log (Real.log X) ≤ c * logThree X * Real.log X →
      ∃ n : ℕ, 2 * X + 3 * y < 3 * n ∧ 4 * n < 3 * X + 4 * y ∧ 4 * n ≡ 1 [MOD M] ∧
        ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n - t ∧ ¬q ^ 2 ∣ n - t

end Fast

/-- The growing coefficient can be taken to be (log log log X)/17000. -/
theorem linear_cover_numeric : Fast.LinearCover (1/17000) := by
  sorry

end ExactGaps
end
