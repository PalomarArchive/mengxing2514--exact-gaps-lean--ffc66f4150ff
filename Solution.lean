module

public import Erdos222

public section

/-!
The proof modules define FixedCover and Fast.LinearCover separately.
Stating the growing bound directly avoids a dependence on compiler-generated
names for shared numeral proofs when the two statements appear in one file.
-/

open Filter
namespace ExactGaps

/-- Uniform covering in every translate with K = (log log log X)/17000.
Both the size constraint and the bound on individual shifts use this K. -/
theorem translated_growing_cover :
    ∀ᶠ X : ℕ in atTop,
      let K : ℝ := (1 / 17000) * logThree X
      ∀ y M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
        ∀ S : Finset ℕ, (∀ t ∈ S, 0 < t ∧ (t : ℝ) ≤ K * Real.log X) →
          (S.card : ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
          ∃ n : ℕ, 2 * X + 3 * y < 3 * n ∧ 4 * n < 3 * X + 4 * y ∧ 4 * n ≡ 1 [MOD M] ∧
            ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n - t ∧ ¬q ^ 2 ∣ n - t :=
  linear_cover_numeric

end ExactGaps
