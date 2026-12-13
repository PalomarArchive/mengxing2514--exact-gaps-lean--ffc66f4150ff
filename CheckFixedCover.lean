module

public import FixedCover

@[expose] public section
open Filter ExactGaps ExactGaps.Fixed

#print ExactGaps.FixedCover
#check ExactGaps.fixedCover
#check ExactGaps.eventual_gap_unconditional
#check ExactGaps.superlog
#print axioms ExactGaps.fixedCover
#print axioms ExactGaps.eventual_gap_unconditional
#print axioms ExactGaps.superlog

-- These elaborations also require the unreduced, full targets.
example : ∀ K : ℝ, 0 < K → ∀ᶠ X : ℕ in atTop,
    ∀ M : ℕ, Odd M → Real.log M ≤ Real.log X / 8 →
    ∀ S : Finset ℕ, (∀ t ∈ S, 0 < t ∧ (t:ℝ) ≤ K * Real.log X) →
      (S.card:ℝ) * Real.log (Real.log X) ≤ K * Real.log X →
      ∃ n, 2 * X < 3 * n ∧ 4 * n < 3 * X ∧ 4 * n ≡ 1 [MOD M] ∧
        ∀ t ∈ S, ∃ q, Inert q ∧ q ∣ n-t ∧ ¬q^2 ∣ n-t :=
  ExactGaps.fixedCover

example : Tendsto (fun X : ℕ => (maxGap X:ℝ) / Real.log X) atTop atTop :=
  ExactGaps.superlog

#print axioms manyInert
#print axioms box_cs
#print axioms shift
#print axioms model_transfer
#print axioms product_transfer
#print axioms assignment_count
#print axioms averaged_slot
#print axioms pair_arg
#print axioms center_box
#print axioms shift_bound
#print axioms Scale.box_est
#print axioms Rack.centered
#print axioms Rack.distribution
#print axioms matching
#print axioms marks_hit
#print axioms score_mean
#print axioms Rack.cover
#print axioms Scale.supply_card
#print axioms Scale.allot
#print axioms choose_base
#print axioms cover_of_scale
#print axioms big_scales
#print axioms ExactGaps.Fixed.uniform
