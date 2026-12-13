module

public import Erdos222

@[expose] public section

open ExactGaps Filter

#print ExactGaps.TwoSquares
#print ExactGaps.Gap
#print ExactGaps.realPairs
#print ExactGaps.maxGapReal
#print ExactGaps.longPairs
#print ExactGaps.logThree
#print ExactGaps.Fast.fullScale
#print ExactGaps.Fast.LinearCover

#check ExactGaps.fixedCover
#check ExactGaps.superlog
#check ExactGaps.superlog_real
#check ExactGaps.erdos222_superlog
#check ExactGaps.many_superlog
#check ExactGaps.many_quantitative
#check ExactGaps.maximum_quantitative
#check ExactGaps.Fast.distribution
#check ExactGaps.linear_cover_numeric
#check ExactGaps.uniform_windows
#check ExactGaps.many_full_rate
#check ExactGaps.maximum_full_rate
#check ExactGaps.erdos222_full_rate

example (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ X : ℝ in atTop, X ^ (1-ε) ≤
      (longPairs X (ε * (Real.log X * Real.log (Real.log (Real.log X)) /
          Real.sqrt (Real.log (Real.log (Real.log (Real.log X))))) / 300000)).card :=
  many_full_rate ε hε he

#print axioms ExactGaps.fixedCover
#print axioms ExactGaps.superlog
#print axioms ExactGaps.superlog_real
#print axioms ExactGaps.erdos222_superlog
#print axioms ExactGaps.many_superlog
#print axioms ExactGaps.many_quantitative
#print axioms ExactGaps.maximum_quantitative
#print axioms ExactGaps.Fast.Rack.near_second_card
#print axioms ExactGaps.Fast.rare_slot
#print axioms ExactGaps.Fast.cancel_raw
#print axioms ExactGaps.Fast.weighted_center
#print axioms ExactGaps.Fast.shiftCore
#print axioms ExactGaps.Fast.heavy
#print axioms ExactGaps.Fast.distribution
#print axioms ExactGaps.Fast.sharp_linear
#print axioms ExactGaps.linear_cover_numeric
#print axioms ExactGaps.uniform_windows
#print axioms ExactGaps.Fast.count_from_windows
#print axioms ExactGaps.many_full_rate
#print axioms ExactGaps.maximum_full_rate
#print axioms ExactGaps.erdos222_full_rate
