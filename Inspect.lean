import ExactGaps

/- Run with `lake env lean Inspect.lean` after building ExactGaps. -/

-- Proposition 4 is an input to the statement on large gaps.
#print ExactGaps.FixedCover
#check ExactGaps.superlog_of_fixedCover

-- The iteration uses a recurrence and initial bounds.
#print ExactGaps.ForkRecurrence
#check ExactGaps.fork_final

-- Explicit hypotheses appear in the statements above.
#print axioms ExactGaps.early_slot_recovery
#print axioms ExactGaps.uniform_fourier_majorant
#print axioms ExactGaps.differencing_block
#print axioms ExactGaps.fork_joint_average
#print axioms ExactGaps.fork_collision_cost
#print axioms ExactGaps.fork_final
#print axioms ExactGaps.ryser
#print axioms ExactGaps.superlog_of_fixedCover
