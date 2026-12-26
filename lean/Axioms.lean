/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
import TimeMonotoneODEs

/-! The axioms that each main result uses. CI runs `lake env lean Axioms.lean` and shows the output
in the summary of each run. -/

#print axioms TimeMonotoneODEs.uniqueness_of_pos
#print axioms TimeMonotoneODEs.uniqueness_of_arrives
#print axioms TimeMonotoneODEs.singularLimit_bounds
#print axioms TimeMonotoneODEs.singularLimit_tendsto
#print axioms TimeMonotoneODEs.singularLimit_graph
#print axioms TimeMonotoneODEs.uniqueness_of_ge
#print axioms TimeMonotoneODEs.uniqueness_of_blocked
#print axioms TimeMonotoneODEs.PositiveBelowStart.blockedBelowAbove
#print axioms TimeMonotoneODEs.positiveBelowStart_of_arrives
#print axioms TimeMonotoneODEs.upperSemicontinuous_iff_exists_zeroPath
#print axioms TimeMonotoneODEs.lt_barrier_iff
#print axioms TimeMonotoneODEs.coe_firstTime_barrier
#print axioms TimeMonotoneODEs.isLeast_essLimsup
#print axioms TimeMonotoneODEs.continuousWithinAt_barrier
#print axioms TimeMonotoneODEs.continuousWithinAt_strictBarrier
#print axioms TimeMonotoneODEs.sharpness
#print axioms TimeMonotoneODEs.sharpness_start
#print axioms TimeMonotoneODEs.zeroPath_eq_essLimsup_tfae
#print axioms TimeMonotoneODEs.exists_isMaximalSolution
#print axioms TimeMonotoneODEs.IsMaximalSolution.mem_Icc_barrier
#print axioms TimeMonotoneODEs.IsMaximalSolution.eqOn
#print axioms TimeMonotoneODEs.existsUnique_isMaximalSolution_of_ge
#print axioms TimeMonotoneODEs.exists_isSolution_forall
#print axioms TimeMonotoneODEs.IsSolution.ae_exists_pos
#print axioms TimeMonotoneODEs.StrictInTime.uniqueness_of_ge
#print axioms TimeMonotoneODEs.strictBarrierEqRightLim_iff
#print axioms TimeMonotoneODEs.singularLimit_tendsto_of_zeroPath
#print axioms TimeMonotoneODEs.singularLimit_graph_of_zeroPath
#print axioms TimeMonotoneODEs.singularLimit_tendsto_of_fixed
#print axioms TimeMonotoneODEs.singularLimit_graph_of_fixed
#print axioms TimeMonotoneODEs.singularLimit_uniform
#print axioms TimeMonotoneODEs.singularLimit_firstTime
#print axioms TimeMonotoneODEs.singularLimit_hausdorffDist
#print axioms TimeMonotoneODEs.fastReversion_existsUnique
#print axioms TimeMonotoneODEs.fastReversion_strictMonoOn
#print axioms TimeMonotoneODEs.fastReversion_unbounded
#print axioms TimeMonotoneODEs.fastReversion
#print axioms TimeMonotoneODEs.arrivesFromBelow_iff_slowCurve
#print axioms TimeMonotoneODEs.ArrivesFromBelow.of_finiteClimb
#print axioms TimeMonotoneODEs.ArrivesFromBelow.finiteClimb
#print axioms TimeMonotoneODEs.ArrivesFromBelow.of_parabola
#print axioms TimeMonotoneODEs.not_arrivesFromBelow_of_parabola
#print axioms TimeMonotoneODEs.ArrivesFromBelow.of_sqrt_le
#print axioms TimeMonotoneODEs.not_arrivesFromBelow_of_le_sqrt
#print axioms TimeMonotoneODEs.not_arrivesFromBelow_of_holderOnWith
#print axioms TimeMonotoneODEs.slowLines_last
#print axioms TimeMonotoneODEs.fastLines_first
#print axioms TimeMonotoneODEs.ArrivesFromBelow.of_slowLines
#print axioms TimeMonotoneODEs.exists_eq_of_fastLines
#print axioms TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_brownian
#print axioms TimeMonotoneODEs.ae_not_arrivesFromBelow_of_brownian
#print axioms TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_rough
#print axioms TimeMonotoneODEs.not_uniqueFrom_of_not_monotone
#print axioms TimeMonotoneODEs.not_uniqueFrom_pathField
#print axioms TimeMonotoneODEs.exists_not_strictBarrierEqRightLim
#print axioms TimeMonotoneODEs.exists_not_tendsto_zeroPath
#print axioms TimeMonotoneODEs.exists_two_limits
#print axioms TimeMonotoneODEs.exists_two_limits_at_jump
#print axioms TimeMonotoneODEs.BlockedBelowAbove.viable
#print axioms TimeMonotoneODEs.exists_arrives_not_pos
#print axioms TimeMonotoneODEs.exists_positiveBelowStart_not_arrives
#print axioms TimeMonotoneODEs.exists_blockedBelowAbove_not_positiveBelowStart
#print axioms TimeMonotoneODEs.exists_viable_not_blockedBelowAbove
