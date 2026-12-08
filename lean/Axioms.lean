import TimeMonotoneODEs

/-! The axioms that each main result uses. CI runs `lake env lean Axioms.lean` and shows the output
in the summary of each run. -/

#print axioms TimeMonotoneODEs.uniqueness
#print axioms TimeMonotoneODEs.monotoneOn_solution
#print axioms TimeMonotoneODEs.sharpness
#print axioms TimeMonotoneODEs.singularLimit_pointwise
#print axioms TimeMonotoneODEs.singularLimit_hausdorff
