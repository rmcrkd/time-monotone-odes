module

public import TimeMonotoneODEs.Uniqueness
public import TimeMonotoneODEs.SingularLimit

/-!
# Time-monotone ODEs: the main results

For `x' = f (t, x)`, `x (τ) = ξ`, with `f` continuous and non-decreasing in time and
`f τ ξ ≥ 0` (`InClass`):

* `TimeMonotoneODEs.uniqueness`: if `f` is positive just below the start (`PositiveBelowStart`)
  and the zero path satisfies (Z) (`ConditionZ`), any two solutions agree wherever both are
  defined; `TimeMonotoneODEs.monotoneOn_solution`: every solution is then non-decreasing.
* `TimeMonotoneODEs.singularLimit_pointwise`: if the barrier is finite (`FiniteBarrier`), the
  solutions of `ε x' = f (t, x)` within the bounds converge to the barrier as `ε → 0`, at every
  time after the start;
  `TimeMonotoneODEs.singularLimit_hausdorff`: their graphs converge in Hausdorff distance to the
  completed graph of the barrier.
-/
