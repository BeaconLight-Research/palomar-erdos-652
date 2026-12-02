/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The theorem statement `Erdos652.erdos_652.variants.product` and supporting
definition `distinctDistancesFrom` are reproduced verbatim from
`google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/652.lean` and
`FormalConjecturesForMathlib/Geometry/Metric.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0). All other material
in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Erdős Problem 652 — Product Lower Bound for Distinct Distances

This challenge module states the exact variant
`Erdos652.erdos_652.variants.product` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/652.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`), using only Mathlib imports.

*References:*
- Erdős Problems, Problem 652, https://www.erdosproblems.com/652.
- S. Mathialagan, *On bipartite distinct distances in the plane*,
  Electron. J. Combin. **28** (2021), no. 4, Paper No. 4.33.
-/

@[expose] public section

open scoped Finset

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MetricSpace X]

open Classical in
/-- Given a finite set of points in a metric space, we define the number of distinct distances
between a given point and all other points. -/
noncomputable def distinctDistancesFrom (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

open scoped EuclideanGeometry

namespace Erdos652

/-- We always have $R(x_1)R(x_2)\gg n$.
Equivalently, the same bound holds for any two distinct points of the set. -/
theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  sorry

end Erdos652
