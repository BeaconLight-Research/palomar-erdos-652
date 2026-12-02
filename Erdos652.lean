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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 652 — Product Lower Bound for Distinct Distances

Two distances to distinct points in the plane determine a point up to reflection
in the line through the two centers. Counting the fibers gives the bound with
constant `1/4`.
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

private theorem dist_sq (x p : ℝ²) :
    dist x p ^ 2 = (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

open Classical in
private theorem fiber_card_le_two (s : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) (r : ℝ × ℝ) :
    #{x ∈ s | (dist x p, dist x q) = r} ≤ 2 := by
  classical
  let v := q - p
  let dot (x : ℝ²) := (x 0 - p 0) * v 0 + (x 1 - p 1) * v 1
  let perp (x : ℝ²) := -(x 0 - p 0) * v 1 + (x 1 - p 1) * v 0
  have hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    change (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0
    rw [← dist_sq]
    exact pow_ne_zero _ (dist_ne_zero.mpr hpq.symm)
  -- Subtract the circle equations, then use the two-dimensional Lagrange identity.
  have fixed (x : ℝ²) (hx : (dist x p, dist x q) = r) :
      2 * dot x = r.1 ^ 2 - r.2 ^ 2 + (v 0 ^ 2 + v 1 ^ 2) ∧
      dot x ^ 2 + perp x ^ 2 = r.1 ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [← hx]
    simp only [dot, perp, v, PiLp.sub_apply, dist_sq]
    constructor <;> ring
  -- Inverting the two projections only requires their nonzero determinant.
  have unique (x y : ℝ²) (hd : dot x = dot y) (ht : perp x = perp y) : x = y := by
    dsimp only [dot, perp] at hd ht
    have h₀ : (x 0 - y 0) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * hd - v 1 * ht
    have h₁ : (x 1 - y 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 1 * hd + v 0 * ht
    ext i
    fin_cases i
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right hv)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hv)
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  obtain ⟨dx, tx⟩ := fixed x (Finset.mem_filter.mp hx).2
  obtain ⟨dy, ty⟩ := fixed y (Finset.mem_filter.mp hy).2
  obtain ⟨dz, tz⟩ := fixed z (Finset.mem_filter.mp hz).2
  have dxy : dot x = dot y := by linarith only [dx, dy]
  have dxz : dot x = dot z := by linarith only [dx, dz]
  rw [← dxy] at ty
  rw [← dxz] at tz
  have tyx : perp y ^ 2 = perp x ^ 2 := by linarith only [tx, ty]
  have tzx : perp z ^ 2 = perp x ^ 2 := by linarith only [tx, tz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp tyx with hy | hy
  · exact hxy (unique x y dxy hy.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp tzx with hz | hz
  · exact hxz (unique x z dxz hz.symm)
  exact hyz (unique y z (dxy.symm.trans dxz) (hy.trans hz.symm))

/-- We always have $R(x_1)R(x_2)\gg n$.
Equivalently, the same bound holds for any two distinct points of the set. -/
theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro points p hp q hq hpq
  let : DecidableEq ℝ² := Classical.decEq _
  let S := (points.erase p).erase q
  let Dp := (points.erase p).image fun x => dist x p
  let Dq := (points.erase q).image fun x => dist x q
  have hmap (x) (hx : x ∈ S) : (dist x p, dist x q) ∈ Dp ×ˢ Dq := by
    obtain ⟨hxq, hxp⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hxp,
       Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxq, Finset.mem_of_mem_erase hxp⟩)⟩
  have hcount := Finset.card_le_mul_card_image_of_maps_to hmap 2
    (fun r _ => fiber_card_le_two S hpq r)
  rw [Finset.card_product] at hcount
  have hqp := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hpq' := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hsize : S.card + 2 = points.card := by
    rw [← Finset.card_erase_add_one hp, ← Finset.card_erase_add_one hqp]
  have hDp : 0 < Dp.card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqp⟩
  have hDq : 0 < Dq.card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hpq'⟩
  have hpos := Nat.mul_pos hDp hDq
  have hbound : points.card ≤ 4 * (Dp.card * Dq.card) := by omega
  change (1 / 4 : ℝ) * points.card ≤ (Dp.card : ℝ) * Dq.card
  linarith only [show (points.card : ℝ) ≤ 4 * ((Dp.card : ℝ) * Dq.card) by exact_mod_cast hbound]

end Erdos652
