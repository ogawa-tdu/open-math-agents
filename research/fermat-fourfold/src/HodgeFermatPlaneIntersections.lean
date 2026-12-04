import HodgeFermatIncidence
import HodgeFermatSymmetry

/-! # Projective intersections of Fermat planes

The kernel of the coordinate restriction matrix parametrizes exactly the common
points of the corresponding two plane carriers in the official projector model.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

private theorem PlaneData.leading (P : PlaneData) (u : Fin 3 → ℂ) (k : Fin 3) :
    P.embedding u (P.order (firstSlot k)) = u k := by
  change P.retraction (P.embedding u) k = u k
  rw [P.retraction_embedding]

private theorem PlaneData.trailing (P : PlaneData) (u : Fin 3 → ℂ) (k : Fin 3) :
    P.embedding u (P.order (secondSlot k)) = -P.phase k * u k := by
  simp [PlaneData.embedding, -neg_mul]
  fin_cases k <;> rfl

private theorem slots_cover (s : Fin 6) : (∃ r, s = firstSlot r) ∨ (∃ r, s = secondSlot r) := by
  revert s
  decide

/-- The three pair equations characterize the entire homogeneous vector subspace. -/
theorem PlaneData.mem_range_iff (P : PlaneData) (w : Fin 6 → ℂ) :
    w ∈ LinearMap.range P.embedding.toLinearMap ↔
      ∀ r, P.phase r * w (P.order (firstSlot r)) + w (P.order (secondSlot r)) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ r
    change P.phase r * P.embedding u _ + P.embedding u _ = _
    rw [P.leading, P.trailing]
    ring
  · intro h
    refine ⟨fun k => w (P.order (firstSlot k)), ?_⟩
    ext s
    obtain ⟨s, rfl⟩ := P.order.surjective s
    rcases slots_cover s with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact P.leading _ _
    · change P.embedding _ _ = _
      rw [P.trailing]
      linear_combination -(h k)

/-- The Eisenstein basis entries specialize to the parametrization of plane `i`. -/
theorem yangYu_embedding_sum (i : Fin 21) (u : Fin 3 → ℂ) (s : Fin 6) :
    (∑ k, planeBasisEntry cubicRoot i s k * u k) = (yangYuPlane i).embedding u s := by
  let P := yangYuPlane i
  obtain ⟨s, rfl⟩ := P.order.surjective s
  have hentry (k : Fin 3) : planeBasisEntry cubicRoot i (P.order s) k =
      if s = firstSlot k then 1 else if s = secondSlot k then -P.phase k else 0 := by
    change (if P.order s = P.order (firstSlot k) then 1 else
      if P.order s = P.order (secondSlot k) then -P.phase k else 0) = _
    simp
  change _ = P.embedding u (P.order s)
  simp only [hentry]
  rcases slots_cover s with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [P.leading]
    fin_cases k <;> simp [firstSlot, secondSlot, Fin.sum_univ_succ]
  · rw [P.trailing]
    fin_cases k <;> simp [firstSlot, secondSlot, Fin.sum_univ_succ]

/-- Substitution in the three equations agrees with the matrix used for every minor. -/
theorem planeRestriction_mulVec (i j : Fin 21) (u : Fin 3 → ℂ) (r : Fin 3) :
    (planeRestriction cubicRoot i j).mulVec u r =
      (yangYuPlane j).phase r *
        (yangYuPlane i).embedding u ((yangYuPlane j).order (firstSlot r)) +
        (yangYuPlane i).embedding u ((yangYuPlane j).order (secondSlot r)) := by
  let P := yangYuPlane j
  change (∑ k, (P.phase r * planeBasisEntry cubicRoot i (P.order (firstSlot r)) k +
    planeBasisEntry cubicRoot i (P.order (secondSlot r)) k) * u k) = _
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, yangYu_embedding_sum, P]

/-- A point on plane `i` belongs to plane `j` exactly when its three coordinates
solve the homogeneous restriction equations. -/
theorem projPt_mem_iff_restriction_eq_zero (i j : Fin 21) {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    projPt ((yangYuPlane i).embedding u) ∈ (yangYuPlane j).carrier ↔
      (planeRestriction cubicRoot i j).mulVec u = 0 := by
  have hne : (yangYuPlane i).embedding u ≠ 0 := fun h =>
    hu ((yangYuPlane i).embedding_injective (h.trans (yangYuPlane i).embedding.map_zero.symm))
  rw [PlaneData.carrier, projPt_mem_projectivized_iff hne, PlaneData.mem_range_iff]
  simp only [funext_iff, planeRestriction_mulVec, Pi.zero_apply]

/-- The projectivized image of the vector kernel is the actual set-theoretic
intersection, including the case of a trivial kernel and empty intersection. -/
theorem carrier_inter_eq_projectivized_kernel (i j : Fin 21) :
    (yangYuPlane i).carrier ∩ (yangYuPlane j).carrier =
      projectivized ((LinearMap.ker (planeRestriction cubicRoot i j).mulVecLin).map
        (yangYuPlane i).embedding.toLinearMap) := by
  ext x
  constructor
  · rintro ⟨⟨_, ⟨u,rfl⟩, hu, rfl⟩, hj⟩
    have hnu : u ≠ 0 := fun h => hu (by rw [h, map_zero])
    exact ⟨_, ⟨u, (projPt_mem_iff_restriction_eq_zero i j hnu).mp hj, rfl⟩, hu, rfl⟩
  · rintro ⟨_, ⟨u, hk, rfl⟩, hu, rfl⟩
    have hnu : u ≠ 0 := fun h => hu (by rw [h, map_zero])
    exact ⟨⟨_, ⟨u, rfl⟩, hu, rfl⟩, (projPt_mem_iff_restriction_eq_zero i j hnu).mpr hk⟩

end OMA.FermatFourfold
