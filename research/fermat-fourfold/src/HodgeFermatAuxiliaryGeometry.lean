import HodgeFermatAuxiliaryIncidence
import HodgeFermatPlaneIntersections
import HodgePlaneCells

/-! # Projective intersections for the auxiliary planes

The complex kernel coordinates give either an empty projective intersection
or the unique projective point represented by a generator of the kernel.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells

/-- Each affine cone intersection has complex dimension zero or one, equal to
the corresponding entry of the mixed table. -/
theorem auxiliary_kernel_finrank (j i : Fin 21) :
    Module.finrank ℂ (LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin) =
      (auxiliaryIncidence j i).toNat := by
  have hr := auxiliary_kernel_dimension_incidence j i
  generalize Module.finrank ℂ (LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin) = d at hr ⊢
  rcases auxiliaryIncidence_zero_or_one j i with h | h <;> rw [h] at hr ⊢ <;>
    match d with
    | 0 | 1 | 2 | d+3 => first | rfl | norm_num [incidenceFromDimension] at hr

private theorem auxiliary_cone_iff (j i : Fin 21) (u : Fin 3 → ℂ) :
    (yangYuPlane i).embedding u ∈ (auxiliaryPlane j).embedding.toLinearMap.range ↔
      u ∈ LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin := by
  rw [PlaneData.mem_range_iff, LinearMap.mem_ker, funext_iff]
  apply forall_congr'
  intro r
  let Q := auxiliaryPlane j
  change _ ↔ (∑ k, (Q.phase r * planeBasisEntry cubicRoot i (Q.order (firstSlot r)) k +
    planeBasisEntry cubicRoot i (Q.order (secondSlot r)) k) * u k) = 0
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, yangYu_embedding_sum, Q]

/-- A zero entry gives disjoint carriers in projective space. -/
theorem auxiliary_disjoint_of_zero (j i : Fin 21) (h : auxiliaryIncidence j i = 0) :
    Disjoint (yangYuPlane i).carrier (auxiliaryPlane j).carrier := by
  let K := LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin
  have hk : Module.finrank ℂ K = 0 := by simpa [h] using auxiliary_kernel_finrank j i
  have hb : K = ⊥ := Submodule.finrank_eq_zero.mp hk
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨u,rfl⟩,hne,rfl⟩ hq
  have hu : u ∈ K := (auxiliary_cone_iff j i u).mp ((projPt_mem_projectivized_iff hne).mp hq)
  have hz : u = 0 := by simpa [hb] using hu
  exact hne (by rw [hz, map_zero])

/-- A one entry gives exactly one point of intersection of the two actual planes. -/
theorem auxiliary_singleton_of_one (j i : Fin 21) (h : auxiliaryIncidence j i = 1) :
    ∃ p, (yangYuPlane i).carrier ∩ (auxiliaryPlane j).carrier = {p} := by
  let K := LinearMap.ker (auxiliaryRestriction cubicRoot j i).mulVecLin
  have hk : Module.finrank ℂ K = 1 := by simpa [h] using auxiliary_kernel_finrank j i
  obtain ⟨v,hv,gen⟩ := finrank_eq_one_iff'.mp hk
  let P := yangYuPlane i
  have hnv : P.embedding v.val ≠ 0 := fun e =>
    hv (Subtype.ext (P.embedding_injective (e.trans P.embedding.map_zero.symm)))
  refine ⟨projPt (P.embedding v.val), ?_⟩
  ext x
  constructor
  · rintro ⟨⟨_,⟨u,rfl⟩,hne,rfl⟩,hq⟩
    have hu : u ∈ K := (auxiliary_cone_iff j i u).mp ((projPt_mem_projectivized_iff hne).mp hq)
    obtain ⟨c,hc⟩ := gen ⟨u,hu⟩
    have he : c • P.embedding v.val = P.embedding u := by
      rw [← map_smul]; exact congrArg P.embedding (congrArg Subtype.val hc)
    have hnc : c ≠ 0 := fun e => hne (he.symm.trans (by rw [e,zero_smul]))
    change projPt (P.embedding u) = projPt (P.embedding v.val)
    rw [← he]
    exact projector_scale c hnc _
  · rintro rfl
    exact ⟨⟨_,⟨v.val,rfl⟩,hnv,rfl⟩,
      (projPt_mem_projectivized_iff hnv).mpr ((auxiliary_cone_iff j i _).mpr v.property)⟩

end OMA.FermatFourfold
