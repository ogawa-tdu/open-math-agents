import HodgeFermatPlaneTransport

/-! A different ordering of the same standard plane defines the same
intersection test on the full fourth homology of the Fermat cubic. -/
namespace OMA.FermatFourfold
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles PlaneTransport StandardPlane
noncomputable section

/-- The transported intersection evaluation kills every four-class carried
in the complement of its plane. -/
theorem PlaneData.intersectionFunctional_away (P : PlaneData)
    (x : FourHomology (cubic \ P.carrier)) :
    P.intersectionFunctional (includeFourHomology Set.sdiff_subset x) = 0 := by
  let A := cubic \ P.carrier
  let B := cubic \ standard.carrier
  let i := ContinuousMap.inclusion (Set.sdiff_subset : A ⊆ cubic)
  let j := ContinuousMap.inclusion (Set.sdiff_subset : B ⊆ cubic)
  let off : C(A,B) :=
    ⟨fun z => ⟨(normalizeCubic P (i z)).val, (normalizeCubic P (i z)).property,
      fun h => z.property.2 ((normalize_mem_standard P _).mp h)⟩,
      (continuous_subtype_val.comp ((normalizeCubic P).continuous.comp i.continuous)).subtype_mk _⟩
  change intersection (moveFourHomology (normalizeCubic P) _) = _
  rw [← moveFourHomology_inclusion,moveFourHomology_comp]
  change intersection (moveFourHomology (j.comp off) x) = _
  rw [← moveFourHomology_comp,show moveFourHomology j _ = _ from moveFourHomology_inclusion _ _]
  exact intersection_disjoint Set.sdiff_subset Set.disjoint_sdiff_left _

/-- The normalized intersection functional is unchanged by presenting the
standard plane with a different pairing order. Its normalization is fixed by
the transverse intersection with Yang–Yu's last plane. -/
theorem PlaneData.intersectionFunctional_eq_standard_of_carrier (P : PlaneData)
    (h : P.carrier = standard.carrier) : P.intersectionFunctional = intersection := by
  apply intersection_unique
  · rw [← h]
    exact P.intersectionFunctional_away
  · change P.intersectionFunctional (yangYuPlane 20).cubicClass = 1
    apply intersectionFunctional_singleton
    rw [h,Set.inter_comm,inter_last]

end
end OMA.FermatFourfold
