import HodgeFermatFlagFibresJoinPoints

/-! # The 32 distinguished punctures in the affine Pham join -/

namespace OMA.FermatFourfold.AffineSkeleton
noncomputable section

abbrev outerLabels := PuncturedJoin.outerLabels (m := 4)
abbrev baryWeights := PuncturedJoin.baryWeights (m := 4)
abbrev outerBarycentre := PuncturedJoin.outerBarycentre (m := 4)
abbrev punctures := PuncturedJoin.punctures (m := 4)

@[simp] theorem weights_outerBarycentre (b : Fin 5 → Fin 2) :
    weights (outerBarycentre b) = baryWeights := PuncturedJoin.weights_outerBarycentre b

@[simp] theorem outerLabels_ne_one (b : Fin 5 → Fin 2) (i : Fin 5) :
    outerLabels b i ≠ 1 := PuncturedJoin.outerLabels_ne_one b i

theorem glue_mem_punctures (a : Labels 5) (t : Weights 5) :
    glue (a,t) ∈ punctures ↔ (∀ i, a i ≠ 1) ∧ t = baryWeights :=
  PuncturedJoin.glue_mem_punctures a t

theorem outerBarycentre_injective : Function.Injective outerBarycentre :=
  PuncturedJoin.outerBarycentre_injective

end
end OMA.FermatFourfold.AffineSkeleton
