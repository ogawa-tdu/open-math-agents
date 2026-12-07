import HodgeFermatPlaneTransport

/-! Permuting homogeneous coordinates on the Fermat cubic in projector coordinates. -/
namespace OMA.FermatFourfold.Pham.RowSwap
open OMA.S_wp_hodge_conjecture
noncomputable section

def permute (τ : Equiv.Perm (Fin 6)) : C(cubic,cubic) :=
  ⟨StandardPlaneNormal.permCubic τ, (StandardPlaneNormal.permCubic τ).continuous⟩

theorem permute_rep (τ : Equiv.Perm (Fin 6)) (x : cubic) {v : Fin 6 → ℂ}
    (he : projPt v = x.val) : (permute τ x).val = projPt (fun j => v (τ j)) := by
  funext p
  change x.val (τ p.1, τ p.2) = _
  rw [← he]
  change _ / (∑ i, v i * star (v i)) = _ / (∑ i, v (τ i) * star (v (τ i)))
  rw [Equiv.sum_comp τ (fun i => v i * star (v i))]

end
end OMA.FermatFourfold.Pham.RowSwap
