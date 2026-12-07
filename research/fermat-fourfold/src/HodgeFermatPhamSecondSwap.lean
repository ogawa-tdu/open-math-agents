import HodgeFermatPlaneTransport

/-! The coordinate involution exchanging the two coordinates in the
phase-one equation of the second Yang–Yu plane (zero-based index one). -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

def σ : Equiv.Perm (Fin 6) := Equiv.swap 1 3

def ambient : C(HSpace 5, HSpace 5) :=
  ⟨fun x p => x (σ p.1, σ p.2), continuous_pi fun _ => continuous_apply _⟩

theorem ambient_rep (z : Fin 6 → ℂ) : ambient (projPt z) = projPt (fun j => z (σ j)) := by
  ext p : 1
  change _ / (∑ i, z i * star (z i)) = _ / (∑ i, z (σ i) * star (z (σ i)))
  rw [Equiv.sum_comp σ (fun i => z i * star (z i))]

def onCubic : C(cubic,cubic) :=
  ⟨StandardPlaneNormal.permCubic σ, (StandardPlaneNormal.permCubic σ).continuous⟩

theorem onCubic_rep (x : cubic) {z : Fin 6 → ℂ} (hz : projPt z = x.val) :
    (onCubic x).val = projPt (fun j => z (σ j)) := by
  change ambient x.val = _
  rw [← hz,ambient_rep]

theorem ambient_involutive (x : HSpace 5) : ambient (ambient x) = x := by
  funext p
  simp [ambient, σ]

private theorem swap_range (v : Fin 6 → ℂ)
    (h : v ∈ LinearMap.range (yangYuPlane 1).embedding.toLinearMap) :
    (fun j => v (σ j)) ∈ LinearMap.range (yangYuPlane 1).embedding.toLinearMap := by
  rw [PlaneData.mem_range_iff] at h ⊢
  intro r
  fin_cases r
  · exact h 0
  · have e : (yangYuPlane 1).phase 1 = 1 := pow_zero _
    have h₁ := h 1
    change (yangYuPlane 1).phase 1 * v 1 + v 3 = 0 at h₁
    change (yangYuPlane 1).phase 1 * v 3 + v 1 = 0
    simpa only [e,one_mul,add_comm (v 1) (v 3)] using h₁
  · exact h 2

private theorem maps_plane : Set.MapsTo ambient (yangYuPlane 1).carrier (yangYuPlane 1).carrier := by
  rintro _ ⟨v,hv,hn,rfl⟩
  refine ⟨_,swap_range v hv,?_,(ambient_rep v).symm⟩
  intro h
  apply hn
  funext j
  simpa [σ] using congrFun h (σ j)

/-- The coordinate swap preserves the second plane in both directions. -/
theorem plane_iff (x : HSpace 5) :
    ambient x ∈ (yangYuPlane 1).carrier ↔ x ∈ (yangYuPlane 1).carrier :=
  ⟨fun h => ambient_involutive x ▸ maps_plane h, fun h => maps_plane h⟩

end
end OMA.FermatFourfold.Pham.SecondSwap
