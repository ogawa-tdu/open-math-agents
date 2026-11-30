import HodgeRectangularSegre
import HodgePlaneCells

namespace OMA.RectangularSegre

open OMA.S_wp_hodge_conjecture OMA.ProjectorCells

noncomputable section

variable {m n : ℕ}

abbrev productCarrier (m n : ℕ) := points m ×ˢ points n

/-- Tensor of the homogeneous line projectors, indexed by the same coordinate
equivalence as the equations for the Segre image. -/
def tensor (p : HSpace m × HSpace n) : HSpace (ambient m n) := fun ab =>
  let a := (entryEquiv m n).symm ab.1
  let b := (entryEquiv m n).symm ab.2
  p.1 (a.1,b.1) * p.2 (a.2,b.2)

private theorem tensor_denominator (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ) :
    (∑ t, segreVector u v t * star (segreVector u v t)) =
      (∑ i, u i * star (u i)) * ∑ j, v j * star (v j) := by
  rw [← (entryEquiv m n).sum_comp (fun t => segreVector u v t * star (segreVector u v t)),
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change segreVector u v (entry i j) * star (segreVector u v (entry i j)) = _
  simp only [segreVector_entry,star_mul]
  ac_rfl

theorem projPt_segreVector (u : Fin (m+1) → ℂ) (v : Fin (n+1) → ℂ) :
    projPt (segreVector u v) = tensor (projPt u,projPt v) := by
  funext ab
  obtain ⟨a,b⟩ := ab
  obtain ⟨i,j,rfl⟩ := entries_cover (m := m) (n := n) a
  obtain ⟨r,s,rfl⟩ := entries_cover (m := m) (n := n) b
  simp only [projPt,tensor_denominator]
  simp only [tensor,segreVector,entry,Equiv.symm_apply_apply,star_mul]
  simp only [projPt,div_mul_div_comm]
  congr 1
  ac_rfl

private theorem trace_one {d : ℕ} {x : HSpace d} (hx : x ∈ points d) :
    ∑ i, x (i,i) = 1 := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  have hp : 0 < ∑ a, Complex.normSq (u a) :=
    Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  have hd : (∑ a, u a * star (u a)) ≠ 0 := by
    simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      ne_eq,Complex.ofReal_eq_zero] using hp.ne'
  unfold projPt
  rw [← Finset.sum_div, div_self hd]

/-- Partial traces recover both factors on the image of the tensor map. -/
def factors (m n : ℕ) (x : HSpace (ambient m n)) : HSpace m × HSpace n :=
  (fun ab => ∑ j : Fin (n+1), x (entry ab.1 j,entry ab.2 j),
   fun cd => ∑ i : Fin (m+1), x (entry i cd.1,entry i cd.2))

theorem tensor_mapsTo : Set.MapsTo tensor (productCarrier m n) (carrier m n) := by
  rintro ⟨x,y⟩ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
  exact projPt_segreVector u v ▸ projPt_segreVector_mem u v hu hv

theorem factors_tensor (p : HSpace m × HSpace n) (hp : p ∈ productCarrier m n) :
    factors m n (tensor p) = p := by
  apply Prod.ext <;> funext ab
  · simp only [factors,tensor,entry,Equiv.symm_apply_apply,← Finset.mul_sum,trace_one hp.2,mul_one]
  · simp only [factors,tensor,entry,Equiv.symm_apply_apply,← Finset.sum_mul,trace_one hp.1,one_mul]

private theorem tensor_preimage {x : HSpace (ambient m n)} (hx : x ∈ carrier m n) :
    ∃ p ∈ productCarrier m n, tensor p = x := by
  obtain ⟨u,v,hu,hv,e⟩ := (carrier_iff (m := m) (n := n) x).mp hx
  exact ⟨(projPt u,projPt v), ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩, (projPt_segreVector u v).symm.trans e⟩

theorem factors_mapsTo : Set.MapsTo (factors m n) (carrier m n) (productCarrier m n) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := tensor_preimage hx
  simpa [factors_tensor p hp] using hp

theorem tensor_factors (x : HSpace (ambient m n)) (hx : x ∈ carrier m n) :
    tensor (factors m n x) = x := by
  obtain ⟨p,hp,rfl⟩ := tensor_preimage hx
  rw [factors_tensor p hp]

theorem continuous_tensor : Continuous (tensor (m := m) (n := n)) := by unfold tensor; fun_prop
theorem continuous_factors (m n : ℕ) : Continuous (factors m n) := by unfold factors; fun_prop

/-- In projector coordinates the Segre image is homeomorphic to the product
of the two projective carriers. -/
def productHomeomorph (m n : ℕ) : productCarrier m n ≃ₜ carrier m n where
  toFun p := ⟨tensor p.val,tensor_mapsTo p.property⟩
  invFun x := ⟨factors m n x.val,factors_mapsTo x.property⟩
  left_inv p := Subtype.ext (factors_tensor _ p.property)
  right_inv x := Subtype.ext (tensor_factors _ x.property)
  continuous_toFun := (continuous_tensor.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_factors m n).comp continuous_subtype_val).subtype_mk _

end
end OMA.RectangularSegre
