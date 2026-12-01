import HodgeFermatGlobalResidueMixed

namespace OMA.FermatFourfold.Pham.GlobalResidue
open OMA.S_wp_hodge_conjecture
noncomputable section
set_option maxRecDepth 4096

def reindex (σ : Equiv.Perm (Fin 6)) : V →L[ℂ] V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

def permSign (σ : Equiv.Perm (Fin 6)) : ℂ := (↑(Equiv.Perm.sign σ) : ℤ)

theorem mass_reindex (σ : Equiv.Perm (Fin 6)) (z : V) : mass (reindex σ z) = mass z :=
  Equiv.sum_comp σ (fun i => Complex.normSq (z i)^2)

theorem contraction_reindex (σ : Equiv.Perm (Fin 6)) (z : V) : contraction (reindex σ z) = contraction z :=
  Equiv.sum_comp σ (fun i => z i * star (z i)^4)

private theorem normal_reindex (σ : Equiv.Perm (Fin 6)) (z : V) :
    normal (reindex σ z) = reindex σ (normal z) := rfl

private theorem anti_reindex (σ : Equiv.Perm (Fin 6)) (z v : V) :
    antiDirection (reindex σ z) (reindex σ v) = reindex σ (antiDirection z v) := by
  funext i
  change _ = antiDirection z v (σ i)
  rw [antiDirection_apply,antiDirection_apply]
  rfl

private theorem det_reindex (σ : Equiv.Perm (Fin 6)) (m : Fin 6 → V) :
    Matrix.det (fun k => reindex σ (m k)) = permSign σ * Matrix.det m :=
  Matrix.det_permute' σ m

private theorem reindex_cons {n : ℕ} (σ : Equiv.Perm (Fin 6)) (u : V) (v : Fin n → V) :
    Matrix.vecCons (reindex σ u) (fun k => reindex σ (v k)) =
      (fun k => reindex σ (Matrix.vecCons u v k)) := by
  funext k
  cases k using Fin.cases <;> rfl

theorem baseFour_reindex (σ : Equiv.Perm (Fin 6)) (z : V) (v : Fin 4 → V) :
    baseFour (reindex σ z) (fun k => reindex σ (v k)) = permSign σ * baseFour z v := by
  simp only [baseFour_apply,normal_reindex,reindex_cons,det_reindex]

theorem numerator_reindex (σ : Equiv.Perm (Fin 6)) (z : V) (v : Fin 4 → V) :
    numerator (reindex σ z) (fun k => reindex σ (v k)) = permSign σ * numerator z v := by
  simp only [numerator_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.removeNth (fun k => reindex σ (v k)) = fun k => reindex σ (i.removeNth v k) := rfl
  simp only [normal_reindex,anti_reindex,h,reindex_cons,det_reindex,zsmul_eq_mul]
  ring

theorem homogeneous_reindex (σ : Equiv.Perm (Fin 6)) (z : V) (v : Fin 4 → V) :
    homogeneous (reindex σ z) (fun k => reindex σ (v k)) = permSign σ * homogeneous z v := by
  simp only [homogeneous,ContinuousAlternatingMap.smul_apply,smul_eq_mul,numerator_reindex,mass_reindex]
  ring

theorem holomorphicComponent_reindex (σ : Equiv.Perm (Fin 6)) (z : V) (v : Fin 4 → V) :
    holomorphicComponent (reindex σ z) (fun k => reindex σ (v k)) =
      permSign σ * holomorphicComponent z v := by
  simp only [holomorphicComponent,correctionNumerator,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    baseFour_reindex,contraction_reindex,mass_reindex]
  ring

end
end OMA.FermatFourfold.Pham.GlobalResidue
