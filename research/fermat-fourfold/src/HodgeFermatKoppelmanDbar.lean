import HodgeFermatMartinelliTopFrame

/-! Realization of a polarized target three-form at (z, conjugate z).
The (0,4) component of its real exterior derivative differentiates only
the second holomorphic variable. -/
namespace OMA.FermatFourfold.Pham.KoppelmanDbar
open ContinuousAlternatingMap
noncomputable section

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev Three (n : ℕ) := Space n [⋀^Fin 3]→L[ℂ] ℂ

def conjugation (n : ℕ) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

@[simp] theorem conjugation_apply {n : ℕ} (v : Space n) : conjugation n v = star v := rfl

private def diagonal (n : ℕ) : Space n →L[ℝ] (Space n × Space n) :=
  (ContinuousLinearMap.id ℝ _).prod (conjugation n)

def realize {n : ℕ} (F : Space n × Space n → Three n) (z : Space n) :
    Space n [⋀^Fin 3]→L[ℝ] ℂ :=
  ((F (z, star z)).restrictScalars ℝ).compContinuousLinearMap (conjugation n)

theorem realize_diff {n : ℕ} {F : Space n × Space n → Three n} {z : Space n}
    (h : DifferentiableAt ℂ F (z,star z)) : DifferentiableAt ℝ (realize F) z := by
  let r : Three n →L[ℝ] (Space n [⋀^Fin 3]→L[ℝ] ℂ) :=
    (restrictScalarsLI ℝ).toContinuousLinearMap
  exact (compContinuousLinearMapCLM (conjugation n)).differentiableAt.comp z
    (r.differentiableAt.comp z ((h.restrictScalars ℝ).comp z (diagonal n).differentiableAt))

private theorem split_direction {n : ℕ} (L : Space n × Space n →L[ℂ] ℂ) (v : Space n) :
    (L (v, star v) + Complex.I * L (Complex.I • v, (-Complex.I) • star v)) / 2 =
      L (0, star v) := by
  have h₁ : (v,star v) = (v,0) + (0,star v) := by simp
  have h₂ : (Complex.I • v, (-Complex.I) • star v) =
      Complex.I • (v,0) - Complex.I • (0,star v) := by ext <;> simp
  rw [h₁,h₂,map_add,map_sub,map_smul,map_smul]
  simp only [smul_eq_mul]
  linear_combination (L (v,0) - L (0,star v)) / 2 * Complex.I_sq

/-- Projection onto type (0,4), expressed using the actual real exterior
derivative and rotation of all four arguments by i. -/
theorem realization_dbar {n : ℕ} {F : Space n × Space n → Three n} {z : Space n}
    (h : DifferentiableAt ℂ F (z,star z)) (v : Fin 4 → Space n) :
    (extDeriv (realize F) z v + extDeriv (realize F) z (fun j => Complex.I • v j)) / 2 =
      extDeriv (fun t => F (z,t)) (star z) (fun j => star (v j)) := by
  let L (i : Fin 4) := fderiv ℂ (fun p => F p (fun j => star (i.removeNth v j))) (z,star z)
  have hL (i : Fin 4) : HasFDerivAt
      (fun p => F p (fun j => star (i.removeNth v j))) (L i) (z,star z) :=
    (h.continuousAlternatingMap_apply_const _).hasFDerivAt
  let ι : Space n →L[ℂ] (Space n × Space n) :=
    (0 : Space n →L[ℂ] Space n).prod (ContinuousLinearMap.id ℂ _)
  have hinc : HasFDerivAt (fun t : Space n => (z,t)) ι (star z) :=
    (hasFDerivAt_const z _).prodMk (hasFDerivAt_id _)
  have hreal (i : Fin 4) : HasFDerivAt (fun y => realize F y (i.removeNth v))
      (((L i).restrictScalars ℝ).comp (diagonal n)) z := by
    have hdiag : HasFDerivAt (fun y : Space n => (y,star y)) (diagonal n) z :=
      (diagonal n).hasFDerivAt
    exact ((hL i).restrictScalars ℝ).comp z hdiag
  have hrot (i : Fin 4) : (fun y => realize F y (i.removeNth (fun j => Complex.I • v j))) =
      fun y => Complex.I * realize F y (i.removeNth v) := by
    funext y
    change F _ (fun j => star (Complex.I • i.removeNth v j)) =
      Complex.I * F _ (fun j => star (i.removeNth v j))
    have hs (u : Space n) : star (Complex.I • u) = (-Complex.I) • star u := by
      ext k
      simp
    simp_rw [hs]
    rw [map_smul_univ]
    simp [smul_eq_mul, pow_succ]
  have hpartial : DifferentiableAt ℂ (fun t => F (z,t)) (star z) := h.comp (star z) hinc.differentiableAt
  rw [extDeriv_apply (realize_diff h), extDeriv_apply (realize_diff h),
    extDeriv_apply hpartial, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hreal i).fderiv,hrot,((hreal i).const_mul Complex.I).fderiv]
  have ht : HasFDerivAt (fun t => F (z,t) (fun j => star (i.removeNth v j)))
      ((L i).comp ι) (star z) := (hL i).comp (star z) hinc
  change _ = (-1 : ℤ)^i.val • fderiv ℂ (fun t => F (z,t) (fun j => star (i.removeNth v j))) (star z) _
  rw [ht.fderiv]
  change ((-1 : ℤ)^i.val • L i (v i,star (v i)) +
    (-1 : ℤ)^i.val • (Complex.I * L i (Complex.I • v i,star (Complex.I • v i)))) / 2 =
    (-1 : ℤ)^i.val • L i (0,star (v i))
  have hs : star (Complex.I • v i) = (-Complex.I) • star (v i) := by ext k; simp
  rw [hs]
  have hsplit := split_direction (L i) (v i)
  rw [← hsplit]
  simp only [zsmul_eq_mul]
  ring

end
end OMA.FermatFourfold.Pham.KoppelmanDbar
