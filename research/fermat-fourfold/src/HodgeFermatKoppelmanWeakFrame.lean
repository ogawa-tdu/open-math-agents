import HodgeFermatKoppelmanGlobalPrimitive
import HodgeFermatKoppelmanFrameAlgebra
import HodgeFermatKoppelmanLocalHomotopy

/-! Expansion of an actual antiholomorphic three-form in its four signed
flux coordinates. This gives its classical exterior derivative on every tuple. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open ResidueCharts Martinelli ContinuousAlternatingMap Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def antiSlotProp (T : TargetThree) := ∀ (v : Fin 3 → V) (j : Fin 3) (c : ℂ),
  T (Function.update v j (c • v j)) = star c * T v

private abbrev threeDec : DecidableEq (Fin 3) := inferInstance

private def conjugatedThree (T : TargetThree) (ht : antiSlotProp T) : V [⋀^Fin 3]→ₗ[ℂ] ℂ where
  toFun v := star (T v)
  map_update_add' v j x y := by rw [T.map_update_add,star_add]
  map_update_smul' v j c x := by
    rename_i inst
    have hi : inst = threeDec := Subsingleton.elim _ _
    subst inst
    have h := ht (Function.update v j x) j c
    simp only [Function.update_self,Function.update_idem] at h
    rw [h,star_mul,star_star,smul_eq_mul,mul_comm]
  map_eq_zero_of_eq' v i j h hij := by rw [T.map_eq_zero_of_eq v h hij,star_zero]

private abbrev stdFlux := fluxTriple (ContinuousLinearEquiv.refl ℂ V)
private def stdRow (i : Fin 4) : V := Pi.single i 1

private theorem frame_flux (i j : Fin 4) :
    antiThreeFrame j (stdFlux i) = if i = j then 1 else 0 := by
  have h := fluxTriple_det (ContinuousLinearEquiv.refl ℂ V) i (stdRow j)
  have hd : (ContinuousLinearEquiv.refl ℂ V).toContinuousLinearMap.det = 1 := LinearMap.det_id
  rw [hd,one_mul] at h
  change star ((Matrix.of (Fin.cons (stdRow j) (stdFlux i))).det) = _
  rw [h]
  by_cases he : i = j <;> simp [he,stdRow]

private theorem frame_anti (j : Fin 4) : antiSlotProp (antiThreeFrame j) := by
  intro v i c
  let D := TopCoefficient.volume.curryLeft (stdRow j)
  change star (D (Function.update v i (c • v i))) = star c * star (D v)
  simp [D.map_update_smul]

theorem flux_expansion (T : TargetThree) (ht : ∀ (v : Fin 3 → V) (j : Fin 3) (c : ℂ),
    T (Function.update v j (c • v j)) = star c * T v) :
    T = ∑ i : Fin 4, T (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i) • antiThreeFrame i := by
  let S := ∑ i : Fin 4, T (stdFlux i) • antiThreeFrame i
  have hs : antiSlotProp S := by
    intro v j c
    simp only [S,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.coe_smul,Pi.smul_apply,smul_eq_mul,
      frame_anti _ v j c,Finset.mul_sum,mul_left_comm (star c)]
  have hflux (i : Fin 4) : T (stdFlux i) = S (stdFlux i) := by
    simp [S,frame_flux,mul_ite]
  have hskip (i : Fin 4) : T (i.removeNth stdRow) = S (i.removeNth stdRow) := by
    have he := hflux i
    rw [show T (stdFlux i) = (-1:ℂ)^i.val * T (i.removeNth stdRow) from
      fluxTriple_removeNth T _ i, show S (stdFlux i) = (-1:ℂ)^i.val * S (i.removeNth stdRow) from
      fluxTriple_removeNth S _ i] at he
    exact mul_left_cancel₀ (by simp) he
  let t := conjugatedThree T ht
  let s := conjugatedThree S hs
  have he : t = s := by
    apply (Pi.basisFun ℂ (Fin 4)).ext_alternating
    intro q hq
    have order : ∀ q : Fin 3 → Fin 4, Function.Injective q →
        ∃ i : Fin 4, ∃ p : Equiv.Perm (Fin 3), ∀ k, q k = i.succAbove (p k) := by decide
    obtain ⟨i,p,hp⟩ := order q hq
    have hr : (fun k => (Pi.basisFun ℂ (Fin 4)) (q k)) = (i.removeNth stdRow) ∘ p := by
      funext k
      rw [hp,Pi.basisFun_apply]
      rfl
    rw [hr,t.map_perm,s.map_perm]
    exact congrArg _ (congrArg star (hskip i))
  ext v
  exact star_injective (congrArg (fun L : V [⋀^Fin 3]→ₗ[ℂ] ℂ => L v) he)

theorem dbar_flux_expansion (B : ProjectiveChart) (F : ProjectiveThreeForm) {y : V} (hy : y ∈ B.target)
    (hreg : ∀ i, DifferentiableAt ℝ
      (fun z => F.chart B z (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) y) (v : Fin 4 → V) :
    dbarThree (F.chart B) y v =
      (∑ i, wirtinger (fun z => F.chart B z (fluxTriple (ContinuousLinearEquiv.refl ℂ V) i)) y i) *
        ProjectiveChart.antiTopFrame v := by
  let g (i : Fin 4) (z : V) := F.chart B z (stdFlux i)
  let G (i : Fin 4) (z : V) := g i z • antiThreeFrame i
  have hG (i : Fin 4) : DifferentiableAt ℝ (G i) y := (hreg i).smul_const _
  have he : F.chart B =ᶠ[𝓝 y] ∑ i : Fin 4, G i := by
    filter_upwards [B.hol.1.mem_nhds hy] with z hz
    simpa only [Finset.sum_apply] using flux_expansion (F.chart B z) (F.antiSlot B z hz)
  have de (u : Fin 4 → V) : extDeriv (F.chart B) y u = ∑ i, extDeriv (G i) y u := by
    rw [extDeriv,he.fderiv_eq (𝕜 := ℝ),fderiv_sum (fun i _ => hG i)]
    change ((alternatizeUncurryFinCLM ℝ V ℂ) (∑ i, fderiv ℝ (G i) y)) u = _
    rw [_root_.map_sum,ContinuousAlternatingMap.sum_apply]
    rfl
  unfold dbarThree
  rw [de,de,← Finset.sum_add_distrib,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact dbarThree_smul_frame (hreg i) i v

end
end OMA.FermatFourfold.Pham.KoppelmanOff
