import HodgeFermatPlaneClasses

/-! # Deforming a Fermat plane inside ambient projective five-space

Projectivizing a continuous family of injective linear maps gives a homotopy.
Keeping the first coordinate of each pair fixed lets the other coordinate shrink
to zero without losing injectivity.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open OMA.HolomorphicSurface
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev W := Fin 6 → ℂ

private def pointOfInjection (A : V →ₗ[ℂ] W) (hA : Function.Injective A)
    (x : projectorPlane) : points 5 := by
  let w := A x.property.choose
  exact ⟨projPt w, w, fun h => x.property.choose_spec.1 (hA (h.trans A.map_zero.symm)), rfl⟩

private theorem pointOfInjection_rep (A : V →ₗ[ℂ] W) (hA : Function.Injective A)
    (x : projectorPlane) {u : V} (hu : u ≠ 0) (he : projPt u = x.val) :
    (pointOfInjection A hA x).val = projPt (A u) := by
  obtain ⟨c,hc⟩ := scalar_multiple_of_projPt_eq hu (x.property.choose_spec.2.trans he.symm)
  have hn : c ≠ 0 := fun h => x.property.choose_spec.1 (by simp [hc,h])
  change projPt (A x.property.choose) = _
  rw [hc,map_smul,projector_scale _ hn]

private theorem continuous_pointOfInjection {T : Type*} [TopologicalSpace T]
    (F : T → V →ₗ[ℂ] W) (hf : Continuous (fun p : T × V => F p.1 p.2))
    (hinj : ∀ t, Function.Injective (F t)) :
    Continuous (fun q : T × projectorPlane => pointOfInjection (F q.1) (hinj q.1) q.2) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨j,hj⟩ := OMA.HodgeLineBundle.charts_cover q.2.property
  let v (p : T × projectorPlane) := OMA.HodgeLineBundle.frame p.2.val j
  have hchart : ∀ᶠ p : T × projectorPlane in 𝓝 q, p.2.val ∈ OMA.HodgeLineBundle.chart j :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((OMA.HodgeLineBundle.chart_open j).mem_nhds hj)
  have hv : ContinuousAt v q :=
    ((OMA.HodgeLineBundle.frame_continuousOn j).continuousAt
      ((OMA.HodgeLineBundle.chart_open j).mem_nhds hj)).comp (f := fun p : T × projectorPlane => p.2.val)
      (continuous_subtype_val.comp continuous_snd).continuousAt
  have hrep (p : T × projectorPlane) (h : p.2.val ∈ OMA.HodgeLineBundle.chart j) :
      v p ≠ 0 ∧ projPt (v p) = p.2.val := by
    refine ⟨fun hz => one_ne_zero ((OMA.HodgeLineBundle.frame_self h).symm.trans (congrFun hz j)), ?_⟩
    obtain ⟨u,hu,he⟩ := p.2.property
    change projPt (OMA.HodgeLineBundle.frame p.2.val j) = p.2.val
    rw [← he] at h ⊢
    have hp := (OMA.HodgeLineBundle.chart_projPt hu j).mp h
    rw [OMA.HodgeLineBundle.frame_projPt hu hp, projector_scale _ (inv_ne_zero hp)]
  have hjoint : ContinuousAt (fun p : T × projectorPlane => F p.1 (v p)) q :=
    hf.continuousAt.comp (continuous_fst.continuousAt.prodMk hv)
  have hn : F q.1 (v q) ≠ 0 :=
    fun h => (hrep q hj).1 (hinj _ (h.trans (F q.1).map_zero.symm))
  apply ((differentiableAt_projPt hn).continuousAt.comp
    (f := fun p : T × projectorPlane => F p.1 (v p)) hjoint).congr_of_eventuallyEq
  filter_upwards [hchart] with p hp
  exact pointOfInjection_rep _ (hinj p.1) p.2 (hrep p hp).1 (hrep p hp).2

/-- The map on projective points induced by an injective homogeneous linear map. -/
def projectiveMapOfInjection (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) (hA : Function.Injective A) :
    C(projectorPlane, points 5) where
  toFun := pointOfInjection A hA
  continuous_toFun := (continuous_pointOfInjection (fun _ : Unit => A)
    (A.toContinuousLinearMap.continuous.comp continuous_snd) (fun _ => hA)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

theorem projectiveMapOfInjection_rep (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) (hA : Function.Injective A)
    (x : projectorPlane) {u : Fin 3 → ℂ} (hu : u ≠ 0) (he : projPt u = x.val) :
    (projectiveMapOfInjection A hA x).val = projPt (A u) :=
  pointOfInjection_rep A hA x hu he

/-- Projectivize an entire path of injective homogeneous maps. -/
def projectiveHomotopyOfInjections {A B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)}
    (hA : Function.Injective A) (hB : Function.Injective B)
    (F : unitInterval → (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (hf : Continuous (fun q : unitInterval × (Fin 3 → ℂ) => F q.1 q.2))
    (hinj : ∀ t, Function.Injective (F t)) (h0 : F 0 = A) (h1 : F 1 = B) :
    (projectiveMapOfInjection A hA).Homotopy (projectiveMapOfInjection B hB) where
  toFun q := pointOfInjection (F q.1) (hinj q.1) q.2
  continuous_toFun := continuous_pointOfInjection F hf hinj
  map_zero_left x := by subst A; rfl
  map_one_left x := by subst B; rfl

namespace PlaneData

/-- Insert the three variables in the leading slots of the three coordinate pairs. -/
def coordinateEmbedding (P : PlaneData) : V →ₗ[ℂ] W :=
  LinearMap.pi fun j =>
    (![LinearMap.proj 0,0, LinearMap.proj 1,0, LinearMap.proj 2,0] :
      Fin 6 → V →ₗ[ℂ] ℂ) (P.order.symm j)

@[simp] theorem coordinateEmbedding_order (P : PlaneData) (u : V) (j : Fin 6) :
    P.coordinateEmbedding u (P.order j) = ![u 0,0,u 1,0,u 2,0] j := by
  simp only [coordinateEmbedding,LinearMap.pi_apply,Equiv.symm_apply_apply]
  fin_cases j <;> rfl

@[simp] theorem retraction_coordinateEmbedding (P : PlaneData) (u : V) :
    P.retraction (P.coordinateEmbedding u) = u := by
  ext i
  change P.coordinateEmbedding u (P.order (![0,2,4] i)) = u i
  rw [coordinateEmbedding_order]
  fin_cases i <;> rfl

theorem coordinateEmbedding_injective (P : PlaneData) : Function.Injective P.coordinateEmbedding :=
  (show Function.LeftInverse P.retraction P.coordinateEmbedding from P.retraction_coordinateEmbedding).injective

private def shrink (P : PlaneData) (t : unitInterval) : V →ₗ[ℂ] W :=
  P.coordinateEmbedding + (1 - ((t : ℝ) : ℂ)) • (P.embedding.toLinearMap - P.coordinateEmbedding)

/-- In ambient projective five-space every paired-coordinate plane deforms to its
leading-coordinate plane. The fixed retraction proves injectivity at every time. -/
def homotopyToCoordinate (P : PlaneData) :
    (projectiveMapOfInjection P.embedding.toLinearMap P.embedding_injective).Homotopy
      (projectiveMapOfInjection P.coordinateEmbedding P.coordinateEmbedding_injective) := by
  apply projectiveHomotopyOfInjections _ _ P.shrink
  · change Continuous fun q : unitInterval × V =>
      P.coordinateEmbedding q.2 + (1 - ((q.1 : ℝ) : ℂ)) • (P.embedding q.2 - P.coordinateEmbedding q.2)
    have hc : Continuous (fun q : unitInterval × V => P.coordinateEmbedding q.2) :=
      P.coordinateEmbedding.toContinuousLinearMap.continuous.comp continuous_snd
    exact hc.add ((continuous_const.sub
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).smul
      ((P.embedding.continuous.comp continuous_snd).sub hc))
  · intro t
    apply Function.LeftInverse.injective (g := P.retraction)
    intro u
    simp [shrink]
  · simp [shrink]
  · simp [shrink]

end PlaneData
end
end OMA.FermatFourfold
