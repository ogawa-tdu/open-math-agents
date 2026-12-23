import HodgeFermatPlaneCapLine
import HodgeFermatSmoothLine
import HodgeShuffleHomology

/-! # Smooth representatives on the linear planes of the Fermat cubic

The staircase maps on a product of simplices extend affinely to the full
parameter spaces. Multiplying two globally nonvanishing binary forms provides
a smooth lift for each resulting four-simplex, including at infinity.
-/

namespace OMA.FermatFourfold.SmoothPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreProducts OMA.SegreQuadratic OMA.ProjectiveLineCycle

noncomputable section

/-- Homogeneous coordinates for a line simplex on all of its affine parameter space. -/
def HasBinaryLift (s : Simplex 2 (HSpace 2)) : Prop :=
  ∃ v : Param 2 → Fin 3 → ℂ, (∀ r : ℕ, ContDiff ℝ r v) ∧
    (∀ x, v x ≠ 0) ∧ (∀ x, v x 2 = 0) ∧
    ∀ b : BarySimplex 2, s b = projPt (v (fun i => b.val i.succ))

private def weight (x : Param 4) : Fin 5 → ℝ := Fin.cons (1 - ∑ i, x i) x

private theorem weight_eq (b : BarySimplex 4) :
    weight (fun i => b.val i.succ) = b.val := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change 1 - ∑ j : Fin 4, b.val j.succ = b.val 0
  have hb := b.property.2
  rw [Fin.sum_univ_succ] at hb
  linarith

private def faceCoordinates (f : Fin 5 → Fin 3) (x : Param 4) : Param 2 :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j => f j = i.succ), weight x j

private theorem faceCoordinates_smooth (f : Fin 5 → Fin 3) (r : ℕ) :
    ContDiff ℝ r (faceCoordinates f) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.sum
  intro j _
  refine Fin.cases ?_ (fun k => ?_) j
  · change ContDiff ℝ r (fun x : Param 4 => 1 - ∑ t, x t)
    fun_prop
  · exact contDiff_apply ℝ ℝ k

private theorem faceCoordinates_eq (f : Fin 5 → Fin 3) (b : BarySimplex 4) :
    faceCoordinates f (fun i => b.val i.succ) =
      fun i => (_root_.stdSimplex.map f b).val i.succ := by
  funext i
  simp [faceCoordinates, weight_eq, _root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp

private theorem binaryProduct_smooth {u v : Param 4 → Fin 3 → ℂ} {r : ℕ}
    (hu : ContDiff ℝ r u) (hv : ContDiff ℝ r v) :
    ContDiff ℝ r (fun x => binaryProduct (u x) (v x)) := by
  apply contDiff_pi.mpr
  intro i
  have U := contDiff_pi.mp hu
  have V := contDiff_pi.mp hv
  fin_cases i
  · exact (U 0).mul (V 0)
  · exact ((U 0).mul (V 1)).add ((U 1).mul (V 0))
  · exact (U 1).mul (V 1)

/-- The map sending an ordered pair of roots to the corresponding point of a Fermat plane. -/
def parametrization (P : PlaneData) :
    C(↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}), P.carrier) :=
  (⟨P.projectiveHomeomorph, P.projectiveHomeomorph.continuous⟩ :
    C(projectorPlane, P.carrier)).comp quadraticMap

/-- Half the ordered product gives the normalization of the plane cycle. -/
def cycle (P : PlaneData) (a : twoCycles (planeCoordinates {0,1})) : fourCycles P.carrier :=
  (1/2 : ℚ) • moveFourCycles (parametrization P) (shuffleCycles _ _ a a)

private theorem stair_smooth (P : PlaneData) {s t : Simplex 2 (HSpace 2)}
    (hs : HasBinaryLift s) (ht : HasBinaryLift t) (f g : Fin 5 → Fin 3)
    (h : ∀ b, stair s t f g b ∈ planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :
    IsSmoothSimplex (imageSimplexOn (parametrization P) (stair s t f g) h) := by
  obtain ⟨u, us, un, uz, ue⟩ := hs
  obtain ⟨v, vs, vn, vz, ve⟩ := ht
  let w (x : Param 4) := binaryProduct (u (faceCoordinates f x)) (v (faceCoordinates g x))
  have wn (x) : w x ≠ 0 := binaryProduct_ne_zero (un _) (vn _) (uz _) (vz _)
  refine ⟨fun x => projPt (P.embedding (w x)), fun r => SmoothLine.contDiff_projPt_comp _ r ?_ ?_, ?_⟩
  · exact (P.embedding.restrictScalars ℝ).contDiff.comp (binaryProduct_smooth
      ((us r).comp (faceCoordinates_smooth f r)) ((vs r).comp (faceCoordinates_smooth g r)))
  · exact fun x he => wn x (P.embedding_injective (he.trans P.embedding.map_zero.symm))
  · intro b
    let x : Param 4 := fun i => b.val i.succ
    have eq : (quadraticMap ⟨stair s t f g b, h b⟩).val = projPt (w x) := by
      change quadraticValue (s (_root_.stdSimplex.map f b)) (t (_root_.stdSimplex.map g b)) = _
      rw [ue, ve, quadraticValue_projectors (un _) (vn _)]
      simp only [w, x, faceCoordinates_eq]
    have ee : quadraticMap ⟨stair s t f g b, h b⟩ = ⟨projPt (w x), w x, wn x, rfl⟩ :=
      Subtype.ext eq
    change projPt (P.embedding (w x)) = (P.projectiveHomeomorph (quadraticMap _)).val
    rw [ee]
    exact (P.projectiveHomeomorph_rep _ (wn x)).symm

private theorem stair_unit_smooth (P : PlaneData) {s t : Simplex 2 (HSpace 2)}
    (hs : HasBinaryLift s) (ht : HasBinaryLift t)
    (hS : ∀ b, s b ∈ planeCoordinates {0,1}) (hT : ∀ b, t b ∈ planeCoordinates {0,1})
    (f g : Fin 5 → Fin 3) :
    moveChain (parametrization P) 4 (unitChain (stair s t f g)) ∈ smoothChains 5 4 := by
  classical
  have h (b : BarySimplex 4) : stair s t f g b ∈ planeCoordinates {0,1} ×ˢ planeCoordinates {0,1} :=
    ⟨hS _, hT _⟩
  rw [unitChain, moveChain_single_on _ _ h]
  intro d hd
  by_cases he : imageSimplexOn (parametrization P) (stair s t f g) h = d
  · subst d
    exact stair_smooth P hs ht f g h
  · simp [he] at hd

private theorem push_shuffle_simplex (P : PlaneData) {s t : Simplex 2 (HSpace 2)}
    (hs : HasBinaryLift s) (ht : HasBinaryLift t)
    (hS : ∀ b, s b ∈ planeCoordinates {0,1}) (hT : ∀ b, t b ∈ planeCoordinates {0,1}) :
    moveChain (parametrization P) 4 (shuffle22Simplex s t) ∈ smoothChains 5 4 := by
  have single := stair_unit_smooth P hs ht hS hT
  unfold shuffle22Simplex
  simp only [map_add, map_sub]
  let M := smoothChains 5 4
  exact M.add_mem (M.sub_mem (M.add_mem (M.add_mem (M.sub_mem (single _ _) (single _ _))
    (single _ _)) (single _ _)) (single _ _)) (single _ _)

theorem cycle_isSmooth (P : PlaneData) (a : twoCycles (planeCoordinates {0,1}))
    (ha : ∀ s, a.val s ≠ 0 → HasBinaryLift s) :
    IsSmoothChain (cycle P a).val := by
  classical
  change (1/2 : ℚ) • (moveChain (parametrization P) 4 (shuffle22 a.val a.val)) ∈ smoothChains 5 4
  apply (smoothChains 5 4).smul_mem
  have ea : (∑ s ∈ a.val.support, Finsupp.single s (a.val s)) = a.val := Finsupp.sum_single _
  rw [← ea]
  simp only [map_sum, LinearMap.sum_apply]
  apply (smoothChains 5 4).sum_mem
  intro t ht
  apply (smoothChains 5 4).sum_mem
  intro s hs
  rw [shuffle22_single, map_smul]
  apply (smoothChains 5 4).smul_mem
  exact push_shuffle_simplex P (ha _ (Finsupp.mem_support_iff.mp hs))
    (ha _ (Finsupp.mem_support_iff.mp ht)) (a.property.1 _ (Finsupp.mem_support_iff.mp hs))
      (a.property.1 _ (Finsupp.mem_support_iff.mp ht))

theorem smoothLine_lifts (s : Simplex 2 (HSpace 2)) (hs : SmoothLine.cycle.val s ≠ 0) :
    HasBinaryLift s := by
  classical
  by_cases h : s = SmoothLine.triangle
  · subst s
    exact ⟨SmoothLine.polynomialVector, SmoothLine.polynomialVector_smooth,
      SmoothLine.polynomialVector_ne, SmoothLine.polynomialVector_last, SmoothLine.triangle_eq_projector⟩
  by_cases h' : s = ContinuousMap.const _ infinityPoint
  · subst s
    exact ⟨fun _ => ![1,0,0], fun _ => contDiff_const, fun _ he => one_ne_zero (congrFun he 0),
      fun _ => rfl, fun _ => rfl⟩
  simp [SmoothLine.cycle_chain, unitChain, Ne.symm h, Ne.symm h'] at hs

theorem smoothLine_cycle_isSmooth (P : PlaneData) :
    IsSmoothChain (cycle P SmoothLine.cycle).val := cycle_isSmooth P _ smoothLine_lifts

end
end OMA.FermatFourfold.SmoothPlane
