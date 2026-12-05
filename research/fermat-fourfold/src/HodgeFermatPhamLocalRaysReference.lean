import HodgeFermatPhamLocalRaysTarget
import HodgeFermatPhamPlaneCalibration

/-! The positive local coefficient map agrees near the concrete interior
parameter with the surviving simplex of the named projective plane cycle. -/
namespace OMA.FermatFourfold.Pham.PlaneCalibration
open OMA.S_wp_hodge_conjecture OMA.SegreGeometry OMA.ProjectiveLineCycle
open OMA.SegreQuadratic OMA.SegreQuadratic.SplitRoot AlgebraicTopology Filter Topology
noncomputable section

@[local simp] private theorem v₃ {A : Type*} (a b c : A) : ![a,b,c] (2 : Fin 3) = c := rfl
@[local simp] private theorem v₅₂ {A : Type*} (a b c d e : A) : ![a,b,c,d,e] (2 : Fin 5) = c := rfl
@[local simp] private theorem v₅₃ {A : Type*} (a b c d e : A) : ![a,b,c,d,e] (3 : Fin 5) = d := rfl
@[local simp] private theorem v₅₄ {A : Type*} (a b c d e : A) : ![a,b,c,d,e] (4 : Fin 5) = e := rfl

private theorem continuous_weight (i : Fin 5) : Continuous (fun t : BarySimplex 4 => t.val i) :=
  (continuous_apply i).comp continuous_subtype_val

def referenceOffset (t : BarySimplex 4) : Coordinates :=
  ((t.val 1 - 2/14 : ℝ) + Complex.I * (t.val 2 - 1/14 : ℝ),
   (t.val 3 - 5/14 : ℝ) + Complex.I * (t.val 4 - 5/14 : ℝ))

theorem referenceOffset_continuous : Continuous referenceOffset := by
  have c (i : Fin 5) (a : ℝ) : Continuous (fun t : BarySimplex 4 => ((t.val i-a : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_weight i).sub continuous_const)
  exact ((c 1 (2/14)).add (continuous_const.mul (c 2 (1/14)))).prodMk
    ((c 3 (5/14)).add (continuous_const.mul (c 4 (5/14))))
@[simp] theorem referenceOffset_parameter : referenceOffset parameter = 0 := by
  apply Prod.ext <;> norm_num [referenceOffset,parameter]

private abbrev leftWeights (t : BarySimplex 4) := _root_.stdSimplex.map (xPath 0) t
private abbrev rightWeights (t : BarySimplex 4) := _root_.stdSimplex.map (yPath 0) t

private theorem weights (t : BarySimplex 4) :
    (leftWeights t).val = ![t.val 0,t.val 1,t.val 2+t.val 3+t.val 4] ∧
    (rightWeights t).val = ![t.val 0+t.val 1+t.val 2,t.val 3,t.val 4] := by
  have hc (f : Fin 5 → Fin 3) (j : Fin 3) :
      (_root_.stdSimplex.map f t).val j = ∑ i : Fin 5, if f i = j then t.val i else 0 := by
    simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,Finset.sum_filter,eq_comm]
    rfl
  constructor <;> funext j <;> rw [hc] <;> fin_cases j <;>
    simp (config := {decide := true}) [xPath,yPath,Fin.sum_univ_succ,add_assoc]

private theorem offsets (t : BarySimplex 4) :
    triangleCoords (leftWeights t) = firstCenter+(shuffleShear 1 (referenceOffset t)).1 ∧
    triangleCoords (rightWeights t) = secondCenter+(shuffleShear 1 (referenceOffset t)).2 := by
  obtain ⟨h₁,h₂⟩ := weights t
  constructor <;> apply Complex.ext <;>
    simp [triangleCoords,firstCenter,secondCenter,referenceOffset,shuffleShear,h₁,h₂,
      Complex.mul_re,Complex.mul_im]
  ring

private theorem near_minimum :
    ∀ᶠ t in 𝓝 parameter,
      (triangleMin (leftWeights t) = (leftWeights t).val 0 ∧ 0 < (leftWeights t).val 0) ∧
      (triangleMin (rightWeights t) = (rightWeights t).val 0 ∧ 0 < (rightWeights t).val 0) := by
  have cg (f : Fin 5 → Fin 3) (j : Fin 3) :
      Continuous (fun t : BarySimplex 4 => (_root_.stdSimplex.map f t).val j) := by
    have he : (fun t : BarySimplex 4 => (_root_.stdSimplex.map f t).val j) =
        fun t : BarySimplex 4 => ∑ i ∈ Finset.univ.filter (fun i => f i = j), t.val i := by
      funext t
      simp [_root_.stdSimplex.map,FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
      rfl
    rw [he]
    exact continuous_finsetSum _ fun i _ => continuous_weight i
  have positiveMin (f : Fin 5 → Fin 3)
      (hz : 0 < (_root_.stdSimplex.map f parameter).val 0)
      (h₁ : (_root_.stdSimplex.map f parameter).val 0 < (_root_.stdSimplex.map f parameter).val 1)
      (h₂ : (_root_.stdSimplex.map f parameter).val 0 < (_root_.stdSimplex.map f parameter).val 2) :
      ∀ᶠ t in 𝓝 parameter, triangleMin (_root_.stdSimplex.map f t) = (_root_.stdSimplex.map f t).val 0 ∧
        0 < (_root_.stdSimplex.map f t).val 0 := by
    filter_upwards [continuousAt_const.eventually_lt (cg f 0).continuousAt hz,
      (cg f 0).continuousAt.eventually_lt (cg f 1).continuousAt h₁,
      (cg f 0).continuousAt.eventually_lt (cg f 2).continuousAt h₂] with t h₀ h₁' h₂'
    exact ⟨min_eq_left (le_min h₁'.le h₂'.le), h₀⟩
  apply Filter.Eventually.and
  · apply positiveMin <;> rw [(weights parameter).1] <;> norm_num [parameter]
  · apply positiveMin <;> rw [(weights parameter).2] <;> norm_num [parameter]

/-- Actual monic coefficients after restoring the constant term of the
centered regular map, in the order (linear coefficient, constant coefficient). -/
def coefficientChart (y : Coordinates) : projectorPlane :=
  monicQuadratic (-(leftRoot+rightRoot) + y.1) (leftRoot*rightRoot + y.2)

theorem reference_local_formula :
    ∀ᶠ t in 𝓝 parameter, ∃ h : referenceOffset t ∈ regularPatch,
      referenceSimplex true true 0 t =
        coefficientChart ((TopPair.Hom.fst regularMap) ⟨referenceOffset t,h⟩) := by
  have hcont : Tendsto referenceOffset (𝓝 parameter) (𝓝 0) := by
    simpa using (referenceOffset_continuous.tendsto parameter)
  filter_upwards [hcont regularPatch_mem_nhds,near_minimum] with t h hm
  refine ⟨h,?_⟩
  let a := leftWeights t
  let b := rightWeights t
  let z : ↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}) :=
    ⟨(lineSimplex a,lineSimplex b),lineSimplex_mem a,lineSimplex_mem b⟩
  have he : z = orderedRoots (triangleRoot (triangleCoords a)) (triangleRoot (triangleCoords b)) :=
    Subtype.ext (Prod.ext (lineSimplex_triangleRoot a hm.1.1 hm.1.2)
      (lineSimplex_triangleRoot b hm.2.1 hm.2.2))
  change quadraticMap z = coefficientChart ((TopPair.Hom.fst regularMap) ⟨referenceOffset t,h⟩)
  rw [he,orderedRoots_image]
  unfold coefficientChart
  rw [regularMap_apply]
  obtain ⟨h₁,h₂⟩ := offsets t
  change triangleCoords a = _ at h₁
  change triangleCoords b = _ at h₂
  rw [h₁,h₂]
  congr 1 <;> simp [monicCoefficientMap,regular_roots.1,regular_roots.2,leftRoot,rightRoot]

end
end OMA.FermatFourfold.Pham.PlaneCalibration
