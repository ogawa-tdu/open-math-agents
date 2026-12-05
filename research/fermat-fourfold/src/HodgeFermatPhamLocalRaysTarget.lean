import HodgeFermatPhamLocalRaysTriangle

/-! The regular positive shuffle branch of the named projective plane
cycle, centered at barycentric weights (1,2,1,5,5)/14. -/
namespace OMA.SegreQuadratic.SplitRoot
open AlgebraicTopology CategoryTheory Filter Topology
noncomputable section

def firstCenter : ℂ := ⟨2/14,11/14⟩
def secondCenter : ℂ := ⟨5/14,5/14⟩

private theorem firstInterior : Interior firstCenter := by
  constructor <;> norm_num [firstCenter, weightZero, sumParts]
private theorem secondInterior : Interior secondCenter := by
  constructor <;> norm_num [secondCenter, weightZero, sumParts]

abbrev firstRoot := triangleRoot firstCenter
abbrev secondRoot := triangleRoot secondCenter

theorem regular_roots : firstRoot = (⟨-1,-10⟩ : ℂ) ∧ secondRoot = (⟨-1/4,-1/4⟩ : ℂ) := by
  constructor <;> apply Complex.ext <;>
    norm_num [firstRoot,secondRoot,triangleRoot,firstCenter,secondCenter,weightZero,sumParts,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

private theorem roots_ne : firstRoot ≠ secondRoot := by
  rw [regular_roots.1,regular_roots.2]
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- The first staircase shuffle in the independent coordinates u₁,u₂,u₃,u₄
adds u₃+u₄ to u₂. Varying the coefficient gives a path through shears. -/
def shuffleShear (t : ℝ) (u : Coordinates) : Coordinates :=
  (u.1 + Complex.I * (t * (u.2.re+u.2.im) : ℝ),u.2)

private theorem shear_ne (t : ℝ) {u : Coordinates} (hu : u ≠ 0) : shuffleShear t u ≠ 0 := by
  intro h
  have hy : u.2 = 0 := congrArg Prod.snd h
  exact hu (Prod.ext (by simpa [shuffleShear,hy] using congrArg Prod.fst h) hy)

private abbrev displacement := rootDisplacement firstCenter secondCenter

def regularPatch : Set Coordinates := {u | shuffleShear 1 u ∈ trianglePatch firstCenter secondCenter ∧
  displacement (shuffleShear 1 u) ∈ chart firstRoot secondRoot}

private theorem shear_cont : Continuous (fun p : ℝ × Coordinates => shuffleShear p.1 p.2) := by
  unfold shuffleShear
  fun_prop

theorem regularPatch_mem_nhds : regularPatch ∈ 𝓝 (0 : Coordinates) := by
  have hc : Continuous (shuffleShear 1) := shear_cont.comp (continuous_const.prodMk continuous_id)
  have c₁ : ContinuousAt (fun u : Coordinates => triangleRoot (firstCenter + (shuffleShear 1 u).1)) 0 := by
    unfold triangleRoot weightZero sumParts shuffleShear
    fun_prop (disch := norm_num [firstCenter])
  have cz : ContinuousAt (fun u : Coordinates => ‖(displacement (shuffleShear 1 u)).1‖) 0 := by
    exact (c₁.sub continuousAt_const).norm
  have h₁ : ∀ᶠ u in 𝓝 (0 : Coordinates), 0 < weightZero firstCenter - sumParts (shuffleShear 1 u).1 :=
    continuousAt_const.eventually_lt
      (show Continuous (fun u : Coordinates => weightZero firstCenter - sumParts (shuffleShear 1 u).1) by
        unfold sumParts; fun_prop).continuousAt (by norm_num [shuffleShear,firstCenter,weightZero,sumParts])
  have h₂ : ∀ᶠ u in 𝓝 (0 : Coordinates), 0 < weightZero secondCenter - sumParts (shuffleShear 1 u).2 :=
    continuousAt_const.eventually_lt
      (show Continuous (fun u : Coordinates => weightZero secondCenter - sumParts (shuffleShear 1 u).2) by
        unfold sumParts; fun_prop).continuousAt (by norm_num [shuffleShear,secondCenter,weightZero,sumParts])
  have h₃ : ∀ᶠ u in 𝓝 (0 : Coordinates), ‖(displacement (shuffleShear 1 u)).1‖ < ‖secondRoot-firstRoot‖ :=
    cz.eventually_lt continuousAt_const (by
      simpa [shuffleShear,displacement,rootDisplacement] using norm_pos_iff.mpr (sub_ne_zero.mpr roots_ne.symm))
  exact (h₁.and h₂).and h₃

def regularPair : TopPair := TopPair.ofSubset (X := TopCat.of regularPatch) {u | u.val ≠ 0}

private def patchMap (V : Set Coordinates) (f : C(regularPatch,V))
    (hf : ∀ u : regularPatch, u.val ≠ 0 → (f u).val ≠ 0) :
    regularPair ⟶ TopPair.ofSubset (X := TopCat.of V) {u | u.val ≠ 0} :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom (Y := TopCat.of {u : V | u.val ≠ 0})
    ⟨fun u : {u : regularPatch | u.val ≠ 0} => ⟨f u.val,hf u.val u.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

private def triangleInput : C(regularPatch,trianglePatch firstCenter secondCenter) :=
  ⟨fun u => ⟨shuffleShear 1 u.val,u.property.1⟩,
    (shear_cont.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
private def toTriangle : regularPair ⟶ trianglePair firstCenter secondCenter :=
  patchMap _ triangleInput fun _ h => shear_ne 1 h

private def rootInput : C(regularPatch,chart firstRoot secondRoot) :=
  ⟨fun u => ⟨displacement (shuffleShear 1 u.val),u.property.2⟩,
    ((continuous_rootDisplacement firstCenter secondCenter).comp
      triangleInput.continuous).subtype_mk _⟩
private def toRoot : regularPair ⟶ sourcePair firstRoot secondRoot :=
  patchMap _ rootInput fun u h =>
    rootDisplacement_ne firstCenter secondCenter firstInterior secondInterior (triangleInput u) (shear_ne 1 h)

private def shearAt (t : unitInterval) : regularPair ⟶ targetPair := by
  have h : Continuous (fun u : regularPatch => shuffleShear t u.val) :=
    shear_cont.comp (continuous_const.prodMk continuous_subtype_val)
  exact TopPair.ofHom (TopCat.ofHom ⟨_,h⟩)
    (TopCat.ofHom (Y := TopCat.of {u : Coordinates | u ≠ 0})
      ⟨fun u : {u : regularPatch | u.val ≠ 0} => ⟨shuffleShear t u.val.val,shear_ne t u.property⟩,
        (h.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

private def shearHomotopy : TopPair.Homotopy (shearAt 0) (shearAt 1) where
  fst := {
    toFun := fun p : unitInterval × regularPatch => shuffleShear p.1 p.2.val
    continuous_toFun := shear_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  snd := {
    toFun := fun p : unitInterval × {u : regularPatch | u.val ≠ 0} =>
      ⟨shuffleShear p.1 p.2.val.val,shear_ne p.1 p.2.property⟩
    continuous_toFun := (shear_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  w := by ext; rfl

def regularInclusion : regularPair ⟶ targetPair := shearAt 0
def regularMap : regularPair ⟶ targetPair := toRoot ≫ branchMap firstRoot secondRoot

theorem regularInclusion_apply (u : regularPatch) : (TopPair.Hom.fst regularInclusion) u = u.val := by
  change shuffleShear 0 u.val = u.val
  simp [shuffleShear]

theorem regularMap_apply (u : regularPatch) : (TopPair.Hom.fst regularMap) u =
    monicCoefficientMap (triangleRoot (firstCenter+(shuffleShear 1 u.val).1),
      triangleRoot (secondCenter+(shuffleShear 1 u.val).2)) - monicCoefficientMap (firstRoot,secondRoot) := by
  change (TopPair.Hom.fst (branchMap firstRoot secondRoot)) (rootInput u) = _
  rw [branchMap_apply _ _ roots_ne]
  simp [centered,rootInput,displacement,rootDisplacement]
  rfl

private theorem regularPair_ext {f g : regularPair ⟶ targetPair}
    (h : ∀ u : regularPatch, TopPair.Hom.fst f u = TopPair.Hom.fst g u) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply ConcreteCategory.hom_ext
    intro u
    apply Subtype.ext
    change targetPair.map (TopPair.Hom.snd f u) = targetPair.map (TopPair.Hom.snd g u)
    rw [TopPair.Hom.w_apply, TopPair.Hom.w_apply]
    exact h _
  · apply ConcreteCategory.hom_ext
    exact h

/-- At the regular value of the named plane cycle the simplex parameterization
of its positive shuffle branch preserves the local generator in complex
coefficient order (b,c), where the quadratic is X²+bX+c. -/
theorem regularMap_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) :
    (Hatcher.Relative.homologyFunctor R 4).map regularMap =
      (Hatcher.Relative.homologyFunctor R 4).map regularInclusion := by
  let t := triangleTime firstCenter secondCenter firstInterior secondInterior
  let H := Hatcher.Relative.homologyFunctor R 4
  have h₁ : toRoot ≫ includeChart firstRoot secondRoot = toTriangle ≫ t 1 := by
    apply regularPair_ext
    intro u
    change (TopPair.Hom.fst (includeChart firstRoot secondRoot)) (rootInput u) =
      (TopPair.Hom.fst (triangleTime firstCenter secondCenter firstInterior secondInterior 1)) (triangleInput u)
    rw [includeChart_apply,triangleTime_one]
    rfl
  have h₂ : toTriangle ≫ t 0 = shearAt 1 := by
    apply regularPair_ext
    intro u
    exact triangleTime_zero firstCenter secondCenter firstInterior secondInterior (triangleInput u)
  calc
    _ = H.map toRoot ≫ H.map (branchMap firstRoot secondRoot) := H.map_comp _ _
    _ = H.map toRoot ≫ H.map (includeChart firstRoot secondRoot) :=
      congrArg (fun k => H.map toRoot ≫ k) (branchMap_homology R firstRoot secondRoot)
    _ = H.map (toRoot ≫ includeChart firstRoot secondRoot) := (H.map_comp _ _).symm
    _ = H.map (toTriangle ≫ t 1) := congrArg H.map h₁
    _ = H.map toTriangle ≫ H.map (t 1) := H.map_comp _ _
    _ = H.map toTriangle ≫ H.map (t 0) := congrArg (fun k => H.map toTriangle ≫ k)
      (triangleTime_homology R firstCenter secondCenter firstInterior secondInterior)
    _ = H.map (toTriangle ≫ t 0) := (H.map_comp _ _).symm
    _ = H.map (shearAt 1) := congrArg H.map h₂
    _ = _ := (Hatcher.Relative.congr_homologyMap shearHomotopy R 4).symm

end
end OMA.SegreQuadratic.SplitRoot
