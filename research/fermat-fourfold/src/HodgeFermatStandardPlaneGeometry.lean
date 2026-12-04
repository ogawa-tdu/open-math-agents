import HodgeFermatPlaneIntersections
import HodgeSurfaceTangent
import HodgePlaneCells
import Hatcher.Singular.ContractibleAmbientRelative
import HodgeCellularSingular
import Mathlib.Analysis.Convex.Contractible
import HodgeFermatLinePurity

/-! # Two intersection examples for the standard plane on the Fermat cubic

The last Yang–Yu plane meets the standard plane at a single point. On the
affine chart through that point two local defining equations restrict to a
complex linear isomorphism on the Yang–Yu plane, of positive real determinant.
-/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.ProjectorCells

noncomputable section

abbrev Vec := Fin 6 → ℂ
abbrev Slice := Fin 2 → ℂ

/-- The three coordinate pairs are (0,1), (2,3), (4,5). -/
def standard : PlaneData where
  order := Equiv.refl _
  phase := fun _ => 1
  cube_one := by simp

/-- Rotating every trailing coordinate gives a disjoint plane. -/
def rotated : PlaneData where
  order := Equiv.refl _
  phase := fun _ => cubicRoot
  cube_one := fun _ => primitive_cubicRoot.pow_eq_one

private theorem equations (c : ℂ) (w : Vec) :
    (∀ r : Fin 3, c * w (firstSlot r) + w (secondSlot r) = 0) ↔
    c*w 0 + w 1 = 0 ∧ c*w 2 + w 3 = 0 ∧ c*w 4 + w 5 = 0 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ r
    fin_cases r <;> assumption

theorem standard_range (w : Vec) :
    w ∈ standard.embedding.toLinearMap.range ↔
    w 0 + w 1 = 0 ∧ w 2 + w 3 = 0 ∧ w 4 + w 5 = 0 := by
  rw [PlaneData.mem_range_iff]
  simpa [standard] using equations 1 w

private theorem rotated_range (w : Vec) :
    w ∈ rotated.embedding.toLinearMap.range ↔
    cubicRoot*w 0 + w 1 = 0 ∧ cubicRoot*w 2 + w 3 = 0 ∧ cubicRoot*w 4 + w 5 = 0 := by
  rw [PlaneData.mem_range_iff]
  exact equations cubicRoot w

private theorem vanish_pair {c x y : ℂ} (hc : c ≠ 1) (h : x+y = 0)
    (k : c*x+y = 0) : x = 0 ∧ y = 0 := by
  have hx : (c-1)*x = 0 := by linear_combination k-h
  have hx' := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hc)
  exact ⟨hx', by simpa [hx'] using h⟩

theorem disjoint_rotated : Disjoint standard.carrier rotated.carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,hw,hn,rfl⟩ hr
  have hs := (standard_range w).mp hw
  have ht := (rotated_range w).mp ((projPt_mem_projectivized_iff hn).mp hr)
  have hc := primitive_cubicRoot.ne_one (by decide)
  obtain ⟨a,b⟩ := vanish_pair hc hs.1 ht.1
  obtain ⟨c,d⟩ := vanish_pair hc hs.2.1 ht.2.1
  obtain ⟨e,f⟩ := vanish_pair hc hs.2.2 ht.2.2
  apply hn
  funext i
  fin_cases i <;> assumption

theorem last_range (w : Vec) :
    w ∈ (yangYuPlane 20).embedding.toLinearMap.range ↔
    w 0 + w 1 = 0 ∧ cubicRoot^2*w 2 + w 3 = 0 ∧ cubicRoot^2*w 4 + w 5 = 0 := by
  rw [PlaneData.mem_range_iff]
  constructor
  · intro h
    have h₀ := h 0
    change cubicRoot^0 * w 0 + w 1 = 0 at h₀
    exact ⟨by simpa using h₀, h 1, h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩ r
    fin_cases r
    · change cubicRoot^0 * w 0 + w 1 = 0
      simpa using h₀
    · exact h₁
    · exact h₂

theorem square_ne_one : cubicRoot^2 ≠ 1 := by
  intro h
  apply primitive_cubicRoot.ne_one (by decide)
  have h₃ := primitive_cubicRoot.pow_eq_one
  calc
    cubicRoot = cubicRoot^2 * cubicRoot := by rw [h, one_mul]
    _ = 1 := by simpa [pow_succ] using h₃

theorem last_leading (u : Fin 3 → ℂ) :
    (yangYuPlane 20).embedding u 0 = u 0 ∧ (yangYuPlane 20).embedding u 2 = u 1 ∧
    (yangYuPlane 20).embedding u 4 = u 2 := by
  have h := (yangYuPlane 20).retraction_embedding u
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

def baseVector : Vec := ![1,-1,0,0,0,0]

def basePoint : HSpace 5 := projPt baseVector

theorem inter_last : standard.carrier ∩ (yangYuPlane 20).carrier = {basePoint} := by
  ext x
  constructor
  · rintro ⟨⟨w,hw,hn,rfl⟩,hp⟩
    obtain ⟨a,b,c⟩ := (standard_range w).mp hw
    obtain ⟨_,d,e⟩ := (last_range w).mp ((projPt_mem_projectivized_iff hn).mp hp)
    obtain ⟨b₀,b₁⟩ := vanish_pair square_ne_one b d
    obtain ⟨c₀,c₁⟩ := vanish_pair square_ne_one c e
    have h₁ : w 1 = -(w 0) := by linear_combination a
    have hw' : w = w 0 • baseVector := by
      funext i
      fin_cases i <;> simp [baseVector,h₁,b₀,b₁,c₀,c₁]
    have h₀ : w 0 ≠ 0 := fun h => hn (hw'.trans (by rw [h, zero_smul]))
    change projPt w = projPt baseVector
    conv_lhs => rw [hw']
    exact projector_scale _ h₀ _
  · rintro rfl
    have hn : baseVector ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    change projPt baseVector ∈ projectivized _ ∧ projPt baseVector ∈ projectivized _
    rw [projPt_mem_projectivized_iff hn, projPt_mem_projectivized_iff hn,
      standard_range, last_range]
    simp [baseVector]

/-- The two normal equations in the chart through the common point. -/
def normalEquations (w : Vec) : Slice := ![w 2 + w 3, w 4 + w 5]

/-- On the indicated open set of the cubic, the other pair equation follows
from the Fermat equation and the two normal equations. The cofactor is 3 at
the displayed intersection point. -/
theorem local_equations {w : Vec} (hc : (∑ i, w i ^ 3) = 0)
    (hu : w 0^2 - w 0*w 1 + w 1^2 ≠ 0) :
    w ∈ standard.embedding.toLinearMap.range ↔ normalEquations w = 0 := by
  rw [standard_range]
  constructor
  · rintro ⟨_,h,k⟩
    funext i
    fin_cases i <;> assumption
  · intro he
    have hb : w 2 + w 3 = 0 := congrFun he 0
    have hd : w 4 + w 5 = 0 := congrFun he 1
    refine ⟨?_, hb, hd⟩
    have he' : (w 0 + w 1) * (w 0^2 - w 0*w 1 + w 1^2) = 0 := by
      simp [Fin.sum_univ_succ] at hc
      linear_combination hc - (w 2^2-w 2*w 3+w 3^2)*hb - (w 4^2-w 4*w 5+w 5^2)*hd
    exact (mul_eq_zero.mp he').resolve_right hu

theorem base_cofactor : baseVector 0^2 - baseVector 0*baseVector 1 + baseVector 1^2 = 3 := by
  norm_num [baseVector]

/-- The affine chart of the actual last Yang–Yu plane, with leading coordinate one. -/
def lastChart (u : Slice) : Vec :=
  ![1,-1,u 0,-(cubicRoot^2)*u 0,u 1,-(cubicRoot^2)*u 1]

theorem lastChart_embedding (u : Slice) :
    lastChart u = (yangYuPlane 20).embedding ![1,u 0,u 1] := by
  have hr := (last_range (lastChart u)).mpr (by simp [lastChart])
  obtain ⟨v, hv⟩ := hr
  have hret : (yangYuPlane 20).retraction (lastChart u) = ![1,u 0,u 1] := by
    funext i
    fin_cases i <;> rfl
  have he : (yangYuPlane 20).embedding v = lastChart u := hv
  rw [← he, PlaneData.retraction_embedding] at hret
  simpa [hret] using he.symm

@[simp] theorem lastChart_zero : lastChart 0 = baseVector := by
  funext i
  fin_cases i <;> simp [lastChart, baseVector]

theorem lastChart_mem (u : Slice) : projPt (lastChart u) ∈ (yangYuPlane 20).carrier := by
  have hn : lastChart u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  apply (projPt_mem_projectivized_iff hn).mpr
  apply (last_range _).mpr
  simp [lastChart]

/-- Pullback of the normal equations is simultaneously scalar on the two
complex coordinates, so its differential has the same matrix everywhere. -/
def normalRestriction : Slice →ₗ[ℂ] Slice := (1-cubicRoot^2) • LinearMap.id

theorem normalEquations_lastChart (u : Slice) :
    normalEquations (lastChart u) = normalRestriction u := by
  funext i
  fin_cases i <;> simp [normalEquations,lastChart,normalRestriction] <;> ring

theorem hasFDerivAt_normal_lastChart (u : Slice) :
    HasFDerivAt (𝕜 := ℂ) (fun t => normalEquations (lastChart t))
      normalRestriction.toContinuousLinearMap u := by
  simp_rw [normalEquations_lastChart]
  exact normalRestriction.toContinuousLinearMap.hasFDerivAt

theorem normalRestriction_real_det_pos :
    0 < LinearMap.det (normalRestriction.restrictScalars ℝ) := by
  rw [LinearMap.det_restrictScalars, normalRestriction, LinearMap.det_smul, LinearMap.det_id,
    mul_one, Algebra.norm_complex_eq]
  apply Complex.normSq_pos.mpr
  exact pow_ne_zero _ (sub_ne_zero.mpr square_ne_one.symm)

open AlgebraicTopology CategoryTheory

/-- The punctured normal slice occurring in the local intersection test. -/
def slicePair : TopPair := TopPair.ofSubset (X := TopCat.of Slice) ({0}ᶜ : Set Slice)

private theorem normalRestriction_ne {u : Slice} (h : u ≠ 0) : normalRestriction u ≠ 0 :=
  smul_ne_zero (sub_ne_zero.mpr square_ne_one.symm) h

private def normalContinuous : C(Slice, Slice) :=
  ⟨normalRestriction, normalRestriction.toContinuousLinearMap.continuous⟩

/-- The restriction of the normal equations as a map of punctured pairs. -/
def normalPairMap : slicePair ⟶ slicePair :=
  TopPair.ofHom (TopCat.ofHom normalContinuous)
    (TopCat.ofHom (Y := TopCat.of ({0}ᶜ : Set Slice))
      ⟨fun u : ({0}ᶜ : Set Slice) => ⟨normalRestriction u.1, normalRestriction_ne u.2⟩,
        (normalRestriction.toContinuousLinearMap.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

private def factor (t : unitInterval) : ℂ :=
  Complex.exp ((t.1 : ℂ) * Complex.log (1 - cubicRoot^2))

private theorem factor_continuous : Continuous factor := by unfold factor; fun_prop
private theorem factor_zero : factor 0 = 1 := by simp [factor]
private theorem factor_one : factor 1 = 1-cubicRoot^2 := by
  simp [factor, Complex.exp_log (sub_ne_zero.mpr square_ne_one.symm)]

private def normalHomotopy : (ContinuousMap.id Slice).Homotopy normalContinuous where
  toFun p := factor p.1 • p.2
  continuous_toFun := (factor_continuous.comp continuous_fst).smul continuous_snd
  map_zero_left z := by change factor 0 • z = z; rw [factor_zero, one_smul]
  map_one_left z := by change factor 1 • z = (1-cubicRoot^2) • z; rw [factor_one]

private def normalPairHomotopy : TopPair.Homotopy (𝟙 slicePair) normalPairMap where
  fst := normalHomotopy
  snd := {
    toFun := fun p : unitInterval × ({0}ᶜ : Set Slice) =>
      ⟨factor p.1 • p.2.1, smul_ne_zero (Complex.exp_ne_zero _) p.2.2⟩
    continuous_toFun := ((factor_continuous.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    map_zero_left := by intro z; apply Subtype.ext; change factor 0 • z.1 = z.1; rw [factor_zero, one_smul]
    map_one_left := by intro z; apply Subtype.ext; change factor 1 • z.1 = (1-cubicRoot^2) • z.1; rw [factor_one] }
  w := by ext; rfl

/-- On rational relative fourth homology the local normal map acts as the
identity; in particular, it preserves every choice of oriented local generator. -/
theorem normalPairMap_homology :
    (Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 4).map normalPairMap = 𝟙 _ := by
  let R := ModuleCat.of ℚ ℚ
  let : ContractibleSpace slicePair.fst := inferInstanceAs (ContractibleSpace Slice)
  let := Hatcher.Relative.reducedPairConnecting_isIso_of_contractibleAmbient slicePair R 4 3 rfl
  rw [← cancel_mono (Hatcher.Relative.reducedPairConnecting slicePair R 4 3 rfl),
    Category.id_comp, ← Hatcher.Relative.reducedPairConnecting_naturality normalPairMap R 4 3 rfl,
    ← Hatcher.Reduced.homologyMap_eq_of_homotopy normalPairHomotopy.snd R 3]
  change _ ≫ (Hatcher.Reduced.homologyFunctor R 3).map (𝟙 _) = _
  simp

/-- The fourth local rational homology of the normal slice is a line. An
identification with the coefficients can be chosen in either orientation. -/
theorem sliceHomology_iso_nonempty :
    Nonempty ((Hatcher.Relative.homologyFunctor (ModuleCat.of ℚ ℚ) 4).obj slicePair ≅
      ModuleCat.of ℚ ℚ) := by
  let R := ModuleCat.of ℚ ℚ
  let : ContractibleSpace slicePair.fst := inferInstanceAs (ContractibleSpace Slice)
  obtain ⟨eS⟩ := (Hatcher.Sphere.reducedHomology_sphere.{0} R 3).1
  exact ⟨Hatcher.Relative.contractibleAmbientRelativeHomologyIso slicePair R 4 3 rfl ≪≫
    Hatcher.Reduced.homologyIsoOfHomotopyEquiv (LinePurity.puncturedSphere 2 3 rfl) R 3 ≪≫ eS⟩

end
end OMA.FermatFourfold.StandardPlane
