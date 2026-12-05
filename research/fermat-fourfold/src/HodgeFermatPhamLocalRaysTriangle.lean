import HodgeFermatPhamLocalRaysSplitRoot

/-! Local orientation of the two line-simplex parameters in the regular
half-shuffle used for the normalized projective plane cycle. -/
namespace OMA.SegreQuadratic.SplitRoot
open OMA.ProjectiveLineCycle OMA.S_wp_hodge_conjecture AlgebraicTopology CategoryTheory
noncomputable section

/-- The independent simplex coordinates are the weights at vertices one and
two, in this order. -/
def triangleCoords (b : BarySimplex 2) : ℂ := ⟨b.val 1, b.val 2⟩
def sumParts (p : ℂ) := p.re + p.im
def weightZero (p : ℂ) := 1 - sumParts p

/-- On the chamber where the weight at vertex zero is the minimum, this is
the affine root of the binary linear form represented by the line simplex. -/
def triangleRoot (p : ℂ) : ℂ := (1 + Complex.I) - p / (weightZero p : ℂ)

theorem lineSimplex_triangleRoot (b : BarySimplex 2)
    (hm : triangleMin b = b.val 0) (hb : 0 < b.val 0) :
    lineSimplex b = (rootPoint (triangleRoot (triangleCoords b))).val := by
  have hsum := triangle_sum b
  have hzero : weightZero (triangleCoords b) = b.val 0 := by
    change 1 - (b.val 1 + b.val 2) = b.val 0
    linarith
  have hne : (b.val 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  change projPt (lift b) = projPt (![-triangleRoot (triangleCoords b),1,0] : Fin 3 → ℂ)
  rw [← projector_scale_invariant (![-triangleRoot (triangleCoords b),1,0]) hne]
  congr 1
  funext j
  fin_cases j
  · change (⟨b.val 1 - b.val 0, b.val 2 - b.val 0⟩ : ℂ) =
      (b.val 0 : ℂ) * -((1 + Complex.I) - triangleCoords b / (weightZero (triangleCoords b) : ℂ))
    rw [hzero]
    field_simp
    apply Complex.ext <;> simp [triangleCoords, Complex.mul_re, Complex.mul_im]
  · simp [lift, hm]
  · simp [lift]

private def trianglePath (p : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  let m := weightZero p
  let k := (1-t) + t / (m-sumParts z)
  Complex.exp ((t : ℂ) * Complex.log (-1)) * (k : ℂ) *
    (z + (t * sumParts z / m : ℝ) • p)

private theorem triangle_zero (p z : ℂ) : trianglePath p 0 z = z := by
  simp [trianglePath]

private theorem triangle_one (p z : ℂ) (hp : 0 < weightZero p)
    (hz : 0 < weightZero p - sumParts z) :
    trianglePath p 1 z = triangleRoot (p+z) - triangleRoot p := by
  have hw : weightZero (p+z) = weightZero p - sumParts z := by
    simp [weightZero,sumParts]; ring
  rw [triangleRoot, triangleRoot, hw]
  simp only [trianglePath, Complex.ofReal_one, one_mul, Complex.exp_log (by norm_num : (-1 : ℂ) ≠ 0),
    sub_self, zero_add, Complex.real_smul, Complex.ofReal_div]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',
    sub_ne_zero.mpr (fun h : (weightZero p : ℂ) = (sumParts z : ℂ) =>
      hz.ne' (sub_eq_zero.mpr (Complex.ofReal_inj.mp h)))]
  ring

private theorem sumParts_add (p z : ℂ) : sumParts (p+z) = sumParts p + sumParts z := by
  simp [sumParts]; ring
private theorem sumParts_smul (a : ℝ) (p : ℂ) : sumParts (a • p) = a*sumParts p := by
  simp [sumParts, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring

private theorem triangle_ne (p : ℂ) (t : unitInterval) {z : ℂ}
    (hp : 0 < weightZero p) (hp' : 0 ≤ sumParts p) (hz : 0 < weightZero p - sumParts z)
    (hne : z ≠ 0) : trianglePath p t z ≠ 0 := by
  have hk : 0 < (1-t.val) + t.val/(weightZero p - sumParts z) := by
    by_cases h : t.val = 0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (div_pos (lt_of_le_of_ne t.property.1 (Ne.symm h)) hz)
  apply mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hk.ne'))
  intro he
  have hs := congrArg sumParts he
  rw [sumParts_add,sumParts_smul, show sumParts 0 = 0 by simp [sumParts]] at hs
  have hpos : 0 < 1+t.val/weightZero p*sumParts p :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg t.property.1 hp.le) hp')
  have h : sumParts z = 0 := (mul_eq_zero.mp (show (1+t.val/weightZero p*sumParts p)*sumParts z=0 by
    linear_combination hs)).resolve_left hpos.ne'
  exact hne (by simpa [h] using he)

def trianglePatch (p q : ℂ) := {u : Coordinates |
  0 < weightZero p - sumParts u.1 ∧ 0 < weightZero q - sumParts u.2}

def trianglePair (p q : ℂ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (trianglePatch p q)) {u | u.val ≠ 0}

private def bothPath (p q : ℂ) (t : unitInterval) (u : trianglePatch p q) : Coordinates :=
  (trianglePath p t u.val.1, trianglePath q t u.val.2)

private theorem both_cont (p q : ℂ) : Continuous (fun w : unitInterval × trianglePatch p q =>
    bothPath p q w.1 w.2) := by
  unfold bothPath trianglePath
  have h₁ (w : unitInterval × trianglePatch p q) : weightZero p - sumParts w.2.val.1 ≠ 0 := w.2.property.1.ne'
  have h₂ (w : unitInterval × trianglePatch p q) : weightZero q - sumParts w.2.val.2 ≠ 0 := w.2.property.2.ne'
  unfold sumParts at *
  fun_prop (disch := assumption)

structure Interior (p : ℂ) : Prop where
  weight_pos : 0 < weightZero p
  sum_nonneg : 0 ≤ sumParts p

private theorem both_ne (p q : ℂ) (hp : Interior p) (hq : Interior q)
    (t : unitInterval) (u : trianglePatch p q) (hu : u.val ≠ 0) : bothPath p q t u ≠ 0 := by
  intro hz
  apply hu
  apply Prod.ext
  · by_contra hn
    exact triangle_ne p t hp.weight_pos hp.sum_nonneg u.property.1 hn (congrArg Prod.fst hz)
  · by_contra hn
    exact triangle_ne q t hq.weight_pos hq.sum_nonneg u.property.2 hn (congrArg Prod.snd hz)

def triangleTime (p q : ℂ) (hp : Interior p) (hq : Interior q) (t : unitInterval) :
    trianglePair p q ⟶ targetPair := by
  have h : Continuous (bothPath p q t) := (both_cont p q).comp (continuous_const.prodMk continuous_id)
  exact TopPair.ofHom (TopCat.ofHom ⟨_,h⟩)
    (TopCat.ofHom (Y := TopCat.of {u : Coordinates | u ≠ 0})
      ⟨fun u : {u : trianglePatch p q | u.val ≠ 0} =>
        ⟨bothPath p q t u.val, both_ne p q hp hq t u.val u.property⟩,
        (h.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

theorem triangleTime_zero (p q : ℂ) (hp : Interior p) (hq : Interior q) (u : trianglePatch p q) :
    (TopPair.Hom.fst (triangleTime p q hp hq 0)) u = u.val :=
  Prod.ext (triangle_zero p _) (triangle_zero q _)

theorem triangleTime_one (p q : ℂ) (hp : Interior p) (hq : Interior q) (u : trianglePatch p q) :
    (TopPair.Hom.fst (triangleTime p q hp hq 1)) u =
      (triangleRoot (p+u.val.1)-triangleRoot p, triangleRoot (q+u.val.2)-triangleRoot q) :=
  Prod.ext (triangle_one _ _ hp.weight_pos u.property.1) (triangle_one _ _ hq.weight_pos u.property.2)

def rootDisplacement (p q : ℂ) (v : Coordinates) : Coordinates :=
  (triangleRoot (p+v.1)-triangleRoot p, triangleRoot (q+v.2)-triangleRoot q)

theorem rootDisplacement_ne (p q : ℂ) (hp : Interior p) (hq : Interior q)
    (u : trianglePatch p q) (hu : u.val ≠ 0) : rootDisplacement p q u.val ≠ 0 := by
  rw [show rootDisplacement p q u.val = bothPath p q 1 u from (triangleTime_one p q hp hq u).symm]
  exact both_ne p q hp hq 1 u hu

theorem continuous_rootDisplacement (p q : ℂ) :
    Continuous (fun u : trianglePatch p q => rootDisplacement p q u.val) := by
  have hw (k z : ℂ) : weightZero (k+z) = weightZero k - sumParts z := by
    simp [weightZero,sumParts]; ring
  have hp' (u : trianglePatch p q) : ((weightZero (p+u.val.1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [hw]; exact u.property.1.ne')
  have hq' (u : trianglePatch p q) : ((weightZero (q+u.val.2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [hw]; exact u.property.2.ne')
  unfold rootDisplacement triangleRoot
  unfold weightZero sumParts at *
  fun_prop (disch := assumption)

def triangleHomotopy (p q : ℂ) (hp : Interior p) (hq : Interior q) :
    TopPair.Homotopy (triangleTime p q hp hq 0) (triangleTime p q hp hq 1) where
  fst := {
    toFun := fun w => bothPath p q w.1 w.2
    continuous_toFun := both_cont p q
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  snd := {
    toFun := fun w : unitInterval × {u : trianglePatch p q | u.val ≠ 0} =>
      ⟨bothPath p q w.1 w.2.val, both_ne p q hp hq w.1 w.2.val w.2.property⟩
    continuous_toFun := ((both_cont p q).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  w := by ext; rfl

theorem triangleTime_homology {C : Type*} [Category C] [Limits.HasCoproducts.{0} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (p q : ℂ) (hp : Interior p) (hq : Interior q) :
    (Hatcher.Relative.homologyFunctor R 4).map (triangleTime p q hp hq 1) =
      (Hatcher.Relative.homologyFunctor R 4).map (triangleTime p q hp hq 0) :=
  (Hatcher.Relative.congr_homologyMap (triangleHomotopy p q hp hq) R 4).symm

end
end OMA.SegreQuadratic.SplitRoot
