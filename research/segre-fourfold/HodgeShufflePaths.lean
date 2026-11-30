import HodgeSurfaceCarriers

namespace OMA.SegreProducts
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

noncomputable def frozenLeft {k : ℕ} (x : E) (t : Simplex k F) : Simplex k (E×F) :=
  (ContinuousMap.const _ x).prodMk t

noncomputable def frozenRight {k : ℕ} (y : F) (s : Simplex k E) : Simplex k (E×F) :=
  s.prodMk (ContinuousMap.const _ y)

noncomputable def axisLeft (x : E) (k : ℕ) : Chain k F →ₗ[ℚ] Chain k (E×F) :=
  Finsupp.linearCombination ℚ (fun t => unitChain (frozenLeft x t))

noncomputable def axisRight (y : F) (k : ℕ) : Chain k E →ₗ[ℚ] Chain k (E×F) :=
  Finsupp.linearCombination ℚ (fun s => unitChain (frozenRight y s))

private noncomputable def shuffle11Simplex (s : Simplex 1 E) (t : Simplex 1 F) : Chain 2 (E×F) :=
  unitChain (stair s t ![0,1,1] ![0,0,1]) - unitChain (stair s t ![0,0,1] ![0,1,1])

private noncomputable def shuffle11 := @extendProduct E F (E×F) _ _ _ 1 1 2 shuffle11Simplex

private noncomputable def sliceLeft (s : Simplex 1 E) (i : Fin 2) (t : Simplex 2 F) :
    Simplex 2 (E×F) := stair s t (fun _ => i) id

private noncomputable def sliceRight (s : Simplex 2 E) (t : Simplex 1 F) (i : Fin 2) :
    Simplex 2 (E×F) := stair s t id (fun _ => i)

private theorem unit_boundary3 (s : Simplex 3 E) :
    boundary 2 (unitChain s) = unitChain (simplexFace s 0) - unitChain (simplexFace s 1) +
      unitChain (simplexFace s 2) - unitChain (simplexFace s 3) := by
  simp only [unitChain, boundary_single, Fin.sum_univ_succ]
  norm_num [Finsupp.single_neg]
  abel

private noncomputable def stair2 {p q : ℕ} (s : Simplex p E) (t : Simplex q F)
    (a b c : Fin (p+1) × Fin (q+1)) : Simplex 2 (E×F) :=
  stair s t ![a.1,b.1,c.1] ![a.2,b.2,c.2]

private theorem stair_three_vertices {p q : ℕ} (s : Simplex p E) (t : Simplex q F)
    (f : Fin 3 → Fin (p+1)) (g : Fin 3 → Fin (q+1)) :
    stair s t f g = stair2 s t (f 0,g 0) (f 1,g 1) (f 2,g 2) := by
  unfold stair2
  congr 1 <;> funext i <;> fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
private theorem prismLeft_unit (s : Simplex 1 E) (t : Simplex 2 F) :
    boundary 2 (shuffle12Simplex s t) + (shuffle11Simplex s (simplexFace t 0) -
      shuffle11Simplex s (simplexFace t 1) + shuffle11Simplex s (simplexFace t 2)) =
      unitChain (sliceLeft s 1 t) - unitChain (sliceLeft s 0 t) := by
  simp only [shuffle12Simplex, shuffle11Simplex, sliceLeft, map_add, map_sub, unit_boundary3,
    face_stair, stair_rface]
  simp only [stair_three_vertices]
  generalize stair2 s t = path
  let U (a b c : Fin 2 × Fin 3) := unitChain (path a b c)
  change ((U (1,0) (1,1) (1,2) - U (0,0) (1,1) (1,2) + U (0,0) (1,0) (1,2) - U (0,0) (1,0) (1,1)) - (U (0,1) (1,1) (1,2) - U (0,0) (1,1) (1,2) + U (0,0) (0,1) (1,2) - U (0,0) (0,1) (1,1)) + (U (0,1) (0,2) (1,2) - U (0,0) (0,2) (1,2) + U (0,0) (0,1) (1,2) - U (0,0) (0,1) (0,2))) +
    ((U (0,1) (1,1) (1,2) - U (0,1) (0,2) (1,2)) - (U (0,0) (1,0) (1,2) - U (0,0) (0,2) (1,2)) + (U (0,0) (1,0) (1,1) - U (0,0) (0,1) (1,1))) =
    U (1,0) (1,1) (1,2) - U (0,0) (0,1) (0,2)
  abel

set_option maxHeartbeats 1600000 in
private theorem prismRight_unit (s : Simplex 2 E) (t : Simplex 1 F) :
    boundary 2 (shuffle21Simplex s t) - (shuffle11Simplex (simplexFace s 0) t -
      shuffle11Simplex (simplexFace s 1) t + shuffle11Simplex (simplexFace s 2) t) =
      unitChain (sliceRight s t 1) - unitChain (sliceRight s t 0) := by
  simp only [shuffle21Simplex, shuffle11Simplex, sliceRight, map_add, map_sub, unit_boundary3,
    face_stair, stair_lface]
  simp only [stair_three_vertices]
  generalize stair2 s t = path
  let U (a b c : Fin 3 × Fin 2) := unitChain (path a b c)
  change ((U (1,0) (2,0) (2,1) - U (0,0) (2,0) (2,1) + U (0,0) (1,0) (2,1) - U (0,0) (1,0) (2,0)) - (U (1,0) (1,1) (2,1) - U (0,0) (1,1) (2,1) + U (0,0) (1,0) (2,1) - U (0,0) (1,0) (1,1)) + (U (0,1) (1,1) (2,1) - U (0,0) (1,1) (2,1) + U (0,0) (0,1) (2,1) - U (0,0) (0,1) (1,1))) -
    ((U (1,0) (2,0) (2,1) - U (1,0) (1,1) (2,1)) - (U (0,0) (2,0) (2,1) - U (0,0) (0,1) (2,1)) + (U (0,0) (1,0) (1,1) - U (0,0) (0,1) (1,1))) =
    U (0,1) (1,1) (2,1) - U (0,0) (1,0) (2,0)
  abel

private theorem pull_id {k : ℕ} (s : Simplex k E) : vertexPull s id = s := by
  ext v
  simp [vertexPull]

private theorem leftEndpoint (s : Simplex 1 E) (i : Fin 2) (t : Simplex 2 F) (x : E)
    (hx : vertexPull s (fun _ : Fin 3 => i) = ContinuousMap.const _ x) :
    sliceLeft s i t = frozenLeft x t := by
  simp only [sliceLeft, stair, frozenLeft, hx, pull_id]

private theorem rightEndpoint (s : Simplex 2 E) (t : Simplex 1 F) (i : Fin 2) (y : F)
    (hy : vertexPull t (fun _ : Fin 3 => i) = ContinuousMap.const _ y) :
    sliceRight s t i = frozenRight y s := by
  simp only [sliceRight, stair, frozenRight, hy, pull_id]

theorem left_prism (s : Simplex 1 E) (x₀ x₁ : E)
    (h₀ : vertexPull s (fun _ : Fin 3 => (0 : Fin 2)) = ContinuousMap.const _ x₀)
    (h₁ : vertexPull s (fun _ : Fin 3 => (1 : Fin 2)) = ContinuousMap.const _ x₁)
    (c : Chain 2 F) (hc : IsCycle c) :
    boundary 2 (shuffle12 (unitChain s) c) = axisLeft x₁ 2 c - axisLeft x₀ 2 c := by
  have allChains (d : Chain 2 F) : boundary 2 (shuffle12 (unitChain s) d) +
      shuffle11 (unitChain s) (boundary 1 d) = axisLeft x₁ 2 d - axisLeft x₀ 2 d := by
    classical
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
      abel
    | single t q =>
      have ht : Finsupp.single t q = q • unitChain t := by simp [unitChain,Finsupp.smul_single]
      rw [ht]
      simp only [map_smul, ← smul_add, ← smul_sub]
      apply congrArg (q • ·)
      rw [unit_boundary2]
      simp only [map_add, map_sub, unitChain, shuffle12, shuffle11,
        extendProduct_single, one_mul, one_smul, axisLeft, Finsupp.linearCombination_single]
      exact (prismLeft_unit s t).trans (by rw [leftEndpoint s 1 t x₁ h₁, leftEndpoint s 0 t x₀ h₀] <;> rfl)
  have h := allChains c
  simpa [show boundary 1 c = 0 from hc] using h

theorem right_prism (t : Simplex 1 F) (y₀ y₁ : F)
    (h₀ : vertexPull t (fun _ : Fin 3 => (0 : Fin 2)) = ContinuousMap.const _ y₀)
    (h₁ : vertexPull t (fun _ : Fin 3 => (1 : Fin 2)) = ContinuousMap.const _ y₁)
    (c : Chain 2 E) (hc : IsCycle c) :
    boundary 2 (shuffle21 c (unitChain t)) = axisRight y₁ 2 c - axisRight y₀ 2 c := by
  have allChains (d : Chain 2 E) : boundary 2 (shuffle21 d (unitChain t)) -
      shuffle11 (boundary 1 d) (unitChain t) = axisRight y₁ 2 d - axisRight y₀ 2 d := by
    classical
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add,LinearMap.add_apply]
      have h : ∀ a b c d : Chain 2 (E×F), a+b-(c+d) = (a-c)+(b-d) := by intros; abel
      rw [h, ha, hb]
      abel
    | single s q =>
      have hs : Finsupp.single s q = q • unitChain s := by simp [unitChain,Finsupp.smul_single]
      rw [hs]
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
      apply congrArg (q • ·)
      rw [unit_boundary2]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        unitChain, shuffle21, shuffle11, extendProduct_single, one_mul, one_smul, axisRight,
        Finsupp.linearCombination_single]
      exact (prismRight_unit s t).trans (by rw [rightEndpoint s t 1 y₁ h₁, rightEndpoint s t 0 y₀ h₀] <;> rfl)
  have h := allChains c
  simpa [show boundary 1 c = 0 from hc] using h

theorem edge_vertex_pull (s : Simplex 1 E) (i : Fin 2) :
    vertexPull s (fun _ : Fin 3 => i) =
      ContinuousMap.const _ (s (_root_.stdSimplex.vertex i)) := by
  ext u
  apply congrArg s
  apply Subtype.ext
  funext j
  by_cases h : i = j
  · subst j
    simp [_root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, _root_.stdSimplex.sum_eq_one]
  · simp [_root_.stdSimplex.map, FunOnFinite.linearMap_apply_apply, h, Ne.symm h]

private noncomputable def towardAxis (v : Fin 3 → ℂ) (u : BarySimplex 1) (i : Fin 3) : ℂ :=
  (u.val 0 : ℂ) * v i + (u.val 1 : ℂ) * (![0,0,1] : Fin 3 → ℂ) i

private theorem towardAxis_ne {v : Fin 3 → ℂ} (hv : v ≠ 0) (h₂ : v 2 = 0) (u : BarySimplex 1) :
    towardAxis v u ≠ 0 := by
  intro h
  have h1 : (u.val 1 : ℂ) = 0 := by
    have e := congrFun h 2
    change (u.val 0 : ℂ) * v 2 + (u.val 1 : ℂ) * 1 = 0 at e
    simpa [h₂] using e
  have hsum := u.property.2
  have he : u.val 0 + u.val 1 = 1 := by simpa [Fin.sum_univ_succ] using hsum
  have h1r : u.val 1 = 0 := by exact_mod_cast h1
  have h0 : (u.val 0 : ℂ) = 1 := by exact_mod_cast (by simpa [h1r] using he : u.val 0 = 1)
  apply hv
  funext i
  simpa [towardAxis, h0, h1] using congrFun h i

private theorem denom_nonzero {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    (∑ j, z j * star (z j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact hz (funext h)
  have hpos : 0 < ∑ i, Complex.normSq (z i) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ne_eq,
    Complex.ofReal_eq_zero] using hpos.ne'

/-- An explicit projective edge from any point of the coordinate line to [0:0:1].
Its homogeneous representative interpolates between vectors with disjoint supports. -/
theorem linePoint_edge {x : HSpace 2} (hx : x ∈ planeCoordinates {0,1}) :
    ∃ s : Simplex 1 (HSpace 2), (∀ u, s u ∈ projectorPlane) ∧
      s (_root_.stdSimplex.vertex (0 : Fin 2)) = x ∧
      s (_root_.stdSimplex.vertex (1 : Fin 2)) = coordinatePoint := by
  obtain ⟨v, hv, rfl, hline⟩ := hx
  have h₂ := hline 2 (by decide)
  let edge : Simplex 1 (HSpace 2) := ⟨fun u => projPt (towardAxis v u), by
    apply continuous_pi
    intro ij
    have hcoord (i : Fin 3) : Continuous (fun u : BarySimplex 1 => towardAxis v u i) := by
      have he (a : Fin 2) : Continuous (fun u : BarySimplex 1 => (u.val a : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply a).comp continuous_subtype_val)
      exact ((he 0).mul continuous_const).add ((he 1).mul continuous_const)
    exact ((hcoord ij.1).mul (hcoord ij.2).star).div
      (continuous_finsetSum _ fun i _ => (hcoord i).mul (hcoord i).star)
      (fun u => denom_nonzero (towardAxis_ne hv h₂ u))⟩
  refine ⟨edge, fun u => ⟨_, towardAxis_ne hv h₂ u, rfl⟩, ?_, ?_⟩
  · apply congrArg projPt
    funext i
    simp [towardAxis, _root_.stdSimplex.vertex]
  · apply congrArg projPt
    funext i
    simp [towardAxis, _root_.stdSimplex.vertex]

/-- Moving the point in a vertical ruling produces an explicit bounding three-chain
inside the product of projective planes. -/
theorem left_ruling_bounds {x : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (c : twoCycles (planeCoordinates {0,1})) :
    ∃ b : Chain 3 (HSpace 2 × HSpace 2), ChainIn (projectorPlane ×ˢ projectorPlane) b ∧
      boundary 2 b = axisLeft coordinatePoint 2 c.val - axisLeft x 2 c.val := by
  obtain ⟨s, hs, h₀, h₁⟩ := linePoint_edge hx
  refine ⟨shuffle12 (unitChain s) c.val,
    chainIn_shuffle12 (unitChain_in s hs)
      (fun t ht u => planeCoordinates_subset _ (c.property.1 t ht u)), ?_⟩
  exact left_prism s _ _ ((edge_vertex_pull s 0).trans (by rw [h₀]))
    ((edge_vertex_pull s 1).trans (by rw [h₁])) c.val c.property.2

theorem right_ruling_bounds {x : HSpace 2} (hx : x ∈ planeCoordinates {0,1})
    (c : twoCycles (planeCoordinates {0,1})) :
    ∃ b : Chain 3 (HSpace 2 × HSpace 2), ChainIn (projectorPlane ×ˢ projectorPlane) b ∧
      boundary 2 b = axisRight coordinatePoint 2 c.val - axisRight x 2 c.val := by
  obtain ⟨s, hs, h₀, h₁⟩ := linePoint_edge hx
  refine ⟨shuffle21 c.val (unitChain s),
    chainIn_shuffle21 (fun t ht u => planeCoordinates_subset _ (c.property.1 t ht u))
      (unitChain_in s hs), ?_⟩
  exact right_prism s _ _ ((edge_vertex_pull s 0).trans (by rw [h₀]))
    ((edge_vertex_pull s 1).trans (by rw [h₁])) c.val c.property.2

end OMA.SegreProducts
