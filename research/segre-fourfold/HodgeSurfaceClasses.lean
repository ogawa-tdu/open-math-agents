import HodgeSegreFourfold

namespace OMA.SegreProducts

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- A simplex following a monotone lattice path in the product of two simplices. -/
noncomputable def stair {p q k : ℕ} (s : Simplex p E) (t : Simplex q F)
    (f : Fin (k+1) → Fin (p+1)) (g : Fin (k+1) → Fin (q+1)) : Simplex k (E × F) :=
  (vertexPull s f).prodMk (vertexPull t g)

theorem face_stair {p q k : ℕ} (s : Simplex p E) (t : Simplex q F)
    (f : Fin (k+2) → Fin (p+1)) (g : Fin (k+2) → Fin (q+1)) (i : Fin (k+2)) :
    simplexFace (stair s t f g) i = stair s t (f ∘ i.succAbove) (g ∘ i.succAbove) := by
  change (vertexPull (vertexPull s f) i.succAbove).prodMk
    (vertexPull (vertexPull t g) i.succAbove) = _
  rw [vertexPull_comp, vertexPull_comp]
  rfl

theorem stair_lface {p q k : ℕ} (s : Simplex (p+1) E) (t : Simplex q F)
    (i : Fin (p+2)) (f : Fin (k+1) → Fin (p+1)) (g : Fin (k+1) → Fin (q+1)) :
    stair (simplexFace s i) t f g = stair s t (i.succAbove ∘ f) g := by
  simp only [stair, simplexFace_eq_vertexPull, vertexPull_comp]

theorem stair_rface {p q k : ℕ} (s : Simplex p E) (t : Simplex (q+1) F)
    (i : Fin (q+2)) (f : Fin (k+1) → Fin (p+1)) (g : Fin (k+1) → Fin (q+1)) :
    stair s (simplexFace t i) f g = stair s t f (i.succAbove ∘ g) := by
  simp only [stair, simplexFace_eq_vertexPull, vertexPull_comp]

noncomputable def unitChain {k : ℕ} (s : Simplex k E) : Chain k E :=
  Finsupp.single s 1

noncomputable def shuffle22Simplex (s : Simplex 2 E) (t : Simplex 2 F) : Chain 4 (E × F) :=
  unitChain (stair s t ![0,1,2,2,2] ![0,0,0,1,2]) -
  unitChain (stair s t ![0,1,1,2,2] ![0,0,1,1,2]) +
  unitChain (stair s t ![0,1,1,1,2] ![0,0,1,2,2]) +
  unitChain (stair s t ![0,0,1,2,2] ![0,1,1,1,2]) -
  unitChain (stair s t ![0,0,1,1,2] ![0,1,1,2,2]) +
  unitChain (stair s t ![0,0,0,1,2] ![0,1,2,2,2])

noncomputable def shuffle12Simplex (s : Simplex 1 E) (t : Simplex 2 F) : Chain 3 (E × F) :=
  unitChain (stair s t ![0,1,1,1] ![0,0,1,2]) -
  unitChain (stair s t ![0,0,1,1] ![0,1,1,2]) +
  unitChain (stair s t ![0,0,0,1] ![0,1,2,2])

noncomputable def shuffle21Simplex (s : Simplex 2 E) (t : Simplex 1 F) : Chain 3 (E × F) :=
  unitChain (stair s t ![0,1,2,2] ![0,0,0,1]) -
  unitChain (stair s t ![0,1,1,2] ![0,0,1,1]) +
  unitChain (stair s t ![0,0,1,2] ![0,1,1,1])

noncomputable def extendProduct {p q k : ℕ} (S : Simplex p E → Simplex q F → Chain k G) :
    Chain p E →ₗ[ℚ] Chain q F →ₗ[ℚ] Chain k G :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.linearCombination ℚ (S s))

theorem extendProduct_single {p q k : ℕ} (S : Simplex p E → Simplex q F → Chain k G)
    (s : Simplex p E) (t : Simplex q F) (x y : ℚ) :
    extendProduct S (Finsupp.single s x) (Finsupp.single t y) = (x*y) • S s t := by
  simp [extendProduct, smul_smul]

noncomputable def shuffle22 : Chain 2 E →ₗ[ℚ] Chain 2 F →ₗ[ℚ] Chain 4 (E × F) :=
  extendProduct shuffle22Simplex

theorem shuffle22_single (s : Simplex 2 E) (t : Simplex 2 F) (x y : ℚ) :
    shuffle22 (Finsupp.single s x) (Finsupp.single t y) = (x*y) • shuffle22Simplex s t :=
  extendProduct_single _ _ _ _ _

noncomputable def shuffle12 : Chain 1 E →ₗ[ℚ] Chain 2 F →ₗ[ℚ] Chain 3 (E × F) :=
  extendProduct shuffle12Simplex

noncomputable def shuffle21 : Chain 2 E →ₗ[ℚ] Chain 1 F →ₗ[ℚ] Chain 3 (E × F) :=
  extendProduct shuffle21Simplex

theorem unit_boundary2 (s : Simplex 2 E) :
    boundary 1 (unitChain s) = unitChain (simplexFace s 0) - unitChain (simplexFace s 1) +
      unitChain (simplexFace s 2) := by
  simp only [unitChain, boundary_single, Fin.sum_univ_succ]
  norm_num [Finsupp.single_neg]
  abel

private theorem unit_boundary4 (s : Simplex 4 E) :
    boundary 3 (unitChain s) = unitChain (simplexFace s 0) - unitChain (simplexFace s 1) +
      unitChain (simplexFace s 2) - unitChain (simplexFace s 3) + unitChain (simplexFace s 4) := by
  simp only [unitChain, boundary_single, Fin.sum_univ_succ]
  norm_num [Finsupp.single_neg]
  abel

private noncomputable def stair3 (s : Simplex 2 E) (t : Simplex 2 F)
    (a b c d : Fin 3 × Fin 3) : Simplex 3 (E × F) :=
  stair s t ![a.1,b.1,c.1,d.1] ![a.2,b.2,c.2,d.2]

private theorem stair_four_vertices (s : Simplex 2 E) (t : Simplex 2 F)
    (f g : Fin 4 → Fin 3) :
    stair s t f g = stair3 s t (f 0,g 0) (f 1,g 1) (f 2,g 2) (f 3,g 3) := by
  unfold stair3
  congr 1 <;> funext i <;> fin_cases i <;> rfl

set_option maxHeartbeats 2400000 in
private theorem boundary22_unit (s : Simplex 2 E) (t : Simplex 2 F) :
    boundary 3 (shuffle22Simplex s t) =
      (shuffle12Simplex (simplexFace s 0) t - shuffle12Simplex (simplexFace s 1) t +
        shuffle12Simplex (simplexFace s 2) t) +
      (shuffle21Simplex s (simplexFace t 0) - shuffle21Simplex s (simplexFace t 1) +
        shuffle21Simplex s (simplexFace t 2)) := by
  simp only [shuffle22Simplex, shuffle12Simplex, shuffle21Simplex, map_add, map_sub,
    unit_boundary4, face_stair, stair_lface, stair_rface, stair_four_vertices]
  generalize stair3 s t = path
  let U (a b c d : Fin 3 × Fin 3) := unitChain (path a b c d)
  change (U (1,0) (2,0) (2,1) (2,2) - U (0,0) (2,0) (2,1) (2,2) + U (0,0) (1,0) (2,1) (2,2) - U (0,0) (1,0) (2,0) (2,2) + U (0,0) (1,0) (2,0) (2,1)) -
      (U (1,0) (1,1) (2,1) (2,2) - U (0,0) (1,1) (2,1) (2,2) + U (0,0) (1,0) (2,1) (2,2) - U (0,0) (1,0) (1,1) (2,2) + U (0,0) (1,0) (1,1) (2,1)) +
      (U (1,0) (1,1) (1,2) (2,2) - U (0,0) (1,1) (1,2) (2,2) + U (0,0) (1,0) (1,2) (2,2) - U (0,0) (1,0) (1,1) (2,2) + U (0,0) (1,0) (1,1) (1,2)) +
      (U (0,1) (1,1) (2,1) (2,2) - U (0,0) (1,1) (2,1) (2,2) + U (0,0) (0,1) (2,1) (2,2) - U (0,0) (0,1) (1,1) (2,2) + U (0,0) (0,1) (1,1) (2,1)) -
      (U (0,1) (1,1) (1,2) (2,2) - U (0,0) (1,1) (1,2) (2,2) + U (0,0) (0,1) (1,2) (2,2) - U (0,0) (0,1) (1,1) (2,2) + U (0,0) (0,1) (1,1) (1,2)) +
      (U (0,1) (0,2) (1,2) (2,2) - U (0,0) (0,2) (1,2) (2,2) + U (0,0) (0,1) (1,2) (2,2) - U (0,0) (0,1) (0,2) (2,2) + U (0,0) (0,1) (0,2) (1,2)) =
    ((U (1,0) (2,0) (2,1) (2,2) - U (1,0) (1,1) (2,1) (2,2) + U (1,0) (1,1) (1,2) (2,2)) -
      (U (0,0) (2,0) (2,1) (2,2) - U (0,0) (0,1) (2,1) (2,2) + U (0,0) (0,1) (0,2) (2,2)) +
      (U (0,0) (1,0) (1,1) (1,2) - U (0,0) (0,1) (1,1) (1,2) + U (0,0) (0,1) (0,2) (1,2))) + ((U (0,1) (1,1) (2,1) (2,2) - U (0,1) (1,1) (1,2) (2,2) + U (0,1) (0,2) (1,2) (2,2)) -
      (U (0,0) (1,0) (2,0) (2,2) - U (0,0) (1,0) (1,2) (2,2) + U (0,0) (0,2) (1,2) (2,2)) +
      (U (0,0) (1,0) (2,0) (2,1) - U (0,0) (1,0) (1,1) (2,1) + U (0,0) (0,1) (1,1) (2,1)))
  abel

/-- The eighteen exterior faces give the two product boundaries; the twelve interior
faces cancel in six pairs in the triangulation of a product of triangles. -/
theorem boundary_shuffle22 (x : Chain 2 E) (y : Chain 2 F) :
    boundary 3 (shuffle22 x y) = shuffle12 (boundary 1 x) y + shuffle21 x (boundary 1 y) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]; abel
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp [hc, hd]; abel
    | single t b =>
      have hs : Finsupp.single s a = a • unitChain s := by simp [unitChain, Finsupp.smul_single]
      have ht : Finsupp.single t b = b • unitChain t := by simp [unitChain, Finsupp.smul_single]
      rw [hs, ht]
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, unit_boundary2, map_add,
        map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      simp only [unitChain, shuffle12, shuffle21, shuffle22, extendProduct_single, one_mul, one_smul,
        boundary22_unit, smul_add, smul_sub]

theorem isCycle_shuffle22 {x : Chain 2 E} {y : Chain 2 F} (hx : IsCycle x) (hy : IsCycle y) :
    IsCycle (shuffle22 x y) := by
  change boundary 3 (shuffle22 x y) = 0
  rw [boundary_shuffle22, (show boundary 1 x = 0 from hx), (show boundary 1 y = 0 from hy)]
  simp

end OMA.SegreProducts
