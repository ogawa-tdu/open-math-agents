import HodgeSurfaceClasses

namespace OMA.SegreProducts
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

theorem unitChain_in {k : ℕ} {X : Set E} (s : Simplex k E) (hs : ∀ u, s u ∈ X) :
    unitChain s ∈ chainsIn X k := by
  classical
  intro t ht u
  by_cases e : s = t
  · subst t
    exact hs u
  · simp [unitChain, e] at ht

theorem stair_unit_in {p q k : ℕ} {A : Set E} {B : Set F} (s : Simplex p E) (t : Simplex q F)
    (hs : ∀ v, s v ∈ A) (ht : ∀ v, t v ∈ B)
    (f : Fin (k+1) → Fin (p+1)) (g : Fin (k+1) → Fin (q+1)) :
    unitChain (stair s t f g) ∈ chainsIn (A ×ˢ B) k :=
  unitChain_in _ fun _ => ⟨hs _, ht _⟩

/-- A bilinear extension preserves the product support if every simplex value does. -/
theorem extendProduct_support {p q k : ℕ} {A : Set E} {B : Set F} {Z : Set G}
    (S : Simplex p E → Simplex q F → Chain k G)
    (hS : ∀ s t, (∀ v, s v ∈ A) → (∀ v, t v ∈ B) → S s t ∈ chainsIn Z k)
    {x : Chain p E} {y : Chain q F} (hx : ChainIn A x) (hy : ChainIn B y) :
    extendProduct S x y ∈ chainsIn Z k := by
  classical
  have ex : (∑ s ∈ x.support, Finsupp.single s (x s)) = x := Finsupp.sum_single _
  have ey : (∑ t ∈ y.support, Finsupp.single t (y t)) = y := Finsupp.sum_single _
  rw [← ex, map_sum, LinearMap.sum_apply]
  apply (chainsIn Z k).sum_mem
  intro s hs
  rw [← ey, map_sum]
  apply (chainsIn Z k).sum_mem
  intro t ht
  rw [extendProduct_single]
  exact (chainsIn Z k).smul_mem _ (hS s t (hx s (Finsupp.mem_support_iff.mp hs))
    (hy t (Finsupp.mem_support_iff.mp ht)))

theorem chainIn_shuffle22 {A : Set E} {B : Set F} {x : Chain 2 E} {y : Chain 2 F}
    (hx : ChainIn A x) (hy : ChainIn B y) : ChainIn (A ×ˢ B) (shuffle22 x y) := by
  apply extendProduct_support _ _ hx hy
  intro s t hs ht
  unfold shuffle22Simplex
  repeat first | apply (chainsIn (A ×ˢ B) 4).add_mem | apply (chainsIn (A ×ˢ B) 4).sub_mem
               | exact stair_unit_in s t hs ht _ _

theorem chainIn_shuffle12 {A : Set E} {B : Set F} {x : Chain 1 E} {y : Chain 2 F}
    (hx : ChainIn A x) (hy : ChainIn B y) : ChainIn (A ×ˢ B) (shuffle12 x y) := by
  apply extendProduct_support _ _ hx hy
  intro s t hs ht
  unfold shuffle12Simplex
  repeat first | apply (chainsIn (A ×ˢ B) 3).add_mem | apply (chainsIn (A ×ˢ B) 3).sub_mem
               | exact stair_unit_in s t hs ht _ _

theorem chainIn_shuffle21 {A : Set E} {B : Set F} {x : Chain 2 E} {y : Chain 1 F}
    (hx : ChainIn A x) (hy : ChainIn B y) : ChainIn (A ×ˢ B) (shuffle21 x y) := by
  apply extendProduct_support _ _ hx hy
  intro s t hs ht
  unfold shuffle21Simplex
  repeat first | apply (chainsIn (A ×ˢ B) 3).add_mem | apply (chainsIn (A ×ˢ B) 3).sub_mem
               | exact stair_unit_in s t hs ht _ _

theorem planeCoordinates_subset (I : Finset (Fin 3)) : planeCoordinates I ⊆ projectorPlane := by
  rintro _ ⟨u, hu, rfl, _⟩
  exact ⟨u, hu, rfl⟩

theorem planeCoordinates_univ : planeCoordinates Finset.univ = projectorPlane := by
  refine Set.Subset.antisymm (planeCoordinates_subset _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u,hu,rfl,by simp⟩

noncomputable def coordinatePoint : HSpace 2 := projPt (![0,0,1] : Fin 3 → ℂ)

theorem coordinatePoint_mem : coordinatePoint ∈ planeCoordinates {2} := by
  refine ⟨![0,0,1], ?_, rfl, ?_⟩
  · intro h
    have e : (1 : ℂ) = 0 := congrFun h 2
    exact one_ne_zero e
  · intro i hi
    fin_cases i <;> simp_all

noncomputable def rowEmbedding : C(projectorPlane, rowFiber) :=
  ⟨fun t => ⟨projectorTensor coordinatePoint t.val,
    (tensor_mem_rectangle_iff ((planeCoordinates_subset _) coordinatePoint_mem) t.property _ _ _
      surface_rectangles.1).mpr ⟨coordinatePoint_mem, planeCoordinates_univ.symm ▸ t.property⟩⟩,
    (continuous_projectorTensor.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

noncomputable def columnEmbedding : C(projectorPlane, columnFiber) :=
  ⟨fun t => ⟨projectorTensor t.val coordinatePoint,
    (tensor_mem_rectangle_iff t.property ((planeCoordinates_subset _) coordinatePoint_mem) _ _ _
      surface_rectangles.2.2).mpr ⟨planeCoordinates_univ.symm ▸ t.property, coordinatePoint_mem⟩⟩,
    (continuous_projectorTensor.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

noncomputable def middleEmbedding :
    C(↥(planeCoordinates {0,1} ×ˢ planeCoordinates {0,1}), middleQuadric) :=
  ⟨fun t => ⟨projectorTensor t.val.1 t.val.2,
    (tensor_mem_rectangle_iff (planeCoordinates_subset _ t.property.1) (planeCoordinates_subset _ t.property.2)
      _ _ _ surface_rectangles.2.1).mpr t.property⟩,
    (continuous_projectorTensor.comp continuous_subtype_val).subtype_mk _⟩

/-- Push actual supported plane cycles into the two fibers. -/
noncomputable def rowSurfaceCycle (c : fourCycles projectorPlane) : fourCycles rowFiber :=
  moveFourCycles rowEmbedding c

noncomputable def columnSurfaceCycle (c : fourCycles projectorPlane) : fourCycles columnFiber :=
  moveFourCycles columnEmbedding c

/-- Triangulate the product of two supported line cycles and push it into the quadric. -/
noncomputable def middleSurfaceCycle (c d : twoCycles (planeCoordinates {0,1})) :
    fourCycles middleQuadric :=
  moveFourCycles middleEmbedding ⟨shuffle22 c.val d.val, chainIn_shuffle22 c.property.1 d.property.1,
    isCycle_shuffle22 c.property.2 d.property.2⟩

end OMA.SegreProducts
