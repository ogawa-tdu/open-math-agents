import HodgeFermatPlaneIntersections
import HodgeFermatIntersectionDimension

/-! # A spanning tree of Fermat planes meeting in projective lines

The 21 planes of Yang and Yu have six connected components if only intersections
along a line are allowed. Two paired-coordinate planes provide the bridges. The
tree certificate below checks all its restriction matrices over the Eisenstein
integers and transports their nullity computation to the complex projective model.
-/

namespace OMA.FermatFourfold

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

private def treeCoordinates (i : Fin 23) : (Fin 6 → Fin 6) × (Fin 3 → Fin 3) :=
  if h : i.val < 21 then yangYuCoordinates ⟨i.val,h⟩
  else if i.val = 21 then (![0,2,1,3,4,5], ![2,0,2])
  else (![0,3,1,4,2,5], ![2,2,1])

private theorem treeOrder_bijective : ∀ i : Fin 23, Function.Bijective (treeCoordinates i).1 := by
  decide

/-- Vertices 0 through 20 are the published planes; 21 and 22 are the bridges. -/
noncomputable def treePlane (i : Fin 23) : PlaneData where
  order := Equiv.ofBijective _ (treeOrder_bijective i)
  phase k := cubicRoot ^ ((treeCoordinates i).2 k).val
  cube_one k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive_cubicRoot.pow_eq_one, one_pow]

@[simp] theorem treePlane_castAdd (i : Fin 21) : treePlane (i.castAdd 2) = yangYuPlane i := by
  unfold treePlane yangYuPlane
  simp [treeCoordinates, i.isLt, cubicRoot]

/-- Ordered parent-child edges, starting at the first plane in the published list. -/
def treeEdge : Fin 22 → Fin 23 × Fin 23 :=
  ![(0,1),(0,13),(1,21),(13,11),(21,8),(21,9),(21,14),(11,12),(8,5),(8,6),(6,18),(18,17),(18,19),(17,16),(17,20),(19,4),(4,22),(22,2),(22,7),(2,3),(2,10),(10,15)]

private def parent : Fin 23 → Fin 23 := ![0,0,22,2,19,8,8,22,21,21,2,13,11,0,21,10,17,18,6,18,17,1,4]

private theorem parent_edge : ∀ i : Fin 23, i = 0 ∨ ∃ e, treeEdge e = (parent i, i) := by decide
private theorem parent_reaches_root : ∀ i : Fin 23, (parent^[22]) i = 0 := by decide

theorem tree_constant_of_edges {T : Type*} (v : Fin 23 → T)
    (h : ∀ e, v (treeEdge e).1 = v (treeEdge e).2) (i : Fin 23) : v i = v 0 := by
  have step (j : Fin 23) : v j = v (parent j) := by
    obtain rfl | ⟨e,he⟩ := parent_edge j
    · rfl
    · simpa only [he] using (h e).symm
  have iterate (n : ℕ) (j : Fin 23) : v j = v ((parent^[n]) j) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => exact (step j).trans (ih (parent j))
  simpa only [parent_reaches_root] using iterate 22 i

private def basisEntry {R : Type*} [CommRing R] (ζ : R) (i : Fin 23) (s : Fin 6) (k : Fin 3) : R :=
  if s = (treeCoordinates i).1 (firstSlot k) then 1
  else if s = (treeCoordinates i).1 (secondSlot k) then -(ζ ^ ((treeCoordinates i).2 k).val)
  else 0

/-- Restrict the equations of vertex `j` to the homogeneous parameters of vertex `i`. -/
private def restriction {R : Type*} [CommRing R] (ζ : R) (i j : Fin 23) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r k => ζ ^ ((treeCoordinates j).2 r).val *
    basisEntry ζ i ((treeCoordinates j).1 (firstSlot r)) k +
      basisEntry ζ i ((treeCoordinates j).1 (secondSlot r)) k

private theorem basis_sum (i : Fin 23) (u : Fin 3 → ℂ) (s : Fin 6) :
    (∑ k, basisEntry cubicRoot i s k * u k) = (treePlane i).embedding u s := by
  let P := treePlane i
  obtain ⟨s,rfl⟩ := P.order.surjective s
  have entry (k : Fin 3) : basisEntry cubicRoot i (P.order s) k =
      if s = firstSlot k then 1 else if s = secondSlot k then -P.phase k else 0 := by
    change (if P.order s = P.order (firstSlot k) then 1 else
      if P.order s = P.order (secondSlot k) then -P.phase k else 0) = _
    simp
  have lead (k : Fin 3) : P.embedding u (P.order (firstSlot k)) = u k := by
    change P.retraction (P.embedding u) k = u k
    rw [P.retraction_embedding]
  have trail (k : Fin 3) : P.embedding u (P.order (secondSlot k)) = -P.phase k * u k := by
    have eq := (P.mem_range_iff _).mp ⟨u,rfl⟩ k
    change P.phase k * P.embedding u (P.order (firstSlot k)) + P.embedding u (P.order (secondSlot k)) = 0 at eq
    rw [lead] at eq
    linear_combination eq
  have covers : ∀ s : Fin 6, (∃ k, s = firstSlot k) ∨ (∃ k, s = secondSlot k) := by decide
  change _ = P.embedding u (P.order s)
  simp only [entry]
  rcases covers s with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [lead]
    fin_cases k <;> simp [firstSlot, secondSlot, Fin.sum_univ_succ]
  · rw [trail]
    fin_cases k <;> simp [firstSlot, secondSlot, Fin.sum_univ_succ]

private theorem mem_range_kernel (i j : Fin 23) (u : Fin 3 → ℂ) :
    (treePlane i).embedding u ∈ (treePlane j).embedding.toLinearMap.range ↔
      u ∈ LinearMap.ker (restriction cubicRoot i j).mulVecLin := by
  rw [PlaneData.mem_range_iff, LinearMap.mem_ker, funext_iff]
  apply forall_congr'
  intro r
  change _ ↔ (∑ k, (cubicRoot ^ ((treeCoordinates j).2 r).val *
    basisEntry cubicRoot i ((treeCoordinates j).1 (firstSlot r)) k +
    basisEntry cubicRoot i ((treeCoordinates j).1 (secondSlot r)) k) * u k) = 0
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, basis_sum]
  rfl

private abbrev EI := EisensteinInteger
private abbrev ω : EI := QuadraticAlgebra.omega
private noncomputable def toComplex : EI →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨cubicRoot, by
    change cubicRoot * cubicRoot = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • cubicRoot
    simp only [neg_smul, one_smul]
    linear_combination cubicRoot_character⟩

private theorem restriction_map (i j : Fin 23) :
    (restriction ω i j).map toComplex.toRingHom = restriction cubicRoot i j := by
  ext r c
  have hh : toComplex ω = cubicRoot := by simp [toComplex,ω,QuadraticAlgebra.lift,QuadraticAlgebra.omega]
  simp [restriction, basisEntry, apply_ite toComplex, hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem edge_arithmetic (e : Fin 22) :
    let M := restriction ω (treeEdge e).1 (treeEdge e).2
    incidenceFromMinors M = -1 ∧ ∃ r c, QuadraticAlgebra.norm (M r c) ≠ 0 := by
  revert e
  decide

private theorem tree_kernel_dim (e : Fin 22) :
    Module.finrank ℂ (LinearMap.ker (restriction cubicRoot (treeEdge e).1 (treeEdge e).2).mulVecLin) = 2 := by
  classical
  let M := restriction ω (treeEdge e).1 (treeEdge e).2
  let N := restriction cubicRoot (treeEdge e).1 (treeEdge e).2
  obtain ⟨hm, r, c, hnorm⟩ := edge_arithmetic e
  change incidenceFromMinors M = -1 at hm
  rw [incidenceFromMinors_eq] at hm
  split_ifs at hm with hdet hminor hentry; try contradiction
  push Not at hminor
  have hN : M.map toComplex.toRingHom = N := restriction_map _ _
  have det_zero : N.det = 0 := by
    rw [← hN]
    exact (toComplex.toRingHom.map_det M).symm.trans (by rw [not_not.mp hdet, map_zero])
  have minor_zero (a b : Fin 3) : minorTwo N a b = 0 := by
    rw [← hN]
    simpa [minorTwo] using congrArg toComplex (hminor a b)
  have nonzero : N r c ≠ 0 := by
    intro hz
    rw [← hN] at hz
    change toComplex (M r c) = 0 at hz
    have he : algebraMap ℤ ℂ (QuadraticAlgebra.norm (M r c)) = 0 := by
      rw [← toComplex.commutes, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hz, zero_mul]
    change ((QuadraticAlgebra.norm (M r c) : ℤ) : ℂ) = 0 at he
    change QuadraticAlgebra.norm (M r c) ≠ 0 at hnorm
    exact hnorm (by exact_mod_cast he)
  have hk := incidenceFromMinors_eq_kernel_dimension N
  rw [incidenceFromMinors_eq, if_neg (not_not.mpr det_zero), if_neg (by
    push Not; exact minor_zero), if_pos ⟨r,c,nonzero⟩] at hk
  change Module.finrank ℂ (LinearMap.ker N.mulVecLin) = 2
  generalize hd : Module.finrank ℂ (LinearMap.ker N.mulVecLin) = d at hk ⊢
  match d with
  | 0 | 1 | d+3 => norm_num [incidenceFromDimension] at hk
  | 2 => rfl

/-- Each edge intersection is exactly the projective image of an injective map on two
homogeneous coordinates, a projective line in the official projector model. -/
theorem treeEdge_line_intersection (e : Fin 22) :
    ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ), Function.Injective A ∧
      A.range = (treePlane (treeEdge e).1).embedding.toLinearMap.range ⊓
        (treePlane (treeEdge e).2).embedding.toLinearMap.range := by
  let i := (treeEdge e).1
  let j := (treeEdge e).2
  let K := LinearMap.ker (restriction cubicRoot i j).mulVecLin
  let B := Module.finBasisOfFinrankEq ℂ K (tree_kernel_dim e)
  let S := B.equivFun.symm
  let A := (treePlane i).embedding.toLinearMap.comp (K.subtype.comp S.toLinearMap)
  refine ⟨A, ((treePlane i).embedding_injective.comp Subtype.val_injective).comp S.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨(S u).val,rfl⟩, (mem_range_kernel i j _).mpr (S u).property⟩
  · rintro ⟨⟨u,rfl⟩,hu⟩
    let y : K := ⟨u,(mem_range_kernel i j u).mp hu⟩
    obtain ⟨z,hz⟩ := S.surjective y
    exact ⟨z, congrArg (fun t : K => (treePlane i).embedding t.val) hz⟩

theorem treeEdge_has_line (e : Fin 22) :
    ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ), Function.Injective A ∧
      A.range ≤ (treePlane (treeEdge e).1).embedding.toLinearMap.range ∧
      A.range ≤ (treePlane (treeEdge e).2).embedding.toLinearMap.range := by
  obtain ⟨A,hinj,hA⟩ := treeEdge_line_intersection e
  exact ⟨A,hinj,hA.le.trans inf_le_left,hA.le.trans inf_le_right⟩

/-- Equality of the actual projective carriers for each of the 22 shared lines. -/
theorem treeEdge_carrier_intersection (e : Fin 22) :
    ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ), Function.Injective A ∧
      (treePlane (treeEdge e).1).carrier ∩ (treePlane (treeEdge e).2).carrier = projectivized A.range := by
  obtain ⟨A,hinj,hA⟩ := treeEdge_line_intersection e
  refine ⟨A,hinj,?_⟩
  rw [hA]
  ext x
  constructor
  · rintro ⟨⟨w, hw, hn, rfl⟩, hj⟩
    exact ⟨w, ⟨hw, (projPt_mem_projectivized_iff hn).mp hj⟩, hn, rfl⟩
  · rintro ⟨w, ⟨hi, hj⟩, hn, rfl⟩
    exact ⟨⟨w,hi,hn,rfl⟩,⟨w,hj,hn,rfl⟩⟩

end OMA.FermatFourfold
