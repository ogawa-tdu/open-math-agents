import HodgeCellularSingular

namespace OMA.SegreSkeleton
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
noncomputable section

variable {E : Type*} [TopologicalSpace E] {A X : Set E}

/-- A relative cycle in degree four has boundary carried by the smaller space. -/
def relCycles (X A : Set E) : Submodule ℚ (Chain 4 E) :=
  chainsIn X 4 ⊓ (chainsIn A 3).comap (boundary 3)

private theorem widen {n : ℕ} (h : A ⊆ X) {c : Chain n E} (hc : ChainIn A c) :
    ChainIn X c := fun s hs t => h (hc s hs t)

/-- Relative boundaries have the form ∂b + a with b carried by X and a by A. -/
def relBoundaryMap (h : A ⊆ X) :
    (chainsIn X 5 × chainsIn A 4) →ₗ[ℚ] relCycles X A :=
  ((boundary 4).comp (chainsIn X 5).subtype |>.coprod (chainsIn A 4).subtype).codRestrict _
    (fun p => by
      change boundary 4 p.1.val + p.2.val ∈ relCycles X A
      refine ⟨(chainsIn X 4).add_mem (chainIn_boundary p.1.property) (widen h p.2.property), ?_⟩
      change boundary 3 (boundary 4 p.1.val + p.2.val) ∈ chainsIn A 3
      rw [map_add, boundary_boundary, zero_add]
      exact chainIn_boundary p.2.property)

abbrev RelH4 (h : A ⊆ X) := relCycles X A ⧸ LinearMap.range (relBoundaryMap h)

def toRelCycles (X A : Set E) : fourCycles X →ₗ[ℚ] relCycles X A :=
  Submodule.inclusion fun c hc => ⟨hc.1, by
    change boundary 3 c ∈ chainsIn A 3
    rw [show boundary 3 c = 0 from hc.2]
    exact (chainsIn A 3).zero_mem⟩

def toRel (h : A ⊆ X) : FourHomology X →ₗ[ℚ] RelH4 h :=
  (fourBoundaries X).mapQ _ (toRelCycles X A) fun c hc => by
    obtain ⟨b, hb, e⟩ := (mem_fourBoundaries c).mp hc
    exact ⟨(⟨b,hb⟩,0), Subtype.ext (by change boundary 4 b + 0 = c.val; simpa using e)⟩

/-- Exactness of H₄(A) → H₄(X) → H₄(X,A), using the official boundary. -/
theorem range_inclusion_eq_ker (h : A ⊆ X) :
    LinearMap.range (includeFourHomology h) = LinearMap.ker (toRel h) := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨c,rfl⟩ := (fourBoundaries A).mkQ_surjective v
    change (LinearMap.range (relBoundaryMap h)).mkQ _ = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨(0,⟨c.val,c.property.1⟩), Subtype.ext (by change boundary 4 0 + c.val = c.val; simp)⟩
  · intro hu
    obtain ⟨c,rfl⟩ := (fourBoundaries X).mkQ_surjective u
    change (LinearMap.range (relBoundaryMap h)).mkQ (toRelCycles X A c) = 0 at hu
    obtain ⟨⟨b,a⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hu
    have e : boundary 4 b.val + a.val = c.val := congrArg Subtype.val he
    have ha : boundary 3 a.val = 0 := by
      have hz : boundary 3 c.val = 0 := c.property.2
      rw [← e, map_add, boundary_boundary, zero_add] at hz
      exact hz
    let ca : fourCycles A := ⟨a.val,a.property,ha⟩
    refine ⟨fourCycleClass A ca, ?_⟩
    change fourCycleClass X (includeFourCycles h ca) = fourCycleClass X c
    apply Eq.symm
    exact (fourCycleClass_eq_iff _ _).mpr ⟨b.val,b.property,eq_sub_of_add_eq e⟩

theorem inclusion_surjective_of_rel_zero (h : A ⊆ X) [Subsingleton (RelH4 h)] :
    Function.Surjective (includeFourHomology h) := by
  rw [← LinearMap.range_eq_top, range_inclusion_eq_ker, LinearMap.ker_eq_top]
  exact Subsingleton.elim _ _

theorem toRel_injective_of_absolute_zero (h : A ⊆ X) [Subsingleton (FourHomology A)] :
    Function.Injective (toRel h) := by
  rw [← LinearMap.ker_eq_bot, ← range_inclusion_eq_ker, LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro v
  have he : v = 0 := Subsingleton.elim _ _
  simp [he]

/-- The union of all Segre strata of real cell dimension at most k, in the
ambient projector coordinates used by the official supported complex. -/
def skeleton (k : ℕ) : Set (HSpace 8) :=
  {x | ∃ hx : x ∈ segreFourfold, realCellDimension (segreCellIndex ⟨x,hx⟩) ≤ k}

theorem skeleton_mono {k l : ℕ} (h : k ≤ l) : skeleton k ⊆ skeleton l :=
  fun _ ⟨hx,hi⟩ => ⟨hx, hi.trans h⟩

theorem skeleton_eight : skeleton 8 = segreFourfold := by
  ext x
  refine ⟨fun ⟨hx,_⟩ => hx, fun hx => ⟨hx,?_⟩⟩
  obtain ⟨i,j⟩ := segreCellIndex ⟨x,hx⟩
  have := i.isLt
  have := j.isLt
  unfold realCellDimension
  dsimp
  omega

private theorem zero_plane_cell_unique {x y : points 2}
    (hx : planeCellIndex x = 0) (hy : planeCellIndex y = 0) : x = y := by
  rcases planeCell_cover x with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · simp [planeCellIndex_top] at hx
  · simp [planeCellIndex_line] at hx
  · rcases planeCell_cover y with ⟨w,rfl⟩ | ⟨w,rfl⟩ | ⟨w,rfl⟩
    · simp [planeCellIndex_top] at hy
    · simp [planeCellIndex_line] at hy
    · have point_eq (p : HSpace 0) (hp : p ∈ points 0) : p = (fun _ => 1) := by
        rwa [projective_zero, Set.mem_singleton_iff] at hp
      have hz := point_eq _ z.property
      have hw := point_eq _ w.property
      have e : z = w := Subtype.ext (hz.trans hw.symm)
      subst w
      rfl

theorem skeleton_zero_subsingleton : Subsingleton (skeleton 0) := by
  have zeroIndices (p : segreFourfold) (hp : realCellDimension (segreCellIndex p) ≤ 0) :
      planeCellIndex (segreHomeomorph.symm p).1 = 0 ∧
      planeCellIndex (segreHomeomorph.symm p).2 = 0 := by
    change 2 * ((planeCellIndex (segreHomeomorph.symm p).1).val +
      (planeCellIndex (segreHomeomorph.symm p).2).val) ≤ 0 at hp
    constructor <;> apply Fin.ext <;> dsimp <;> omega
  constructor
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨hx,dx⟩ := hx
  obtain ⟨hy,dy⟩ := hy
  obtain ⟨hx₁,hx₂⟩ := zeroIndices ⟨x,hx⟩ dx
  obtain ⟨hy₁,hy₂⟩ := zeroIndices ⟨y,hy⟩ dy
  apply Subtype.ext
  exact congrArg (fun z : segreFourfold => z.val) (segreHomeomorph.symm.injective
    (Prod.ext (zero_plane_cell_unique hx₁ hy₁) (zero_plane_cell_unique hx₂ hy₂)))

private def raiseSimplex {T : Type*} [TopologicalSpace T] (s : Simplex 3 T) : Simplex 4 T :=
  ContinuousMap.const _ (s (_root_.stdSimplex.vertex 0))

private def raiseChain {T : Type*} [TopologicalSpace T] : Chain 3 T →ₗ[ℚ] Chain 4 T :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (raiseSimplex s) 1)

private theorem raise_boundary {T : Type*} [TopologicalSpace T] [Subsingleton T]
    (c : Chain 4 T) : raiseChain (boundary 3 c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s q =>
    rw [boundary_single, map_sum]
    have hs (i : Fin 5) : raiseSimplex (simplexFace s i) = s := Subsingleton.elim _ _
    simp [raiseChain, hs, Finsupp.smul_single, Fin.sum_univ_succ]
    norm_num [← Finsupp.single_add]

theorem supportedH4_subsingleton {T : Type*} [TopologicalSpace T] (Y : Set T) [Subsingleton Y] :
    Subsingleton (FourHomology Y) := by
  let e := fourHomologyOfHomeomorph (X := Y) (Y := (Set.univ : Set Y)) (Homeomorph.Set.univ Y).symm
  have hzero (u : FourHomology (Set.univ : Set Y)) : u = 0 := by
    obtain ⟨c,rfl⟩ := (fourBoundaries _).mkQ_surjective u
    have hc := raise_boundary c.val
    rw [show boundary 3 c.val = 0 from c.property.2, map_zero] at hc
    have he : c = 0 := Subtype.ext hc.symm
    simp [he]
  exact ⟨fun a b => e.injective ((hzero (e a)).trans (hzero (e b)).symm)⟩

theorem skeleton_zero_homology : Subsingleton (FourHomology (skeleton 0)) :=
  letI := skeleton_zero_subsingleton
  supportedH4_subsingleton _

abbrev step (k : ℕ) : skeleton k ⊆ skeleton (k+2) := skeleton_mono (by omega)

/-- Relative homology only in degree four suffices for the cellular upper bound.
The three vanishing inputs concern the two-, six-, and eight-cell attachments.
The middle input concerns only the three four-cells. -/
theorem cellular_surjection_of_relative
    [Subsingleton (RelH4 (step 0))] [Subsingleton (RelH4 (step 4))]
    [Subsingleton (RelH4 (step 6))]
    (cells : (productCellIndices 4 → ℚ) →ₗ[ℚ] RelH4 (step 2))
    (hcells : Function.Surjective cells) :
    ∃ comparison : (productCellIndices 4 → ℚ) →ₗ[ℚ] FourHomology segreFourfold,
      Function.Surjective comparison := by
  let _ := skeleton_zero_homology
  have h02 := inclusion_surjective_of_rel_zero (step 0)
  let _ : Subsingleton (FourHomology (skeleton 2)) := h02.subsingleton
  have hi := LinearMap.ker_eq_bot.mpr (toRel_injective_of_absolute_zero (step 2))
  let retraction := (toRel (step 2)).leftInverse
  have hs : Function.Surjective retraction := fun x =>
    ⟨toRel (step 2) x, LinearMap.leftInverse_apply_of_inj hi x⟩
  rw [← skeleton_eight]
  exact ⟨(includeFourHomology (step 6)).comp ((includeFourHomology (step 4)).comp
    (retraction.comp cells)), (inclusion_surjective_of_rel_zero (step 6)).comp
    ((inclusion_surjective_of_rel_zero (step 4)).comp (hs.comp hcells))⟩

end
end OMA.SegreSkeleton
