import HodgeFermatResidueHomologyTest
import HodgeFermatPhamSurvival
import HodgeFermatEigenperiodRotation

/-! Two evaluations of the residue on the orbit of a cycle detect two
rational directions. The relation 1 + R + R² on the Pham cycle supplies
this rank bound without requiring an equivariant choice of potential. -/
namespace OMA.FermatFourfold.Pham
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

/-- Record the residue and the residue after rotating one homogeneous coordinate. -/
def orbitPeriod : FourHomology cubic →ₗ[ℚ] ℂ × ℂ :=
  mixedHomologyPeriod.prod (mixedHomologyPeriod.comp rotateFourHomology)

/-- The images of the Pham class and its first rotation are rationally
independent. A proportionality would give a rational root of 1 + t + t². -/
theorem orbitPhamPair_independent : LinearIndependent ℚ
    (orbitPeriod.rangeRestrict ∘ ![rotateFourHomology phamClass, phamClass]) := by
  let a : LinearMap.range orbitPeriod := ⟨_, phamClass, rfl⟩
  let b : LinearMap.range orbitPeriod := ⟨_, rotateFourHomology phamClass, rfl⟩
  have hx := (mixed_homology_tube (1/2) (by norm_num) le_rfl).2
  have hi : LinearIndependent ℚ (![b,a] : Fin 2 → LinearMap.range orbitPeriod) := by
    apply linearIndependent_fin2.mpr
    constructor
    · exact fun h => hx (congrArg (fun x : LinearMap.range orbitPeriod => x.val.1) h)
    · intro q h
      have h₁ := congrArg (fun x : LinearMap.range orbitPeriod => x.val.1) h
      have h₂ := congrArg (fun x : LinearMap.range orbitPeriod => x.val.2) h
      change q • mixedHomologyPeriod phamClass = mixedHomologyPeriod (rotateFourHomology phamClass) at h₁
      change q • mixedHomologyPeriod (rotateFourHomology phamClass) =
        mixedHomologyPeriod (rotateFourHomology (rotateFourHomology phamClass)) at h₂
      have hrel := congrArg mixedHomologyPeriod phamClass_rotation_relation
      rw [map_add,map_add,map_zero,← h₂,← h₁] at hrel
      simp only [Rat.smul_def] at hrel
      have hz : ((q:ℂ)^2 + q + 1) * mixedHomologyPeriod phamClass = 0 := by linear_combination hrel
      have he := (mul_eq_zero.mp hz).resolve_right hx
      have he' : q^2 + q + 1 = 0 := by exact_mod_cast he
      nlinarith [sq_nonneg (2*q+1)]
  have he : orbitPeriod.rangeRestrict ∘ ![rotateFourHomology phamClass, phamClass] = ![b,a] := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

theorem orbitPeriod_rank_lower : 2 ≤ Module.finrank ℚ (LinearMap.range orbitPeriod) := by
  let := official_pham_presentation.2.2.1
  simpa using orbitPhamPair_independent.fintype_card_le_finrank

/-- A smooth official representative forces both period coordinates to
vanish on the official diagonal, by naturality of integration. -/
theorem diagonal_le_orbitPeriod_ker {ω : AmbientForm (HSpace 5) 4}
    (hω : OffDiagonalTest cubic 4 2 ω)
    (hP : ∀ c : fourCycles cubic, IsSmoothChain c.val →
      mixedHomologyPeriod (fourCycleClass cubic c) = period ω c.val) :
    diagonalFourClasses cubic ≤ LinearMap.ker orbitPeriod := by
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨_,hs,_,hv⟩ := mem_fourfoldHodgeCycles.mp hc
  change ∀ η, OffDiagonalTest cubic 4 2 η → period η c.val = 0 at hv
  apply Prod.ext
  · exact (hP c hs).trans (hv ω hω)
  · let d := moveFourCycles rotateCubic c
    have hd := isSmoothChain_move_rotate c.val hs c.property.1
    change mixedHomologyPeriod (fourCycleClass cubic d) = 0
    exact (hP d hd).trans ((period_rotate ω c.val hs c.property.1).trans
      (hv _ (Eigenperiod.rotate_offDiagonal hω)))

theorem diagonal_eq_plane_span_of_residue {ω : AmbientForm (HSpace 5) 4}
    (hω : OffDiagonalTest cubic 4 2 ω)
    (hP : ∀ c : fourCycles cubic, IsSmoothChain c.val →
      mixedHomologyPeriod (fourCycleClass cubic c) = period ω c.val) :
    diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass) := by
  let := official_pham_presentation.2.2.1
  have hk := diagonal_le_orbitPeriod_ker hω hP
  symm
  apply Submodule.eq_of_le_of_finrank_le yangYu_plane_span_diagonal
  have h := orbitPeriod.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono hk
  rw [official_betti_four] at h
  rw [yangYu_span_finrank]
  have htwo := orbitPeriod_rank_lower
  omega

/-- Once the geometric diagonal is identified, the twenty differences
give a basis of its full primitive part. -/
def primitiveBasisOfDiagonal
    (h : diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass)) :
    Module.Basis (Fin 20) ℚ ↥(primitiveFourClasses cubic hyperplaneCap) :=
  yangYuPrimitiveBasis.map (LinearEquiv.ofEq _ _ (inf_eq_left.mpr
    (show primitiveFourClasses cubic hyperplaneCap ≤ Submodule.span ℚ (Set.range yangYuClass) from
      h ▸ inf_le_left)))

theorem primitiveBasisOfDiagonal_apply
    (h : diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass)) (i : Fin 20) :
    (primitiveBasisOfDiagonal h i : FourHomology cubic) =
      yangYuClass i.castSucc - yangYuClass (Fin.last 20) := by
  exact yangYuPrimitiveBasis_apply i

/-- Every smooth cycle satisfying all official off-diagonal tests is
homologous in the cubic to a smooth cycle on the same union of 21 planes. -/
theorem algebraic_support_of_diagonal
    (h : diagonalFourClasses cubic = Submodule.span ℚ (Set.range yangYuClass))
    (c : Chain 4 (HSpace 5)) (hX : ChainIn cubic c) (hs : IsSmoothChain c)
    (hc : IsCycle c)
    (hp : ∀ ω, OffDiagonalTest cubic 4 2 ω → period ω c = 0) :
    SmallSupport 5 2 yangYuSupport ∧ yangYuSupport ⊆ cubic ∧
      ∃ a : Chain 4 (HSpace 5), ChainIn yangYuSupport a ∧ IsSmoothChain a ∧ IsCycle a ∧
        ∃ b : Chain 5 (HSpace 5), ChainIn cubic b ∧ boundary 4 b = c - a := by
  let z : fourCycles cubic := ⟨c,hX,hc⟩
  have hz : fourCycleClass cubic z ∈ diagonalFourClasses cubic :=
    ⟨z,mem_fourfoldHodgeCycles.mpr ⟨hX,hs,hc,hp⟩,rfl⟩
  obtain ⟨a,ha,had,b,hb,he⟩ := smooth_support_of_plane_span z (h ▸ hz)
  exact ⟨smallSupport_yangYu,yangYuSupport_subset,a.val,ha,(mem_fourfoldHodgeCycles.mp had).2.1,
    a.property.2,b,hb,he⟩

end
end OMA.FermatFourfold.Pham
