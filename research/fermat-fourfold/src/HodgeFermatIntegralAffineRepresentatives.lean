import HodgeFermatIntegralPhamCycles
import HodgeFermatIntegralAffine
import HodgeFermatJoinAffineClasses

/-! Integral representatives are preserved by the official pushforward
on a supported rational fourth homology class. -/
namespace OMA.FermatFourfold.AffineSkeleton
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreChains
open OMA.IntegralChains OMA.IntegralSingular
noncomputable section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X : Set E} {Y : Set F}

def HasIntegralRepresentative (x : FourHomology X) : Prop :=
  ∃ c : fourCycles X, fourCycleClass X c = x ∧ ∃ z : ZChain 4 E, rat z = c.val

private theorem move_integral (f : C(X,Y)) {k : ℕ} (z : ZChain k E) :
    ∃ w : ZChain k F, rat w = moveChain f k (rat z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by simp only [map_add,hu,hv]⟩
  | single s q =>
    rw [rat_single]
    by_cases hs : ∀ t, s t ∈ X
    · rw [moveChain_single_on f s hs]
      exact ⟨_,rat_single _ q⟩
    · exact ⟨0,by simp only [moveChain,Finsupp.linearCombination_single,dif_neg hs,smul_zero,map_zero]⟩

theorem HasIntegralRepresentative.move {x : FourHomology X} (hx : HasIntegralRepresentative x)
    (f : C(X,Y)) : HasIntegralRepresentative (moveFourHomology f x) := by
  obtain ⟨c,rfl,z,hz⟩ := hx
  refine ⟨moveFourCycles f c,rfl,?_⟩
  change ∃ w, rat w = moveChain f 4 c.val
  rw [← hz]
  exact move_integral f z

theorem integralToSupported_representative (X : Set E) (z : (standardZ X).homology 4) :
    HasIntegralRepresentative (Pham.integralToSupported X z) := by
  obtain ⟨q,rfl⟩ := (integralHomologyEquiv X).surjective z
  obtain ⟨c,rfl⟩ := (LinearMap.range (intBoundary4 X)).mkQ_surjective q
  have h : HasIntegralRepresentative (fourCycleClass _ (ratCycle c)) :=
    ⟨ratCycle c,rfl,c.val,rfl⟩
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)
  change HasIntegralRepresentative (e (ratClass ((integralHomologyEquiv X).symm
    ((integralHomologyEquiv X) ((LinearMap.range (intBoundary4 X)).mkQ c)))))
  rw [AddEquiv.symm_apply_apply,ratClass_mk]
  exact h.move ⟨_,(Homeomorph.Set.univ X).continuous⟩

/-- Clearing the denominator of a bounding rational chain kills an
integral class by a nonzero integer. -/
private theorem torsion_of_ratClass_zero (u : intH4 E) (hu : ratClass u = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ d • u = 0 := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (intBoundary4 E)).mkQ_surjective u
  rw [ratClass_mk] at hu
  obtain ⟨b,_,hb⟩ := (mem_fourBoundaries _).mp ((Submodule.Quotient.mk_eq_zero _).mp hu)
  obtain ⟨d,hd,w,hw⟩ := clear_denominators b
  refine ⟨d,hd,?_⟩
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨w,Subtype.ext (rat_injective 4 ?_)⟩
  change rat (zBoundary 4 w) = rat (d • c.val)
  rw [rat_boundary,hw,map_smul,map_smul,← Int.cast_smul_eq_zsmul ℚ,hb]
  rfl

/-- The affine integral group is free, hence rationalization loses no class. -/
theorem integralToSupported_affine_injective :
    Function.Injective (Pham.integralToSupported Pham.lastChart) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let u := (integralHomologyEquiv Pham.lastChart).symm x
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set Pham.lastChart)) (Y := Pham.lastChart)
    (Homeomorph.Set.univ Pham.lastChart)
  change e (ratClass u) = 0 at hx
  obtain ⟨d,hd,hu⟩ := torsion_of_ratClass_zero u (e.injective (hx.trans (map_zero e).symm))
  have hh := congrArg (fun t => affineIntegralEquiv (integralHomologyEquiv Pham.lastChart t)) hu
  change affineIntegralEquiv ((integralHomologyEquiv _) (d • u)) =
    affineIntegralEquiv ((integralHomologyEquiv _) 0) at hh
  simp only [map_zsmul,map_zero,AddEquiv.apply_symm_apply,u] at hh
  exact affineIntegralEquiv.injective (((smul_eq_zero.mp hh).resolve_left hd).trans (map_zero _).symm)

end
end OMA.FermatFourfold.AffineSkeleton
