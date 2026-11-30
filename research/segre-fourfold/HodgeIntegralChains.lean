import HodgeSegreFourfold
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

namespace OMA.IntegralChains
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles
noncomputable section

abbrev ZChain (k : ℕ) (T : Type*) [TopologicalSpace T] := Simplex k T →₀ ℤ

variable {T : Type*} [TopologicalSpace T]

def zBoundary (k : ℕ) : ZChain (k+1) T →ₗ[ℤ] ZChain k T :=
  Finsupp.linearCombination ℤ fun s =>
    ∑ i : Fin (k+2), Finsupp.single (simplexFace s i) ((-1 : ℤ)^i.val)

theorem zBoundary_single (k : ℕ) (s : Simplex (k+1) T) (q : ℤ) :
    zBoundary k (Finsupp.single s q) =
      ∑ i : Fin (k+2), Finsupp.single (simplexFace s i) (q * (-1 : ℤ)^i.val) := by
  simp [zBoundary,Finset.smul_sum,Finsupp.smul_single]

def rat {k : ℕ} : ZChain k T →ₗ[ℤ] Chain k T :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

theorem rat_apply {k : ℕ} (z : ZChain k T) (s : Simplex k T) : rat z s = (z s : ℚ) := rfl

theorem rat_single {k : ℕ} (s : Simplex k T) (q : ℤ) :
    rat (Finsupp.single s q) = Finsupp.single s (q : ℚ) :=
  Finsupp.mapRange_single (hf := map_zero (Algebra.linearMap ℤ ℚ))

theorem rat_injective (k : ℕ) : Function.Injective (rat (T := T) (k := k)) := by
  intro a b h
  ext s
  have hh : (a s : ℚ) = (b s : ℚ) := DFunLike.congr_fun h s
  exact_mod_cast hh

theorem rat_boundary {k : ℕ} (z : ZChain (k+1) T) :
    rat (zBoundary k z) = boundary k (rat z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s q =>
    rw [zBoundary_single,rat_single,boundary_single,map_sum]
    simp only [rat_single,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem zBoundary_boundary {k : ℕ} (z : ZChain (k+2) T) : zBoundary k (zBoundary (k+1) z) = 0 := by
  apply rat_injective
  rw [rat_boundary,rat_boundary,boundary_boundary,map_zero]

/-- One common nonzero denominator clears every coefficient in a finite singular chain. -/
theorem clear_denominators {k : ℕ} (c : Chain k T) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : ZChain k T, rat z = (d : ℚ) • c := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) c.support c
  let f (s : Simplex k T) : ℤ := if hs : s ∈ c.support then (hd s hs).choose else 0
  have hf (s : Simplex k T) : f s ≠ 0 → s ∈ c.support := by
    contrapose!
    intro hs
    simp only [f,dif_neg hs]
  refine ⟨d.val,mem_nonZeroDivisors_iff_ne_zero.mp d.property,Finsupp.onFinset c.support f hf,?_⟩
  ext s
  change (f s : ℚ) = (d.val : ℚ) * c s
  by_cases hs : s ∈ c.support
  · rw [show f s = (hd s hs).choose by simp only [f,dif_pos hs]]
    simpa [zsmul_eq_mul] using (hd s hs).choose_spec
  · simp only [f,dif_neg hs,Int.cast_zero,Finsupp.notMem_support_iff.mp hs,mul_zero]

def cycles4 (T : Type*) [TopologicalSpace T] := LinearMap.ker (zBoundary (T := T) 3)

def intBoundary4 (T : Type*) [TopologicalSpace T] : ZChain 5 T →ₗ[ℤ] cycles4 T :=
  (zBoundary 4).codRestrict _ fun z => zBoundary_boundary z

abbrev intH4 (T : Type*) [TopologicalSpace T] := (cycles4 T) ⧸ LinearMap.range (intBoundary4 T)

def ratCycle : cycles4 T →ₗ[ℤ] fourCycles (Set.univ : Set T) :=
  (rat.comp (cycles4 T).subtype).codRestrict ((fourCycles (Set.univ : Set T)).restrictScalars ℤ)
    fun c => by
      refine ⟨fun _ _ _ => Set.mem_univ _,?_⟩
      change boundary 3 (rat c.val) = 0
      rw [← rat_boundary,show zBoundary 3 c.val = 0 from c.property,map_zero]

def ratClass : intH4 T →ₗ[ℤ] FourHomology (Set.univ : Set T) :=
  (LinearMap.range (intBoundary4 T)).liftQ
    (((fourCycleClass (Set.univ : Set T)).restrictScalars ℤ).comp ratCycle) (by
      rintro _ ⟨z,rfl⟩
      change (fourBoundaries (Set.univ : Set T)).mkQ _ = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (mem_fourBoundaries _).mpr ⟨rat z,fun _ _ _ => Set.mem_univ _,(rat_boundary z).symm⟩)

theorem ratClass_mk (z : cycles4 T) :
    ratClass ((LinearMap.range (intBoundary4 T)).mkQ z) = fourCycleClass _ (ratCycle z) := rfl

theorem clear_class (x : FourHomology (Set.univ : Set T)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : intH4 T, ratClass z = (d : ℚ) • x := by
  obtain ⟨c,rfl⟩ := (fourBoundaries (Set.univ : Set T)).mkQ_surjective x
  obtain ⟨d,hd,z,hz⟩ := clear_denominators c.val
  have zc : z ∈ cycles4 T := by
    apply rat_injective 3
    rw [rat_boundary,hz,map_smul,show boundary 3 c.val = 0 from c.property.2,smul_zero,map_zero]
  refine ⟨d,hd,(LinearMap.range (intBoundary4 T)).mkQ ⟨z,zc⟩,?_⟩
  rw [ratClass_mk]
  change fourCycleClass _ (ratCycle ⟨z,zc⟩) = (d:ℚ) • fourCycleClass _ c
  rw [← map_smul]
  exact congrArg (fourCycleClass _) (Subtype.ext hz)

variable {I : Type*} [Fintype I]

def rationalGenerators (G : I → intH4 T) : (I → ℚ) →ₗ[ℚ] FourHomology (Set.univ : Set T) where
  toFun a := ∑ i, a i • ratClass (G i)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem rational_onto_of_integral_span (G : I → intH4 T)
    (h : Submodule.span ℤ (Set.range G) = ⊤) : Function.Surjective (rationalGenerators G) := by
  intro x
  obtain ⟨d,hd,z,hz⟩ := clear_class x
  have hmem : z ∈ Submodule.span ℤ (Set.range G) := h ▸ Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  have hrat := congrArg ratClass ha
  rw [map_sum] at hrat
  simp only [map_smul] at hrat
  have hterm (i : I) : a i • ratClass (G i) = (a i : ℚ) • ratClass (G i) := by
    rw [Int.cast_smul_eq_zsmul]
  simp_rw [hterm] at hrat
  refine ⟨fun i => (d:ℚ)⁻¹ * (a i:ℚ),?_⟩
  change ∑ i, ((d:ℚ)⁻¹ * (a i:ℚ)) • ratClass (G i) = x
  simp_rw [← smul_smul]
  rw [← Finset.smul_sum,hrat,hz,inv_smul_smul₀ (by exact_mod_cast hd)]

theorem supported_onto_of_integral_span (X : Set T) (G : I → intH4 X)
    (h : Submodule.span ℤ (Set.range G) = ⊤) :
    ∃ f : (I → ℚ) →ₗ[ℚ] FourHomology X, Function.Surjective f := by
  let e := fourHomologyOfHomeomorph (X := (Set.univ : Set X)) (Y := X) (Homeomorph.Set.univ X)
  exact ⟨e.toLinearMap.comp (rationalGenerators G),e.surjective.comp (rational_onto_of_integral_span G h)⟩

/-- An additive cellular comparison with the free abelian group on the cells
already suffices; no rational-coefficient comparison functor is required. -/
theorem supported_onto_of_integral_equiv (X : Set T) (e : (I →₀ ℤ) ≃+ intH4 X) :
    ∃ f : (I → ℚ) →ₗ[ℚ] FourHomology X, Function.Surjective f := by
  let G (i : I) := e (Finsupp.single i 1)
  apply supported_onto_of_integral_span X G
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨z,rfl⟩ := e.surjective x
  induction z using Finsupp.induction_linear with
  | zero => exact map_zero e ▸ (Submodule.span ℤ (Set.range G)).zero_mem
  | add a b ha hb => rw [map_add]; exact (Submodule.span ℤ (Set.range G)).add_mem ha hb
  | single i q =>
    have h : (Finsupp.single i q : I →₀ ℤ) = q • Finsupp.single i 1 := by
      simp [Finsupp.smul_single]
    rw [h,map_zsmul]
    exact (Submodule.span ℤ (Set.range G)).smul_mem q (Submodule.subset_span ⟨i,rfl⟩)

end
end OMA.IntegralChains
