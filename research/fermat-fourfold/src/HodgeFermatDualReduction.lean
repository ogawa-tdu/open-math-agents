import HodgeFermatSinglePeriod

/-! The rational cocycle condition in the Fermat middle-degree case of
the proposed reduction R3. A single fixed Griffiths form suffices. -/

namespace OMA.FermatFourfold.Pham.DualReduction

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

noncomputable section

/-- A functional on rational fourth homology factors through the single complex
period exactly when it annihilates the twenty-one named plane classes. -/
theorem factors_iff_plane_values (L : FourHomology cubic →ₗ[ℚ] ℚ) :
    (∃ f : ℂ →ₗ[ℚ] ℚ, L = f.comp mixedHomologyPeriod) ↔
      ∀ i : Fin 21, L (yangYuClass i) = 0 := by
  have span_eq := middle_hodge_eq_plane_span.symm.trans diagonal_eq_single_period_kernel
  constructor
  · rintro ⟨f,rfl⟩ i
    have h := Submodule.subset_span (R := ℚ) (Set.mem_range_self i : yangYuClass i ∈ _)
    rw [span_eq] at h
    change f (mixedHomologyPeriod (yangYuClass i)) = 0
    rw [LinearMap.mem_ker.mp h, map_zero]
  · intro h
    have hk : LinearMap.ker mixedHomologyPeriod ≤ LinearMap.ker L := by
      rw [← span_eq, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact h i
    let q := (LinearMap.ker mixedHomologyPeriod).liftQ L hk
    let v := q.comp mixedHomologyPeriod.quotKerEquivRange.symm.toLinearMap
    obtain ⟨f,hf⟩ := v.exists_extend
    refine ⟨f,?_⟩
    apply LinearMap.ext
    intro x
    let y : LinearMap.range mixedHomologyPeriod := ⟨mixedHomologyPeriod x,x,rfl⟩
    have he : f (mixedHomologyPeriod x) = v y := DFunLike.congr_fun hf y
    change L x = f (mixedHomologyPeriod x)
    rw [he]
    exact (congrArg q (mixedHomologyPeriod.quotKerEquivRange_symm_apply_image x y.property)).symm

/-- The simplex cocycle equation of R3, specialized to the cubic. -/
abbrev IsCocycle (φ : Simplex 4 (HSpace 5) → ℚ) : Prop :=
  ∀ s : Simplex 5 (HSpace 5), (∀ t, s t ∈ cubic) →
    (∑ i : Fin 6, (-1 : ℚ) ^ i.val * φ (simplexFace s i)) = 0

private theorem boundary_vanishes {φ : Simplex 4 (HSpace 5) → ℚ} (hφ : IsCocycle φ)
    (c : Chain 5 (HSpace 5)) (hc : ChainIn cubic c) :
    Finsupp.linearCombination ℚ φ (boundary 4 c) = 0 := by
  classical
  have he : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← he, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [boundary_single, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hφ s (hc s (Finsupp.mem_support_iff.mp hs)), mul_zero]

/-- Evaluation of a rational simplex cocycle on the official homology quotient. -/
def evalCocycle {φ : Simplex 4 (HSpace 5) → ℚ} (hφ : IsCocycle φ) :
    FourHomology cubic →ₗ[ℚ] ℚ :=
  (fourBoundaries cubic).liftQ ((Finsupp.linearCombination ℚ φ).comp (fourCycles cubic).subtype)
    (by
      intro c hc
      obtain ⟨b,hb,he⟩ := (mem_fourBoundaries c).mp hc
      change Finsupp.linearCombination ℚ φ c.val = 0
      rw [← he]
      exact boundary_vanishes hφ b hb)

/-- For this cubic only the evaluations on twenty-one fixed cycles need to be
checked. The rational reading may be chosen on all of ℂ. -/
theorem single_reading {φ : Simplex 4 (HSpace 5) → ℚ} (hφ : IsCocycle φ)
    (hplane : ∀ i : Fin 21, Finsupp.linearCombination ℚ φ (yangYuPlane i).planeCycle.val = 0) :
    ∃ f : ℂ →ₗ[ℚ] ℚ,
      ∀ c : Chain 4 (HSpace 5), ChainIn cubic c → IsSmoothChain c → IsCycle c →
        Finsupp.linearCombination ℚ φ c = f (period griffithsTest c) := by
  obtain ⟨f,hf⟩ := (factors_iff_plane_values (evalCocycle hφ)).2 hplane
  refine ⟨f,?_⟩
  intro c hc hs hz
  let z : fourCycles cubic := ⟨c,hc,hz⟩
  have he := DFunLike.congr_fun hf (fourCycleClass cubic z)
  change Finsupp.linearCombination ℚ φ c = f (mixedHomologyPeriod (fourCycleClass cubic z)) at he
  exact he.trans (congrArg f (griffithsTest_spec.2.1 z hs))

/-- The specialized conclusion of R3 H2 at n=5, d=4, X the Fermat cubic
and k=2, with the one-element family consisting of the fixed Griffiths form. -/
theorem fermat_middle_H2 (φ : Simplex 4 (HSpace 5) → ℚ) (hφ : IsCocycle φ)
    (van : ∀ Y : Set (HSpace 5), Y ⊆ cubic → SmallSupport 5 2 Y →
      ∀ a : Chain 4 (HSpace 5), ChainIn Y a → IsCycle a →
        Finsupp.linearCombination ℚ φ a = 0) :
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace 5) 4) (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
      (∀ j, OffDiagonalTest cubic 4 2 (ω j)) ∧
      ∀ c : Chain 4 (HSpace 5), ChainIn cubic c → IsSmoothChain c → IsCycle c →
        Finsupp.linearCombination ℚ φ c = ∑ j, f j (period (ω j) c) := by
  have hp (i : Fin 21) : Finsupp.linearCombination ℚ φ (yangYuPlane i).planeCycle.val = 0 :=
    van yangYuSupport yangYuSupport_subset smallSupport_yangYu _
      (fun s hs t => Set.mem_iUnion.mpr ⟨i,(yangYuPlane i).planeCycle.property.1 s hs t⟩)
      (yangYuPlane i).planeCycle.property.2
  obtain ⟨f,hf⟩ := single_reading hφ hp
  refine ⟨1,fun _ => griffithsTest,fun _ => f,fun _ => griffithsTest_spec.1,?_⟩
  intro c hc hs hz
  simpa using hf c hc hs hz

end
end OMA.FermatFourfold.Pham.DualReduction
