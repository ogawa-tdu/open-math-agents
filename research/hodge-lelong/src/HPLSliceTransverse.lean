import HPLSlice
import HPLTransverse

/-! An affine complex line through any transverse zero detects its
multiplicity one, including the sign in the local current identity. -/
noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Filter Set Metric InnerProductSpace
open Complex (I)
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira OMA.HodgeLefschetz
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d}

variable {s : Section L} {x : HSpace n}

def Slice.line {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (hg : HolLiftInto Y U g) {u : HChartSpace d} (hu : u ∈ U)
    (v : HChartSpace d) : Slice Y d where
  U := U
  g := g
  hg := hg
  a z := u + z • v
  ha := Differentiable.analyticAt (by fun_prop) 0
  hu := by simpa using hu

theorem TransverseAt.exists_slice (ht : TransverseAt s x) :
    ∃ (C : Slice Y d) (i : L.ι), C.pt 0 = x ∧ C.pt 0 ∈ L.U i ∧
      deriv (C.equation s i) 0 ≠ 0 := by
  obtain ⟨P,u,hu,he,hd⟩ := ht
  let F := fun t => s.val P.i (projPt (P.g t))
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℂ F u v ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  let C := Slice.line P.hg hu v
  have he' : C.pt 0 = projPt (P.g u) := by simp [C,Slice.line,Slice.pt]
  refine ⟨C,P.i,he'.trans he,he'.symm ▸ (P.im u hu).1,?_⟩
  have hl : HasDerivAt (fun z : ℂ => u + z • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add u
  have hf : HasFDerivAt F (fderiv ℂ F u) (u + (0:ℂ) • v) := by
    simpa using (s.hol P.i P.hg _ hu (P.im u hu).1).hasFDerivAt
  exact (hf.comp_hasDerivAt 0 hl).deriv.trans_ne hv

theorem Transverse.order_one (ht : Transverse s) (hx : x ∈ s.zeros) :
    ∃ C : Slice Y d, C.pt 0 = x ∧ ∀ i : L.ι, C.pt 0 ∈ L.U i →
      analyticOrderAt (C.equation s i) 0 = 1 := by
  obtain ⟨C,i,he,hi,hd⟩ := (ht x hx).exists_slice
  have hz : C.equation s i 0 = 0 :=
    (s.zeros_iff C.mem hi).mp (he.symm ▸ hx)
  refine ⟨C,he,fun j hj => (C.order_eq s hj hi).trans ?_⟩
  exact (C.equation_analytic s hi).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd

theorem Transverse.lelong (ht : Transverse s) (M : HermMetric L) (hx : x ∈ s.zeros) :
    ∃ C : Slice Y d, C.pt 0 = x ∧ ∀ i : L.ι, C.pt 0 ∈ L.U i →
      ∃ V ∈ 𝓝 (0 : ℂ), ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ V →
        (∫ z, logNorm M s (C.pt z) * lap ψ z) =
        (2 * Real.pi : ℂ) * ψ 0 - (1/2 : ℂ) * (∫ z, lap (C.potential M i) z * ψ z) := by
  obtain ⟨C,he,ho⟩ := ht.order_one hx
  refine ⟨C,he,?_⟩
  intro i hi
  have hne : analyticOrderAt (C.equation s i) 0 ≠ ⊤ := by rw [ho i hi]; simp
  simpa only [analyticOrderNatAt,ho i hi,ENat.toNat_one,Nat.cast_one,mul_one] using
    C.lelong M s hi ((C.finite_iff s hi).mp hne)

end OMA.HodgeLelong
