import HPLJet

/-! One extra standard twist separates first jets. At a fixed point use
a generating section that does not vanish there. Multiplication by that
section acts invertibly on first jets by the Leibniz rule. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}


variable {L : HolLine Y d} {ι : Type} [Fintype ι]

def SpansJets (s : ι → Section L) : Prop :=
  ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d},
    HolLiftInto Y U g → u ∈ U → Function.Injective (fderiv ℝ (fun t => projPt (g t)) u) →
    ∀ i : L.ι, projPt (g u) ∈ L.U i →
      JetSpanning (fun j => (s j).val i (projPt (g u)))
        (fun j => fderiv ℂ (fun t => (s j).val i (projPt (g t))) u)

theorem standard_spans_jets (hs : SmoothProj n d Y) : SpansJets (coordinate hs) := by
  intro U g u hg hu hi i hx
  exact standard_jet hs hg hu hi i hx

theorem JetSpanning.separates {b : ι → ℂ} {A : ι → HChartSpace d →L[ℂ] ℂ}
    (h : JetSpanning b A) (t : ℂ) (v : HChartSpace d)
    (he : ∀ j, t * b j + A j v = 0) : t = 0 ∧ v = 0 := by
  have z0 (z : ℂ) (D : HChartSpace d →L[ℂ] ℂ) : t * z + D v = 0 := by
    obtain ⟨a,ha,hd⟩ := h z D
    rw [← ha,← hd,Finset.mul_sum,_root_.sum_apply,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [_root_.smul_apply,smul_eq_mul]
    linear_combination (a j) * he j
  refine ⟨by simpa using z0 1 0,?_⟩
  funext j
  simpa only [mul_zero,zero_add,ContinuousLinearMap.proj_apply,Pi.zero_apply]
    using z0 0 (ContinuousLinearMap.proj j)

theorem jet_mul_test {u : HChartSpace d} {s : HChartSpace d → ℂ} {f : ι → HChartSpace d → ℂ}
    (hs : DifferentiableAt ℂ s u) (hn : s u ≠ 0) (hf : ∀ j, DifferentiableAt ℂ (f j) u)
    (hj : JetSpanning (fun j => f j u) (fun j => fderiv ℂ (f j) u))
    (a : ℂ) (v : HChartSpace d)
    (he : ∀ j, a * (s u * f j u) + fderiv ℂ (fun t => s t * f j t) u v = 0) :
    a = 0 ∧ v = 0 := by
  have eq (j) : (a * s u + fderiv ℂ s u v) * f j u +
      fderiv ℂ (f j) u (s u • v) = 0 := by
    have h := he j
    rw [fderiv_fun_mul hs (hf j),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
      smul_eq_mul,smul_eq_mul] at h
    rw [map_smul,smul_eq_mul]
    linear_combination h
  obtain ⟨h₁,h₂⟩ := hj.separates _ _ eq
  have hv : v = 0 := (smul_eq_zero.mp h₂).resolve_left hn
  rw [hv,map_zero,add_zero] at h₁
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hn,hv⟩

def Section.more (hs : SmoothProj n d Y) {q : ℕ} (s : Section (twist L (standard hs) q))
    (j : Fin (n+1)) : Section (twist L (standard hs) (q+1)) where
  val i x := s.val i x * (coordinate hs j).val i.2 x
  hol i _ _ hg u hu hx := (s.hol i hg u hu hx).mul ((coordinate hs j).hol i.2 hg u hu hx.2)
  glue i k x hx hi hk := by
    rw [s.glue i k x hx hi hk,(coordinate hs j).glue i.2 k.2 x hx hi.2 hk.2]
    simp only [twist,pow_succ]
    ring

theorem twist_spans_jets (hs : SmoothProj n d Y) {q : ℕ}
    (h : Generated (twist L (standard hs) q)) :
    ∃ (m : ℕ) (s : Fin m × Fin (n+1) → Section (twist L (standard hs) (q+1))), SpansJets s := by
  obtain ⟨m,s,gen⟩ := h
  refine ⟨m,fun p => Section.more hs (s p.1) p.2,?_⟩
  intro U g u hg hu hi i hx
  obtain ⟨k,hk⟩ := gen _ (hg.2.2 u hu).2
  have hn := ((s k).nz_iff (hg.2.2 u hu).2 (i := i) hx).mp hk
  apply jet_criterion
  intro a v he
  exact jet_mul_test ((s k).hol i hg u hu hx) hn
    (fun j => (coordinate hs j).hol i.2 hg u hu hx.2)
    (standard_jet hs hg hu hi i.2 hx.2) a v (fun j => he (k,j))

end OMA.HodgeKodaira
