import HPLPuncture

/-! Isolated extension in nonpositive codimension. No invariance under
dilations is used. Full-rank charts make the punctured set open, and
the ambient punctured complex vector space is connected. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeFiniteness OMA.HodgeLelong
open Set Filter
open scoped Topology

variable {n e : ℕ} {C : Set (HomVec n)}

theorem open_punctured_of_le (hn : n ≤ e) (h : SmoothAway C e) :
    IsOpen (C \ {0}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨V,W,f,_,op,_,hw,h0,df,inj,im,_⟩ := h z hz.1 hz.2
  have mem : z ∈ f '' V := by rw [im]; exact ⟨hz.1,hw⟩
  obtain ⟨u,hu,rfl⟩ := mem
  let A := fderiv ℂ f u
  have le := LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) (inj u hu)
  have dim : Module.finrank ℂ (ℂ × HChartSpace e) = Module.finrank ℂ (HomVec n) := by
    simp only [HChartSpace, HomVec, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      Fintype.card_fin] at le ⊢
    omega
  have surj : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (inj u hu)
  have sf : ContDiffAt ℝ 1 f u := (holomorphic_smooth op df 1).contDiffAt (op.mem_nhds hu)
  have der : HasStrictFDerivAt f (A.restrictScalars ℝ) u :=
    sf.hasStrictFDerivAt' ((df.differentiableAt (op.mem_nhds hu)).hasFDerivAt.restrictScalars ℝ)
      one_ne_zero
  have eq := der.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  have ho : f '' V ∈ 𝓝 (f u) := eq ▸ image_mem_map (op.mem_nhds hu)
  rw [im] at ho
  exact mem_of_superset ho fun y hy => ⟨hy.1,fun he => h0 ((show y = 0 from he) ▸ hy.2)⟩

theorem full_of_smooth_away (hn : n ≤ e) (hc : IsClosed C)
    (h0 : (0 : HomVec n) ∈ closure (C \ {0})) (h : SmoothAway C e) : C = univ := by
  have hzero : (0 : HomVec n) ∈ C := closure_minimal sdiff_subset hc h0
  have rank : 1 < Module.rank ℝ (HomVec n) := by
    rw [← Module.finrank_eq_rank,← Module.finrank_mul_finrank ℝ ℂ (HomVec n)]
    simp only [HomVec,Complex.finrank_real_complex,Module.finrank_pi,Fintype.card_fin]
    exact_mod_cast (show 1 < 2 * (n+1) by omega)
  have conn := (isPathConnected_compl_singleton_of_one_lt_rank rank 0).isConnected
  obtain ⟨z,_,hz⟩ := mem_closure_iff_nhds.mp h0 univ univ_mem
  have sub : ({0}ᶜ : Set (HomVec n)) ⊆ C \ {0} := by
    refine conn.isPreconnected.subset_left_of_subset_union (open_punctured_of_le hn h)
      hc.isOpen_compl (disjoint_left.mpr fun _ hi hj => hj hi.1) ?_ ⟨z,hz.2,hz⟩
    intro y hy
    by_cases h' : y ∈ C
    · exact Or.inl ⟨h',hy⟩
    · exact Or.inr h'
  exact eq_univ_of_forall fun y => by
    by_cases hy : y = 0
    · exact hy.symm ▸ hzero
    · exact (sub hy).1

theorem isolated_small {n : ℕ} (hn : n ≤ 2) : IsolatedExtension n := by
  intro C hc h0 h
  have eq := full_of_smooth_away hn hc h0 h
  exact ⟨1,fun _ _ => 0,fun _ => analyticAt_const,Eventually.of_forall fun z => by simp [eq]⟩

end OMA.HodgeStein
