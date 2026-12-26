import HRSRegularLinear

/-! A finite jointly separating family of good projections which are
locally open on a dense subset. The points at which openness holds
may be chosen as a single countable dense subset of the punctured set. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong OMA.HodgeFiniteness OMA.FS.Projector
open Set Filter MeasureTheory Metric
open scoped Topology
variable {n : ℕ} {C : Set (HomVec n)} {r : ℝ}

theorem local_openness_ae (h : SmoothAway C 2) {z : HomVec n} (hz : z ∈ C) (hn : z ≠ 0) :
    ∀ᵐ A : Rows n, 𝓝 (project A z) ≤ Filter.map (project A) (𝓝[C] z) := by
  obtain ⟨V,W,f,_,op,_,hw,_,df,inj,im,_⟩ := h z hz hn
  have mem : z ∈ f '' V := by rw [im]; exact ⟨hz,hw⟩
  obtain ⟨u,hu,rfl⟩ := mem
  have sf : ContDiffAt ℝ 1 f u := (holomorphic_smooth op df 1).contDiffAt (op.mem_nhds hu)
  have tend : Tendsto f (𝓝 u) (𝓝[C] (f u)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨sf.continuousAt.tendsto,?_⟩
    filter_upwards [op.mem_nhds hu] with v hv
    exact (show f v ∈ C ∩ W by rw [← im]; exact mem_image_of_mem _ hv).1
  filter_upwards [regular_linear_ae _ (inj u hu)] with A ha
  have sm : ContDiffAt ℝ 1 (project A ∘ f) u :=
    (project A).restrictScalars ℝ |>.contDiff.contDiffAt.comp u sf
  have df' := (project A).hasFDerivAt.comp u (df.differentiableAt (op.mem_nhds hu)).hasFDerivAt
  have der := sm.hasStrictFDerivAt' (df'.restrictScalars ℝ) one_ne_zero
  have eq := der.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr ha)
  have le := Filter.map_mono (m := project A) tend
  rw [Filter.map_map,eq] at le
  exact le

theorem dense_openness_ae (hz : (0 : HomVec n) ∈ closure (C \ {0})) (h : SmoothAway C 2) :
    ∀ᵐ A : Rows n, C ⊆ closure {z | z ∈ C ∧
      𝓝 (project A z) ≤ Filter.map (project A) (𝓝[C] z)} := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (↥(C \ {0}))
  have ha : ∀ᵐ A : Rows n, ∀ x ∈ D,
      𝓝 (project A x.val) ≤ Filter.map (project A) (𝓝[C] x.val) :=
    (ae_ball_iff hD).mpr fun x _ => local_openness_ae h x.property.1 x.property.2
  filter_upwards [ha] with A hA
  have sub : C \ {0} ⊆ closure {z | z ∈ C ∧
      𝓝 (project A z) ≤ Filter.map (project A) (𝓝[C] z)} := by
    intro z hzc
    apply mem_closure_iff_nhds.mpr
    intro U hu
    let x : ↥(C \ {0}) := ⟨z,hzc⟩
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff_nhds.mp (hd x) _
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hu)
    exact ⟨y.val,hy,y.property.1,hA y hyD⟩
  intro z hz'
  by_cases e : z = 0
  · rw [e]
    exact closure_minimal sub isClosed_closure hz
  exact sub ⟨hz',e⟩

theorem regular_joint_projections (hz : (0 : HomVec n) ∈ closure (C \ {0})) (h : SmoothAway C 2) :
    ∃ r : ℝ, 0 < r ∧ ∃ (ι : Type) (_ : Fintype ι) (P : ι → HomVec n →L[ℂ] Base),
      (∀ i, Good C r (P i)) ∧ (∀ z : HomVec n, (∀ i, P i z = 0) → z = 0) ∧
      ∀ i, C ⊆ closure {z | z ∈ C ∧ 𝓝 (P i z) ≤ Filter.map (P i) (𝓝[C] z)} := by
  classical
  obtain ⟨r,hr,link⟩ := sphere_charts h
  have hg := (good_ae hz (r := r) link).and (dense_openness_ae hz h)
  let J := {A : Rows n // Good C r (project A) ∧ C ⊆ closure {z | z ∈ C ∧
    𝓝 (project A z) ≤ Filter.map (project A) (𝓝[C] z)}}
  let U (a : J) : Set (HomVec n) := {z | project a.val z ≠ 0}
  have op (a) : IsOpen (U a) := isOpen_ne_fun (project a.val).continuous continuous_const
  have cover : sphere (0 : HomVec n) 1 ⊆ ⋃ a, U a := by
    intro z hz'
    have hn : z ≠ 0 := by rintro rfl; simp at hz'
    obtain ⟨A,hA,ha⟩ := (hg.and (avoid_point hn)).exists
    exact mem_iUnion.mpr ⟨⟨A,hA⟩,ha⟩
  obtain ⟨S,hS⟩ := (isCompact_sphere _ _).elim_finite_subcover U op cover
  refine ⟨r,hr,↥S,inferInstance,fun a => project a.val.val,fun a => a.val.property.1,?_,
    fun a => a.val.property.2⟩
  intro z he
  by_contra hn
  let b : ℂ := ‖z‖
  have hunit : b⁻¹ • z ∈ sphere (0 : HomVec n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,
      show ‖b‖ = ‖z‖ by simp [b],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨a,ha,hne⟩ := mem_iUnion₂.mp (hS hunit)
  apply hne
  rw [map_smul,show project a.val z = 0 from he ⟨a,ha⟩,smul_zero]

end OMA.HodgeStein
