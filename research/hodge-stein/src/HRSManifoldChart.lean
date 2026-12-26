import HPLPuncture

/-! Topological part of the comparison. Extend a chart on the punctured
set arbitrarily outside its source. The given inverse is only continuous
on the image. This is enough to show that the induced chart maps the
neighborhood filter onto a neighborhood filter in the subtype. -/
noncomputable section
namespace OMA.HodgeStein
open OMA.S_wp_hodge_conjecture OMA.HodgeLelong Set Filter
open scoped Topology
variable {e n : ℕ} {C : Set (HomVec n)}

theorem punctured_chart (h : SmoothAway C e) (x : ↥(C \ {0})) :
    ∃ (u : ℂ × HChartSpace e) (p : ℂ × HChartSpace e → ↥(C \ {0})),
      p u = x ∧ 𝓝 x ≤ map p (𝓝 u) ∧
      (∀ᶠ t in 𝓝 u, DifferentiableAt ℂ (Subtype.val ∘ p) t) ∧
      Function.Injective (fderiv ℂ (Subtype.val ∘ p) u) := by
  classical
  obtain ⟨V,W,f,r,hV,hW,hx,hn,hd,hi,im,cr,lf⟩ := h x.val x.property.1 x.property.2
  have mem (t) (ht : t ∈ V) : f t ∈ C \ {0} := by
    have hv : f t ∈ C ∩ W := im ▸ mem_image_of_mem f ht
    exact ⟨hv.1,fun e => hn ((show f t = 0 from e) ▸ hv.2)⟩
  let p := fun t => if ht : t ∈ V then (⟨f t,mem t ht⟩ : ↥(C \ {0})) else x
  let R : ↥(C \ {0}) → ℂ × HChartSpace e := r ∘ Subtype.val
  have eq (t) (ht : t ∈ V) : (p t).val = f t := by simp only [p,dif_pos ht]
  have right (y : ↥(C \ {0})) (hy : y.val ∈ W) : R y ∈ V ∧ p (R y) = y := by
    have m : y.val ∈ f '' V := by rw [im]; exact ⟨y.property.1,hy⟩
    obtain ⟨t,ht,he⟩ := m
    have a : R y = t := (congrArg r he.symm).trans (lf ht)
    rw [a]
    exact ⟨ht,Subtype.ext ((eq _ ht).trans he)⟩
  obtain ⟨hu,hp⟩ := right x hx
  have ev : Subtype.val ∘ p =ᶠ[𝓝 (R x)] f :=
    (hV.eventually_mem hu).mono eq
  refine ⟨R x,p,hp,?_,?_,?_⟩
  · have hw : ∀ᶠ y : ↥(C \ {0}) in 𝓝 x, y.val ∈ W :=
      continuous_subtype_val.continuousAt.eventually (hW.mem_nhds hx)
    have ct : Tendsto R (𝓝 x) (𝓝 (R x)) := by
      have c : Tendsto Subtype.val (𝓝 x) (𝓝[C ∩ W] x.val) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
          hw.mono fun y hy => ⟨y.property.1,hy⟩⟩
      exact (cr x.val ⟨x.property.1,hx⟩).tendsto.comp c
    have e : p ∘ R =ᶠ[𝓝 x] id := hw.mono fun y hy => (right y hy).2
    have ht := map_mono (m := p) ct
    rwa [map_map,map_congr e,map_id] at ht
  · filter_upwards [hV.mem_nhds hu,eventually_eventually_nhds.mpr ev] with t ht he
    exact (hd.differentiableAt (hV.mem_nhds ht)).congr_of_eventuallyEq he
  · rw [ev.fderiv_eq]
    exact hi _ hu

end OMA.HodgeStein
