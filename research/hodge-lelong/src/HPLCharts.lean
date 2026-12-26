import HPLOpen
import HPLNormal

/-! The charts in the official definition of smoothness for a transverse
zero set, including the relative image equality and continuous inverse. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

def Charts (Z : Set (HSpace n)) (e : ℕ) : Prop :=
  ∀ x ∈ Z, ∃ (U : Set (HChartSpace e)) (V : Set (HSpace n))
      (g : HChartSpace e → (Fin (n+1) → ℂ)) (h : HSpace n → HChartSpace e),
      HolLiftInto Z U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = Z ∩ V ∧
      ContinuousOn h (Z ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

variable {e : ℕ} {L' : HolLine Y (e+1)} {s : Section L'} {x : HSpace n}

theorem NormalCoordinates.open_chart (hs : SmoothProj n (e+1) Y)
    (C : NormalCoordinates s x) :
    ∃ (T : Set (ℂ × HChartSpace e)) (W : Set (HSpace n)) (r : HSpace n → ℂ × HChartSpace e),
    IsOpen T ∧ T ⊆ C.V ∧ IsOpen W ∧ x ∈ W ∧ ContinuousOn r W ∧ MapsTo r W T ∧
    (∀ y ∈ Y ∩ W, C.point (r y) = y) ∧ ∀ t ∈ T, r (C.point t) = t := by
  have dim := ((LocalParameter.split e).toLinearEquiv.restrictScalars ℝ).finrank_eq
  obtain ⟨W,r,ow,hw,cr,mr,eq,near⟩ := relative_inverse hs C.zero C.openV (C.smooth 1)
    (fun _ h => C.mem h) (C.imm C.zero) dim
  let T := C.V ∩ interior {t | r (C.point t) = t}
  have ot : IsOpen T := C.openV.inter isOpen_interior
  have ht : (0 : ℂ × HChartSpace e) ∈ T :=
    ⟨C.zero,mem_interior_iff_mem_nhds.mpr near⟩
  have hc : C.point 0 = x := C.center
  refine ⟨T,W ∩ r ⁻¹' T,r,ot,inter_subset_left,cr.isOpen_inter_preimage ow ot,?_,
    cr.mono inter_subset_left,fun _ h => h.2,
    fun _ h => eq _ ⟨h.1,h.2.1⟩,fun _ h => ?_⟩
  · rw [← hc]
    exact ⟨hw,show r (C.point 0) ∈ T by rwa [near.self_of_nhds]⟩
  · exact interior_subset (s := {t | r (C.point t) = t}) h.2

theorem transverse_charts (hs : SmoothProj n (e+1) Y) (tr : Transverse s) :
    Charts s.zeros e := by
  intro x hx
  obtain ⟨C⟩ := normal_coordinates hx (tr x hx)
  obtain ⟨T,W,r,ot,sub,ow,hw,cr,mr,right,left⟩ := C.open_chart hs
  let I : HChartSpace e →L[ℂ] ℂ × HChartSpace e :=
    (0 : HChartSpace e →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ _)
  let U := I ⁻¹' (T ∩ C.point ⁻¹' W)
  have op : IsOpen U := (((C.smooth 1).continuousOn.mono sub).isOpen_inter_preimage ot ow).preimage
    I.continuous
  have mi : MapsTo I U C.V := fun _ h => sub h.1
  have zero (u) (hu : u ∈ U) : C.point (I u) ∈ s.zeros :=
    (C.zeros_iff (mi hu)).mpr rfl
  refine ⟨U,W,(C.P.g ∘ C.q) ∘ I,Prod.snd ∘ r,
    ⟨op,C.lift.comp I.differentiable.differentiableOn mi,
      fun u hu => ⟨(C.P.hg.2.2 _ (C.maps (mi hu))).1,zero u hu⟩⟩,
    ow,hw,?_,(continuous_snd.comp_continuousOn cr).mono inter_subset_right,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨zero u hu,hu.2⟩
    · rintro y ⟨hz,hy⟩
      have h := right y ⟨hz.1,hy⟩
      have ht := mr hy
      have eq : I (r y).2 = r y := Prod.ext
        ((C.zeros_iff (sub ht)).mp (h.symm ▸ hz)).symm rfl
      have he : C.point (I (r y).2) = y := by rw [eq,h]
      exact ⟨(r y).2,⟨eq.symm ▸ ht,show C.point (I (r y).2) ∈ W by rwa [he]⟩,he⟩
  · intro u hu
    exact congrArg Prod.snd (left _ hu.1)
  · intro u hu
    have dP := ((C.smooth 1).contDiffAt (C.openV.mem_nhds (mi hu))).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (C.point ∘ I) u)
    rw [(dP.hasFDerivAt.comp u (I.hasFDerivAt.restrictScalars ℝ)).fderiv]
    exact (C.imm (mi hu)).comp (fun _ _ h => congrArg Prod.snd h)

theorem transverse_smooth (hs : SmoothProj n (e+1) Y) (tr : Transverse s)
    (alg : ProjAlg n s.zeros) (conn : IsConnected s.zeros) :
    SmoothProj n e s.zeros := ⟨alg,conn,transverse_charts hs tr⟩


end OMA.HodgeLelong
