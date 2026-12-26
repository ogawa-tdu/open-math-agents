import HPLNormalLocal

/-! Straighten the equation of a transverse divisor in an immersed patch
of the actual projective variety. The first coordinate is the local
section itself, so no unit or multiplicity factor intervenes. -/

noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeKodaira
open Set Filter
open scoped Topology
variable {e : ℕ}

variable {n : ℕ} {Y : Set (HSpace n)} {L : HolLine Y (e+1)}

structure NormalCoordinates (s : Section L) (x : HSpace n) where
  P : Patch L
  V : Set (ℂ × HChartSpace e)
  q : ℂ × HChartSpace e → HChartSpace (e+1)
  openV : IsOpen V
  zero : 0 ∈ V
  maps : MapsTo q V P.U
  diff : DifferentiableOn ℂ q V
  inj : ∀ t ∈ V, Function.Injective (fderiv ℂ q t)
  center : projPt (P.g (q 0)) = x
  eqn : ∀ t ∈ V, s.val P.i (projPt (P.g (q t))) = t.1
  F : HChartSpace (e+1) → ℂ × HChartSpace e
  forward : DifferentiableOn ℂ F P.U
  left : ∀ t ∈ V, F (q t) = t

variable {s : Section L} {x : HSpace n}

theorem normal_coordinates (hx : x ∈ s.zeros) (tr : TransverseAt s x) :
    Nonempty (NormalCoordinates s x) := by
  obtain ⟨P,u,hu,rfl,hn⟩ := tr
  let f := fun t => s.val P.i (projPt (P.g t))
  have hd : DifferentiableOn ℂ f P.U :=
    fun t ht => (s.hol P.i P.hg t ht (P.im t ht).1).differentiableWithinAt
  have hz : f u = 0 :=
    (s.zeros_iff (P.hg.2.2 u hu).2 (P.im u hu).1).mp hx
  obtain ⟨F,hF,h₀,hDF,hfst⟩ := LocalParameter.complete P.hg.1 hu hd hz hn
  obtain ⟨V,q,hV,hv,hq₀,hq,dq,he⟩ := LocalParameter.inverse P.hg.1 hu hF h₀ hDF
  exact ⟨⟨P,V,q,hV,hv,hq,dq,LocalParameter.derivative P.hg.1 hV hF hq dq he,
    by rw [hq₀],fun t ht => (hfst _).symm.trans (congrArg Prod.fst (he t ht)),F,hF,he⟩⟩

namespace NormalCoordinates

variable (C : NormalCoordinates s x)

def point (t : ℂ × HChartSpace e) : HSpace n := projPt (C.P.g (C.q t))

theorem mem {t} (ht : t ∈ C.V) : C.point t ∈ Y := (C.P.hg.2.2 _ (C.maps ht)).2

theorem frame {t} (ht : t ∈ C.V) : C.point t ∈ L.U C.P.i := (C.P.im _ (C.maps ht)).1

theorem zeros_iff {t} (ht : t ∈ C.V) : C.point t ∈ s.zeros ↔ t.1 = 0 :=
  (s.zeros_iff (C.mem ht) (C.frame ht)).trans (by rw [point,C.eqn _ ht])

theorem injOn : InjOn C.q C.V := by
  intro t ht u hu h
  exact (C.left _ ht).symm.trans ((congrArg C.F h).trans (C.left _ hu))

theorem lift : DifferentiableOn ℂ (C.P.g ∘ C.q) C.V := C.P.hg.2.1.comp C.diff C.maps

open OMA.HodgeFiniteness

theorem smooth (k : ℕ) : ContDiffOn ℝ k C.point C.V :=
  (chart_smooth C.P.hg k).comp (holomorphic_smooth C.openV C.diff k) C.maps

theorem imm {t} (ht : t ∈ C.V) : Function.Injective (fderiv ℝ C.point t) := by
  have hq := (C.diff.differentiableAt (C.openV.mem_nhds ht)).hasFDerivAt.restrictScalars ℝ
  have hp := ((chart_smooth C.P.hg 1).contDiffAt
    (C.P.hg.1.mem_nhds (C.maps ht))).differentiableAt (by norm_num)
  change Function.Injective (fderiv ℝ ((fun u => projPt (C.P.g u)) ∘ C.q) t)
  rw [(hp.hasFDerivAt.comp t hq).fderiv]
  exact (C.P.imm _ (C.maps ht)).comp (C.inj t ht)

end NormalCoordinates
end OMA.HodgeLelong
