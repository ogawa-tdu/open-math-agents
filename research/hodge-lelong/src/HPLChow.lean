import HPLVertex
import HPLConeTaylor
import HPLPolynomial

/-! From equations at a single point of the cone to actual homogeneous
polynomial equations in the coordinates of the official statement. -/
noncomputable section
namespace OMA.HodgeLelong
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgeKodaira OMA.HodgePD
open OMA.HodgeFiniteness OMA.HodgeRank OMA.HodgeBlocks OMA.HodgeFourReduction OMA.HodgeFourCycles
open OMA.HodgeCut OMA.FS OMA.FS.Projector OMA.HodgeWeak OMA.HodgeStrict OMA.HodgeLocal
open OMA.PeriodReduction
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HolLine Y d} {a b : Co n 2}

theorem AnalyticCone.projective (h : AnalyticCone Y)
    (valid : ∀ x ∈ Y, ∃ z : HomVec n, z ≠ 0 ∧ projPt z = x) : ProjAlg n Y := by
  obtain ⟨m,f,hf,germ⟩ := h
  choose p hp using (show ∀ i, ∃ p, HasFPowerSeriesAt (f i) p 0 from hf)
  choose P deg val using fun i k => homogeneous_multilinear (n := n) (k := k) (p i k)
  let S : Set (MvPolynomial (Fin (n+1)) ℂ) := Set.range (fun ik : Fin m × ℕ => P ik.1 ik.2)
  have criterion (z : HomVec n) (hz : z ≠ 0) :
      projPt z ∈ Y ↔ ∀ Q ∈ S, MvPolynomial.eval z Q = 0 := by
    rw [ray_test germ hz]
    constructor
    · rintro h _ ⟨⟨i,k⟩,rfl⟩
      exact (val i k z).trans ((on_ray (hp i) z).mp (h i) k)
    · intro h i
      exact (on_ray (hp i) z).mpr fun k =>
        (val i k z).symm.trans (h _ ⟨(i,k),rfl⟩)
  refine ⟨S,?_,fun x => ⟨?_,?_⟩⟩
  · rintro _ ⟨⟨i,k⟩,rfl⟩
    exact ⟨k,deg i k⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := valid x hx
    exact ⟨z,hz,rfl,(criterion z hz).mp hx⟩
  · rintro ⟨z,hz,rfl,he⟩
    exact (criterion z hz).mpr he

theorem ConeExtension.chow (h : ConeExtension Y) : SurfaceChow Y :=
  fun Z hz hc hn ch => (h Z hz hc hn ch).projective (chart_points ch)

theorem divisor11_of_cone (hs : SmoothProj n 3 Y) (ext : ConeExtension Y) :
    Divisor11 hs := divisor11_of_surface_chow hs ext.chow

theorem middle_of_cone (hs : SmoothProj n 4 Y) (ext : ConeExtension Y) :
    AtDegree Y 4 2 ↔ Primitive22 hs := middle_of_surface_chow hs ext.chow


end OMA.HodgeLelong
