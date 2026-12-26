import HPLStandardEdge
import HPLStandardLog

/-! Logarithmic descent of the actual standard bundle computes the
official hyperplane cochain, with its fixed sign and period normalization. -/

noncomputable section
namespace OMA.HodgeKodaira
open OMA.S_wp_hodge_conjecture OMA.HodgeLefschetz OMA.HodgePD OMA.HodgeCut OMA.HodgeFourCycles OMA.HodgeBlocks
open Set Filter
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)}
namespace StandardLog

open OMA.Chern (periodCoefficient)

theorem point {a b c : ℂ} {m : ℤ} (h : a - b + c = (↑(-m) : ℂ)) :
    -(periodCoefficient (a * OMA.Chern.period) : ℂ) - -(periodCoefficient (b * OMA.Chern.period) : ℂ) +
      -(periodCoefficient (c * OMA.Chern.period) : ℂ) = (m : ℂ) := by
  have he := congrArg periodCoefficient (congrArg (fun z => z * OMA.Chern.period) h)
  change periodCoefficient ((a - b + c) * OMA.Chern.period) = periodCoefficient ((↑(-m) : ℂ) * OMA.Chern.period) at he
  rw [add_mul,sub_mul,map_add,map_sub,← zsmul_eq_mul,map_zsmul,
    OMA.Chern.periodCoefficient_period,zsmul_eq_mul,mul_one] at he
  have e := congrArg (fun r : ℚ => (r : ℂ)) he
  push_cast at e
  linear_combination -e

theorem model (hs : SmoothProj n d Y) {ι : Type} (p : ι → Fin (n+1))
    {U : ι → Set (HSpace n)} {g : ι → ι → HSpace n → ℂ} {c : ι → ι → ι → ℤ}
    (h : LogData Y d U g (fun i j k _ => -c i j k)) (sub : ∀ i, U i ⊆ chartOpen (p i))
    (he : ∀ i j x, x ∈ Y → x ∈ U i → x ∈ U j → expZ (g i j x) = ratio (p i) (p j) x) :
    ModelOn Y U (hyperplane n) c := by
  refine ⟨fun i => potential (p i),fun i j => potential₀ (g i j),?_,?_,?_,⟨?_⟩⟩
  · intro i s hi
    exact face hs.1 (p i) s fun t => ⟨(hi t).1,sub i (hi t).2⟩
  · intro i j s hij
    have G : ContinuousOn (g i j) (Y ∩ (U i ∩ U j)) :=
      fun _ hx => (HolOn.continuousWithinAt (h.hol i j) hs hx.1 hx.2).mono inter_subset_left
    exact edge hs.1 (p i) (p j) s (fun t => ⟨(hij t).1.1,sub i (hij t).1.2⟩)
      (g i j) (G.comp_continuous s.continuous (fun t => ⟨(hij t).1.1,(hij t).1.2,(hij t).2.2⟩))
      (fun t => he i j _ (hij t).1.1 (hij t).1.2 (hij t).2.2)
  · intro i j k s hijk
    have h₀ := hijk (_root_.stdSimplex.vertex 0)
    exact point (h.delta i j k (pointOf s) h₀.1.1.1 h₀.1.1.2 h₀.1.2.2 h₀.2.2)
  · intro i j k l x hi hj hk hl
    have hd := h.delta
    simp only [Int.cast_neg] at hd
    linear_combination hd j k l x hi.1 hj.2 hk.2 hl.2 - hd i k l x hi.1 hi.2 hk.2 hl.2 +
      hd i j l x hi.1 hi.2 hj.2 hl.2 - hd i j k x hi.1 hi.2 hj.2 hk.2

end StandardLog

/-- The Čech atlas on a refinement of the standard charts realizes the
hyperplane cocycle on singular simplices, with exp(2πi gᵢⱼ) = zⱼ/zᵢ. -/
theorem standard_atlas (hs : SmoothProj n d Y) :
    ∃ (H : AtlasModel Y d (hyperplane n)) (π : H.ι → Fin (n+1)),
      (∀ i, H.U i ⊆ chartOpen (π i)) ∧ ∀ i j x, x ∈ Y → x ∈ H.U i → x ∈ H.U j →
        expZ (H.g i j x) = ratio (π i) (π j) x := by
  obtain ⟨p,U,g,c,h,sub,he⟩ := StandardLog.logs hs
  exact ⟨⟨Y,U,c,g,h,StandardLog.model hs p h sub he⟩,p,sub,he⟩

end OMA.HodgeKodaira
