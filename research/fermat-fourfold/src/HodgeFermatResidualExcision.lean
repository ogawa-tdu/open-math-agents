import HodgeFermatStandardPlaneProjection
import HodgeFermatPlaneThom

/-! The omitted algebraic locus and the relative homology maps for its removal. -/

namespace OMA.FermatFourfold.StandardPlane

open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.ProjectorCells
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Hatcher.Relative

noncomputable section

def residualPlane (c : ℂ) (hc : c^3 = 1) : PlaneData where
  order := Equiv.refl _
  phase := ![c,1,1]
  cube_one := by intro i; fin_cases i <;> simp [hc]

private theorem residualPlane_range (c : ℂ) (hc : c^3 = 1) (w : Vec) :
    w ∈ (residualPlane c hc).embedding.toLinearMap.range ↔
      c*w 0+w 1 = 0 ∧ w 2+w 3 = 0 ∧ w 4+w 5 = 0 := by
  rw [PlaneData.mem_range_iff]
  constructor
  · intro h; exact ⟨h 0, by simpa [residualPlane,firstSlot,secondSlot] using h 1,
      by simpa [residualPlane,firstSlot,secondSlot] using h 2⟩
  · rintro ⟨h,h',h''⟩ i
    fin_cases i
    · exact h
    · simpa [residualPlane,firstSlot,secondSlot] using h'
    · simpa [residualPlane,firstSlot,secondSlot] using h''

private theorem square_cube : (cubicRoot^2)^3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul,primitive_cubicRoot.pow_eq_one,one_pow]

private theorem factor_quadratic (a b : ℂ) :
    a^2-a*b+b^2 = (cubicRoot*a+b)*(cubicRoot^2*a+b) := by
  linear_combination -a^2 * (primitive_cubicRoot.pow_eq_one) - a*b*cubicRoot_character

theorem residual_eq_union : residual = (residualPlane cubicRoot primitive_cubicRoot.pow_eq_one).carrier ∪
    (residualPlane (cubicRoot^2) square_cube).carrier := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl,hn,hq⟩
    have h₂ : w 2+w 3 = 0 := congrFun hn 0
    have h₄ : w 4+w 5 = 0 := congrFun hn 1
    rw [factor_quadratic, mul_eq_zero] at hq
    rcases hq with h | h
    · exact Or.inl ⟨w,(residualPlane_range _ _ w).mpr ⟨h,h₂,h₄⟩,hw,rfl⟩
    · exact Or.inr ⟨w,(residualPlane_range _ _ w).mpr ⟨h,h₂,h₄⟩,hw,rfl⟩
  · rintro (⟨w,h,hw,rfl⟩ | ⟨w,h,hw,rfl⟩) <;>
      obtain ⟨h₀,h₂,h₄⟩ := (residualPlane_range _ _ w).mp h <;>
      exact ⟨w,hw,rfl,by funext i; fin_cases i <;> assumption,by rw [factor_quadratic,h₀]; simp⟩

theorem planeCarrier_closed (P : PlaneData) : IsClosed P.carrier := by
  letI : CompactSpace projectorPlane := (characteristic_surjective 2).compactSpace (characteristic_continuous 2)
  exact (isCompact_iff_compactSpace.mpr P.projectiveHomeomorph.compactSpace).isClosed

theorem residual_closed : IsClosed residual := by
  rw [residual_eq_union]
  exact (planeCarrier_closed _).union (planeCarrier_closed _)

theorem residual_meets_standard : standard.carrier ∩ residual = StandardPlaneNormal.removedLine := by
  ext x
  constructor
  · rintro ⟨hs,⟨w,hw,rfl,hn,hq⟩⟩
    obtain ⟨h₀,h₂,h₄⟩ := (standard_range w).mp ((projPt_mem_projectivized_iff hw).mp hs)
    have hb : w 1 = -(w 0) := by linear_combination h₀
    rw [hb] at hq
    have h₃ : (3 : ℂ)*w 0^2 = 0 := by linear_combination hq
    have ha := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))
    exact (StandardPlaneNormal.mem_removedLine_iff hw).mpr ⟨ha,by simp [hb,ha],h₂,h₄⟩
  · rintro hx
    obtain ⟨w,hL,hw,rfl⟩ := hx
    have hmem : projPt w ∈ StandardPlaneNormal.removedLine := ⟨w,hL,hw,rfl⟩
    obtain ⟨ha,hb,h₂,h₄⟩ := (StandardPlaneNormal.mem_removedLine_iff hw).mp hmem
    exact ⟨⟨w,(standard_range _).mpr ⟨by simp [ha,hb],h₂,h₄⟩,hw,rfl⟩,
      ⟨w,hw,rfl,by funext i; fin_cases i <;> assumption,by simp [ha,hb]⟩⟩

end
end OMA.FermatFourfold.StandardPlane
