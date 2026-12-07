import HodgeFermatPhamSecondSwap

/-! The swap in the second Yang–Yu plane chart interchanges the two
coordinates of the middle pair in the standard chart. -/
namespace OMA.FermatFourfold.Pham.SecondSwap
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles PlaneTransport
noncomputable section

def normalPair : PlaneData where
  order := Equiv.swap 2 3
  phase _ := 1
  cube_one _ := one_pow _

theorem normalPair_carrier : normalPair.carrier = StandardPlane.standard.carrier := by
  have eqRange : normalPair.embedding.toLinearMap.range = StandardPlane.standard.embedding.toLinearMap.range := by
    ext v
    rw [PlaneData.mem_range_iff, PlaneData.mem_range_iff]
    constructor <;> intro h r <;> fin_cases r
    all_goals try first | exact h 0 | exact h 2
    · change 1 * v 2 + v 3 = 0
      simpa only [one_mul,add_comm (v 3) (v 2)] using (show 1 * v 3 + v 2 = 0 from h 1)
    · change 1 * v 3 + v 2 = 0
      simpa only [one_mul,add_comm (v 2) (v 3)] using (show 1 * v 2 + v 3 = 0 from h 1)
  exact congrArg projectivized eqRange

private theorem normalized_vector (v : StandardPlane.Vec) :
    normalizeVector (yangYuPlane 1) (fun j => v (σ j)) =
      normalizeVector normalPair (normalizeVector (yangYuPlane 1) v) := by
  funext j
  fin_cases j <;> exact (one_mul _).symm

private theorem normalize_nonzero (Q : PlaneData) {v : StandardPlane.Vec} (hv : v ≠ 0) :
    normalizeVector Q v ≠ 0 := by
  intro h
  have nonzero (i : Fin 3) : Q.phase i ≠ 0 := by
    intro e
    simpa [e] using Q.cube_one i
  apply hv
  funext j
  obtain ⟨k,rfl⟩ := Q.order.surjective j
  have e := congrFun h k
  fin_cases k
  · exact (mul_eq_zero.mp e).resolve_left (nonzero 0)
  · exact (mul_eq_zero.mp e).resolve_left one_ne_zero
  · exact (mul_eq_zero.mp e).resolve_left (nonzero 1)
  · exact (mul_eq_zero.mp e).resolve_left one_ne_zero
  · exact (mul_eq_zero.mp e).resolve_left (nonzero 2)
  · exact (mul_eq_zero.mp e).resolve_left one_ne_zero

theorem normalize_swap :
    (normalizeCubic (yangYuPlane 1)).comp onCubic =
      (normalizeCubic normalPair).comp (normalizeCubic (yangYuPlane 1)) := by
  ext x : 1
  apply Subtype.ext
  obtain ⟨v,hv,he,_⟩ := x.property
  have hs : (fun j => v (σ j)) ≠ 0 := by
    intro h
    apply hv
    funext j
    simpa [σ] using congrFun h (σ j)
  have hn := normalize_nonzero (yangYuPlane 1) hv
  exact (normalize_rep (yangYuPlane 1) (onCubic x) hs (onCubic_rep x he).symm).trans
    ((congrArg projPt (normalized_vector v)).trans (normalize_rep normalPair
      (normalizeCubic (yangYuPlane 1) x) hn (normalize_rep (yangYuPlane 1) x hv he).symm).symm)

end
end OMA.FermatFourfold.Pham.SecondSwap
