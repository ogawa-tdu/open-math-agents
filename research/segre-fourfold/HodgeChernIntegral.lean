import HodgeChernGauge

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

variable {n : ℕ} {X : Set (HSpace n)}

private noncomputable def coordinateIndex (S : Set (Fin (n+1))) : Fin (n+1) := by
  classical
  exact if h : S.Nonempty then h.choose else 0

/-- The selected coordinate depends only on the support of the homogeneous vector.
It is used only at vertices and need not vary continuously. -/
private noncomputable def coordinate (v : Fin (n+1) → ℂ) : ℂ :=
  v (coordinateIndex (Function.support v))

private theorem coordinate_ne (v : Fin (n+1) → ℂ) (hv : v ≠ 0) : coordinate v ≠ 0 := by
  have h : (Function.support v).Nonempty := by
    by_contra! he
    apply hv
    funext i
    by_contra hi
    exact Set.notMem_empty i (he ▸ (show i ∈ Function.support v from hi))
  exact (show coordinateIndex (Function.support v) ∈ Function.support v by
    simpa [coordinateIndex,h] using h.choose_spec)

private theorem coordinate_smul (a : ℂ) (ha : a ≠ 0) (v : Fin (n+1) → ℂ) :
    coordinate (a • v) = a * coordinate v := by
  have h : Function.support (a • v) = Function.support v := by
    ext i
    change a * v i ≠ 0 ↔ v i ≠ 0
    simp [ha]
  simp only [coordinate,h,Pi.smul_apply,smul_eq_mul]

noncomputable def endpointLog {s : Simplex 1 (HSpace n)} (u : SimplexFrame s) : ℂ :=
  Complex.log (coordinate (u.vec (_root_.stdSimplex.vertex 1))) -
  Complex.log (coordinate (u.vec (_root_.stdSimplex.vertex 0)))

theorem exp_logIncrement (f : Simplex 1 ℂ) (hf : ∀ t, f t ≠ 0) :
    Complex.exp (logIncrement f) = f (_root_.stdSimplex.vertex 1) / f (_root_.stdSimplex.vertex 0) := by
  obtain ⟨g,hg⟩ := exists_simplex_log f hf
  rw [logIncrement_of_log f g hg,Complex.exp_sub,hg,hg]

private theorem exp_endpointLog {s : Simplex 1 (HSpace n)} (u : SimplexFrame s) :
    Complex.exp (endpointLog u) = coordinate (u.vec (_root_.stdSimplex.vertex 1)) /
      coordinate (u.vec (_root_.stdSimplex.vertex 0)) := by
  rw [endpointLog,Complex.exp_sub,Complex.exp_log (coordinate_ne _ (u.nonzero _)),
    Complex.exp_log (coordinate_ne _ (u.nonzero _))]

private theorem edge_integer {s : Simplex 1 (HSpace n)} (u v : SimplexFrame s) :
    ∃ m : ℤ, logIncrement (frameRatio u v) + endpointLog v - endpointLog u = (m:ℂ) * period := by
  apply Complex.exp_eq_one_iff.mp
  have h (t) : coordinate (u.vec t) = frameRatio u v t * coordinate (v.vec t) :=
    (congrArg coordinate (frameRatio_smul u v t)).trans
      (coordinate_smul _ (frameRatio_ne u v t) _)
  rw [Complex.exp_sub,Complex.exp_add,exp_logIncrement _ (frameRatio_ne u v),
    exp_endpointLog,exp_endpointLog,h,h]
  field_simp [frameRatio_ne,coordinate_ne _ (v.nonzero _)]

private theorem endpointLog_triangle {s : Simplex 2 (HSpace n)} (u : SimplexFrame s) :
    endpointLog (u.pull (0 : Fin 3).succAbove) - endpointLog (u.pull (1 : Fin 3).succAbove) +
    endpointLog (u.pull (2 : Fin 3).succAbove) = 0 := by
  let a (j : Fin 3) := Complex.log (coordinate (u.vec (_root_.stdSimplex.vertex j)))
  have e (i : Fin 3) : endpointLog (u.pull i.succAbove) =
      a (i.succAbove 1) - a (i.succAbove 0) := by
    change Complex.log (coordinate (u.vec (_root_.stdSimplex.map i.succAbove _))) -
      Complex.log (coordinate (u.vec (_root_.stdSimplex.map i.succAbove _))) = _
    simp only [_root_.stdSimplex.map_vertex,a]
  rw [e,e,e]
  change (a 2 - a 1) - (a 2 - a 0) + (a 1 - a 0) = 0
  ring

/-- Edge endpoint gauges make the triangle obstruction an integer exponential period. -/
theorem triangleValue_integral {s : Simplex 2 (HSpace n)} (u : SimplexFrame s)
    (e : ∀ i : Fin 3, SimplexFrame (simplexFace s i)) :
    ∃ m : ℤ, triangleValue u e + (endpointLog (e 0) - endpointLog (e 1) +
      endpointLog (e 2)) = (m : ℂ) * period := by
  obtain ⟨a,ha⟩ := edge_integer (u.pull (0 : Fin 3).succAbove) (e 0)
  obtain ⟨b,hb⟩ := edge_integer (u.pull (1 : Fin 3).succAbove) (e 1)
  obtain ⟨c,hc⟩ := edge_integer (u.pull (2 : Fin 3).succAbove) (e 2)
  refine ⟨a-b+c,?_⟩
  simp only [Int.cast_add,Int.cast_sub,triangleValue]
  have combine {x y z p q r l m n A B C : ℂ} (h0 : x+p-l = A*period)
      (h1 : y+q-m = B*period) (h2 : z+r-n = C*period) (h3 : l-m+n=0) :
      (x-y+z) + (p-q+r) = (A-B+C)*period := by
    linear_combination h0 - h1 + h2 + h3
  exact combine ha hb hc (endpointLog_triangle u)

noncomputable def endpointOne (F : FrameSystem X) (s : Simplex 1 (HSpace n)) : ℚ := by
  classical
  exact if hs : Supported X s then periodCoefficient (endpointLog (F s hs)) else 0

noncomputable def integralCochain (F : FrameSystem X) (s : Simplex 2 (HSpace n)) : ℤ := by
  classical
  exact if hs : Supported X s then
    (triangleValue_integral (F s hs) (fun i => F _ (face_supported hs i))).choose else 0

/-- Every rational-linear retraction taking the positive period to one gives the
same integer after correcting the three endpoint phases. -/
theorem integralCochain_eval (L : ℂ →ₗ[ℚ] ℚ) (hL : L period = 1) (F : FrameSystem X)
    {s : Simplex 2 (HSpace n)} (hs : Supported X s) :
    let e (i : Fin 3) := F _ (face_supported hs i)
    L (triangleValue (F s hs) e) + (L (endpointLog (e 0)) - L (endpointLog (e 1)) +
      L (endpointLog (e 2))) = (integralCochain F s : ℚ) := by
  let e (i : Fin 3) := F _ (face_supported hs i)
  let h := triangleValue_integral (F s hs) e
  let m := h.choose
  have right : L ((m:ℂ) * period) = (m : ℚ) := by
    calc L ((m:ℂ) * period) = L (m • period) := by rw [zsmul_eq_mul]
         _ = m • L period := map_zsmul _ _ _
         _ = _ := by simp [hL,zsmul_eq_mul]
  have hm := congrArg L h.choose_spec
  rw [map_add,map_add,map_sub,right] at hm
  simpa only [integralCochain,dif_pos hs] using hm

/-- The same endpoint correction works on all supported singular triangles. -/
theorem chernCochain_integral (F : FrameSystem X) {s : Simplex 2 (HSpace n)} (hs : Supported X s) :
    chernCochain F s + coboundaryOne (endpointOne F) s = (integralCochain F s : ℚ) := by
  let e (i : Fin 3) := F _ (face_supported hs i)
  have h (i : Fin 3) : endpointOne F (simplexFace s i) = periodCoefficient (endpointLog (e i)) := by
    rw [endpointOne,dif_pos (face_supported hs i)]
  rw [chernCochain_eq F hs (F s hs),coboundaryOne,h,h,h]
  exact integralCochain_eval periodCoefficient periodCoefficient_period F hs

private theorem coboundary_closed (f : Simplex 1 (HSpace n) → ℚ) :
    IsTwoCocycleOn X (coboundaryOne f) := by
  intro s _
  let a (i : Fin 4) (j : Fin 3) := f (simplexFace (simplexFace s i) j)
  have swap (i : Fin 4) (j : Fin 3) : a (i.succAbove j) (j.predAbove i) = a i j :=
    congrArg f (doubleFace_swap s i j)
  have e01 : a 1 0 = a 0 0 := swap 0 0
  have e02 : a 2 0 = a 0 1 := swap 0 1
  have e03 : a 3 0 = a 0 2 := swap 0 2
  have e12 : a 2 1 = a 1 1 := swap 1 1
  have e13 : a 3 1 = a 1 2 := swap 1 2
  have e23 : a 3 2 = a 2 2 := swap 2 2
  change ∑ i : Fin 4, (-1:ℚ)^i.val * (a i 0 - a i 1 + a i 2) = 0
  rw [Fin.sum_univ_four]
  norm_num
  rw [e01,e02,e03,e12,e13,e23]
  ring

theorem integralCochain_closed (F : FrameSystem X) (s : Simplex 3 (HSpace n)) (hs : Supported X s) :
    ∑ i : Fin 4, (-1:ℤ)^i.val * integralCochain F (simplexFace s i) = 0 := by
  have h (i : Fin 4) := (chernCochain_integral F (face_supported hs i)).symm
  have q : ∑ i : Fin 4, (-1:ℚ)^i.val * (integralCochain F (simplexFace s i) : ℚ) = 0 := by
    simp_rw [h,mul_add,Finset.sum_add_distrib]
    rw [chernCochain_closed F s hs,coboundary_closed (endpointOne F) s hs,add_zero]
  exact_mod_cast q

end OMA.Chern
