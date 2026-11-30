import HodgeChernLog

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

variable {n k : ℕ} {X : Set (HSpace n)}

abbrev Supported (X : Set (HSpace n)) (s : Simplex k (HSpace n)) := ∀ t, s t ∈ X

abbrev FrameSystem (X : Set (HSpace n)) :=
  ∀ {d : ℕ} (s : Simplex d (HSpace n)), Supported X s → SimplexFrame s

theorem face_supported {s : Simplex (k+1) (HSpace n)} (hs : Supported X s)
    (i : Fin (k+2)) : Supported X (simplexFace s i) := fun _ => hs _

theorem logIncrement_ratio_trans {s : Simplex 1 (HSpace n)} (u v w : SimplexFrame s) :
    logIncrement (frameRatio u w) = logIncrement (frameRatio u v) +
    logIncrement (frameRatio v w) := by
  have he : frameRatio u w = frameRatio u v * frameRatio v w :=
    ContinuousMap.ext (frameRatio_trans u v w)
  rw [he,logIncrement_mul _ _ (frameRatio_ne u v) (frameRatio_ne v w)]

noncomputable def triangleValue {s : Simplex 2 (HSpace n)} (u : SimplexFrame s)
    (edge : ∀ i : Fin 3, SimplexFrame (simplexFace s i)) : ℂ :=
  logIncrement (frameRatio (u.pull (0 : Fin 3).succAbove) (edge 0)) -
  logIncrement (frameRatio (u.pull (1 : Fin 3).succAbove) (edge 1)) +
  logIncrement (frameRatio (u.pull (2 : Fin 3).succAbove) (edge 2))

theorem triangleValue_frame {s : Simplex 2 (HSpace n)} (u v : SimplexFrame s)
    (edge : ∀ i : Fin 3, SimplexFrame (simplexFace s i)) :
    triangleValue u edge = triangleValue v edge := by
  have e (i : Fin 3) := logIncrement_ratio_trans (u.pull i.succAbove)
    (v.pull i.succAbove) (edge i)
  have h := logIncrement_triangle (frameRatio u v) (frameRatio_ne u v)
  unfold triangleValue
  rw [e 0,e 1,e 2]
  change logIncrement (simplexFace (frameRatio u v) 0) + _ -
    (logIncrement (simplexFace (frameRatio u v) 1) + _) +
    (logIncrement (simplexFace (frameRatio u v) 2) + _) = _
  abel_nf at h ⊢
  linear_combination h

theorem triangleValue_change_edges {s : Simplex 2 (HSpace n)} (u : SimplexFrame s)
    (edge newEdge : ∀ i : Fin 3, SimplexFrame (simplexFace s i)) :
    triangleValue u newEdge = triangleValue u edge +
    (logIncrement (frameRatio (edge 0) (newEdge 0)) -
      logIncrement (frameRatio (edge 1) (newEdge 1)) +
      logIncrement (frameRatio (edge 2) (newEdge 2))) := by
  have e (i : Fin 3) := logIncrement_ratio_trans (u.pull i.succAbove) (edge i) (newEdge i)
  unfold triangleValue
  rw [e 0,e 1,e 2]
  have arithmetic (a b c d e f : ℂ) :
      (a+d) - (b+e) + (c+f) = (a-b+c) + (d-e+f) := by ring
  exact arithmetic _ _ _ _ _ _

/-- The rational hyperplane cochain associated to homogeneous lifts of supported simplices.
The continuous logarithms may be chosen independently on every edge. -/
noncomputable def chernCochain (F : FrameSystem X) (s : Simplex 2 (HSpace n)) : ℚ := by
  classical
  exact if hs : Supported X s then periodCoefficient
    (triangleValue (F s hs) (fun i => F _ (face_supported hs i))) else 0

theorem chernCochain_eq (F : FrameSystem X) {s : Simplex 2 (HSpace n)}
    (hs : Supported X s) (u : SimplexFrame s) : chernCochain F s =
    periodCoefficient (triangleValue u (fun i => F _ (face_supported hs i))) := by
  rw [chernCochain,dif_pos hs,triangleValue_frame (F s hs) u]

noncomputable def edgeValue (F : FrameSystem X) {s : Simplex 1 (HSpace n)}
    (hs : Supported X s) (u : SimplexFrame s) : ℂ := logIncrement (frameRatio u (F s hs))

theorem edgeValue_congr (F : FrameSystem X) {s s' : Simplex 1 (HSpace n)}
    (hs : Supported X s) (hs' : Supported X s') (u : SimplexFrame s) (u' : SimplexFrame s')
    (he : s = s') (hv : u.vec = u'.vec) : edgeValue F hs u = edgeValue F hs' u' := by
  subst s'
  have eu : u = u' := by cases u; cases u'; congr
  rw [eu]

theorem chernCochain_closed (F : FrameSystem X) : IsTwoCocycleOn X (chernCochain F) := by
  intro s hs
  let T := F s hs
  let a (i : Fin 4) (j : Fin 3) := edgeValue F
    (face_supported (face_supported hs i) j) ((T.pull i.succAbove).pull j.succAbove)
  have face (i : Fin 4) : chernCochain F (simplexFace s i) =
      periodCoefficient (a i 0 - a i 1 + a i 2) :=
    chernCochain_eq F (face_supported hs i) (T.pull i.succAbove)
  have swap (i : Fin 4) (j : Fin 3) : a (i.succAbove j) (j.predAbove i) = a i j := by
    apply edgeValue_congr
    · exact doubleFace_swap s i j
    · exact doubleFace_swap T.vec i j
  have e01 : a 1 0 = a 0 0 := swap 0 0
  have e02 : a 2 0 = a 0 1 := swap 0 1
  have e03 : a 3 0 = a 0 2 := swap 0 2
  have e12 : a 2 1 = a 1 1 := swap 1 1
  have e13 : a 3 1 = a 1 2 := swap 1 2
  have e23 : a 3 2 = a 2 2 := swap 2 2
  simp only [face,Fin.sum_univ_four,map_add,map_sub]
  norm_num
  rw [e01,e02,e03,e12,e13,e23]
  ring

end OMA.Chern
