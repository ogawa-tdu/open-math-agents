import HodgeChernPlane
import HodgePullOnCarrier

namespace OMA.HodgeLineBundle
open OMA.Chern OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry OMA.SegreTransport

private noncomputable abbrev leftTrace {k : ℕ} (s : Simplex k (HSpace 8)) : Simplex k (HSpace 2) :=
  (⟨partialTraceLeft,continuous_partialTraceLeft⟩ : C(HSpace 8,HSpace 2)).comp s

private noncomputable abbrev rightTrace {k : ℕ} (s : Simplex k (HSpace 8)) : Simplex k (HSpace 2) :=
  (⟨partialTraceRight,continuous_partialTraceRight⟩ : C(HSpace 8,HSpace 2)).comp s

variable {k d : ℕ} {s : Simplex k (HSpace 8)}

private theorem segreVector_smul (a b : ℂ) (u v : Fin 3 → ℂ) :
    segreVector (a • u) (b • v) = (a*b) • segreVector u v := by
  funext i
  simp only [segreVector,Pi.smul_apply,smul_eq_mul]
  ring

private noncomputable def tensorFrame (hs : Supported segreFourfold s)
    (u : SimplexFrame (leftTrace s)) (v : SimplexFrame (rightTrace s)) : SimplexFrame s where
  vec := ⟨fun t => segreVector (u.vec t) (v.vec t), by
    apply continuous_pi
    intro i
    exact ((continuous_apply _).comp u.vec.continuous).mul ((continuous_apply _).comp v.vec.continuous)⟩
  nonzero t := segreVector_ne_zero (u.nonzero t) (v.nonzero t)
  projects t := by
    change projPt (segreVector (u.vec t) (v.vec t)) = s t
    rw [projPt_segreVector,u.projects t,v.projects t]
    exact (segre_partialTraces (hs t)).2.2

private theorem tensorFrame_ratio (hs : Supported segreFourfold s)
    (u u' : SimplexFrame (leftTrace s)) (v v' : SimplexFrame (rightTrace s)) :
    frameRatio (tensorFrame hs u v) (tensorFrame hs u' v') = frameRatio u u' * frameRatio v v' := by
  ext t
  apply frameRatio_of_smul
  change segreVector (u.vec t) (v.vec t) =
    (frameRatio u u' t * frameRatio v v' t) • segreVector (u'.vec t) (v'.vec t)
  rw [← segreVector_smul]
  exact congrArg₂ segreVector (frameRatio_smul u u' t) (frameRatio_smul v v' t)

private theorem leftTrace_supported (hs : Supported segreFourfold s) : Supported projectorPlane (leftTrace s) :=
  fun t => (segre_partialTraces (hs t)).1

private theorem rightTrace_supported (hs : Supported segreFourfold s) : Supported projectorPlane (rightTrace s) :=
  fun t => (segre_partialTraces (hs t)).2.1

/-- Actual homogeneous lifts in the nine ambient coordinates on the Segre fourfold. -/
noncomputable def segreFrameSystem (F : FrameSystem projectorPlane) : FrameSystem segreFourfold :=
  fun _ hs => tensorFrame hs (F _ (leftTrace_supported hs)) (F _ (rightTrace_supported hs))

/-- For tensor-product lifts, the ambient hyperplane Chern cocycle equals the
sum of the two factor Chern cocycles on each supported singular triangle. -/
theorem segre_chern_eq_embedded (F : FrameSystem projectorPlane) (s : Simplex 2 (HSpace 8))
    (hs : Supported segreFourfold s) :
    chernCochain (segreFrameSystem F) s = embeddedCochain (chernCochain F) (chernCochain F) s := by
  let u := F _ (leftTrace_supported hs)
  let v := F _ (rightTrace_supported hs)
  let U (i : Fin 3) := F _ (face_supported (leftTrace_supported hs) i)
  let V (i : Fin 3) := F _ (face_supported (rightTrace_supported hs) i)
  rw [embeddedCochain,chernCochain_eq (segreFrameSystem F) hs (tensorFrame hs u v),
    chernCochain_eq F (leftTrace_supported hs) u,chernCochain_eq F (rightTrace_supported hs) v,← map_add]
  apply congrArg periodCoefficient
  have h (i : Fin 3) :
      logIncrement (frameRatio ((tensorFrame hs u v).pull i.succAbove)
        (tensorFrame (face_supported hs i) (U i) (V i))) =
        logIncrement (frameRatio (u.pull i.succAbove) (U i)) +
        logIncrement (frameRatio (v.pull i.succAbove) (V i)) := by
    exact (congrArg logIncrement (tensorFrame_ratio (face_supported hs i)
      (u.pull i.succAbove) (U i) (v.pull i.succAbove) (V i))).trans
      (logIncrement_mul _ _ (frameRatio_ne _ _) (frameRatio_ne _ _))
  have alt (a b c d e f : ℂ) : (a+d)-(b+e)+(c+f) = (a-b+c)+(d-e+f) := by ring
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) (h 0) (h 1)) (h 2)).trans (alt _ _ _ _ _ _)

/-- The cap operator of the actual ambient hyperplane representative on the
Segre carrier agrees with the one calculated from the two plane factors. -/
theorem segre_chern_cap (F : FrameSystem projectorPlane) :
    capFourHomology _ (chernCochain (segreFrameSystem F)) (chernCochain_closed _) =
      capFourHomology _ (embeddedCochain (chernCochain F) (chernCochain F))
        (embedded_closed (chernCochain_closed F) (chernCochain_closed F)) := by
  apply capFourHomology_eq_of_coboundary _ _ _ _ _ (fun _ => 0)
  intro s hs
  rw [segre_chern_eq_embedded F s hs,sub_self]
  simp [coboundaryOne]

end OMA.HodgeLineBundle
