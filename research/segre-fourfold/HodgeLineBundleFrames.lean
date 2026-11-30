import HodgeLineBundle
import HodgeChernFrames
import HodgeQuadraticBridge

namespace OMA.HodgeLineBundle
open OMA.Chern OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreGeometry
open OMA.SegreQuadratic OMA.ProjectiveLineCycle

noncomputable abbrev leftSimplex {k : ℕ} (s : Simplex k (HSpace 2 × HSpace 2)) : Simplex k (HSpace 2) :=
  ContinuousMap.fst.comp s

noncomputable abbrev rightSimplex {k : ℕ} (s : Simplex k (HSpace 2 × HSpace 2)) : Simplex k (HSpace 2) :=
  ContinuousMap.snd.comp s

variable {k d : ℕ} {s : Simplex k (HSpace 2 × HSpace 2)}

/-- Multiplication of binary forms supplies a continuous nonvanishing lift of
the quadratic image of any simplex supported in the product of the lines. -/
noncomputable def productSimplexFrame (hs : ∀ t, s t ∈ lineSquare)
    (u : SimplexFrame (leftSimplex s)) (v : SimplexFrame (rightSimplex s)) :
    SimplexFrame (imageSimplexOn quadraticMap s hs) where
  vec := ⟨fun t => binaryProduct (u.vec t) (v.vec t),
    binaryProduct_continuous.comp (u.vec.continuous.prodMk v.vec.continuous)⟩
  nonzero t := binaryProduct_ne_zero (u.nonzero t) (v.nonzero t)
    (last_eq_zero ((u.projects t).symm ▸ (hs t).1))
    (last_eq_zero ((v.projects t).symm ▸ (hs t).2))
  projects t := by
    change projPt (binaryProduct (u.vec t) (v.vec t)) = quadraticValue _ _
    rw [← quadraticValue_projectors (u.nonzero t) (v.nonzero t), u.projects t, v.projects t]
    rfl

theorem productSimplexFrame_ratio (hs : ∀ t, s t ∈ lineSquare)
    (u u' : SimplexFrame (leftSimplex s)) (v v' : SimplexFrame (rightSimplex s)) :
    frameRatio (productSimplexFrame hs u v) (productSimplexFrame hs u' v') =
      frameRatio u u' * frameRatio v v' := by
  ext t
  apply frameRatio_of_smul
  change binaryProduct (u.vec t) (v.vec t) =
    (frameRatio u u' t * frameRatio v v' t) • binaryProduct (u'.vec t) (v'.vec t)
  rw [← binaryProduct_smul]
  exact congrArg₂ binaryProduct (frameRatio_smul u u' t) (frameRatio_smul v v' t)

theorem productSimplexFrame_pull (hs : ∀ t, s t ∈ lineSquare)
    (u : SimplexFrame (leftSimplex s)) (v : SimplexFrame (rightSimplex s))
    (f : Fin (d+1) → Fin (k+1)) :
    (productSimplexFrame hs u v).pull f =
      productSimplexFrame (s := vertexPull s f) (fun _ => hs _) (u.pull f) (v.pull f) := rfl

end OMA.HodgeLineBundle
