import HodgeSegreFourfold

namespace OMA.Chern
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

structure SimplexFrame {n k : ℕ} (s : Simplex k (HSpace n)) where
  vec : Simplex k (Fin (n+1) → ℂ)
  nonzero : ∀ t, vec t ≠ 0
  projects : ∀ t, projPt (vec t) = s t

variable {n k d : ℕ} {s : Simplex k (HSpace n)}

noncomputable def SimplexFrame.pull (u : SimplexFrame s) (f : Fin (d+1) → Fin (k+1)) :
    SimplexFrame (vertexPull s f) :=
  ⟨vertexPull u.vec f, fun _ => u.nonzero _, fun _ => u.projects _⟩

private theorem norm_sum_ne (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    (∑ i, v i * star (v i)) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by by_contra! hh; exact hv (funext hh)
  have hp : 0 < ∑ i, Complex.normSq (v i) := Finset.sum_pos'
    (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,ne_eq,
    Complex.ofReal_eq_zero] using hp.ne'

/-- The scalar relating two homogeneous lifts of the same singular simplex.
The formula using the Hermitian inner product works on its whole domain. -/
noncomputable def frameRatio (u v : SimplexFrame s) : Simplex k ℂ :=
  ⟨fun t => (∑ i, u.vec t i * star (v.vec t i)) / (∑ i, v.vec t i * star (v.vec t i)), by
    have C (w : SimplexFrame s) (i : Fin (n+1)) :
        Continuous fun t => w.vec t i := (continuous_apply i).comp w.vec.continuous
    exact (continuous_finsetSum _ fun i _ => (C u i).mul (C v i).star).div
      (continuous_finsetSum _ fun i _ => (C v i).mul (C v i).star)
      (fun t => norm_sum_ne _ (v.nonzero t))⟩

theorem frameRatio_of_smul (u v : SimplexFrame s) (t : BarySimplex k) (a : ℂ)
    (ha : u.vec t = a • v.vec t) : frameRatio u v t = a := by
  change (∑ i, u.vec t i * star (v.vec t i)) / _ = a
  rw [div_eq_iff (norm_sum_ne _ (v.nonzero t)), ha]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem frameRatio_smul (u v : SimplexFrame s) (t : BarySimplex k) :
    u.vec t = frameRatio u v t • v.vec t := by
  obtain ⟨a,ha⟩ := scalar_multiple_of_projPt_eq (v.nonzero t) ((u.projects t).trans (v.projects t).symm)
  rw [frameRatio_of_smul u v t a ha]
  exact ha

theorem frameRatio_ne (u v : SimplexFrame s) (t : BarySimplex k) : frameRatio u v t ≠ 0 := by
  intro hz
  exact u.nonzero t (by simpa only [hz,zero_smul] using frameRatio_smul u v t)

theorem frameRatio_trans (u v w : SimplexFrame s) (t : BarySimplex k) :
    frameRatio u w t = frameRatio u v t * frameRatio v w t := by
  apply frameRatio_of_smul
  calc u.vec t = frameRatio u v t • v.vec t := frameRatio_smul u v t
       _ = _ := by conv_lhs => rw [frameRatio_smul v w t, smul_smul]

theorem frameRatio_pull (u v : SimplexFrame s) (f : Fin (d+1) → Fin (k+1)) :
    frameRatio (u.pull f) (v.pull f) = vertexPull (frameRatio u v) f := rfl

end OMA.Chern
