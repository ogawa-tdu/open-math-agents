import HodgeCellularDisks
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace OMA.CircleCover
open OMA.S_wp_hodge_conjecture
noncomputable section
variable {k : ℕ}

def project (s : Simplex k ℝ) : Simplex k Circle := Circle.exp.comp s

def shift (m : ℤ) (s : Simplex k ℝ) : Simplex k ℝ :=
  s + ContinuousMap.const _ ((m : ℝ) * (2 * Real.pi))

theorem project_shift (m : ℤ) (s : Simplex k ℝ) : project (shift m s) = project s := by
  ext t : 1
  exact Circle.exp_eq_exp.mpr ⟨m,rfl⟩

theorem exists_lift (s : Simplex k Circle) : ∃ u : Simplex k ℝ, project u = s := by
  let a := _root_.stdSimplex.vertex (S := ℝ) (0 : Fin (k+1))
  let _ : ContractibleSpace (BarySimplex k) :=
    (convex_stdSimplex ℝ (Fin (k+1))).contractibleSpace ⟨_,a.property⟩
  let _ : LocallyPathConnectedSpace (BarySimplex k) :=
    (convex_stdSimplex ℝ (Fin (k+1))).locallyPathConnectedSpace
  obtain ⟨u,hu,_⟩ := Circle.isCoveringMap_exp.isCoveringMapOn.existsUnique_continuousMap_lifts
    (a₀ := a) s (Circle.exp_arg (s a)) (fun _ => Set.mem_univ _)
  exact ⟨u,ContinuousMap.ext (fun t => congrFun hu.2 t)⟩

def lift (s : Simplex k Circle) : Simplex k ℝ := (exists_lift s).choose

@[simp] theorem project_lift (s : Simplex k Circle) : project (lift s) = s := (exists_lift s).choose_spec

theorem exists_shift {s t : Simplex k ℝ} (he : project s = project t) : ∃ m : ℤ, s = shift m t := by
  have eqp (x) : Circle.exp (s x) = Circle.exp (t x) := DFunLike.congr_fun he x
  let o := _root_.stdSimplex.vertex (S := ℝ) (0 : Fin (k+1))
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (eqp o)
  refine ⟨m,ContinuousMap.ext (fun x => ?_)⟩
  have h := Circle.isCoveringMap_exp.const_of_comp (s.continuous.sub t.continuous)
    (fun a b => by
      change Circle.exp (s a - t a) = Circle.exp (s b - t b)
      simp only [Circle.exp_sub,eqp,div_self']) x o
  change s x - t x = s o - t o at h
  change s x = t x + m * (2 * Real.pi)
  linarith

/-- A chosen lift of each singular simplex labels all lifts by one integer. -/
def equiv (k : ℕ) : Simplex k ℝ ≃ ℤ × Simplex k Circle := (Equiv.ofBijective
    (fun p : ℤ × Simplex k Circle => shift p.1 (lift p.2)) (by
      constructor
      · rintro ⟨m,s⟩ ⟨n,t⟩ he
        have est : s = t := by
          simpa only [project_shift,project_lift] using congrArg project he
        subst t
        have e := DFunLike.congr_fun he (_root_.stdSimplex.vertex (0 : Fin (k+1)))
        change _ + (m:ℝ) * (2*Real.pi) = _ + (n:ℝ) * (2*Real.pi) at e
        have em : (m:ℝ) = n := mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0)
          (add_left_cancel e)
        congr 1
        exact_mod_cast em
      · intro u
        obtain ⟨m,hm⟩ := exists_shift (s := u) (t := lift (project u)) (project_lift _).symm
        exact ⟨(m,project u),hm.symm⟩)).symm

theorem equiv_symm (p : ℤ × Simplex k Circle) : (equiv k).symm p = shift p.1 (lift p.2) := rfl

theorem equiv_project (s : Simplex k ℝ) : ((equiv k) s).2 = project s := by
  obtain ⟨p,rfl⟩ := (equiv k).symm.surjective s
  rw [Equiv.apply_symm_apply,equiv_symm,project_shift,project_lift]

theorem equiv_shift (s : Simplex k ℝ) : (equiv k) (shift 1 s) =
    (((equiv k) s).1 + 1, ((equiv k) s).2) := by
  obtain ⟨⟨m,b⟩,rfl⟩ := (equiv k).symm.surjective s
  rw [Equiv.apply_symm_apply]
  apply (equiv k).symm.injective
  rw [Equiv.symm_apply_apply,equiv_symm,equiv_symm]
  ext t
  change (lift b t + (m:ℝ) * (2*Real.pi)) + (1:ℤ) * (2*Real.pi) =
    lift b t + ((m+1:ℤ):ℝ) * (2*Real.pi)
  push_cast
  ring

end
end OMA.CircleCover
