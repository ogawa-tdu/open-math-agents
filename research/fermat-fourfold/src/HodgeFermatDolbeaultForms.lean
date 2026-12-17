import HodgeFermatKoppelmanGlobalRegular
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Spaces of smooth antiholomorphic forms in degrees three and four of
the projective Fermat cubic. Chart representatives are extended by zero
outside their domains so equality is equality of geometric sections. -/
namespace OMA.FermatFourfold.Pham.FermatDolbeault
open ResidueCharts Martinelli KoppelmanOff Set
open scoped Topology ContDiff
noncomputable section

/-- Smooth coefficients in the antiholomorphic volume frame. -/
def topForms : Submodule ℂ (ProjectiveChart → V → ℂ) where
  carrier := {f | (∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f A) A.target) ∧
    (∀ A B : ProjectiveChart, ∀ y ∈ (A.transition B).source,
      f A y = f B (A.transition B y) * A.antiMultiplier B y) ∧
    (∀ A : ProjectiveChart, ∀ y ∉ A.target, f A y = 0)}
  zero_mem' := ⟨fun _ => contDiffOn_const, by intros; simp, by simp⟩
  add_mem' := by
    rintro f g ⟨hf,tf,zf⟩ ⟨hg,tg,zg⟩
    refine ⟨fun A => (hf A).add (hg A), ?_, ?_⟩
    · intro A B y hy
      simp only [Pi.add_apply,tf A B y hy,tg A B y hy,add_mul]
    · intro A y hy
      simp [zf A y hy,zg A y hy]
  smul_mem' := by
    rintro c f ⟨hf,tf,zf⟩
    refine ⟨fun A => (contDiffOn_const (c := c)).smul (hf A), ?_, ?_⟩
    · intro A B y hy
      simp [tf A B y hy,mul_assoc]
    · intro A y hy
      simp [zf A y hy]

/-- Smooth three-forms on the cubic, antiholomorphic in every slot. -/
def threeForms : Submodule ℂ (ProjectiveChart → V → TargetThree) where
  carrier := {u | (∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (u A) A.target) ∧
    (∀ A B : ProjectiveChart, ∀ y ∈ (A.transition B).source,
      A.pullThree B (u B) y = u A y) ∧
    (∀ A : ProjectiveChart, ∀ y ∈ A.target, ∀ (v : Fin 3 → V) (i : Fin 3) (c : ℂ),
      u A y (Function.update v i (c • v i)) = star c * u A y v) ∧
    (∀ A : ProjectiveChart, ∀ y ∉ A.target, u A y = 0)}
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const,?_,by simp,by simp⟩
    intro A B y hy; ext v; rfl
  add_mem' := by
    rintro u w ⟨hu,tu,au,zu⟩ ⟨hw,tw,aw,zw⟩
    refine ⟨fun A => (hu A).add (hw A),?_,?_,?_⟩
    · intro A B y hy
      change A.pullThree B _ y = u A y + w A y
      rw [← tu A B y hy, ← tw A B y hy]
      ext v; rfl
    · intro A y hy v i c
      simp [au A y hy v i c,aw A y hy v i c,mul_add]
    · intro A y hy
      simp [zu A y hy,zw A y hy]
  smul_mem' := by
    rintro c u ⟨hu,tu,au,zu⟩
    refine ⟨fun A => (contDiffOn_const (c := c)).smul (hu A),?_,?_,?_⟩
    · intro A B y hy
      change A.pullThree B _ y = c • u A y
      rw [← tu A B y hy]
      ext v; rfl
    · intro A y hy v i d
      simp [au A y hy v i d,mul_left_comm]
    · intro A y hy
      simp [zu A y hy]

def asTop (f : topForms) : ProjectiveTopForm where
  coeff := f.val
  regular A := (f.property.1 A).of_le (by simp)
  overlap := f.property.2.1

def asThree (u : threeForms) : ProjectiveThreeForm where
  chart := u.val
  overlap := u.property.2.1
  antiSlot := u.property.2.2.1

/-- Every smooth input of the integral gives an on-domain representative
in the vector space of top forms. -/
def ofTop (f : ProjectiveTopForm)
    (hf : ∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (f.coeff A) A.target) : topForms := by
  classical
  refine ⟨fun A => A.target.indicator (f.coeff A),fun A => (hf A).congr (fun _ h => indicator_of_mem h _),?_,?_⟩
  · intro A B y hy
    have hA : y ∈ A.target := hy.1
    have hB : A.transition B y ∈ B.target := ((A.transition B).map_source hy).1
    simpa only [indicator_of_mem hA,indicator_of_mem hB] using f.overlap A B y hy
  · exact fun A _ hy => indicator_of_notMem hy _

theorem ofTop_eqOn (f : ProjectiveTopForm) (hf) (A : ProjectiveChart) :
    EqOn ((ofTop f hf).val A) (f.coeff A) A.target :=
  fun _ hy => indicator_of_mem hy _

/-- A smooth global three-form determines an element of the space of
sections by retaining precisely the values on chart domains. -/
def ofThree (u : ProjectiveThreeForm)
    (hu : ∀ A : ProjectiveChart, ContDiffOn ℝ ∞ (u.chart A) A.target) : threeForms := by
  classical
  refine ⟨fun A => A.target.indicator (u.chart A),fun A => (hu A).congr (fun _ h => indicator_of_mem h _),?_,?_,?_⟩
  · intro A B y hy
    change ((B.target.indicator (u.chart B)) (A.transition B y)).compContinuousLinearMap _ = A.target.indicator (u.chart A) y
    have hA : y ∈ A.target := hy.1
    have hB : A.transition B y ∈ B.target := ((A.transition B).map_source hy).1
    rw [indicator_of_mem hB,indicator_of_mem hA]
    exact u.overlap A B y hy
  · intro A y hy v i c
    simpa only [indicator_of_mem hy] using u.antiSlot A y hy v i c
  · intro A y hy
    exact indicator_of_notMem hy _

theorem ofThree_eqOn (u : ProjectiveThreeForm) (hu) (A : ProjectiveChart) :
    EqOn ((ofThree u hu).val A) (u.chart A) A.target :=
  fun _ ha => indicator_of_mem ha _

private abbrev fiveDecidableEq : DecidableEq (Fin 5) := inferInstance

/-- Conjugating an antiholomorphic five-covector gives a complex-linear
alternating five-covector, which vanishes on the four dimensional tangent. -/
theorem antiFive_zero (T : V [⋀^Fin 5]→L[ℝ] ℂ)
    (hT : ∀ (v : Fin 5 → V) (j : Fin 5) (c : ℂ),
      T (Function.update v j (c • v j)) = star c * T v) : T = 0 := by
  let L : V [⋀^Fin 5]→ₗ[ℂ] ℂ :=
    { toFun := fun v => star (T v)
      map_update_add' := fun v j x y => by rw [T.map_update_add,star_add]
      map_update_smul' := by
        intro inst v j c x
        have hi : inst = fiveDecidableEq := Subsingleton.elim _ _
        subst inst
        have h := hT (Function.update v j x) j c
        simp only [Function.update_self,Function.update_idem] at h
        rw [h,star_mul,star_star,smul_eq_mul,mul_comm]
      map_eq_zero_of_eq' := fun v _ _ h hn => by rw [T.map_eq_zero_of_eq v h hn,star_zero] }
  ext v
  have hz : L v = 0 := L.map_linearDependent v fun hind => by
    have h := hind.fintype_card_le_finrank
    simp [V] at h
  change star (T v) = 0 at hz
  change T v = (0 : ℂ)
  exact star_injective (by simpa only [star_zero] using hz)

end
end OMA.FermatFourfold.Pham.FermatDolbeault
