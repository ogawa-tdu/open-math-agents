import HodgeFermatFlagThom

/-! # Thom isomorphism for trivial complex normal bundles -/

namespace OMA.FermatFourfold.FlagThom

open CategoryTheory CategoryTheory.Limits Hatcher.Relative OMA.SingularComparison
open AlgebraicTopology

noncomputable section

variable (B : Type) [TopologicalSpace B]

private def off (d : ℕ) : Set (B × (Fin d → ℝ)) := {p | p.2 ≠ 0}
private def realPair (d : ℕ) := TopPair.ofSubset (X := TopCat.of (B × (Fin d → ℝ))) (off B d)

private def pairIso {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Y} {D : Set Z}
    (e : Y ≃ₜ Z) (h : ∀ y, y ∈ A ↔ e y ∈ D) :
    TopPair.ofSubset (X := TopCat.of Y) A ≅ TopPair.ofSubset (X := TopCat.of Z) D :=
  MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo (e.subtype h)) (TopCat.isoOfHomeo e) (by ext; rfl)

private def split (d : ℕ) : (B × (Fin (d+1) → ℝ)) ≃ₜ ((B × (Fin d → ℝ)) × ℝ) where
  toFun p := ((p.1,fun i => p.2 i.succ), p.2 0)
  invFun p := (p.1.1,Fin.cons p.2 p.1.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      cases i using Fin.cases <;> rfl
  right_inv p := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)).prodMk
    ((continuous_apply 0).comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_fst)
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_snd
    | succ i => exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)

private theorem split_off (d : ℕ) (p : B × (Fin (d+1) → ℝ)) :
    p ∈ off B (d+1) ↔ split B d p ∈ realOff (off B d) := by
  change p.2 ≠ 0 ↔ (fun i : Fin d => p.2 i.succ) ≠ 0 ∨ p.2 0 ≠ 0
  constructor
  · intro h
    by_contra! hn
    apply h
    funext i
    cases i using Fin.cases with
    | zero => exact hn.2
    | succ i => exact congrFun hn.1 i
  · rintro (h | h) e
    · exact h (by rw [e]; rfl)
    · exact h (congrFun e 0)

private def splitPair (d : ℕ) : realPair B (d+1) ≅
    TopPair.ofSubset (X := TopCat.of ((B × (Fin d → ℝ)) × ℝ)) (realOff (off B d)) :=
  pairIso (split B d) (split_off B d)

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

private def baseIso (M : C) (n : ℕ) : (homologyFunctor M n).obj (realPair B 0) ≅ ((sing B).chainComplex M).homology n := by
  let P := singularPairFunctor.obj (realPair B 0)
  have h : ¬ P.left.Nonempty := by
    rintro ⟨x⟩
    let z := (TopCat.toSSetObjEquiv _ _ x) default
    exact z.property (Subsingleton.elim _ _)
  letI : P.left.HasDimensionLT 0 := P.left.notNonempty_iff_hasDimensionLT_zero.mp h
  have : IsIso (P.chainComplexπ M) := inferInstance
  let e := (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).mapIso (asIso (P.chainComplexπ M))
  exact e.symm ≪≫ Hatcher.Singular.homologyIsoOfHomotopyEquiv (Homeomorph.prodUnique B (Fin 0 → ℝ)).toHomotopyEquiv M n

private def shiftMany (M : C) (d n : ℕ) : (homologyFunctor M (n+d)).obj (realPair B d) ≅ ((sing B).chainComplex M).homology n := by
  induction d with
  | zero => exact baseIso B M n
  | succ d ih =>
    exact (homologyFunctor M (n+d+1)).mapIso (splitPair B d) ≪≫
      realShiftWith (off B d) M (isClosed_singleton.isOpen_compl.preimage continuous_snd) (n+d) ≪≫ ih

private theorem below (M : C) (d n : ℕ) (h : n < d) : IsZero ((homologyFunctor M n).obj (realPair B d)) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    apply IsZero.of_iso _ ((homologyFunctor M n).mapIso (splitPair B d))
    cases n with
    | zero => exact realShift_zeroWith (off B d) M
    | succ n =>
      exact (ih n (by omega)).of_iso
        (realShiftWith (off B d) M (isClosed_singleton.isOpen_compl.preimage continuous_snd) n)

private def realify (k : ℕ) : (Fin k → ℂ) ≃L[ℝ] (Fin (2*k) → ℝ) :=
  (Module.finBasisOfFinrankEq ℝ (Fin k → ℂ) (n := 2*k)
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])).equivFun.toContinuousLinearEquiv

private def flatPairIso (k : ℕ) : LinePurity.flatPair B k ≅ realPair B (2*k) :=
  pairIso ((Homeomorph.refl B).prodCongr (realify k).toHomeomorph) fun p => by
    change p.2 ≠ 0 ↔ realify k p.2 ≠ 0
    rw [map_ne_zero_iff _ (realify k).injective]

/-- Relative homology of a trivial complex `k`-plane bundle in its shifted degrees. -/
def flatThomWith (M : C) (k n : ℕ) : (homologyFunctor M (n+2*k)).obj (LinePurity.flatPair B k) ≅ ((sing B).chainComplex M).homology n :=
  (homologyFunctor M _).mapIso (flatPairIso B k) ≪≫ shiftMany B M (2*k) n

/-- Relative homology vanishes strictly below twice the complex normal rank. -/
theorem flatThomBelowWith (M : C) (k n : ℕ) (h : n < 2*k) : IsZero ((homologyFunctor M n).obj (LinePurity.flatPair B k)) :=
  (below B M (2*k) n h).of_iso ((homologyFunctor M n).mapIso (flatPairIso B k))

abbrev flatThom (k n : ℕ) := flatThomWith B coeff k n

theorem flatThomBelow (k n : ℕ) (h : n < 2*k) : IsZero ((rel n).obj (LinePurity.flatPair B k)) :=
  flatThomBelowWith B coeff k n h

end
end OMA.FermatFourfold.FlagThom
