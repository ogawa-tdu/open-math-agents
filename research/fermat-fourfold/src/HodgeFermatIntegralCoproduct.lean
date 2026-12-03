import HodgeIntegralSingular

namespace OMA.IntegralSingular
open CategoryTheory CategoryTheory.Limits
noncomputable section

/-- The coproduct of copies of the integral coefficient group is the
free abelian group on the index set. -/
def integerCoproductIso (ι : Type) :
    (∐ fun _ : ι => Zcoeff) ≅ AddCommGrpCat.of (ι →₀ ℤ) := by
  let addSingle (i : ι) : Zcoeff ⟶ AddCommGrpCat.of (ι →₀ ℤ) :=
    AddCommGrpCat.ofHom ((Finsupp.lsingle i (R := ℤ) (M := ℤ)).toAddMonoidHom.comp
      (AddEquiv.ulift : ULift ℤ ≃+ ℤ).toAddMonoidHom)
  let c := Cofan.mk (AddCommGrpCat.of (ι →₀ ℤ)) addSingle
  refine (colimit.isColimit _).coconePointUniqueUpToIso (show IsColimit c from ?_)
  exact {
    desc := fun s => AddCommGrpCat.ofHom (Finsupp.lsum ℤ fun i =>
      ((s.ι.app ⟨i⟩).hom.comp (AddEquiv.ulift : ULift ℤ ≃+ ℤ).symm.toAddMonoidHom).toIntLinearMap).toAddMonoidHom
    fac := by
      intro s i
      apply AddCommGrpCat.hom_ext
      ext q
      change (Finsupp.lsum ℤ _ (Finsupp.single i.as q.down)) = _
      simp; rfl
    uniq := by
      intro s f h
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro z
      induction z using Finsupp.induction_linear with
      | zero => exact (map_zero f.hom).trans (map_zero _).symm
      | add a b ha hb =>
        exact (map_add f.hom a b).trans ((congrArg₂ (·+·) ha hb).trans (map_add _ a b).symm)
      | single i q =>
        have he := congrArg (fun k : Zcoeff ⟶ s.pt => k (ULift.up q)) (h ⟨i⟩)
        change f.hom (Finsupp.single i q) = (Finsupp.lsum ℤ _) (Finsupp.single i q)
        rw [Finsupp.lsum_single]
        exact he }

end
end OMA.IntegralSingular
