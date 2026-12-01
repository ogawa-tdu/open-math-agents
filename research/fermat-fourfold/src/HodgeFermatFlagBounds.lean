import HodgeFermatFlagCharts
import HodgeFermatFlagSequence

/-! # Recovering the absolute fourth Betti number from the flag at infinity -/
namespace OMA.FermatFourfold.Pham.Flag
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SingularComparison AffineSkeleton
open CategoryTheory CategoryTheory.Limits Hatcher.Relative
noncomputable section

theorem stage_one : stage 1 = cubic := by
  ext p
  refine ⟨fun h => h.1,fun hp => ⟨hp,?_⟩⟩
  obtain ⟨u,hu,rfl,hF⟩ := hp
  obtain ⟨i,hi⟩ : ∃ i : Fin 5, u i.succ ≠ 0 := by
    by_contra! h
    rw [Fin.sum_univ_succ] at hF
    simp only [h,zero_pow (by decide : 3 ≠ 0),Finset.sum_const_zero,add_zero] at hF
    have h0 : u 0 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hF
    exact hu (funext (fun j => Fin.cases h0 h j))
  exact ⟨i.succ,Nat.succ_le_succ (Nat.zero_le i.val),div_ne_zero (mul_ne_zero hi (by simpa using hi))
    (OMA.HolomorphicSurface.projPt_den_ne_zero hu)⟩

theorem stage_five : stage 5 = lastChart := by
  ext p
  constructor
  · rintro ⟨hc,i,hi,hd⟩
    have he : i = Fin.last 5 := Fin.ext (by have := i.isLt; show i.val = 5; omega)
    exact (lastChart_iff_diag hc).mpr (he ▸ hd)
  · intro h
    exact ⟨h.1,Fin.last 5,le_rfl,(lastChart_iff_diag h.1).mp h⟩

private abbrev flat (j k : ℕ) :=
  (homologyFunctor coeff 4).obj (LinePurity.flatPair (Fibre j) k)

/-- Four local normal computations suffice for the relative rank, with
nonvanishing supplied by the projective degree-one plane. -/
theorem infinity_finrank_of_strata (h41 : IsZero (flat 4 1))
    (h32 : AtMostOne (flat 3 2)) (h23 : IsZero (flat 2 3)) (h14 : IsZero (flat 1 4)) :
    Module.finrank ℚ infinityHomology = 1 := by
  have bound := relative_four_flag_bound (step 4) (step 3) (step 2) (step 1)
    (h41.of_iso (relativeFlatIso 4 1 rfl 4))
    (atMostOne_iso (relativeFlatIso 3 2 rfl 4) h32)
    (h23.of_iso (relativeFlatIso 2 3 rfl 4)) (h14.of_iso (relativeFlatIso 1 4 rfl 4))
  have bound' : AtMostOne infinityHomology := by
    change AtMostOne (relFour (X := stage 1) (A := stage 5) _) at bound
    simpa only [stage_one,stage_five] using bound
  let _ := bound'.1
  have := nontrivial_of_ne _ _ infinity_plane_ne_zero
  exact Nat.le_antisymm bound'.2 Module.finrank_pos

end
end OMA.FermatFourfold.Pham.Flag
