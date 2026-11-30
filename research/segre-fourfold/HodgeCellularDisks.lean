import HodgeCellularAttachments
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

namespace OMA.CellularDisks
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.SegreSkeleton OMA.SingularComparison
open OMA.ProjectorCells
noncomputable section

/-- Contraction to a point kills positive-degree rational singular homology. -/
theorem contractible_singular_isZero (T : Type) [TopologicalSpace T] [ContractibleSpace T]
    {n : ℕ} (hn : n ≠ 0) : IsZero ((standard T).homology n) := by
  let F := (singularHomologyFunctor (ModuleCat ℚ) n).obj coeff
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic T
  let f : TopCat.of T ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const T ())
  let g : TopCat.of Unit ⟶ TopCat.of T := TopCat.ofHom (ContinuousMap.const Unit p)
  have h : TopCat.Homotopy (𝟙 (TopCat.of T)) (f ≫ g) := H
  have eqh : F.map (𝟙 (TopCat.of T)) = F.map (f ≫ g) :=
    h.congr_homologyMap_singularChainComplexFunctor coeff n
  have z : IsZero (F.obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ) n coeff _ hn
  change IsZero (F.obj (TopCat.of T))
  rw [IsZero.iff_id_eq_zero,← F.map_id,eqh,F.map_comp,z.eq_of_tgt (F.map f) 0,zero_comp]

theorem product_disk_contractible (i j : ℕ) : ContractibleSpace (disk i × disk j) := by
  have contract (n : ℕ) : ContractibleSpace (disk n) :=
    (convex_closedBall (0 : V n) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  let _ := contract i
  let _ := contract j
  infer_instance

/-- In particular both H₃ and H₄ of the actual product disks in every
attaching map vanish, including when a factor is zero-dimensional. -/
theorem product_disk_singular_isZero (i j : ℕ) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((standard (disk i × disk j)).homology n) :=
  letI := product_disk_contractible i j
  contractible_singular_isZero _ hn

/-- In the original project's barycentric chains, every cycle of positive
degree on a contractible carrier bounds an actual chain of degree one higher. -/
theorem contractible_fills {T : Type} [TopologicalSpace T] [ContractibleSpace T]
    (n : ℕ) (c : Chain (n+1) T) (hc : boundary n c = 0) :
    ∃ b : Chain (n+2) T, boundary (n+1) b = c := by
  let K := standard T
  have h₁ : K.ExactAt (n+1) :=
    (K.exactAt_iff_isZero_homology _).mpr (contractible_singular_isZero T (Nat.succ_ne_zero _))
  have h₂ : (K.sc' (n+2) (n+1) n).Exact :=
    (K.exactAt_iff' (n+2) (n+1) n (by simp) (by simp)).mp h₁
  have h₃ : (K.sc' (n+2) (n+1) n).g (chainEquiv T (n+1) c) = 0 := by
    change (standard T).d (n+1) n (chainEquiv T (n+1) c) = 0
    rw [← chainEquiv_boundary,hc,map_zero]
  obtain ⟨b,hb⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp h₂ _ h₃
  refine ⟨(chainEquiv T (n+2)).symm b,(chainEquiv T (n+1)).injective ?_⟩
  rw [chainEquiv_boundary]
  exact (congrArg (fun z => (standard T).d (n+2) (n+1) z)
    ((chainEquiv T (n+2)).apply_symm_apply b)).trans hb

variable {T : Type} [TopologicalSpace T]

def cyclesThree (A : Set T) : Submodule ℚ (Chain 3 T) :=
  chainsIn A 3 ⊓ LinearMap.ker (boundary 2)

def boundaryThree (A : Set T) : chainsIn A 4 →ₗ[ℚ] cyclesThree A :=
  ((boundary 3).comp (chainsIn A 4).subtype).codRestrict _ fun c =>
    ⟨chainIn_boundary c.property,boundary_boundary c.val⟩

abbrev H₃ (A : Set T) := cyclesThree A ⧸ LinearMap.range (boundaryThree A)

private def connectCycles (A : Set T) : relCycles Set.univ A →ₗ[ℚ] cyclesThree A :=
  ((boundary 3).comp (relCycles Set.univ A).subtype).codRestrict _ fun c =>
    ⟨c.property.2,boundary_boundary c.val⟩

/-- Relative chains are sent to the homology class of their oriented boundary. -/
def connecting (A : Set T) : RelH4 (Set.subset_univ A) →ₗ[ℚ] H₃ A :=
  (LinearMap.range (relBoundaryMap (Set.subset_univ A))).mapQ _ (connectCycles A) (by
    rintro _ ⟨⟨b,a⟩,rfl⟩
    refine ⟨a,Subtype.ext ?_⟩
    change boundary 3 a.val = boundary 3 (boundary 4 b.val + a.val)
    rw [map_add,boundary_boundary,zero_add])

private theorem connecting_injective [ContractibleSpace T] (A : Set T) :
    Function.Injective (connecting A) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨c,rfl⟩ := (LinearMap.range (relBoundaryMap (Set.subset_univ A))).mkQ_surjective x
  change (LinearMap.range (boundaryThree A)).mkQ (connectCycles A c) = 0 at hx
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  have e : boundary 3 a.val = boundary 3 c.val := congrArg Subtype.val ha
  have hz : boundary 3 (c.val-a.val) = 0 := by rw [map_sub,e,sub_self]
  obtain ⟨b,hb⟩ := contractible_fills 3 _ hz
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(⟨b,fun _ _ _ => Set.mem_univ _⟩,a),Subtype.ext ?_⟩
  change boundary 4 b + a.val = c.val
  rw [hb,sub_add_cancel]

private theorem connecting_surjective [ContractibleSpace T] (A : Set T) :
    Function.Surjective (connecting A) := by
  intro x
  obtain ⟨a,rfl⟩ := (LinearMap.range (boundaryThree A)).mkQ_surjective x
  obtain ⟨c,hc⟩ := contractible_fills 2 a.val a.property.2
  let r : relCycles Set.univ A :=
    ⟨c,fun _ _ _ => Set.mem_univ _,by change boundary 3 c ∈ chainsIn A 3; rw [hc]; exact a.property.1⟩
  refine ⟨(LinearMap.range (relBoundaryMap (Set.subset_univ A))).mkQ r,?_⟩
  exact congrArg ((LinearMap.range (boundaryThree A)).mkQ) (Subtype.ext hc : connectCycles A r = a)

/-- The connecting isomorphism for the closed product disk and the exact
boundary locus occurring in its Segre attaching map. -/
def product_disk_boundary_iso (i j : ℕ) :
    let A : Set (disk i × disk j) := {z | ‖z.1.val‖ = 1 ∨ ‖z.2.val‖ = 1}
    RelH4 (Set.subset_univ A) ≃ₗ[ℚ] H₃ A :=
  letI := product_disk_contractible i j
  LinearEquiv.ofBijective (connecting _) ⟨connecting_injective _,connecting_surjective _⟩

end
end OMA.CellularDisks
