import HodgeSegreBasis

namespace OMA.SegreAllDegrees
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles OMA.IntegralChains OMA.IntegralSingular
open OMA.ProjectorCells OMA.SegreGeometry OMA.SegreSkeleton
open CategoryTheory
noncomputable section

variable (T : Type) [TopologicalSpace T]

/-- The outgoing differential in the official chain complex, with zero in degree zero. -/
def qOutgoing : (n : ℕ) → Chain n T →ₗ[ℚ] Chain (n-1) T
  | 0 => 0
  | n+1 => boundary n

def zOutgoing : (n : ℕ) → ZChain n T →ₗ[ℤ] ZChain (n-1) T
  | 0 => 0
  | n+1 => zBoundary n

abbrev QCycles (n : ℕ) := LinearMap.ker (qOutgoing T n)
abbrev ZCycles (n : ℕ) := LinearMap.ker (zOutgoing T n)

def QBoundary (n : ℕ) : Chain (n+1) T →ₗ[ℚ] QCycles T n :=
  (boundary n).codRestrict _ fun c => by cases n with
    | zero => rfl
    | succ n => exact boundary_boundary c

def ZBoundary (n : ℕ) : ZChain (n+1) T →ₗ[ℤ] ZCycles T n :=
  (zBoundary n).codRestrict _ fun c => by cases n with
    | zero => rfl
    | succ n => exact zBoundary_boundary c

abbrev QHomology (n : ℕ) := QCycles T n ⧸ LinearMap.range (QBoundary T n)
abbrev ZHomology (n : ℕ) := ZCycles T n ⧸ LinearMap.range (ZBoundary T n)

private theorem outgoing_rat (n : ℕ) (c : ZChain n T) :
    rat (zOutgoing T n c) = qOutgoing T n (rat c) := by
  cases n with
  | zero => exact map_zero _
  | succ _ => exact rat_boundary _

private theorem outgoing_standard (n : ℕ) (c : ZChain n T) :
    chainEquivZ T (n-1) (zOutgoing T n c) = (standardZ T).d n (n-1) (chainEquivZ T n c) := by
  cases n with
  | zero => rw [(standardZ T).shape 0 (0-1) (by decide)]; exact map_zero _
  | succ _ => exact chainEquivZ_boundary _ _ _

private abbrev shortZ (n : ℕ) := (standardZ T).sc' (n+1) n (n-1)

private def cycleStandard (n : ℕ) : ZCycles T n ≃+ (shortZ T n).g.hom.ker where
  toFun c := ⟨chainEquivZ T n c.val, by
    change (standardZ T).d n (n-1) (chainEquivZ T n c.val) = 0
    rw [← outgoing_standard, (show zOutgoing T n c.val = 0 from c.property), map_zero]⟩
  invFun c := ⟨(chainEquivZ T n).symm c.val, by
    apply (chainEquivZ T (n-1)).injective
    rw [outgoing_standard, map_zero]
    exact (congrArg (fun a => (standardZ T).d n (n-1) a)
      ((chainEquivZ T n).apply_symm_apply c.val)).trans c.property⟩
  left_inv c := Subtype.ext ((chainEquivZ T n).symm_apply_apply _)
  right_inv c := Subtype.ext ((chainEquivZ T n).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem boundaries_standard (n : ℕ) :
    Submodule.map (cycleStandard T n).toIntLinearEquiv.toLinearMap (LinearMap.range (ZBoundary T n)) =
      (shortZ T n).abToCycles.range.toIntSubmodule := by
  ext z
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨chainEquivZ T (n+1) b, Subtype.ext (chainEquivZ_boundary T n b).symm⟩
  · rintro ⟨b,rfl⟩
    refine ⟨ZBoundary T n ((chainEquivZ T (n+1)).symm b),⟨_,rfl⟩,Subtype.ext ?_⟩
    change chainEquivZ T n (zBoundary n ((chainEquivZ T (n+1)).symm b)) = _
    rw [chainEquivZ_boundary]
    exact congrArg (fun a => (standardZ T).d (n+1) n a) ((chainEquivZ T (n+1)).apply_symm_apply b)

def standardIntegralEquiv (n : ℕ) : ZHomology T n ≃+ (standardZ T).homology n :=
  (Submodule.Quotient.equiv _ _ (cycleStandard T n).toIntLinearEquiv (boundaries_standard T n)).toAddEquiv.trans
    (((standardZ T).homologyIsoSc' (n+1) n (n-1) (by simp) (by cases n <;> simp) ≪≫
      (shortZ T n).abHomologyIso).symm.addCommGroupIsoToAddEquiv)

def cycleToRat (n : ℕ) : ZCycles T n →ₗ[ℤ] QCycles T n :=
  (rat.comp (ZCycles T n).subtype).codRestrict ((QCycles T n).restrictScalars ℤ) fun c => by
    change qOutgoing T n (rat c.val) = 0
    rw [← outgoing_rat, (show zOutgoing T n c.val = 0 from c.property), map_zero]

def classToRat (n : ℕ) : ZHomology T n →ₗ[ℤ] QHomology T n :=
  (LinearMap.range (ZBoundary T n)).liftQ
    ((((LinearMap.range (QBoundary T n)).mkQ).restrictScalars ℤ).comp (cycleToRat T n)) (by
      rintro _ ⟨z,rfl⟩
      change (LinearMap.range (QBoundary T n)).mkQ _ = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨rat z, Subtype.ext (rat_boundary z).symm⟩)

theorem clearClass (n : ℕ) (x : QHomology T n) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : ZHomology T n, classToRat T n z = (d : ℚ) • x := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (QBoundary T n)).mkQ_surjective x
  obtain ⟨d,hd,z,hz⟩ := clear_denominators c.val
  have hcycle : z ∈ ZCycles T n := by
    apply rat_injective (n-1)
    rw [outgoing_rat,hz,map_smul, (show qOutgoing T n c.val = 0 from c.property),smul_zero,map_zero]
  refine ⟨d,hd,(LinearMap.range (ZBoundary T n)).mkQ ⟨z,hcycle⟩,?_⟩
  change (LinearMap.range (QBoundary T n)).mkQ (cycleToRat T n ⟨z,hcycle⟩) = _
  rw [← map_smul]
  exact congrArg (LinearMap.range (QBoundary T n)).mkQ (Subtype.ext hz)

/-- If an integral cycle becomes a rational boundary, a nonzero integer multiple bounds. -/
theorem torsion_of_rat_zero (n : ℕ) (z : ZHomology T n) (hz : classToRat T n z = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ d • z = 0 := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (ZBoundary T n)).mkQ_surjective z
  change (LinearMap.range (QBoundary T n)).mkQ (cycleToRat T n c) = 0 at hz
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨d,hd,w,hw⟩ := clear_denominators b
  refine ⟨d, hd, ?_⟩
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨w, Subtype.ext (rat_injective n ?_)⟩
  change rat (zBoundary n w) = rat (d • c.val)
  rw [rat_boundary, hw, map_smul, map_smul, ← Int.cast_smul_eq_zsmul ℚ]
  exact congrArg ((d : ℚ) • ·) (congrArg Subtype.val hb)

variable {I : Type}

private def rationalCoordinates : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℚ) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

private theorem clearCoordinates (a : I →₀ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ b : I →₀ ℤ, rationalCoordinates b = (d : ℚ) • a := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) a.support a
  let f (i : I) : ℤ := if hi : i ∈ a.support then (hd i hi).choose else 0
  have hf (i : I) : f i ≠ 0 → i ∈ a.support := by
    contrapose!
    intro hi
    simp only [f,dif_neg hi]
  refine ⟨d.val,mem_nonZeroDivisors_iff_ne_zero.mp d.property,Finsupp.onFinset a.support f hf,?_⟩
  ext i
  change (f i : ℚ) = (d.val : ℚ) * a i
  by_cases hi : i ∈ a.support
  · rw [show f i = (hd i hi).choose by simp only [f,dif_pos hi]]
    simpa [zsmul_eq_mul] using (hd i hi).choose_spec
  · simp only [f,dif_neg hi,Int.cast_zero,Finsupp.notMem_support_iff.mp hi,mul_zero]

private def generators (n : ℕ) (e : (I →₀ ℤ) ≃+ ZHomology T n) :
    (I →₀ ℚ) →ₗ[ℚ] QHomology T n :=
  Finsupp.linearCombination ℚ (fun i => classToRat T n (e (Finsupp.single i 1)))

private theorem integralCoordinates (n : ℕ) (e : (I →₀ ℤ) ≃+ ZHomology T n) (a : I →₀ ℤ) :
    generators T n e (rationalCoordinates a) = classToRat T n (e a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single i q =>
    have single : (Finsupp.single i q : I →₀ ℤ) = q • Finsupp.single i 1 := by simp [Finsupp.smul_single]
    rw [show rationalCoordinates (Finsupp.single i q) = Finsupp.single i (q : ℚ) from
      Finsupp.mapRange_single (hf := map_zero (Algebra.linearMap ℤ ℚ))]
    rw [generators,Finsupp.linearCombination_single,single,map_zsmul,map_zsmul,Int.cast_smul_eq_zsmul]

/-- A basis of integral homology induces a rational basis on the official singular chains.
Clearing denominators for both cycles and bounding chains handles injectivity and surjectivity. -/
def rationalBasisOfIntegral (n : ℕ) (e : (I →₀ ℤ) ≃+ ZHomology T n) :
    (I →₀ ℚ) ≃ₗ[ℚ] QHomology T n := by
  apply LinearEquiv.ofBijective (generators T n e)
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro a ha
    obtain ⟨d,hd,b,hb⟩ := clearCoordinates a
    have h : classToRat T n (e b) = 0 := by
      rw [← integralCoordinates, hb, map_smul, (show generators T n e a = 0 from ha), smul_zero]
    obtain ⟨m,hm,hmb⟩ := torsion_of_rat_zero T n (e b) h
    have mb : m • b = 0 := e.injective (by simpa only [map_zsmul,map_zero] using hmb)
    have b0 : b = 0 := (smul_eq_zero.mp mb).resolve_left hm
    have da : (d : ℚ) • a = 0 := by rw [← hb,b0,map_zero]
    exact (smul_eq_zero.mp da).resolve_left (by exact_mod_cast hd)
  · intro x
    obtain ⟨d,hd,z,hz⟩ := clearClass T n x
    refine ⟨(d : ℚ)⁻¹ • rationalCoordinates (e.symm z),?_⟩
    rw [map_smul,integralCoordinates,e.apply_symm_apply,hz,inv_smul_smul₀ (by exact_mod_cast hd)]

/-- Applies integral cellular comparison in every degree on the nine-cell Segre carrier. -/
def segreIntegralCellBasis (n : ℕ) : (productCellIndices n →₀ ℤ) ≃+ ZHomology segreFourfold n := by
  apply Classical.choice
  let _ := segreCW
  obtain ⟨_,_,e,_⟩ := Hatcher.ClassicalCW.homologyCellBasisOfSparseCells segreFourfold segreCW_sparse n
  exact ⟨e.addCommGroupIsoToAddEquiv.trans (standardIntegralEquiv segreFourfold n).symm⟩

def segreRationalCellBasis (n : ℕ) : (productCellIndices n →₀ ℚ) ≃ₗ[ℚ] QHomology segreFourfold n :=
  rationalBasisOfIntegral _ n (segreIntegralCellBasis n)

theorem segreBettiNumber (n : ℕ) :
    Module.finrank ℚ (QHomology segreFourfold n) = Fintype.card (productCellIndices n) := by
  rw [← (segreRationalCellBasis n).finrank_eq]
  exact Module.finrank_finsupp_self _

/-- The full Betti table, including degree zero and all degrees above the dimension. -/
theorem segreBettiTable (n : ℕ) : Module.finrank ℚ (QHomology segreFourfold n) =
    (match n with | 0 => 1 | 2 => 2 | 4 => 3 | 6 => 2 | 8 => 1 | _ => 0) := by
  rw [segreBettiNumber]
  by_cases hn : n ≤ 8
  · interval_cases n <;> decide
  · have : IsEmpty (productCellIndices n) := ⟨fun ⟨⟨i,j⟩,h⟩ => by
      have hi := i.isLt
      have hj := j.isLt
      change 2*(i.val+j.val) = n at h
      omega⟩
    rw [Fintype.card_eq_zero]
    split <;> omega

/-- Odd degrees and degrees above eight have zero rational homology. -/
theorem segreHomologyVanishes (n : ℕ) (hn : Odd n ∨ 8 < n) :
    Subsingleton (QHomology segreFourfold n) := by
  have : IsEmpty (productCellIndices n) := ⟨fun ⟨⟨i,j⟩,h⟩ => by
    have hi := i.isLt
    have hj := j.isLt
    change 2*(i.val+j.val) = n at h
    rcases hn with ⟨k,hk⟩ | hl <;> omega⟩
  exact (segreRationalCellBasis n).symm.injective.subsingleton

theorem segreBoundingChain (n : ℕ) (hn : Odd n ∨ 8 < n)
    (c : Chain n segreFourfold) (hc : IsCycle c) : ∃ b : Chain (n+1) segreFourfold, boundary n b = c := by
  have : Subsingleton (QHomology segreFourfold n) := segreHomologyVanishes n hn
  have hz : c ∈ QCycles segreFourfold n := by cases n with
    | zero => rfl
    | succ _ => exact hc
  have zero : (LinearMap.range (QBoundary segreFourfold n)).mkQ ⟨c,hz⟩ = 0 := Subsingleton.elim _ _
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp zero
  exact ⟨b,congrArg Subtype.val hb⟩

variable {T} (X : Set T)

abbrev SupportedCycles (n : ℕ) := chainsIn X n ⊓ QCycles T n

def supportedBoundary (n : ℕ) : chainsIn X (n+1) →ₗ[ℚ] SupportedCycles X n :=
  ((boundary n).comp (chainsIn X (n+1)).subtype).codRestrict _ fun b =>
    ⟨chainIn_boundary b.property,(QBoundary T n b.val).property⟩

/-- Ambient cycles supported on `X` modulo boundaries of ambient chains supported on `X`. -/
abbrev SupportedHomology (n : ℕ) := SupportedCycles X n ⧸ LinearMap.range (supportedBoundary X n)

private theorem moved_outgoing {U : Type} [TopologicalSpace U] {Y : Set U}
    (f : C(X,Y)) (n : ℕ) (c : Chain n T) (hc : ChainIn X c) :
    moveChain f (n-1) (qOutgoing T n c) = qOutgoing U n (moveChain f n c) := by
  cases n with
  | zero => exact map_zero _
  | succ _ => exact moveChain_boundary f c hc

private def asContinuous {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : C(A,B) :=
  ⟨e,e.continuous⟩

private theorem moved_inverse {U : Type} [TopologicalSpace U] {Y : Set U}
    (e : X ≃ₜ Y) (n : ℕ) (c : Chain n T) (hc : ChainIn X c) :
    moveChain (asContinuous e.symm) n (moveChain (asContinuous e) n c) = c := by
  classical
  rw [moveChain_comp _ _ _ hc]
  have idmap : (asContinuous e.symm).comp (asContinuous e) = ContinuousMap.id _ := by
    ext x
    exact congrArg Subtype.val (e.symm_apply_apply x)
  rw [idmap]
  have hsum : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := Finsupp.sum_single _
  rw [← hsum,map_sum]
  exact Finset.sum_congr rfl fun s hs => moveChain_single_on _ s (hc s (Finsupp.mem_support_iff.mp hs)) _

private def supportedCycleEquiv (n : ℕ) : SupportedCycles X n ≃ₗ[ℚ] QCycles X n := by
  let e := (Homeomorph.Set.univ X).symm
  refine {
    toFun := fun c => ⟨moveChain (asContinuous e) n c.val, ?_⟩
    invFun := fun c => ⟨moveChain (asContinuous e.symm) n c.val, ?_⟩
    left_inv := fun c => Subtype.ext (moved_inverse X e n c.val c.property.1)
    right_inv := fun c => Subtype.ext (moved_inverse Set.univ e.symm n c.val (fun _ _ _ => Set.mem_univ _))
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  · change qOutgoing X n (moveChain (asContinuous e) n c.val) = 0
    rw [← moved_outgoing X _ _ c.val c.property.1,
      (show qOutgoing T n c.val = 0 from c.property.2),map_zero]
  · have hs : ChainIn (Set.univ : Set X) c.val := fun _ _ _ => Set.mem_univ _
    refine ⟨chainIn_moveChain _ _ hs,?_⟩
    change qOutgoing T n (moveChain (asContinuous e.symm) n c.val) = 0
    rw [← moved_outgoing Set.univ _ _ c.val hs,(show qOutgoing X n c.val = 0 from c.property),map_zero]

private theorem supportedBoundaries_equiv (n : ℕ) :
    Submodule.map (supportedCycleEquiv X n).toLinearMap (LinearMap.range (supportedBoundary X n)) =
      LinearMap.range (QBoundary X n) := by
  let e := (Homeomorph.Set.univ X).symm
  ext x
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨moveChain (asContinuous e) (n+1) b.val,Subtype.ext
      (moveChain_boundary (asContinuous e) b.val b.property).symm⟩
  · rintro ⟨b,rfl⟩
    have hs : ChainIn (Set.univ : Set X) b := fun _ _ _ => Set.mem_univ _
    let a : chainsIn X (n+1) := ⟨moveChain (asContinuous e.symm) (n+1) b, chainIn_moveChain _ _ hs⟩
    refine ⟨supportedBoundary X n a,⟨a,rfl⟩,Subtype.ext ?_⟩
    change moveChain (asContinuous e) n (boundary n a.val) = boundary n b
    rw [moveChain_boundary _ _ a.property]
    exact congrArg (boundary n) (moved_inverse Set.univ e.symm (n+1) b hs)

/-- Change of presentation between ambient supported chains and chains on the subspace. -/
def supportedHomologyEquiv (n : ℕ) : SupportedHomology X n ≃ₗ[ℚ] QHomology X n :=
  Submodule.Quotient.equiv _ _ (supportedCycleEquiv X n) (supportedBoundaries_equiv X n)

def supportedSegreCellBasis (n : ℕ) : (productCellIndices n →₀ ℚ) ≃ₗ[ℚ] SupportedHomology segreFourfold n :=
  (segreRationalCellBasis n).trans (supportedHomologyEquiv segreFourfold n).symm

theorem supportedSegreBettiTable (n : ℕ) : Module.finrank ℚ (SupportedHomology segreFourfold n) =
    (match n with | 0 => 1 | 2 => 2 | 4 => 3 | 6 => 2 | 8 => 1 | _ => 0) :=
  (supportedHomologyEquiv segreFourfold n).finrank_eq.trans (segreBettiTable n)

theorem segreSupportedBoundingChain (n : ℕ) (hn : Odd n ∨ 8 < n) (c : Chain n (HSpace 8))
    (hs : ChainIn segreFourfold c) (hc : IsCycle c) :
    ∃ b : Chain (n+1) (HSpace 8), ChainIn segreFourfold b ∧ boundary n b = c := by
  have : Subsingleton (QHomology segreFourfold n) := segreHomologyVanishes n hn
  have : Subsingleton (SupportedHomology segreFourfold n) := (supportedHomologyEquiv segreFourfold n).injective.subsingleton
  have hz : c ∈ QCycles (HSpace 8) n := by cases n with
    | zero => rfl
    | succ _ => exact hc
  have zero : (LinearMap.range (supportedBoundary segreFourfold n)).mkQ ⟨c,hs,hz⟩ = 0 := Subsingleton.elim _ _
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp zero
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

end
end OMA.SegreAllDegrees
