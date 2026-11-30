import HodgeSurfaceCarriers

namespace OMA.SegreProducts
open OMA.S_wp_hodge_conjecture OMA.HodgeFourCycles

private abbrev Terms (I : Type*) := List (Bool × I)

private def termsEval {I M : Type*} [AddCommGroup M] (f : I → M) : Terms I → M
  | [] => 0
  | (s,a)::r => (if s then f a else -f a) + termsEval f r

private def signTerms {I : Type*} (b : Bool) (l : Terms I) : Terms I :=
  l.map (fun t => (b == t.1,t.2))

private def bindTerms {I J : Type*} (l : Terms I) (f : I → Terms J) : Terms J :=
  l.flatMap (fun t => signTerms t.1 (f t.2))

private theorem eval_append {I M : Type*} [AddCommGroup M] (f : I → M) (l r : Terms I) :
    termsEval f (l ++ r) = termsEval f l + termsEval f r := by
  induction l with
  | nil => simp [termsEval]
  | cons t l ih => rcases t with ⟨b,a⟩; simp [termsEval,ih,add_assoc]

private theorem eval_sign {I M : Type*} [AddCommGroup M] (f : I → M) (b : Bool) (l : Terms I) :
    termsEval f (signTerms b l) = if b then termsEval f l else -termsEval f l := by
  induction l with
  | nil => cases b <;> simp [termsEval,signTerms]
  | cons t l ih =>
    rcases t with ⟨s,a⟩
    change (if (b == s) then f a else -f a) + termsEval f (signTerms b l) = _
    rw [ih]
    cases s <;> cases b <;> simp [termsEval,neg_add_rev,add_comm]

private theorem eval_bind {I J M : Type*} [AddCommGroup M] (f : J → M) (g : I → Terms J)
    (l : Terms I) : termsEval f (bindTerms l g) = termsEval (fun a => termsEval f (g a)) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨s,a⟩
    change termsEval f (signTerms s (g a) ++ bindTerms l g) = _
    rw [eval_append,eval_sign,ih]
    rfl

private theorem eval_map {I J M : Type*} [AddCommGroup M] (f : J → M) (g : I → J)
    (l : Terms I) : termsEval f (l.map fun t => (t.1,g t.2)) = termsEval (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons t l ih => rcases t with ⟨b,a⟩; simpa only [List.map_cons,termsEval,ih]

private theorem hom_eval {I M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (h : M →+ N) (f : I → M) (l : Terms I) : h (termsEval f l) = termsEval (fun a => h (f a)) l := by
  induction l with
  | nil => exact map_zero h
  | cons t l ih => rcases t with ⟨b,a⟩; cases b <;> simp [termsEval,ih]

private def part {I : Type*} (b : Bool) (l : Terms I) : List I :=
  (l.filter fun t => t.1 == b).map Prod.snd

private theorem eval_parts {I M : Type*} [AddCommGroup M] (f : I → M) (l : Terms I) :
    termsEval f l = ((part true l).map f).sum - ((part false l).map f).sum := by
  induction l with
  | nil => simp [termsEval,part]
  | cons t l ih =>
    rcases t with ⟨b,a⟩
    cases b <;> simp [termsEval,part] at * <;> rw [ih] <;> abel

private theorem eval_of_perm {I M : Type*} [AddCommGroup M] (f : I → M) (l r : Terms I)
    (h : (part true l ++ part false r).Perm (part true r ++ part false l)) :
    termsEval f l = termsEval f r := by
  have e := (h.map f).sum_eq
  simp only [List.map_append,List.sum_append] at e
  rw [eval_parts,eval_parts]
  exact sub_eq_sub_iff_add_eq_add.mpr e

private abbrev Grid (p q k : ℕ) := Fin (k+1) → Fin (p+1) × Fin (q+1)

private instance gridDecEq (p q k : ℕ) : DecidableEq (Grid p q k) := fun f g =>
  decidable_of_iff (List.ofFn f = List.ofFn g) List.ofFn_inj

/-- Positive moves increase the first coordinate. Prepending a second-factor move
crosses all remaining first-factor moves and supplies their parity. -/
private def walksAux : ℕ → ℕ → ℕ → Terms (List Bool)
  | 0,_,_ => []
  | _+1,0,q => [(true,List.replicate q false)]
  | _+1,p+1,0 => [(true,List.replicate (p+1) true)]
  | n+1,p+1,q+1 => ((walksAux n p (q+1)).map fun t => (t.1,true::t.2)) ++
    ((walksAux n (p+1) q).map fun t => (if (p+1)%2 = 0 then t.1 else !t.1,false::t.2))

private def walks (p q : ℕ) := walksAux (p+q+1) p q

private def grids (p q k : ℕ) : Terms (Grid p q k) :=
  (walks p q).map fun t => (t.1,fun i => let w := t.2.take i.val
    (Fin.ofNat (p+1) (w.count true),Fin.ofNat (q+1) (w.count false)))

private def faces (m : ℕ) : Terms (Fin (m+2)) := List.ofFn fun i => (decide (i.val % 2 = 0),i)

private def preFace {p q k : ℕ} (w : Grid p q (k+1)) (i : Fin (k+2)) : Grid p q k :=
  w ∘ i.succAbove
private def postLeft {p q k : ℕ} (i : Fin (p+2)) (w : Grid p q k) : Grid (p+1) q k :=
  fun j => (i.succAbove (w j).1,(w j).2)
private def postRight {p q k : ℕ} (i : Fin (q+2)) (w : Grid p q k) : Grid p (q+1) k :=
  fun j => ((w j).1,i.succAbove (w j).2)

private def facets (p q k : ℕ) : Terms (Grid (p+1) (q+1) k) :=
  bindTerms (grids (p+1) (q+1) (k+1)) fun w => (faces k).map fun t => (t.1,preFace w t.2)

private def factorFacets (p q k : ℕ) : Terms (Grid (p+1) (q+1) k) :=
  (bindTerms (faces p) fun i => (grids p (q+1) k).map fun t => (t.1,postLeft i t.2)) ++
  signTerms (decide ((p+1)%2=0))
    (bindTerms (faces q) fun i => (grids (p+1) q k).map fun t => (t.1,postRight i t.2))

private def cancels (p q k : ℕ) : Prop :=
  (part true (facets p q k) ++ part false (factorFacets p q k)).Perm
    (part true (factorFacets p q k) ++ part false (facets p q k))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem cancels32 : cancels 2 1 4 := by unfold cancels; decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem cancels23 : cancels 1 2 4 := by unfold cancels; decide +kernel

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

private theorem eval_as_sum {I M : Type*} [AddCommGroup M] (f : I → M) (l : Terms I) :
    termsEval f l = (l.map (fun t => if t.1 then f t.2 else -f t.2)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => rcases t with ⟨b,a⟩; simp [termsEval,ih]

private theorem boundary_as_faces {k : ℕ} (s : Simplex (k+1) E) :
    boundary k (unitChain s) = termsEval (fun i => unitChain (simplexFace s i)) (faces k) := by
  rw [eval_as_sum,faces,List.map_ofFn,List.sum_ofFn]
  change boundary k (Finsupp.single s 1) = _
  rw [boundary_single]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,neg_one_pow_eq_ite,Nat.even_iff,one_mul,unitChain]
  by_cases h : i.val % 2 = 0 <;> simp [h,Finsupp.single_neg]

private noncomputable def gridUnit {p q k : ℕ} (s : Simplex p E) (t : Simplex q F)
    (w : Grid p q k) : Chain k (E×F) :=
  unitChain (stair s t (fun j => (w j).1) (fun j => (w j).2))

private noncomputable def gridSimplex {p q : ℕ} (k : ℕ) (s : Simplex p E) (t : Simplex q F) :
    Chain k (E×F) := termsEval (gridUnit s t) (grids p q k)

private noncomputable def cross (p q k : ℕ) : Chain p E →ₗ[ℚ] Chain q F →ₗ[ℚ] Chain k (E×F) :=
  extendProduct (gridSimplex k)

private theorem cross_units {p q k : ℕ} (s : Simplex p E) (t : Simplex q F) :
    cross p q k (unitChain s) (unitChain t) = gridSimplex k s t := by
  simp [cross,unitChain,extendProduct_single]

private theorem facets_eval {p q k : ℕ} (s : Simplex (p+1) E) (t : Simplex (q+1) F) :
    boundary k (gridSimplex (k+1) s t) = termsEval (gridUnit s t) (facets p q k) := by
  unfold gridSimplex facets
  rw [eval_bind,← LinearMap.toAddMonoidHom_coe,hom_eval]
  apply congrArg (fun f => termsEval f _)
  funext w
  rw [eval_map]
  change boundary k (unitChain _) = _
  rw [boundary_as_faces]
  apply congrArg (fun f => termsEval f _)
  funext i
  rw [face_stair]
  rfl

private theorem leftFacets_eval {p q k : ℕ} (s : Simplex (p+1) E) (t : Simplex (q+1) F) :
    cross p (q+1) k (boundary p (unitChain s)) (unitChain t) =
      termsEval (gridUnit s t)
        (bindTerms (faces p) fun i => (grids p (q+1) k).map fun v => (v.1,postLeft i v.2)) := by
  rw [boundary_as_faces,eval_bind]
  change ((cross p (q+1) k).flip (unitChain t)).toAddMonoidHom _ = _
  rw [hom_eval]
  apply congrArg (fun f => termsEval f _)
  funext i
  rw [eval_map]
  change cross p (q+1) k (unitChain _) (unitChain _) = _
  rw [cross_units]
  apply congrArg (fun f => termsEval f _)
  funext w
  simp only [gridUnit,stair_lface]
  rfl

private theorem rightFacets_eval {p q k : ℕ} (s : Simplex (p+1) E) (t : Simplex (q+1) F) :
    cross (p+1) q k (unitChain s) (boundary q (unitChain t)) =
      termsEval (gridUnit s t)
        (bindTerms (faces q) fun i => (grids (p+1) q k).map fun v => (v.1,postRight i v.2)) := by
  rw [boundary_as_faces,eval_bind]
  change ((cross (p+1) q k) (unitChain s)).toAddMonoidHom _ = _
  rw [hom_eval]
  apply congrArg (fun f => termsEval f _)
  funext i
  rw [eval_map]
  rw [show ((cross (p+1) q k) (unitChain s)).toAddMonoidHom (unitChain (simplexFace t i)) =
    gridSimplex k s (simplexFace t i) from cross_units s _]
  apply congrArg (fun f => termsEval f _)
  funext w
  simp only [gridUnit,stair_rface]
  rfl

private theorem boundary_cross {p q k : ℕ} (cert : cancels p q k) (x : Chain (p+1) E)
    (y : Chain (q+1) F) :
    boundary k (cross (p+1) (q+1) (k+1) x y) =
      cross p (q+1) k (boundary p x) y +
      (if (p+1)%2=0 then (1:ℚ) else -1) • cross (p+1) q k x (boundary q y) := by
  classical
  have basis (s : Simplex (p+1) E) (t : Simplex (q+1) F) :
      boundary k (cross (p+1) (q+1) (k+1) (unitChain s) (unitChain t)) =
      cross p (q+1) k (boundary p (unitChain s)) (unitChain t) +
      (if (p+1)%2=0 then (1:ℚ) else -1) • cross (p+1) q k (unitChain s) (boundary q (unitChain t)) := by
    rw [cross_units,facets_eval,eval_of_perm _ _ _ cert]
    rw [factorFacets,eval_append,eval_sign,← leftFacets_eval,← rightFacets_eval]
    split_ifs <;> simp_all
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb,smul_add]; abel
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp [hc,hd,smul_add]; abel
    | single t b =>
      have hs : Finsupp.single s a = a • unitChain s := by simp [unitChain,Finsupp.smul_single]
      have ht : Finsupp.single t b = b • unitChain t := by simp [unitChain,Finsupp.smul_single]
      rw [hs,ht]
      simp only [map_smul,LinearMap.smul_apply,basis,smul_add,smul_smul]
      congr 2
      ring

private def gridPair {p q k : ℕ} (f : Fin (k+1) → Fin (p+1))
    (g : Fin (k+1) → Fin (q+1)) : Grid p q k := fun i => (f i,g i)

private theorem grids22_list : grids 2 2 4 =
    [(true,gridPair ![0,1,2,2,2] ![0,0,0,1,2]), (false,gridPair ![0,1,1,2,2] ![0,0,1,1,2]),
     (true,gridPair ![0,1,1,1,2] ![0,0,1,2,2]), (true,gridPair ![0,0,1,2,2] ![0,1,1,1,2]),
     (false,gridPair ![0,0,1,1,2] ![0,1,1,2,2]), (true,gridPair ![0,0,0,1,2] ![0,1,2,2,2])] := by
  decide +kernel

private theorem cross22 (x : Chain 2 E) (y : Chain 2 F) : cross 2 2 4 x y = shuffle22 x y := by
  classical
  have h (s : Simplex 2 E) (t : Simplex 2 F) : gridSimplex 4 s t = shuffle22Simplex s t := by
    simp only [gridSimplex, grids22_list, termsEval, gridUnit, gridPair, Bool.false_eq_true,
      if_false, if_true, add_zero, shuffle22Simplex]
    abel
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp [hc,hd]
    | single t b => simp [cross,extendProduct_single,shuffle22_single,h]

private theorem cross_in {p q k : ℕ} {A : Set E} {B : Set F} {x : Chain p E} {y : Chain q F}
    (hx : ChainIn A x) (hy : ChainIn B y) : ChainIn (A ×ˢ B) (cross p q k x y) := by
  apply extendProduct_support _ _ hx hy
  intro s t hs ht
  have support (l : Terms (Grid p q k)) : termsEval (gridUnit s t) l ∈ chainsIn (A ×ˢ B) k := by
    induction l with
    | nil => exact (chainsIn _ _).zero_mem
    | cons v l ih =>
      rcases v with ⟨b,w⟩
      have hw : gridUnit s t w ∈ chainsIn (A ×ˢ B) k := stair_unit_in s t hs ht _ _
      cases b
      · exact (chainsIn _ _).add_mem ((chainsIn _ _).neg_mem hw) ih
      · exact (chainsIn _ _).add_mem hw ih
  exact support _

/-- A supported 3-chain changing the left representative supplies a supported
5-chain changing the product representative. -/
theorem shuffle22_left_boundary {A : Set E} {B : Set F} (a : Chain 3 E) (ha : ChainIn A a)
    (b : twoCycles B) :
    ∃ w : Chain 5 (E×F), ChainIn (A ×ˢ B) w ∧ boundary 4 w = shuffle22 (boundary 2 a) b.val := by
  refine ⟨cross 3 2 5 a b.val, cross_in ha b.property.1, ?_⟩
  rw [boundary_cross cancels32, cross22, (show boundary 1 b.val = 0 from b.property.2)]
  simp

theorem shuffle22_right_boundary {A : Set E} {B : Set F} (a : twoCycles A) (b : Chain 3 F)
    (hb : ChainIn B b) :
    ∃ w : Chain 5 (E×F), ChainIn (A ×ˢ B) w ∧ boundary 4 w = shuffle22 a.val (boundary 2 b) := by
  refine ⟨cross 2 3 5 a.val b, cross_in a.property.1 hb, ?_⟩
  rw [boundary_cross cancels23, (show boundary 1 a.val = 0 from a.property.2),cross22]
  simp

noncomputable def shuffleCycles (A : Set E) (B : Set F) :
    twoCycles A →ₗ[ℚ] twoCycles B →ₗ[ℚ] fourCycles (A ×ˢ B) where
  toFun a := ((shuffle22 a.val).comp (twoCycles B).subtype).codRestrict _ fun b =>
    ⟨chainIn_shuffle22 a.property.1 b.property.1, isCycle_shuffle22 a.property.2 b.property.2⟩
  map_add' a b := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f : Chain 2 F →ₗ[ℚ] Chain 4 (E×F) => f c.val) (map_add shuffle22 a.val b.val)
  map_smul' q a := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f : Chain 2 F →ₗ[ℚ] Chain 4 (E×F) => f c.val) (map_smul shuffle22 q a.val)

private noncomputable def rightLift {A : Set E} (B : Set F) (a : twoCycles A) :
    TwoHomology B →ₗ[ℚ] FourHomology (A ×ˢ B) :=
  (twoBoundaries B).liftQ ((fourCycleClass _).comp (shuffleCycles A B a)) (by
    intro c hc
    obtain ⟨w, hw, he⟩ := (mem_twoBoundaries c).mp hc
    apply (Submodule.Quotient.mk_eq_zero (fourBoundaries _)).mpr
    apply (mem_fourBoundaries _).mpr
    obtain ⟨z, hz, hez⟩ := shuffle22_right_boundary a w hw
    exact ⟨z, hz, hez.trans (congrArg (shuffle22 a.val) he)⟩)

private noncomputable def cycleHomologyCross (A : Set E) (B : Set F) :
    twoCycles A →ₗ[ℚ] TwoHomology B →ₗ[ℚ] FourHomology (A ×ˢ B) where
  toFun := rightLift B
  map_add' a b := by
    apply LinearMap.ext
    intro v
    obtain ⟨c,rfl⟩ := (twoBoundaries B).mkQ_surjective v
    change fourCycleClass _ (shuffleCycles A B (a+b) c) = _ + _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' q a := by
    apply LinearMap.ext
    intro v
    obtain ⟨c,rfl⟩ := (twoBoundaries B).mkQ_surjective v
    change fourCycleClass _ (shuffleCycles A B (q • a) c) = q • _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

/-- The singular homology cross product in bidegree (2,2) on the official
supported chains. -/
noncomputable def twoByTwoHomology (A : Set E) (B : Set F) :
    TwoHomology A →ₗ[ℚ] TwoHomology B →ₗ[ℚ] FourHomology (A ×ˢ B) :=
  (twoBoundaries A).liftQ (cycleHomologyCross A B) (by
    intro a ha
    obtain ⟨w, hw, he⟩ := (mem_twoBoundaries a).mp ha
    apply LinearMap.ext
    intro v
    obtain ⟨b,rfl⟩ := (twoBoundaries B).mkQ_surjective v
    apply (Submodule.Quotient.mk_eq_zero (fourBoundaries _)).mpr
    apply (mem_fourBoundaries _).mpr
    obtain ⟨z,hz,hez⟩ := shuffle22_left_boundary w hw b
    exact ⟨z,hz,hez.trans (congrArg (fun c => shuffle22 c b.val) he)⟩)

theorem twoByTwoHomology_class {A : Set E} {B : Set F} (a : twoCycles A) (b : twoCycles B) :
    twoByTwoHomology A B (twoCycleClass A a) (twoCycleClass B b) =
      fourCycleClass _ (shuffleCycles A B a b) := rfl

open OMA.SegreGeometry in
/-- The quadric class obtained from the input line homology classes is independent
of the singular representatives chosen in either projective-line factor. -/
theorem middleSurfaceCycle_class (a b : twoCycles (planeCoordinates {0,1})) :
    fourCycleClass middleQuadric (middleSurfaceCycle a b) =
      moveFourHomology middleEmbedding (twoByTwoHomology _ _
        (twoCycleClass _ a) (twoCycleClass _ b)) := rfl

end OMA.SegreProducts
