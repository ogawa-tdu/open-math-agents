import OMAReductions.R_wp_hodge_conjecture_R3

/-!
# Principal open neighbourhoods of avoiding hyperplanes

Fix a tuple avoiding the projective set. By the Nullstellensatz the
combined equations contain the entire degree N piece for some N. Keep
the multipliers fixed and take degree N components after varying the
tuple. Evaluation at a common zero then satisfies a linear system whose
matrix is the identity at the initial tuple. Its determinant cuts out
the required principal open neighbourhood.
-/

namespace OMA.HodgeProjection
open OMA.S_wp_hodge_conjecture

/-- The defining equations of a projective set vanish on every nonzero
representative, including one different from the witness in `ProjAlg`. -/
theorem equations_of_mem {n : ℕ} {Y : Set (HSpace n)} {E : Set (MvPolynomial (Fin (n+1)) ℂ)}
    (hh : ∀ f ∈ E, ∃ e : ℕ, f.IsHomogeneous e)
    (hY : ∀ x, x ∈ Y ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ E, MvPolynomial.eval z f = 0)
    {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (hy : projPt z ∈ Y) :
    ∀ f ∈ E, MvPolynomial.eval z f = 0 := by
  obtain ⟨w,_,he,hw⟩ := (hY _).mp hy
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let a := star (z i) / ∑ j, z j * star (z j)
  let b := star (w i) / ∑ j, w j * star (w j)
  have ha : a ≠ 0 := by
    apply div_ne_zero (by simpa using hi)
    have hpos : 0 < ∑ j, Complex.normSq (z j) :=
      Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩
    simpa only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,
      ne_eq,Complex.ofReal_eq_zero] using hpos.ne'
  have hz' (j) : z j = (b / a) * w j := by
    rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm b]
    simpa only [projPt,a,b,mul_div_assoc] using congrFun he.symm (j,i)
  intro f hf
  obtain ⟨e,he'⟩ := hh f hf
  calc
    MvPolynomial.eval z f = (b / a)^e * MvPolynomial.eval w f := by
      rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdeg : ∑ j ∈ d.support, d j = e := by
        simpa only [Finsupp.weight_apply,Pi.one_apply,smul_eq_mul,mul_one,Finsupp.sum]
          using he' (MvPolynomial.mem_support_iff.mp hd)
      simp only [hz',mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hdeg]
      ac_rfl
    _ = 0 := by rw [hw f hf,mul_zero]

end OMA.HodgeProjection

namespace OMA.HodgeProjection
open MvPolynomial

/-- If the only possible common zero of an ideal is the origin, the ideal
contains an entire homogeneous piece. The ideal need not be homogeneous. -/
theorem high_degree {σ : Type} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
    (h : ∀ z : σ → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) → z = 0) :
    ∃ N : ℕ, ∀ f : MvPolynomial σ ℂ, f.IsHomogeneous N → f ∈ I := by
  classical
  have powers (i : σ) : ∃ m : ℕ, X i ^ m ∈ I := by
    change X i ∈ I.radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    intro z hz
    rw [aeval_X, h z hz]
    rfl
  choose m hm using powers
  refine ⟨(∑ i, m i) + 1, ?_⟩
  intro f hf
  rw [f.as_sum]
  apply I.sum_mem
  intro d hd
  have deg : d.degree = (∑ i, m i) + 1 :=
    by_contra fun hne => mem_support_iff.mp hd (hf.coeff_eq_zero hne)
  rw [Finsupp.degree_eq_sum] at deg
  have big : ∃ i, m i ≤ d i := by
    by_contra! hlt
    have : (∑ i, d i) ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => (hlt i).le
    omega
  obtain ⟨i,hi⟩ := big
  refine I.mem_of_dvd ?_ (hm i)
  rw [X_pow_eq_monomial, monomial_dvd_monomial]
  exact ⟨Or.inr (Finsupp.single_le_iff.mpr hi), one_dvd _⟩

end OMA.HodgeProjection

namespace OMA.HodgeProjection
open scoped Matrix

/-- The determinant of the linear system at the variable hyperplanes.
At the original tuple its matrix is the identity. -/
theorem determinant_certificate {α ι : Type} [Fintype α] [Fintype ι]
    (L₀ : α → ℂ) (A : ι → α → ι → ℂ) :
    ∃ p : MvPolynomial α ℂ, MvPolynomial.eval L₀ p = 1 ∧
      ∀ L : α → ℂ, MvPolynomial.eval L p ≠ 0 → ∀ v : ι → ℂ,
        (∀ s, v s = ∑ a, (L₀ a - L a) * ∑ t, A s a t * v t) → v = 0 := by
  classical
  let M : Matrix ι ι (MvPolynomial α ℂ) := 1 - Matrix.of fun s t =>
    ∑ a, (MvPolynomial.C (L₀ a) - MvPolynomial.X a) * MvPolynomial.C (A s a t)
  let B (L : α → ℂ) : Matrix ι ι ℂ := Matrix.of fun s t =>
    ∑ a, (L₀ a - L a) * A s a t
  have eval_det (L : α → ℂ) : MvPolynomial.eval L M.det = (1 - B L).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext s t
    change MvPolynomial.eval L (M s t) = (1 - B L) s t
    simp [M, B, Matrix.one_apply, apply_ite]
  refine ⟨M.det, ?_, ?_⟩
  · have h : B L₀ = 0 := by ext s t; simp [B]
    rw [eval_det, h, sub_zero, Matrix.det_one]
  intro L hL v hv
  rw [eval_det] at hL
  apply Matrix.mulVec_injective_of_det_ne_zero hL
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  funext s
  refine (hv s).trans ?_
  simp only [B, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end OMA.HodgeProjection

namespace OMA.HodgeProjection
open MvPolynomial

/-- A bad pair makes evaluation on degree N satisfy a finite linear system.
If the determinant is nonzero, all degree N values vanish, including each
coordinate raised to the power N. -/
theorem family_certificate {σ α : Type} [Fintype σ] [Fintype α]
    (N : ℕ) (L₀ : α → ℂ) (bad : (α → ℂ) → (σ → ℂ) → Prop)
    (step : ∀ f : homogeneousSubmodule σ ℂ N, ∃ g : α → homogeneousSubmodule σ ℂ N,
      ∀ L z, bad L z → eval z f.val = ∑ a, (L₀ a - L a) * eval z (g a).val) :
    ∃ p : MvPolynomial α ℂ, eval L₀ p = 1 ∧
      ∀ L, eval L p ≠ 0 → ∀ z, bad L z → z = 0 := by
  classical
  let V := homogeneousSubmodule σ ℂ N
  have : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ ℂ N)
  let b := Module.finBasis ℂ V
  have expansion (z : σ → ℂ) (f : V) :
      eval z f.val = ∑ t, b.repr f t * eval z (b t).val := by
    have h := congrArg (fun q : V => eval z q.val) (b.sum_repr f)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
      smul_eq_C_mul, map_mul, eval_C] using h.symm
  choose g hg using fun s => step (b s)
  obtain ⟨p, hp, h⟩ := determinant_certificate L₀ (fun s a t => b.repr (g s a) t)
  refine ⟨p, hp, ?_⟩
  intro L hL z hz
  have hv : (fun t => eval z (b t).val) = 0 := by
    apply h L hL
    intro s
    rw [hg s L z hz]
    exact Finset.sum_congr rfl fun a _ => congrArg ((L₀ a - L a) * ·) (expansion z (g s a))
  have zero (f : V) : eval z f.val = 0 := by
    rw [expansion]
    exact Finset.sum_eq_zero fun t _ => by rw [congrFun hv t, Pi.zero_apply, mul_zero]
  funext i
  have hi : z i ^ N = 0 := by
    simpa using zero ⟨X i ^ N, isHomogeneous_X_pow i N⟩
  exact by_contra fun hn => pow_ne_zero N hn hi

end OMA.HodgeProjection

namespace OMA.HodgeProjection
open MvPolynomial
noncomputable section

variable {σ τ : Type} [Fintype σ]

def form (L : τ × σ → ℂ) (j : τ) : MvPolynomial σ ℂ :=
  ∑ i, C (L (j,i)) * X i

theorem form_eval (L : τ × σ → ℂ) (j : τ) (z : σ → ℂ) :
    eval z (form L j) = ∑ i, L (j,i) * z i := by
  simp [form]

/-- The ideal cuts out the affine cone and the hyperplane equations. -/
def sectionIdeal (E : Set (MvPolynomial σ ℂ)) (L : τ × σ → ℂ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (E ∪ Set.range (form L))

theorem section_component {E : Set (MvPolynomial σ ℂ)} {L : τ × σ → ℂ}
    (hh : ∀ f ∈ E, ∃ e : ℕ, f.IsHomogeneous e)
    {q : MvPolynomial σ ℂ} (hq : q ∈ sectionIdeal E L) (N : ℕ) :
    homogeneousComponent N q ∈ sectionIdeal E L := by
  let : GradedAlgebra (homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
  refine homogeneousComponent_mem_of_mem ?_ hq N
  apply Ideal.homogeneous_span
  rintro f (hf | ⟨j,rfl⟩)
  · exact hh f hf
  · refine ⟨1, ?_⟩
    apply IsHomogeneous.sum
    intro i _
    exact (isHomogeneous_C σ (L (j,i))).mul (isHomogeneous_X ℂ i)

theorem section_vanish {E : Set (MvPolynomial σ ℂ)} {L : τ × σ → ℂ} {z : σ → ℂ}
    (hz : ∀ f ∈ E, eval z f = 0) (hl : ∀ j, (∑ i, L (j,i) * z i) = 0) :
    sectionIdeal E L ≤ RingHom.ker (eval z) := by
  apply Ideal.span_le.mpr
  rintro f (hf | ⟨j,rfl⟩)
  · exact RingHom.mem_ker.mpr (hz f hf)
  · exact RingHom.mem_ker.mpr ((form_eval _ _ _).trans (hl j))

variable [Fintype τ]

/-- Keep the multipliers of the original linear forms fixed. The error
after changing the coefficients is linear in the parameter differences. -/
theorem variation (E : Set (MvPolynomial σ ℂ)) (L₀ : τ × σ → ℂ)
    (f : MvPolynomial σ ℂ) (hf : f ∈ sectionIdeal E L₀) :
    ∃ u : τ × σ → MvPolynomial σ ℂ, ∀ L : τ × σ → ℂ,
      f - ∑ a, (L₀ a - L a) • u a ∈ sectionIdeal E L := by
  rw [sectionIdeal,Ideal.span_union,Submodule.mem_sup] at hf
  obtain ⟨y,hy,w,hw,he⟩ := hf
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  refine ⟨fun a => c a.1 * X a.2,?_⟩
  intro L
  have diff : (∑ a : τ × σ, (L₀ a - L a) • (c a.1 * X a.2)) =
      (∑ j, c j * form L₀ j) - ∑ j, c j * form L j := by
    rw [Fintype.sum_prod_type,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [form,form,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,map_sub]
    ring
  rw [diff,hc,← he,add_sub_assoc,sub_sub_cancel,sectionIdeal,Ideal.span_union]
  exact Submodule.mem_sup.mpr ⟨y,hy,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

/-- Project to the fixed degree only after taking the difference.
Homogeneity of the new ideal keeps the projected error in its kernel. -/
theorem degree_step (E : Set (MvPolynomial σ ℂ)) (L₀ : τ × σ → ℂ)
    (hh : ∀ f ∈ E, ∃ e : ℕ, f.IsHomogeneous e)
    (N : ℕ) (f : homogeneousSubmodule σ ℂ N) (hf : f.val ∈ sectionIdeal E L₀) :
    ∃ g : τ × σ → homogeneousSubmodule σ ℂ N, ∀ (L : τ × σ → ℂ) (z : σ → ℂ),
      (∀ q ∈ E, eval z q = 0) → (∀ j, (∑ i, L (j,i) * z i) = 0) →
      eval z f.val = ∑ a, (L₀ a - L a) * eval z (g a).val := by
  obtain ⟨u,hu⟩ := variation E L₀ _ hf
  refine ⟨fun a => ⟨_,homogeneousComponent_mem N (u a)⟩,?_⟩
  intro L z hz hl
  have h := section_component hh (hu L) N
  have he := RingHom.mem_ker.mp (section_vanish hz hl h)
  rw [map_sub,homogeneousComponent_eq_self f.property,map_sum,map_sub,sub_eq_zero] at he
  simpa only [map_sum,smul_eq_C_mul,homogeneousComponent_C_mul,eval_C,map_mul] using he

end
end OMA.HodgeProjection

namespace OMA.HodgeProjection
open OMA.S_wp_hodge_conjecture MvPolynomial

/-- Any given good tuple has a principal open neighbourhood of good tuples.
The defining polynomial is normalized to one at the given tuple. -/
theorem avoidance_at {n k : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (L₀ : Fin (k+1) × Fin (n+1) → ℂ)
    (h₀ : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, eval L₀ p = 1 ∧
      ∀ L : Fin (k+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ j, (∑ i, L (j,i) * z i) ≠ 0 := by
  obtain ⟨E,hh,hE⟩ := hY
  have cone : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ sectionIdeal E L₀, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    have hy : projPt z ∈ Y := (hE _).mpr ⟨z,hn,rfl,fun f hf =>
      hz f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    exact hj ((form_eval L₀ j z).symm.trans
      (hz (form L₀ j) (Ideal.subset_span (Or.inr ⟨j,rfl⟩))))
  obtain ⟨N,hN⟩ := high_degree _ cone
  let bad := fun (L : Fin (k+1) × Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ) =>
    (∀ f ∈ E, eval z f = 0) ∧ ∀ j, (∑ i, L (j,i) * z i) = 0
  have step (f : homogeneousSubmodule (Fin (n+1)) ℂ N) :
      ∃ g : Fin (k+1) × Fin (n+1) → homogeneousSubmodule (Fin (n+1)) ℂ N,
        ∀ L z, bad L z → eval z f.val = ∑ a, (L₀ a - L a) * eval z (g a).val := by
    obtain ⟨g,hg⟩ := degree_step E L₀ hh N f (hN _ f.property)
    exact ⟨g,fun L z h => hg L z h.1 h.2⟩
  obtain ⟨p,hp,h⟩ := family_certificate N L₀ bad step
  refine ⟨p,hp,?_⟩
  intro L hL z hn hy
  by_contra! he
  exact hn (h L hL z ⟨equations_of_mem hh hE hn hy,he⟩)

end OMA.HodgeProjection

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3.H1 := by
  rintro n k Y ⟨hY,L,hL⟩
  obtain ⟨p,hp,h⟩ := OMA.HodgeProjection.avoidance_at (k := k) hY (Function.uncurry L) hL
  refine ⟨p,?_,h⟩
  intro hzero
  rw [hzero,map_zero] at hp
  exact zero_ne_one hp
