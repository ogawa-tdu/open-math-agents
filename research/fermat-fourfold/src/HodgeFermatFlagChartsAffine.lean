import HodgeFermatPhamChart
import HodgeFermatLinePurity

/-! Normal coordinates for the Fermat fibre split into a leading block
and a normal block. Near the zero section a single continuous cube root
identifies the hypersurface with the trivial normal bundle. -/
namespace OMA.FermatFourfold.Pham.Flag

open CategoryTheory OMA.SingularComparison AffineSkeleton
noncomputable section

abbrev Vec (j : ℕ) := Fin j → ℂ
def mass {j : ℕ} (u : Vec j) : ℂ := ∑ i, u i ^ 3
abbrev Split (j k : ℕ) := {p : Vec j × Vec k // mass p.1 + mass p.2 = 1}

def indices (j k : ℕ) (h : j+k=5) : Fin j ⊕ Fin k ≃ Fin 5 :=
  finSumFinEquiv.trans (finCongr h)

def grouping (j k : ℕ) (h : j+k=5) : Fibre 5 ≃ₜ Split j k := by
  let e := indices j k h
  let cut (z : Vec 5) := (fun i : Fin j => z (e (.inl i)), fun i : Fin k => z (e (.inr i)))
  let join (p : Vec j × Vec k) (i : Fin 5) : ℂ := Sum.elim p.1 p.2 (e.symm i)
  have cut_join (p : Vec j × Vec k) : cut (join p) = p := by
    apply Prod.ext <;> funext i <;> simp [cut,join]
  have join_cut (z : Vec 5) : join (cut z) = z := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp [cut,join]
  have hm (z : Vec 5) : mass (cut z).1 + mass (cut z).2 = mass z := by
    have he := e.sum_comp (fun i => z i^3)
    rw [Fintype.sum_sum_type] at he
    exact he
  refine
    { toFun := fun z => ⟨cut z.val,(hm _).trans z.property⟩
      invFun := fun p => ⟨join p.val,?_⟩
      left_inv := fun z => Subtype.ext (join_cut _)
      right_inv := fun p => Subtype.ext (cut_join _)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change mass (join p.val) = 1
    rw [← hm,cut_join]
    exact p.property
  · apply Continuous.subtype_mk
    exact (continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val).prodMk
      (continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous fun x : Split j k => Sum.elim x.val.1 x.val.2 (e.symm i)
    cases e.symm i with
    | inl a => exact (continuous_apply a).comp (continuous_fst.comp continuous_subtype_val)
    | inr b => exact (continuous_apply b).comp (continuous_snd.comp continuous_subtype_val)

theorem grouping_normal (j k : ℕ) (h : j+k=5) (z : Fibre 5) (i : Fin k) :
    (grouping j k h z).val.2 i = z.val (indices j k h (.inr i)) := rfl

private def normalOK {k : ℕ} (w : Vec k) := 0 < (1-mass w).re
private def root {k : ℕ} (w : Vec k) : ℂ := (1-mass w)^((3:ℂ)⁻¹)

private theorem root_cube {k : ℕ} (w : Vec k) : root w^3 = 1-mass w :=
  Complex.cpow_nat_inv_pow _ (by decide : (3:ℕ) ≠ 0)

private theorem root_ne {k : ℕ} {w : Vec k} (hw : normalOK w) : root w ≠ 0 := by
  intro hz
  have e := root_cube w
  rw [hz,zero_pow (by decide : 3 ≠ 0)] at e
  change 0 < (1-mass w).re at hw
  simp [← e] at hw

private theorem mass_cont {k : ℕ} : Continuous (mass (j := k)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 3

private theorem normalOK_open {k : ℕ} : IsOpen {w : Vec k | normalOK w} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.sub mass_cont))

private theorem root_contAt {k : ℕ} {w : Vec k} (hw : normalOK w) : ContinuousAt root w :=
  (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hw.le) (by norm_num : 0 < ((3:ℂ)⁻¹).re)).comp
    (f := fun w : Vec k => 1-mass w) (continuous_const.sub mass_cont).continuousAt

def offSplit (j k : ℕ) : Set (Split j k) := {p | p.val.2 ≠ 0}
private def source (j k : ℕ) : Set (Split j k) := {p | normalOK p.val.2}
private def target (j k : ℕ) : Set (Fibre j × Vec k) := {p | normalOK p.2}

private def chart (j k : ℕ) : source j k ≃ₜ target j k := by
  let f (p : source j k) : Fibre j := ⟨fun i => p.val.val.1 i / root p.val.val.2,by
    simp only [div_pow,← Finset.sum_div,root_cube]
    apply (div_eq_one_iff_eq (by rw [← root_cube]; exact pow_ne_zero _ (root_ne p.property))).mpr
    change mass p.val.val.1 = 1 - mass p.val.val.2
    linear_combination p.val.property⟩
  let g (p : target j k) : Split j k := ⟨(fun i => p.val.1.val i * root p.val.2,p.val.2),by
    simp only [mass,mul_pow,← Finset.sum_mul,root_cube,p.val.1.property,one_mul]
    ring⟩
  refine
    { toFun := fun p => ⟨(f p,p.val.val.2),p.property⟩
      invFun := fun p => ⟨g p,p.property⟩
      left_inv := ?_, right_inv := ?_
      continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    swap
    · rfl
    funext i
    exact div_mul_cancel₀ _ (root_ne p.property)
  · intro p
    apply Subtype.ext
    apply Prod.ext
    swap
    · rfl
    apply Subtype.ext
    funext i
    exact mul_div_cancel_right₀ _ (root_ne p.property)
  · have h := continuous_subtype_val.comp (continuous_subtype_val (p := (· ∈ source j k)))
    have h2 := continuous_snd.comp h
    have hr : Continuous (fun p : source j k => root p.val.val.2) :=
      continuous_iff_continuousAt.mpr fun p => (root_contAt p.property).comp
        (f := fun x : source j k => x.val.val.2) h2.continuousAt
    apply Continuous.subtype_mk
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) h2
    exact ((continuous_apply i).comp (continuous_fst.comp h)).div hr fun p => root_ne p.property
  · have h := continuous_subtype_val (p := (· ∈ target j k))
    have h2 := continuous_snd.comp h
    have hr : Continuous (fun p : target j k => root p.val.2) :=
      continuous_iff_continuousAt.mpr fun p => (root_contAt p.property).comp
        (f := fun x : target j k => x.val.2) h2.continuousAt
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine Continuous.prodMk (continuous_pi fun i => ?_) h2
    exact ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp h))).mul hr

theorem offSplit_open (j k : ℕ) : IsOpen (offSplit j k) :=
  isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val)

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Limits.HasCoproducts.{0} C]

def splitFlatIsoWith (M : C) (j k n : ℕ) :
    (Hatcher.Relative.homologyFunctor M n).obj (TopPair.ofSubset (X := TopCat.of (Split j k)) (offSplit j k)) ≅
    (Hatcher.Relative.homologyFunctor M n).obj (LinePurity.flatPair (Fibre j) k) := by
  have hz : normalOK (0 : Vec k) := by simp [normalOK,mass]
  apply LinePurity.chartHomologyIsoWith M (offSplit_open j k)
    (normalOK_open.preimage (continuous_snd.comp continuous_subtype_val)) _
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)
    (normalOK_open.preimage continuous_snd) _ (chart j k) (fun _ => Iff.rfl) n
  · intro p hp
    have e : p.val.2 = 0 := by simpa [offSplit] using hp
    change normalOK p.val.2
    rwa [e]
  · intro p hp
    have e : p.2 = 0 := by simpa [LinePurity.offSection] using hp
    change normalOK p.2
    rwa [e]

abbrev splitFlatIso (j k n : ℕ) := splitFlatIsoWith coeff j k n

end
end OMA.FermatFourfold.Pham.Flag
