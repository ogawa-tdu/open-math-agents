import HPLIncidence
import HPLNull

/-! For a C¹ family of surjective linear maps with target dimension
larger than the base dimension, almost every parameter avoids all kernels. -/

noncomputable section
namespace OMA.HodgeLelong
open MeasureTheory Set TopologicalSpace

theorem volume_exists_of_locally_null {X A : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasureSpace A] {U : Set X} {P : X → A → Prop}
    (h : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      volume {a : A | ∃ y ∈ V, P y a} = 0) :
    volume {a : A | ∃ y ∈ U, P y a} = 0 := by
  choose V op mem z using fun x : U => h x x.property
  have cover : U ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨r,hr,sub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V op cover
  have null : volume (⋃ i ∈ r, {a : A | ∃ y ∈ V i, P y a}) = 0 :=
    (measure_biUnion_null_iff hr).mpr fun i _ => z i
  refine measure_mono_null ?_ null
  rintro a ⟨y,hy,h⟩
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (sub hy)
  exact mem_iUnion₂.mpr ⟨i,hi,y,hyi,h⟩

variable {E A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set E} {J : E → A →L[ℝ] B}

theorem incidence_null (ho : IsOpen U) (hj : ContDiffOn ℝ 1 J U)
    (dim : Module.finrank ℝ E < Module.finrank ℝ B)
    (hs : ∀ x ∈ U, Function.Surjective (J x)) :
    volume {a : A | ∃ y ∈ U, J y a = 0} = 0 := by
  refine volume_exists_of_locally_null (P := fun y a => J y a = 0) fun x hx => ?_
  obtain ⟨V,op,mem,f,hf,onto,lt⟩ := incidence_chart ho hj dim x hx (hs x hx)
  refine ⟨V,op,mem,measure_mono_null ?_
    (volume_image_of_lt (f := f) (s := {u | u.1 ∈ V}) hf lt)⟩
  rintro a ⟨y,hy,ha⟩
  obtain ⟨k,hk⟩ := onto y hy a ha
  exact ⟨(y,k),hy,hk⟩

end OMA.HodgeLelong
