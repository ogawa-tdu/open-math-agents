import HodgeFermatPlanes
import HodgeFermatPlaneGram
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Coordinate minors for the Fermat plane incidence table

Substituting one parametrization in the other plane's three equations gives a
three-by-three matrix. Its minors can be tested exactly in the ring of Eisenstein
integers. The numerical convention is that of Yang–Yu, Lemma 6.2: affine
intersection dimensions zero, one, two and three correspond respectively to
intersection numbers zero, one, minus one and three.
-/

namespace OMA.FermatFourfold

def firstSlot (k : Fin 3) : Fin 6 := ![0, 2, 4] k
def secondSlot (k : Fin 3) : Fin 6 := ![1, 3, 5] k

/-- The coordinate of the `k`th basis vector of plane `i` at position `s`. -/
def planeBasisEntry {R : Type*} [CommRing R] (ζ : R) (i : Fin 21)
    (s : Fin 6) (k : Fin 3) : R :=
  let (order, phase) := yangYuCoordinates i
  if s = order (firstSlot k) then 1
  else if s = order (secondSlot k) then -(ζ ^ (phase k).val)
  else 0

/-- The equations of plane `j` evaluated on a basis for plane `i`. -/
def planeRestriction {R : Type*} [CommRing R] (ζ : R) (i j : Fin 21) :
    Matrix (Fin 3) (Fin 3) R := Matrix.of fun r k ↦
  let (order, phase) := yangYuCoordinates j
  ζ ^ (phase r).val * planeBasisEntry ζ i (order (firstSlot r)) k +
    planeBasisEntry ζ i (order (secondSlot r)) k

private def detThree {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 -
    A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
    A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private theorem detThree_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    detThree A = A.det := (Matrix.det_fin_three A).symm

/-- Cyclically consecutive rows and columns include all nine two-by-two minors up to sign. -/
def minorTwo {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (r c : Fin 3) : R :=
  A r c * A (r + 1) (c + 1) - A r (c + 1) * A (r + 1) c

private def hasNonzeroEntry {R : Type*} [Zero R] [DecidableEq R]
    (value : Fin 3 → Fin 3 → R) : Bool :=
  (List.finRange 3).any fun r ↦ (List.finRange 3).any fun c ↦ decide (value r c ≠ 0)

/-- Apply the numerical intersection rule to the pattern of nonzero minors. -/
def incidenceFromMinors {R : Type*} [CommRing R] [DecidableEq R]
    (A : Matrix (Fin 3) (Fin 3) R) : ℤ :=
  if detThree A ≠ 0 then 0
  else if hasNonzeroEntry (minorTwo A) then 1
  else if hasNonzeroEntry (fun r c ↦ A r c) then -1
  else 3

open scoped Classical in
theorem incidenceFromMinors_eq {R : Type*} [CommRing R] [DecidableEq R]
    (A : Matrix (Fin 3) (Fin 3) R) : incidenceFromMinors A =
      (if A.det ≠ 0 then 0 else if ∃ r c, minorTwo A r c ≠ 0 then 1
        else if ∃ r c, A r c ≠ 0 then -1 else 3 : ℤ) := by
  classical
  simp [incidenceFromMinors, detThree_eq_det, hasNonzeroEntry, List.any_eq_true]

/-- Exact arithmetic with the relation `ζ² = -1 - ζ`. -/
abbrev EisensteinInteger := QuadraticAlgebra ℤ (-1) (-1)

private theorem map_planeRestriction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ζ : R) (i j : Fin 21) :
    (planeRestriction ζ i j).map f = planeRestriction (f ζ) i j := by
  ext r c
  simp [planeRestriction, planeBasisEntry, apply_ite f]

private theorem incidenceFromMinors_map {R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq R] [DecidableEq S] (f : R →+* S) (hf : Function.Injective f)
    (A : Matrix (Fin 3) (Fin 3) R) :
    incidenceFromMinors (A.map f) = incidenceFromMinors A := by
  have hdet : detThree (A.map f) = f (detThree A) := by simp [detThree]
  have htwo (r c : Fin 3) : minorTwo (A.map f) r c = f (minorTwo A r c) := by
    simp [minorTwo]
  have hne (x : R) : f x ≠ 0 ↔ x ≠ 0 := by
    rw [← map_zero f]
    exact hf.ne_iff
  have congr_nonzero (u : Fin 3 → Fin 3 → S) (v : Fin 3 → Fin 3 → R)
      (h : ∀ r c, u r c ≠ 0 ↔ v r c ≠ 0) : hasNonzeroEntry u = hasNonzeroEntry v := by
    unfold hasNonzeroEntry
    apply congrArg (List.any (List.finRange 3))
    funext r
    apply congrArg (List.any (List.finRange 3))
    funext c
    by_cases hu : u r c ≠ 0
    · simp [hu, (h r c).mp hu]
    · have hv := mt (h r c).mpr hu
      simp [hu, hv]
  have hminor := congr_nonzero (minorTwo (A.map f)) (minorTwo A)
    (fun r c ↦ by rw [htwo]; exact hne _)
  have hentry := congr_nonzero (fun r c ↦ (A.map f) r c) (fun r c ↦ A r c)
    (fun r c ↦ hne _)
  simp only [incidenceFromMinors, hdet, hne, hminor, hentry]

private theorem eisenstein_injective (f : EisensteinInteger →ₐ[ℤ] ℂ) :
    Function.Injective f := by
  have ker (x : EisensteinInteger) (hx : f x = 0) : x = 0 := by
    have hc : algebraMap ℤ ℂ (QuadraticAlgebra.norm x) = 0 := by
      rw [← f.commutes, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hx, zero_mul]
    change ((QuadraticAlgebra.norm x : ℤ) : ℂ) = 0 at hc
    have hn : QuadraticAlgebra.norm x = 0 := by exact_mod_cast hc
    rw [QuadraticAlgebra.norm_def] at hn
    apply QuadraticAlgebra.ext
    · change x.re = 0
      by_contra h
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x.re - 2 * x.im)]
    · change x.im = 0
      by_contra h
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x.im - 2 * x.re)]
  intro x y he
  exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub, he, sub_self]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- All 441 entries of (A.2) follow the minor rule for the coordinates in (A.1). -/
theorem yangYu_incidence_from_minors : ∀ i j : Fin 21,
    incidenceFromMinors (planeRestriction (QuadraticAlgebra.omega : EisensteinInteger) i j) =
      planeGram i j := by
  intro i
  fin_cases i <;> decide

/-- Specializing an Eisenstein matrix at either primitive cube root preserves
its minor test. The compatibility premise identifies the specialized matrix. -/
theorem incidenceFromMinors_specialize (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (M : Matrix (Fin 3) (Fin 3) EisensteinInteger) (N : Matrix (Fin 3) (Fin 3) ℂ)
    (hmap : ∀ f : EisensteinInteger →ₐ[ℤ] ℂ, f QuadraticAlgebra.omega = ζ →
      M.map f.toRingHom = N) : incidenceFromMinors N = incidenceFromMinors M := by
  let f : EisensteinInteger →ₐ[ℤ] ℂ :=
    QuadraticAlgebra.lift ⟨ζ, by
      change ζ * ζ = (-1 : ℤ) • (1 : ℂ) + (-1 : ℤ) • ζ
      simp only [neg_smul, one_smul]
      linear_combination hζ⟩
  have homega : f (QuadraticAlgebra.omega : EisensteinInteger) = ζ := by
    simp [f, QuadraticAlgebra.lift, QuadraticAlgebra.omega]
  rw [← hmap f homega]
  exact incidenceFromMinors_map f.toRingHom (eisenstein_injective f) _

/-- The same test on the actual complex coefficients, for either primitive cube root. -/
theorem yangYu_complex_incidence (ζ : ℂ) (hζ : ζ ^ 2 + ζ + 1 = 0) (i j : Fin 21) :
    incidenceFromMinors (planeRestriction ζ i j) = planeGram i j := by
  refine (incidenceFromMinors_specialize ζ hζ _ _ ?_).trans (yangYu_incidence_from_minors i j)
  intro f hf
  exact (map_planeRestriction f.toRingHom _ i j).trans (congrArg (fun z ↦ planeRestriction z i j) hf)

end OMA.FermatFourfold
