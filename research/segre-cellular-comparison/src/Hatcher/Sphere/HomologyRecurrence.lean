/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in `LICENSES/Apache-2.0.txt`.
Authors: Jack McCarthy
-/

import Hatcher.Singular.ContractibleAmbientRelative
import Hatcher.Singular.GoodPairPointQuotientHomology
import Hatcher.VanKampen.ConeAttachmentDisk

/-!
# Reduced sphere homology from the retained cone pair

The 4.33.1 port uses the long exact sequence of the pair and the
good-pair quotient comparison to compute the suspension recurrence.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits ZeroObject
open Hatcher.Relative

namespace Hatcher.Sphere
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- Collapsing the base in the cone identifies relative cone homology
with reduced homology of the successor sphere. -/
private noncomputable def relativeConeSphereIso (R : C) (n j : ℕ) :
    (Hatcher.Relative.homologyFunctor R j).obj (sphereConePair.{w} n) ≅
      (Hatcher.Reduced.homologyFunctor.{w} R j).obj (TopCat.sphere.{w} (n+1)) :=
  goodPairRelativeHomologyIsoReducedPointQuotient _ (sphere_cone_geometry n).1 R j ≪≫
    (Hatcher.Reduced.homologyFunctor.{w} R j).mapIso
      (TopCat.isoOfHomeo (sphereConeQuotientHomeomorph.{w} n))

/-- Reduced homology of a positive-dimensional sphere is shifted by suspension.
Its zeroth reduced group vanishes by the terminal sequence of the cone pair. -/
theorem reducedHomology_sphereSucc (R : C) (n : ℕ) :
    (∀ i, Nonempty
      ((Hatcher.Reduced.homologyFunctor.{w} R (i + 1)).obj
          (TopCat.sphere.{w} (n + 1)) ≅
        (Hatcher.Reduced.homologyFunctor.{w} R i).obj
          (TopCat.sphere.{w} n))) ∧
      IsZero ((Hatcher.Reduced.homologyFunctor.{w} R 0).obj
        (TopCat.sphere.{w} (n + 1))) := by
  let P := sphereConePair.{w} n
  let _ : ContractibleSpace P.fst := (sphere_cone_geometry n).2.2.1
  constructor
  · intro i
    exact ⟨(relativeConeSphereIso R n (i+1)).symm ≪≫
      contractibleAmbientRelativeHomologyIso P R (i+1) i rfl⟩
  · obtain ⟨x⟩ := (sphereConeGoodPairData.{w} n).nonempty
    exact (isZero_relativeHomology_zero_of_contractibleAmbient P R x).of_iso
      (relativeConeSphereIso R n 0).symm

end Hatcher.Sphere
