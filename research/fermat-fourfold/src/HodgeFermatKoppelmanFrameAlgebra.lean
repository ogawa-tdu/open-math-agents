import HodgeFermatKoppelmanFlux

/-! Orientation of the complementary tangent triples used for the cutoff flux. -/
namespace OMA.FermatFourfold.Pham.KoppelmanOff
open Martinelli
noncomputable section

theorem fluxTriple_removeNth (T : V [⋀^Fin 3]→L[ℝ] ℂ) (L : V ≃L[ℂ] V) (i : Fin 4) :
    T (fluxTriple L i) = (-1 : ℂ)^i.val * T (i.removeNth (fun j => L.symm (Pi.single j 1))) := by
  let e (j : Fin 4) : V := L.symm (Pi.single j 1)
  have evenCase (j : Fin 4) (h : fluxTriple L j = j.removeNth e) :
      T (fluxTriple L j) = T (j.removeNth e) := congrArg T h
  have oddCase (j : Fin 4) (h : fluxTriple L j = j.removeNth e ∘ Equiv.swap (1 : Fin 3) 2) :
      T (fluxTriple L j) = - T (j.removeNth e) := by
    rw [h]
    exact T.toAlternatingMap.map_swap _ (by decide)
  fin_cases i
  · simpa [e] using evenCase 0 (by funext j; fin_cases j <;> rfl)
  · simpa [e] using oddCase 1 (by funext j; fin_cases j <;> rfl)
  · simpa [e] using evenCase 2 (by funext j; fin_cases j <;> rfl)
  · simpa [e, pow_succ] using oddCase 3 (by funext j; fin_cases j <;> rfl)

end
end OMA.FermatFourfold.Pham.KoppelmanOff
