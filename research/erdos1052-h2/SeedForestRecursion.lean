import SeedForestContraction

/-! Expanding simple-prime shifts using their actual prime factors, with a
fuel bound supplied by strict decrease of the primes. Lists of occurrences
record the exact contributions used in the resulting polynomial's degree. -/
namespace Erdos1052SeedRecursion

open Erdos1052SeedForest
open Forest

def pack : List Forest → Forest
  | [] => .unit
  | t::ts => .join t (pack ts)

theorem pack_value (z : ℕ) (ts : List Forest) :
    (pack ts).value z = (ts.map (Forest.value z)).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [pack, Forest.value, ih]

theorem pack_degree (ts : List Forest) :
    (pack ts).degree = (ts.map Forest.degree).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [pack, Forest.degree, ih]

theorem pack_compatible {z : ℕ} (ts : List Forest)
    (h : ∀ s∈ts, s.compatible z) : (pack ts).compatible z := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    exact ⟨h _ (by simp),ih (fun s hm => h s (by simp [hm]))⟩

noncomputable def unroll (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) : ℕ → ℕ → Forest
  | 0, _ => .unit
  | fuel+1, p => .node (c p-2) (k p)
      (pack ((kids p).toList.map (unroll c k kids fuel)))

noncomputable def occurrences (kids : ℕ → Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, p => p :: (kids p).toList.flatMap (occurrences kids fuel)

private theorem mapped_flat_sum (l : List ℕ) (f : ℕ → List ℕ) (k : ℕ → ℕ) :
    ((l.flatMap f).map k).sum = (l.map (fun q => ((f q).map k).sum)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [ih]

theorem occurrence_degree (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) (fuel p : ℕ) :
    (unroll c k kids fuel p).degree = ((occurrences kids fuel p).map k).sum := by
  induction fuel generalizing p with
  | zero => rfl
  | succ f ih =>
    simp only [unroll, Forest.degree, pack_degree, List.map_map, occurrences,
      List.map_cons, List.sum_cons, mapped_flat_sum]
    apply congrArg (k p+·)
    apply congrArg List.sum
    exact List.map_congr_left (fun q _ => ih q)

noncomputable def roots (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) (start : Finset ℕ) : Forest :=
  pack (start.toList.map (fun p => unroll c k kids (p+1) p))

noncomputable def visits (kids : ℕ → Finset ℕ) (start : Finset ℕ) : List ℕ :=
  start.toList.flatMap (fun p => occurrences kids (p+1) p)

theorem roots_degree (c k : ℕ → ℕ) (kids : ℕ → Finset ℕ) (start : Finset ℕ) :
    (roots c k kids start).degree = ((visits kids start).map k).sum := by
  rw [roots, pack_degree, List.map_map, visits, mapped_flat_sum]
  apply congrArg List.sum
  exact List.map_congr_left (fun p _ => occurrence_degree c k kids (p+1) p)

theorem unroll_valid {S : Finset ℕ} {c k : ℕ → ℕ} {kids : ℕ → Finset ℕ} {z : ℕ}
    (split : ∀ p∈S, 2 ≤ c p ∧ p+1=c p*z^(k p)*(∏ q∈kids p,q))
    (child : ∀ p∈S, ∀ q∈kids p, q∈S ∧ q<p)
    (nodeOK : ∀ p∈S, ∀ s : Forest, s.value z=p → s.value 1=1 → p%3=1)
    (fuel p : ℕ) (hp : p∈S) (enough : p<fuel) :
    (unroll c k kids fuel p).value z=p ∧ (unroll c k kids fuel p).compatible z := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    have next (q : ℕ) (h : q∈kids p) := ih q (child p hp q h).1
       (show q < fuel by have := (child p hp q h).2; omega)
    have product : (pack ((kids p).toList.map (unroll c k kids fuel))).value z =
        ∏ q∈kids p,q := by
      rw [pack_value,List.map_map]
      have hmap : (kids p).toList.map (Forest.value z ∘ unroll c k kids fuel) =
          (kids p).toList.map id := List.map_congr_left (fun q h =>
            (next q (Finset.mem_toList.mp h)).1)
      rw [hmap,Finset.prod_map_toList]
      rfl
    have vp : (unroll c k kids (fuel+1) p).value z=p := by
      obtain ⟨lo,eq⟩ := split p hp
      simp only [unroll,Forest.value,product,Nat.sub_add_cancel lo,←eq,Nat.add_sub_cancel]
    refine ⟨vp,?_,?_⟩
    · apply pack_compatible
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (next q (Finset.mem_toList.mp hq)).2
    · intro h
      change (unroll c k kids (fuel+1) p).value z % 3 = 1
      rw [vp]
      exact nodeOK p hp _ vp h

theorem roots_valid {S : Finset ℕ} {c k : ℕ → ℕ} {kids : ℕ → Finset ℕ} {z : ℕ}
    (split : ∀ p∈S, 2 ≤ c p ∧ p+1=c p*z^(k p)*(∏ q∈kids p,q))
    (child : ∀ p∈S, ∀ q∈kids p, q∈S ∧ q<p)
    (nodeOK : ∀ p∈S, ∀ s : Forest, s.value z=p → s.value 1=1 → p%3=1)
    (start : Finset ℕ) (inside : start⊆S) :
    (roots c k kids start).value z=(∏ p∈start,p) ∧
      (roots c k kids start).compatible z := by
  have ok (p : ℕ) (hp : p∈start) :=
    unroll_valid split child nodeOK (p+1) p (inside hp) (by omega)
  constructor
  · rw [roots,pack_value,List.map_map]
    have hmap : start.toList.map (Forest.value z ∘ (fun p => unroll c k kids (p+1) p)) =
        start.toList.map id := List.map_congr_left (fun p hp =>
          (ok p (Finset.mem_toList.mp hp)).1)
    rw [hmap,Finset.prod_map_toList]
    rfl
  · apply pack_compatible
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact (ok p (Finset.mem_toList.mp hp)).2

end Erdos1052SeedRecursion
#print axioms Erdos1052SeedRecursion.roots_degree
#print axioms Erdos1052SeedRecursion.roots_valid
