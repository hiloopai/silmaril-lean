module

import Silmaril.SSA.ScriptOffers.Thms

/-! Public clients for the marked-feedback argument in Neel Krishnaswami’s §4.15. -/

namespace SSA.Designated.SC.Std.ScriptOffers.Client

open ScriptLimit Nom Pool
open scoped ProdAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)

variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Type}
  [Nominal A X] [Nominal A Y] [Nominal A Z]
  {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)}
  {sc : Finset A} {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ)

include sq in
/-- The original condition on the entire input implies the static
condition on its continuation. See `Detached` for a strict separation. -/
theorem of_kept_names (keep : KeepsNames sc J τ) {x : X} {p : Owned A} (mem : (x, p) ∈ J) :
    Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x) := by
  intro π fix
  have base : ∀ i ∈ sc, π i = i := fun i hi => fix i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  rw [sq.left.dagger π base, (supports_iff_supp.mpr (keep x p mem)) π fix]

include sq in
/-- Check just the publicly exposed inputs on traces using a
prescribed infinite set for new names. -/
theorem from_disclosures {U : Set A} (many : U.Infinite)
    (expose : ∀ (v : Site E X), Entry sc J d τ v → Pending c v →
      ∀ n (r : Batch v c n), r.delayed → (∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U) →
        ∀ i t x p o, (r.word.line i).label = .cont t (.inr x) p o →
          supp x ⊆ (r.script τ).seen v.names (i+1)) :
    Plan (E := E) sc J c d τ (fun _ => True) (fun _ => Pending c) := by
  apply Contacts.plan sq
  exact contacts_of_late sq fun v e h n =>
    ⟨n, le_rfl, U, many, fun r delay bound => r.exposed_of_input sq.left e.base (expose v e h n r delay bound)⟩

include sq in
/-- At an actual feedback, answer the offer, land, and recover the
same source input up to this reply's permutation. All live selected
children persist in the pool that admits the marked suffix. -/
theorem survivor {v : Site E X} (e : Entry sc J d τ v) {n i : ℕ} (r : Batch v c n)
    (pub : r.exposed τ) {x : X} {p : Owned A} {o : Option (thr A).Fml}
    (eq : (r.word.line i).label = .cont v.root (.inr x) p o) :
    ∃ (a : Reply (r.query (r.visible e sq.left sq.right pub)) d τ) (u : Site E X),
      u.input = a.perms (i+1) • x ∧ (sys (model A).Mt (thr A).sem E).Inf (shadow c u) ∧
      ∀ s child part, (a.cores (i+1)).2.pool.val s = some (child, part) →
        (shadow c u).2.1.pool.val s = some (Tree.bind child (Tree.go d), part) ∧
        (shadow c u).2.1.tok.val s = (a.cores (i+1)).2.tok.val s := by
  have vis := r.visible e sq.left sq.right pub
  obtain ⟨a⟩ := (r.query vis).reply sq e (r.offered vis)
  obtain ⟨k, pos, _, _, _, _, cont⟩ := r.cut sq e pub a eq
  obtain ⟨t, _, _, _, _, _, land⟩ := k.land (s := (v.names, v.pool, v.state)) e sq.right ⟨subset_rfl, rfl, rfl⟩
  obtain ⟨D, y, _, _, _, input, _, inf⟩ := cont t.2.1 land
  refine ⟨a, ⟨D, t.2.1, k.peers.2.2, v.root, y, k.part⟩, input, inf, ?_⟩
  intro s child part live
  rw [← pos] at live ⊢
  obtain ⟨away, thread, token⟩ := landing_child k land live
  exact ⟨(FMap.val_insert_of_ne _ away _).trans thread, token⟩

end SSA.Designated.SC.Std.ScriptOffers.Client
