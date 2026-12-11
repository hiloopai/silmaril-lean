module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Proofs
open Core Datatype
variable {a : Subject} {s : Field a.header} {I : TypeModel} (δ : TyEnv 0)
  {p : Option Prior} {c : a.tag} (f : (i : a.header.Index) → Val δ (a.header.self Fin.elim0 i) → Bool)

private theorem read (r : Read a s) (x : Val δ (s.type Fin.elim0)) :
    r.folded δ (Field.mapChildren Fin.elim0 δ f s x) = r.eval δ standard (f a.root) x := by
  cases r with
  | child => rfl
  | each => exact List.all_map
  | paired k => exact List.all_map

private theorem clause (u : Clause a p c) (xs : Inputs (I := I) δ a c) (g : Val δ (domain p) → Bool) :
    u.folded δ xs g (fun j => Field.mapChildren Fin.elim0 δ f (a.field c j) (xs j)) =
      u.eval δ xs standard g (f a.root) := by
  induction u with
  | lit | apply => rfl
  | slot j r => exact read δ f r (xs j)
  | both _ _ x y => exact congrArg₂ (· && ·) x y

private theorem all_congr {α} {xs : List α} {l r : α → Bool} (h : ∀ x ∈ xs, l x = r x) :
    xs.all l = xs.all r := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  grind

theorem local_on (h : a.group.Realizes I) (u : Clause a p c) (xs : Inputs (I := I) δ a c)
    (g : Val δ (domain p) → Bool) (l r : Val δ a.self → Bool)
    (eq : ∀ y, Child h Fin.elim0 δ ⟨a.root, y⟩ ⟨a.root, h.make Fin.elim0 δ a.root c xs⟩ → l y = r y) :
    u.eval δ xs standard g l = u.eval δ xs standard g r := by
  induction u with
  | lit | apply => rfl
  | both _ _ x y => exact congrArg₂ (· && ·) x y
  | slot j pos =>
    suffices ∀ {s} (k : Read a s) (x : Val δ (s.type Fin.elim0)),
        (∀ y, Occurs (H := a.header) (I := I) Fin.elim0 δ ⟨a.root, y⟩ s x → l y = r y) →
        k.eval δ standard l x = k.eval δ standard r x from
      this pos (xs j) fun y sub => eq y ((child_make h Fin.elim0 δ _ _ c xs).2 ⟨j, sub⟩)
    intro s k x agree
    cases k with
    | child => exact agree _ rfl
    | each => exact all_congr fun y mem => agree y (Traversal.member (H := a.header) (I := I) Fin.elim0 δ a.root x mem)
    | paired a' =>
      exact all_congr fun y mem => agree y.2 (Traversal.member_snd (H := a.header) (I := I) Fin.elim0 δ (.atom a') a.root x mem)

variable (q : Program) (h : q.subject.group.Realizes I) (g : Val δ q.helper)

theorem equations : q.Equations δ h standard g (q.run δ h g) := by
  intro c xs
  unfold Program.run
  rw [h.para_make Fin.elim0 δ (q.algebra δ g), Program.algebra, dite_eq_left rfl]
  exact clause δ _ (q.clauses c) xs g

theorem unique (l : Val δ q.type) (hl : q.Equations δ h standard g l) : l = q.run δ h g := by
  funext x
  let proj : Val δ q.subject.self → Node (I := I) (H := q.subject.header) Fin.elim0 δ :=
    fun y => ⟨q.subject.root, y⟩
  refine (order h Fin.elim0 δ proj).wf.induction (C := fun z => l z = q.run δ h g z) x ?_
  intro y ih
  obtain ⟨c, xs, rfl⟩ := h.exhaustive Fin.elim0 δ q.subject.root y
  rw [hl c xs, equations δ q h g c xs]
  exact local_on δ h _ xs g _ _ ih

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Proofs
