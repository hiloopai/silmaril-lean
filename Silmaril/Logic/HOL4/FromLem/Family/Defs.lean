module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Thms
public import Silmaril.Logic.HOL4.FromLem.Names.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs

@[expose] public section

/-! # Specializing Lem instances in qualified HOL4 rooms

Use Lem's shared occurrence table. Each slot is a generated monomorphic
constant. Its binding retains the original scheme and *all* arguments,
including those absent from the result type. -/

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem

variable {n d : Nat} {F : Core.Fragment} {Γ : Core.Ctx n d} {a : Core.Ty n}

structure Vocabulary (n : Nat) where
  ops : TypeOps
  lib : Library ops
  separated : lib.Separated
  parameters : Parameters lib n

/-- The operator vocabulary is ambient. Only constant slots are finite. -/
theorem vocabulary_exists (n : Nat) : Nonempty (Vocabulary n) := by
  obtain ⟨O, B, sep, ⟨P⟩⟩ := exists_library n
  exact ⟨⟨O, B, sep, P⟩⟩

def Vocabulary.ground (V : Vocabulary n) (a : Core.Ty n) : Ty V.ops 0 :=
  (ty V.lib a).subst V.parameters.args

structure Layout (n : Nat) where
  vocab : Vocabulary n
  table : Lem.ToHOL.Layout n
  names : Names table.slots.length

abbrev Binding (F : Core.Fragment) (l : Layout n) := Lem.ToHOL.Binding F l.table

def Layout.scheme (l : Layout n) (i : Fin l.table.slots.length) : Scheme l.vocab.ops :=
  ⟨0, l.vocab.ground (l.table.slots.get i), fun j => j.elim0⟩

def Layout.sig (l : Layout n) := l.names.signature l.scheme

def Layout.slot (l : Layout n) {Δ} (i : Fin l.table.slots.length) :
    Term l.sig Δ (l.vocab.ground (l.table.slots.get i)) :=
  Fam.subst_ground (l.vocab.ground (l.table.slots.get i)) Fin.elim0 ▸ .const ⟨l.names.key i, l.scheme i, Fin.elim0⟩
    (l.names.declared _ i)

def Layout.at (l : Layout n) {Δ} {j : Nat} (e : l.table.slots[j]? = some a) :
    Term l.sig Δ (l.vocab.ground a) :=
  let i := (List.getElem?_eq_some_iff.mp e).1
  (List.getElem?_eq_some_iff.mp e).2 ▸ l.slot ⟨j, i⟩

/-- Consecutive occurrences can be emitted into a larger shared table. -/
def Segment {α β : Type} (f : α → β) (xs : List β) (k : Nat) (rs : List α) :=
  ∀ i r, rs[i]? = some r → xs[k+i]? = some (f r)

namespace Segment

variable {α β : Type} {f : α → β} {xs : List β} {k : Nat} {rs ts : List α}

theorem left (h : Segment f xs k (rs ++ ts)) : Segment f xs k rs :=
  fun i r hi => h i r ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1).trans hi)

theorem right (h : Segment f xs k (rs ++ ts)) : Segment f xs (k + rs.length) ts := by
  intro i r hi
  rw [Nat.add_assoc]; apply h
  rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem whole (rs : List α) : Segment f (rs.map f) 0 rs :=
  fun _ _ h => by simp [h]

end Segment

def emit (l : Layout n) (k : Nat) {d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}
    {Δ : List (Ty l.vocab.ops n)} (t : Core.Term F Γ a)
    (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (v : Slots l.vocab.lib Γ Δ) :
    Term l.sig (Δ.map (Fam.subst l.vocab.parameters.args)) (l.vocab.ground a) :=
  match t with
  | .bool b => .bool b
  | .var i => .var ((v i).subst _)
  | .global r => l.at (fit 0 r rfl)
  | .lam (a := A) t => .lam (l.vocab.ground A) (emit l k t fit (v.push A))
  | .app f x => .app (emit l k f fit.left v)
      (emit l (k + (Lem.ToHOL.refs f).length) x fit.right v)

def sentenceAt (l : Layout n) (k : Nat) (t : Core.Term F Γ .bool)
    (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t)) : Sentence l.sig :=
  closeGround l.vocab.parameters.args Γ fun _ v => emit l k t fit v

def Layout.allocate (V : Vocabulary n) (table : Lem.ToHOL.Layout n) : Layout n :=
  ⟨V, table, Names.allocate "LemGenerated" (by decide) [] fun i => "lem_slot" ++ toString i.val⟩

def automatic (V : Vocabulary n) (t : Core.Term F Γ a) : Layout n :=
  Layout.allocate V (Lem.ToHOL.layout t)

end Silmaril.Logic.HOL4.FromLem.Family
