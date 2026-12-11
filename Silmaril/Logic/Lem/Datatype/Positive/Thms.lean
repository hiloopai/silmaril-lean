module

public import Silmaril.Logic.Lem.Datatype.Positive.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Layer

/-! # Polynomial decomposition and nonemptiness of a nominal wrapper -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive
open Core
variable {H : Header} {G : Group H} {s : Field H} {A B C : Type}

theorem mem_positions (t : G.Seed s) (p : Pos t) : p ∈ positions t :=
  Proofs.mem_positions t p

theorem positions_nodup (t : G.Seed s) : (positions t).Nodup :=
  Proofs.positions_nodup t

theorem fill_split {V : H.Atom → Type} (ok : Uniform G)
    (param : ∀ a, uniform (.atom a) → V a = A) (v : G.Tree V s) (h : uniform s) :
    fill ok param (split ok param v h).1 (split ok param v h).2 h = v :=
  Proofs.fill_split ok param v h

theorem split_fill {V : H.Atom → Type} (ok : Uniform G)
    (param : ∀ a, uniform (.atom a) → V a = A) (x : Layer G s A) (h : uniform s) :
    split ok param (fill ok param x.1 x.2 h) h = x :=
  Proofs.split_fill ok param x.1 x.2 h

def layerEquiv {V : H.Atom → Type} (ok : Uniform G)
    (param : ∀ a, uniform (.atom a) → V a = A) (valid : uniform s) : G.Tree V s ≃ Layer G s A :=
  ⟨fun v => split ok param v valid, fun x => fill ok param x.1 x.2 valid,
    fun v => fill_split ok param v valid, fun x => split_fill ok param x valid⟩

theorem Layer.map_id (x : Layer G s A) : x.map id = x := rfl

theorem Layer.map_comp (f : A → B) (g : B → C) (x : Layer G s A) :
    (x.map f).map g = x.map (g ∘ f) := rfl

def Layer.congr (e : A ≃ B) : Layer G s A ≃ Layer G s B :=
  Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => e

/-- An earlier regular group. The member is identified by its actual
head, and every external leaf of the group denotes its sole parameter. -/
structure Wrapper where
  header : Header
  group : Group header
  member : header.Index
  unary : header.params = 1
  slots : Uniform group
  inhabited : (group.pool header.names.length member).isSome

namespace Wrapper
variable (w : Wrapper)

abbrev head := w.header.head w.member
abbrev Shape := w.group.Seed (.member w.member)
abbrev Applied (A : Type) := Layer w.group (.member w.member) A

def seed : w.Shape := (w.group.pool _ _).get w.inhabited

def empty? : Option (w.Applied Empty) :=
  let p := Group.search (w.group.stepWith (fun _ => (none : Option Empty))) w.header.names.length
  (p w.member).map (layerEquiv w.slots (fun _ _ => rfl) rfl)

theorem empty_iff : w.empty?.isSome ↔ Nonempty (w.Applied Empty) := by
  simp only [empty?, Option.isSome_map]
  rw [Group.searchWith_iff _ (fun _ x => nomatch x)]
  exact (layerEquiv w.slots (fun _ _ => rfl) rfl).nonempty_congr

/-- A missing zero-position shape means *every* shape requires a child. -/
theorem required (h : w.empty? = none) (t : w.Shape) : Nonempty (Pos t) := by
  by_contra e
  have := w.empty_iff.mpr ⟨⟨t, fun p => (e ⟨p⟩).elim⟩⟩
  simp [h] at this

def witness? (child : Option A) : Option (w.Applied A) :=
  match w.empty? with
  | some t => some (t.map Empty.elim)
  | none => child.map fun a => ⟨w.seed, fun _ => a⟩

theorem witness_complete (t : w.Shape) (child : Option A) (ih : Pos t → child.isSome) :
    (w.witness? child).isSome := by
  cases e : w.empty? with
  | some _ => simp [witness?, e]
  | none => simpa [witness?, e] using (w.required e t).elim ih

theorem nonempty_iff : Nonempty (w.Applied A) ↔ w.empty?.isSome ∨ Nonempty A := by
  by_cases h : w.empty?.isSome
  · exact iff_of_true ⟨(w.empty?.get h).map Empty.elim⟩ (.inl h)
  · exact ⟨fun x => x.elim fun y => .inr ((w.required (by simpa using h) y.1).map y.2),
      fun x => (x.resolve_left h).map (fun a => ⟨w.seed, fun _ => a⟩)⟩

abbrev Realizes (D : TypeModel) :=
  ∀ ν δ, (D.interpret w.head ν δ).carrier = w.group.Tree (w.header.values D ν δ) (.member w.member)

theorem congr {I J : TypeModel} (h : w.Realizes I) (same : Agrees (w.head :: w.header.old) J I) :
    w.Realizes J := by
  intro ν δ
  rw [same _ (by simp), Header.values_eq (fun c hc => same c (by simp [hc]))]
  exact h ν δ

theorem atom_eq (D : TypeModel) (ν : Sizes w.header.lengths) (X : HOL.Pointed)
    (a : w.header.Atom) (ha : uniform (.atom a)) :
    w.header.values D ν (fun _ => X) a = X.carrier := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.mp ha
  unfold Header.values
  rw [Template.param?_eq e]; rfl

/-- The two inverse maps preserve the original constructor choices and
the order and multiplicity of every occurrence of the argument. -/
def equiv {D : TypeModel} (h : w.Realizes D) (ν : Sizes w.head.numArity) (X : HOL.Pointed) :
    (D.interpret w.head ν (fun _ => X)).carrier ≃ w.Applied X.carrier :=
  (Equiv.cast (h ν _)).trans (layerEquiv w.slots (w.atom_eq D ν X) rfl)

end Wrapper
end Silmaril.Logic.Lem.Datatype.Positive
