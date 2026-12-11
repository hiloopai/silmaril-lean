module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms

/-! # Regular simultaneous W-types with external function domains -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core
variable {H : Header}

/-- The index is a recipe for inhabitation. A power needs one result
to build a constant function, and one input to recover a result.
Only `type` describes the constructor argument. -/
inductive Code : Field H → Type
  | atom (a : H.Atom) : Code (.atom a)
  | member (i : H.Index) : Code (.member i)
  | prod {s t} (x : Code s) (y : Code t) : Code (.prod s t)
  | list {s} (x : Code s) : Code (.list s)
  | power {s} (d : H.Atom) (x : Code s) : Code (.prod (.atom d) s)

def Code.type (ν : Sizes H.lengths) : {s : Field H} → Code s → Ty H.params
  | _, .atom a => a.val.erase ν
  | _, .member i => H.self ν i
  | _, .prod x y => .prod (x.type ν) (y.type ν)
  | _, .list x => .list (x.type ν)
  | _, .power d x => .arr (d.val.erase ν) (x.type ν)

/-- A slot keeps the finite inhabitation recipe separate from the
argument type of the public constructor. -/
structure Description where
  code : (H : Header) → Field H → Type
  ty : {H : Header} → Sizes H.lengths → {s : Field H} → code H s → Ty H.params

abbrev regular : Description := ⟨@Code, @Code.type⟩

structure Labels (G : Group H) (F : Description := regular) where
  slot (i : H.Index) (c : G.Tag i) (j : G.Slot i c) : F.code H (G.field i c j)

abbrev Labels.args {F} {G : Group H} (L : Labels G F) (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) :=
  fun j => F.ty ν (L.slot i c j)

variable {G : Group H} (L : Labels G) (V : H.Atom → Type)

/-- All members use the same external assignment. At a power, any
small type indexes the children of a well-founded node. -/
inductive Tree (L : Labels G) (V : H.Atom → Type) : {s : Field H} → Code s → Type
  | atom (a : H.Atom) (x : V a) : Tree L V (.atom a)
  | node (i : H.Index) (c : G.Tag i) (xs : (j : G.Slot i c) → Tree L V (L.slot i c j)) :
      Tree L V (.member i)
  | pair {s t} {x : Code s} {y : Code t} (a : Tree L V x) (b : Tree L V y) : Tree L V (.prod x y)
  | many {s} {x : Code s} (n : Nat) (xs : Fin n → Tree L V x) : Tree L V (.list x)
  | power {s} (d : H.Atom) {x : Code s} (xs : V d → Tree L V x) : Tree L V (.power d x)

variable {V} (point : ∀ a, V a)

def inflate : {s : Field H} → G.Seed s → (x : Code s) → Tree L V x
  | _, .atom a _, .atom _ => .atom a (point a)
  | _, .node i c xs, .member _ => .node i c fun j => inflate (xs j) _
  | _, .pair a b, .prod x y => .pair (inflate a x) (inflate b y)
  | _, .many n xs, .list x => .many n (fun j => inflate (xs j) x)
  | _, .pair _ b, .power d x => .power d (fun _ => inflate b x)

def recipe : {s : Field H} → {x : Code s} → Tree L V x → G.Seed s
  | _, _, .atom a _ => .atom a ()
  | _, _, .node i c xs => .node i c fun j => recipe (xs j)
  | _, _, .pair a b => .pair (recipe a) (recipe b)
  | _, _, .many n xs => .many n (fun j => recipe (xs j))
  | _, _, .power d xs => .pair (.atom d ()) (recipe (xs (point d)))

include point in
theorem seed_iff {s : Field H} (x : Code s) :
    Nonempty (G.Seed s) ↔ Nonempty (Tree L V x) :=
  ⟨Nonempty.map (fun t => inflate L point t x), Nonempty.map (recipe L point)⟩

namespace Labels
variable (I : TypeModel) (ok : G.Checked)

def meaning (i : H.Index) : (H.head i).Meaning :=
  fun ν δ => ⟨Tree L (H.values I ν δ) (.member i),
    inflate L (fun a => (@Ty.denote _ I δ (a.val.erase ν)).point) (ok.seed i) (.member i)⟩

@[instance_reducible] def install : TypeModel := bindHeads I H.head (L.meaning I ok)

class Carriers (F : Description) where
  member : {H : Header} → {G : Group H} → Labels G F → TypeModel → Sizes H.lengths → TyEnv H.params → H.Index → Type

instance : Carriers regular where
  member L I ν δ i := Tree L (Header.values I ν δ) (.member i)

def Realizes {F} [Carriers F] (L : Labels G F) (I : TypeModel) : Prop :=
  ∀ ν δ i, @Val _ I δ (H.self ν i) = Carriers.member L I ν δ i

theorem agrees : Agrees H.old (L.install I ok) I :=
  fun c hc => bindHeads_other I H.head (L.meaning I ok) c fun i e => ok.fresh i (e ▸ hc)

theorem realizes : L.Realizes (L.install I ok) := by
  intro ν δ i
  change ((L.install I ok).interpret (H.head i) ν δ).carrier = Tree L (H.values (L.install I ok) ν δ) (.member i)
  rw [Header.values_eq (L.agrees I ok), install, bindHeads_at _ _ _ (fun {_ _} => ok.distinct _ _)]; rfl

/-- Exact at each pointed assignment. The decision visits only the recipe. -/
theorem check_iff (ν : Sizes H.lengths) (δ : TyEnv H.params) :
    G.check?.isSome ↔ (∀ i j, H.head i = H.head j → i = j) ∧
      (∀ i, H.head i ∉ H.old) ∧ ∀ i, Nonempty (Tree L (H.values I ν δ) (.member i)) := by
  rw [Group.check_iff I ν δ]
  simp only [← Group.seed_iff I ν δ,
    ← seed_iff L (V := H.values I ν δ) (fun a => (@Ty.denote _ I δ (a.val.erase ν)).point)]

end Labels
end Silmaril.Logic.Lem.Datatype.Positive.Branching
