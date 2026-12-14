module

public import Silmaril.Calculi.Forth.Typed.Framing
public import Silmaril.Calculi.Forth.Institution.Defs

/-! Signatures distinguish declared call types from exposed dictionary bodies.
A morphism may make more profiles or bodies available. Sorts are fixed. -/

@[expose] public section

namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Typed

structure Signature (T : Type) where
  alphabet : Alphabet
  spec : Spec alphabet.Atom alphabet.Op T
  calls : Signatures alphabet.Name T
  bodies : Dictionary alphabet.Atom alphabet.Name alphabet.Op := fun _ => none

variable {T : Type} {X Y Z : Signature T}

namespace Signature

/-- Preserve each declared effect and known body. Missing names may be resolved
in a larger dictionary. Neither injectivity nor reflection of typing is required. -/
structure Hom (X Y : Signature T) where
  map : X.alphabet ⟶ Y.alphabet
  cell : ∀ t a, X.spec.cell t a → Y.spec.cell t (map.atom a)
  lit : ∀ a, Y.spec.lit (map.atom a) = X.spec.lit a
  flag : ∀ t, X.spec.flag t → Y.spec.flag t
  prim : ∀ p e, X.spec.prim p e → Y.spec.prim (map.opcode p) e
  call : ∀ n e, X.calls n = some e → Y.calls (map.name n) = some e
  body : ∀ n ws, X.bodies n = some ws → Y.bodies (map.name n) = some (Alphabet.mapCode map ws)

instance : Category (Signature T) where
  Hom := Hom
  id X :=
    { map := 𝟙 X.alphabet
      cell _ _ := id
      lit _ := rfl
      flag _ := id
      prim _ _ := id
      call _ _ := id
      body _ ws h := by rw [Alphabet.mapCode_id]; exact h }
  comp f g :=
    { map := f.map ≫ g.map
      cell _ _ h := g.cell _ _ (f.cell _ _ h)
      lit a := (g.lit _).trans (f.lit a)
      flag _ h := g.flag _ (f.flag _ h)
      prim _ _ h := g.prim _ _ (f.prim _ _ h)
      call _ _ h := g.call _ _ (f.call _ _ h)
      body _ ws h := by rw [Alphabet.mapCode_comp]; exact g.body _ _ (f.body _ _ h) }

def forget (T : Type) : Signature T ⥤ Alphabet where
  obj := alphabet
  map f := f.map

end Signature

inductive Fragment
  | general
  | finite

/-- Stack shapes are the objects. Code is compared at fixed endpoints. -/
structure Programs (k : Fragment) (X : Signature T) where
  shape : Shape T

/-- Derivations certify admissibility. Two certificates for the same code and
endpoints determine the same arrow, even when their internal profiles differ. -/
structure Arrow (k : Fragment) (X : Signature T) (i o : Shape T) where
  code : List X.alphabet.Word
  typed : Nonempty (HasType X.spec X.calls code i o)
  expands : k = .finite → Nonempty (Finite X.spec X.bodies code i o)

variable {k : Fragment} {i o : Shape T} {ws : List X.alphabet.Word}

def generalArrow (p : HasType X.spec X.calls ws i o) : Arrow .general X i o :=
  ⟨ws, ⟨p⟩, fun h => by cases h⟩

def finiteArrow (p : HasType X.spec X.calls ws i o) (q : Finite X.spec X.bodies ws i o) :
    Arrow .finite X i o :=
  ⟨ws, ⟨p⟩, fun _ => ⟨q⟩⟩

theorem Arrow.ext {a b : Arrow k X i o} (h : a.code = b.code) : a = b := by
  cases a; cases b; cases h; rfl

def Arrow.include (a : Arrow .finite X i o) : Arrow .general X i o :=
  ⟨a.code, a.typed, fun h => by cases h⟩

end Silmaril.Calculi.Forth.TypedInstitution
