module

public import Silmaril.Calculi.ForspControlCategory.Ports.Thms

/-! # Categories of program-definable relations between port interfaces -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open CategoryTheory ForspControl
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type} {m n : Nat}

/-- A semantic quotient presented as the image of a language in relations.
No representative needs to be chosen to compose arrows. -/
structure Language (α W : Type) where
  defines : {m n : Nat} → Arrow α W m n → Prop
  identity : ∀ m, defines (𝟙 (Port α W m))
  compose : ∀ {m n l} {f : Arrow α W m n} {g : Arrow α W n l},
    defines f → defines g → defines (f ≫ g)

structure Interface (L : Language α W) where
  ports : Nat

instance (L : Language α W) : Category (Interface L) where
  Hom X Y := {f : Arrow α W X.ports Y.ports // L.defines f}
  id X := ⟨𝟙 _, L.identity X.ports⟩
  comp f g := ⟨f.val ≫ g.val, L.compose f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def meaning (L : Language α W) : Interface L ⥤ RelCat where
  obj X := Port α W X.ports
  map f := f.val

def ssa (input : Env α) (instr : Instr α Φ W) : Language α W where
  defines {m n} f := ∃ a : Entries Φ m, Bounded input instr a n ∧ sourceRel input instr a n = f
  identity m := ⟨wire m, bounded_wire, source_wire⟩
  compose := by
    rintro m n l f g ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨link a b, ha.link hb, source_link ha⟩

def forsp (rel : Spec α Φ W) : Language α W where
  defines f := ∃ p, Realizes rel p f
  identity _ := ⟨.skip, realizes_skip⟩
  compose := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p.seq q, hp.seq hq⟩

variable {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}

def sourceArrow {a : Entries Φ m} (ha : Bounded input instr a n) :
    (⟨m⟩ : Interface (ssa input instr)) ⟶ ⟨n⟩ :=
  ⟨sourceRel input instr a n, a, ha, rfl⟩

def targetArrow {p : Program α Φ} {f : Arrow α W m n} (h : Realizes rel p f) :
    (⟨m⟩ : Interface (forsp rel)) ⟶ ⟨n⟩ :=
  ⟨targetRel rel p m n, p, h.eq.symm ▸ h⟩

/-- Compilation on the semantic quotient. The witness in the target
is the actual generated Forsp program. -/
def compiler (H : Exact rel input instr) : Interface (ssa input instr) ⥤ Interface (forsp rel) where
  obj X := ⟨X.ports⟩
  map f := ⟨f.val, by
    obtain ⟨a, ha, eq⟩ := f.property
    exact ⟨compile a, eq ▸ compile_realizes H ha⟩⟩

end Silmaril.Calculi.ForspControlCategory
