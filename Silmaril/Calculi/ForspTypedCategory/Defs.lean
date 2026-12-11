module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Category.KleisliCat
public import Silmaril.Calculi.ForspTyped.Defs

/-!
# Categories of typed Forsp programs

The first category retains the emitted code and its action on semantic
inputs. The second retains only the action. Both admit only arrows
represented by actual Forsp typing derivations.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped
open Forsp.Reference (Value)

/-- A lexical history may shadow user names but must preserve reserved words. -/
def Valid : Ctx → Prop
  | [] => True
  | (x, _) :: Γ => x ∉ reserved ∧ Valid Γ

/-- A program boundary specifies the full lexical history and a top-first stack. -/
structure Interface where
  ctx : Ctx
  stack : Shape
  valid : Valid ctx

namespace Interface

def empty (s : Shape := .nil) : Interface := ⟨[], s, trivial⟩

def withStack (A : Interface) (s : Shape) : Interface := { A with stack := s }

def bind (A : Interface) (x : String) (a : Ty) (ok : x ∉ reserved) : Interface :=
  ⟨(x, a) :: A.ctx, A.stack, ok, A.valid⟩

abbrev Space (A : Interface) := Env A.ctx × A.stack.Meaning
abbrev Program (A B : Interface) := Code A.ctx A.stack B.ctx B.stack

end Interface

variable {A B C : Interface}

/-- The image of typed syntax under the joint map to code prefixes and
functions. Equality ignores reassociation and insertion of empty sequences. -/
structure Arrow (A B : Interface) where
  emit : Value → Value
  act : A.Space → B.Space
  realized : ∃ p : A.Program B, p.emit = emit ∧ p.denote = act

def Arrow.erase (f : Arrow A B) : Value := f.emit .nil

/-- Code is prepended to a continuation. Values travel in execution order. -/
def Arrow.then (f : Arrow A B) (g : Arrow B C) : Arrow A C where
  emit := f.emit ∘ g.emit
  act := g.act ∘ f.act
  realized := by
    obtain ⟨p, hp, dp⟩ := f.realized
    obtain ⟨q, hq, dq⟩ := g.realized
    exact ⟨p.seq q, congrArg₂ Function.comp hp hq, congrArg₂ Function.comp dq dp⟩

instance : Category Interface where
  Hom := Arrow
  id _ := ⟨id, id, .skip, rfl, rfl⟩
  comp := Arrow.then
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Exhibit a concrete typing derivation as a morphism. -/
def present (p : A.Program B) : A ⟶ B := ⟨p.emit, p.denote, p, rfl, rfl⟩

/-- Same objects, with functions definable in Forsp as arrows. -/
structure Extensional where
  interface : Interface

def Definable (X Y : Extensional) :=
  { f : X.interface.Space → Y.interface.Space //
    ∃ p : X.interface.Program Y.interface, p.denote = f }

instance : Category Extensional where
  Hom := Definable
  id _ := ⟨id, .skip, rfl⟩
  comp f g := ⟨g.val ∘ f.val, by
    obtain ⟨p, hp⟩ := f.property
    obtain ⟨q, hq⟩ := g.property
    exact ⟨p.seq q, congrArg₂ Function.comp hq hp⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Quotient program arrows by equality of total denotations. -/
def forgetCode : Interface ⥤ Extensional where
  obj A := ⟨A⟩
  map f := ⟨f.act, by obtain ⟨p, _, h⟩ := f.realized; exact ⟨p, h⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Interpret definable arrows in the category of types and functions. -/
def functions : Extensional ⥤ Type where
  obj X := X.interface.Space
  map f := ↾f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def semantics : Interface ⥤ Type := forgetCode ⋙ functions

universe v

/-- The total fragment needs only return and bind, even when the
ambient monad also supports Elgot iteration. -/
def kleisli (m : Type → Type v) [Monad m] [LawfulMonad m] : Extensional ⥤ KleisliCat m where
  obj X := KleisliCat.mk m X.interface.Space
  map f := fun x => pure (f.val x)
  map_id _ := rfl
  map_comp f g := by
    funext x
    exact (pure_bind (f.val x) (fun y => pure (g.val y))).symm

/-- Close a program over its environment. The stack at creation may
differ from the input expected when the closure is called. -/
def Arrow.thunk (f : Arrow A B) (s : Shape) :
    A.withStack s ⟶ A.withStack (.cons (.fn A.stack B.stack) s) where
  emit rest := .pair f.erase rest
  act x := (x.1, (fun args => (f.act (x.1, args)).2), x.2)
  realized := by
    obtain ⟨_, _, p, rfl, rfl⟩ := f
    exact ⟨.thunk p, rfl, rfl⟩

/-- `$name name` binds a function and invokes it. Its binding remains
visible to the caller while the body's local bindings do not escape. -/
def invoke (A : Interface) (t : Shape) (name : String) (ok : name ∉ reserved) :
    A.withStack (.cons (.fn A.stack t) A.stack) ⟶
      (A.withStack t).bind name (.fn A.stack t) ok :=
  present (.seq (.bind name ok) (.call .here))

/-- Project the heads of a pair spine. Erased programs end in nil. -/
def spine : Value → List Value
  | .pair v tail _ => v :: spine tail
  | _ => []

def Arrow.words (f : Arrow A B) : List Value := spine f.erase

/-- Environments agree at every *visible* binding, possibly differing at
older shadowed entries. -/
def Visible {Γ : Ctx} (ρ σ : Env Γ) : Prop :=
  ∀ (x : String) (a : Ty) (r : Ref Γ x a), r.read ρ = r.read σ

def Agree (A : Interface) (x y : A.Space) : Prop :=
  Visible x.1 y.1 ∧ x.2 = y.2

/-- No function occurs in the stack or a visible binding. Older,
shadowed entries may still have arbitrary types. -/
def VisibleGround (A : Interface) : Prop :=
  A.stack.Ground ∧ ∀ (x : String) (a : Ty), Ref A.ctx x a → a.Ground

/-- A terminal stack observation at some fuel budget of the reference
machine. Pair labels and the final local bindings are not projected. -/
def Observes (body : Value) (st : Forsp.Reference.State) (t : Shape) (y : t.Meaning) : Prop :=
  ∃ n out, Forsp.run Forsp.Reference.rules Forsp.Reference.handler n ⟨.code body, st, []⟩ =
    .done out ∧ t.Rel y out.stack

/-- Indistinguishability by postcomposition with typed programs ending
in a ground stack, from the same reference store. -/
def Indistinguishable (f g : A ⟶ B) (st : Forsp.Reference.State) : Prop :=
  ∀ (C : Interface) (k : B ⟶ C), C.stack.Ground → ∀ y,
    Observes (f ≫ k).erase st C.stack y ↔ Observes (g ≫ k).erase st C.stack y

/-- A functor can forget code when it identifies every pair of arrows
with equal actions on all semantic inputs. -/
def RespectsMeaning {D : Type*} [Category* D] (F : Interface ⥤ D) : Prop :=
  ∀ {A B : Interface} (f g : A ⟶ B), f.act = g.act → F.map f = F.map g

end Silmaril.Calculi.ForspTypedCategory
