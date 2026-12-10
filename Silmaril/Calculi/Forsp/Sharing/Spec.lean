module

public import Silmaril.Calculi.Forsp.Sharing.Defs
public import Silmaril.Calculi.Forsp.Spec

/-! # Observable reflection and the common core relation -/

@[expose] public section
namespace Silmaril.Calculi.Forsp.Sharing

open Reference (Prim Value State Reply)

/-- Preserve every stored object, including its identity. The count,
order and address of each spine cell are exact. Addresses decrease
strictly down the list and stay below the world's next fresh label. -/
inductive StackImage : List Value → List Nat → Nat → Value → Prop where
  | nil {bound} : StackImage [] [] bound .nil
  | cons {v vs i is bound tail} (pos : 0 < i) (lt : i < bound)
      (rest : StackImage vs is i tail) :
      StackImage (v :: vs) (i :: is) bound (.pair v tail i)

/-- Each binding has two distinct addresses. The tail precedes both. -/
inductive EnvImage : Bindings → List Nat → Nat → Value → Prop where
  | nil {bound} : EnvImage [] [] bound .nil
  | cons {x v vs i is bound tail} (pos : 0 < i) (lt : i + 1 < bound)
      (rest : EnvImage vs is i tail) :
      EnvImage ((x, v) :: vs) (i :: is) bound (.pair (.pair (.sym x) v i) tail (i + 1))

/-- A common relational specification for both profiles. A primitive
either behaves exactly as in the original profile or reflects a lawful
spine with reusable addresses. Only reflection admits extra replies. -/
inductive Replies : Prim → State → Reply → Prop where
  | reference {p st} : Replies p st (Reference.handler p st)
  | stack {st ids bound v} (fresh : st.world.fresh ≤ bound)
      (shape : StackImage st.stack ids bound v) :
      Replies .stack st (reflected st v bound)
  | env {st ids bound v} (fresh : st.world.fresh ≤ bound)
      (shape : EnvImage st.env ids bound v) :
      Replies .env st (reflected st v bound)

/-- Check the dynamic instruction, allowing shadowed names and quoted code. -/
def Ordinary (c : Cfg) : Prop :=
  match c.ctrl with
  | .force (.prim p) _ => p ≠ .env ∧ p ≠ .stack
  | _ => True

/-- A budgeted execution of the *original* profile avoids reflective
primitive applications. This includes early returns and faults. -/
def NoReflection : Nat → Cfg → Prop
  | 0, _ => True
  | n + 1, c => Ordinary c ∧
    match Forsp.step Reference.rules Reference.handler c with
    | .more d => NoReflection n d
    | _ => True

end Silmaril.Calculi.Forsp.Sharing
