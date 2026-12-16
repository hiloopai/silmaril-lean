module

public import Silmaril.SSA.MemoryDialects.Typed.Defs

/-!
# A sufficient condition for SC prefix race freedom

One exclusive token covers the ordinary store including fresh cells.
A free mutex holds the token. In passing mode a fork hands the token to
the child, who must return it through finish and join. Otherwise only
mutex operations transfer it. This check concerns erased SSA trees.
-/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects.Typed

open _root_.SSA

noncomputable abbrev Actions := thrSig Nat I.sig

/-- The issuer needs the store before these nodes. -/
def needs (pass : Bool) : Actions.Kind → Bool
  | .inl _ | .inr .newlock | .inr .release => true
  | .inr .fork | .inr .stop => pass
  | _ => false

/-- Permission in each continuation, including both branches of a fork. -/
def keeps (pass own : Bool) : (k : Actions.Kind) → Actions.Ret k → Bool
  | .inr .fork, .inl _ => own && !pass
  | .inr .fork, .inr _ => pass
  | .inr .join, _ => pass || own
  | .inr .newlock, _ | .inr .release, _ => false
  | .inr .acquire, _ | .inr .destroy, _ => true
  | _, _ => own

/-- Structural proof on the actual thread code, uniform in *all* replies.
This sufficient test is intentionally restrictive. It can certify a
program without enumerating interleavings or supplying a simulation. -/
inductive Guarded {X : Type} (pass : Bool) : Bool → Code X → Prop
  | ended {own : Bool} {t} : Ended t → (pass → own) → Guarded pass own t
  | node {own : Bool} {a : Actions.Act} {κ : Actions.R a → Code X} :
      (needs pass a.kind → own) →
      (∀ b, Guarded pass (keeps pass own a.kind b) (κ b)) →
      Guarded pass own (SSA.Tree.node a κ)

end Silmaril.SSA.MemoryDialects.Typed
