module

public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Typed stopping test, state update and iteration outcomes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core

structure Loop (α : Type) where
  stop : α → Bool
  next : α → α

namespace Loop
variable {α : Type} (L : Loop α)

/-- Budget exhaustion returns the current state. It gives no evidence of stopping. -/
def bounded : Nat → α → α
  | 0, x => x
  | n+1, x => if L.stop x then x else bounded n (L.next x)

/-- Only a successful test justifies a return. -/
inductive Trace : α → α → Prop where
  | done {x} : L.stop x = true → Trace x x
  | more {x y} : L.stop x = false → Trace (L.next x) y → Trace x y

def Domain (x : α) := ∃ y, L.Trace x y

def Completes (g : α → α) := ∀ x y, L.Trace x y → g x = y

end Loop

variable {F : Fragment} {n : Nat} {d a : Ty n}

abbrev endo (a : Ty n) := Ty.arr a a
abbrev iter (a : Ty n) := endo (endo a)
abbrev countdown (a : Ty n) := Ty.arr .nat (iter a)

inductive Kind where
  | bounded | unbounded
  deriving DecidableEq

def Kind.type (a : Ty n) : Kind → Ty n
  | .bounded => countdown a
  | .unbounded => iter a

abbrev inputs (d a : Ty n) := ((Ctx.push Fin.elim0 d).push (endo a)).push a

/-- Only the dictionary, transformation and current state can occur
in these two terms, even under further binders. -/
structure Kernel (F : Fragment) (d a : Ty n) where
  stop : Term F (inputs d a) .bool
  next : Term F (inputs d a) a

def Kernel.map {G : Fragment} (g : Hom F G) (p : Kernel F d a) : Kernel G d a :=
  ⟨p.stop.map g, p.next.map g⟩

variable {I : TypeModel} (M : Model F) (δ : TyEnv n) (dm : Val δ d) (f : Val δ (endo a))

def Kernel.loop (p : Kernel F d a) : Loop (Val δ a) :=
  let env := fun x => (((show Env δ Fin.elim0 from fun i => i.elim0).push dm).push f).push x
  ⟨fun x => p.stop.eval M δ (env x), fun x => p.next.eval M δ (env x)⟩

def Kernel.bounded (p : Kernel F d a) : Val δ (.arr d (countdown a)) :=
  fun d n f => (p.loop M δ d f).bounded n

/-- An equation for the bounded call and a complete description of
the unbounded result. The latter distinguishes returning along a
finite trace from using the designated point off the domain. -/
def Kernel.Implements (p : Kernel F d a) : (k : Kind) → Val δ (.arr d (k.type a)) → Prop
  | .bounded, v => v = p.bounded M δ
  | .unbounded, v => ∀ dm f, let L := p.loop M δ dm f
      L.Completes (v dm f) ∧ ∀ x, ¬L.Domain x → v dm f x = (a.denote δ).point

end Silmaril.Logic.Lem.Recursion.Iteration
