module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Defs

/-! # Expanding selected type representations after source type checking -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
open Core

/-- The result of looking up a saturated nominal head is a type over
its formal parameters. Numeric arguments at Core use sites are ground. -/
abbrev Table := (c : TypeCtor) → (Fin c.numArity → Nat) → Ty c.arity

variable {n m : Nat} {D : TypeModel} {heads : List TypeCtor}

def type (r : Table) : Ty n → Ty n
  | .param i => .param i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (type r a)
  | .prod a b => .prod (type r a) (type r b)
  | .arr a b => .arr (type r a) (type r b)
  | .named c ν args => (r c ν).subst (fun i => type r (args i))

/-- Compute each RHS once using only older bindings. A name in a
replacement is already resolved and never resolved again at a use site. -/
def table : List (Binding D heads) → Table
  | [] => fun c ν => .named c ν .param
  | b :: bs =>
    let older := table bs
    let rhs := type older b.rhs
    fun c ν => if e : b.head = c then e ▸ rhs else older c ν

def Agrees (r : Table) (D : TypeModel) : Prop :=
  ∀ c ν δ, @Ty.denote _ D δ (r c ν) = D.interpret c ν δ

/-- Rewriting commutes with polymorphic instantiation. -/
theorem type_subst (r : Table) (a : Ty m) (σ : Fin m → Ty n) :
    type r (a.subst σ) = (type r a).subst (fun i => type r (σ i)) := by
  induction a <;> simp only [type, Ty.subst, mappedArgs_eq, Ty.subst_comp, *]

theorem denote {r : Table} (ok : Agrees r D) (a : Ty n) : EqualAt D (type r a) a := by
  unfold Agrees at ok
  intro δ
  induction a <;> simp only [type, Ty.denote, Ty.denote_subst, *]

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
