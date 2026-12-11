module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Thms

/-! # Reading higher-order terms after replacing Lem vectors by selectors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (TypeModel TyEnv Val TypeCtor)
variable {n : Nat}

def named (c : TypeCtor) (ws : Fin c.numArity → Nat) (ts : Fin c.arity → Core.Ty n) : Core.Ty n :=
  if h : vectorHead = c then code (ts (h ▸ (0 : Fin 1))) (ws (h ▸ (0 : Fin 1)))
  else if bitHead = c then .bool else .named c ws ts

/-- Rewrite binder types and all type arguments, including inside
an application of a foreign nominal head. -/
def translate : Core.Ty n → Core.Ty n
  | .param i => .param i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (translate a)
  | .prod a b => .prod (translate a) (translate b)
  | .arr a b => .arr (translate a) (translate b)
  | .named c ws ts => named c ws (fun i => translate (ts i))

/-- The target may contain additional, noncanonical inhabitants.
Only related values are observable in the simulation. -/
structure Readback {α β : Type} (r : α → β → Prop) where
  put : α → β
  read : β → α
  represents : ∀ x, r x (put x)
  recovers : ∀ {x y}, r x y → read y = x

variable {α β γ ε : Type}

/-- A foreign carrier may need its own correspondence. Only the
types in the external interface have to admit readback. -/
structure Relation (α β : Type) where
  rel : α → β → Prop
  readable : Prop
  back : readable → Readback rel

namespace Relation

def same (α : Type) : Relation α α :=
  ⟨Eq, True, fun _ => ⟨id, id, fun _ => rfl, Eq.symm⟩⟩

def foreign (α β : Type) : Relation α β :=
  ⟨fun x y => HEq x y, α = β, fun h => by
    subst β
    exact ⟨id, id, fun _ => .refl _, fun e => (eq_of_heq e).symm⟩⟩

def arr (A : Relation α β) (B : Relation γ ε) : Relation (α → γ) (β → ε) where
  rel f g := ∀ {x y}, A.rel x y → B.rel (f x) (g y)
  readable := A.readable ∧ B.readable
  back h :=
    let a := A.back h.1
    let b := B.back h.2
    { put f y := b.put (f (a.read y))
      read g x := b.read (g (a.put x))
      represents f _ _ e := by simp only [a.recovers e]; exact b.represents _
      recovers e := funext fun x => b.recovers (e (a.represents x)) }

def prod (A : Relation α β) (B : Relation γ ε) : Relation (α × γ) (β × ε) where
  rel x y := A.rel x.1 y.1 ∧ B.rel x.2 y.2
  readable := A.readable ∧ B.readable
  back h :=
    let a := A.back h.1
    let b := B.back h.2
    { put x := (a.put x.1, b.put x.2)
      read y := (a.read y.1, b.read y.2)
      represents x := ⟨a.represents x.1, b.represents x.2⟩
      recovers e := Prod.ext (a.recovers e.1) (b.recovers e.2) }

def list (A : Relation α β) : Relation (List α) (List β) where
  rel := List.Forall₂ A.rel
  readable := A.readable
  back h :=
    let a := A.back h
    { put := List.map a.put
      read := List.map a.read
      represents xs := by induction xs with
        | nil => exact .nil
        | cons x _ ih => exact .cons (a.represents x) ih
      recovers e := by induction e with
        | nil => rfl
        | cons e _ ih => exact congrArg₂ List.cons (a.recovers e) ih }

def vector {U : TypeModel} {a : Core.Ty n} {δ : TyEnv n} (w : Nat) (A : Relation α (@Val _ U δ a)) :
    Relation (Fin w → α) (@Val _ U δ (code a w)) where
  rel xs ys := ∃ zs, ys = encode a w δ zs ∧ ∀ i, A.rel (xs i) (zs i)
  readable := A.readable
  back h :=
    let r := A.back h
    { put xs := encode a w δ (fun i => r.put (xs i))
      read ys i := r.read (decode a w δ ys i)
      represents xs := ⟨_, rfl, fun i => r.represents (xs i)⟩
      recovers e := by
        obtain ⟨zs, rfl, hzs⟩ := e
        rw [decode_encode]; exact funext fun i => r.recovers (hzs i) }

end Relation

variable (T U : TypeModel) (δ : TyEnv n)

def namedRelation (c : TypeCtor) (ws : Fin c.numArity → Nat) (ts us : Fin c.arity → Core.Ty n)
    (args : ∀ i, Relation (@Val _ (types T) δ (ts i)) (@Val _ U δ (us i))) :
    Relation (@Val _ (types T) δ (.named c ws ts)) (@Val _ U δ (named c ws us)) :=
  if h : vectorHead = c then by subst c; exact .vector (ws 0) (args 0)
  else if b : bitHead = c then by subst c; exact .same Bool
  else .foreign _ _

/-- Arrows quantify over *related* inputs, including arbitrary functions
that preserve the invariant. Vectors pass their coordinates in order. -/
def relation : (a : Core.Ty n) → Relation (@Val _ (types T) δ a) (@Val _ U δ (translate a))
  | .param _ | .bool | .nat => .same _
  | .list a => .list (relation a)
  | .prod a b => .prod (relation a) (relation b)
  | .arr a b => .arr (relation a) (relation b)
  | .named c ws ts => namedRelation T U δ c ws ts _ (fun i => relation (ts i))

end Silmaril.Logic.Lem.Numeric.Vector.Church
