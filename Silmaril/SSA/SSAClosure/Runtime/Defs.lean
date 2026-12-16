module

public import Silmaril.SSA.SSAClosure.Defs
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# A concrete runtime for recursive environments

Positive first-order trees implement the two new primitives. No primitive
interprets a function body. Effects use Neel Krishnaswami's relational model.
-/

@[expose] public section

namespace SSA.Closure

open Schema
open CategoryTheory

/-- Finite but unbounded saved data. The type index prevents a site from
being applied at a different argument class, even inside a saved closure. -/
inductive Datum (M : Schema) (G : M.Ground → Type) : M.T → Type
  | atom {a} (x : G a) : Datum M G (.base (.inl a))
  | saved {k E} (i : M.Site k E) (env : Datum M G (frame E)) : Datum M G (.base (.inr k))
  | unit : Datum M G .unit
  | pair {A B} (x : Datum M G A) (y : Datum M G B) : Datum M G (.prod A B)
  | inl {A B} (x : Datum M G A) : Datum M G (.sum A B)
  | inr {A B} (y : Datum M G B) : Datum M G (.sum A B)

variable {M : Schema} {G : M.Ground → Type}

namespace Datum

def base (M : Schema) (G : M.Ground → Type) : M.Ground ⊕ M.Kind → Type
  | .inl a => G a
  | .inr k => Datum M G (M.code k)

abbrev V (G : M.Ground → Type) (A : M.T) := Ty.interp (base M G) A

def store : (A : M.T) → V G A → Datum M G A
  | .base (.inl _), x => .atom x
  | .base (.inr _), f => f
  | .unit, _ => .unit
  | .zero, x => x.elim
  | .prod A B, p => .pair (store A p.1) (store B p.2)
  | .sum A _, .inl a => .inl (store A a)
  | .sum _ B, .inr b => .inr (store B b)

def load : {A : M.T} → Datum M G A → V G A
  | _, .atom x => x
  | _, .saved i e => .saved i e
  | _, .unit => ()
  | _, .pair x y => (load x, load y)
  | _, .inl x => .inl (load x)
  | _, .inr y => .inr (load y)

end Datum

open Datum (V)

/-- Direct source control transfer, naming a site rather than a sum tag. -/
inductive Call (M : Schema) (G : M.Ground → Type) where
  | enter {k E} (i : M.Site k E) (env : V G (frame E)) (arg : V G (M.arg k))

/-- The selected site and saved environment come from the closure alone. -/
def resume {k : M.Kind} : Datum M G (M.code k) → V G (M.arg k) → Call M G
  | .saved i values, a => .enter i values.load a

/-- Inject the site's payload at its table position. -/
def tag {k : M.Kind} {E : List M.T} : {s : List (M.Kind × List M.T)} →
    At s (k, E) → V G (frame E) × V G (M.arg k) → V G (M.packet s)
  | _, .here, p => .inl p
  | _, .there i, p => .inr (tag i p)

def Call.encode : Call M G → V G (M.packet M.sites)
  | .enter i env a => tag i (env, a)

/-- Only the interpretation of the user's data and original instructions
is an input. The implementation of save and request is fixed. -/
structure Runtime (M : Schema) where
  ground : M.Ground → Type
  pureOp : (p : M.POp) → V ground (M.psrc p) → V ground (M.ptrg p)
  effectOp : (f : M.EOp) → V ground (M.esrc f) → Set (V ground (M.etrg f))

namespace Runtime

variable (I : Runtime M)

abbrev val (A : M.T) := V I.ground A

def pop : (p : M.Op) → I.val (M.sig.psrc p) → I.val (M.sig.ptrg p)
  | .user p, a => I.pureOp p a
  | .save i, e => Datum.saved i (Datum.store _ e)
  | .request _, (.saved i e, a) => tag i (e.load, a)

def model : Interp M.sig TypeModel.rel where
  base := Datum.base M I.ground
  pop p := ↾(I.pop p)
  eop f := I.effectOp f

abbrev ctx (Γ : Ctx M.sig) := I.model.ctx Γ

/-- Contexts are semantic tuples. These maps expose their product type. -/
def pack : (E : Ctx M.sig) → I.ctx E → I.val (frame E)
  | [], _ => ()
  | _ :: E, γ => (pack E γ.1, γ.2)

def locals : (E : Ctx M.sig) → I.val (frame E) → I.ctx E
  | [], _ => ()
  | _ :: E, p => (locals E p.1, p.2)

/-- Lexical description of a closure, before choosing a representation.
The existential hides the free context from users of the argument class. -/
abbrev Binding (k : M.Kind) := Σ E : Ctx M.sig, M.Site k E × I.ctx E

def freeze {k : M.Kind} : I.Binding k → Datum M I.ground (M.code k)
  | ⟨E, i, γ⟩ => .saved i (Datum.store _ (I.pack E γ))

def thaw {k : M.Kind} : Datum M I.ground (M.code k) → I.Binding k
  | .saved i e => ⟨_, i, I.locals _ e.load⟩

end Runtime

/-- Read a call packet while advancing the position in the code table. -/
def untag : (s : List (M.Kind × List M.T)) →
    (∀ {k E}, At s (k, E) → M.Site k E) → V G (M.packet s) → Call M G
  | [], _, x => x.elim
  | _ :: _, pos, .inl (e, a) => .enter (pos .here) e a
  | _ :: t, pos, .inr rest => untag t (fun i => pos (.there i)) rest

def decode (p : V G (M.packet M.sites)) : Call M G :=
  untag M.sites (fun i => i) p

end SSA.Closure
