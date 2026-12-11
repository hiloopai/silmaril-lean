module

public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Parameter-changing edges of a simultaneous datatype

The regular group's unit trees describe the shape. A label at each slot
supplies either an external payload or the arguments of the next member.
Recursive heads cannot occur inside these arguments.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core

variable {H : Header}

abbrev Instance (c : TypeCtor) := Sizes c.numArity × TyEnv c.arity
abbrev External (H : Header) (c : TypeCtor) :=
  {t : Template c.arity c.numArity // t.Uses H.old}

/-- The skeleton carries no external data. Its atom is a placeholder. -/
inductive Label (heads : H.Index → TypeCtor) (p : TypeCtor) : Field H → Type
  | atom (t : External H p) : Label heads p (.atom ⟨.bool, trivial⟩)
  | child (i : H.Index) (ws : Fin (heads i).numArity → NumExpr p.numArity)
      (ts : Fin (heads i).arity → External H p) : Label heads p (.member i)
  | prod {a b} (x : Label heads p a) (y : Label heads p b) : Label heads p (.prod a b)
  | list {a} (x : Label heads p a) : Label heads p (.list a)

variable {heads : H.Index → TypeCtor} {p : TypeCtor}

def Label.template : {s : Field H} → Label heads p s → Template p.arity p.numArity
  | _, .atom t => t.1
  | _, .child i ws ts => .named (heads i) ws (fun j => (ts j).1)
  | _, .prod x y => .prod x.template y.template
  | _, .list x => .list x.template

/-- A member can run at a different parameter assignment at every depth. -/
def Context (heads : H.Index → TypeCtor) : Field H → Type 1
  | .atom _ => HOL.Pointed
  | .member i => Instance (heads i)
  | .prod a b => Context heads a × Context heads b
  | .list a => Context heads a

def Label.context (I : TypeModel) (q : Instance p) :
    {s : Field H} → Label heads p s → Context heads s
  | _, .atom t => @Ty.denote _ I q.2 (t.1.erase q.1)
  | _, .child _ ws ts => (fun j => (ws j).eval q.1, fun j => @Ty.denote _ I q.2 ((ts j).1.erase q.1))
  | _, .prod x y => (x.context I q, y.context I q)
  | _, .list x => x.context I q

structure Labels (G : Group H) (heads : H.Index → TypeCtor) where
  slot (i : H.Index) (c : G.Tag i) (j : G.Slot i c) : Label heads (heads i) (G.field i c j)

variable {G : Group H}
namespace Labels

variable (L : Labels G heads) (I : TypeModel)

def tuple {k} (a : Fin k → HOL.Pointed) : HOL.Pointed :=
  ⟨(j : Fin k) → (a j).carrier, fun j => (a j).point⟩

/-- Only the *values* at the leaves are stored. The large type environments
are computed from the root and the edge labels, keeping the carrier small. -/
def payload : {s : Field H} → G.Seed s → Context heads s → HOL.Pointed
  | _, .atom .., q => q
  | _, .node i c xs, q => tuple fun j => payload (xs j) ((L.slot i c j).context I q)
  | _, .pair x y, q => prodCarrier (payload x q.1) (payload y q.2)
  | _, .many _ xs, q => tuple fun j => payload (xs j) q

def Value (s : Field H) (q : Context heads s) : Type :=
  Σ t : G.Seed s, (L.payload I t q).carrier

def inhabit {s : Field H} (seed : G.Seed s) (q : Context heads s) : L.Value I s q :=
  ⟨seed, (L.payload I seed q).point⟩

structure Checked (G : Group H) (heads : H.Index → TypeCtor) where
  distinct : ∀ i j, heads i = heads j → i = j
  fresh : ∀ i, heads i ∉ H.old
  seed : (i : H.Index) → G.Seed (.member i)

/-- A finite shape witnesses nonemptiness at all parameter assignments. -/
def check? (G : Group H) (heads : H.Index → TypeCtor) : Option (Checked G heads) :=
  if d : ∀ i j, heads i = heads j → i = j then
    if f : ∀ i, heads i ∉ H.old then
      let p := G.pool H.names.length
      if full : ∀ i, (p i).isSome then some ⟨d, f, fun i => (p i).get (full i)⟩ else none
    else none
  else none

def meaning (ok : Checked G heads) (i : H.Index) : (heads i).Meaning :=
  fun ν δ => ⟨L.Value I (.member i) (ν, δ), L.inhabit I (ok.seed i) (ν, δ)⟩

@[instance_reducible] def install (ok : Checked G heads) : TypeModel :=
  bindHeads I heads (L.meaning I ok)

def Realizes : Prop :=
  ∀ i ν δ, (I.interpret (heads i) ν δ).carrier = L.Value I (.member i) (ν, δ)

end Labels
end Silmaril.Logic.Lem.Datatype.Indexed
