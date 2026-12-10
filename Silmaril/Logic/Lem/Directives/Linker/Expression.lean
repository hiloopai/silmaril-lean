module

public import Silmaril.Logic.Lem.Directives.Thms
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Independent expression rules for the Lem directive adapter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

/-- Entries in the referring scope can annotate an imported symbol.
The canonical module is also consulted for local aliases of imported values. -/
def annotations (ns : Namespace) (key : Key) : List Surface.DeclNode :=
  ns.symbols.sources.filterMap fun (k, d) => if k == key then some d else none

def within (ns : Namespace) (owner key : Key) : List Surface.DeclNode :=
  if owner.isEmpty then [] else
    match ns.moduleAt owner with
    | some m => annotations m.val key
    | none => []

def sources (ns : Namespace) (p : Surface.Path) (key : Key) : List Surface.DeclNode :=
  let parent := (components p).dropLast
  annotations ns key ++ within ns parent key ++
    if key.dropLast == parent then [] else within ns key.dropLast key

def isTemplate (target : Surface.Target) : Surface.DeclNode → Bool
  | .value (.inline ts _) => selected target ts
  | .value (.transform .all _) => true
  | .directive (.termRep dst .function _ _ rhs) => !(rhs matches .undefined) && target == dst
  | _ => false

def marked (target : Surface.Target) (ns : Namespace) (p : Surface.Path) (key : Key) : Bool :=
  (sources ns p key).any (isTemplate target)

def headPath : Surface.ExprNode → Option Surface.Path
  | .ident p => some p
  | .app f _ | .typed f _ | .paren f | .block f => headPath f.val
  | _ => none

def inlineHead (target : Surface.Target) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) : Bool :=
  match headPath e with
  | none => false
  | some p => !ls.contains p.root.val &&
      ((ns.resolve p.root.span (components p)).toOption.any fun k => marked target ns p k.val)

/-- Same signature, lookups and designated model, without adapter rules.
Also used for type hints. Those hints never certify a translated child. -/
def ordinaryWorld (w : World) : World :=
  {frag := w.frag, data := w.data, lists := w.lists, lookup := w.lookup,
   model := w.model, types := w.types, runtime := w.runtime}

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- At use sites only the stored *typed* body is specialized. In particular
there is no re-resolution of its free globals at the use site. -/
def insertBody (r : Ref F n) (b : Body F r.scheme) : Term F Γ r.type :=
  Indreln.Binders.rename (fun i => i.elim0)
    (Inline.instantiate r.args (Δ := Fin.elim0) (fun i => i.elim0) b)

/-- Equality at every type assignment and local environment of the designated
model. A global is identified by its canonical entry and complete instance. -/
def Same (w : Frame) (t u : Term w.frag Γ a) : Prop :=
  letI := w.types
  ∀ δ ρ, t.eval w.runtime δ ρ = u.eval w.runtime δ ρ

inductive Unfold (target : Surface.Target) (w : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) : Surface.ExprNode → (a : Ty ps.length) →
    Term w.frag Γ a → Prop where
  | global {p k} (r : Ref w.frag ps.length) (v : Term w.frag Γ r.type) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) k →
      marked target ns p k → w.lookup k = some ⟨r.scheme, r.sym⟩ → Same w v (.global r) →
      Unfold target w ns ps ls Γ (.ident p) r.type v

/-- The common linker checks both children in the unchanged local context.
This rule licenses only an application with their compositional denotation. -/
inductive Apply (target : Surface.Target) (w : Frame) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) :
    Surface.ExprNode → (a : Ty ps.length) → Term w.frag Γ a → List (Premise w.frag ps) → Prop where
  | app {f x a b} (t : Term w.frag Γ (.arr a b)) (u : Term w.frag Γ a)
      (v : Term w.frag Γ b) : inlineHead target ns ls f.val → Same w v (.app t u) →
      Apply target w ns ps ls Γ (.app f x) b v
        [⟨ls, Γ, f.val, .arr a b, t⟩, ⟨ls, Γ, x.val, a, u⟩]

end Silmaril.Logic.Lem.Directives.Linker
