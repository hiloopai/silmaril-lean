module

public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Development.Continuation.Thms

/-! # Lexical independence and implicit terms over an earlier world -/

@[expose] public section
namespace Silmaril.Logic.Lem
open Core

namespace Inference
variable {F G : Fragment}

/-- Change only the resolved global identities. Local indices and schemes stay fixed. -/
def Expr.map (f : Hom F G) : {d : Nat} → Expr F d → Expr G d
  | _, .var i => .var i
  | _, .global s => .global (f _ s)
  | _, .bool b => .bool b
  | _, .lam body => .lam (body.map f)
  | _, .app g x => .app (g.map f) (x.map f)

end Inference

namespace Elaboration

/-- Every transitive requirement of an interface names a registered file. -/
def Registry.Closed (reg : Registry) : Prop :=
  ∀ m ∈ reg, m.2.requires ⊆ reg.map Prod.fst

namespace Scheduling.Isolation
open Surface (File)

/-- Hidden from this client's initial scope, which uses full source paths. -/
def Hidden (fs : List File) (f : File) : Prop :=
  ∀ g ∈ fs, ∀ x, moduleName g = some x → [x] ∉ f.imports.map components

/-- May share dependencies in the preceding registry. -/
def Independent (fs : List File) : Prop := ∀ f ∈ fs, Hidden fs f

/-- The earlier world can resolve and rigidly check this claim in its recorded scope. -/
def Determined (w : World) : Job → Prop
  | .claim _ ns _ e => ∃ (z : Inference.Expr w.frag 0) (b : ClosedBool w.frag),
      Resolved w ns [] e.val z ∧ Inference.check Fin.elim0 z .bool = some b
  | _ => True

/-- Without adapters, ordinary resolution fixes every lowering of a resolved tree.
With adapters, require evidence about the tree of this particular claim. -/
def Ordinary {v : World} (c : Claim v) : Prop :=
  v.rules = none ∨ Resolved v c.scope [] c.source.val (Inference.forget c.term.erase)

/-- Lookup by key does not depend on priority among distinct claim jobs. -/
def UniqueJob (jobs : List Job) (k : Key) : Prop :=
  ∀ ns kind e ns' kind' e', Job.claim k ns kind e ∈ jobs → Job.claim k ns' kind' e' ∈ jobs →
    Job.claim k ns kind e = Job.claim k ns' kind' e'

/-- The part of a development embedding used in ordinary term resolution. -/
structure ScopeMap (u v : World) where
  hom : Hom u.frag v.frag
  names : ∀ k c, u.lookup k = some c → v.lookup k = some (c.map hom)
  data : u.data.comp hom = v.data
  lists : u.lists.comp hom = v.lists

def ScopeMap.ofEmbedding {S T : Lem.Development.Signature} (i : Lem.Development.Embedding S T) :
    ScopeMap S.world T.world :=
  ⟨i.hom, i.names, i.data, i.lists⟩

/-- Inspect the original saved definition even if a directive has replaced its inline expansion. -/
def OrdinaryBody (v : World) (k : Key) (ns : Namespace) (e : Surface.Expr) : Prop :=
  v.rules = none ∨ ∃ h, v.bodyAt k = some h ∧ Resolved v ns [] e.val (Inference.forget h.term.erase)

def Recorded (v : World) (k : Key) (ns : Namespace) (e : Surface.Expr) (s : Scheme) : Prop :=
  (∃ sym, v.lookup k = some ⟨s, sym⟩) ∧ OrdinaryBody v k ns e

/-- A finite chain selected from the definition jobs. Each body resolves and
checks using only imports and earlier members of the chain. -/
inductive Shared (base : World) (jobs : List Job) (l r : World) : World → Prop where
  | imports : Shared base jobs l r base
  | add {w k ns spec e s} {z : Inference.Expr w.frag 0} {a : Body w.frag s} :
      Shared base jobs l r w → Job.definition k ns spec e ∈ jobs → w.lookup k = none →
      Resolved w ns [] e.val z → Inference.check Fin.elim0 z s.body = some a →
      Recorded l k ns e s → Recorded r k ns e s → Shared base jobs l r (w.extend k s a)

instance (fs : List Surface.File) : Decidable (Independent fs) :=
  decidable_of_iff
    (∀ f ∈ fs, ∀ g ∈ fs, ∀ x ∈ (moduleName g).toList, [x] ∉ f.imports.map components)
    (by simp only [Independent, Hidden, Option.mem_toList])

def claimJobs (jobs : List Job) (k : Key) : List Job :=
  jobs.filter fun j => match j with
    | .claim name .. => name == k
    | _ => false

end Scheduling.Isolation
end Elaboration
end Silmaril.Logic.Lem
