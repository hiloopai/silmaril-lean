module

public import Silmaril.Logic.Lem.Shallow.Sized.Conditional.Defs
public import Silmaril.Logic.Lem.Scheduling.Execution.Defs

/-! # Length-polymorphic obligations at cuts in the ordinary Lem compiler history -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration

/-- Only written numeric parameters select the family checker. An
unsupported sized job must fail there, never become a fixed claim. -/
def indexed : Job → Bool
  | .claim _ _ _ e => !(parameters e.val).sizes.isEmpty
  | _ => false

/-- Both indices include the actual jobs with their lexical scopes.
Only claim jobs can leave the ordinary compiler's list. -/
inductive Route : List Job → List Job → Type where
  | done : Route [] []
  | keep {j xs ys} : indexed j = false → Route xs ys → Route (j :: xs) (j :: ys)
  | family {k ns kind e xs ys} : indexed (.claim k ns kind e) = true →
      Route xs ys → Route (.claim k ns kind e :: xs) ys

def route : (xs : List Job) → Σ ys, Route xs ys
  | [] => ⟨[], .done⟩
  | j :: xs =>
    let ⟨ys, r⟩ := route xs
    match j with
    | .claim k ns kind e =>
      match h : indexed (.claim k ns kind e) with
      | true => ⟨ys, .family h r⟩
      | false => ⟨_ :: ys, .keep h r⟩
    | .definition .. | .install .. => ⟨_ :: ys, .keep rfl r⟩

variable {w v z : World} {xs ys : List Job}

/-- An ordinary claim retains its checked body too. A pending family
retains the world and its entire remaining extension. -/
inductive Site (v : World) where
  | fixed (q : Obligation v)
  | family (k : Key) (ns : Namespace) (kind : Surface.ClaimKind) (e : Surface.Expr)
      (origin : World) (suffix : Extension origin v)

def Site.job : Site v → Job
  | .fixed q => q.job
  | .family k ns kind e .. => .claim k ns kind e

/-- A family consumes no ordinary job. In particular, it cannot see
the installation or definition at the head of the remaining code. -/
def Route.sites {xs ys : List Job} {w v : World} : Route xs ys → Code w ys v → List (Site v)
  | .done, _ => []
  | .family (k := k) (ns := ns) (kind := kind) (e := e) _ r, c =>
    .family k ns kind e w c.extension :: r.sites c
  | .keep _ r, .install _ _ c => r.sites c
  | .keep _ r, .defn _ _ _ _ c => r.sites c
  | .keep _ r, .claim (k := k) (ns := ns) (kind := kind) (e := e) q c =>
    .fixed ⟨k, kind, e, ns, w, q, c.extension⟩ :: r.sites c

inductive Goal (v : World) where
  | fixed (q : Obligation v)
  | family {origin : World} (q : Sized.Claim origin) (suffix : Extension origin v)
  | conditional {w : World} (k : Key) (ns : Namespace) (kind : Surface.ClaimKind) (logical : kind ≠ .assertion)
      (e : Surface.Expr) (body : Conditional.Body w ns e.val) (suffix : Extension w v)

def Goal.site : Goal v → Site v
  | .fixed q => .fixed q
  | .family q ext => .family q.key q.scope q.kind q.source _ ext
  | .conditional k ns kind _ e _ ext => .family k ns kind e _ ext

def Site.map (f : Extension v z) : Site v → Site z
  | .fixed q => .fixed (q.map f)
  | .family k ns kind e w ext => .family k ns kind e w (ext.comp f)

def Site.ordinary? : Site v → Option (Obligation v)
  | .fixed q => some q
  | .family .. => none

def Goal.job (x : Goal v) := x.site.job

def Goal.key : Goal v → Key
  | .fixed q => q.key
  | .family q _ => q.key
  | .conditional k .. => k

def Goal.map (f : Extension v z) : Goal v → Goal z
  | .fixed q => .fixed (q.map f)
  | .family q ext => .family q (ext.comp f)
  | .conditional k ns kind h e q ext => .conditional k ns kind h e q (ext.comp f)

theorem Goal.map_job (f : Extension v z) (x : Goal v) : (x.map f).job = x.job := by cases x <;> rfl

theorem Goal.map_site (f : Extension v z) (x : Goal v) : (x.map f).site = x.site.map f := by cases x <;> rfl

/-- The reader can inspect the notes at the site, never those of the final world. -/
structure Reader (v : World) where
  conditional? : (w : World) → w.rules = v.rules → Option (Conditional.Inventory w × Bool)
  full? : (w : World) → w.rules = v.rules → w.types = v.types → Option (@Sugar.Full w.types _ w.runtime)

def Reader.forward (r : Reader w) (f : Extension w v) : Reader v where
  conditional? x hx := r.conditional? x (hx.trans f.rules_eq)
  full? x hx hd := r.full? x (hx.trans f.rules_eq) (hd.trans f.types_eq)

def fill (read : Reader v) (fuel : Nat) : (sites : List (Site v)) → Check {xs : List (Goal v) // xs.map Goal.site = sites}
  | [] => .ok ⟨[], rfl⟩
  | .fixed q :: more => do
    let tail ← fill read fuel more
    return ⟨.fixed q :: tail.val, congrArg (List.cons _) tail.property⟩
  | .family k ns kind e atWorld ext :: more =>
    letI := logicalDec kind
    if h : kind ≠ .assertion then do
      match read.conditional? atWorld ext.rules_eq.symm with
      | some (inv, ranges) =>
        let body ← Conditional.checkBody atWorld ns fuel e inv ranges
        let tail ← fill read fuel more
        return ⟨.conditional k ns kind h e body ext :: tail.val, congrArg (List.cons _) tail.property⟩
      | none =>
        let full? := read.full? atWorld ext.rules_eq.symm ext.types_eq.symm
        let body ← (checkBody atWorld ns fuel e full?).map ULift.up
        let tail ← fill read fuel more
        return ⟨.family ⟨k, ns, kind, h, e, body.down⟩ ext :: tail.val, congrArg (List.cons _) tail.property⟩
    else reject e.span "expected a sized lemma or theorem"

end Silmaril.Logic.Lem.Shallow.Sized.History
