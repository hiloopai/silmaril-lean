module

public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # A typed unavailable default followed by a selected Lem inline

Keep the local promise open while checking the bare reference at its
original type. Only the following inline supplies an implementation.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback
open Elaboration

/-- Restrict the inactive body to a single located reference without
binders or annotations. -/
structure Bare where
  head : Surface.Span
  name : Surface.Name
  body : Surface.Span
  ref : Surface.Path

def Bare.binding (a : Bare) : Surface.Binding Surface.Expr :=
  ⟨.value ⟨a.head, .app ⟨a.name, []⟩ []⟩, none, ⟨a.body, .ident a.ref⟩⟩

def Bare.node (a : Bare) : Surface.DeclNode := .value (.inline .all a.binding)

def bare? : (d : Surface.DeclNode) → Option {a : Bare // d = a.node}
  | .value (.inline .all ⟨.value ⟨h, .app ⟨x, []⟩ []⟩, none, ⟨l, .ident p⟩⟩) =>
    some ⟨⟨h, x, l, p⟩, rfl⟩
  | _ => none

structure Override where
  targets : List Surface.Target
  binding : Surface.Binding Surface.Expr

def Override.node (o : Override) : Surface.DeclNode :=
  .value (.inline (.only o.targets) o.binding)

def Override.matches (o : Override) (t : Surface.Target) (x : String) : Prop :=
  selected t (.only o.targets) ∧ ∃ y e, bindingRhs o.binding = some (y, e) ∧ y.val = x

inductive Adjacent (a : Bare) (o : Override) : List Surface.Decl → Prop
  | here {l m ds} : Adjacent a o (⟨l, a.node⟩ :: ⟨m, o.node⟩ :: ds)
  | skip {d ds} : Adjacent a o ds → Adjacent a o (d :: ds)

/-- Two original declarations in the same top-level block. -/
def Pair (t : Surface.Target) (inputs : List Surface.File) (owner : Key) (a : Bare) (o : Override) : Prop :=
  o.matches t a.name.val ∧ ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ owner = [n] ∧ Adjacent a o f.decls

def next (t : Surface.Target) (x : String) : (d : Surface.DeclNode) →
    Option {o : Override // d = o.node ∧ o.matches t x}
  | .value (.inline (.only ts) b) =>
    match h : bindingRhs b with
    | some (n, e) =>
      if ok : selected t (.only ts) ∧ n.val = x then
        some ⟨⟨ts, b⟩, rfl, ok.1, n, e, h, ok.2⟩
      else none
    | none => none
  | _ => none

/-- The selected override immediately follows the current declaration.
`Build.install_site` identifies the head of the suffix with the job. -/
def Follows (t : Surface.Target) (a : Bare) (o : Override) (ds : List Surface.Decl) : Prop :=
  o.matches t a.name.val ∧ ∃ m tail, ds.tail = ⟨m, o.node⟩ :: tail

def following (t : Surface.Target) (a : Bare) : (ds : List Surface.Decl) →
    Option {o : Override // Follows t a o ds}
  | _ :: ⟨m, d⟩ :: tail => do
    let ⟨o, h, chosen⟩ ← next t a.name.val d
    return ⟨o, chosen, m, tail, by rw [h]; rfl⟩
  | _ => none

/-- No placeholder symbol is installed. Only the type of the inactive
default can be instantiated in this scope. -/
structure Typed (s : Scope) (a : Bare) (sig : Signature) (k : Key) : Prop where
  primary : a.name.val ∉ s.aliases
  fresh : a.name.val ∉ s.defined
  pending : s.pending.lookup a.name.val = some sig
  resolved : s.visible.Resolves (components a.ref) k
  typed : ∃ old : Signature, s.visible.unavailableAt k = some old ∧
    ∃ σ : Fin old.params.length → Core.Ty sig.params.length, old.result.subst σ = sig.result

inductive Defers (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop
  | missing {a o sig k} : Follows t a o s.remaining → Typed s a sig k →
      w.lookup k = none → w.familyAt k = none → w.lookup (s.key a.name.val) = none →
      locked t s.visible ⟨a.name, []⟩ (s.key a.name.val) = false →
      Defers t w s a.node (annotateKey (s.key a.name.val)) w

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Defers t w s d.val p v

structure Choice (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) where
  a : Bare
  key : Key
  origin : d = a.node
  selected : ∃ o, Follows t a o s.remaining
  typed : ∃ sig, Typed s a sig key
  free : locked t s.visible ⟨a.name, []⟩ (s.key a.name.val) = false

/-- Defer only to the immediately following sibling in the actual input.
An implemented default always goes through the ordinary equation check. -/
def choose (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) :
    Option (Check (Choice t s d)) := do
  let ⟨a, ha⟩ ← bare? d
  let x := a.name.val
  let ⟨k, resolved⟩ ← (s.visible.resolve a.body (components a.ref)).toOption
  match ho : s.visible.unavailableAt k with
  | none => none
  | some old =>
    let ⟨o, selected⟩ ← following t a s.remaining
    match hs : s.pending.lookup x with
    | none => return reject a.head "unavailable inline default needs a local signature"
    | some sig =>
      if h : x ∉ s.aliases ∧ x ∉ s.defined ∧ locked t s.visible ⟨a.name, []⟩ (s.key x) = false then
        return (arguments old.scheme sig.result a.body).map fun args =>
          ⟨a, k, ha, ⟨o, selected⟩, ⟨sig, h.1, h.2.1, hs, resolved, old, ho, args.val, args.property⟩, h.2.2⟩
      else return reject a.head "unavailable inline default is not a fresh primary"

/-- The linker supplies the cursor in both planning and installation,
including for continuations. Compose before the generic directive rules. -/
def adapter (t : Surface.Target) (D : Core.TypeModel) : Adapter (rules t) D := fun _ inc => {
  plan _ s d := (choose t s d.val).map fun r => r.map fun c => annotateKey (s.key c.a.name.val)
  install w hr _ s d pub _ := (choose t s d.val).map fun r => r.bind fun c =>
    if ok : w.lookup c.key = none ∧ w.familyAt c.key = none ∧ w.lookup (s.key c.a.name.val) = none ∧
        annotateKey (s.key c.a.name.val) = pub then
      .ok ⟨w, .id w, _, hr, inc.rules.2.2.1 _ _ _ _ _ (by
        obtain ⟨a, k, he, ⟨o, pair⟩, ⟨sig, typed⟩, free⟩ := c
        change Defers t w.frame s d.val pub w.frame
        rw [he, ← ok.2.2.2]; exact .missing pair typed ok.1 ok.2.1 ok.2.2.1 free)⟩
    else reject d.span "inconsistent unavailable inline default" }

/-- The selected source RHS implements the original pending key at the
full promised signature. The missing default has no claimed value. -/
def Implements (v : World) (s : Scope) (a : Bare) (o : Override) : Prop :=
  ∃ (sig : Signature) (missing : Key) (x : Surface.Name) (rhs : Surface.Expr),
    Typed s a sig missing ∧ bindingRhs o.binding = some (x, rhs) ∧ x.val = a.name.val ∧
    let after := s.install (annotateKey (s.key a.name.val)) a.node
    ∃ b : Body v.frag sig.scheme,
      Lowers v after.visible sig.params [] Fin.elim0 rhs.val sig.result b.erase ∧
      Denotes v.frame v.frame (s.key a.name.val) sig b

/-- Source provenance at a particular installation, with both original
spans and the exact tail. Includes nested module blocks. -/
structure Site (t : Surface.Target) (inputs : List Surface.File) (s : Scope)
    (l : Surface.Span) (a : Bare) (m : Surface.Span) (o : Override) : Prop where
  selected : o.matches t a.name.val
  source : ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ s.sourceFile = some f ∧
    BlockIn [n] f.decls s.path s.block
  position : ∃ before tail, s.block = before ++ s.remaining ∧
    s.remaining = ⟨l, a.node⟩ :: ⟨m, o.node⟩ :: tail

/-- A deferred installation has a second job in the same development.
The selected source implements the promised scheme in the final world. -/
def Discharged {r : Rules} {D : Core.TypeModel} {inputs} (b : DevelopmentWith r D inputs)
    (s : Scope) (l : Surface.Span) (a : Bare) (p : Publication) : Prop :=
  p = annotateKey (s.key a.name.val) ∧ ∃ m o q, Site r.target inputs s l a m o ∧
    Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.files.jobs ∧
    Realized r.target (s.install p a.node) o.node q b.world ∧ Implements b.world s a o

end Silmaril.Logic.Lem.Directives.Linker.Fallback
