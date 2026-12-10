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

local instance : DecidableEq Surface.Position := fun x y => by
  cases x; cases y; simp only [Surface.Position.mk.injEq]; infer_instance

local instance : DecidableEq Surface.Span := fun x y => by
  cases x; cases y; simp only [Surface.Span.mk.injEq]; infer_instance

local instance : DecidableEq Surface.Name := fun x y => by
  cases x; cases y; simp only [Surface.Located.mk.injEq]; infer_instance

local instance : DecidableEq Surface.Path := fun x y => by
  cases x; cases y; simp only [Surface.Path.mk.injEq]; infer_instance

/-- Restrict the inactive body to a single reference without binders or
annotations. Compare the original names and locations in the input. -/
structure Bare where
  head : Surface.Span
  name : Surface.Name
  body : Surface.Span
  ref : Surface.Path
  deriving DecidableEq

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

def first (t : Surface.Target) (a : Bare) : (ds : List Surface.Decl) →
    Option {o : Override // o.matches t a.name.val ∧ Adjacent a o ds}
  | ⟨l, d⟩ :: ⟨m, e⟩ :: ds => do
    let ⟨b, hb⟩ ← bare? d
    if h : b = a then
      let ⟨o, ho, chosen⟩ ← next t a.name.val e
      return ⟨o, chosen, by rw [hb, h, ho]; exact .here⟩
    else none
  | _ => none

def scan (t : Surface.Target) (a : Bare) : (ds : List Surface.Decl) →
    Option {o : Override // o.matches t a.name.val ∧ Adjacent a o ds}
  | [] => none
  | d :: ds => first t a (d :: ds) <|> (scan t a ds).map fun o => ⟨o.val, o.property.1, .skip o.property.2⟩

def findPair (t : Surface.Target) (inputs : List Surface.File) (owner : Key) (a : Bare) :
    Option {o : Override // Pair t inputs owner a o} :=
  inputs.attach.findSome? fun ⟨f, hf⟩ =>
    match h : moduleName f with
    | none => none
    | some n =>
      if path : owner = [n] then
        (scan t a f.decls).map fun o => ⟨o.val, o.property.1, f, hf, n, h, path, o.property.2⟩
      else none

/-- No placeholder symbol is installed. Only the type of the inactive
default can be instantiated in this scope. -/
structure Typed (s : Scope) (a : Bare) (sig : Signature) (k : Key) : Prop where
  primary : a.name.val ∉ s.aliases
  fresh : a.name.val ∉ s.defined
  pending : s.pending.lookup a.name.val = some sig
  resolved : s.visible.Resolves (components a.ref) k
  typed : ∃ old : Signature, s.visible.unavailableAt k = some old ∧
    ∃ σ : Fin old.params.length → Core.Ty sig.params.length, old.result.subst σ = sig.result

inductive Defers (t : Surface.Target) (fs : List Surface.File) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop
  | missing {a o sig k} : Pair t fs s.path a o → Typed s a sig k →
      w.lookup k = none → w.familyAt k = none → w.lookup (s.key a.name.val) = none →
      locked t s.visible ⟨a.name, []⟩ (s.key a.name.val) = false →
      Defers t fs w s a.node (annotateKey (s.key a.name.val)) w

def rules (t : Surface.Target) (inputs : List Surface.File) : Rules where
  target := t
  declaration w s d p v := Defers t inputs w s d.val p v

structure Choice (t : Surface.Target) (inputs : List Surface.File) (s : Scope) (d : Surface.DeclNode) where
  a : Bare
  key : Key
  origin : d = a.node
  selected : ∃ o, Pair t inputs s.path a o
  typed : ∃ sig, Typed s a sig key
  free : locked t s.visible ⟨a.name, []⟩ (s.key a.name.val) = false

/-- Defer only when the original inputs include the selected declaration.
An implemented default always goes through the ordinary equation check. -/
def choose (t : Surface.Target) (inputs : List Surface.File) (s : Scope) (d : Surface.DeclNode) :
    Option (Check (Choice t inputs s d)) := do
  let ⟨a, ha⟩ ← bare? d
  let x := a.name.val
  let ⟨k, resolved⟩ ← (s.visible.resolve a.body (components a.ref)).toOption
  match ho : s.visible.unavailableAt k with
  | none => none
  | some old =>
    let ⟨o, selected⟩ ← findPair t inputs s.path a
    match hs : s.pending.lookup x with
    | none => return reject a.head "unavailable inline default needs a local signature"
    | some sig =>
      if h : x ∉ s.aliases ∧ x ∉ s.defined ∧ locked t s.visible ⟨a.name, []⟩ (s.key x) = false then
        return (arguments old.scheme sig.result a.body).map fun args =>
          ⟨a, k, ha, ⟨o, selected⟩, ⟨sig, h.1, h.2.1, hs, resolved, old, ho, args.val, args.property⟩, h.2.2⟩
      else return reject a.head "unavailable inline default is not a fresh primary"

/-- Use the actual parsed inputs. Put these hooks before the generic
directive policy and enable the common unavailable-signature policy. -/
def adapter (t : Surface.Target) (D : Core.TypeModel) (inputs : List Surface.File) :
    Adapter (rules t inputs) D := fun _ inc => {
  plan _ s d := (choose t inputs s d.val).map fun r => r.map fun c => annotateKey (s.key c.a.name.val)
  install w hr _ s d pub _ := (choose t inputs s d.val).map fun r => r.bind fun c =>
    if ok : w.lookup c.key = none ∧ w.familyAt c.key = none ∧ w.lookup (s.key c.a.name.val) = none ∧
        annotateKey (s.key c.a.name.val) = pub then
      .ok ⟨w, .id w, _, hr, inc.rules.2.2.1 _ _ _ _ _ (by
        obtain ⟨a, k, he, ⟨o, pair⟩, ⟨sig, typed⟩, free⟩ := c
        change Defers t inputs w.frame s d.val pub w.frame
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

end Silmaril.Logic.Lem.Directives.Linker.Fallback
