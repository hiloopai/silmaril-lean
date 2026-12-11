module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.ToHOL.Defs

/-! # Checking field aliases and representation operands at their declaration sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {r : Rules}
  {w : World} {s : Scope}

def resolve (ns : Namespace) (p : Surface.Path) :
    Check {k // ns.fieldAt (components p) = some k} :=
  match ns.fieldAt (components p) with
  | some k => .ok ⟨k, rfl⟩
  | none => reject p.root.span "unknown record field"

def plan (s : Scope) : Surface.DeclNode → Option (Check Publication)
  | .directive (.asciiRep _ .field p _) | .directive (.termRep _ .field p ..) =>
    some ((resolve s.visible p).map (annotateKey ·.val))
  | _ => none

def subject (P : Datatype.Adapter.Prepared) (t : Surface.Target) (s : Scope) (p : Surface.Path)
    (xs : List Surface.Name) (rep : Surface.TermRep) : Check (Subject P t s p xs rep) := do
  let ⟨k, hk⟩ ← resolve s.visible p
  let some f := P.fieldSignature? s.visible p | reject p.root.span "missing ordinary record selector"
  let some ⟨shape, source⟩ := s.visible.fieldBinding p | reject p.root.span "missing selector grouping"
  let ⟨sig, scheme⟩ := asSignature (inferredNames f.scheme.arity) f.scheme (by simp [inferredNames])
  if free : locked t s.visible p k = false then
    if ok : shape.scheme = sig.scheme ∧ operandsOK .field (arity sig.result) xs rep ∧
        formalsOK s.visible (xs.map variablePattern) then
      match h : inputs shape sig xs with
      | some args => return ⟨k, hk, f, shape, source, sig, scheme, ok.1, ok.2.1, ok.2.2, args, h, free⟩
      | none => reject p.root.span "missing field formal grouping"
    else reject p.root.span "invalid field representation operands or selector scheme"
  else reject p.root.span "duplicate field target representation"

/-- Detect a reference to the selector itself, including a different
spelling or type instance. Compare the allocated symbol, never a value key. -/
def usesSelector {ns p} (f : Datatype.Adapter.FieldSignature P ns p)
    (data : Component (P.rules t) r P.types) (hr : w.rules = some r) (hd : w.types = P.types)
    {sig : Scheme} (body : Body w.frag sig) : Bool :=
  letI := P.types
  let ops := includeThrough (data.includes hr hd)
    (includeThrough (Datatype.Adapter.ordinaryOps P.nested _) f.active.law.inclusion)
  let sel := ops.hom f.scheme
    (f.active.law.symbol f.id.index Datatype.Adapter.anchor f.id.record.tag (.get f.id.slot))
  (ToHOL.refs body).any fun x =>
    if h : x.scheme = f.scheme then (w.symbolEq _ (h ▸ x.sym) sel).isSome else false

variable (inc : Component (rules P t) r P.types) (data : Component (P.rules t) r P.types)
    (hr : w.rules = some r) (hd : w.types = P.types)

def installEmpty {d pub} (h : Step P t w.frame s d.val pub w.frame []) :
    CheckedInstallation w s d pub :=
  Installation.step (.id w) hr [] (inc.declarationStep _ _ _ _ _ _ (Or.inr h)) (by simp)

def installRep (l : Surface.Span) (dst : Surface.Target) (p : Surface.Path) (xs : List Surface.Name)
    (go : (ps : List String) → RecurKeys w s.visible ps) (on : t == dst) :
    (rep : Surface.TermRep) → (q : Subject P t s p xs rep) → tokenOnly rep = false →
    Check (CheckedInstallation w s ⟨l, .directive (.termRep dst .field p xs rep)⟩ (annotateKey q.key))
  | .replacement rhs, q, internal => do
    let i := q.args.input
    let result := go q.sig.params i.locals i.ctx q.args.keys rhs (some i.result) (some q.args.group.val)
    let ⟨b⟩ ← (result.bind (requireType l i.result)).map ULift.up
    if usesSelector q.selector data hr hd (sig := q.sig.scheme) (q.args.formals.close b.term) then
      reject l "circular field target representation"
    else
      return Installation.step (.id w) hr [b.declPremise]
        (inc.declarationStep _ _ _ _ _ _ (Or.inr (Step.typed (w := w.frame) q b.term on internal)))
        (by simpa [DeclPremise.Lowered, Checked.declPremise] using b.lowers)
  | _, _, _ => reject l "unsupported field representation format"

def install (pub : Publication) (go : (ps : List String) → RecurKeys w s.visible ps) :
    (d : Surface.Decl) → Option (Check (CheckedInstallation w s d pub))
  | ⟨l, .directive (.asciiRep ts .field p name)⟩ => some do
    let ⟨⟨k, hk⟩⟩ ← (resolve s.visible p).map ULift.up
    if ok : active t (.directive (.asciiRep ts .field p name)) ∧ simpleAscii name ∧ annotateKey k = pub then
      return ok.2.2 ▸ installEmpty inc hr (.ascii ok.1 hk ok.2.1)
    else reject l "invalid field ASCII declaration"
  | ⟨l, .directive (.termRep dst .field p xs rep)⟩ => some do
    let ⟨q⟩ ← (subject P t s p xs rep).map ULift.up
    if ok : (t == dst) ∧ annotateKey q.key = pub then
      if token : tokenOnly rep then
        return ok.2 ▸ installEmpty inc hr (.external q ok.1 token)
      else
        return ok.2 ▸ (← installRep inc data hr hd l dst p xs go ok.1 rep q (Bool.eq_false_iff.mpr token))
    else reject l "invalid field representation job"
  | _ => none

def hooks : Hooks (some r) P.types where
  plan _ s d := plan s d.val
  installKeys _ hr hd _ d pub go := install inc data hr hd pub go d

end Silmaril.Logic.Lem.Directives.Linker.Field
