module

public import Silmaril.Logic.Lem.Directives.Linker.External.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern

/-! # Checking backend declarations without interpreting their text -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External
open Core Elaboration

variable {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

local instance : DecidableEq Surface.Target := fun t u =>
  decidable_of_iff (t == u) (by cases t <;> cases u <;> simp +decide)

abbrev Proposal (t s d) := Sorts t s d ⊕ Special t s d

def Proposal.pub : Proposal t s d → Publication
  | .inl u => publication true u.key
  | .inr v => publication false v.key

def propose (t : Surface.Target) (s : Scope) (l : Surface.Span) :
    (d : Surface.DeclNode) → Option (Check (Proposal t s d))
  | .directive (.sorts dst id entries) => some do
    if target : dst = t then
      match h : s.visible.typeAt (components id) with
      | none => reject l "sorts require a visible nominal type"
      | some c =>
        match profile : order s.visible id c with
        | none => reject l "missing nominal parameter order"
        | some kinds =>
          if valid : sortsOK c kinds entries then
            if fresh : free t s.visible id (slot true (c.modulePath ++ [c.name])) then
              return .inl ⟨id, c, entries, by rw [target], h, kinds, profile, valid, fresh⟩
            else reject l "duplicate sorts"
          else reject l "invalid sort positions or empty sort"
    else reject l "sorts not selected"
  | .directive (.termRep dst .function id xs (.special fmt es)) => some do
    let ⟨k, resolved⟩ ← s.visible.resolve l (components id)
    if target : dst = t then
      if valid : fmt ≠ "" ∧ (Format.split fmt.toList).2.length = es.length then
        if locals : formalsOK s.visible (xs.map variablePattern) then
          if fresh : locked t s.visible id k = false ∧ free t s.visible id (slot false k) then
            return .inr ⟨id, k, xs, fmt, es, by rw [target], resolved, valid, locals, fresh⟩
          else reject l "duplicate target representation"
        else reject l "invalid special formals"
      else reject l "invalid special format or operand count"
    else reject l "special format not selected"
  | _ => none

variable {w : World}

/-- Use the enclosing policy for every expression. Each has its own
synthesized type, with no hint from the result of the subject. -/
def operands (go : Bodies w s.visible) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    (es : List Surface.Expr) → Check {hs : List (Hole w.frag Γ) //
      hs.map Hole.expr = es ∧ ∀ x ∈ hs.map (Hole.premise (s := s)), DeclPremise.Lowered (w := w) x}
  | [] => .ok ⟨[], rfl, by simp⟩
  | e :: es => do
    let ⟨A, u⟩ ← go ps ls Γ e none
    let hs ← operands go ps ls Γ es
    return ⟨⟨e, A, u.term⟩ :: hs.val, congrArg (e :: ·) hs.property.1,
      List.forall_mem_cons.mpr ⟨u.lowers, hs.property.2⟩⟩

/-- A declared prefix, regardless of whether the RHS is a term or
a list of independently typed special-format operands. -/
structure Prefix (arity : Nat) where
  params : List String
  domains : Ctx params.length arity
  result : Ty params.length
  rigid : params = inferredNames params.length
  clear : TupleShape.clear (Ty.arrows domains result)

def Prefix.scheme {m} (p : Prefix m) : Scheme := ⟨p.params.length, Ty.arrows p.domains p.result⟩

/-- Split just the declared prefix and reconstruct the entire scheme. -/
def splitPrefix (l : Surface.Span) (m : Nat) (sig : Scheme) :
    Check {p : Prefix m // p.scheme = sig} := do
  let ps := inferredNames sig.arity
  let arity : ps.length = sig.arity := by simp [ps, inferredNames]
  let ty : Ty ps.length := arity.symm ▸ sig.body
  let some (ds, result) := Pattern.Linker.Keys.arrows m ty
    | reject l "too many representation formals"
  if count : ds.length = m then
    let Γ : Ctx ps.length m := fun i => ds.get (i.cast count.symm)
    let scheme : Scheme := ⟨ps.length, Ty.arrows Γ result⟩
    if ok : scheme = sig ∧ TupleShape.clear (Ty.arrows Γ result) then
      return ⟨⟨ps, Γ, result, by rw [arity], ok.2⟩, ok.1⟩
    else reject l "representation needs an unambiguous ordinary scheme"
  else reject l "wrong representation prefix length"

def checkInputs (go : Bodies w s.visible) (a : Special t s d) (sig : Scheme) :
    Check {p : Inputs w.frame a // p.scheme = sig ∧ p.Checked} := do
  let ⟨b, hb⟩ ← splitPrefix a.id.root.span a.locals.length sig
  let holes ← operands go b.params a.locals b.domains a.operands
  return ⟨⟨b.params, b.domains, b.result, b.rigid, b.clear, holes.val, holes.property.1⟩,
    hb, holes.property.2⟩

/-- Never bind hidden dictionary parameters as source formals. -/
def check (go : Bodies w s.visible) (a : Special t s d) :
    Check {p : Printer w.frame a // p.Checked} :=
  match h : w.lookup a.key with
  | none => reject a.id.root.span "special format needs a preceding ordinary symbol"
  | some ⟨sig, c⟩ => do
    unless ((w.claimSignatures s.visible).lookup a.key).any (fun v => v.2.2.isNone) do
      reject a.id.root.span "special format needs the plain public scheme"
    let ⟨p, eq, checked⟩ ← checkInputs go a sig
    let symbol : w.frag.Const p.scheme := eq.symm ▸ c
    have found : w.lookup a.key = some ⟨p.scheme, symbol⟩ := by
      rw [h]; apply congrArg some; exact Sigma.ext eq.symm (eqRec_heq _ _).symm
    return ⟨⟨p, symbol, found⟩, checked⟩

/-- The generic template installer looks at the ordinary key. A
previous special printer reserved a separate slot to avoid inlining.
Reject a second representation even through a different spelling. -/
def occupied (seen : List Key) (s : Scope) (d : Surface.DeclNode) (pub : Publication) : Bool :=
  match d with
  | .directive (.termRep _ .function id ..) =>
    (s.visible.resolve id.root.span (components id)).toOption.any fun k => seen.contains (slot false k.val)
  | .value (.inline ..) | .value (.transform ..) =>
    pub.subjects.any fun k => seen.contains (slot false k)
  | _ => false

def adapter (t : Surface.Target) (D : TypeModel) : Adapter (rules t) D := fun _ inc => {
  plan dst s d := (propose dst s d.span d.val).map (·.map Proposal.pub)
  installStep w hr _ s d pub go :=
    if occupied (inc.readNotes hr) s d.val pub then some (reject d.span "repeated target representation")
    else (propose t s d.span d.val).map fun res => res.bind fun prop => do
      if same : prop.pub = pub then
        match what : prop with
        | .inl a =>
          let k := slot true a.key
          if (show List Key from inc.readNotes hr).contains k then reject d.span "repeated sort declaration"
          else
            let f := Extension.note w (inc.note hr k)
            return ⟨_, f, _, hr, .inl (inc.rules.2.2.1 _ _ _ _ _ ⟨a, same.symm.trans (congrArg Proposal.pub what), ⟨inc.note hr k, rfl⟩⟩)⟩
        | .inr a =>
          let k := slot false a.key
          match External.check (w := w) (s := s) go a with
          | .error e => .error e
          | .ok p =>
            let f := Extension.note w (inc.note hr k)
            return Installation.step f hr p.val.premises
              (inc.declarationStep _ _ _ _ _ _ ⟨a, p.val, same.symm.trans (congrArg Proposal.pub what), ⟨inc.note hr k, rfl⟩, rfl⟩) p.property
      else reject d.span "inconsistent backend declaration" }

end Silmaril.Logic.Lem.Directives.Linker.External
