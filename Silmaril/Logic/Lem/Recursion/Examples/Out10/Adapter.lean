module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Execute
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked

/-! # An opt-in Out10 link retaining a refuted search request -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Indreln Indreln.Source
open Elaboration (World Scope Publication Check reject)

def request (s : Scope) (d : Surface.Decl) : Bool :=
  match d.val with
  | .relations .all [m] _ =>
    s.path == ["Out10"] && m.name.val == "reduce" &&
    m.witness.map (·.val) == some "reduce_witness" && m.check.map (·.val) == some "reduce_check" &&
    m.functions.map (·.1.val) == ["eval"] && (s.visible.values.lookup "eval").isNone
  | _ => false

/-- Used only to build the predicate and witness package. The job and
its source metadata keep the original request. -/
def witnessPart (d : Surface.Decl) : Surface.Decl :=
  match d.val with
  | .relations ts [m] rs => ⟨d.span, .relations ts [{m with functions := []}] rs⟩
  | _ => d

def publication (s : Scope) (d : Surface.Decl) : Publication :=
  match d.val with
  | .relations _ ms rs => Adapter.publication s ms rs
  | _ => {}

def advertised (s : Scope) (d : Surface.Decl) : Publication :=
  { publication s (witnessPart d) with metadata := ["eval"] }

variable {w : World} {s : Scope} {d : Surface.Decl} {t : Surface.Target}
  {ms : List Surface.Relation} {rs : List Surface.Rule}

abbrev Group (w : World) (s : Scope) (ms : List Surface.Relation) (rs : List Surface.Rule) :=
  Linked (Adapter.environment s) w s ms rs

/-- Compare every binder, guard, positive call and head, with the exact
symbols resolved before this job. -/
structure Matches (z : Symbols w) (g : Group w s ms rs) : Prop where
  profile : Comparison.profile g.block = Comparison.profile (block z)
  clauses : Comparison.reindex profile g.block = block z

def matches? (z : Symbols w) (g : Group w s ms rs) : Option (PLift (Matches z g)) :=
  if h : Comparison.profile g.block = Comparison.profile (block z) then
    (Comparison.indexed? w.symbolEq h g.block (block z)).map fun e => ⟨⟨h, e.down⟩⟩
  else none

def Refused (g : Group w s ms rs) (i : Fin ms.length) (j : Functions ms i) : Prop :=
  functionName ms i j = "eval" ∧ List.ofFn (g.mode i j).input = [true, false] ∧
  (g.mode i j).witness = false ∧ (g.mode i j).choice = .pure ∧
  (⟨g.ps.length, (Adapter.Item.fn (b := g) i j).type⟩ : Scheme) = ⟨0, unary⟩ ∧
  ¬ (g.block.rules.map (fun r => r.head.rel)).Nodup

instance (g : Group w s ms rs) (i : Fin ms.length) (j : Functions ms i) :
    Decidable (Refused g i j) := by unfold Refused; infer_instance

structure Evidence (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) where
  site : request s d
  original : Adapter.Batch t w s d (publication s d)
  witnesses : Adapter.Batch t w s (witnessPart d) (publication s (witnessPart d))
  symbols : Symbols w
  sourceRules : Matches symbols original.group.linked
  witnessRules : Matches symbols witnesses.group.linked
  i : Fin original.group.members.length
  j : Functions original.group.members i
  refused : Refused original.group.linked i j
  noModes : Adapter.NoModes witnesses.group.members

def inspect (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) :
    Check (Evidence t w s d) := do
  if ok : request s d then
    let orig ← Adapter.checkBatch t w s d (publication s d)
    let part := witnessPart d
    let ws ← Adapter.checkBatch t w s part (publication s part)
    let some z := symbols? w | reject d.span "missing Out10 operations"
    let some a := matches? z orig.group.linked | reject d.span "different source reduction rules"
    let some b := matches? z ws.group.linked | reject d.span "different witness reduction rules"
    let some ⟨⟨i, j⟩, _⟩ := orig.group.linked.function? "eval" | reject d.span "no eval request"
    if h : Refused orig.group.linked i j ∧ Adapter.NoModes ws.group.members then
      return ⟨ok, orig, ws, z, a.down, b.down, i, j, h.1, h.2⟩
    else reject d.span "expected one refuted pure request"
  else reject d.span "expected the Out10 witness and eval requests"

def Justified (t : Surface.Target) (before : Elaboration.Frame) (s : Scope) (d : Surface.Decl)
    (pub : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ (w : World) (e : Evidence t w s d) (Y : @Model w.types (Adapter.fragment e.witnesses.group.linked)),
    before = w.frame ∧ pub = advertised s d ∧ Adapter.Interprets e.witnesses.group.linked Y ∧
    after = Adapter.frame e.witnesses.group.linked Y

def policy (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration := Justified t

/-- The predicate remains mathematical. Child checks compare the
finite nominal trees, without evaluating the full quantifier. -/
def checkers (g : Group w s ms rs) (Q : Adapter.Full w.types) (C : Adapter.Carriers g w.types)
    (no : Adapter.NoModes ms) (eqs : ∀ δ, Generation.EqualArgs w.types g.sig δ) :
    @Model w.types (Adapter.fragment g)
  | _, .rel i, δ => (Adapter.Program.checkers g Q C no).runtime _ (.rel i) δ
  | _, .extra _ x, δ =>
    Adapter.evaluate g C w.runtime δ (eqs δ) (fun _ => 0) (fun i j => (j.cast (no i)).elim0)
      (fun i j => (j.cast (no i)).elim0) x

theorem checkers_eq (g : Group w s ms rs) (Q : Adapter.Full w.types) (C : Adapter.Carriers g w.types)
    (no : Adapter.NoModes ms) (eqs : ∀ δ, Generation.EqualArgs w.types g.sig δ) :
    checkers g Q C no eqs = (Adapter.Program.checkers g Q C no).runtime := by
  have e : eqs = Q.eqArgs g.sig w.types := Subsingleton.elim _ _
  cases e
  funext _ x δ; cases x <;> rfl

def layout? (p : Standard.Prepared t) : Option {o : Old // (group o).Realizes p.types} :=
  letI := Library.Structural.Source.layoutEq
  p.groups.families.attach.findSome? fun ⟨f, hf⟩ =>
    if h : Indreln.Source.Examples.stringCtor ∈ f.schema.header.old then
      let o : Old := ⟨_, h⟩
      if ok : f.schema = schema o then
        some ⟨o, (congrArg (fun x : Datatype.Adapter.Schema => x.group.Realizes p.types) ok).mp
          (p.groups.realizes f hf)⟩
      else none
    else none

@[instance_reducible] def Evidence.equality (e : Evidence t w s d) (o : Old) (h : (group o).Realizes w.types)
    (scalars : Library.Scalar.Realizes w.types) :
    ∀ δ, Generation.EqualArgs w.types e.witnesses.group.linked.sig δ :=
  cast (congrArg (fun a : Comparison.Profile => ∀ δ, Generation.EqualArgs w.types a.sig δ)
    e.witnessRules.profile.symm) (argsEq scalars o h)

def component (p : Standard.Prepared t) : Elaboration.Adapter (policy t) p.types := fun _ inc => {
  plan _ s d := if request s d then some (.ok (advertised s d)) else none
  install w hr hd s d pub _ :=
    if request s d then some do
      let ⟨e⟩ ← (inspect t w s d).map ULift.up
      let g := e.witnesses.group.linked
      let some Q := p.predicates? | reject d.span "Out10 requires full predicates"
      let some C := p.realizer g | reject d.span "cannot realize the Out10 witness layout"
      let some o := layout? p | reject d.span "different Out10.term layout"
      if h : pub = advertised s d then
        let prog := Adapter.Program.checkers g (hd.symm ▸ Q) (hd.symm ▸ C) e.noModes
        let eqs := e.equality o.val (hd.symm ▸ o.property) (hd.symm ▸ p.scalars)
        let Y := checkers g (hd.symm ▸ Q) (hd.symm ▸ C) e.noModes eqs
        have same : Y = prog.runtime := checkers_eq _ _ _ _ _
        let batch := { prog.package e.witnesses.advertised with implementation := Y, correct := same }
        return ⟨w.install batch, .install w batch (by simp [hr]), _, hr,
          inc.rules.2.2.1 _ _ _ _ _ ⟨w, e, Y, rfl, h, same.symm ▸ prog.interprets, rfl⟩⟩
      else reject d.span "wrong Out10 publication"
    else none }

abbrev rules (p : Standard.Prepared t) :=
  (policy t).union ((Nominal.Mutual.Written.rules p.groups t).union p.rules rfl) rfl

def standard (p : Standard.Prepared t) : Elaboration.Component p.rules (rules p) p.types :=
  let nom := Nominal.Mutual.Written.rules p.groups t
  (Elaboration.Component.right (a := nom) (b := p.rules) rfl).trans
    (Elaboration.Component.right (a := policy t) (b := nom.union p.rules rfl) rfl)

open Nominal.Mutual in
/-- Require a reading of every original branch while retaining the executable
implementation of string comparisons. Both use the same checked residuals. -/
def approve (p : Standard.Prepared t) {r} (std : Elaboration.Component p.rules r p.types)
    (inc : Elaboration.Component (Written.rules p.groups t) r p.types) : Approve p.groups t r :=
  fun w hr hd _ d x b h free imp lib go =>
    match Written.checkRows p std w hr hd x b go with
    | none => reject d.span "cannot read the original Out10 recursive RHS"
    | some cert => .ok ⟨inc.declarationStep _ _ _ _ _ _
        ⟨x, b, h, rfl, rfl, free, imp, lib, ⟨(x.code b).exports h free⟩, fun _ => ⟨cert⟩⟩⟩

def adapter (p : Standard.Prepared t) : Elaboration.Adapter (rules p) p.types :=
  let nom := Nominal.Mutual.Written.rules p.groups t
  let nominal : Elaboration.Adapter (nom.union p.rules rfl) p.types := fun r i =>
    let std := (Elaboration.Component.right (a := nom) (b := p.rules) rfl).trans i
    let own := (Elaboration.Component.left (a := nom) (b := p.rules) rfl).trans i
    let h := Nominal.Mutual.hooksUsing p.groups (approve p std own) (Execute.implementation p)
    let localHooks : Elaboration.Hooks (some r) p.types :=
      { plan t s d := if s.path == ["Out10"] then h.plan t s d else none
        installStep w hr hd s d pub go := if s.path == ["Out10"] then h.installStep w hr hd s d pub go else none }
    localHooks.orElse (p.adapter _ std)
  (component p).combine nominal rfl

end Silmaril.Logic.Lem.Recursion.Examples.Out10
