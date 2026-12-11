module

public import Silmaril.Logic.Lem.Directives.Elaborate
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Unsigned.Check
public import Silmaril.Logic.Lem.Recursion.NatMatch.Elaborate
public import Silmaril.Logic.Lem.Recursion.Ranked.Elaborate
public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Source
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
public import Silmaril.Logic.Lem.Recursion.Spine.Import
public import Silmaril.Logic.Lem.Recursion.Iteration.Elaborate
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Check
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Check

/-! # Atomic publication of certified recursive equations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (World Scope Publication)

variable {w : World} {s : Scope} {bs : List Binding}

/-- The reference executes well-founded recursion. The implementation
uses bounded evaluation. Both agree with the least partial graph. -/
def Accepted.primitives {ps} (q : Accepted w s bs ps) : Elaboration.Primitives w :=
  letI := w.types
  let g := q.group
  let S := q.header.sig
  let order := fun δ => measure (g.height (δ := δ))
  let dec := fun δ => g.ranked_decreases w.runtime δ q.checked
  { frag := S.fragment
    symbolEq := S.symbolEq
    names := q.header.lookup
    fresh := q.header.fresh
    unique := q.header.unique_key
    reference := S.model fun δ => g.evalWF w.runtime δ (order δ).wf (dec δ)
    implementation := S.model (q.eval w.runtime)
    correct := congrArg S.model (funext fun δ =>
      (q.eval_eq w.runtime δ).trans (g.evalWF_eq _ δ _ _).symm)
    abstractModel := fun [_] => S.model (q.eval w.model) }

theorem Accepted.install_eq {ps} (q : Accepted w s bs ps) : w.install q.primitives = q.world := rfl

/-- Semantic policy independent of the recognizer and termination checker.
The installed table is the unique total solution of the *least* partial
semantics. Clause correspondence includes ordinary expression formation. -/
def GroupDeclares (target : Surface.Target) (before : Elaboration.Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ (w : World) (ts : Surface.Targets) (bs : List Binding)
    (table : Σ ps : List String, Σ env : Scope, Header w env bs ps) (g : Group w.frag table.2.2.sig),
    w.frame = before ∧ d.val = .value (.recursive ts bs) ∧ Elaboration.selected target ts = true ∧
    let h := table.2.2
    p = {values := h.names} ∧ Inputs w s bs h ∧
    (∀ i, Rows h (h.bindings i) (g.rules i)) ∧
    letI := w.types
    ∃ total : ∀ δ, g.Total w.runtime δ,
      after = h.interpreted (g.extend w.runtime total)

/-- A request refers to an existing function. It installs no symbols,
equations or termination evidence and preserves the entire runtime. -/
def Requested (target : Surface.Target) (before : Elaboration.Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ w : World, ∃ ts path auto info, w.frame = before ∧
    d.val = .directive (.termination ts path auto) ∧ Elaboration.selected target ts = true ∧
    Directives.resolver w s.visible .function (Elaboration.components path) = some info ∧
    info.arity > 0 ∧ p = {} ∧ after = before

def Standard (w : Elaboration.Frame) : Prop :=
  @Model.reduct w.types _ _ w.data w.runtime = @Data.model w.types ∧
  @Model.reduct w.types _ _ w.lists w.runtime = @Lists.model w.types

/-- Distinguish least-graph groups from closed definitions of curried
functions. All rules require the original source equations. -/
def Declares (target : Surface.Target) (w : World) (s : Scope)
    (d : Surface.Decl) (p : Publication) (v : Elaboration.Frame) : Prop :=
  GroupDeclares target w.frame s d p v ∨ Spine.Declares target w s d p v ∨
    Spine.Ordered.Declares target w s d p v ∨ Ranked.Declares target w s d p v ∨
    NatMatch.Declares target w s d p v ∨ Signed.Declares target w s d p v ∨
    Ranked.Accumulator.Declares target w s d p v ∨ Iteration.Declares target w s d p v

/-- Definitionally exclude unrelated declarations for composed policies. -/
def Step (target : Surface.Target) (w : Elaboration.Frame) (s : Scope) (d : Surface.Decl)
    (p : Publication) (v : Elaboration.Frame) (cs : List (Elaboration.DeclPremise w.frag)) : Prop :=
  match d.val with
  | .value (.recursive ..) => Spine.Step target w s d p v cs ∨ Spine.Ordered.Step target w s d p v cs ∨
    Ranked.Step target w s d p v cs ∨ NatMatch.Step target w s d p v cs ∨ Signed.Step target w s d p v cs ∨
    Ranked.Accumulator.Step target w s d p v cs ∨ Iteration.Step target w s d p v cs
  | _ => False

theorem step_iff {t w s d p v cs ts bs} (eq : d.val = .value (.recursive ts bs)) :
    Step t w s d p v cs ↔ Spine.Step t w s d p v cs ∨ Spine.Ordered.Step t w s d p v cs ∨
      Ranked.Step t w s d p v cs ∨ NatMatch.Step t w s d p v cs ∨ Signed.Step t w s d p v cs ∨
      Ranked.Accumulator.Step t w s d p v cs ∨ Iteration.Step t w s d p v cs := by
  unfold Step
  rw [eq]

def policy (target : Surface.Target) : Elaboration.Rules :=
  { target
    declarationStep := Step target
    declaration := fun w s d p v =>
      GroupDeclares target w s d p v ∨ Requested target w s d p v ∨ Spine.Cons.Imports w s d p v }

/-- Stable inversion on syntax for composed declaration policies. -/
inductive Form : Surface.DeclNode → Prop where
  | recursive {ts bs} : Form (.value (.recursive ts bs))
  | termination {ts path auto} : Form (.directive (.termination ts path auto))
  | spec {x ty} : Form (.spec x none ty)

theorem policy_form {t w s d p v} (h : (policy t).declaration w s d p v) : Form d.val := by
  rcases h with ⟨_, _, _, _, _, _, e, _⟩ |
    ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ <;> rw [e] <;> constructor

theorem step_form {t w s d p v cs} (h : (policy t).declarationStep w s d p v cs) :
    ∃ ts bs, d.val = .value (.recursive ts bs) := by
  simp only [policy, Step] at h
  split at h <;> aesop

/-- Under a shared policy, unrelated declaration rules must not provide
another interpretation of this particular node. -/
def Governed (r : Elaboration.Rules) (d : Surface.DeclNode) : Prop :=
  (∀ w s span p v, r.declaration w s ⟨span, d⟩ p v →
    (policy r.target).declaration w s ⟨span, d⟩ p v) ∧
  (∀ w s span p v cs, r.declarationStep w s ⟨span, d⟩ p v cs →
    (policy r.target).declarationStep w s ⟨span, d⟩ p v cs)

theorem Accepted.declares {t ts d ps env p} (q : Accepted w env bs ps)
    (src : d.val = .value (.recursive ts bs)) (active : Elaboration.selected t ts = true)
    (pub : p = {values := q.header.names}) (inputs : Inputs w s bs q.header) :
    GroupDeclares t w.frame s d p q.world.frame := by
  let _ := w.types
  exact ⟨w, ts, bs, ⟨ps, env, q.header⟩, _, rfl, src, active, pub, inputs, q.source, _,
    congrArg q.header.interpreted (q.expand_eq w.runtime)⟩

theorem Selected.declares {t d ps} (x : Selected w s t d ps) {p : Publication}
    (hp : p = {values := x.accepted.header.names}) :
    GroupDeclares t w.frame s d p x.accepted.world.frame :=
  x.accepted.declares x.source x.active hp (.lists _ x.lists)

/-- Use the active checker for unsigned, polymorphic and curried
singletons, and for matches that need a head matrix or start with cons. -/
def curried (s : Scope) (b : Binding) : Bool :=
  (b.head matches .function _ (_ :: _ :: _)) || Spine.Ordered.Guarded.handles b ||
    !(s.pending.lookup (name b)).any (fun sig => sig.params.isEmpty) ||
    match b.body.val with
    | .cases (some _) ((p, _) :: (q, _) :: rest) =>
      match Spine.rowPattern p.val, Spine.rowPattern q.val with
      | .cons .., _ => true
      | _, .cons h _ => !rest.isEmpty || Lem.Pattern.Linker.needsPattern s.visible h
      | _, _ => false
    | _ => false

def installRecursive (t : Surface.Target) (r : Elaboration.Rules) (inc : (policy t).Included r)
    (w : World) (hr : w.rules = some r) (s : Scope) (d : Surface.Decl) (p : Publication) :
    Elaboration.Check (Elaboration.Installation w s d p) := do
  let fuel := 4 * (d.span.stop.offset - d.span.start.offset) + 1
  -- The first name proposes a scope. Each member checks its own pending signature.
  let ps := ((p.values.head?.bind (fun x => s.pending.lookup x)).map (·.params)).getD []
  (check w s t fuel d ps).bind fun x => do
    if hp : p = {values := x.accepted.header.names} then
      return ⟨w.install x.accepted.primitives, .install w _ (by simp [hr]), r, hr, by
        rw [x.accepted.install_eq]
        exact inc.2.2.1 _ _ _ _ _ (.inl (x.declares hp))⟩
    else Elaboration.reject d.span "recursive publication does not match group names"

/-- A caller can supply missing schemes at this job. The default
proposal goes through exactly the same source and publication checks. -/
def installUnsigned {t r ts bs} (inc : (policy t).Included r)
    (w : World) (hr : w.rules = some r) (s : Scope) (d : Surface.Decl) (p : Publication)
    (src : d.val = .value (.recursive ts bs)) (hints : Option Unsigned.Schemes := none) :
    Elaboration.Check (Elaboration.Installation w s d p) := do
  let fuel := 4 * (d.span.stop.offset - d.span.start.offset) + 1
  let some adds := hints <|> Unsigned.propose w s fuel bs
    | Elaboration.reject d.span "cannot infer simultaneous recursive list signatures"
  let ps := (adds.head?.map (·.2.params)).getD []
  (Unsigned.check w s fuel d.span bs ps adds).bind fun ⟨q, inputs⟩ => do
    if ok : Elaboration.selected t ts = true ∧ p = {values := q.header.names} then
      let rule := q.declares src ok.1 ok.2 inputs
      return ⟨w.install q.primitives, .install w _ (by simp [hr]), r, hr, inc.2.2.1 _ _ _ _ _ (.inl rule)⟩
    else Elaboration.reject d.span "inactive or mismatched recursive publication"

/-- Propose only the missing, source-anchored predicates. Reuse the
original row checker, decreasing-rank test and least-solution installer. -/
def installNaturals {t r D ts bs} (component : Elaboration.Component (policy t) r D)
    (lib : Numeric.Adapter.Constrained.Payload t r D) (m : Elaboration.NoteMap Classes.Adapter.Note r.Note)
    (w : World) (hr : w.rules = some r) (hd : w.types = D) (s : Scope) (d : Surface.Decl)
    (p : Publication) (go : Elaboration.Recur w s.visible []) (src : d.val = .value (.recursive ts bs)) :
    Elaboration.Check (Elaboration.Installation w s d p) := do
  if supported : ∀ x ∈ Naturals.missing s bs, Naturals.supported s bs x = true then
    let fuel := 4 * (d.span.stop.offset - d.span.start.offset) + 1
    (admit w (Naturals.scope s bs) fuel d.span bs (Naturals.read t go)).bind fun q => do
      if ok : Elaboration.selected t ts = true ∧ p = {values := q.header.names} ∧
          ∀ i, q.header.sig.dom i = .nat then
        let map : Naturals.Log w :=
          cast (congrArg (fun r => Elaboration.NoteMap Classes.Adapter.Note (Elaboration.NoteType r)) hr.symm) m
        let scalar : Elaboration.Component (Library.Adapter.rules t lib.base) r (Library.Scalar.types lib.base) :=
          lib.types ▸ lib.scalar
        let imports := Elaboration.includeThrough (scalar.includes hr (hd.trans lib.types)) (Library.Adapter.ownBasis t lib.base)
        have on : w.rules.isSome := by simp [hr]
        (Naturals.methods map imports on s.visible d.span).bind fun ⟨laws⟩ => do
          let rule := q.declares src ok.1 ok.2.1 (.naturals _ supported laws ok.2.2)
          return ⟨w.install q.primitives, .install w _ on, r, hr, component.rules.2.2.1 _ _ _ _ _ (.inl rule)⟩
      else Elaboration.reject d.span "expected an active group of natural-number functions"
  else Elaboration.reject d.span "cannot infer a fresh natural-number predicate from its clauses"

/-- Components may be combined using `Rules.Included` and `Hooks.orElse`.
Use the full adapter below for declarations with expression premises. -/
def hooksIn (t : Surface.Target) (r : Elaboration.Rules) (inc : (policy t).Included r)
    (D : TypeModel) : Elaboration.Hooks (some r) D where
  plan target s d := match d.val with
    | .spec x .. => if s.key x.val = Spine.Cons.key then some (.ok {values := [x.val]}) else none
    | .value (.recursive ts clauses) =>
      if Elaboration.selected target ts then some (.ok (match clauses with
        | [b] => Spine.Ordered.Qualified.publication s b
        | _ => {values := (clauses.map name).eraseDups}))
      else none
    | .directive (.termination ts ..) =>
      if Elaboration.selected target ts then some (.ok {}) else none
    | _ => none
  install w hr _ s d p _ := match src : d.val with
    | .spec x .. =>
      if s.key x.val = Spine.Cons.key then
        some (Spine.Cons.install w hr s d p (fun v h => inc.2.2.1 _ _ _ _ v (.inr (.inr h))))
      else none
    | .value (.recursive ..) =>
      if p.values.length > 1 && p.values.any (fun x => (s.pending.lookup x).isNone) then
        some (installUnsigned inc w hr s d p src)
      else some (installRecursive t r inc w hr s d p)
    | .directive (.termination ts path auto) => some <|
      match found : Directives.resolver w s.visible .function (Elaboration.components path) with
      | none => Elaboration.reject d.span "unknown function in termination directive"
      | some info =>
        if ok : Elaboration.selected t ts = true ∧ info.arity > 0 ∧ p = {} then
          .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _
            (.inr (.inl ⟨w, ts, path, auto, info, rfl, src, ok.1, found, ok.2.1, ok.2.2, rfl⟩))⟩
        else Elaboration.reject d.span "invalid termination directive"
    | _ => none

/-- Use the same arm checker and descent certificate for a match
and for a sequence of equations with a certified match view. -/
def installSpine {t r D ts bs} (comp : Elaboration.Component (policy t) r D)
    (w : World) (hr : w.rules = some r) (s : Scope) (d : Surface.Decl) (p : Publication)
    (go : ∀ ps, Elaboration.Recur w s.visible ps) (b : Binding) (src : d.val = .value (.recursive ts bs))
    (form : Spine.Clauses.Input bs b) (sel : Elaboration.selected t ts = true) (pub : p = {values := [name b]}) :
    Elaboration.Check (Elaboration.CheckedInstallation w s d p) :=
  (Spine.lowerWith w s go b).bind fun ⟨o, q⟩ =>
    let u := q.body w.data w.lists
    let f := Elaboration.Extension.add w _ o.sig.scheme u o.fresh
    let cs := [o.nil, o.cons]
    have step : Spine.Step t w.frame s d p (o.world u).frame cs := by
      unfold Spine.Step
      rw [src]
      exact ⟨b, o.toPlan, u, form, sel, pub, rfl, ⟨q⟩, q.implements _ _, rfl⟩
    .ok (Elaboration.Installation.step f hr cs (comp.declarationStep _ _ _ _ _ _ ((step_iff src).mpr (.inl step)))
      (fun _ hc => (List.mem_cons.mp hc).elim (fun e => e ▸ o.baseChecked)
        (fun h => List.mem_singleton.mp h ▸ o.stepChecked)))

/-- The standard compiler shares the class component's typed log.
A standalone adapter without that projection cannot use a class prefix. -/
def hooksUsing {t r D} (component : Elaboration.Component (policy t) r D)
    (classes : Option (Elaboration.NoteMap Classes.Adapter.Note r.Note))
    (allNat : Option Iteration.ForallNat := none)
    (scalar : Option (Numeric.Adapter.Constrained.Payload t r D) := none) : Elaboration.Hooks (some r) D :=
  let old := hooksIn t r component.rules D
  { old with
    install w hr hd s d p go := match src : d.val with
      | .value (.recursive _ bs) =>
        match classes, scalar with
        | some m, some lib =>
          if bs.any (fun b => ((Naturals.input b).bind NatMatch.offset).isSome) then
            some (installNaturals component lib m w hr hd s d p (go []) src)
          else old.install w hr hd s d p go
        | _, _ => old.install w hr hd s d p go
      | _ => old.install w hr hd s d p go
    expression w hr _ ns ps go ls Γ e hint :=
      classes.bind fun m => Spine.Ordered.Qualified.localSelf w hr m ns ps go ls Γ e hint
    installStep w hr _ s d p go := match src : d.val with
      | .value (.recursive ts [b]) =>
        let qualified := Spine.Ordered.Qualified.hasSpec s b || (Spine.Ordered.Qualified.guard? s b).isSome
        if !(qualified || curried s b) then none else some <|
          if ok : Elaboration.selected t ts = true ∧ p = Spine.Ordered.Qualified.publication s b then
            let ordered := fun (x : Spine.Ordered.Certified w s b) =>
              if pub : p = x.plan.publication then
                .ok (x.install hr src ok.1 pub fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inl h))))
              else Elaboration.reject d.span "incorrect recursive class publication"
            if qualified then
              match classes with
              | none => Elaboration.reject d.span "recursive class constraint requires the class component"
              | some m =>
                let map : Elaboration.NoteMap Classes.Adapter.Note w.frame.Note :=
                  cast (congrArg (fun r => Elaboration.NoteMap Classes.Adapter.Note (Elaboration.NoteType r)) hr.symm) m
                let iterate := fun k => Iteration.install w hr s go b k map allNat src ok.1 ok.2 fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
                if NatMatch.handles b then iterate .bounded
                else if (b.body.val matches .cases ..) || (Spine.Ordered.Qualified.probe? s b).isSome then
                  (Spine.Ordered.Qualified.lower w s go b map).bind fun x => ordered x.val
                else iterate .unbounded
            else if pub : p = {values := [name b]} then
              if Spine.Ordered.Guarded.handles b then
                (Spine.Ordered.Guarded.lower w s go b).bind ordered
              else if Spine.Ordered.Boundary.handles b then
                (Spine.Ordered.Boundary.lower w s go b).bind ordered
              else if b.body.val matches .ite _ _ ⟨_, .ite ..⟩ then
                Signed.install w hr s d p (go []) b src ok.1 pub fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inr (.inr (.inr (.inl h))))))
              else if (Ranked.Accumulator.update? b).isSome then
                Ranked.Accumulator.install w hr s d p (go []) b src ok.1 pub fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
              else if b.body.val matches .ite .. then
                Ranked.install w hr s d p (go []) b src ok.1 pub fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inr (.inl h))))
              else if NatMatch.handles b then
                NatMatch.install w hr s d p go b src ok.1 pub fun v cs h =>
                  component.declarationStep _ _ _ _ v cs ((step_iff src).mpr (.inr (.inr (.inr (.inl h)))))
              else if let some form := Spine.Ordered.fallback? w s b then
                (Spine.Ordered.lowerFallback w s go b form).bind ordered
              else if Spine.Ordered.handles b then
                (Spine.Ordered.lowerWith w s go b).bind ordered
              else
                installSpine component w hr s d p go b src rfl ok.1 pub
            else Elaboration.reject d.span "unexpected recursive class metadata"
          else Elaboration.reject d.span "inactive or mismatched recursive publication"
      | .value (.recursive ts bs) => do
        -- Simple unary clauses stay with the least-graph group checker.
        -- A spine supplies currying or an ordered match on the head.
        let extended := bs.any fun b => match b.head with
          | .function _ (_ :: _ :: _) => true
          | .function _ [a] => match Spine.rowPattern a.val with
            | .cons h _ => Lem.Pattern.Linker.needsPattern s.visible h
            | _ => false
          | _ => false
        if !extended then none else
        let some ⟨b, form⟩ := Spine.Clauses.join? d.span bs | none
        if ok : Elaboration.selected t ts = true ∧ p = {values := [name b]} ∧
            Spine.Ordered.Qualified.hasSpec s b = false then
          return installSpine component w hr s d p go b src form ok.1 ok.2.1
        else return Elaboration.reject d.span "unsupported multi-row recursive specification"
      | _ => none }

def adapter (t : Surface.Target) (D : TypeModel) : Elaboration.Adapter (policy t) D :=
  fun _ component => hooksUsing component none

def hooks (t : Surface.Target) (D : TypeModel) : Elaboration.Hooks (some (policy t)) D :=
  (adapter t D).hooks

end Silmaril.Logic.Lem.Recursion.Source
