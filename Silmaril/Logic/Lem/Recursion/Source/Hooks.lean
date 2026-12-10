module

public import Silmaril.Logic.Lem.Directives.Elaborate
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Thms

/-! # Atomic publication of terminating recursive function groups -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (World Scope Publication)

variable {w : World} {s : Scope} {bs : List Binding}

/-- The reference executes well-founded recursion. The implementation
uses bounded evaluation. Both agree with the least partial graph. -/
def Accepted.primitives (q : Accepted w s bs) : Elaboration.Primitives w :=
  letI := w.types
  let g := q.group
  let S := q.header.sig
  let order := fun δ => measure (rank (S := S) (δ := δ))
  let dec := g.structural_decreases q.checked w.runtime
  { frag := S.fragment
    names := q.header.lookup
    fresh := q.header.fresh
    unique := q.header.unique_key
    reference := S.model fun δ => g.evalWF w.runtime δ (order δ).wf (dec δ)
    implementation := S.model (g.evalStructural q.checked w.runtime)
    correct := congrArg S.model (funext fun δ =>
      (g.evalStructural_eq q.checked w.runtime δ).trans (g.evalWF_eq _ δ _ _).symm)
    abstractModel := fun [_] => S.model (g.evalStructural q.checked w.model) }

theorem Accepted.install_eq (q : Accepted w s bs) : w.install q.primitives = q.world := by
  unfold Elaboration.World.install Accepted.world Accepted.primitives Header.declarations
  congr 1
  funext k; dsimp only; split <;> simp_all

/-- Semantic policy independent of the recognizer and termination checker.
The installed table is the unique total solution of the *least* partial
semantics. Clause correspondence includes ordinary expression formation. -/
def Declares (target : Surface.Target) (before : Elaboration.Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ (w : World) (ts : Surface.Targets) (bs : List Binding) (h : Header w s bs) (g : Group w.frag h.sig),
    w.frame = before ∧ d.val = .value (.recursive ts bs) ∧ Elaboration.selected target ts = true ∧
    p = {values := h.names} ∧ (∀ i, isList (h.sig.dom i) = true) ∧
    (∀ i, Rows h (h.bindings i) (g.rules i)) ∧
    letI := w.types
    ∃ total : ∀ δ, g.Total w.runtime δ,
      after = {h.declarations.frame with runtime := g.extend w.runtime total}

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

def policy (target : Surface.Target) : Elaboration.Rules :=
  {target, declaration := fun w s d p v => Declares target w s d p v ∨ Requested target w s d p v}

/-- Under a shared policy, unrelated declaration rules must not provide
another interpretation of this particular node. -/
def Governed (r : Elaboration.Rules) (d : Surface.DeclNode) : Prop :=
  ∀ w s span p v, r.declaration w s ⟨span, d⟩ p v →
    (policy r.target).declaration w s ⟨span, d⟩ p v

theorem Selected.declares {t d} (x : Selected w s t d) {p : Publication}
    (hp : p = {values := x.accepted.header.names}) :
    Declares t w.frame s d p x.accepted.world.frame := by
  let _ := w.types
  exact ⟨w, _, _, _, _, rfl, x.source, x.active, hp, x.lists, x.accepted.source, _,
    congrArg (fun N => {x.accepted.header.declarations.frame with runtime := N})
      (x.accepted.group.checkedExtend_eq x.accepted.checked w.runtime)⟩

/-- Components may be combined using `Rules.Included` and `Hooks.orElse`.
The group bodies use the built-in expression checker only. -/
def hooksIn (t : Surface.Target) (r : Elaboration.Rules) (inc : (policy t).Included r)
    (D : TypeModel) : Elaboration.Hooks (some r) D where
  plan target _ d := match d.val with
    | .value (.recursive ts clauses) =>
      if Elaboration.selected target ts then some (.ok {values := (clauses.map name).eraseDups})
      else none
    | .directive (.termination ts ..) =>
      if Elaboration.selected target ts then some (.ok {}) else none
    | _ => none
  install w hr _ s d p _ := match src : d.val with
    | .value (.recursive ..) => some <|
      (check w s t (4 * (d.span.stop.offset - d.span.start.offset) + 1) d).bind fun x => do
        if hp : p = {values := x.accepted.header.names} then
          return ⟨w.install x.accepted.primitives, .install w _ (by simp [hr]), r, hr, by
            rw [x.accepted.install_eq]
            exact inc.2.2.1 _ _ _ _ _ (.inl (x.declares hp))⟩
        else Elaboration.reject d.span "recursive publication does not match group names"
    | .directive (.termination ts path auto) => some <|
      match found : Directives.resolver w s.visible .function (Elaboration.components path) with
      | none => Elaboration.reject d.span "unknown function in termination directive"
      | some info =>
        if ok : Elaboration.selected t ts = true ∧ info.arity > 0 ∧ p = {} then
          .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _
            (.inr ⟨w, ts, path, auto, info, rfl, src, ok.1, found, ok.2.1, ok.2.2, rfl⟩)⟩
        else Elaboration.reject d.span "invalid termination directive"
    | _ => none

/-- Component for the standard file compiler. No additional primitive basis is required. -/
def adapter (t : Surface.Target) (D : TypeModel) : Elaboration.Adapter (policy t) D :=
  fun r component => hooksIn t r component.rules D

def hooks (t : Surface.Target) (D : TypeModel) : Elaboration.Hooks (some (policy t)) D :=
  (adapter t D).hooks

end Silmaril.Logic.Lem.Recursion.Source
