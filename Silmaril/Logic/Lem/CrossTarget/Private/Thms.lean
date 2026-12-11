module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Check
public import Silmaril.Logic.Lem.Classes.Adapter.History.Thms
public import Silmaril.Logic.Lem.CrossTarget.Replay.Thms
public import Silmaril.Logic.Lem.CrossTarget.Unused.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Private

/-! # Strict coverage including privately checked alternatives -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
variable {ss : Sources} {t : Surface.Target}

namespace Private
variable {d : Spine t ss} {k l rhs}

/-- The exact original node, with the continuation of its actual layout.
Membership is supplied by strict coverage, separately on each target. -/
theorem Body.atSource (a : Body d k l rhs) {path node}
    (mem : (path, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    ∃ xs out js, a.scope.remaining = ⟨l, node⟩ :: xs ∧
      Layout t a.scope (⟨l, node⟩ :: xs) out js ∧ js ⊆ d.jobs :=
  Proofs.exactSite a mem

theorem Body.preceded (a : Body d k l rhs) :
    ⟨a.site.span, .spec a.site.name a.site.alias? a.site.spec⟩ ∈ prior a.scope :=
  Proofs.beforeSpec a

theorem Body.foreignPreceded (a : Body d k l rhs) {x} (f : Foreign d a.scope x) :
    ⟨f.site.span, .spec f.site.name f.site.alias? f.site.spec⟩ ∈ prior a.scope ∧ f.rep ∈ prior a.scope :=
  Proofs.beforePrinter a f

/-- Private symbols change lookup. They preserve the class component's
entire history at the original installation. -/
theorem view_inventory (d : Spine t ss) (w : World) (hr : w.rules = some d.policy)
    (s : Scope) (k : Key) (fuel : Nat) (ns : Namespace) :
    visible d (view d w s k fuel) hr ns = visible d w hr ns := rfl

/-- Even a preceding registration outside the subject's lexical
imports participates in the paired table. -/
theorem visible_factories (d : Spine t ss) (w : World) (hr : w.rules = some d.policy) (ns : Namespace) :
    (visible d w hr ns).context.factories = (d.classes.readNotes hr).filterMap Classes.Adapter.Note.registration? :=
  Classes.Adapter.inventory_factories _ _

theorem Pair.preceding {h : Spine .hol ss} {i : Spine .isabelle ss} (p : Pair h i k l rhs) :
    (h.classes.readNotes p.val.1.bodyRules).filterMap Classes.Adapter.Note.registration? =
    (i.classes.readNotes p.val.2.bodyRules).filterMap Classes.Adapter.Note.registration? := by
  simpa only [Body.instances, visible_factories] using p.property.2.2

theorem view_hidden (d : Spine t ss) (w : World) (s : Scope) (k : Key) (fuel : Nat) :
    (view d w s k fuel).lookup k = none := by simp [view, World.batch, foreignNames, hide]

theorem view_fresh {w s fuel x e} (old : w.lookup x = none) (new : (view d w s k fuel).lookup x = some e) :
    ∃ f : Foreign d s x, e.1 = f.sig.scheme :=
  Proofs.fresh old new

/-- The two preceding instance tables align independently of the final ones. -/
theorem Pair.factories {h : Spine .hol ss} {i : Spine .isabelle ss} (p : Pair h i k l rhs) :
    Nonempty (Factories.Table p.val.1.anchor.world p.val.2.anchor.world p.val.1.instances) := by
  obtain ⟨xs, hx⟩ := p.val.1.typed.1
  obtain ⟨ys, hy⟩ := p.val.2.typed.1
  exact Factories.aligned (xs := xs) (ys := ys) hx (by rw [p.property.2.2]; exact hy)

end Private

namespace Spine

theorem OtherPair.preceding {h : Spine .hol ss} {i : Spine .isabelle ss} {k l rhs} (p : OtherPair h i k l rhs) :
    (h.classes.readNotes p.val.1.rules_eq).filterMap Classes.Adapter.Note.registration? =
    (i.classes.readNotes p.val.2.rules_eq).filterMap Classes.Adapter.Note.registration? :=
  (Classes.Adapter.inventory_factories _ _).symm.trans (p.instances.trans (Classes.Adapter.inventory_factories _ _))

theorem OtherPair.factories {h : Spine .hol ss} {i : Spine .isabelle ss} {k l rhs} (p : OtherPair h i k l rhs) :
    Nonempty (Factories.Table p.val.1.site.before p.val.2.site.before p.val.1.info.context.factories) := by
  obtain ⟨xs, hx⟩ := p.hol
  obtain ⟨ys, hy⟩ := p.isa
  exact Factories.aligned (xs := xs) (ys := ys) hx (by rw [p.instances]; exact hy)

variable (h : Spine .hol ss) (i : Spine .isabelle ss)

theorem inputs_eq : h.source.inputs = i.source.inputs :=
  Except.ok.inj (h.source.parsed.symm.trans i.source.parsed)

/-- Coverage of ordinary definitions, inlines and replacement terms. No inactive
recursive group is discharged by checking its members independently. -/
def Accounted : Key × Surface.Decl → Prop
  | (k, ⟨l, .value (.plain ts b)⟩) =>
    selected .hol ts ∨ selected .isabelle ts ∨
      ∃ n rhs, bindingRhs b = some (n, rhs) ∧
        (Nonempty (OtherPair h i (k ++ [n.val]) l rhs) ∨
          (ts = .only [.ocaml] ∧ Nonempty (Private.Pair h i (k ++ [n.val]) l rhs)) ∨
          Nonempty (Unused.Pair h i k l ts b))
  | (_, ⟨_, .value (.recursive ts _)⟩) => selected .hol ts ∨ selected .isabelle ts
  | (k, ⟨l, .value (.inline ts b)⟩) =>
    selected .hol ts ∨ selected .isabelle ts ∨ Nonempty (Directives.Inactive.InlinePair h i k l ts b)
  | (k, ⟨l, .directive j⟩) => Directives.Inactive.Replacement.Joint h i k l j
  | _ => True

def checkAccounted : (p : Key × Surface.Decl) → Check (PLift (Accounted h i p))
  | (k, ⟨l, .value (.plain ts b)⟩) =>
    if a : selected .hol ts then .ok ⟨.inl a⟩
    else if a : selected .isabelle ts then .ok ⟨.inr (.inl a)⟩
    else match e : bindingRhs b with
      | none => reject l "unsupported excluded binding"
      | some (n, rhs) =>
        let key := k ++ [n.val]
        match checkOtherPair h i key l rhs with
        | .ok p => .ok ⟨.inr (.inr ⟨n, rhs, e, .inl ⟨p⟩⟩)⟩
        | .error err =>
          match onlyOCaml ts with
          | some ⟨other⟩ =>
            if h.world.vacant key && i.world.vacant key then
              (Unused.checkPair h i k l ts b).map fun p => ⟨.inr (.inr ⟨n, rhs, e, .inr (.inr ⟨p⟩)⟩)⟩
            else
              match Private.checkPair h i key l rhs with
              | .ok p => .ok ⟨.inr (.inr ⟨n, rhs, e, .inr (.inl ⟨other, ⟨p⟩⟩)⟩)⟩
              | .error why => .error {why with message := s!"excluded {repr key}: {why.message}"}
          | none => .error err
  | (_, ⟨l, .value (.recursive ts _)⟩) =>
    if a : selected .hol ts ∨ selected .isabelle ts then .ok ⟨a⟩
    else reject l "excluded recursive group"
  | (k, ⟨l, .value (.inline ts b)⟩) =>
    if a : selected .hol ts then .ok ⟨.inl a⟩
    else if a : selected .isabelle ts then .ok ⟨.inr (.inl a)⟩
    else (Directives.Inactive.checkInlinePair h i k l ts b).map fun p => ⟨.inr (.inr ⟨p⟩)⟩
  | (_, ⟨_, .value (.transform ..)⟩) => .ok ⟨trivial⟩
  | (_, ⟨_, .spec ..⟩) | (_, ⟨_, .types ..⟩) | (_, ⟨_, .moduleDef ..⟩) | (_, ⟨_, .moduleAlias ..⟩)
  | (_, ⟨_, .modules ..⟩) | (_, ⟨_, .backendModules ..⟩) | (_, ⟨_, .relations ..⟩)
  | (_, ⟨_, .classDef ..⟩) | (_, ⟨_, .instanceDef ..⟩) | (_, ⟨_, .claim ..⟩) => .ok ⟨trivial⟩
  | (k, ⟨l, .directive j⟩) => Directives.Inactive.Replacement.checkJoint h i k l j

/-- Strict joint checking under independently chosen policies. Final
instance replay remains a separate, per-definition check. -/
structure Strict (manual : Bool) : Prop extends SelectionChecks h i manual where
  instances : h.finalInventory.context.factories = i.finalInventory.context.factories
  factories : Nonempty (Factories.Table h.world i.world h.finalInventory.context.factories)
  coverage : ∀ p ∈ declarations h.source.inputs, Accounted h i p

attribute [local instance] Private.profileEq

def checkStrict (manual := true) : Check (PLift (Strict h i manual)) :=
  let result := checkSelections h i manual fun _ => checkAll (checkAccounted h i) (declarations h.source.inputs)
  result.bind fun x =>
    if tables : h.finalInventory.context.factories = i.finalInventory.context.factories then do
      let some hs := Classes.Adapter.load h.world h.finalInventory.context.factories
        | reject default "invalid HOL4 final instance table"
      let some ⟨ys, hy⟩ := Classes.Adapter.load i.world i.finalInventory.context.factories
        | reject default "invalid Isabelle/HOL final instance table"
      have both := Factories.aligned (ys := ys) hs.property (by rw [tables]; exact hy)
      return ⟨⟨x.property, tables, both, x.val.down⟩⟩
    else reject default "different ordered instance declarations in the two selections"

/-- A client can recover witnesses for the very RHS at this occurrence.
Use `inputs_eq` to obtain the Isabelle layout as well. -/
theorem Strict.excluded {h : Spine .hol ss} {i : Spine .isabelle ss} {manual k l ts b}
    (ok : Strict h i manual) (src : (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations h.source.inputs)
    (hol : selected .hol ts = false) (isa : selected .isabelle ts = false) :
    ∃ n rhs, bindingRhs b = some (n, rhs) ∧
      (Nonempty (OtherPair h i (k ++ [n.val]) l rhs) ∨
        (ts = .only [.ocaml] ∧ Nonempty (Private.Pair h i (k ++ [n.val]) l rhs)) ∨
        Nonempty (Unused.Pair h i k l ts b)) := by
  simpa only [Accounted, hol, isa, Bool.false_eq_true, false_or] using ok.coverage _ src

/-- An inline skipped by both links has the same subject and qualified
scheme, with its original RHS checked separately on each spine. -/
theorem Strict.excludedInline {h : Spine .hol ss} {i : Spine .isabelle ss} {manual k l ts b}
    (ok : Strict h i manual) (src : (k, ⟨l, .value (.inline ts b)⟩) ∈ declarations h.source.inputs)
    (hol : selected .hol ts = false) (isa : selected .isabelle ts = false) :
    Nonempty (Directives.Inactive.InlinePair h i k l ts b) := by
  simpa only [Accounted, hol, isa, Bool.false_eq_true, false_or] using ok.coverage _ src

open Directives.Inactive in
/-- Every replacement skipped by both selections is an explicit
foreign site or has two checked candidates for the same scheme. -/
theorem Strict.excludedReplacement {h : Spine .hol ss} {i : Spine .isabelle ss}
    {manual k l dst kind id xs rhs} (ok : Strict h i manual)
    (src : (k, ⟨l, .directive (.termRep dst kind id xs (.replacement rhs))⟩) ∈ declarations h.source.inputs)
    (off : [Surface.Target.hol, .isabelle].contains dst = false) :
    (k, ⟨l, .directive (.termRep dst kind id xs (.replacement rhs))⟩) ∈
        Replacement.outstanding h.source.inputs [.hol, .isabelle] ∨
      Nonempty (Replacement.Paired h i k l dst kind id xs rhs) := by
  have c := ok.coverage _ src
  simp only [Accounted, Replacement.Joint, Replacement.input?, Replacement.Coverage, off, Bool.false_eq_true, false_or] at c
  exact c.imp_left fun q => Replacement.outstanding_iff.mpr ⟨src, off, q⟩

end Spine
end Silmaril.Logic.Lem.CrossTarget
