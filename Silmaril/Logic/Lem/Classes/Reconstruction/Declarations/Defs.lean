module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Fields
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching
public import Silmaril.Logic.Lem.Standard.Denotation.Defs

/-! # Whole-source contracts for class and instance installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction
open Elaboration (World Extension Component Rules Scope Publication Key)
open CrossTarget.Scheduled (Stored)

variable {t : Surface.Target} {D : TypeModel} {r : Rules} (inc : Component (Adapter.rules t) r D)
    {w v : World} (on : w.rules = some r)

def prior (s : Scope) : Adapter.Inventory := Adapter.inventory (inc.readNotes on) s.visible

/-- Precisely one new class-component note on the actual transition. -/
def Recorded (f : Extension w v) (n : Adapter.Note) : Prop :=
  inc.readNotes (f.rules_eq.trans on) = n :: inc.readNotes on

/-- Every published selector has its original expansion and a fresh
canonical identity. This also covers classes with no active fields. -/
def Selectors (w v : World) (c : Class) : Prop :=
  ∀ j : c.Field, w.lookup (Adapter.methodKey c j) = none ∧
    ∃ sym : v.frag.Const (c.signature j).lower,
      v.lookup (Adapter.methodKey c j) = some ⟨_, sym⟩ ∧
      Stored v (Adapter.methodKey c j) (s := (c.signature j).lower) (c.selector j v.data)

inductive ClassSteps (s : Scope) (d : Surface.Decl) (p : Publication) (c : Class) :
    {v : World} → Extension w v → Prop where
  | mk {u} (g : Extension w u) (x : Elaboration.NoteType u.rules) :
      Adapter.Installs t w s d (prior inc on s) p u (.cls c (Adapter.activeFields t d.val c)) →
      ClassSteps s d p c (g.comp (.note u x))

structure Registration (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  original : Class
  source : Source.ClassIn s.visible s.path d.val original
  steps : ClassSteps inc on s d p original f
  recorded : Recorded inc on f (.cls original (Adapter.activeFields t d.val original))
  projections : Selectors w v (Adapter.targetClass original (Adapter.activeFields t d.val original))
  pure : Development.installs f = false

def key (s : Scope) (d : Surface.Decl) := s.key (Adapter.factoryName d.span)

/-- No primitive batch, replacement or extra body can be substituted
for this definition. The final metadata step introduces no symbol. -/
inductive Added (w : World) (k : Key) (q : Scheme) (body : Body w.frag q) :
    {v : World} → Extension w v → Prop where
  | mk (fresh : w.lookup k = none) (x : Elaboration.NoteType w.rules) :
      Added w k q body ((Extension.add w k q body fresh).comp (.note (w.extend k q body) x))

structure Factory (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  original : Source.ParsedInstance
  source : (prior inc on s).Instance s.visible d.val original
  published : p = Adapter.instanceNames d.span
  fresh : Adapter.freshInstance s (prior inc on s).context original.profile
  old : Option Classes.Profile
  reports : Adapter.Reports w (prior inc on s).context (retained (prior inc on s).context original) old
  recorded : Recorded inc on f (.factory (key s d) (retained (prior inc on s).context original) old)
  fields : Adapter.Fields w (retained (prior inc on s).context original)
  added : Added w (key s d) _ (packed w (retained (prior inc on s).context original) fields) f
  language : Language w
  aligned : language.Aligned (prior inc on s).context s.visible
  rows : ∀ i, Field language (prior inc on s).context s.visible d original fields i
  complete : Complete rows

abbrev Evidence (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) :=
  Registration inc on f s d p ⊕ Factory inc on f s d p

variable {inc on} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

theorem Registration.noOperands (a : Registration inc on f s d p) : Whole.operands d.val = [] := by
  have h := a.source; generalize d.val = node, a.original = c at h ⊢; cases h; rfl

def Evidence.operand (a : Evidence inc on f s d p) (i : Index d) :
    Σ c : Whole.Context, c.Tree w s.visible ((Whole.operands d.val).get i).val :=
  match a with
  | .inl c => False.elim (by simpa [c.noOperands] using i.isLt)
  | .inr b =>
    let row := b.rows i
    ⟨row.operand.1, row.written.same.symm ▸ row.operand.2⟩

def Evidence.plan (a : Evidence inc on f s d p) : Whole.Plan d :=
  fun i => .single (a.operand i).1

def contract (inc : Component (Adapter.rules t) r D) : Whole.Contract :=
  fun f s d p plan => ∃ on, ∃ a : Evidence inc on f s d p, plan = a.plan

def Evidence.installation (a : Evidence inc on f s d p) : Whole.Installation (contract inc) f s d p :=
  ⟨a.plan, ⟨on, a, rfl⟩, fun i _ => (a.operand i).2⟩

/-- In addition to typing, identify the actual intrinsic trees,
including their selected evidence and the private typing of omitted rows. -/
def law (inc : Component (Adapter.rules t) r D) : Whole.Contract.Law (contract inc) :=
  fun {_ _ f s d p} x => ∃ on, ∃ a : Evidence inc on f s d p, x = a.installation

theorem Evidence.matches (a : Evidence inc on f s d p) : law inc a.installation := ⟨on, a, rfl⟩

theorem Evidence.covered (a : Evidence inc on f s d p) : Whole.Covered (contract inc) f s d p :=
  ⟨a.plan, ⟨on, a, rfl⟩, fun i _ => (a.operand i).2.typing⟩

theorem covered_iff : Whole.Covered (contract inc) f s d p ↔
    ∃ on, Nonempty (Evidence inc on f s d p) :=
  ⟨fun ⟨_, ⟨hr, g, _⟩, _⟩ => ⟨hr, ⟨g⟩⟩, fun ⟨_, ⟨g⟩⟩ => g.covered⟩

/-- A supplement that leaves this component's log unchanged cannot
authorize a class or instance at this site, irrespective of fuel. -/
theorem requires_note (hr : w.rules = some r) (h : Whole.Covered (contract inc) f s d p) :
    (inc.readNotes (f.rules_eq.trans hr)).length = (inc.readNotes hr).length + 1 := by
  obtain ⟨_, ⟨_, a | b, _⟩, _⟩ := h
  · exact congrArg List.length a.recorded
  · exact congrArg List.length b.recorded

theorem matched_iff : (∃ x : Whole.Installation (contract inc) f s d p, law inc x) ↔
    ∃ on, Nonempty (Evidence inc on f s d p) :=
  ⟨fun ⟨_, hr, g, _⟩ => ⟨hr, ⟨g⟩⟩, fun ⟨_, ⟨g⟩⟩ => ⟨g.installation, g.matches⟩⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
