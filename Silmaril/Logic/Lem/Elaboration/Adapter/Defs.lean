module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Logic.Lem.Core.Thms

/-! # Extension points for the Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- The callback is bounded by the enclosing checker's remaining depth.
Changing local names and the matching context supports binding constructs. -/
abbrev Recur (w : World) (ns : Namespace) (ps : List String) :=
  (ls : List String) → (Γ : Ctx ps.length ls.length) →
    (e : Surface.Expr) → Option (Ty ps.length) → Check (Synth w ns ps ls Γ e.val)

abbrev ExpressionHook (w : World) :=
  (ns : Namespace) → (ps : List String) → Recur w ns ps →
    (ls : List String) → (Γ : Ctx ps.length ls.length) →
    (e : Surface.Expr) → Option (Ty ps.length) → Option (Check (Synth w ns ps ls Γ e.val))

/-- Optional tuple grouping of local variables, indexed by the same
context as the original expression interface. -/
abbrev KeyExpressionHook (w : World) :=
  (ns : Namespace) → (ps : List String) → Recur w ns ps →
    (ls : List String) → (Γ : Ctx ps.length ls.length) → Shape.Locals Γ →
    (e : Surface.Expr) → Option (Ty ps.length) → Option (Check (Synth w ns ps ls Γ e.val))

/-- The two hints are the ordinary carrier and the expected source
grouping. A supplied grouping must lower to the synthesized carrier. -/
abbrev RecurKeys (w : World) (ns : Namespace) (ps : List String) :=
  (ls : List String) → (Γ : Ctx ps.length ls.length) → Shape.Locals Γ →
    (e : Surface.Expr) → Option (Ty ps.length) → Option (Ty ps.length) → Check (Synth w ns ps ls Γ e.val)

abbrev GroupExpressionHook (w : World) :=
  (ns : Namespace) → (ps : List String) → RecurKeys w ns ps →
    (ls : List String) → (Γ : Ctx ps.length ls.length) → Shape.Locals Γ →
    (e : Surface.Expr) → Option (Ty ps.length) → Option (Ty ps.length) → Option (Check (Synth w ns ps ls Γ e.val))

def RecurKeys.plain {w ns ps} (go : RecurKeys w ns ps) : Recur w ns ps :=
  fun ls Γ e hint => go ls Γ (.empty Γ) e hint none

def KeyExpressionHook.withoutGroup {w} (h : KeyExpressionHook w) : GroupExpressionHook w :=
  fun ns ps go ls Γ δ e hint _ =>
    h ns ps (fun xs ctx t a => go xs ctx (δ.forward (ls := ls) xs ctx) t a none) ls Γ δ e hint

def ExpressionHook.withoutKeys {w} (hook : ExpressionHook w) : KeyExpressionHook w :=
  fun ns ps go ls Γ _ => hook ns ps go ls Γ

/-- Extend the independent lowering rules using the policy fixed at startup.
An ordinary derivation of `Lowers` needs no policy entry. -/
def Checked.adapt {w : World} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {e a} (b : Term w.frag Γ a) {r : Rules}
    (policy : w.rules = some r) (proof : r.expression w.frame ns ps ls Γ e a b) :
    Checked w ns ps ls Γ e a :=
  ⟨b.map (Hom.id _), .adapter w (.id w) r b policy proof⟩

def Checked.premise {w ns ps ls Γ e a} (b : Checked w ns ps ls Γ e a) : Premise w.frag ps :=
  ⟨ls, Γ, e, a, b.term⟩

/-- The rule fixes which subterms and contexts are needed. Their lowering
derivations come from the recursive checker, outside the adapter policy. -/
def Checked.adaptStep {w : World} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {e a} (b : Term w.frag Γ a) {r : Rules}
    (cs : List (Premise w.frag ps)) (policy : w.rules = some r)
    (rule : r.step w.frame ns ps ls Γ e a b cs)
    (children : ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) :
    Checked w ns ps ls Γ e a :=
  ⟨b, by
    have h := Lowers.step w (.id w) r b cs policy rule (by simpa [Extension.hom, Term.map_id] using children)
    simpa [Extension.hom, Term.map_id] using h⟩

/-- `none` declines a form. `some (.error ...)` commits to a diagnostic.
Planning precedes checking. Installation sees the actual preceding symbols,
the original declaration and the same publication as the lexical pass. -/
structure Hooks (policy : Option Rules) (types : TypeModel) where
  plan : Surface.Target → Scope → Surface.Decl → Option (Check Publication) := fun _ _ _ => none
  install : (w : World) → w.rules = policy → w.types = types →
    (s : Scope) → (d : Surface.Decl) → (p : Publication) →
    ((ps : List String) → Recur w s.visible ps) → Option (Check (Installation w s d p)) :=
    fun _ _ _ _ _ _ _ => none
  installStep : (w : World) → w.rules = policy → w.types = types →
    (s : Scope) → (d : Surface.Decl) → (p : Publication) →
    ((ps : List String) → Recur w s.visible ps) → Option (Check (CheckedInstallation w s d p)) :=
    fun _ _ _ _ _ _ _ => none
  installKeys : (w : World) → w.rules = policy → w.types = types →
    (s : Scope) → (d : Surface.Decl) → (p : Publication) →
    ((ps : List String) → RecurKeys w s.visible ps) → Option (Check (CheckedInstallation w s d p)) :=
    fun _ _ _ _ _ _ _ => none
  expression : (w : World) → w.rules = policy → w.types = types → ExpressionHook w :=
    fun _ _ _ _ _ _ _ _ _ _ => none
  /-- Try the context-sensitive route first within this component. -/
  expressionKeys : (w : World) → w.rules = policy → w.types = types → KeyExpressionHook w :=
    fun _ _ _ _ _ _ _ _ _ _ _ => none
  /-- Binding forms may pass extended locals and a grouped result to children. -/
  expressionGroup : (w : World) → w.rules = policy → w.types = types → GroupExpressionHook w :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ => none
  /-- Suggest a scheme for an unsigned, unresolved body. With ground
  annotations on a do block or quantifier, monomorphic synthesis comes first.
  A proposal commits to checking the entire original body at that scheme. -/
  propose : (w : World) → w.rules = policy → w.types = types →
    Namespace → Surface.Expr → Option Scheme := fun _ _ _ _ _ => none

/-- Recover the direct rule for a job for which the policy has no step rule. -/
theorem CheckedInstallation.direct {w s d p r} (i : CheckedInstallation w s d p)
    (hr : w.rules = some r) (noStep : ∀ cs, ¬ r.declarationStep w.frame s d p i.world.frame cs) :
    r.declaration w.frame s d p i.world.frame := by
  obtain ⟨q, h, rule⟩ := i.justified
  cases Option.some.inj (h.symm.trans hr)
  exact rule.elim id (fun ⟨cs, step, _⟩ => (noStep cs step).elim)

/-- Within a hook try the premise-bearing installer first. Across
components the declared left-to-right precedence applies to both kinds. -/
def Hooks.runInstall {r D} (h : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D)
    (s : Scope) (d : Surface.Decl) (p : Publication) (go : (ps : List String) → Recur w s.visible ps) :
    Option (Check (CheckedInstallation w s d p)) :=
  h.installStep w hr hd s d p go <|> (h.install w hr hd s d p go).map (·.map Installation.checked)

def Hooks.runExpression {r D} (h : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D) :
    KeyExpressionHook w := fun ns ps go ls Γ δ e hint =>
  h.expressionKeys w hr hd ns ps go ls Γ δ e hint <|> h.expression w hr hd ns ps go ls Γ e hint

def Hooks.runGroup {r D} (h : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D) :
    GroupExpressionHook w := fun ns ps go ls Γ δ e hint group =>
  h.expressionGroup w hr hd ns ps go ls Γ δ e hint group <|>
    (h.runExpression w hr hd).withoutGroup ns ps go ls Γ δ e hint group

def Hooks.runInstallKeys {r D} (h : Hooks r D) (w : World) (hr : w.rules = r) (hd : w.types = D)
    (s : Scope) (d : Surface.Decl) (p : Publication) (go : (ps : List String) → RecurKeys w s.visible ps) :=
  h.installKeys w hr hd s d p go <|> h.runInstall w hr hd s d p (fun ps => (go ps).plain)

def Hooks.forward {w v : World} (h : Hooks w.rules w.types) (f : Extension w v) :
    Hooks v.rules v.types where
  plan := h.plan
  install a hr hd := h.install a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  installStep a hr hd := h.installStep a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  expression a hr hd := h.expression a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  expressionKeys a hr hd := h.expressionKeys a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  installKeys a hr hd := h.installKeys a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  expressionGroup a hr hd := h.expressionGroup a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  propose a hr hd := h.propose a (hr.trans f.rules_eq) (hd.trans f.types_eq)

def Hooks.orElse {r D} (a b : Hooks r D) : Hooks r D where
  plan t s d := a.plan t s d <|> b.plan t s d
  install w hr hd s d p go := a.install w hr hd s d p go <|> b.install w hr hd s d p go
  installStep w hr hd s d p go :=
    a.runInstall w hr hd s d p go <|> b.runInstall w hr hd s d p go
  expression w hr hd ns ps go ls Γ e hint :=
    a.expression w hr hd ns ps go ls Γ e hint <|> b.expression w hr hd ns ps go ls Γ e hint
  -- If neither supplies a keyed result, leave ordinary dispatch to
  -- runExpression. An earlier ordinary answer still beats a later keyed one.
  expressionKeys w hr hd ns ps go ls Γ δ e hint :=
    a.expressionKeys w hr hd ns ps go ls Γ δ e hint <|>
      (b.expressionKeys w hr hd ns ps go ls Γ δ e hint).map fun x =>
        (a.expression w hr hd ns ps go ls Γ e hint).getD x
  installKeys w hr hd s d p go :=
    a.runInstallKeys w hr hd s d p go <|> b.installKeys w hr hd s d p go
  expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
    a.expressionGroup w hr hd ns ps go ls Γ δ e hint group <|>
      (b.expressionGroup w hr hd ns ps go ls Γ δ e hint group).map fun x =>
        ((a.runExpression w hr hd).withoutGroup ns ps go ls Γ δ e hint group).getD x
  propose w hr hd ns e := a.propose w hr hd ns e <|> b.propose w hr hd ns e

/-- A combined policy admits independent derivations from either adapter.
Targets must coincide. Hooks for a component can take its inclusion as a
parameter and then be composed by `Hooks.orElse`. -/
def Rules.union (a b : Rules) (_ : a.target = b.target) : Rules where
  target := a.target
  Note := a.Note ⊕ b.Note
  builtins := (a.builtins ++ b.builtins).eraseDups
  typeBindings := (a.typeBindings ++ b.typeBindings).eraseDups
  basis D := (a.basis D).sum (b.basis D)
  sourceScheme ns k s := a.sourceScheme ns k s <|> b.sourceScheme ns k s
  claimScheme notes w ns k s :=
    a.claimScheme (notes.filterMap (Sum.elim some (fun _ => none))) w ns k s <|>
    b.claimScheme (notes.filterMap (Sum.elim (fun _ => none) some)) w ns k s
  familyInputs := Sum.elim a.familyInputs b.familyInputs
  reserved ns e := a.reserved ns e || b.reserved ns e
  expression w ns ps ls Γ e t term :=
    a.expression w ns ps ls Γ e t term ∨ b.expression w ns ps ls Γ e t term
  step w ns ps ls Γ e t term cs :=
    a.step w ns ps ls Γ e t term cs ∨ b.step w ns ps ls Γ e t term cs
  declaration w s d p v := a.declaration w s d p v ∨ b.declaration w s d p v
  declarationStep w s d p v cs := a.declarationStep w s d p v cs ∨ b.declarationStep w s d p v cs

def Rules.Included (a b : Rules) : Prop :=
  a.target = b.target ∧
  (∀ w ns ps ls Γ e t term, a.expression w ns ps ls Γ e t term →
    b.expression w ns ps ls Γ e t term) ∧
  (∀ w s d p v, a.declaration w s d p v → b.declaration w s d p v) ∧
  (∀ w ns ps ls Γ e t term cs, a.step w ns ps ls Γ e t term cs →
    b.step w ns ps ls Γ e t term cs)

/-- A partial projection of the combined typed log. A component
recovers its own entries, in order, without a dynamic type cast. -/
structure NoteMap (A B : Type) where
  put : A → B
  get? : B → Option A
  recover : ∀ n, get? (put n) = some n

namespace NoteMap
variable {A B C : Type}

def id : NoteMap A A := ⟨fun x => x, some, fun _ => rfl⟩
def left : NoteMap A (A ⊕ B) := ⟨Sum.inl, Sum.elim some (fun _ => none), fun _ => rfl⟩
def right : NoteMap B (A ⊕ B) := ⟨Sum.inr, Sum.elim (fun _ => none) some, fun _ => rfl⟩

def trans (f : NoteMap A B) (g : NoteMap B C) : NoteMap A C :=
  ⟨g.put ∘ f.put, fun n => (g.get? n).bind f.get?, by intro n; simp [g.recover, f.recover]⟩

end NoteMap

/-- A reusable adapter supplies hooks under any combined policy containing
its rules and a faithful copy of its initial primitives. -/
structure Component (a b : Rules) (D : TypeModel) where
  rules : a.Included b
  declarationStep : ∀ w s d p v cs, a.declarationStep w s d p v cs → b.declarationStep w s d p v cs
  notes : NoteMap a.Note b.Note
  primitives : @Pattern.Includes D _ _ (b.basis D).reference (a.basis D).reference

namespace Component

variable {D : TypeModel} {a b c : Rules}

def refl (a : Rules) : Component a a D :=
  ⟨⟨rfl, by intros; assumption, by intros; assumption, by intros; assumption⟩, by intros; assumption, .id, ⟨Hom.id _, rfl⟩⟩

def left (h : a.target = b.target) : Component a (a.union b h) D :=
  ⟨⟨rfl, by intros; left; assumption, by intros; left; assumption, by intros; left; assumption⟩,
    by intros; left; assumption, .left, Basis.left _ _⟩

def right (h : a.target = b.target) : Component b (a.union b h) D :=
  ⟨⟨h.symm, by intros; right; assumption, by intros; right; assumption, by intros; right; assumption⟩,
    by intros; right; assumption, .right, Basis.right _ _⟩

def trans (f : Component a b D) (g : Component b c D) : Component a c D where
  rules := ⟨f.rules.1.trans g.rules.1,
    fun _ _ _ _ _ _ _ _ h => g.rules.2.1 _ _ _ _ _ _ _ _ (f.rules.2.1 _ _ _ _ _ _ _ _ h),
    fun _ _ _ _ _ h => g.rules.2.2.1 _ _ _ _ _ (f.rules.2.2.1 _ _ _ _ _ h),
    fun _ _ _ _ _ _ _ _ _ h => g.rules.2.2.2 _ _ _ _ _ _ _ _ _ (f.rules.2.2.2 _ _ _ _ _ _ _ _ _ h)⟩
  declarationStep w s d p v cs h := g.declarationStep w s d p v cs (f.declarationStep w s d p v cs h)
  notes := f.notes.trans g.notes
  primitives := includeThrough g.primitives f.primitives

def includes (f : Component a b D) {w : World} (hr : w.rules = some b) (hd : w.types = D) :
    @Pattern.Includes D _ _ (w.runtimeAt hd) (a.basis D).reference :=
  includeThrough (w.includes hr hd) f.primitives

def readNotes (f : Component a b D) {w : World} (h : w.rules = some b) : List a.Note :=
  (w.notesFor h).filterMap f.notes.get?

def note (f : Component a b D) {w : World} (h : w.rules = some b) (n : a.Note) : NoteType w.rules :=
  w.noteOf h (f.notes.put n)

end Component

/-- A component sees its own newly prepended payload at the head. -/
theorem Component.read_note {a b D} {w : World} (f : Component a b D) (hr : w.rules = some b) (n : a.Note) :
    f.readNotes (w := w.prepend (f.note hr n)) hr = n :: f.readNotes hr := by
  change ((cast (congrArg NoteType hr) (cast (congrArg NoteType hr.symm) (f.notes.put n)) ::
    w.notesFor hr).filterMap f.notes.get?) = n :: (w.notesFor hr).filterMap f.notes.get?
  erw [cast_cast, cast_eq, List.filterMap_cons, f.notes.recover]

/-- Every component retains all earlier payloads in order. -/
theorem Component.read_suffix {a b D w v} (f : Component a b D)
    (e : Extension w v) (hr : w.rules = some b) :
    ∃ ns, f.readNotes (e.rules_eq.trans hr) = ns ++ f.readNotes hr := by
  obtain ⟨ns, h⟩ := e.notes_suffix hr
  exact ⟨ns.filterMap f.notes.get?, by simp [Component.readNotes, h]⟩

abbrev Adapter (a : Rules) (D : TypeModel) :=
  (r : Rules) → Component a r D → Hooks (some r) D

def Adapter.hooks {a D} (f : Adapter a D) : Hooks (some a) D := f a (.refl a)

def Adapter.combine {a b D} (f : Adapter a D) (g : Adapter b D) (h : a.target = b.target) :
    Adapter (a.union b h) D := fun r i =>
  (f r ((Component.left h).trans i)).orElse (g r ((Component.right h).trans i))

end Silmaril.Logic.Lem.Elaboration
