module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs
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
  expression : (w : World) → w.rules = policy → w.types = types → ExpressionHook w :=
    fun _ _ _ _ _ _ _ _ _ _ => none

def Hooks.forward {w v : World} (h : Hooks w.rules w.types) (f : Extension w v) :
    Hooks v.rules v.types where
  plan := h.plan
  install a hr hd := h.install a (hr.trans f.rules_eq) (hd.trans f.types_eq)
  expression a hr hd := h.expression a (hr.trans f.rules_eq) (hd.trans f.types_eq)

def Hooks.orElse {r D} (a b : Hooks r D) : Hooks r D where
  plan t s d := a.plan t s d <|> b.plan t s d
  install w hr hd s d p go := a.install w hr hd s d p go <|> b.install w hr hd s d p go
  expression w hr hd ns ps go ls Γ e hint :=
    a.expression w hr hd ns ps go ls Γ e hint <|> b.expression w hr hd ns ps go ls Γ e hint

/-- A combined policy admits independent derivations from either adapter.
Targets must coincide. Hooks for a component can take its inclusion as a
parameter and then be composed by `Hooks.orElse`. -/
def Rules.union (a b : Rules) (_ : a.target = b.target) : Rules where
  target := a.target
  builtins := (a.builtins ++ b.builtins).eraseDups
  basis D := (a.basis D).sum (b.basis D)
  reserved ns e := a.reserved ns e || b.reserved ns e
  expression w ns ps ls Γ e t term :=
    a.expression w ns ps ls Γ e t term ∨ b.expression w ns ps ls Γ e t term
  step w ns ps ls Γ e t term cs :=
    a.step w ns ps ls Γ e t term cs ∨ b.step w ns ps ls Γ e t term cs
  declaration w s d p v := a.declaration w s d p v ∨ b.declaration w s d p v

def Rules.Included (a b : Rules) : Prop :=
  a.target = b.target ∧
  (∀ w ns ps ls Γ e t term, a.expression w ns ps ls Γ e t term →
    b.expression w ns ps ls Γ e t term) ∧
  (∀ w s d p v, a.declaration w s d p v → b.declaration w s d p v) ∧
  (∀ w ns ps ls Γ e t term cs, a.step w ns ps ls Γ e t term cs →
    b.step w ns ps ls Γ e t term cs)

/-- A reusable adapter supplies hooks under any combined policy containing
its rules and a faithful copy of its initial primitives. -/
structure Component (a b : Rules) (D : TypeModel) where
  rules : a.Included b
  primitives : @Pattern.Includes D _ _ (b.basis D).reference (a.basis D).reference

namespace Component

variable {D : TypeModel} {a b c : Rules}

def refl (a : Rules) : Component a a D :=
  ⟨⟨rfl, by intros; assumption, by intros; assumption, by intros; assumption⟩, ⟨Hom.id _, rfl⟩⟩

def left (h : a.target = b.target) : Component a (a.union b h) D :=
  ⟨⟨rfl, by intros; left; assumption, by intros; left; assumption, by intros; left; assumption⟩,
    Basis.left _ _⟩

def right (h : a.target = b.target) : Component b (a.union b h) D :=
  ⟨⟨h.symm, by intros; right; assumption, by intros; right; assumption, by intros; right; assumption⟩,
    Basis.right _ _⟩

def trans (f : Component a b D) (g : Component b c D) : Component a c D where
  rules := ⟨f.rules.1.trans g.rules.1,
    fun _ _ _ _ _ _ _ _ h => g.rules.2.1 _ _ _ _ _ _ _ _ (f.rules.2.1 _ _ _ _ _ _ _ _ h),
    fun _ _ _ _ _ h => g.rules.2.2.1 _ _ _ _ _ (f.rules.2.2.1 _ _ _ _ _ h),
    fun _ _ _ _ _ _ _ _ _ h => g.rules.2.2.2 _ _ _ _ _ _ _ _ _ (f.rules.2.2.2 _ _ _ _ _ _ _ _ _ h)⟩
  primitives := includeThrough g.primitives f.primitives

def includes (f : Component a b D) {w : World} (hr : w.rules = some b) (hd : w.types = D) :
    @Pattern.Includes D _ _ (w.runtimeAt hd) (a.basis D).reference :=
  includeThrough (w.includes hr hd) f.primitives

end Component

abbrev Adapter (a : Rules) (D : TypeModel) :=
  (r : Rules) → Component a r D → Hooks (some r) D

def Adapter.hooks {a D} (f : Adapter a D) : Hooks (some a) D := f a (.refl a)

def Adapter.combine {a b D} (f : Adapter a D) (g : Adapter b D) (h : a.target = b.target) :
    Adapter (a.union b h) D := fun r i =>
  (f r ((Component.left h).trans i)).orElse (g r ((Component.right h).trans i))

end Silmaril.Logic.Lem.Elaboration
