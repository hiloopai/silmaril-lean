module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups
public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Order
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Meaning

/-! # Simultaneous assignments specified by the original operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration
open Pattern (Locals)
open Pattern.Source (toScope)
open Indreln.Source (memberNames)
variable {D : TypeModel} {ps : List String} {g s' : Store} {s : Scope}
  {sp : Surface.Span} {ts : Surface.Targets} {n k : Nat}

abbrev PatternOps (D : TypeModel) := ∀ {n} (δ : TyEnv n), @Patterns.Ops D n δ

def pushEnv {δ : TyEnv n} {l : Locals n} (ρ : @Env _ _ D δ l.ctx) :
    (ds : Locals n) → Env δ ds.ctx → Env δ (push l ds).ctx
  | [], _ => ρ
  | d :: ds, xs => pushEnv (l := d :: l) (ρ.push (xs 0)) ds (fun j => xs j.succ)

namespace Members
variable (a : Members ps k) (v : a.Index) (δ : TyEnv ps.length)

abbrev Table := @Env _ _ D δ (fun i => Ty.arrows (a.dicts v).ctx (a.types v i))

def apply (xs : a.Table (D := D) v δ) (ds : Env δ (a.dicts v).ctx) : Env δ (a.types v) :=
  fun i => Curried.uncurry δ _ _ (xs i) ds

/-- Observe the actual public symbol. Indexed keys include the assignment
even when two specializations erase to the same type. -/
def Public (s : Scope) (name : Fin k → String) (M : @Model D s'.frag)
    (Q : Model (Qualified.fragment s')) (δ : TyEnv ps.length) :
    (h : Members ps k) → (v : h.Index) → h.Table (D := D) v δ → Prop
  | .plain tys, _, xs => ∀ i, ∃ f : s'.known (s.key (name i)) ⟨ps.length, tys i⟩,
      M _ ⟨_, f⟩ δ = xs i
  | .qualified tys h, _, xs => ∀ i,
      let q := h.spec tys i
      ∃ f : (Qualified.inventory s').context.qualified.lookup (s.key (name i)) = some q,
        (h.permutation tys i).values δ (Q _ (.value _ q f) δ) = xs i
  | .sized h, ν, xs => ∀ i,
      ∃ f : (Numeric.Class.signatures s'.numeric).lookup (s.key (name i)) = some (h.spec i),
        (h.permutation ν i).values δ
          (Qualified.lower_eq (h.spec i) ν.val ▸ Q _ (.family _ _ f ν.val ν.property) δ) = xs i

end Members

/-- One successful match supplies *all* exports. A miss at any admitted
type assignment prevents this simultaneous interpretation. -/
def Destructure.Means {b} (h : Destructure g s ts b) (ops : PatternOps D) (M : @Model D h.publish.frag)
    (u : (h.plan (sp := sp)).Value (D := D)) : Prop :=
  ∀ δ, ∃ ρ : Env δ (h.bound ++ []).ctx,
    h.pat.match? (ops δ) (u (0 : Fin 1) () δ (fun i => i.elim0)) [] (fun i => i.elim0) = some ρ ∧
    ∀ i, ∃ f : h.publish.known (Pattern.Linker.key s h.bound i) (Pattern.Linker.scheme h.bound i),
      M _ ⟨_, f⟩ δ = (List.append_nil h.bound ▸ ρ : Env δ h.bound.ctx) i

/-- Pull a value at an original position back to its typed row. -/
def read.{u} {α β : Type} (e : α ≃ β) (A : β → Type u) (u : ∀ j, A (e j)) (x : β) : A x :=
  e.apply_symm_apply x ▸ u (e.symm x)

namespace Recursive
variable {bs : List Binding} (h : Recursive g s bs) (ops : PatternOps D)
  (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))
  (v : h.header.Index) (δ : TyEnv h.params.length)

def rhs (i) (j) : @Expression.Site.Value _ D δ ((h.patterns v i).sites (h.result v i) j) :=
  read (h.rows.locate (ts := ts)) (fun x => (h.site x v).Value (D := D)) (fun k => u k v) ⟨i, j⟩ δ

def env (peers : @Env _ _ D δ (h.header.types v)) (ds : Env δ (h.header.dicts v).ctx) :
    Env δ (h.rows.outer h.header v).ctx :=
  pushEnv ((Pattern.Linker.locals _ _).property.env δ peers) _ ds

def Equations (peers : @Env _ _ D δ (h.header.types v)) (ds : Env δ (h.header.dicts v).ctx) : Prop :=
  ∀ i args, ∃ j ρ, (h.patterns v i).Priority (ops δ) (h.env v δ peers ds)
    (Pattern.Expression.pack δ (h.inputs v i) args) j ρ ∧
    h.rhs u v δ i j (toScope (Pattern.Linker.scope _).property δ ρ) =
      Curried.uncurry δ _ _ (h.arrow v i ▸ peers i) args

def Means (M : @Model D s'.frag) (Q : Model (Qualified.fragment s')) : Prop :=
  ∀ ν η, ∃ xs, h.header.Public s h.rows.names.get M Q η ν xs ∧
    ∀ ds, h.Equations ops u ν η (h.header.apply ν η xs ds) ds

end Recursive

namespace Relations
open Indreln.Source.Coverage (Slot)
variable {ms : List Surface.Relation} {rs : List Surface.Rule} (h : Relations g s ms rs)
  (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))
  (v : h.header.Index) (δ : TyEnv h.params.length) (ds : @Env _ _ D δ (h.header.dicts v).ctx)

noncomputable def locate (sp : Surface.Span) (ts : Surface.Targets) (ms : List Surface.Relation)
    (rs : List Surface.Rule) :=
  Equiv.ofBijective _ (Indreln.Source.Coverage.locate_bijective (d := ⟨sp, .relations ts ms rs⟩) rfl)

noncomputable def value (x : Slot rs) : (h.site x v).Value (D := D) :=
  read (locate sp ts ms rs) (fun y => (h.site y v).Value (D := D)) (fun i => u i v) x

variable (Y : Indreln.Relations D (h.sig v) δ) (k : Fin rs.length)
  (ρ : Env δ (h.rule v k).locals)

noncomputable def env : Env δ (Pattern.Linker.scope (h.outer v k)).val :=
  let prior := Indreln.Source.Positive.toSource (Indreln.Source.Positive.width ms (rs.get k))
    (Indreln.Binders.extend (Indreln.characteristic Y) ρ)
  toScope (Pattern.Linker.scope _).property δ (pushEnv ((Pattern.Linker.locals _ _).property.env δ prior) _ ds)

def Enabled : Prop := h.value u v ⟨k, none⟩ δ (h.env v δ ds Y k ρ) = true

noncomputable def result : Indreln.Fact D (h.sig v) δ :=
  ⟨(h.rule v k).member, fun j =>
    h.value u v ⟨k, some (j.cast (h.rule v k).arity.symm)⟩ δ (h.env v δ ds Y k ρ)⟩

def Closed : Prop :=
  ∀ i η, h.Enabled u v δ ds Y i η → (h.result u v δ ds Y i η).holds Y

def predicates (xs : @Env _ _ D δ (h.header.types v)) : Env δ (Indreln.predicateTypes (h.sig v)) :=
  fun i => h.predicate v i ▸ xs i

/-- The installed predicates form the least closed family at *each*
assignment of parameters and dictionaries. -/
def Means (M : @Model D s'.frag) (Q : Model (Qualified.fragment s')) : Prop :=
  ∀ ν η, ∃ xs, h.header.Public s (memberNames ms) M Q η ν xs ∧
    ∀ dict, IsLeast {Z | h.Closed u ν η dict Z}
      (Indreln.relations (h.predicates ν η (h.header.apply ν η xs dict)))

/-- A finite derivation presentation has the same ordered children,
enabled instances and conclusions as the open source group. Agreement
is required on every candidate, not just on its least fixed point. -/
def Requests.Presents {w : World} {h : Relations g s ms rs} (a : h.Requests)
    (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))
    (b : Indreln.Source.Linked (Indreln.Source.Adapter.environment s) w s ms rs)
    (M : @Model D w.frag) : Prop :=
  b.ps = h.params ∧ HEq b.sig (h.sig a.index) ∧
  (∀ i j, HEq (b.mode i j) (a.mode i j).val) ∧
  ∀ k, let clause := b.clauses k
    let core := Indreln.Positive.ofRule clause
    clause.head.rel = (h.rule a.index k).member ∧
    HEq clause.locals.types (h.rule a.index k).locals ∧
    (Indreln.Generation.calls clause.premise).map (·.rel) = a.children k ∧
    HEq (fun δ Y ρ => core.enabled (Indreln.Compile.model M) δ Y ρ)
      (fun δ Y ρ => h.Enabled u a.index δ (a.dicts.symm ▸ (fun j => j.elim0)) Y k ρ) ∧
    HEq (fun δ Y ρ => core.result (Indreln.Compile.model M) δ Y ρ)
      (fun δ Y ρ => h.result u a.index δ (a.dicts.symm ▸ (fun j => j.elim0)) Y k ρ)

/-- The existing generated-symbol law specifies constructors, valid
witness checks and complete ordered search at their original keys. -/
def Exports.Auxiliary {h : Relations g s ms rs} (a : h.Exports)
    (u : (h.plan (sp := sp) (ts := ts)).Value (D := D)) (N : @Model D a.publish.frag) : Prop :=
  match a with
  | .predicates _ => True
  | .generated req names fresh =>
    ∃ (w : World) (b : Indreln.Source.Linked (Indreln.Source.Adapter.environment s) w s ms rs)
      (M : Model w.frag) (C : Indreln.Source.Adapter.Carriers b D),
      req.Presents u b M ∧ ∀ item : Indreln.Source.Adapter.Item b,
        ∃ f : (Exports.generated req names fresh).publish.known (s.key item.name) ⟨b.ps.length, item.type⟩,
          ∀ δ, Indreln.Source.Adapter.Meaning b C M δ item (N _ ⟨_, f⟩ δ)

end Relations

/-- The incoming interpretation determines the operand values. The
outgoing interpretation is observed only at the declared keys. -/
def Rule.Means {t d p plan} (r : Rule t g s d p s' plan) (ops : PatternOps D)
    (_before : @Model D g.frag) (after : Model s'.frag)
    (_qbefore : Model (Qualified.fragment g)) (qafter : Model (Qualified.fragment s'))
    (u : plan.Value (D := D)) : Prop :=
  match r with
  | .pattern h _ => h.Means ops after u
  | .recursive h _ => h.Means ops u after qafter
  | .relations h a _ => h.Means u after qafter ∧ a.Auxiliary u after

end Silmaril.Logic.Lem.Reconstruction.Language.Groups
