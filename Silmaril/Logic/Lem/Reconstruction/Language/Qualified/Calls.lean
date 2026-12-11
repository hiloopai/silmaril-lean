module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Rigid
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Default

/-! # Ordered dictionary evidence before choosing implementations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Expression
open Elaboration (Key Namespace components)
variable {g : Store} {ns : Namespace} {ps ls : List String} {n : Nat}
    {Γ : Ctx n ls.length} {ws : List (String × Nat)}

/-- All factories, in registration order, including defaults with prerequisites. -/
abbrev Valid (g : Store) := ∀ x ∈ (inventory g).context.factories, x.2.Valid

def entries (g : Store) (h : Valid g) : List (Classes.Entry (fragment g)) :=
  (inventory g).context.factories.attach.map fun (x : {e // e ∈ (inventory g).context.factories}) =>
    ⟨x.val.2, h x.val x.property, .factory x.val.1 x.val.2 x.property⟩

inductive Request (n : Nat) where
  | type (goal : Classes.Goal n)
  | length (path : Key) (width : Nat) (dict : Ty n)

def Request.domain : Request n → Ty n
  | .type goal => goal.dict
  | .length _ _ a => a

def request {s : Numeric.Source.Signature} (ν : Numeric.Assignment s.params.sizes.length)
    (σ : Fin s.params.types.length → Ty n) : Numeric.Class.Need s → Request n
  | .ordinary r => .type (r.at σ)
  | .length path i dict => .length path (ν i) ((dict.erase ν).subst σ)

theorem request_domain {s : Numeric.Source.Signature} (ν : Numeric.Assignment s.params.sizes.length)
    (σ : Fin s.params.types.length → Ty n) (r : Numeric.Class.Need s) :
    (r.dict.erase ν).subst σ = (request ν σ r).domain := by
  cases r with
  | length => rfl
  | ordinary p => rw [Numeric.Class.Need.dict, Numeric.Ty.erase_rigid, Classes.Goal.dict, Classes.Class.subst_dict]; rfl

theorem layout {s : Numeric.Source.Signature} (ν : Numeric.Assignment s.params.sizes.length)
    (σ : Fin s.params.types.length → Ty n) (rs : List (Numeric.Class.Need s)) :
    ((Numeric.Class.Qualified.arrows rs s.scheme.body).erase ν).subst σ =
      Ty.arrows (fun i => (request ν σ (rs.get i)).domain) ((s.scheme.body.erase ν).subst σ) := by
  induction rs with
  | nil => rfl
  | cons r _ ih => exact congrArg₂ Ty.arr (request_domain ν σ r) ih

/-- Length slots distinguish the class and the actual width even when the
dictionary carrier is constant. Ordinary selection uses Lem's ordered rules. -/
inductive Argument (g : Store) (ls : List String) (Γ : Ctx n ls.length) (ws : List (String × Nat)) :
    Request n → Type where
  | ordinary {goal} (valid : Valid g) (clear : Classes.Grouping.clear goal.arg)
      (x : Numeric.Adapter.Constrained.Dictionary (entries g valid) (Classes.Adapter.dictionaries ls Γ) goal) :
      Argument g ls Γ ws (.type goal)
  | bound {path width dict} (i : Fin ws.length) (j : Fin ls.length) :
      (ws.get i).2 = width →
      ls.finIdxOf? ("#length-class:" ++ String.intercalate "." path ++ "#" ++ toString i.val) = some j →
      Γ j = dict → Argument g ls Γ ws (.length path width dict)
  | instanceDef {key c width dict} (h : (Numeric.Class.headers g.numeric).lookup c.path = some c)
      (reg : ((c.path, width), key) ∈ Numeric.Class.factories g.numeric) :
      (Numeric.Class.factories g.numeric).lookup (c.path, width) = some key →
      (c.factory width).body.subst Fin.elim0 = dict → Argument g ls Γ ws (.length c.path width dict)

def Argument.term : {r : Request n} → Argument g ls Γ ws r → Term (fragment g) Γ r.domain
  | _, .ordinary _ _ x => x.val
  | _, .bound _ j _ _ h => h ▸ .var j
  | _, .instanceDef h reg _ eq => (Ref.mk (F := fragment g) _ (.lengthFactory _ _ _ h reg) Fin.elim0).term eq

variable {D : TypeModel}

def Argument.value (M : @Model D (fragment g)) (δ : TyEnv n) (ρ : Env δ Γ) :
    {r : Request n} → Argument g ls Γ ws r → Val δ r.domain
  | _, .ordinary _ _ x => x.value M δ ρ
  | _, .bound _ j _ _ h => h ▸ ρ j
  | _, .instanceDef h reg _ eq => eq ▸ (Ref.mk (F := fragment g) _ (.lengthFactory _ _ _ h reg) Fin.elim0).eval M δ

/-- The authorized head determines the result and all hidden arguments.
A method cannot be used as an unconstrained value. -/
inductive Head (g : Store) (n : Nat) where
  | value (key : Key) (q : Classes.Qualified) (seen : (inventory g).context.qualified.lookup key = some q)
      (σ : Fin q.plain.arity → Ty n)
  | method (c : Classes.Class) (i : c.Field)
      (seen : (inventory g).context.methods.lookup (Classes.Adapter.methodKey c i) = some ⟨c, i⟩)
      (σ : Fin 1 → Ty n)
  | family (key : Key) (q : Numeric.Class.Qualified) (seen : (Numeric.Class.signatures g.numeric).lookup key = some q)
      (ν : Numeric.Assignment q.plain.params.sizes.length) (ok : Numeric.Satisfies q.plain.scheme.ranges ν)
      (σ : Fin q.plain.params.types.length → Ty n)

structure Application (g : Store) (n : Nat) where
  key : Key
  ref : Ref (fragment g) n
  result : Ty n
  count : Nat
  needs : Fin count → Request n
  layout : ref.type = Ty.arrows (fun i => (needs i).domain) result

def Head.application : Head g n → Application g n
  | .value k q h σ =>
    ⟨k, ⟨_, .value k q h, σ⟩, q.plain.body.subst σ, _, fun i => .type (q.goals σ i), q.subst_lower σ⟩
  | .method c j h σ =>
    let q := c.signature j
    ⟨Classes.Adapter.methodKey c j, ⟨_, .method c j h, σ⟩, q.plain.body.subst σ, _,
      fun i => .type (q.goals σ i), q.subst_lower σ⟩
  | .family k q h ν ok σ =>
    ⟨k, ⟨_, .family k q h ν ok, σ⟩, (q.plain.scheme.body.erase ν).subst σ, _,
      fun i => request ν σ (q.needs.get i), layout ν σ q.needs⟩

def Head.Clear : Head g n → Prop
  | .value k q h σ => Classes.Adapter.clearCall (.qualified q (Slot.value k q h) : Classes.Symbol (fragment g) _) σ
  | .method c j _ σ => Classes.Adapter.clearCall (.method c j : Classes.Symbol (fragment g) _) σ
  | .family k q _ ν _ σ => if k ∈ g.rigidModes then False
      else q.needs = [] ∨ TupleShape.clear ((q.plain.scheme.body.erase ν).subst σ)

inductive Form (g : Store) (ns : Namespace) (ps : List String) (ws : List (String × Nat)) : Forms ps where
  | call {ls Γ p} (u : Head g ps.length) (clear : u.Clear) (free : ls.finIdxOf? p.root.val = none)
      (resolved : ns.Resolves (components p) u.application.key)
      (args : ∀ i, Argument g ls Γ ws (u.application.needs i)) :
      Form g ns ps ws ⟨ls, Γ, .ident p, u.application.result⟩ Fin.elim0
  | rigid {ls Γ p a} (r : RigidRef g ps ws ls Γ a) (free : ls.finIdxOf? p.root.val = none)
      (resolved : ns.Resolves (components p) r.key) :
      Form g ns ps ws ⟨ls, Γ, .ident p, a⟩ Fin.elim0

def code {F} (f : Hom (fragment g) F) : Handler (Form g ns ps ws) (Site.Code F)
  | _, _, _, .call u _ _ _ args, _ =>
    (Term.apps (u.application.ref.term u.application.layout) fun i => (args i).term).map f
  | _, _, _, .rigid r _ _, _ => r.term.map f

def meaning (M : @Model D (fragment g)) (δ : TyEnv ps.length) :
    Handler (Form g ns ps ws) (Site.Value δ)
  | _, _, _, .call u _ _ _ args, _, ρ =>
    Curried.uncurry δ _ _ (u.application.layout ▸ u.application.ref.eval M δ)
      (fun i => (args i).value M δ ρ)
  | _, _, _, .rigid r _ _, _, ρ => r.value M δ ρ

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
