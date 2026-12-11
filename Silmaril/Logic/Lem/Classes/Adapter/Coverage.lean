module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Classes.Interpretation.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Source occurrences governed by the class adapter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Frame World Rules Key Scope Publication Extension)

/-- Every class and instance, and every explicitly constrained signature,
requires class interpretation in a successful file. -/
inductive Required : Surface.DeclNode → Prop where
  | cls {flag n arg ms} : Required (.classDef flag n arg ms)
  | inst {flag q c arg ds} : Required (.instanceDef flag q c arg ds)
  | spec {x ascii ty} : Source.predicates ty ≠ [] → Required (.spec x ascii ty)

/-- Inclusion suffices to produce a shared derivation. Extracting one
from an arbitrary shared development additionally requires that no other
rule admits a conflicting interpretation of this particular node. -/
def Governed (r : Rules) (d : Surface.DeclNode) : Prop :=
  (∀ w s span p v, r.declaration w s ⟨span, d⟩ p v → DeclarationRule r.target w s ⟨span, d⟩ p v) ∧
  (∀ w s span p v cs, r.declarationStep w s ⟨span, d⟩ p v cs → StepRule w s ⟨span, d⟩ p v cs)

/-- The source rule holds with the *final* designated interpretation
restricted to the symbols present immediately after installation. -/
def Reached (t : Surface.Target) (finish : World) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ (w v : World) (f : Extension v finish),
    (DeclarationRule t w.frame s d p v.frame ∨ ∃ cs, StepRule w.frame s d p v.frame cs ∧
      ∀ c ∈ cs, Elaboration.DeclPremise.Lowered (w := w) c) ∧
    @Core.Model.reduct v.types _ _ f.hom (finish.runtimeAt f.types_eq) = v.runtime ∧
    ∀ k c, v.lookup k = some c → finish.lookup k = some (c.map f.hom)

def Declared (t : Surface.Target) (finish : World) (k : Key) (d : Surface.DeclNode) : Prop :=
  ∃ s span p, s.path = k ∧ p.valid s ∧ Reached t finish s ⟨span, d⟩ p

open Core
open Elaboration (DeclPremise)

/-- No method value can be observed through this dictionary. Its
only value after supplying any prerequisites is the empty tail. -/
def EmptyInstalled (z : World) {D : TypeModel} (hd : z.types = D) (k : Key) (r : Profile) : Prop :=
  letI := D
  let s := (emptyProfile r).builder.lower
  ∃ sym : z.frag.Const s, z.lookup k = some ⟨s, sym⟩ ∧
    ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)),
      Curried.uncurry δ (r.spec.domains Ty.param) .bool (z.runtimeAt hd _ sym δ) ds = true

/-- The denotation of a mixed definition at any later world. The local
slot order is fixed, and every expression premise has a derivation in
the policy in force before the declaration. -/
inductive Realizes (w : World) (s : Scope) (d : Surface.Decl) (info : Inventory)
    (z : World) (hd : z.types = w.types) : Elaboration.Publication → Note → Prop where
  | value {e ps q k p note c} (u : Term w.frag q.ctx q.plain.body) (sym : z.frag.Const q.lower) :
      Destination w s info d.val e (ps, q) k p note → q.Valid →
      ChildOf s.visible ps (slots q) e.val u c → c.Lowered (w := w) → z.lookup k = some ⟨_, sym⟩ →
      (letI := w.types
       ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)),
         Curried.uncurry δ (q.domains Ty.param) q.plain.body (z.runtimeAt hd _ sym δ) ds =
           u.eval w.runtime δ (Indreln.Binders.extend (fun i => i.elim0) ds)) →
      Realizes w s d info z hd p note
  | factory (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old raw extra} (sym : z.frag.Const a.profile.builder.lower) :
      info.Instance s.visible d.val raw → FactoryFields w info.context s.visible raw a extra →
      (∀ c ∈ extra, c.Lowered (w := w)) →
      Reports w info.context a.profile old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i) ∧
        (cs i).Lowered (w := w)) →
      z.lookup (s.key (factoryName d.span)) = some ⟨_, sym⟩ →
      (letI := w.types
       let r := a.profile
       ∀ (δ : TyEnv r.spec.plain.arity) (ds : Env δ (r.spec.domains Ty.param)) i,
         Dictionary.get δ (Curried.uncurry δ (r.spec.domains Ty.param) (r.cls.dict r.spec.plain.body)
           (z.runtimeAt hd _ sym δ) ds) i = (xs i).eval w.runtime δ (Indreln.Binders.extend (fun j => j.elim0) ds)) →
      Realizes w s d info z hd (instanceNames d.span) (.factory (s.key (factoryName d.span)) a.profile old)
  | inactive (a : Source.ParsedInstance) (xs : Fields w a.profile)
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old} :
      info.Instance s.visible d.val a → a.profile.cls ∈ info.context.erased →
      Reports w info.context (emptyProfile a.profile) old →
      (∀ i, ChildOf s.visible a.params (slots a.profile.spec) (a.bodies i).val (xs i) (cs i) ∧
        (cs i).Lowered (w := w)) →
      EmptyInstalled z hd (s.key (factoryName d.span)) a.profile →
      Realizes w s d info z hd (instanceNames d.span) (.factory (s.key (factoryName d.span)) (emptyProfile a.profile) old)

variable {T : TypeModel} {F : Fragment} {n d : Nat} {s : Scheme} {Γ : Ctx n d}

/-- Interpret the selected original factories directly in the model. -/
def ArgumentValue (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (env : Given F Γ)
    (rs : List (Entry F)) (args : List Surface.Expr) (u : Symbol F s) (σ : Fin s.arity → Ty n)
    (i : Fin u.needs.length) (v : Val δ (u.signature.domains σ i)) : Prop :=
  let p := u.needs.get i
  ∃ shape, Grouping.Observed (Grouping.positions p.param s.body args) (σ p.param) shape ∧
    ∃ e : Evidence F (u.signature.goals σ i), Grouping.Choice rs shape e ∧
      e.interpret M δ (fun q => (env q).map fun t => t.eval M δ ρ) = some v

/-- Ordinary function application to each checked operand's value, in
source order. The result need not be Boolean. -/
inductive AppliedValue {ps ls : List String} {Γ : Ctx ps.length ls.length}
    (M : @Model T F) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    (a : Ty ps.length) → Val δ a → List Surface.Expr → List (Elaboration.Premise F ps) →
    (b : Ty ps.length) → Val δ b → Prop where
  | nil {a} (v : Val δ a) : AppliedValue M δ ρ a v [] [] a v
  | cons {a b r} {f : Val δ (.arr a b)} {t : Term F Γ a} {x xs cs} {v : Val δ r} :
      AppliedValue M δ ρ b (f (t.eval M δ ρ)) xs cs r v →
      AppliedValue M δ ρ (.arr a b) f (x :: xs) (⟨ls, Γ, x.val, a, t⟩ :: cs) r v

def ApplicationValue (w : World) (ctx : Context) (ns : Elaboration.Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) (cs : List (Elaboration.Premise w.frag ps))
    (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) (a : Ty ps.length) (v : @Val _ w.types δ a) : Prop :=
  letI := w.types
  ∃ p k xs s, ∃ (u : Symbol w.frag s) (σ : Fin s.arity → Ty ps.length) (rs : List (Entry w.frag))
    (ds : Env δ (u.signature.domains σ)),
    Spine e p xs ∧ ls.finIdxOf? p.root.val = none ∧ ns.Resolves (Elaboration.components p) k ∧
    Exposes w ctx k ⟨s, u⟩ ∧ Installed w ctx.factories rs ∧
    (∀ i x, ArgumentValue w.runtime δ ρ (dictionaries ls Γ).env rs xs u σ i x ↔ x = ds i) ∧
    AppliedValue w.runtime δ ρ _ (u.meaning w.runtime δ σ ds) xs cs a v

/-- Evaluate the dictionary by interpreting the selected original
factories, independently of building or evaluating the generated code. -/
def ValueAt (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (env : Given F Γ)
    (rs : List (Entry F)) (g : Goal n) (k : TupleShape.Key g.arg) (x : Val δ g.dict) : Prop :=
  ∃ e : Evidence F g, Grouping.Choice rs k.val e ∧
    e.interpret M δ (fun q => (env q).map fun t => t.eval M δ ρ) = some x

def KeyedValue (w : World) (ctx : Context) (ns : Elaboration.Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (R : Elaboration.Shape.Judgment Γ) (locals : Elaboration.Shape.Locals Γ)
    (e : Surface.ExprNode) (cs : List (Elaboration.Premise w.frag ps))
    (δ : TyEnv ps.length) (ρ : @Env _ _ w.types δ Γ) {a} (key : TupleShape.Key a) (v : @Val _ w.types δ a) : Prop :=
  letI := w.types
  ∃ p k xs s, ∃ (u : Symbol w.frag s) (σ : Fin s.arity → Ty ps.length) (rs : List (Entry w.frag))
    (body : Elaboration.Shape.Scheme s) (ds : List (Ty ps.length))
    (inst : Elaboration.Shape.Specialization body σ ds a (Elaboration.Shape.recover a)) (dicts : Env δ (u.signature.domains σ)),
    Spine e p xs ∧ ls.finIdxOf? p.root.val = none ∧ ns.Resolves (Elaboration.components p) k ∧
    Exposes w ctx k ⟨s, u⟩ ∧ SchemeAt ctx ns k body ∧ Installed w ctx.factories rs ∧
    Domains R locals (s.body.subst σ) xs ds a ∧ inst.result = key ∧
    (∀ i x, ValueAt w.runtime δ ρ (dictionaries ls Γ).env rs (u.signature.goals σ i)
      (inst.args (u.needs.get i).param) x ↔ x = dicts i) ∧
    AppliedValue w.runtime δ ρ _ (u.meaning w.runtime δ σ dicts) xs cs a v

end Silmaril.Logic.Lem.Classes.Adapter
