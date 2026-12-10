module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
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
      (cs : a.profile.cls.Field → DeclPremise w.frag) {old} (sym : z.frag.Const a.profile.builder.lower) :
      Source.InstanceIn s.visible (lookupClass s.visible info.classes) d.val a →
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

end Silmaril.Logic.Lem.Classes.Adapter
