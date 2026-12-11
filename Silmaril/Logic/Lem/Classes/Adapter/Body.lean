module

public import Silmaril.Logic.Lem.Classes.Adapter.Expression
public import Silmaril.Logic.Lem.Classes.Adapter.Ordering
public import Silmaril.Logic.Lem.Classes.Grouping.Thms

/-! # Checking qualified globals and instance methods at their lexical scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core Indreln.Binders
open Elaboration (World Namespace Check reject)

/-- Keep the source parameter names when the type comes from a declaration.
The indices in the executable scheme are in exactly this order. -/
inductive TypedAt (v : World) (ns : Namespace) (ps : List String) (e : Surface.ExprNode) :
    {n : Nat} → (a : Ty n) → Term v.frag Fin.elim0 a → Prop where
  | mk {a : Ty ps.length} {t} : Elaboration.Lowers v ns ps [] Fin.elim0 e a t.erase → TypedAt v ns ps e a t

def checkAt (v : World) (ns : Namespace) (ps : List String) (rhs : Surface.Expr) (fuel : Nat)
    {n : Nat} (a : Ty n) (key : Option (TupleShape.Key a) := none) : Check {t // TypedAt v ns ps rhs.val a t} :=
  if h : n = ps.length then
    match n, h, a, key with
    | _, rfl, a, key => do
      let hook : Elaboration.ExpressionHook v := fun env _ _ _ _ e _ =>
        if v.rules.any (fun r => r.reserved env e.val) then
          some (reject e.span "another adapter owns this syntax in a qualified body")
        else none
      let t ← Elaboration.checkBodyKeys fuel v hook.withoutKeys ns ⟨ps, a⟩ rhs key
      return ⟨t.term, .mk t.lowers⟩
  else reject rhs.span "inconsistent type parameter scope"

abbrev Spec := List String × Qualified

/-- Explicit annotations are checked at the declared type. Without a
specification the resolved body must have a principal plain scheme
and a minimal class prefix relative to this instance table. -/
def Admitted (w : World) (ctx : Context) (ns : Namespace) (rhs : Surface.Expr)
    (spec : Option Spec) (B : Backend w.frag) (q : Qualified) (t : Body (source w.frag) q.plain) : Prop :=
  let v := Link.view w (ctx.names w)
  match spec with
  | some (ps, req) => req = q ∧ TypedAt v ns ps rhs.val q.plain.body t
  | none =>
    Elaboration.Principal v ns rhs.val q.plain t ∧
    ∀ ps : List (Requirement q.plain.arity),
      (∃ body, Implements B ⟨q.plain, ps⟩ (Inference.forget t.erase) body) ↔
        Qualified.Valid ⟨q.plain, ps⟩ ∧ q.needs ⊆ ps

abbrev Inserts {F : Fragment} (B : Backend F) (q : Qualified) {a : Ty q.plain.arity}
    (t : Term (source F) Fin.elim0 a) (u : Term F q.ctx a) :=
  clearUses t ∧ Translates B.data B.instances (outer Fin.elim0 (q.domains Ty.param)) q.bindings t u

def Defines (w : World) (ctx : Context) (ns : Namespace) (rhs : Surface.Expr)
    (spec : Option Spec) (out : Backend.Declaration w.frag) : Prop :=
  let q := out.1
  ∃ (B : Backend w.frag) (t : Body (source w.frag) q.plain) (u : Term w.frag q.ctx q.plain.body),
    B.data = w.data ∧ Installed w ctx.factories B.instances ∧ q.Valid ∧
    Admitted w ctx ns rhs spec B q t ∧ Inserts B q t u ∧ abstractArgs (q.domains Ty.param) u = out.2

/-- Only a signed binding can supply an expected grouping. A signed,
ambiguous type without its original key cannot authorize a body. -/
def expectedKey (ns : Namespace) (k : Option Elaboration.Key) (s : Scheme) (span : Surface.Span) :
    Check (Option (Elaboration.Shape.Scheme s)) := do
  let some name := k | return none
  if TupleShape.clear s.body then return none
  let some key := ns.schemeKey name s | reject span "unknown tuple grouping for signed overload"
  return some key

/-- Reordering by whole requirements preserves minimality. Each entry
still identifies the complete class and its parameter index. -/
theorem Admitted.perm {w ctx ns rhs B q t} (ok : Admitted w ctx ns rhs none B q t)
    {xs : List (Requirement q.plain.arity)} (hp : xs.Perm q.needs) :
    Admitted w ctx ns rhs none B ⟨q.plain, xs⟩ t := by
  refine ⟨ok.1, fun ps => (ok.2 ps).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun h _ hx => h (hp.mem_iff.mp hx), fun h _ hx => h (hp.mem_iff.mpr hx)⟩

def definition (w : World) (ctx : Context) (ns : Namespace) (rhs : Surface.Expr)
    (spec : Option Spec) (fuel : Nat) (name : Option Elaboration.Key := none) :
    Check {out // Defines w ctx ns rhs spec out} := do
  let some ⟨rs, hr⟩ := load w ctx.factories | reject rhs.span "invalid class instance table"
  let B : Backend w.frag := ⟨w.data, rs, fuel⟩
  let v := Link.view w (ctx.names w)
  match hs : spec with
  | some (ps, q) =>
    if hv : q.Valid then do
      let key ← expectedKey ns name q.plain rhs.span
      let ⟨t, ht⟩ ← checkAt v ns ps rhs fuel q.plain.body key
      let ⟨hc⟩ ← requireClear rhs.span (clearUses t)
      match h : B.body q t with
      | none => reject rhs.span "unsatisfied class constraints or exhausted search"
      | some u =>
        let out : Backend.Declaration w.frag := ⟨q, abstractArgs (q.domains Ty.param) u⟩
        have hd : Defines w ctx ns rhs (some (ps, q)) out :=
          ⟨B, t, u, rfl, hr, hv, ⟨rfl, ht⟩, ⟨hc, B.translate_sound h⟩, rfl⟩
        return ⟨out, hs.symm ▸ hd⟩
    else reject rhs.span "invalid class prefix"
  | none =>
    let some ⟨e, he⟩ := Elaboration.resolveExpr v ns fuel [] rhs
      | reject rhs.span "unsupported or unresolved constrained definition"
    match hg : Inference.generalize e with
    | none => reject rhs.span "cannot infer qualified definition"
    | some ⟨sig, src⟩ => do
      if Elaboration.groupedGlobal e then
        let _ ← checkAt v ns (Elaboration.inferredNames sig.arity) rhs fuel sig.body
      let ⟨hc⟩ ← requireClear rhs.span (clearUses src)
      match hq : B.qualify sig src with
      | none => reject rhs.span "cannot infer qualified definition"
      | some out =>
        have h : B.infer e = some out := by unfold Backend.infer; erw [hg]; exact hq
        let t : Body (source w.frag) out.1.plain := (B.qualify_plain hq).symm ▸ src
        have cert : Admitted w ctx ns rhs none B out.1 t ∧ clearUses t := by
          have same := B.qualify_plain hq
          subst sig
          cases Inference.generalize_forget hg
          exact ⟨⟨⟨he, fun _ a => ⟨B.infer_plain_principal h a, B.infer_unambiguous h a⟩⟩,
            B.infer_minimal h⟩, hc⟩
        -- Rebuild every use by class and parameter at the new binding
        -- positions. Reordering the exported types alone is insufficient.
        if ordersCollections out.1.needs then
          let q := {out.1 with needs := orderedRequirements out.1.needs}
          if hv : q.Valid then
            match hu : B.body q t with
            | none => reject rhs.span "unsatisfied reordered collection constraints"
            | some u =>
              let sorted : Backend.Declaration w.frag := ⟨q, abstractArgs (q.domains Ty.param) u⟩
              have hd : Defines w ctx ns rhs none sorted :=
                ⟨B, t, u, rfl, hr, hv, cert.1.perm (orderedRequirements_perm _),
                  ⟨cert.2, B.translate_sound hu⟩, rfl⟩
              return ⟨sorted, hs.symm ▸ hd⟩
          else reject rhs.span "invalid reordered collection prefix"
        have hd : Defines w ctx ns rhs none out := by
          have same := B.qualify_plain hq
          subst sig
          obtain ⟨hv, u, ⟨t, rfl, hu⟩, eq⟩ := B.infer_sound h
          cases B.infer_unambiguous h _ t src rfl (Inference.generalize_forget hg)
          exact ⟨B, src, u, rfl, hr, hv, cert.1, ⟨hc, hu⟩, eq⟩
        return ⟨out, hs.symm ▸ hd⟩

/-- Each field is checked at its own specialized type, including all
source annotations, before abstracting the prerequisite dictionaries. -/
def FieldOf (w : World) (ctx : Context) (ns : Namespace) (v : Source.ParsedInstance)
    (B : Backend w.frag) (i : v.profile.cls.Field)
    (u : Term w.frag v.profile.spec.ctx (v.profile.cls.field v.profile.spec.plain.body i)) : Prop :=
  ∃ t, TypedAt (ctx.fieldView w v.profile.cls i) (ctx.fieldScope ns v.profile.cls i) v.params (v.bodies i).val _ t ∧ Inserts B v.profile.spec t u

def Constructs (w : World) (ctx : Context) (ns : Namespace) (v : Source.ParsedInstance)
    (out : Body w.frag v.profile.builder.lower) : Prop :=
  ∃ (B : Backend w.frag) (xs : ∀ i, Term w.frag v.profile.spec.ctx (v.profile.cls.field v.profile.spec.plain.body i)),
    B.data = w.data ∧ Installed w ctx.factories B.instances ∧ (∀ i, FieldOf w ctx ns v B i (xs i)) ∧
    abstractArgs (v.profile.spec.domains Ty.param) (Dictionary.pack B.data xs) = out

/-- Specialize the original method at the source instance head. In
particular, a pair ending in the class parameter stays a pair even
when the parameter is itself instantiated at a tuple. -/
def fieldKey (ns : Namespace) (p : Profile) (i : p.cls.Field) :
    Option (TupleShape.Key (p.cls.field p.spec.plain.body i)) := do
  guard (!TupleShape.clear (p.cls.field p.spec.plain.body i))
  let s := (p.cls.signature i).plain
  let k ← ns.schemeKey (methodKey p.cls i) s <|> Elaboration.Shape.recover s.body
  if h : TupleShape.Ordinary p.spec.plain.body then
    return k.subst fun _ => ⟨_, Grouping.index_carrier p h⟩
  else none

def factory (w : World) (ctx : Context) (ns : Namespace) (v : Source.ParsedInstance)
    (span : Surface.Span) (fuel : Nat) : Check {out // Constructs w ctx ns v out} := do
  let some ⟨rs, hr⟩ := load w ctx.factories | reject span "invalid class instance table"
  let B : Backend w.frag := ⟨w.data, rs, fuel⟩
  let field := fun i => show Option {u // FieldOf w ctx ns v B i u} from do
    let ty := v.profile.cls.field v.profile.spec.plain.body i
    let view := ctx.fieldView w v.profile.cls i
    let scope := ctx.fieldScope ns v.profile.cls i
    let ⟨t, ht⟩ ← (checkAt view scope v.params (v.bodies i) fuel ty (fieldKey ns v.profile i)).toOption
    let ⟨hc⟩ ← (requireClear span (clearUses t)).toOption
    match h : B.body v.profile.spec t with
    | none => none
    | some u => return ⟨u, t, ht, hc, B.translate_sound h⟩
  let some fields := collect field | reject span "cannot check instance methods under the declared prerequisites"
  let xs := fun i => (fields i).val
  return ⟨_, B, xs, rfl, hr, fun i => (fields i).property, rfl⟩

end Silmaril.Logic.Lem.Classes.Adapter
