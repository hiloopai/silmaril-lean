module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms

/-! # Guarded structural recursion without moving a test under pattern binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
open Core Indreln.Binders
open Elaboration (Scope DeclPremise)
variable {F : Fragment} {n d m : Nat} {t : Ty n} {I : TypeModel} {δ : TyEnv n}

/-- Stop at the written arity even when the result itself is a function. -/
inductive Args : Nat → Ty n → Type where
  | done (r : Ty n) : Args 0 r
  | next (a : Ty n) {k : Nat} {b : Ty n} (p : Args k b) : Args (k+1) (.arr a b)

def args? : (k : Nat) → (t : Ty n) → Option (Args k t)
  | 0, t => some (.done t)
  | k+1, .arr a b => (args? k b).map (.next a)
  | _, _ => none

def Args.test : {m : Nat} → {t : Ty n} → Args m t → Ty n
  | _, _, .done _ => .bool
  | _, _, .next a p => .arr a p.test

def Args.choose : {m : Nat} → {t : Ty n} → (p : Args m t) → Val δ p.test → Val δ t → Val δ t → Val δ t
  | _, _, .done _, c, u, v => if (show Bool from c) then u else v
  | _, _, .next _ p, c, u, v => fun x => p.choose (c x) (u x) (v x)

def Args.select (D : Hom Data.fragment F) {d : Nat} {Γ : Ctx n d} :
    {m : Nat} → {t : Ty n} → (p : Args m t) →
    Term F Γ p.test → Term F Γ t → Term F Γ t → Term F Γ t
  | _, _, .done r, c, u, v => .app (.app (.app ((Data.cond r).map D) c) u) v
  | _, _, .next a p, c, u, v =>
    let arg := fun {b : Ty n} (f : Term F Γ (.arr a b)) =>
      Term.app (rename (Directives.Inline.shift Γ a) f) (.var 0)
    .lam (p.select D (arg c) (arg u) (arg v))

variable {v : Elaboration.Frame} {s : Scope} {src : Source.Binding} {ps : List String} {a r : Ty ps.length}

/-- The false branch uses the ordinary split and the same signature.
The other two expressions close over the original parameters *only*. -/
inductive Rows (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) :
    (ps : List String) → Ty ps.length → Ty ps.length → Type where
  | mk (c z e : Surface.Expr) (eq : src.body.val = .ite c z e)
      (o : Spine.Plan v s {src with body := e})
      (p : Args o.split.args.length o.sig.result)
      (test : Term v.frag Fin.elim0 p.test) (yes : Term v.frag Fin.elim0 o.sig.result) :
      Rows v s src o.sig.params o.elt o.sig.result

def Rows.premises : {ps : List String} → {a r : Ty ps.length} → Rows v s src ps a r →
    List (DeclPremise v.frag)
  | _, _, _, .mk c z _ _ o p test yes =>
    let ctx := one o.sig.result
    let sh := Directives.Inline.shift Fin.elim0 o.sig.result
    [⟨s.visible, o.sig.params, [Source.name src], ctx, (Elaboration.curry o.split.args c).val, p.test, rename sh test⟩,
     ⟨s.visible, o.sig.params, [Source.name src], ctx, (o.split.rhs z).val, o.sig.result, rename sh yes⟩,
     o.nil, o.cons]

def Rows.arms : {ps : List String} → {a r : Ty ps.length} → Rows v s src ps a r → Arms v.frag a r
  | _, _, _, .mk _ _ _ _ o p test yes =>
    let D := v.data.comp Hom.left
    let c := test.map Hom.left
    let z := yes.map Hom.left
    ⟨o.pos, p.select D c z o.arms.nil, p.select D (weaken c) (weaken z) o.arms.cons⟩

def Rows.Equations {I : TypeModel} : {ps : List String} → {a r : Ty ps.length} → Rows v s src ps a r →
    Model (v.frag.sum (decl r)) → Prop
  | _, _, _, .mk _ _ _ _ o p test yes, N =>
    let M := N.reduct Hom.left
    ∀ δ xs, o.pos.At xs (N _ (.inr .fresh) δ)
      (p.choose (test.value M δ) (yes.value M δ) (o.arms.value N δ xs))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded
