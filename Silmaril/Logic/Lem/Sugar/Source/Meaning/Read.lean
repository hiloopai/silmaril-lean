module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
import all Silmaril.Logic.Lem.Sugar.Source.Check

/-! # Recover source operations and child terms from an exact macro expansion -/

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression
open Elaboration (World Premise)

variable {ps : List String} {l : Locals ps.length} {a b : Ty ps.length}
  {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F}

universe u v

/-- Accumulate children in order. Finite injections let a domain and a
body contribute differently scoped children to a single proposal. -/
private structure Part (F : Fragment) (P : {n : Nat} → (Fin n → Site ps) → Type u) where
  count : Nat
  cs : Fin count → Premise F ps
  build : ∀ {n} {qs : Fin n → Site ps}, (∀ i, {j // qs j = site (cs i)}) → P qs

private def zero {P : {n : Nat} → (Fin n → Site ps) → Type u} (v : ∀ {n} {qs : Fin n → Site ps}, P qs) :
    Part F P := ⟨0, Fin.elim0, fun _ => v⟩

private def one (e : Surface.Expr) (t : Term F l.ctx a) : Part F (fun qs => Use qs l e a) :=
  let q := input l e a
  let code := (Pattern.Linker.scope l).property.outward t
  ⟨1, fun _ => ⟨q.locals, q.ctx, q.node, q.type, code⟩, fun f => ⟨(f 0).val, (f 0).property⟩⟩

private def Part.map {P : {n : Nat} → (Fin n → Site ps) → Type u}
    {Q : {n : Nat} → (Fin n → Site ps) → Type v} (x : Part F P)
    (f : ∀ {n} {qs : Fin n → Site ps}, P qs → Q qs) : Part F Q :=
  ⟨x.count, x.cs, fun i => f (x.build i)⟩

private def Part.join {P Q B : {n : Nat} → (Fin n → Site ps) → Type} (x : Part F P) (y : Part F Q)
    (f : ∀ {n} {qs : Fin n → Site ps}, P qs → Q qs → B qs) : Part F B :=
  ⟨x.count + y.count, Fin.append x.cs y.cs, fun pick =>
    f (x.build fun i => let j := pick (i.castAdd y.count)
                        ⟨j.val, j.property.trans (congrArg site (Fin.append_left ..))⟩)
      (y.build fun i => let j := pick (i.natAdd x.count)
                        ⟨j.val, j.property.trans (congrArg site (Fin.append_right ..))⟩)⟩

private def items? (l : Locals ps.length) (a : Ty ps.length) :
    (es : List Surface.Expr) → Term F l.ctx (.list a) → Option (Part F (fun qs => Items qs l a es))
  | [], _ => some (zero .nil)
  | e :: es, t => do
    let y ← Read.argument? (.list a) t
    let x ← Read.argument? a y.fn
    let rest ← items? l a es y.arg
    return (one e x.arg).join rest .cons

private def every? (a : Ty ps.length) (t : Term F l.ctx (.arr (setTy a) .bool)) :=
  (Read.argument? (.arr (setTy a) .bool) t).map (·.arg)

private def listOfSet? (a : Ty ps.length) (t : Term F l.ctx (setTy a)) : Option (Term F l.ctx (.list a)) := do
  let k ← Read.argument? (.arr a (setTy a)) t
  let q ← Read.argument? (.arr (setTy a) .bool) k.fn
  let all ← every? a q.arg
  return (← Read.argument? (.list a) all).arg

variable (R : Config M ps.length)

private def unbox? (a : Ty ps.length) :
    (k : Sets.Representation M) → Term F l.ctx (k.type a) → Option (Term F l.ctx (setTy a))
  | .predicate, t => some t
  | .nominal _, t => (Read.argument? (setTy a) t).map (·.arg)

private def packed? (a : Ty ps.length) :
    (k : Sets.Representation M) → Term F l.ctx (setTy a) → Option (Term F l.ctx (k.type a))
  | .predicate, t => some t
  | .nominal _, t => (Read.argument? (Sets.ty a) t).map (·.arg)

private def display? (a : Ty ps.length) : (e : Surface.Expr) → Option {es // SetDisplay R a es e}
  | ⟨_, .set es⟩ => some ⟨es, .literal⟩
  | ⟨_, .paren e⟩ => (display? a e).map fun x => ⟨x.val, .paren x.property⟩
  | ⟨_, .block e⟩ => (display? a e).map fun x => ⟨x.val, .block x.property⟩
  | ⟨_, .typed e ty⟩ => if h : R.patterns.annotation? ty = some (R.sets.type a) then
      (display? a e).map fun x => ⟨x.val, .typed h x.property⟩ else none
  | _ => none
termination_by e => sizeOf e

private def pattern? (l : Locals ps.length) (s : Surface.Pattern) (a : Ty ps.length) :
    Option {p : Pat M a // Resolved R l s p} :=
  match h : R.patterns.resolve l s a with
  | .ok ⟨p, lin⟩ => some ⟨p, lin, h⟩
  | .error _ => none

private def range? (l : Locals ps.length) (a : Ty ps.length) (t : Term F l.ctx (.arr (setTy a) .bool)) :
    (s : Binder) → Option (Σ p : Pat M a, Part F (fun qs => Restriction qs R l s p))
  | .name x => do
    let Q ← (logicAt R x.span a).toOption
    return ⟨.bind x.val, zero (.name Q)⟩
  | .list s e => do
    let ⟨p, h⟩ ← pattern? R l s a
    let xs ← Read.argument? (.list a) t
    return ⟨p, (one e xs.arg).map fun v => .list v h⟩
  | .set s e => do
    let ⟨p, h⟩ ← pattern? R l s a
    if let some xs := Read.argument? (.list a) t then
      let ⟨es, hd⟩ ← display? R a e
      let vs ← items? l a es xs.arg
      return ⟨p, vs.map fun v => .finite hd v h⟩
    let Q ← (logicAt R s.span a).toOption
    let x ← Read.argument? (setTy a) t
    let y ← packed? a R.sets x.arg
    return ⟨p, (one e y).map fun v => .set Q v h⟩

/-- Undo Pat.close, including aliases and constructor, tuple and field views. -/
private def openBody? : {a b : Ty ps.length} → (p : Pat M a) → (l : Locals ps.length) →
    Term F l.ctx (p.arrows b) → Option (Term F (p.scope l).ctx b)
  | _, _, .wild, _, t => some t
  | a, b, .bind _, l, t => match (show Term F l.ctx (.arr a b) from t) with
    | .lam z => some z
    | _ => none
  | _, _, .via _ p, l, t => openBody? p l t
  | _, _, .both p q, l, t => do openBody? q (p.scope l) (← openBody? p l t)

private def body? (l : Locals ps.length) (p : Pat M a) (t : Term F l.ctx (.arr a b)) :
    Option (Term F (p.scope l).ctx b) := do
  openBody? p l (← Read.argument? (p.arrows b) t).arg

private def lastType? : {b : Ty ps.length} → Term F l.ctx b → Option (Ty ps.length)
  | _, .app (a := a) .. => some a
  | _, _ => none

private def guard? (t : Term F l.ctx b) : Option (Term F l.ctx .bool × Term F l.ctx b) := do
  let no ← Read.argument? b t
  let yes ← Read.argument? b no.fn
  return ((← Read.argument? .bool yes.fn).arg, yes.arg)

private def binders? (l : Locals ps.length) (seen : List String) :
    (bs : List Binder) → {b : Ty ps.length} → (q : Query b) → Term F l.ctx b →
    Option (Part F (fun qs => Binders qs R l seen bs q))
  | [], _, .quant _ e, t => some ((one e t).map .test)
  | [], _, .list b e g, t => do
    let (flag, yes) ← guard? t
    let y ← Read.argument? (.list b) yes
    let x ← Read.argument? b y.fn
    return (one e x.arg).join (one g flag) .list
  | [], _, .set b e g, t => do
    let Q ← (equalityAt R e.span b).toOption
    let (flag, yes) ← guard? t
    let y ← Read.argument? (.list b) (← listOfSet? b yes)
    let x ← Read.argument? b y.fn
    return (one e x.arg).join (one g flag) (.set Q)
  | s :: bs, _, .quant u e, t => do
    let .arr a _ ← lastType? t | none
    let cell ← Read.argument? (setTy a) t
    let all ← if u then some cell.fn else every? a cell.fn
    let ⟨p, dom⟩ ← range? R l a all s
    if fresh : (introduced p seen).Nodup then
      let tail ← binders? (p.scope l) (introduced p seen) bs (.quant u e) (← body? l p cell.arg)
      return dom.join tail fun d r => .quant d fresh r
    else none
  | .list s src :: bs, _, .list b e g, t => do
    let .list a ← lastType? t | none
    let input ← Read.argument? (.list a) t
    let nil ← Read.argument? (.list b) input.fn
    let step ← Read.argument? (.arr a (.arr (.list b) (.list b))) nil.fn
    let cell ← Read.argument? (.arr a (.list b)) step.arg
    let ⟨p, hp⟩ ← pattern? R l s a
    if fresh : (introduced p seen).Nodup then
      let tail ← binders? (p.scope l) (introduced p seen) bs (.list b e g) (← body? l p cell.arg)
      return (one src input.arg).join tail fun x r => .collect x hp fresh r
    else none
  | _ :: _, _, .list .., _ => none
  | s :: bs, _, .set b e g, t => do
    let .arr a _ ← lastType? t | none
    let cell ← Read.argument? (.arr a (setTy b)) t
    let q ← Read.argument? (.arr (setTy a) .bool) cell.fn
    let ⟨p, dom⟩ ← range? R l a (← every? a q.arg) s
    if fresh : (introduced p seen).Nodup then
      let tail ← binders? (p.scope l) (introduced p seen) bs (.set b e g) (← body? l p cell.arg)
      return dom.join tail fun d r => .image d fresh r
    else none

private def actions? (m : MonadInfo F) (b : Ty ps.length) (result : Surface.Expr) (l : Locals ps.length) :
    (bs : List (Surface.Pattern × Surface.Expr)) → Term F l.ctx (applyT m.t b) →
    Option (Part F (fun qs => Actions qs R m b result l bs))
  | [], t => some ((one result t).map .done)
  | (s, e) :: bs, t => do
    let .arr a _ ← lastType? t | none
    let cell ← Read.argument? (.arr a (applyT m.t b)) t
    let act ← Read.argument? (applyT m.t a) cell.fn
    let ⟨p, hp⟩ ← pattern? R l s a
    let tail ← actions? m b result (p.scope l) bs (← body? l p cell.arg)
    if total : p.irrefutable = true then
      return (one e act.arg).join tail fun x r => .bind x hp total r
    else match h : R.arbitrary? with
      | some c => return (one e act.arg).join tail fun x r => .bindCase c x hp h r
      | none => none

private def form? (l : Locals ps.length) :
    (e : Surface.ExprNode) → (b : Ty ps.length) → Term F l.ctx b →
    Option (Part F (fun qs => Form qs R l e b))
  | .list es, .list a, t => (items? l a es t).map fun xs => xs.map .list
  | .set es, b, t => do
    let some a := R.sets.element? b | none
    if h : R.sets.type a = b then
      match (dependent := true) es with
      | [] => return zero (h ▸ .empty)
      | x :: xs =>
        let some Q := (equalityAt R x.span a).toOption | none
        let some z := unbox? a R.sets (h.symm ▸ t) | none
        let some ys := listOfSet? a z | none
        let some items := items? l a (x :: xs) ys | none
        return items.map fun vs => h ▸ .set Q vs
    else none
  | .quant u (s :: bs) e, .bool, t =>
    (binders? R l [] (s :: bs) (.quant u e) t).map fun vs => vs.map (.quant (by simp))
  | .comprehension true e (s :: bs) g, .list a, t =>
    (binders? R l [] (s :: bs) (.list a e g) t).map fun vs => vs.map (.collect (by simp))
  | .comprehension false e bs g, b, t => do
    let some a := R.sets.element? b | none
    if h : R.sets.type a = b then
      let xs := setBinders R.ns (l.map Prod.fst) e bs
      let some z := unbox? a R.sets (h.symm ▸ t) | none
      let some vs := binders? R l [] xs (.set a e g) z | none
      return vs.map fun v => h ▸ .image v
    else none
  | .doBlock path bs result, a, t =>
    match h : R.monad? path with
    | none => none
    | some m => do
      let some ⟨b, eq⟩ := (payload m result.span a none).toOption | none
      let some vs := actions? R m b result l bs (eq.symm ▸ t) | none
      return vs.map fun v => eq ▸ .action h v
  | _, _, _ => none

/-- Term shape suggests the holes. Equality checks the entire original
input, including the administrative wrappers, pattern tests, miss arms,
projection order and all global substitutions. No operation is evaluated. -/
def propose (w : World) {N : Model w.frag} (cfg : Config N ps.length) :
    Read.Proposer w (code cfg) (ready cfg) := fun q t => do
  let l := Adapter.locals q.locals q.ctx
  let x := cast (congrArg (fun c : Adapter.Context _ => Term w.frag c.2 q.type)
    (Adapter.locals_context q.locals q.ctx).symm) t
  let some v := form? cfg l q.node q.type x | none
  let sites := fun i => site (v.cs i)
  let tag : forms cfg q sites := v.build fun i => ⟨i, rfl⟩
  let cs : Terms w.frag sites := fun i => (v.cs i).term
  let some ⟨eq⟩ := Read.same? w (code cfg tag cs) t | none
  return ⟨v.count, sites, tag, cs, eq, trivial⟩

end Silmaril.Logic.Lem.Sugar.Source.Meaning
