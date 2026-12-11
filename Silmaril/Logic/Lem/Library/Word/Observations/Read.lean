module

public import Silmaril.Logic.Lem.Library.Word.Observations.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Observations.Values

/-! # Recover computational equality dictionaries and the signed digit function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Observations
open Core CrossTarget Elaboration
open Numbers.Emitted (Closed)

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

theorem quote_eq {a} (x : val d a) :
    @Term.value _ (D d) _ _ (realize (D d)) (quote d x) Fin.elim0 = x :=
  Proofs.quote_eq d x

theorem full_eq {a} (u : Closed (world d).frag a) : eval d (full d u) = eval d u :=
  Proofs.full_eq d u

def compute {a} (read : Reader d) (u : Closed (world d).frag a) : {x : val d a // x = eval d u} :=
  letI := D d
  have h : Directives.Inline.Represents (templates d read) (M d) (realize (D d)) := by
    intro δ r
    cases Subsingleton.elim δ Fin.elim0
    exact (quote_eq d _).trans (read r).property
  ⟨(Directives.Inline.expand (templates d read) u).value (realize (D d)) Fin.elim0,
    Directives.Inline.eval_expand _ _ h _ _⟩

theorem saved_eq {w : World} {D} (e : w.types = D) :
    @Directives.Inline.Rules.Agrees _ D (Recursion.Ranked.savedRules w) (w.runtimeAt e) := by
  cases e; exact Recursion.Ranked.saved_agrees w

/-- Compute each reachable ground instance once. Unfolding a saved
body uses the equation for that symbol at the complete substitution. -/
def visit (atomic : (r : Ref (world d).frag 0) → Option (Reading d r))
    (entries : List (Entry d)) (depth : Nat) (r : Ref (world d).frag 0) : List (Entry d) := Id.run do
  let k+1 := depth | return entries
  if (entries.findSome? (fun x => get? d x r)).isSome then return entries
  if let some x := atomic r then return ⟨r,x⟩ :: entries
  let rules := Recursion.Ranked.savedRules (world d)
  unless (rules r.scheme r.sym).isSome do return entries
  let body := rules.templates r
  let es := (ToHOL.refs body).foldl (fun xs s => visit atomic xs k s) entries
  let x := compute d (get d es) body
  letI := D d
  have eq := Directives.Inline.represents_rules (M d) rules (saved_eq (carriers d)) Fin.elim0 r
  return ⟨r, x.val, x.property.trans eq⟩ :: es

def codeEq {α β : Type} (c : α ≃ β) [DecidableEq β] : DecidableEq α :=
  fun x y => decidable_of_iff (c x = c y) c.injective.eq_iff

def dec? (sh : Representation.Shapes (D d)) (a : Ty 0) : Option (DecidableEq (val d a)) := do
  if h : a = .bool then return h.symm ▸ inferInstanceAs (DecidableEq Bool)
  if h : a = .nat then return h.symm ▸ inferInstanceAs (DecidableEq Nat)
  if h : a = Scalar.natural then return h.symm ▸ inferInstanceAs (DecidableEq Nat)
  if h : a = Scalar.int then return h.symm ▸ inferInstanceAs (DecidableEq Int)
  if h : a = Scalar.integer then return h.symm ▸ inferInstanceAs (DecidableEq Int)
  if h : a = Numbers.FixedTypes.int32 then return h.symm ▸ inferInstanceAs (DecidableEq (BitVec 32))
  if h : a = Numbers.FixedTypes.int64 then return h.symm ▸ inferInstanceAs (DecidableEq (BitVec 64))
  if h : a = Representation.bitSequence then return h.symm ▸ codeEq sh.iso.symm
  if h : a = .prod .bool (.list .bool) then return h.symm ▸ inferInstanceAs (DecidableEq (Bool × List Bool))
  if h : a = Structural.Maybe.ty Representation.bitSequence then
    let δ : TyEnv 1 := fun _ => @Ty.denote _ (D d) Fin.elim0 Representation.bitSequence
    let aEq : DecidableEq (δ 0).carrier := codeEq sh.iso.symm
    let me : DecidableEq (val d (Structural.Maybe.ty Representation.bitSequence)) :=
      letI := aEq
      codeEq (Structural.Maybe.view sh.maybeLaw δ)
    return h.symm ▸ me
  if h : a = .list .bool then return h.symm ▸ inferInstanceAs (DecidableEq (List Bool))
  let .named ⟨_,_,1,_⟩ _ σ := a | none
  let i := σ 0
  if h : a = mword i then
    let ⟨w,ok⟩ ← width? d i
    have e : val d a = BitVec w := by rw [h, val, mword_carrier, ok]
    return cast (congrArg DecidableEq e.symm) (inferInstanceAs (DecidableEq (BitVec w)))
  else none

theorem tr {w : World} {E} (e : w.types = E) {s} (c : w.frag.Const s) (δ) :
    HEq (w.runtime s c δ) (w.runtimeAt e s c δ) := by cases e; rfl

def eqAt? (sh : Representation.Shapes (D d))
    (op : Numbers.Emitted.Source.Structural (world d)) (σ : Fin 1 → Ty 0) :
    Option (Reading d ⟨Basic.Op.structural.scheme,op.val,σ⟩) := do
  let dec ← dec? d sh (σ 0)
  letI := dec
  let cmp := fun (x y : val d (σ 0)) => decide (x = y)
  let δ : TyEnv 1 := fun j => @Ty.denote _ (D d) Fin.elim0 (σ j)
  letI := D d
  have he : cmp = (world d).runtime Basic.Op.structural.scheme op.val δ := by
    funext x y
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
      (ToIsabelle.Basic.atSymbol op.property.1 op.property.2 δ x y).symm)
  return recover cmp ((heq_of_eq he).trans ((tr (carriers d) op.val δ).trans (cast_heq _ _).symm))

def equality? (sh : Representation.Shapes (D d))
    (op : Numbers.Emitted.Source.Structural (world d)) (r : Ref (world d).frag 0) :
    Option (Reading d r) := do
  if e : r.scheme.arity = 1 then
    let σ := fun j => r.args (Fin.cast e.symm j)
    let x : Ref (world d).frag 0 := ⟨Basic.Op.structural.scheme,op.val,σ⟩
    let ⟨ok⟩ ← Directives.Linker.sameRef (world d).symbolEq x r
    let v ← eqAt? d sh op σ
    return ok ▸ v
  else none

open HOL4.FromLem.Basic.Lowering
open Standard.VerifiedTargets
def dictionary (a : Ty 0) := Classes.Dictionary.type (fun _ : Fin 2 => Basic.cmpTy a)

def comparators (op : Numbers.Emitted.Source.Structural (world d)) (a : Ty 0) :
    Closed (world d).frag (dictionary a) :=
  Classes.Dictionary.pack (world d).data (fun i : Fin 2 => Comparator.method a (world d) op.val (i == 1))

def alternative? (r : Ref (world d).frag 0) {a : Ty 0} (u : Closed (world d).frag a)
    (rd : Reader d) : Option (Reading d r) := do
  if h : a = r.type then
    let v : Closed (world d).frag r.type := h ▸ u
    let ⟨eq⟩ ← Directives.Linker.compareBodiesWith (s := ⟨0,r.type⟩) (world d).symbolEq
      (full d v) (full d (Term.global r))
    have he := congrFun (eq (D d) (M d)) Fin.elim0
    let x := compute d rd v
    return ⟨x.val,x.property.trans ((full_eq d v).symm.trans (he.trans (full_eq d (.global r))))⟩
  else none

def dictionary? (sh : Representation.Shapes (D d))
    (op : Numbers.Emitted.Source.Structural (world d)) (r : Ref (world d).frag 0) :
    Option (Reading d r) := do
  let .prod (.arr a _) (.prod _ .bool) := r.type | none
  let s ← eqAt? d sh op (fun _ => a)
  let v ← alternative? d r (comparators d op a) (get d [⟨_,s⟩])
  return v

/-- Some saved methods erase one or two dictionaries. Check the
whole function against structural equality with the same unused binders. -/
def dispatcher? (sh : Representation.Shapes (D d)) (op : Numbers.Emitted.Source.Structural (world d))
    (r : Ref (world d).frag 0) : Option (Reading d r) := do
  if let .arr u (.arr v (.arr a (.arr _ .bool))) := r.type then
    guard (u matches .prod ..)
    guard (v matches .prod ..)
    let s ← eqAt? d sh op (fun _ => a)
    let k := Comparator.method a (world d) op.val false
    let z : Closed (world d).frag (u.arr (v.arr (Basic.cmpTy a))) :=
      .lam (.lam (Indreln.Binders.rename (fun i => i.elim0) k))
    let x ← alternative? d r z (get d [⟨_,s⟩])
    return x
  let .arr dom (.arr a (.arr _ .bool)) := r.type | none
  guard (dom matches .prod ..)
  let s ← eqAt? d sh op (fun _ => a)
  let k := Comparator.method a (world d) op.val false
  let z : Closed (world d).frag (dom.arr (Basic.cmpTy a)) :=
    .lam (Indreln.Binders.rename (fun i => i.elim0) k)
  alternative? d r z (get d [⟨_,s⟩])

open Agreement.Selected.Digits

theorem solves {w : World} {D} (e : w.types = D) {c} (u : Solution w c) :
    @Solves D _ (w.runtimeAt e) u.step c := by cases e; exact u.law

/-- Start iteration at the installed solution. Every iterate is the
same function. For Word's quotient by two, one step per digit leaves
only the zero branch to execute in the original implementation. -/
def digits (es : List (Entry d)) {c} (q : Solution (world d) c) : Entry d :=
  letI := D d
  let s := compute d (get d es) q.step
  let x := M d scheme c Fin.elim0
  let r : Ref (world d).frag 0 := ⟨scheme,c,Ty.param⟩
  have fix : x = s.val x := by rw [s.property]; exact (solves (carriers d) q x).mpr rfl
  have eq : HEq (r.eval (M d) Fin.elim0) x := cast_heq _ _
  let f : List Bool → Nat → List Bool := fun a n => (s.val^[n.log2+1]) x a n
  have same : f = x := funext fun a => funext fun n =>
    congrFun (congrFun (Function.iterate_fixed fix.symm (n.log2+1)) a) n
  ⟨r, recover f ((heq_of_eq same).trans eq.symm)⟩

/-- Require both nominal schemas, structural equality and the original digit recurrence. -/
def prepare? : Option ((r : Ref (world d).frag 0) → Option (Reading d r)) := do
  let sh ← Representation.discover? d.prepared.groups
  let sh : Representation.Shapes (D d) := cast (congrArg Representation.Shapes d.prepared.machine.eq_types.symm) sh.toShapes
  let eq ← ToIsabelle.Basic.structural? d
  let atom := fun r => equality? d sh eq r <|> dictionary? d sh eq r <|> dispatcher? d sh eq r
  let ⟨_,u,_⟩ ← digits? d
  let deps := (ToHOL.refs u.step).foldl (fun es r => visit d atom es 24 r) []
  let recu := digits d deps u
  return fun r => atom r <|> get? d recu r

end Silmaril.Logic.Lem.Library.Word.Observations
