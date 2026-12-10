module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Elaborate
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Ordered.Constant

/-! # Recognizing and checking the original ordered clauses -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core
open Elaboration (Check Scope World reject)

def suffix? : (more : Rows) → Option {p : Option Surface.Expr × Surface.Expr // Suffix more p.1 p.2}
  | [(⟨_, .wild⟩, w)] => some ⟨(none, w), .any rfl⟩
  | [(⟨_, .tuple [⟨_, .list []⟩, ⟨_, .list []⟩]⟩, z), (⟨_, .wild⟩, w)] =>
    some ⟨(some z, w), .nil rfl rfl rfl rfl⟩
  | _ => none

def pairShape (w : World) (s : Scope) (src : Source.Binding) : Check (PairShape s src) := do
  let span := src.body.span
  match fn : src.head, eq : src.body.val with
  | .function f [l, r], .cases (some e) ((p, both) :: more) =>
    match scr : e.val, row : p.val with
    | .tuple [i, j], .tuple [q, k] =>
      if w.rules.any (fun rule => [e, i, j].any (fun u => rule.reserved s.visible u.val)) then
        reject span "reserved expression in recursive match"
      match hc : q.val, kc : k.val with
      | .cons x xs, .cons y ys =>
        let some ⟨(empty, other), rest⟩ := suffix? more | reject span "expected a final wildcard after paired lists"
        match ht : param xs with
        | some tl =>
          if ok : ident i = param l ∧ ident j = param r ∧ Binders s (Source.name src) [l, r, x, xs, y, ys] then
            return ⟨l, r, x, tl, y, ys, both, empty, other, ⟨f, fn⟩,
              ⟨e, i, j, p, q, k, xs, more, eq, scr, ok.1, ok.2.1, row, hc, kc, ht, ok.2.2, rest⟩⟩
          else reject span "expected the two parameters in order and distinct variable binders"
        | none => reject xs.span "expected a tail variable"
      | _, _ => reject p.span "expected two cons patterns"
    | _, _ => reject span "expected a pair of parameters and a pair of patterns"
  | _, _ => reject span "expected an exhaustive match on two list parameters"

variable {w : World} {s : Scope} {src : Source.Binding} {ps : List String} {a b r t : Ty ps.length}

structure Checked (w : World) (s : Scope) (src : Source.Binding) (ps : List String) (t : Ty ps.length) where
  elt : Ty ps.length
  code : Template w.frame s src ps elt t
  children : ∀ c ∈ code.premises, c.Lowered (w := w)

def checkPair (go : Elaboration.Recur w s.visible ps) (d : PairShape s src) (a b r : Ty ps.length) :
    Check (Checked w s src ps (binary a b r)) := do
  let fn := Source.name src
  let t := binary a b r
  let arm := fun e => (go [fn] (one t) (d.rhs e) (some t)).bind (Elaboration.requireType e.span t)
  let st := Ty.arr a (branch b t)
  let c ← Elaboration.requireType d.both.span st (← go [fn, d.tl] (rowCtx a t) d.step (some st))
  let u ← arm d.other
  match he : d.empty? with
  | none =>
    return ⟨a, .pair d u.term u.term c.term (fun _ => rfl), by
      simp [Template.premises, he]
      rintro _ (rfl | rfl) <;> first | exact c.lowers | exact u.lowers⟩
  | some e =>
    let z ← arm e
    return ⟨a, .pair d z.term u.term c.term (by simp [he]), by
      simp [Template.premises, he]
      rintro _ (rfl | rfl | rfl) <;> first | exact c.lowers | exact z.lowers | exact u.lowers⟩

def anonymous? : (i : Surface.Span) → (p : Surface.PatternNode) → (b : Bool) →
    Option (PLift (Anonymous ⟨i, p⟩ b))
  | _, .list [], false => some ⟨.nil⟩
  | _, .cons ⟨_, .wild⟩ ⟨_, .wild⟩, true => some ⟨.cons⟩
  | _, .paren ⟨j, q⟩, b => (anonymous? j q b).map fun h => ⟨.paren h.down⟩
  | _, _, _ => none
  termination_by structural _ p _ => p

def testsPair? (p : Surface.Pattern) (l r : Bool) : Option (PLift (TestsPair p l r)) := do
  match h : p.val with
  | .tuple [u, v] =>
    let ⟨hu⟩ ← anonymous? u.span u.val l
    let ⟨hv⟩ ← anonymous? v.span v.val r
    return ⟨u, v, h, hu, hv⟩
  | _ => none

def matrixShape (w : World) (s : Scope) (src : Source.Binding) (t : Ty ps.length) :
    Check (Σ a b, Σ l : Focus a t, Σ r : Focus b t, MatrixShape s src l.index r.index) := do
  let span := src.body.span
  match fn : src.head, tree : src.body.val with
  | .function f args, .cases (some e) [(p, nn), (q, nc), (k, cn), (m, cc)] =>
    let some ⟨hp⟩ := testsPair? p false false | reject p.span "expected two empty lists"
    let some ⟨hq⟩ := testsPair? q false true | reject q.span "expected empty and nonempty list tests"
    let some ⟨hk⟩ := testsPair? k true false | reject k.span "expected nonempty and empty list tests"
    match scr : e.val, row : m.val with
    | .tuple [i, j], .tuple [u, v] =>
      if w.rules.any (fun rule => [e, i, j].any (fun u => rule.reserved s.visible u.val)) then
        reject span "reserved expression in recursive match"
      match hi : ident i, hj : ident j, hu : u.val, hv : v.val with
      | some l, some r, .cons x xs, .cons y ys =>
        let find := fun z => focus? t ((args.map param).idxOf (some z))
        let some ⟨a, left⟩ := find l | reject span "expected a left list parameter"
        let some ⟨b, right⟩ := find r | reject span "expected a right list parameter"
        match ht : param xs with
        | some tl =>
          if ok : args[left.index]?.bind param = some l ∧ args[right.index]?.bind param = some r ∧
              left.index ≠ right.index ∧ Binders s (Source.name src) (args ++ [x, xs, y, ys]) then
            return ⟨a, b, left, right, args, x, tl, y, ys, nn, nc, cn, cc, ⟨f, fn⟩,
              ⟨e, i, j, l, r, p, q, k, m, tree, scr, hi, hj, ok.1, ok.2.1, ok.2.2.1,
                hp, hq, hk, u, v, xs, row, hu, hv, ht, ok.2.2.2⟩⟩
          else reject span "expected distinct list parameters and variable binders"
        | none => reject xs.span "expected a tail variable"
      | _, _, _, _ => reject m.span "expected two parameters and a final pair of cons patterns"
    | _, _ => reject span "expected a pair of parameters and a pair of patterns"
  | _, _ => reject span "expected all four list constructor pairs"

def checkMatrix (go : Elaboration.Recur w s.visible ps) (left : Focus a t) (right : Focus b t)
    (d : MatrixShape s src left.index right.index) : Check (Checked w s src ps t) := do
  let fn := Source.name src
  let arm := fun e => (bindParameters go d.args.length [fn] (one t) (d.rhs e) (some t)).bind
    (Elaboration.requireType e.span t)
  let nn ← arm d.nn
  let nc ← arm d.nc
  let cn ← arm d.cn
  let st := Ty.arr a (branch b t)
  let cc ← Elaboration.requireType d.cc.span st
    (← bindParameters go (3 + d.args.length) [fn, d.tl] (rowCtx a t) d.step (some st))
  return ⟨a, .matrix left right d nn.term nc.term cn.term cc.term, by
    simp [Template.premises]
    rintro _ (rfl | rfl | rfl | rfl) <;>
      first | exact nn.lowers | exact nc.lowers | exact cn.lowers | exact cc.lowers⟩

def nestedShape (w : World) (s : Scope) (src : Source.Binding) : Check (NestedShape s src) := do
  let span := src.body.span
  match fn : src.head, tree : src.body.val with
  | .function f [l], .cases (some e) [(p, single), (q, more), (z, empty)] =>
    if w.rules.any (fun rule => rule.reserved s.visible e.val) then
      reject span "reserved expression in recursive match"
    match hp : p.val, hq : q.val, hz : z.val with
    | .list [u], .cons i k, .list [] =>
      match hk : k.val with
      | .cons j ys =>
        match hx : param i, hy : param j, ht : param ys with
        | some x, some y, some tl =>
          if ok : ident e = param l ∧ Binders s (Source.name src) [l, u] ∧ Binders s (Source.name src) [l, i, j, ys] then
            return ⟨l, u, x, y, tl, single, more, empty,
              ⟨f, e, p, q, z, i, j, k, ys, fn, tree, ok.1, hp, hq, hk, hz, hx, hy, ht, ok.2⟩⟩
          else reject span "expected a list parameter and distinct variable binders"
        | _, _, _ => reject span "expected two variable heads and a tail"
      | _ => reject span "expected two cons patterns in the second row"
    | _, _, _ => reject span "expected singleton, two or more, then empty"
  | _, _ => reject span "expected an exhaustive three-row list match"

def checkNested (go : Elaboration.Recur w s.visible ps) (d : NestedShape s src) (a r : Ty ps.length) :
    Check (Checked w s src ps (unary a r)) := do
  let span := src.body.span
  let t := unary a r
  let fn := Source.name src
  let u ← Elaboration.requireType span (.arr a t) (← go [fn] (one t) d.short (some (.arr a t)))
  let c ← Elaboration.requireType span t (← go d.locals (longCtx a t) (d.rhs d.more) (some t))
  let z ← Elaboration.requireType span t (← go [fn] (one t) (d.rhs d.empty) (some t))
  let some op := scopedCons? w | reject span "cannot certify the saved List.(::) constructor"
  let v := replaceTail w.symbolEq (rebuilt op.sym a t) (.var 4) (Indreln.Binders.rename (insertTail a t) c.term)
  return ⟨a, .nested d z.term u.term ⟨op, c.term, v.val, v.property⟩, by
    simp [Template.premises]
    rintro _ (rfl | rfl | rfl) <;> first | exact u.lowers | exact c.lowers | exact z.lowers⟩

def firstList {n : Nat} : (t : Ty n) → Option (Σ a, Focus a t)
  | .arr (.list a) r => some ⟨a, .here r⟩
  | .arr b r => (firstList r).map fun ⟨a, p⟩ => ⟨a, .next b p⟩
  | _ => none

/-- Leave ordinary list matches to the head-pattern compiler. A
whole RHS will have to pass the recursion-free check on the base. -/
def handles (src : Source.Binding) : Bool :=
  match src.body.val with
  | .cases (some ⟨_, .tuple _⟩) _ => true
  | .cases (some _) ((⟨_, .list [_]⟩, _) :: _) => true
  | .cases .. => false
  | _ => true

def checkTemplate (src : Source.Binding) (go : Elaboration.Recur w s.visible ps) (t : Ty ps.length) :
    Check (Checked w s src ps t) := do
  match src.body.val with
  | .cases (some ⟨_, .tuple _⟩) [_, _, _, _] =>
    let ⟨_, _, l, r, d⟩ ← matrixShape w s src t
    checkMatrix go l r d
  | .cases (some ⟨_, .tuple _⟩) _ =>
    let d ← pairShape w s src
    match h : t with
    | .arr (.list a) (.arr (.list b) r) => h.symm ▸ checkPair go d a b r
    | _ => reject src.body.span "expected two list domains"
  | .cases .. =>
    let d ← nestedShape w s src
    match h : t with
    | .arr (.list a) r => h.symm ▸ checkNested go d a r
    | _ => reject src.body.span "expected a list domain"
  | _ =>
    let some ⟨a, pos⟩ := firstList t | reject src.body.span "expected a list domain"
    match h : Elaboration.bindingRhs src with
    | none => reject src.body.span "expected a recursive function binding"
    | some (fn, e) =>
      let u ← Elaboration.requireType e.span t (← go [Source.name src] (one t) e (some t))
      return ⟨a, .whole pos e ⟨fn, h⟩ u.term, fun _ hc => List.mem_singleton.mp hc ▸ u.lowers⟩

theorem constant_implements {F : Fragment} {n : Nat} {a t : Ty n} (p : Focus a t) (u : Term F (one t) t)
    (q : Compiled (constant p u)) (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) :
    (constant p u).Implements data lists q.base :=
  Proofs.constant_implements p u q data lists

/-- A whole right-hand side needs no fold. The derivation of the
base already excludes every reference to the fresh function. -/
def Template.body {v : Elaboration.Frame} :
    {a t : Ty ps.length} → (k : Template v s src ps a t) → Compiled k.arms →
      {u : Term v.frag Fin.elim0 t // k.arms.Implements v.data v.lists u}
  | _, _, .whole pos _ _ u, q => ⟨q.base, constant_implements pos u q _ _⟩
  | _, _, _, q => ⟨q.body v.data v.lists, q.implements _ _⟩

structure Certified (w : World) (s : Scope) (src : Source.Binding) where
  plan : Plan w.frame s src
  children : ∀ c ∈ plan.code.premises, c.Lowered (w := w)
  compiled : Compiled plan.code.arms

def lowerWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (src : Source.Binding) : Check (Certified w s src) := do
  let fn := Source.name src
  match spec : s.pending.lookup fn, fresh : w.lookup (s.key fn) with
  | some sig, none =>
    if vis : s.visible.values.lookup fn = some (s.key fn) then
      let x ← checkTemplate (s := s) src (go sig.params) sig.result
      let some q := compile x.code.arms | reject src.body.span "cannot prove a decrease at the same type instance"
      return ⟨⟨sig, spec, fresh, vis, x.elt, x.code⟩, x.children, q⟩
    else reject src.body.span "conflicting recursive name"
  | _, _ => reject src.body.span "expected a fresh recursive name with a pending signature"

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
