module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Check

/-! # Check a four-row match with calls in either single-cons case -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
open Core
open Elaboration (Check Scope World reject)

def names? (p : Surface.Pattern) : Option {x : Option Names // p.val = column x} :=
  match p.val with
  | .list [] => some ⟨none, rfl⟩
  | .cons x xs => match h : param xs with
    | none => none
    | some tl => some ⟨some ⟨x, xs, tl, h⟩, rfl⟩
  | _ => none

def pair? (s : Scope) (fn : String) (args : List Surface.Pattern) (p : Surface.Pattern) :
    Option {z : Option Names × Option Names // Pair s fn args p z.1 z.2} :=
  match eq : p.val with
  | .tuple [x, y] => do
    let ⟨l, hl⟩ ← names? x
    let ⟨r, hr⟩ ← names? y
    if h : Binders s fn (args ++ l.toList.flatMap Names.binders ++ r.toList.flatMap Names.binders) then
      return ⟨(l, r), x, y, eq, hl, hr, h⟩
    else none
  | _ => none

def handles (src : Source.Binding) : Bool :=
  src.body.val matches .cases (some ⟨_, .tuple _⟩) [_, (⟨_, .tuple [⟨_, .cons ..⟩, ⟨_, .list []⟩]⟩, _), _, _]

def shape? {n} (w : World) (s : Scope) (src : Source.Binding) (t : Ty n) :
    Option (Σ a b, Σ l : Focus a t, Σ r : Focus b t, Shape s src l.index r.index) := do
  match fn : src.head, tree : src.body.val with
  | .function f args, .cases (some e) [(p, nn), (q, cn), (k, nc), (m, cc)] =>
    let row := pair? s (Source.name src) args
    let ⟨(none, none), hp⟩ ← row p | none
    let ⟨(some x, none), hq⟩ ← row q | none
    let ⟨(none, some y), hk⟩ ← row k | none
    let ⟨(some u, some v), hm⟩ ← row m | none
    match scr : e.val with
    | .tuple [i, j] =>
      guard (!w.rules.any (fun rule => [e, i, j].any (fun z => rule.reserved s.visible z.val)))
      match hi : ident i, hj : ident j with
      | some l, some r =>
        let find := fun z => focus? t ((args.map param).idxOf (some z))
        let ⟨a, left⟩ ← find l
        let ⟨b, right⟩ ← find r
        if ok : args[left.index]?.bind param = some l ∧ args[right.index]?.bind param = some r ∧
            left.index ≠ right.index then
          return ⟨a, b, left, right, args, x, y, u, v, nn, cn, nc, cc, ⟨f, fn⟩,
            ⟨e, i, j, l, r, p, q, k, m, tree, scr, hi, hj, ok.1, ok.2.1, ok.2.2, hp, hq, hk, hm⟩⟩
        else none
      | _, _ => none
    | _ => none
  | _, _ => none

def lower (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (src : Source.Binding) : Check (Certified w s src) := do
  let fn := Source.name src
  match fresh : w.lookup (s.key fn) with
  | some _ => reject src.body.span "expected a fresh recursive name"
  | none =>
    let ⟨sig, spec⟩ ← signature w s src
    let t := sig.result
    let some ⟨a, b, l, r, d⟩ := shape? w s src t | reject src.body.span "expected four disjoint list rows"
    let run := fun (ps : List Surface.Pattern) ls Γ (u : Surface.Expr) ty =>
      (bindParameters (go sig.params) (ps.length + d.args.length) ls Γ (d.rhs ps u) (some ty)).bind
        (Elaboration.requireType u.span ty)
    let nn ← run [] [fn] (one t) d.nn t
    let cn ← run [d.x.head] [fn, d.x.name] (rowCtx a t) d.cn (.arr a t)
    let nc ← run [d.y.head] [fn, d.y.name] (rowCtx b t) d.nc (.arr b t)
    let cc ← run [d.u.head, d.v.head, d.v.tail] [fn, d.u.name] (rowCtx a t) d.cc (.arr a (branch b t))
    let k : Rows w.frame s src sig.params a b t := ⟨l, r, d, nn.term, cn.term, nc.term, cc.term⟩
    let some q := check w.symbolEq w.lists l k.inner | reject d.nc.span "expected left nil and right-tail descent"
    let some ⟨step, none, h⟩ := project l (context w.frag a t) k.original.cons
      | reject src.body.span "expected left-tail descent in both nonempty left rows"
    let plan : Ordered.Plan w.frame s src := ⟨sig, fresh, a, .boundary k q, .plain spec⟩
    return ⟨plan, by
      simp [plan, Template.premises, k, Rows.premises]
      rintro _ (rfl | rfl | rfl | rfl) <;> first | exact nn.lowers | exact cn.lowers | exact nc.lowers | exact cc.lowers,
      ⟨q.fold.body w.data w.lists, step, rfl, h⟩⟩

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
