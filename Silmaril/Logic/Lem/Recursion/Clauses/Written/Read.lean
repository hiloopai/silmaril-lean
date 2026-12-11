module

public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Thms

/-! # Read back allocated slots, original expressions and saved definitions together -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written
open Core Elaboration Reconstruction
open Standard.Denotation.Whole (inputLaw)
open Source.Written.Inputs (definition?)
open Pattern.Source.Completion (Permit)
variable {w v : World} {t : Surface.Target} {s : Scope} (l : Lexicon w t)
    (go : Recur w s.visible []) (read : l.Reader s []) (e : Extension w v)

def mono? (v : World) (k : Elaboration.Key) : Option (Ty 0) :=
  match (v.lookup k).map Sigma.fst with
  | some ⟨0, a⟩ => some a
  | _ => none

def single? (b : Source.Binding) : Option (Single t e s b) := do
  let k := s.key (Source.name b)
  let some ⟨expr, origin⟩ := (rhs b).attach | none
  let some g := mono? v k | none
  if ok : Fresh w.frame s (Source.name b) ∧ TupleShape.clear g then
    let some ⟨u, _⟩ := (close? go [Source.name b] (one g) expr g).toOption | none
    let some fn := definition? (sc := ⟨0,g⟩) e k u | none
    let some full := read [Source.name b] (one g) expr.val (Spine.Ordered.weaken u) | none
    return ⟨l, expr, origin, g, ok.1, ok.2, u, full, fn⟩
  else none

def three? (bs : List Source.Binding) : Option {g : Three t e s // g.rows.bindings = bs} := do
  let some ⟨m, orig⟩ := rows? s bs | none
  let x := Source.name m.zero
  let y := Source.name m.other
  let some (.arr (.list a) b) := mono? v (s.key x) | none
  let some c := mono? v (s.key y) | none
  if ok : (Fresh w.frame s x ∧ Fresh w.frame s y) ∧ TupleShape.clear (fn a b) ∧ TupleShape.clear c then
    let some ⟨h, _⟩ := (checkRows go m a b c).toOption | none
    let some q := Spine.compile h.arms | none
    let some first := definition? (sc := ⟨0, fn a b⟩) e (s.key x) (q.body w.data w.lists) | none
    let some second := definition? (sc := ⟨0, c⟩) e (s.key y) h.peer | none
    let some z := read m.locals _ (annotate m.zero.annotation m.zero.body).val h.nil | none
    let some u := read m.locals ((one (fn a b)).push c) m.expr.val (Spine.Ordered.weaken h.peer) | none
    let some r := read (m.locals ++ [m.xs,m.x]) _ (annotate m.more.annotation m.more.body).val h.cons | none
    return ⟨⟨l, m, a, b, c, ok.1, ok.2, h, q, z, u, r, first, second⟩, orig⟩
  else none

theorem Three.found {bs ts pub loc} (g : Three t e s) (h : g.rows.bindings = bs)
    (ok : selected t ts ∧ pub = publication bs) (A : Development.InstallPolicy) :
    ∃ x : Whole.Installation (Contract t) e s (Source.Written.decl loc ts bs) pub,
      inputLaw A (meaning t) x := by
  rw [ok.2, ← h]
  exact ⟨g.installation ok.1, g.valid ok.1 A⟩

variable (p : Standard.Prepared t) {host : Elaboration.Rules} (inc : Component p.rules host p.types)
    (hooks : Hooks (some host) p.types)

def reader (grant : Permit p.patterns host) (fuel : Nat) (A : Development.InstallPolicy) :
    Whole.InstallReaderAt (inputLaw A (meaning t)) (some host) p.types :=
  fun {w s d pub} hr hd i =>
    let l : Lexicon w t := ⟨p, host, inc, hr, hd, d.span.start.file⟩
    let go := synthUsing w (hooks.runGroup w hr hd) s.visible [] fuel
    let read := l.read s [] hooks grant fuel
    match d, i with
    | ⟨loc, .value (.recursive ts [b])⟩, i =>
      if ok : selected t ts ∧ pub = publication [b] then
        (single? l go read i.extension b).map fun g =>
          ⟨by cases ok.2; exact ⟨g.installation (loc := loc) ok.1, g.valid ok.1 A⟩⟩
      else none
    | ⟨loc, .value (.recursive ts bs)⟩, i =>
      if ok : selected t ts ∧ pub = publication bs then
        (three? l go read i.extension bs).map fun ⟨g, h⟩ =>
          ⟨Three.found _ g h ok A⟩
      else none
    | _, _ => none

def bundle (grant : Permit p.patterns host := fun _ => none) (fuel := 256)
    (A : Development.InstallPolicy := Development.pinned) : Whole.Bundle (some host) p.types :=
  .ofInstall (reader p inc hooks grant fuel A)

end Silmaril.Logic.Lem.Recursion.Clauses.Written
