module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Source

/-! # Checking the original patterns and the promised schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core Elaboration
open Source (Binding)
variable {s : Scope} {bs : List Binding} {ps : List String}

def column? (b : Binding) : Option Nat := do
  let .function _ args := b.head | none
  args.findIdx? fun q => (emptyPattern? q.val).isSome

def head? (s : Scope) (xs : List String) (b : Binding) (col : Nat) : Option (Head s xs b col) :=
  match e : b.head with
  | .function x args =>
    let pre := args.take col
    match d : args.drop col with
    | pat :: post =>
      let others := pre ++ post
      let ls := others.filterMap binder ++ xs
      if h : pre.length = col ∧ (∀ q ∈ others, (simple q).isSome) ∧
          ls.Nodup ∧ ∀ k ∈ ls, s.visible.constructorAt [k] = none then
        have same : args = pre ++ pat :: post := by rw [← d]; exact (List.take_append_drop col args).symm
        some ⟨pre, pat, post, ⟨x, by rw [e, same]⟩, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      else none
    | [] => none
  | _ => none

def pair? (s : Scope) (fuel : Nat) (bs : List Binding) (i : Fin (names bs).length)
    (ps : List String) (a : Ty ps.length) (col : Nat) : Option (Pair s bs i ps a col) :=
  let rows := clauses bs ((names bs).get i)
  let attempt := fun (z c : Binding) (order : rows = [z,c] ∨ rows = [c,z]) => do
    let u ← head? s (names bs) z col
    let v ← head? s (names bs) c col
    let ⟨.nil, hz⟩ ← (Source.pattern (ps := ps) s.visible fuel u.pat (.list a)).toOption | none
    let ⟨.cons x xs, hc⟩ ← (Source.pattern (ps := ps) s.visible fuel v.pat (.list a)).toOption | none
    let extra := xs :: x :: names bs
    let ls := (v.pre ++ v.post).filterMap binder ++ extra
    if ok : u.post.length = v.post.length ∧ ls.Nodup ∧ ∀ k ∈ ls, s.visible.constructorAt [k] = none then
      let more : Head s extra c col := ⟨v.pre, v.pat, v.post, v.original, v.index, v.simple, ok.2.1, ok.2.2⟩
      return (⟨z, c, x, xs, u, more, hz, hc, ok.1, order⟩ : Pair s bs i ps a col)
    else none
  match h : rows with
  | [x,y] => attempt x y (.inl h) <|> attempt y x (.inr h)
  | _ => none

structure Member (s : Scope) (x : String) (ps : List String) where
  dom : Ty ps.length
  cod : Ty ps.length
  spec : Specification s x ⟨ps, .arr dom cod⟩

abbrev Proposals := List (String × Elaboration.Signature)

def member? (s : Scope) (x : String) (ps : List String) (hints : Proposals) : Option (Member s x ps) := do
  let some ⟨qs, .arr a b⟩ := s.pending.lookup x <|> hints.lookup x | none
  if e : qs = ps then
    let sig : Elaboration.Signature := ⟨qs, .arr a b⟩
    unless TupleShape.clear sig.result && !(s.defined.contains x || s.aliases.contains x) do none
    if old : s.pending.lookup x = some sig ∧ s.visible.values.lookup x = some (s.key x) then
      return e ▸ (⟨a, b, .signed old.1 old.2⟩ : Member s x qs)
    if fresh : s.pending.lookup x = none ∧ s.available x ∧ s.exports.values.lookup x = none ∧
        s.visible.values.lookup x = none ∧ s.visible.constructorAt [x] = none ∧ TupleShape.clear sig.result ∧ sig.UsesParams then
      have distinct : s.visible.values.lookup x ≠ some (s.key x) := by simp [fresh.2.2.2.1]
      let m : Member s x qs := ⟨a, b, .inferred fresh.1 fresh.2.1 ⟨fresh.2.2.1, distinct⟩ fresh.2.2.2.2.1 fresh.2.2.2.2.2.1⟩
      return e ▸ m
    none
  else none

def position? (x : String) (bs : List Binding) (t : Ty ps.length) : Option (Σ a, Focus a t) := do
  focus? t (← column? (← (clauses bs x).head?))

end Silmaril.Logic.Lem.Recursion.Spine.Mutual
