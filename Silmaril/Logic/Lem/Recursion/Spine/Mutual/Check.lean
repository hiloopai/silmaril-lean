module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Layout

/-! # Typecheck and certify a complete group at the original scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core Elaboration
open Recursion.Clauses.Written (Lexicon)
open HigherOrder.Mutual (ctx)
variable {w : World} {s : Scope} {t : Surface.Target} {ps : List String}
  {bs : List Source.Binding} {S : Recursion.Signature ps.length (names bs).length} {a : Ty ps.length}

structure Checked (l : Lexicon w t) (s : Scope) (p : Positions S a) (i : Fin (names bs).length) where
  pair : Pair s bs i ps a (p i).index
  z : Term w.frag Fin.elim0 (p i).rest
  c : Term w.frag (locals S a) (p i).rest
  nil : l.Result s ps (names bs) (ctx S) pair.empty.rhs.val (Ordered.weaken z)
  cons : l.Result s ps (pair.tl :: pair.hd :: names bs) (locals S a) pair.nonempty.rhs.val c
  smaller : (guard p).Stable c none

def checkPair (span : Surface.Span) (l : Lexicon w t) (go : Recur w s.visible ps)
    (read : l.Reader s ps) (fuel : Nat) (p : Positions S a) (i : Fin (names bs).length) :
    Check (Checked (bs := bs) l s p i) := do
  let some r := pair? s fuel bs i ps a (p i).index
    | reject span "expected disjoint nil and cons clauses with distinct, equally many parameters"
  let b := (p i).rest
  let z := r.empty.rhs
  let c := r.nonempty.rhs
  let ls := r.tl :: r.hd :: names bs
  ((go (names bs) (ctx S) z (some b)).bind (requireType z.span b)).bind fun u =>
    ((go ls (locals S a) c (some b)).bind (requireType c.span b)).bind fun v => do
      let some ⟨none, stable⟩ := (guard p).check v.term
        | reject c.span "recursive application must reach the matched tail"
      let some ⟨closed, _⟩ := Ranked.narrow (Γ := Fin.elim0) (fun i => i.elim0) u.term
        | reject z.span "an empty clause depends on the recursive group"
      let some nil := read (names bs) (ctx S) z.val (Ordered.weaken closed)
        | reject z.span "cannot read the original empty clause"
      let some cons := read ls (locals S a) c.val v.term | reject c.span "cannot read the original cons clause"
      return ⟨r, closed, _, nil, cons, stable⟩

/-- Lexical results include interpretation profiles in the next universe. -/
def gatherRows : {k : Nat} → {X : Fin k → Type 1} →
    ((i : Fin k) → Check (X i)) → Check ((i : Fin k) → X i)
  | 0, _, _ => .ok fun i => i.elim0
  | _ + 1, _, f => (f 0).bind fun a => (gatherRows fun i => f i.succ).map (Fin.cases a)

def check (span : Surface.Span) (l : Lexicon w t) (go : ∀ ps, Recur w s.visible ps)
    (read : ∀ ps, l.Reader s ps) (fuel : Nat) (bs : List Source.Binding) (hints : Proposals) :
    Check (Origin w s t bs) := do
  let xs := names bs
  let x := fun i => xs.get i
  if ok : multiple bs ∧ 0 < xs.length ∧ (∀ i, Source.index s xs (s.key (x i)) = some i) ∧
      (∀ i, w.lookup (s.key (x i)) = none ∧ w.familyAt (s.key (x i)) = none) then
    if xs.any (fun k => l.host.reserved s.visible (.ident ⟨⟨span, k⟩, []⟩)) then
      reject span "reserved recursive name"
    let first : Fin xs.length := ⟨0, ok.2.1⟩
    let some sig := s.pending.lookup (x first) <|> hints.lookup (x first)
      | reject span "expected a signed or inferred group of curried list functions"
    let ps := sig.params
    if plain : bs.any (Ordered.Qualified.hasSpec s) = false ∧ ps.Nodup then
      let members := gather fun i => match member? s (x i) ps hints with
        | some m => .ok m
        | none => reject span "conflicting or missing curried recursive scheme"
      members.bind fun members => do
        let S : Recursion.Signature ps.length xs.length := ⟨fun i => (members i).dom, fun i => (members i).cod⟩
        let pick := fun i => position? (ps := ps) (x i) bs (ctx S i)
        let some ⟨a, _⟩ := pick first | reject span "expected a list column"
        let positions := gather (fun i => (do
          let some ⟨b, f⟩ := pick i | reject span "expected a list column"
          if eq : b = a then return eq ▸ f
          else reject span "recursive list columns disagree on their element type" : Check (Focus a (ctx S i))))
        positions.bind fun p => do
          let rows ← gatherRows (checkPair (bs := bs) span l (go ps) (read ps) fuel p)
          return ⟨ok.1, plain.1, ps, plain.2, l, S, fun i => (members i).spec, ok.2.2.1, ok.2.2.2,
            a, p, fun i => (rows i).pair, ⟨fun i => (rows i).z, fun i => (rows i).c⟩,
            fun i => (rows i).nil, fun i => (rows i).cons, fun i => (rows i).smaller⟩
    else reject span "expected plain, distinct type parameters"
  else reject span "expected a fresh group of curried clauses"

end Silmaril.Logic.Lem.Recursion.Spine.Mutual
