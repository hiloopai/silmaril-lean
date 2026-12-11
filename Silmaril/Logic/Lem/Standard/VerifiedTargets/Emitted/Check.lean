module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Check

/-! # Comparing a native readback with a selected Lem declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
variable {F : Fragment} {t : Surface.Target} {reg w fs} {b : Elaboration.Build t reg w fs} {A : Ty 0}

theorem ImportsTable.find_iff (I : ImportsTable F) (k : Elaboration.Key) (r : Ref F 0) :
    I.find k A = some r ↔ I.instances.filter (fun x => decide (I.name x = k ∧ x.type = A)) = [r] := by
  unfold find
  split <;> simp_all

theorem agrees_sound {v : Elaboration.World} (ids : v.Identities) {d : Nat}
    (x y : Core.Linked v.frag 0 d) (ok : agrees ids x y) : x = y :=
  Proofs.agrees_sound ids x y ok

/-- Unfold a readback for comparison only. Always leave the symbol
being defined opaque on this side of the comparison. -/
def Subject.compareRead (s : Subject b A) (retain : Selection) (expand : Bool)
    (u : Term b.world.frag Fin.elim0 A) : Term b.world.frag Fin.elim0 A :=
  if expand then unfoldTerm b.files.extension (fun k => retain k || !s.allows (· == k)) u else u

/-- The decoded term is retained so either backend can interpret it.
`forget` erases routing information only. -/
structure Checked (s : Subject b A) (retain : Selection) (I : ImportsTable F)
    (forget : Hom F b.world.frag) (xs : Fields) (expand := false) where
  term : Term F Fin.elim0 A
  allowed : s.allows retain
  decoded : s.decode I xs = some term
  compared : s.compareRead retain expand (term.map forget) = unfoldTerm b.files.extension retain s.term

/-- Direct comparison identifies the mapped readback itself. Keep this
rewrite available without unfolding any part of the checker. -/
theorem Checked.source {s : Subject b A} {retain I f xs} (c : Checked (F := F) s retain I f xs) :
    c.term.map f = unfoldTerm b.files.extension retain s.term :=
  c.compared

/-- A certificate cannot substitute a different term after reading. -/
theorem Checked.unique {s : Subject b A} {retain I f xs expand} (c : Checked (F := F) s retain I f xs expand)
    {u : Term F Fin.elim0 A} (h : s.decode I xs = some u) : c.term = u :=
  Option.some.inj (c.decoded.symm.trans h)

/-- Use the linker's positive identity test, including anonymous basis
symbols. It checks every type argument even for phantom parameters. -/
def validateSymbols (s : Subject b A) (retain : Selection) (I : ImportsTable F)
    (forget : Hom F b.world.frag) (xs : Fields) (expand := false) : Option (Checked s retain I forget xs expand) :=
  if allow : s.allows retain then
    match h : s.decode I xs with
    | none => none
    | some u => do
      guard (xs[1]? != some "def" || !(Lem.ToHOL.refs u).any (fun r => I.name r == (xs.drop 2).take 2))
      let ⟨same⟩ ← Directives.Linker.sameSyntaxWith b.world.symbolEq (s.compareRead retain expand (u.map forget)).erase
        (unfoldTerm b.files.extension retain s.term).erase
      return ⟨u, allow, h, Term.erase_injective same⟩
  else none

def validate (s : Subject b A) (retain : Selection) (I : ImportsTable F)
    (forget : Hom F b.world.frag) (ids : b.world.Identities) (xs : Fields) :
    Option (Checked s retain I forget xs) :=
  if allow : s.allows retain then
    match h : s.decode I xs with
    | none => none
    | some u =>
      if ok : agrees ids (u.map forget).erase (unfoldTerm b.files.extension retain s.term).erase then
        some ⟨u, allow, h, Term.erase_injective (agrees_sound ids _ _ ok)⟩
      else none
  else none

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
