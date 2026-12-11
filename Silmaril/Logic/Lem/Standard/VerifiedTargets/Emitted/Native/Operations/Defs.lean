module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Thms

/-! # Checking two elaborations of the same typed application

A witness uses ordinary Core syntax. A reference can stand for a closed
expression, such as a selected dictionary method or a permuted eliminator.
The checker compares both expansions independently.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core Directives.Inline
open Directives.Linker (beta sameSyntaxWith)

variable {F G H : Fragment} {a : Ty 0} {t : Surface.Target} {reg w fs}
  {b : Elaboration.Build t reg w fs}

/-- Agreement at one instance, including its phantom arguments. -/
def realizes {D : TypeModel} (l : Templates F G 0) (M : Model G)
    (r : Templates F H 0) (N : Model H) (x : Ref F 0) : Prop :=
  (l x).value M Fin.elim0 = (r x).value N Fin.elim0

/-- A proposed factorization must reconstruct the linked source and the
actual decoded term. Keep the term before beta contraction for evaluation. -/
structure Expanded (s : Subject b a) (keep : Selection) (I : ImportsTable H) (xs : Fields)
    (l : Templates F b.world.frag 0) (r : Templates F H 0) (u : Term F Fin.elim0 a) where
  term : Term H Fin.elim0 a
  allowed : s.allows keep
  decoded : s.decode I xs = some term
  source : beta (s.compareRead keep true (expand l u)) = beta (unfoldTerm b.files.extension keep s.term)
  output : beta (expand r u) = beta term

/-- The templates and the witness can be untrusted. In particular, the
source comparison leaves the symbol being defined opaque in the proposal. -/
def checkExpansion (s : Subject b a) (keep : Selection) (I : ImportsTable H) (xs : Fields)
    (cmp : H.SymbolEq) (l : Templates F b.world.frag 0) (r : Templates F H 0)
    (u : Term F Fin.elim0 a) : Option (Expanded s keep I xs l r u) :=
  if h : s.allows keep then
    match e : s.decode I xs with
    | none => none
    | some v => do
      guard (xs[1]? != some "def" || !(Lem.ToHOL.refs v).any (fun x => I.name x == (xs.drop 2).take 2))
      let ⟨out⟩ ← sameSyntaxWith cmp (beta (expand r u)).erase (beta v).erase
      let ⟨src⟩ ← sameSyntaxWith b.world.symbolEq (beta (s.compareRead keep true (expand l u))).erase
        (beta (unfoldTerm b.files.extension keep s.term)).erase
      return ⟨v, h, e, Term.erase_injective src, Term.erase_injective out⟩
  else none

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
