module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Agreement
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Check

/-! # Checked list equations for the directive linker's verifier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check
open Core Elaboration Literal
open Directives.Linker (SymbolEq)
variable {w : World} {n : Nat} {a : Ty n} {k : Key}

theorem Symbol.denotes (g : Symbol w k a) :
    @Term.value _ w.types _ _ w.runtime g.term = g.value :=
  funext (Proofs.term_value g)

theorem reverse_value (hw : w.rules.isSome) (g : Binary w .reverse) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (ordinaryReverse g.val.term) δ = List.reverse :=
  Proofs.reverse hw g δ

theorem reverseSteps (g : Binary w .reverse) (ap : Binary w .append) (r : Reverse w) :
    Evidence w.frame g.val.term (reverseAppend r.val.term ap.val.term) :=
  Proofs.reverseSteps g ap r

theorem partitionSteps (p : Part w "partition") (rp : Part w "reversePartition") (r : Reverse w)
    (h : @Term.value _ w.types _ _ w.runtime (partition r.val.term p.term) = rp.value) :
    Evidence w.frame p.term (partition r.val.term rp.term) :=
  Proofs.partitionSteps p rp r h

def reverse? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) (g : Binary w .reverse) : Option (Reverse w) := do
  let r ← resolve w ["List", "reverse"] revTy
  let ⟨hr⟩ ← r.check cmp (ordinaryReverse g.val.term)
  return ⟨r, fun δ => (congrFun hr.symm δ).trans (reverse_value hw g δ)⟩

def Symbol.byEvidence (g : Symbol w k a) (u : Closed w.frag a) (h : Evidence w.frame g.term u) :
    SavedBody w.runtime w.lookup k :=
  g.save u ((Evidence.value (w := w) h).trans g.denotes)

def reverseAppend? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) :
    Option (SavedBody w.runtime w.lookup ["List", "reverseAppend"]) := do
  let g ← binary? cmp hw .reverse
  let r ← reverse? cmp hw g
  let ap ← binary? cmp hw .append
  return g.val.byEvidence _ (reverseSteps g ap r)

def partition? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) :
    Option (SavedBody w.runtime w.lookup ["List", "partition"]) := do
  let g ← binary? cmp hw .reverse
  let r ← reverse? cmp hw g
  let p ← resolve w ["List", "partition"] (partTy elt)
  let rp ← resolve w ["List", "reversePartition"] (partTy elt)
  let ⟨hrp⟩ ← rp.check cmp (partition r.val.term p.term)
  return p.byEvidence _ (partitionSteps p rp r hrp)

theorem projects (hw : w.rules.isSome) {snd : Bool} (g : Split w) (p : Project w snd)
    (h : @Term.value _ w.types _ _ w.runtime (projection w hw snd) = p.value)
    (δ : TyEnv 1) (i : Nat) (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (withProjection g p) δ i xs = component snd (g.value δ i xs) :=
  Proofs.projects hw g p h δ i xs

def projection? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) (g : Split w) (snd : Bool) :
    Option (Projection g snd) := do
  let p ← resolve w ["Tuple", if snd then "snd" else "fst"] (pickTy snd)
  let ⟨hp⟩ ← p.check cmp (projection w hw snd)
  let x ← resolve w ["List", if snd then "drop" else "take"] (select elt)
  let ⟨hx⟩ ← x.check cmp (withProjection g p)
  return ⟨x, fun δ i xs =>
    (congrFun (congrFun (congrFun hx.symm δ) i) xs).trans (projects hw g p hp δ i xs)⟩

def splitAt? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) :
    Option (SavedBody w.runtime w.lookup ["List", "splitAt"]) := do
  let g ← resolve w ["List", "splitAt"] (splitTy elt)
  let first ← projection? cmp hw g false
  let second ← projection? cmp hw g true
  let ev : Evidence w.frame g.term (splitAt w.data first.val.term second.val.term) :=
    .split _ _ _ ⟨w.dataLaw hw, fun δ i xs => ⟨first.property δ i xs, second.property δ i xs⟩⟩
  return g.byEvidence _ ev

def template? (cmp : SymbolEq w.frag) (hw : w.rules.isSome) :
    (k : Key) → Option (SavedBody w.runtime w.lookup k)
  | ["List", "reverseAppend"] => reverseAppend? cmp hw
  | ["List", "partition"] => partition? cmp hw
  | ["List", "splitAt"] => splitAt? cmp hw
  | _ => none

/-- Verify only the actual term passed by the directive linker. The proposed
expansion and all of its relevant dependencies are checked at this site. -/
def verifyWith (compare : (w : World) → SymbolEq w.frag) : Directives.Linker.Verifier :=
  fun w k _ _ found b => do
    if hw : w.rules.isSome then
      let cmp : SymbolEq w.frag := compare w
      let template ← template? cmp hw k
      matchBody cmp found b template
    else none

/-- Fallback for Directives.Linker.verify. An unknown symbol identity is inconclusive. -/
def verify : Directives.Linker.Verifier := verifyWith World.symbolEq

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
