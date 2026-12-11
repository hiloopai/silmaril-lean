module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Source

/-! # Recovering structural equality inside an inlined class dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Source
open Core Elaboration Directives
open Numbers.Emitted (Closed)
open Recursion.Ranked (savedRules saved_agrees)
open HOL4.FromLem.Basic.Lowering.Comparator (method)
open Standard.VerifiedTargets.Emitted (eval_expansions)

variable {w : World} {base : TypeModel} (b : Inputs w base)

def dictTy (a : Ty 0) := Classes.Dictionary.type (fun _ : Fin 2 => Basic.cmpTy a)

def pack (a : Ty 0) : Closed w.frag (dictTy a) :=
  Classes.Dictionary.pack w.data (fun i : Fin 2 => method a w b.equality.val (i == 1))

abbrev Denotes (r : Ref w.frag 0) :=
  letI := w.types
  {u : Closed w.frag r.type // u.value w.runtime Fin.elim0 = r.eval w.runtime Fin.elim0}

/-- The selected Eq override ignores its dictionary. The body itself,
including the phantom argument, is still compared. -/
def replacement : Ty 0 → Option (Σ a, Closed w.frag a)
  | .prod (.arr a _) _ => some ⟨_,pack b a⟩
  | .arr arg (.arr a (.arr _ .bool)) => some ⟨arg.arr (Basic.cmpTy a), .lam (.global (ref b a))⟩
  | _ => none

def dictionary? (r : Ref w.frag 0) : Option (Denotes r) := letI := w.types; do
  let ⟨a,u⟩ ← replacement b r.type
  if h : a = r.type then
    let u : Closed w.frag r.type := h ▸ u
    let v : Closed w.frag r.type := .global r
    let inline := fun (t : Closed w.frag r.type) => Inline.expand (savedRules w).templates t
    let ⟨e⟩ ← Linker.compareBodiesWith w.symbolEq (s := ⟨0,r.type⟩) (inline u) (inline v)
    have eq (t : Closed w.frag r.type) : (inline t).value w.runtime Fin.elim0 = t.value w.runtime Fin.elim0 :=
      Inline.eval_rules w.runtime Fin.elim0 _ (saved_agrees w) t _
    return ⟨u, (eq u).symm.trans ((congrFun (e w.types w.runtime) Fin.elim0).trans (eq v))⟩
  else none

/-- Recover the checked methods with the certified comparison still
named. Only the numeric display wrappers need two levels of expansion. -/
def unfoldSlot (r : Ref w.frag 0) : Denotes r :=
  letI := w.types
  if r.type == Scalar.char || r.type == Scalar.string then ⟨.global r,rfl⟩
  else match dictionary? b r with
  | some q => q
  | none =>
    if (match w.observe _ r.sym with
        | .definition ["List", name] => name.startsWith "#instance" || name == "listEqual"
        | .definition ["String_extra", name] =>
            ["stringFromInt","stringFromInteger","stringFromNatural","stringFromNat"].contains name
        | _ => false) then
      ⟨Inline.expand (savedRules w).templates (.global r), Inline.eval_rules w.runtime Fin.elim0 _ (saved_agrees w) _ _⟩
    else ⟨.global r, rfl⟩

def stage {a} (v : Closed w.frag a) : Closed w.frag a :=
  Inline.expand (fun r => (unfoldSlot b r).val) v

theorem stage_eq {a} (v : Closed w.frag a) :
    letI := w.types
    (stage b v).value w.runtime Fin.elim0 = v.value w.runtime Fin.elim0 :=
  letI := w.types
  (eval_expansions (l := fun r => (unfoldSlot b r).val) (r := Term.global) (M := w.runtime) (N := w.runtime)
    v (fun r _ => (unfoldSlot b r).property) _).trans (Linker.eval_beta _ _ _ v)

def normal (v : Closed w.frag .bool) := stage b (stage b (stage b v))

end Silmaril.Logic.Lem.Library.Strings.Emitted.Source
