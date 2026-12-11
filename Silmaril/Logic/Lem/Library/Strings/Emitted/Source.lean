module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Defs

/-! # Evaluating grounded structural comparisons inside live definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted

open Core Elaboration Standard.VerifiedTargets
open Standard.VerifiedTargets.Emitted (Ground.fragment realizes)
open Directives.Inline (Templates expand)
open Numbers.Emitted (Closed)
open Numbers.Emitted.Source (Structural)

namespace Source

variable {w : World} {base : TypeModel} {a : Ty 0}

/-- The lookup and polymorphic law refer to the same final-world symbol.
No decidability of structural equality at arbitrary Lem types is required. -/
structure Inputs (w : World) (base : TypeModel) where
  types : w.types = Scalar.types base
  equality : Structural w
  kit : Patterns.Kit base (w.runtimeAt types)

variable (b : Inputs w base)

abbrev value (u : Closed w.frag a) :=
  @Term.value _ (Scalar.types base) _ _ (w.runtimeAt b.types) u Fin.elim0

def ref (a : Ty 0) : Ref w.frag 0 := ⟨_, b.equality.val, fun _ => a⟩

theorem structural {T} (hd : w.types = T) (e : Structural w)
    (x y : @Val 0 T Fin.elim0 a) :
    (@Ref.eval 0 T _ (w.runtimeAt hd) Fin.elim0 ⟨_,e.val,fun _ => a⟩) x y = true ↔ x = y := by
  cases hd
  exact HOL4.FromLem.Basic.structural_true (Γ := Fin.elim0) e.property.1 e.property.2
    Fin.elim0 (fun i => i.elim0) x y

abbrev Value (r : Ref w.frag 0) :=
  {x : @Val _ (Scalar.types base) Fin.elim0 r.type // x = value b (.global r)}

def comparison (a : Ty 0) [d : DecidableEq (@Val _ (Scalar.types base) Fin.elim0 a)] :
    Value b (ref b a) :=
  ⟨fun (x y : @Val _ (Scalar.types base) Fin.elim0 a) => decide (x = y), funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr ((@decide_eq_true_iff _ (d x y)).trans (structural b.types b.equality x y).symm)⟩

def specialize? (r : Ref w.frag 0) (a : Ty 0) [DecidableEq (@Val _ (Scalar.types base) Fin.elim0 a)] :
    Option (Value b r) :=
  (Directives.Linker.sameRef w.symbolEq (ref b a) r).map fun (e : PLift (ref b a = r)) =>
    cast (congrArg (Value b) e.down) (comparison b a)

/-- Leave every other occurrence at its original interpretation. -/
def slot (r : Ref w.frag 0) : Value b r :=
  let hit := @specialize? _ _ b r Scalar.char (inferInstanceAs (DecidableEq UInt8)) <|>
    @specialize? _ _ b r Scalar.string (inferInstanceAs (DecidableEq (List UInt8))) <|>
    @specialize? _ _ b r .nat (inferInstanceAs (DecidableEq Nat)) <|>
    @specialize? _ _ b r Scalar.natural (inferInstanceAs (DecidableEq Nat))
  match hit with
  | some v => v
  | none => ⟨value b (.global r), rfl⟩

abbrev Slots (base : TypeModel) := Ground.fragment (@Numbers.Op.ty (Scalar.types base))

def model : @Model (Scalar.types base) (Slots base)
  | _, .op e, δ => e.run δ

def entry (r : Ref w.frag 0) : Ref (Slots base) 0 :=
  let e : Numbers.Op (Scalar.types base) := ⟨"","",r.type,(slot b r).val⟩
  ⟨_, .op e, Ty.param⟩

def rewrite : Templates w.frag (Slots base) 0 :=
  fun r => (entry b r).term r.type.subst_id

theorem agrees (r : Ref w.frag 0) :
    @realizes _ _ _ (Scalar.types base) (rewrite b) model Term.global (w.runtimeAt b.types) r :=
  letI := Scalar.types base
  (eq_of_heq ((entry b r).eval_term r.type.subst_id model Fin.elim0 _)).trans (slot b r).property

def eval (u : Closed w.frag a) :=
  @Term.value _ (Scalar.types base) _ _ model (expand (rewrite b) u) Fin.elim0

theorem eval_eq (u : Closed w.frag a) : eval b u = value b u :=
  letI := Scalar.types base
  (Standard.VerifiedTargets.Emitted.eval_expansions u (fun r _ => agrees b r) _).trans
    (Directives.Linker.eval_beta _ _ _ u)

end Source
end Silmaril.Logic.Lem.Library.Strings.Emitted
