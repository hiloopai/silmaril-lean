module

public import Silmaril.Logic.Lem.Recursion.Ranked.Equality
public import Silmaril.Logic.Lem.Recursion.Ranked.Guard

/-! # Admission of a checked quotient tail call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Indreln.Binders
open Directives.Inline (shift)

variable {F : Fragment} {a b c : Ty 0} {w : Elaboration.World}

def applyKey (op : Term F Fin.elim0 (.arr a (.arr a b))) (den : Term F Fin.elim0 a) : Term F (one a) b :=
  .app (.app (rename (shift Fin.elim0 a) op) (.var 0)) (rename (shift Fin.elim0 a) den)

abbrev divide (op : Term F Fin.elim0 (binary a)) (den : Term F Fin.elim0 a) := applyKey op den

structure Call (t : Term F (one a) b) where
  op : Term F Fin.elim0 (.arr a (.arr a b))
  den : Term F Fin.elim0 a
  shape : t = applyKey op den

def call (t : Term F (one a) b) : Option (Call t) :=
  match eq : t.erase with
  | .app (.app f (.var i)) d => do
    let ⟨fn, hf⟩ ← recover (Γ := one a) f (.arr a (.arr a b))
    let ⟨arg, hd⟩ ← recover (Γ := one a) d a
    let ⟨op, ho⟩ ← narrow (shift Fin.elim0 a) fn
    let ⟨den, hn⟩ ← narrow (shift Fin.elim0 a) arg
    return ⟨op, den, Term.erase_injective (by
      simp only [eq, applyKey, ho, hn, Term.erase, hf, hd, show i = 0 from Subsingleton.elim ..])⟩
  | _ => none

private theorem eval_closed {I : TypeModel} (M : Model F) (u : Term F Fin.elim0 b)
    (ρ : Env Fin.elim0 (one a)) :
    (rename (shift Fin.elim0 a) u).eval M Fin.elim0 ρ = u.value M Fin.elim0 := by
  rw [eval_rename, Term.value]
  exact congrArg _ (funext fun i => i.elim0)

private theorem cast_div {α : Type} (h : α = Nat) (f : α → α → α) (hf : HEq f Nat.div) (x y : α) :
    cast h (f x y) = cast h x / cast h y := by
  cases h; cases eq_of_heq hf; rfl

theorem cast_zero {α : Type} (h : α = Nat) {x : α} (hz : cast h x = 0) : x = cast h.symm 0 := by
  cases h; exact hz

theorem Call.eval {t : Term w.frag (one a) a} (q : Call t) (law : Divides w q.op)
    (x : @Val _ w.types Fin.elim0 a) :
    letI := w.types
    cast law.1 (t.eval w.runtime Fin.elim0 ((emptyEnv Fin.elim0).push x)) =
      cast law.1 x / cast law.1 (q.den.value w.runtime Fin.elim0) := by
  let _ := w.types
  simp only [q.shape, applyKey, Term.eval, eval_closed]
  exact cast_div law.1 _ law.2 x _

theorem Call.key (e : Arms w.frag a c b) (q : Call e.next) (law : Divides w q.op)
    (x : @Val _ w.types Fin.elim0 a) :
    letI := w.types
    cast law.1 (e.key w.runtime Fin.elim0 x) = cast law.1 x / cast law.1 (q.den.value w.runtime Fin.elim0) :=
  q.eval law x

/-- Recognized equality on the whole carrier, including when the
quantifier in the actual comparator has no executable interpretation. -/
theorem Call.stops (e : Arms w.frag a c b) (q : Call e.stop) (law : Equality w q.op)
    (x : @Val _ w.types Fin.elim0 a) :
    letI := w.types
    e.stops w.runtime Fin.elim0 x = true ↔ x = q.den.value w.runtime Fin.elim0 := by
  let _ := w.types
  simp only [Arms.stops, q.shape, applyKey, Term.eval, eval_closed]
  exact law x _

structure Checked (e : Arms w.frag a c b) where
  ranks : letI := w.types; ∀ δ, e.Rank w.runtime δ
  zero? : letI := w.types; Option (PLift (∀ δ, (ranks δ).AtZero))

def equalityCall (t : Term w.frag (one a) .bool) (on : w.rules.isSome) :
    Option {q : Call t // Equality w q.op} := do
  let q ← call t
  let ⟨law⟩ ← equality w on 4 q.op
  return ⟨q, law⟩

/-- Prefer a proof about every input. A recognized equality with a
nonzero constant is rejected without executing the logical comparator.
For other executable guards it still suffices to check the branch at zero. -/
def compile (e : Arms w.frag a c b) (on : w.rules.isSome) : Option (Checked e) := do
  let _ := w.types
  let some q := call e.next | none
  let some ⟨law⟩ := division w on 4 q.op | none
  let size := cast law.1
  let d := size (q.den.value w.runtime Fin.elim0)
  if big : 1 < d then
    let make := fun (zero : ∀ x, size x = 0 → e.stops w.runtime Fin.elim0 x = true) =>
      e.quotientRank w.runtime Fin.elim0 size (fun _ => d) zero (fun _ _ => big) (fun x _ => q.key e law x)
    let all := fun (r : e.Rank w.runtime Fin.elim0) (δ : TyEnv 0) =>
      (show (Fin.elim0 : TyEnv 0) = δ from funext fun j => j.elim0) ▸ r
    match equalityCall e.stop on with
    | some ⟨t, eq⟩ =>
      if z : size (t.den.value w.runtime Fin.elim0) = 0 then
        have exactStop : ∀ x, e.stops w.runtime Fin.elim0 x = true ↔ size x = 0 :=
          fun x => (t.stops e eq x).trans ⟨fun hx => hx.symm ▸ z,
            fun hx => (cast_zero law.1 hx).trans (cast_zero law.1 z).symm⟩
        let r := make (fun x => (exactStop x).mpr)
        return ⟨all r, some ⟨by
          intro δ
          have same : δ = Fin.elim0 := funext fun j => j.elim0
          subst δ; exact exactStop⟩⟩
      else none
    | none =>
      if ok : e.stops w.runtime Fin.elim0 (cast law.1.symm 0) = true then
        return ⟨all (make (fun _ hz => (cast_zero law.1 hz).symm ▸ ok)), none⟩
      else none
  else none

def check (e : Arms w.frag a c b) (on : w.rules.isSome) :
    letI := w.types; Option (∀ δ, e.Rank w.runtime δ) :=
  (compile e on).map Checked.ranks

end Silmaril.Logic.Lem.Recursion.Ranked
