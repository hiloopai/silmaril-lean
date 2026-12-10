module

public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Admission of a checked quotient tail call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Indreln.Binders
open Directives.Inline (shift)

variable {F : Fragment} {a b c : Ty 0} {w : Elaboration.World}

def divide (op : Term F Fin.elim0 (binary a)) (den : Term F Fin.elim0 a) : Term F (one a) a :=
  .app (.app (rename (shift Fin.elim0 a) op) (.var 0)) (rename (shift Fin.elim0 a) den)

structure Call (t : Term F (one a) a) where
  op : Term F Fin.elim0 (binary a)
  den : Term F Fin.elim0 a
  shape : t = divide op den

def call (t : Term F (one a) a) : Option (Call t) :=
  match eq : t.erase with
  | .app (.app f (.var i)) d => do
    let ⟨fn, hf⟩ ← recover (Γ := one a) f (binary a)
    let ⟨arg, hd⟩ ← recover (Γ := one a) d a
    let ⟨op, ho⟩ ← narrow (shift Fin.elim0 a) fn
    let ⟨den, hn⟩ ← narrow (shift Fin.elim0 a) arg
    return ⟨op, den, Term.erase_injective (by
      simp only [eq, divide, ho, hn, Term.erase, hf, hd, show i = 0 from Subsingleton.elim ..])⟩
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
  simp only [q.shape, divide, Term.eval, eval_closed]
  exact cast_div law.1 _ law.2 x _

theorem Call.key (e : Arms w.frag a c b) (q : Call e.next) (law : Divides w q.op)
    (x : @Val _ w.types Fin.elim0 a) :
    letI := w.types
    cast law.1 (e.key w.runtime Fin.elim0 x) = cast law.1 x / cast law.1 (q.den.value w.runtime Fin.elim0) :=
  q.eval law x

/-- Check the closed divisor and the branch at zero in the actual
runtime. The proof for all other inputs uses the observed division,
without executing the update or assuming anything about its symbols. -/
def check (e : Arms w.frag a c b) (on : w.rules.isSome) :
    letI := w.types
    Option (∀ δ, e.Rank w.runtime δ) := do
  let _ := w.types
  let some q := call e.next | none
  let some ⟨law⟩ := division w on 4 q.op | none
  let d := cast law.1 (q.den.value w.runtime Fin.elim0)
  if ok : 1 < d ∧ e.stops w.runtime Fin.elim0 (cast law.1.symm 0) = true then
    let r := e.quotientRank w.runtime Fin.elim0 (cast law.1) (fun _ => d)
      (fun _ hz => (cast_zero law.1 hz).symm ▸ ok.2) (fun _ _ => ok.1) (fun x _ => q.key e law x)
    return fun δ => (show (Fin.elim0 : TyEnv 0) = δ from funext fun i => i.elim0) ▸ r
  else none

end Silmaril.Logic.Lem.Recursion.Ranked
