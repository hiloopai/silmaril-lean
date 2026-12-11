module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Proofs
open Core Indreln.Binders
open Signed (type V unfoldBody)
variable {F : Fragment} {a i : Ty 0} {D : TypeModel} (M : Model F)

theorem corresponds (q : Template F a i) (g : Hom Data.fragment F) (data : M.reduct g = Data.model)
    (u : Signed.Body F a i) (eq : Directives.Linker.beta u = q.term g) :
    Corresponds M (q.arms g) u := by
  intro f y x
  let ρ := ((emptyEnv Fin.elim0).push f |>.push y).push x
  have hi : (index a i).pull ρ = (emptyEnv Fin.elim0).push x :=
    funext fun j => Fin.cases rfl (fun k => k.elim0) j
  have ha : (swap a i).pull ρ = ((emptyEnv Fin.elim0).push x).push y :=
    funext fun j => Fin.cases rfl (fun k => congrFun hi k) j
  let p : Bool := q.test.eval M Fin.elim0 ((emptyEnv Fin.elim0).push x)
  have stop : (q.arms g).stops M Fin.elim0 x = (if p then false else true) := by
    simp only [Template.arms, Arms.stops, Term.eval, Term.eval_map, data]
    rfl
  rw [stop]
  unfold unfoldBody
  rw [← Directives.Linker.eval_beta M Fin.elim0 _ u, eq]
  simp only [Template.term, Template.arms, Arms.answer, Arms.accum, Arms.key,
    Term.eval, Term.eval_map, data, eval_rename]
  dsimp only [ρ] at hi ha
  rw [hi, ha]
  change (if p then _ else _) = if (if p then false else true) then _ else _
  cases p <;> rfl

variable (e : Arms F i a a) (r : ∀ δ, e.Rank M δ) {u : Signed.Body F a i}

theorem solves_iff (ok : Corresponds M e u) (f : @V D (type a i)) :
    f = unfoldBody M u f ↔ f = table M e r _ .fresh Fin.elim0 := by
  let g := table M e r _ .fresh Fin.elim0
  have eq (x y) : g y x = if e.stops M Fin.elim0 x then e.answer M Fin.elim0 x y
      else g (e.accum M Fin.elim0 x y) (e.key M Fin.elim0 x) := run.eq_1 ..
  constructor
  · intro h
    suffices all : ∀ x y, f y x = g y x from funext fun y => funext fun x => all x y
    intro x
    induction x using (measure (r Fin.elim0).size).wf.induction with
    | h x ih =>
      intro y
      rw [congrFun (congrFun h y) x, ok, eq]
      split
      · rfl
      · exact ih _ ((r _).decreases x (Bool.eq_false_iff.mpr ‹_›)) _
  · rintro rfl
    funext y x
    exact (eq x y).trans (ok g y x).symm

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Proofs
