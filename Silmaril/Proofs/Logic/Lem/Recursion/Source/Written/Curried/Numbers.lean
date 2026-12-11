module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Numbers

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
open Core
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} {I : TypeModel} (M : Model w.frag)

theorem natural_premises (o : NatMatch.Plan w.frame s b) : (natural o).premises s = o.premises := by
  obtain ⟨k, _, _, _, _, _, _⟩ := o
  cases k <;> rfl

private theorem pins {δ : TyEnv 1} (k : NatMatch.Kind) (f g : Val δ k.type) :
    f = g ↔ ∀ n, k.pin n f = k.pin n g := by
  refine ⟨fun eq n => congrArg (k.pin n) eq, fun h => ?_⟩
  cases k with
  | «repeat» => exact funext h
  | generate => exact funext fun x => funext fun n => congrFun (h n) x
  | square => exact funext fun m => funext fun x => funext fun y => funext fun n =>
      congrFun (congrFun (congrFun (h n) m) x) y

private theorem numeric_iff {δ : TyEnv 1} (x : String) (k : NatMatch.Kind)
    (p : NatMatch.Split s b k) (e : NatMatch.Arms w.frag k) (f : Val δ k.type) :
    f = (numeric x p e).unfold δ M f ↔ e.Solves M δ f := by
  refine (pins k f _).trans ?_
  cases k with
  | «repeat» | generate =>
    exact ⟨fun h => ⟨Fin.cases (h 0) (fun i => i.elim0), fun j => h (j+1)⟩,
      fun h n => Nat.casesOn n (h.1 ⟨0, by decide⟩) h.2⟩
  | square =>
    exact ⟨fun h => ⟨Fin.cases (h 0) (Fin.cases (h 1) (fun i => i.elim0)), fun j => h (j+2)⟩,
      fun h n => Nat.casesOn n (h.1 ⟨0, by decide⟩) fun j => Nat.casesOn j (h.1 ⟨1, by decide⟩) h.2⟩

theorem natural_iff (o : NatMatch.Plan w.frame s b) (T : Model (Spine.decl o.kind.type)) :
    (natural o).Equations M T ↔ o.arms.Valid (M.sum T) :=
  forall_congr' fun δ => numeric_iff M o.param o.kind o.split o.arms (T _ .fresh δ)

theorem iterate_premises (o : Iteration.Plan w.frame s b) : (iterate o).premises s = o.premises := by
  obtain ⟨_, _, _, _, _, rows, arms⟩ := o
  cases rows <;> cases arms <;> rfl

private theorem tail_eq {ps : List String} {d a : Ty ps.length} {k : Iteration.Kind} (x : String)
    (rows : Iteration.Rows s b k) (arms : Iteration.Arms w.frag d a k)
    (δ : TyEnv ps.length) (f : Val δ (.arr d (k.type a))) (dm : Val δ d) :
    (tail x rows arms).unfold δ M f dm = arms.unfold M δ dm (f dm) := by
  cases rows <;> cases arms
  · funext j; cases j <;> rfl
  · rfl

theorem iterate_iff (o : Iteration.Plan w.frame s b) (T : Model (Spine.decl o.slot.type)) :
    (iterate o).Equations M T ↔ o.arms.Valid (M.sum T) :=
  forall_congr' fun δ => let h := tail_eq M o.slot.name o.rows o.arms δ (T _ .fresh δ)
    ⟨fun e dm => (congrFun e dm).trans (h dm), fun e => funext fun dm => (e dm).trans (h dm).symm⟩

theorem indexed_iff (o : Signed.Plan w.frame s b) (T : Model (Spine.decl o.ty)) :
    (indexed o).Equations M T ↔ Signed.Valid o.body (M.sum T) := by
  refine ⟨fun h => h Fin.elim0, fun h δ => ?_⟩
  have eq : δ = Fin.elim0 := funext fun i => i.elim0
  cases eq
  exact h

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Proofs
