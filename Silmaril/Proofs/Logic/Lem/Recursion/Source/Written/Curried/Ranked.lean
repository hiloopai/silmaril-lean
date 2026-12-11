module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Ranked

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody.Proofs
open Core Reconstruction.Expression
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} {o : Ranked.Plan w.frame s b}

theorem parts (x : Ranked.Origin w s b) :
    ∃ r : Parts x.toPlan, ∀ {I : TypeModel} (M : @Model I w.frag) (δ : TyEnv 0),
      ∃ m : Handler r.forms (Site.Value (ps := []) δ), Realizes (ps := []) M δ r.code r.ok m := by
  let o := x.toPlan
  have checked (i : Fin 4) : (children o i).Lowered w s.visible (terms o i) := by
    have h (j : Fin 4) := x.checked _ (List.get_mem x.premises j)
    exact Fin.cases (h 0) (Fin.cases (h 1) (Fin.cases (h 2) (fun _ => h 3))) i
  have got (i : Fin 4) : Nonempty (Read.Result (X := Installed w s.visible []) w s.visible Installed.code Installed.matches
      (children o i).locals (children o i).ctx (children o i).node (terms o i)) := by
    obtain ⟨t, ht, eq⟩ := checked_tree (w := w) (ps := []) ⟨_, checked i⟩
    exact ⟨t, eq, ht⟩
  refine ⟨⟨Installed w s.visible [], Installed.code, Installed.matches, Installed.licensed,
    fun i => Classical.choice (got i)⟩, ?_⟩
  exact fun M δ => ⟨Installed.interpret (ps := []) M δ, Installed.realizes (ps := []) M δ⟩

variable {I : TypeModel} (r : Parts o) (M : Model w.frag) (δ : TyEnv 0)
  (m : Handler r.forms (Site.Value δ)) (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)
  (ok : Realizes (ps := []) M δ r.code r.ok m)

include hd hl ok in
theorem step (f : Val δ o.input → Val δ o.acc → Val δ o.out) (x : Val δ o.input) (y : Val δ o.acc) :
    r.value M δ m f x y = if o.arms.stops M δ x then o.arms.answer M δ x y
      else f (o.arms.key M δ x) (o.arms.accum M δ x y) := by
  have ch (i : Fin 4) :
      ((r.part i).tree.mapForms (Forms.right (X := Branch o))).denote (ps := []) M δ
        (Handler.sum (meaning o f) m) = (terms o i).eval M δ :=
    ((r.part i).tree.denote_mapForms (ps := []) M δ Forms.right _).trans ((r.part i).eval hd hl ok).symm
  let ρ := ((emptyEnv δ).push x).push y
  have atParts := congrArg (fun cs => meaning o f .call cs ρ) (funext ch)
  refine atParts.trans ?_
  change (if (show Bool from (Indreln.Binders.rename (shift o) o.arms.stop).eval M δ ρ)
    then o.arms.answer M δ x y
    else f ((Indreln.Binders.rename (shift o) o.arms.next).eval M δ ρ) (o.arms.accum M δ x y)) = _
  erw [Indreln.Binders.eval_rename, Indreln.Binders.eval_rename]
  rfl

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody.Proofs
