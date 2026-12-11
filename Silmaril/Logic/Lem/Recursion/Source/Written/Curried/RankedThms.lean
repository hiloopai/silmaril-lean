module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Ranked
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Ranked

/-! # Agreement at arbitrary oracles, and assignment under totality -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody
open Core Reconstruction.Expression
open Elaboration (World Scope)

variable {w : World} {s : Scope} {b : Source.Binding} {o : Ranked.Plan w.frame s b}

theorem parts (x : Ranked.Origin w s b) :
    ∃ r : Parts x.toPlan, ∀ {I : TypeModel} (M : @Model I w.frag) (δ : TyEnv 0),
      ∃ m : Handler r.forms (Site.Value (ps := []) δ), Realizes (ps := []) M δ r.code r.ok m := Proofs.parts x

variable {I : TypeModel} (r : Parts o) (N : Model (w.frag.sum o.signature.fragment))
  (m : ∀ δ : TyEnv 0, Handler r.forms (Site.Value δ))
  (hd : (N.reduct Hom.left).reduct w.data = Data.model)
  (hl : (N.reduct Hom.left).reduct w.lists = Lists.model)
  (ok : ∀ δ, Realizes (ps := []) (N.reduct Hom.left) δ r.code r.ok (m δ))

include hd hl ok in
theorem Parts.equation_iff : r.Equation N m ↔ o.arms.group.Valid N := by
  erw [o.arms.valid_iff]
  exact forall_congr' fun δ => forall_congr' fun x => forall_congr' fun y =>
    iff_of_eq (congrArg (Eq _) (Proofs.step r _ δ _ hd hl (ok δ) _ x y))

include hd hl ok in
theorem Parts.targets_iff : GroupTargets o.arms.group N ↔ r.Equation N m :=
  groupTargets_iff.trans (r.equation_iff N m hd hl ok).symm

include hd hl ok in
theorem Parts.assignment_iff (M : Model w.frag) (old : N.reduct Hom.left = M)
    (total : ∀ δ, o.arms.group.Total M δ) :
    r.Equation N m ↔ N = o.arms.group.extend M total := by
  rw [r.equation_iff N m hd hl ok]
  exact ⟨o.arms.group.extend_unique N M total old, fun h => h ▸ o.arms.group.extend_valid M total⟩

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody
