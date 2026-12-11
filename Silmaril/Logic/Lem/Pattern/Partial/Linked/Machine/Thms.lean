module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Linked.Machine

/-! # The defined domain and ordered results of the checked machine selectors -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine
open Core

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (m : Inputs (O := O) M 0) (p : Inputs (O := O) M 1)
  (d : TyEnv 0) (f : Val d W → Val d W) (x : Val d V)

theorem determined :
    (detBody m).value M d x = true ↔ ∃ c, x = m.outer.1.value M d c := by
  let ρ : Env d valScope.ctx := Fin.cases x (fun j => j.elim0)
  exact accepts (l := valScope) m.resolver m.lists m.outer (.var 0 : Term F valScope.ctx V)
    (.via m.flex.2 .wild) (by simp [Pat.Linear, Pat.scope]) d ρ

theorem un_hit (w : Val d W) :
    (unBody m).value M d f (input m d w) = (injection m).value M d (f w) :=
  Proofs.un_hit m d f w

theorem un_miss (outside : x ∉ Set.range (input m d)) :
    (unBody m).value M d f x = (V.denote d).point :=
  Proofs.un_miss m d f x outside

variable (a : TyEnv 1) (tag : (a 0).carrier) (g : Val a W → Val a W → Val a W)
  (x y : Val a V)

theorem bin_hit (i j : Val a W) :
    (binBody p).value M a tag g (input p a i) (input p a j) = (injection p).value M a (g i j) :=
  Proofs.bin_hit p a tag g i j

theorem bin_miss (outside : x ∉ Set.range (input p a) ∨ y ∉ Set.range (input p a)) :
    (binBody p).value M a tag g x y = (V.denote a).point :=
  Proofs.bin_miss p a tag g x y outside

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Machine
