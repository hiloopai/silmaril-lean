module

public import Silmaril.SSA.OuterSoundness.RA.Threads

/-! # The numeric observation of Krishnaswami’s serialized writer -/

public section

namespace SSA.OuterSoundness.RA.Proofs

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem serial_value (root : A) {m : Memory A} (hw : m.WF) :
    let c := startAt root (serial1.den PUnit.unit) m
    (∃ B d, Exits root c B (Val.num 1) d) ∧ ∀ B x d, Exits root c B x d → x = Val.num 1 := by
  let c : Config A (Val A) := startAt root (serial1.den PUnit.unit) m
  have eq := serialize root hw
  have init := fork_join_total root m.heap
  have both : Agreement root c (start root (prog1.den PUnit.unit) m.heap) :=
    eq.symm.trans (same_projection eq.left init.certified eq.safe init.safe rfl rfl)
  have value : ∀ B x d, Exits root c B x d → x = Val.num 1 := by
    intro B x d he
    obtain ⟨B', y, d', he', same⟩ := both.match_exit he
    have hy := (fork_join_value root m.heap).2 B' y d' he'
    obtain ⟨π, hπ, _⟩ := Res.mk_eq_mk.mp same
    have hx : π • x = Val.num 1 := (congrArg Prod.fst hπ).trans hy
    cases x with
    | num _ => exact hx
    | name _ => cases hx
  obtain ⟨B, x, d, he⟩ := (serial_total root hw).completion _ _ (.refl _)
  exact ⟨⟨B, d, value B x d he ▸ he⟩, value⟩

end SSA.OuterSoundness.RA.Proofs
