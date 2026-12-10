module

public import Silmaril.Logic.Isabelle.Institution.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Institution

open CategoryTheory Silmaril.Logic.Isabelle Silmaril.Logic.Institution
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

theorem other_comorphism : ∃ f : pure.{u} ⟶ HOL.inst.{u}, f ≠ HOL.fromPure := by
  refine ⟨padding ⊥ ≫ HOL.fromPure, fun eq => ?_⟩
  let S : HolSig := ⟨Silmaril.Logic.HOLLight.initialSignature⟩
  let p : Pure.Sentence S := ⟨.param 0, trivial⟩
  have diff := congrArg (fun f : pure.{u} ⟶ HOL.inst.{u} => ((f.ρ.app S).sen p).val) eq
  exact Pure.Formula.noConfusion diff

end Silmaril.Proofs.Logic.Isabelle.Institution
