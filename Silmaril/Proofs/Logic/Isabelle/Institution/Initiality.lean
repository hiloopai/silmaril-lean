module

public import Silmaril.Logic.Isabelle.Institution.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Institution

open CategoryTheory Silmaril.Logic.Isabelle Silmaril.Logic.Institution
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

/-- A syntactically different, truth-preserving translation of every sentence. -/
private def pad {S : HolSig} (p : Pure.Sentence S) : Pure.Sentence S :=
  ⟨.imp (.imp p.val p.val) p.val, ⟨p.property, p.property⟩, p.property⟩

private def padding : pure.{u} ⟶ pure.{u} where
  Φ := 𝟭 HolSig
  ρ :=
    { app _ :=
        { sen := pad
          mod := 𝟭 _
          sat _ _ := ⟨fun h ρ ν π => h ρ ν π id, fun h ρ ν π _ => h ρ ν π⟩ }
      naturality _ _ _ := Room.hom_ext rfl rfl }

theorem other_comorphism : ∃ f : pure.{u} ⟶ HOL.inst.{u}, f ≠ HOL.fromPure := by
  refine ⟨padding ≫ HOL.fromPure, fun eq => ?_⟩
  let S : HolSig := ⟨Silmaril.Logic.HOLLight.initialSignature⟩
  let p : Pure.Sentence S := ⟨.param 0, trivial⟩
  have diff := congrArg (fun f : pure.{u} ⟶ HOL.inst.{u} => ((f.ρ.app S).sen p).val) eq
  exact Pure.Formula.noConfusion diff

end Silmaril.Proofs.Logic.Isabelle.Institution
