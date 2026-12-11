module

import Silmaril.Logic.Lem.Library.Word.FromNumbers.Thms
meta import Lean.Util.CollectAxioms

/-! The destination type determines wraparound, even when the
dictionary payload disagrees with it. -/

namespace Silmaril.Logic.Lem.Library.Word.FromNumbers
open Core

private def byte : TyEnv 1 := fun _ => index 8

private noncomputable def saturate (δ : TyEnv 1) (_ : Nat × Bool) (n : Nat) :=
  let w := dimindex.width (δ 0)
  BitVec.ofNat w (min n (2 ^ w - 1))

private theorem byte_width : dimindex.width (byte 0) = 8 := dimindex.size 8 (by decide) rfl

example : (ofInt byte (16, false) (-257)).toNat = 255 := by
  unfold ofInt
  rw [byte_width]
  decide

private theorem wrap : (ofNat byte (7, false) 256).toNat = 0 ∧
    (saturate byte (7, false) 256).toNat = 255 := by
  unfold ofNat saturate
  rw [byte_width]
  decide

/-- Both selections reject a saturating implementation. -/
private theorem reject_saturation (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := Mixed.options b.target) = .ok d ∧
      ¬ Interprets d fromNat natural saturate := by
  obtain ⟨d,r,_,h⟩ := standard b
  refine ⟨d,r,fun bad => ?_⟩
  have q := wrap
  rw [h.unique bad] at q
  omega

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``standard, ``joint, ``bindings, ``reduct, ``satisfaction, ``entails, ``reject_saturation] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Library.Word.FromNumbers
