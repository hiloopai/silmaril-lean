module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms

/-!
# Including an action signature in its ghost extension

Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Thread/Relabel.lean` at
`b386361f1474bef0a1fa8e1767dde391a16f02b7`. This import needs no stage soundness theorem.
-/

@[expose] public section

namespace SSA.RelabelSound

open Nom SepAlg

section GhostIncl

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)]

variable (𝔸 S₀ El W) in
/-- The inclusion of the actions of `S₀` in those of `S₀` with the ghost operations. -/
def ghostIncl : ActSig.Hom 𝔸 S₀ (ghostSig 𝔸 S₀ El W) where
  kind := Sum.inl
  arg _ a := a
  ret _ b := b
  arg_smul _ _ _ := rfl
  ret_smul _ _ _ := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostIncl_retBij : (ghostIncl 𝔸 S₀ El W).RetBij := fun _ => Function.bijective_id

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ghostIncl_inj : (ghostIncl 𝔸 S₀ El W).Inj :=
  ⟨Sum.inl_injective, fun _ => Function.injective_id⟩

end GhostIncl

end SSA.RelabelSound
