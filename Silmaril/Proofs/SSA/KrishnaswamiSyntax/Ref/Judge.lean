module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Judge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Judge.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W}

variable {I : Interpretation 𝔸 S W}

theorem SubD.proof_sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M → L.Sub M
  | _, _, _, _, .arr h hφ => ⟨fun γ a => h (γ, a), fun _ _ _ => hφ⟩
  | _, _, _, _, .bot h =>
      ⟨fun γ a _ hw => (h (γ, a) hw).elim, fun γ a hne => hne.elim fun _ hw => (h (γ, a) hw).elim⟩
  | _, _, _, _, .prod h h' =>
      ⟨fun γ e =>
        match e with
        | .inl e => (SubD.proof_sound h).1 γ e
        | .inr e => (SubD.proof_sound h').1 γ e,
      fun γ e =>
        match e with
        | .inl e => (SubD.proof_sound h).2 γ e
        | .inr e => (SubD.proof_sound h').2 γ e⟩
  | _, _, _, _, .top => ⟨fun _ e => e.elim, fun _ e => e.elim⟩

end Ref

end SSA.Interpreted
