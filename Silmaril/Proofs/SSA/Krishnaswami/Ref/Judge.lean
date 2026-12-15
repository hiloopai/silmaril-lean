module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W}

theorem SubD.proof_sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M → L.Sub M
  | _, _, _, _, .arr h hφ => ⟨fun γ a => h (γ, a), fun _ => hφ⟩
  | _, _, _, _, .prod h h' =>
      ⟨fun γ e =>
        match e with
        | .inl e => (SubD.proof_sound h).1 γ e
        | .inr e => (SubD.proof_sound h').1 γ e,
      fun e =>
        match e with
        | .inl e => (SubD.proof_sound h).2 e
        | .inr e => (SubD.proof_sound h').2 e⟩
  | _, _, _, _, .top => ⟨fun _ e => e.elim, fun e => e.elim⟩

end Ref

end SSA
