module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W}

theorem SubDRev.proof_sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M → L.SubRev M
  | _, _, _, _, .arr h hφ => ⟨fun γ a => h (γ, a), fun _ _ _ => hφ⟩
  | _, _, _, _, .bot h =>
      ⟨fun γ a _ hw => (h (γ, a) hw).elim, fun γ a hne => hne.elim fun _ hw => (h (γ, a) hw).elim⟩
  | _, _, _, _, .prod h h' =>
      ⟨fun γ e =>
        match e with
        | .inl e => (SubDRev.proof_sound h).1 γ e
        | .inr e => (SubDRev.proof_sound h').1 γ e,
      fun γ e =>
        match e with
        | .inl e => (SubDRev.proof_sound h).2 γ e
        | .inr e => (SubDRev.proof_sound h').2 γ e⟩
  | _, _, _, _, .top => ⟨fun _ e => e.elim, fun _ e => e.elim⟩

end Ref

end SSA
