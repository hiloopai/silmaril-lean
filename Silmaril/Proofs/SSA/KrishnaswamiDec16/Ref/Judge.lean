module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Judge.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : ModelD16 𝔸 S W}

theorem SubDD16.proof_sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M → L.Sub M
  | _, _, _, _, .arr h hφ => ⟨fun γ a => h (γ, a), fun _ _ _ => hφ⟩
  | _, _, _, _, .bot h =>
      ⟨fun γ a _ hw => (h (γ, a) hw).elim, fun γ a hne => hne.elim fun _ hw => (h (γ, a) hw).elim⟩
  | _, _, _, _, .prod h h' =>
      ⟨fun γ e =>
        match e with
        | .inl e => (SubDD16.proof_sound h).1 γ e
        | .inr e => (SubDD16.proof_sound h').1 γ e,
      fun γ e =>
        match e with
        | .inl e => (SubDD16.proof_sound h).2 γ e
        | .inr e => (SubDD16.proof_sound h').2 γ e⟩
  | _, _, _, _, .top => ⟨fun _ e => e.elim, fun _ e => e.elim⟩

end Ref

end SSA
