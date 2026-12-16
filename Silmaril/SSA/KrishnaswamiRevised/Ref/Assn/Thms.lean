module

public import Silmaril.SSA.Krishnaswami.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Assn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace LTyR

variable {I : Model 𝔸 S W} {Γ : Ctx S}

/-- `Γ ⊨ L ≤ M`: for every exit, `M @ ε ⊆ L @ ε`, and every predicate of the effect of `M` at the
exit holds of that of `L`, where the assertion of `M` at the exit has a state: an exit that
cannot be entered is above every exit, whatever its effect (note 3.4, (F9)). -/
def SubRev {l : S.LTy} (L M : LTyR I Γ l) : Prop :=
  (∀ γ e, M.at γ e ⊆ L.at γ e) ∧ ∀ γ e, (M.at γ e).Nonempty → (L.fx e).le (M.fx e)

theorem SubRev.refl {l : S.LTy} (L : LTyR I Γ l) : L.SubRev L :=
  ⟨fun _ _ => subset_rfl, fun _ _ _ => Fx.le_refl _⟩

/-- Subtyping with the effects left out. -/
theorem SubRev.set {l : S.LTy} {L M : LTyR I Γ l} (h : L.SubRev M) (δ : Fx) :
    (L.set δ).SubRev (M.set δ) :=
  ⟨fun γ e => by rw [at_set, at_set]; exact h.1 γ e, fun _ e _ => by
    rw [fx_set_apply, fx_set_apply]
    exact Fx.le_refl _⟩

/-- `L ≤ L · δ` -/
theorem sub_seqRev {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) : L.SubRev (L.seq δ) :=
  ⟨fun γ e => by rw [at_seq], fun _ e _ => by
    rw [fx_seq_apply]
    exact Fx.both_le_left _ _⟩

/-- `L ≤ L°`: the effects can be left out. -/
theorem sub_set_noneRev {l : S.LTy} (L : LTyR I Γ l) : L.SubRev (L.set Fx.none) :=
  ⟨fun γ e => by rw [at_set], fun _ e _ => by
    rw [fx_set_apply]
    exact Fx.le_none _⟩

/-- `L^1 ≤ L` -/
theorem set_one_subRev {l : S.LTy} (L : LTyR I Γ l) : (L.set Fx.one).SubRev L :=
  ⟨fun γ e => by rw [at_set], fun _ e _ => by
    rw [fx_set_apply]
    exact Fx.one_le _⟩

end LTyR

end Ref

end SSA
