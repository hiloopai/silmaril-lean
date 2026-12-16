module

public import Silmaril.SSA.ImplementationReset.Recovery.Defs

/-! Undo a typed reset using stoup-let congruence twice. -/

public section

namespace SSA.Ref.ImplementationReset.Recovery.Proofs

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
    {r s : RTm I Γ l .reg} {P : Assn I Γ} {F : Syntax I} {E D : EffAlg I}
    {G : Effects F E D} {U V : Specs I}

private theorem sub_stoup {p} (u : RTm I Γ l p) : u.ssubst .stoup = u := by
  induction u <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

theorem cancel (w : Recoverable V D L r s P) : Der V D (.eqReg L r s P) := by
  cases w with
  | @mk k K z c _ _ _ _ hz hc hzc inverse hr hs hr' hs' eq =>
    have recover {t : RTm I Γ l .reg} {a b : D.E Γ}
        (ht : Der V D (.reg .part L t P a)) (hz' : Der V D (.reg .part K (t.ssubst z) P b)) :
        Der V D (.eqReg L (.slet c (t.ssubst z)) t P) := by
      have outer : Der V D (.eqReg L (.slet c (.slet z t)) (.slet (z.ssubst c) t) P) :=
        .stoupBetaReg (.sletReg hc (.sletReg hz ht)) (.sletReg hzc ht)
      have last : Der V D (.eqReg L (.slet .stoup t) t P) := by
        have typed : Der V D (.reg .part L (t.ssubst .stoup) P a) := by rw [sub_stoup]; exact ht
        simpa only [sub_stoup] using Der.stoupBetaReg (.sletReg .stoup ht) typed
      exact .transReg (.congSletReg (.reflLab hc) (.symmReg (.stoupBetaReg (.sletReg hz ht) hz')))
        (.transReg outer (.transReg (.congSletReg inverse (.reflReg ht)) last))
    exact .transReg (.symmReg (recover hr hr')) (.transReg (.congSletReg (.reflLab hc) eq) (recover hs hs'))

theorem restore (H : Rules G (withoutAxioms U) V) (ax : Images F D U V) : Rules G U V where
  kept := H.kept
  fresh := H.fresh
  typed := H.typed
  logic := H.logic
  ax h σ := (ax h σ).imp_right cancel
  newComm := H.newComm
  thread := H.thread

end SSA.Ref.ImplementationReset.Recovery.Proofs
