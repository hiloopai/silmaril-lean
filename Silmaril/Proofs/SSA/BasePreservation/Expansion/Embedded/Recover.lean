module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.BasePreservation.Real.Thms

/-! Recover erased effects through S8 on real code. -/

public section

namespace SSA.BasePreservation.Expansion.Proofs

open Nom Ref BaseStructure Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {X : S.CTy}

private theorem move {r s : RTm I Γ l X} {μ ν : Mode}
    (h : Extract μ r s) (v : LTm S Γ l X) (e : embed I v = s) : Extract ν r s := by
  induction h
  case same => exact .same _
  case bind => exact .bind _ _ (by assumption)
  all_goals cases v <;> simp only [embed] at e <;> cases e
  case fst.fst ih => exact .fst (ih _ rfl)
  case snd.snd ih => exact .snd (ih _ rfl)
  case lam.lam ih => exact .lam (ih _ rfl)
  case app.app ih => exact .app _ (ih _ rfl)
  case let_.let_ ih => exact .let_ _ (ih _ rfl)
  case letpair.letpair ih => exact .letpair _ (ih _ rfl)
  case op.op ih => exact .op _ _ (ih _ rfl)
  case pair.pair i _ j => exact .pair (i _ rfl) (j _ rfl)
  case fix.fix i _ j => exact .fix (i _ rfl) (j _ rfl)
  case slet.slet i _ j => exact .slet (i _ rfl) (j _ rfl)
  case case.case i _ j => exact .case _ (i _ rfl) (j _ rfl)

theorem at_mode {r : RTm I Γ l X} {v : LTm S Γ l X} {μ : Mode}
    (h : Extract μ r (embed I v)) (ν : Mode) : Extract ν r (embed I v) :=
  move h v rfl

open SSA.Std Silmaril.SSA.RestrictiveExits.Sequential

variable {Δ : Ctx sig} {j k : sig.LTy} {u : Reg sig Δ j} {s : RTm (model N) Δ j .reg}
  {v : Lbl sig Δ j k} {t : RTm (model N) Δ j (.lab k)} {μ m : Mode}
  {L : LTyR (model N) Δ j} {M : LTyR (model N) Δ k} {P : Assn (model N) Δ} {ε : Fx}

theorem real_reg (h : Extract μ s (embed (model N) u))
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.reg m L s P ε)) :
    Der (specs N) (HeapTypicality.effects N) (.reg m L (embed (model N) u) P ε) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg L s (embed (model N) u) P) := by
  obtain ⟨_, e, rfl⟩ := h.contract.reflect
  have ht := (at_mode h m).loose_reg (Mode.Below.refl m) d
  obtain ⟨eq, typ⟩ := rewrite_reg e.symm (toDer d) ht
  exact ⟨typ, eq⟩

theorem real_lab (h : Extract μ t (embed (model N) v))
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.lab m L t M)) :
    Der (specs N) (HeapTypicality.effects N) (.lab m L (embed (model N) v) M) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqLab L t (embed (model N) v) M) := by
  obtain ⟨z, e, rfl⟩ := h.contract.reflect
  have ht := (at_mode h m).loose_lab (Mode.Below.refl m) d
  have eq := lift_heap e.symm (show Typed (specs N) (HeapTypicality.effects N) m L z M from toDer d)
  exact ⟨relabel eq (LTyR.set_set _ _ _) (toDer d) ht, eq⟩

end SSA.BasePreservation.Expansion.Proofs
