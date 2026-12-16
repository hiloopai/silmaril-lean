module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Collect
public import Silmaril.SSA.BasePreservation.FixBeta.Thms
public import Silmaril.SSA.BasePreservation.Tightening.Thms

/-! Separate the first round by factoring a stoup substitution. The
other component of the label pair already checks every recursive call. -/

public section
namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure BaseStructure.Standard FixBeta Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}

local notation "E" => HeapTypicality.effects N

theorem of_unfold (d : On S E NoInv (.lab m L (unfoldOnce s t) M)) : Ranked S m L s t M := by
  obtain ⟨J, a, b⟩ := Expansion.factor_lab d
  cases J with
  | prod K X =>
    obtain ⟨ds, df⟩ := pair_typing (heap_structural N).some a
    exact restrict (prepend (of_loop df) (erase ds) (erase b)) (fun γ x => by rw [LTyR.at_set])

theorem of_ranked (c : Ranked S m L s t M) (d : Der S E (.lab .part L (unfoldOnce s t) M)) :
    Der S E (.lab m L (.fix s t) M) ∧ Der S E (.eqLab L (.fix s t) (unfoldOnce s t) M) := by
  have a := Der.narrowLab (toDer (check c)) (SubD.seq L .none)
  rw [seq_none] at a
  have e := Der.fixBeta (toMode_lab a (Mode.Below.part _)) (.subLab d (SubD.set_none M))
  have q := Der.effEqLab e rfl (LTyR.set_set M .none .none)
  exact ⟨.eqEffectLab a (LTyR.set_set M .none .none) q d, q⟩

theorem fold (d : On S E NoInv (.lab m L (unfoldOnce s t) M)) :
    Der S E (.lab m L (.fix s t) M) ∧ Der S E (.eqLab L (.fix s t) (unfoldOnce s t) M) :=
  of_ranked (of_unfold d) (toMode_lab (toDer d) (Mode.Below.part _))

theorem real_fold {u : Lbl sig Γ l k} (eq : unfoldOnce s t = embed (model N) u)
    (d : Proven (.lab m L (unfoldOnce s t) M)) :
    Proven (.lab m L (.fix s t) M) ∧ Proven (.eqLab L (.fix s t) (unfoldOnce s t) M) := by
  have h := Tightening.regular_lab (eq ▸ d)
  rw [← eq] at h
  have c := of_unfold (mono h fun _ b => b.1.1)
  exact of_ranked (restrict c (fun γ x => by rw [LTyR.at_set])) (toMode_lab d (Mode.Below.part _))

end SSA.BasePreservation.FoldLoop.Proofs
