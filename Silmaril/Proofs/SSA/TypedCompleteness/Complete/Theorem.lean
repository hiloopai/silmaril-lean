module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Compare
public import Silmaril.Proofs.SSA.TypedCompleteness.Permissive.Transport

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open Reserve (Prepared)
open Reserve.Proofs (Eql safe_l out)
open Silmaril.SSA.AssertionCompleteness (heapStraight)
open Existing.Proofs (sound)

variable {P : Assn (model N) Γ}

theorem exactC2 : Core.ExactC2 N := by
  intro Γ A d n e m P r s hr hs hp he
  obtain ⟨u, hu, eu⟩ := Reserve.prepare (Direct.grow hr le_rfl (le_max_left n m)) hp
    (fun γ w hw => (he γ w hw).1)
  obtain ⟨v, hv, ev⟩ := Reserve.prepare (Direct.grow hs le_rfl (le_max_right n m)) hp
    (fun γ w hw hf => (he γ w hw).1 ((Machine.out_eq_iff.mp (he γ w hw).2).1.mpr hf))
  refine eu.transReg ((compare hu hv hp ?_).transReg ev.symmReg)
  exact fun γ w hw => (together_iff hu hv).mpr ⟨safe_l eu.symmReg γ w hw,
    (out eu hw).symm.trans ((he γ w hw).2.trans (out ev hw))⟩

theorem typedC2 : TypedC2 N := Core.typedC2_iff_exact.mpr exactC2

variable {l : sig.LTy} {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {ε δ : Fx}

theorem typed_iff (hr : heapStraight r) (hs : heapStraight s)
    (tr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ)) :
    EqReg L (realize (model N) r) (realize (model N) s) P ↔
      Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  ⟨typedC2 L P r s ε δ hr hs tr ts, sound⟩

theorem bare_iff (hr : heapStraight r) (hs : heapStraight s)
    (tr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) ↔
      ∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w := by
  rw [← typed_iff hr hs tr ts, FootprintCompleteness.bare_iff hr hs]
  refine ⟨fun h γ w hw => (h γ w hw).2.2, fun h γ w hw => ?_⟩
  have self := (FootprintCompleteness.bare_iff hr hr).mp (sound tr.reflReg) γ w hw
  exact ⟨self.1, self.2.1, h γ w hw⟩

variable {t u : R N Γ A} {d n e m : ℕ}

theorem permissive_iff (ht : Block A d n t) (hu : Block A e m u) :
    Eql P t u ↔ ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (t.den γ) w ∧
      (model N).M.out (t.den γ) w = (model N).M.out (u.den γ) w := by
  refine ⟨fun eq γ w hw => ⟨safe_l eq γ w hw, out eq hw⟩, fun h => Core.Proofs.reduce ht hu h ?_⟩
  exact fun _ Q hp he => exactC2 Q _ _ (Direct.rename ht Ren.wk) (Direct.rename hu Ren.wk) hp he

theorem named_iff (ht : Block A d n t) (hu : Block A e m u) (hp : Named P)
    {L : LTyR (model N) Γ (.arr A)} :
    EqReg L t u P ↔ Der (specs N) (effects N) (.eqReg L t u P) := by
  refine ⟨fun h => ?_, sound⟩
  cases L
  obtain ⟨r, hr, rfl⟩ := ht.real
  obtain ⟨s, hs, rfl⟩ := hu.real
  have tr := (block_total ht hp ((local_iff_typ ht hp).mpr h.1.typ)).forgetReg
  have ts := (block_total hu hp ((local_iff_typ hu hp).mpr h.2.1.typ)).forgetReg
  exact .effEq ((bare_iff hr hs tr ts).mpr (fun γ w hw => h.2.2 γ w hw _ _ (join_emp w))) rfl

end SSA.TypedCompleteness.Complete.Proofs
