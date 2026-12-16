module

public import Silmaril.Proofs.SSA.TypedCompleteness.Permissive.Transport
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Outcomes

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Permissive.Proofs

open Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {P : Assn (model N) Γ} {ε δ : Fx}

private theorem loose (L : LTyR (model N) Γ (.arr A)) : SubD (.arr A .top .one) L := by
  cases L
  exact .arr (fun _ _ _ => trivial) (Fx.one_le _)

theorem change_exits {L K : LTyR (model N) Γ l} {r s : Reg sig Γ l}
    (hr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (hs : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ))
    (eq : Der (specs N) (effects N) (.eqReg K (realize (model N) r) (realize (model N) s) P)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  (encode_iff hr hs).mp (restore (encode_typing hr) (encode_typing hs)
    ((encode_equation eq).narrowEq (loose _)))

theorem typedC2_iff_freePost : TypedC2 N ↔ FreePost N := by
  refine ⟨fun h _ _ P => h _ P, fun h => typedC2_iff_singleExit.mpr ?_⟩
  intro Γ A U P r s ε δ hr hs tr ts he
  have pr := tr.narrowReg (loose _)
  have ps := ts.narrowReg (loose _)
  have ar := Existing.Proofs.sound pr.reflReg
  have as' := Existing.Proofs.sound ps.reflReg
  exact restore tr ts (h P r s ε δ hr hs pr ps ⟨ar.1, as'.1, he.2.2⟩)

theorem failure_iff : ¬ TypedC2 N ↔
    ∃ (Γ : Ctx sig) (A : sig.Ty) (P : Assn (model N) Γ) (r s : Reg sig Γ (.arr A)),
      heapStraight r ∧ heapStraight s ∧ ¬ Existing.existing r ∧
      Der (specs N) (effects N) (.reg .part (.arr A .top .one) (realize (model N) r) P Fx.none) ∧
      Der (specs N) (effects N) (.reg .part (.arr A .top .one) (realize (model N) s) P Fx.none) ∧
      (∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) ∧
      ¬ Der (specs N) (effects N) (.eqReg (.arr A .top .one) (realize (model N) r) (realize (model N) s) P) := by
  rw [Existing.failure_iff]
  constructor
  · rintro ⟨Γ, A, U, P, r, s, hr, hs, ha, tr, ts, he, hn⟩
    exact ⟨Γ, A, P, r, s, hr, hs, ha, tr.narrowReg (loose _), ts.narrowReg (loose _), he,
      fun e => hn (restore tr ts e)⟩
  · rintro ⟨Γ, A, P, r, s, h⟩
    exact ⟨Γ, A, .top, P, r, s, h⟩

open FootprintCompleteness

theorem based {U : Assn (model N) (A :: Γ)} {r s : Reg sig Γ (.arr A)} {φ : Fx} {d n e m k : ℕ}
    (hr : Block A d n (realize (model N) r)) (hs : Block A e m (realize (model N) s))
    (hp : Based k P) (hb : OneLive n (realize (model N) r) (small k P))
    (tr : Der (specs N) (effects N) (.reg .part (.arr A U φ) (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part (.arr A U φ) (realize (model N) s) P δ))
    (h : ∀ γ w, w ∈ (small k P).sat γ →
      (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) (realize (model N) r) (realize (model N) s) P) := by
  have hc : Named (small k P) := named_iff_bounded.mpr ⟨k, fun _ _ hw => hw.2⟩
  have dt := tr.conseq (P' := small k P) (fun _ _ hw => hw.1)
  have post := (local_iff_typ hr hc).mpr (Existing.Proofs.sound dt).typ
  have eq := HeapTypicality.complete (φ := φ) hr hs hc hb post h
  exact change_exits tr ts ((eq.frameEq .top).conseqEq hp)

end SSA.TypedCompleteness.Permissive.Proofs
