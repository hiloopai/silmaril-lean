module

public import Silmaril.Proofs.SSA.HavocResponse.Laws
public import Silmaril.Proofs.SSA.HavocResponse.Substitution

/-! # Preservation of the entire standard heap table and both concurrent law flags -/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ}
  {s t : CTm (thr 𝔸) Γ k .reg} {b : Bool}

private theorem reset_cell (l : Tm sig .pure Γ (.base .loc)) (r : CTm T Γ k .reg) :
    reset (ptAny l) r = CTm.havoc (ptAny l) r := by
  unfold reset
  rw [selected_cell l (entails_refl _)]
  rfl

private theorem refill_pt (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val)) :
    refill .unit (pt (𝔸 := 𝔸) l w).wk (Γ := .unit :: Γ) = (pt l w).wk := by
  change (selected (pt l w)).wk = _
  rw [selected_cell l (fun γ _ hp => ⟨(I).val w γ, hp⟩)]

theorem table (h : ax 𝔸 L s t P) : ax 𝔸 L (interpret s) (interpret t) P := by
  cases h <;> simp only [interpret, interpret_havoc, reset_cell, interpret_ren,
    CTm.subst₁, interpret_subst]
  case read => apply ax.read; assumption
  case writeSame => apply ax.writeSame; assumption
  case writeWrite => exact .writeWrite _ _ _ _
  case allocWrite => exact .allocWrite _ _ _
  case allocFree => exact .allocFree _ _
  case writeFree => exact .writeFree _ _ _
  case commute f g v u e e' r sub => exact .commute f g v u e e' _ sub
  case allocNew => rw [refill_pt]; exact .allocNew _ _
  case freeExhale => exact .freeExhale _ _
  case readObserve => exact .readObserve _ _
  case writeHavoc => exact .writeHavoc _ _ _
  case havocFree => exact .havocFree _ _

/-- In the target calculus every table entry is established by agreement
of tree prefixes. The source table is always exactly `Std.ax`. -/
abbrev verified (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : CAx (thr 𝔸) :=
  fun _ s t P => AgreeAt s t P

theorem laws {Ty Ty' : CJudg T (eff 𝔸) → Prop} (map : ∀ j, Ty j → Ty' (judgment j))
    (h : CLaw (eff 𝔸) (ax 𝔸) Ty b L s t P) :
    CLaw (eff 𝔸) (verified 𝔸) Ty' b L (interpret s) (interpret t) P := by
  induction h <;> simp only [interpret, interpret_havoc, interpret_ren,
    CTm.subst₁, interpret_subst, refill_ren]
  case ax h => exact .ax (agreeAt_ax (table h))
  case observe e r a b => exact .observe e _ a b
  case exhaleWeaken e r a b => exact .exhaleWeaken e _ a b
  case newDiscard => exact .newDiscard _
  case inhaleInhale => exact .inhaleInhale _
  case exhaleExhale r a b => exact .exhaleExhale _ a b
  case newCommOp => exact .newCommOp _
  case newCommInhale => exact .newCommInhale _
  case newCommExhale r a => exact .newCommExhale _ a
  case newCommObserve r a => exact .newCommObserve _ a
  case newCommNew => exact .newCommNew _
  case inhaleExhale r hav hd =>
    rw [available hav]
    exact .inhaleExhale _ hav hd
  case newInhaleExhale r hav hd => exact .ax (agree_fresh _ hav hd _)
  case newInhale r surj => exact .newInhale _ surj
  case havocIdem r hd => exact .ax (agree_reset _ _ (entails_refl _) hd _)
  case havocAbsorb r sub hd => exact .ax (agree_reset _ _ sub hd _)
  case discard r hc ro => exact .discard _ (map _ hc) ro
  case duplicate r hc ro => exact .duplicate _ (map _ hc) ro
  case commuteRo r hc ro hd ro' => exact .commuteRo _ (map _ hc) ro (map _ hd) ro'
  case forkJoin => exact .forkJoin _ _ _ _
  case forkFork => exact .forkFork _ _ _ _ _ _ _
  case forkFirst d r loc hc => exact .forkFirst _ _ _ _ ((local_iff _).mpr loc) (map _ hc)
  case forkPast r loc hd => exact .forkPast _ _ _ _ ((local_iff _).mpr loc) (map _ hd)
  case joinJoin => exact .joinJoin _ _ _
  case detachFork => exact .detachFork _ _ _ _ _
  case detachJoin => exact .detachJoin _ _ _
  case detachDetach => exact .detachDetach _ _ _
  case detachNewlock => exact .detachNewlock _ _ _
  case detachAcquire => exact .detachAcquire _ _ _
  case detachRelease => exact .detachRelease _ _ _
  case detachDestroy => exact .detachDestroy _ _ _
  case newlockDestroy => exact .newlockDestroy _ _
  case acquireRelease => exact .acquireRelease _ _ _
  case acquireAcquire => exact .acquireAcquire _ _ _

end SSA.HavocResponse.Proofs
