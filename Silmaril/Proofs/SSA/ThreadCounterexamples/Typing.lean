module

public import Silmaril.SSA.ThreadCounterexamples.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms

/-!
# Derivations in Neel Krishnaswami's concurrent separation logic

New derivations adapted from `Std.prog2_der` and `Std.CDerOn.forkObs`. The lock is held
across a partial join. The relay uses level-ordered joins in either mode.
-/

namespace SSA.ThreadCounterexamples.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Ax : CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

private theorem empty_assn (n : ℕ) :
    (emptyF (𝔸 := 𝔸) (Γ := Γ) n).assn = Assn.emp := fml_emp_assn n

private theorem half_assn : (half (𝔸 := 𝔸)).assn =
    lockA (1/2) half_pos' half_le_one (.var .z) (emptyF 0) :=
  fml_lock_assn _ _ _ _ _ _ _

private theorem level01 : Below 0 ((1 : ℕ) : WithTop ℕ) ∅ :=
  ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩

private theorem levelTop (n : ℕ) : Below n ⊤ ∅ :=
  ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩

public theorem borrower_der (take : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (borrowerType 𝔸) (borrower take) (borrowerPre 𝔸) Fx.none) := by
  unfold borrowerType borrowerPre
  cases take
  · exact CDerOn.exit (fun _ h => h) μ .unit (Fx.one_le _) (fun _ _ h => h)
  refine CDerOn.subEffectReg ok μ (ε := Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one)) ?_ (Fx.le_none _)
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := emptyF 0) (F := Assn.emp)
    (v := .var .z) (m := 1) (O := ∅) (x := 1/2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => level01) ?_) (entails_of_eq (by rw [half_assn, star_emp]))
  refine CDerOn.release ok μ (fun _ _ => thr_noHeld _) ?_
  refine CDerOn.conseq ok μ (P := (Ref.obsA (thr 𝔸) _ 1 ∅).star half.assn)
    (CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) (fun _ _ h => h))
    (entails_of_eq ?_)
  rw [obsA_erase_insert, star_emp, half_assn]

private noncomputable def parentFrame : CAssn (thr 𝔸) [.base .lck] :=
  (Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
    (heldA (1/2) half_pos' half_le_one (.var .z) (emptyF 0))

private def tailFx := Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly Fx.one))

private theorem parent_der :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg .part (returns 𝔸 .unit).wk.wk parent
        ((handle (.var .z) half.wk).star parentFrame.wk) tailFx) := by
  unfold parent parentFrame returns root tailFx
  refine CDerOn.join ok ?_
  refine CDerOn.conseq ok .part (CDerOn.release ok .part (R := emptyF 0)
    (F := half.wk.assn) (v := .var (.s .z)) (m := ⊤) (O := insert 0 ∅)
    (x := 1/2) (hx := half_pos') (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by rw [wk_star, obsA_wk, cellA_wk, empty_assn, star_emp, star_comm]; rfl))
  refine CDerOn.conseq ok .part (CDerOn.destroy ok .part (R := emptyF 0)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) (v := .var (.s .z)) ?_) (entails_of_eq ?_)
  · refine CDerOn.exit (fun _ h => h) .part .unit (Fx.le_refl _) ?_
    rw [empty_assn, emp_star]
    exact fun _ _ h => ⟨_, emp, h, rfl, join_emp _⟩
  · show ((Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
    rw [obsA_erase_insert, assn_wk, half_assn, cellA_wk, lockA_half, star_assoc, star_comm]
    rfl

public theorem shared_der (take : Bool) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg .part (returns 𝔸 .unit) (shared take) (root 𝔸 []) Fx.none) := by
  unfold shared returns root
  refine CDerOn.subEffectReg ok .part (ε := Fx.both Fx.nbOnly
    (Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both Fx.none tailFx)))) ?_ (Fx.le_none _)
  refine CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := emptyF 0)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) (fun _ => thr_precise _) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by rw [empty_assn, emp_star]))
  refine CDerOn.conseq ok .part (CDerOn.acquire ok .part (R := emptyF 0)
    (F := half.assn) (v := .var .z) (m := ⊤) (O := ∅) (x := 1/2)
    (hx := half_pos') (hx' := half_le_one) (fun _ => levelTop _) ?_)
    (entails_of_eq (by rw [lockA_half, obsA_wk, half_assn, star_comm, ← star_assoc]; rfl))
  refine CDerOn.conseq ok .part (CDerOn.forkObs (fun _ h => h) .part (P := half) (Q := half)
    (F := parentFrame)
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) (borrower_der take .part) parent_der)
    (entails_of_eq (by rw [empty_assn, star_emp, star_comm]; rfl))

private theorem finish_der (x b : Var Γ (.base .tid)) (n : ℕ) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (.reg μ
      (.arr idsTy ((root 𝔸 _).star Assn.emp) Fx.one)
      (finish x b) ((handle (.var x) (emptyF n)).star (root 𝔸 Γ)) Fx.none) := by
  unfold finish root
  refine CDerOn.subEffectReg ok μ (ε := Fx.both Fx.none Fx.one) ?_ (Fx.le_none _)
  refine CDerOn.conseq ok μ (CDerOn.joinObs (fun _ h => h) μ (Q := emptyF n)
    (F := Assn.emp) (v := .var x) (m := ⊤) (O := ∅) (levelTop _) ?_)
    (entails_of_eq (by rw [star_emp, star_comm]))
  refine CDerOn.exit (fun _ h => h) μ _ (Fx.le_refl _) ?_
  rw [empty_assn, star_emp]
  exact fun _ _ h => h

private theorem handle_assn : (firstHandle (𝔸 := 𝔸)).assn = handle (.var .z) (emptyF 0) :=
  fml_hdl_assn _ _ _ _

public theorem relay_der (proxy : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (.reg μ (returns 𝔸 idsTy).wk
      (relay proxy) (relayPre 𝔸) Fx.none) := by
  unfold relayPre
  cases proxy
  · rw [handle_assn]
    exact finish_der .z .z 0 μ
  refine CDerOn.subEffectReg ok μ
    (ε := Fx.both Fx.nbOnly (Fx.both (Fx.both Fx.none Fx.one) Fx.none)) ?_ (Fx.le_none _)
  refine CDerOn.forkObs (fun _ h => h) μ (P := firstHandle) (Q := emptyF 1) (φ := Fx.one)
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ (finish_der .z (.s .z) 1 μ)
  refine CDerOn.conseq ok μ (CDerOn.joinObs (fun _ h => h) μ (Q := emptyF 0)
    (F := Assn.emp) (v := .var .z) (m := 1) (O := ∅) level01 ?_)
    (entails_of_eq (by rw [star_emp, handle_assn]; rfl))
  refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ?_
  rw [assn_wk, empty_assn 1, wk_emp, empty_assn 0, star_emp]
  exact fun _ _ h => h

public theorem ids_der (proxy : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (returns 𝔸 idsTy) (ids proxy) (root 𝔸 []) Fx.none) := by
  unfold ids
  refine CDerOn.subEffectReg ok μ (ε := Fx.both Fx.nbOnly (Fx.both Fx.one Fx.none)) ?_ (Fx.le_none _)
  refine CDerOn.conseq ok μ (CDerOn.forkObs (fun _ h => h) μ (P := emptyF 0)
    (Q := emptyF 0) (F := root 𝔸 []) (φ := Fx.one)
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ ?_)
    (entails_of_eq (by rw [empty_assn, emp_star]))
  · exact CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) (fun _ _ h => h)
  · refine CDerOn.conseq ok μ (relay_der proxy μ) (entails_of_eq ?_)
    rw [relayPre, handle_assn]
    rfl

/-! Context judgments use the partial fork rule, which accepts any final
obligation token. The examples return their initial tokens. -/

public theorem sharedCtx_der :
    CCtxDer (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (borrowerType 𝔸) (borrowerPre 𝔸)
      (.reg (returns 𝔸 .unit) sharedCtx (root 𝔸 [])) := by
  unfold sharedCtx root
  refine CCtxDer.conseq (CCtxDer.newlock (F := Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (fun _ => thr_precise _) ?_) (entails_of_eq (by rw [empty_assn, emp_star]))
  refine CCtxDer.conseq (CCtxDer.acquire (R₀ := emptyF 0)
    (F := half.assn) (v := .var .z) (m := ⊤) (O := ∅) (x := 1/2)
    (hx := half_pos') (hx' := half_le_one) ?_)
    (entails_of_eq (by rw [lockA_half, obsA_wk, half_assn, star_comm, ← star_assoc]; rfl))
  refine CCtxDer.conseq (CCtxDer.forkL (F := parentFrame) (φ := Fx.one)
    (fun _ => thr_precise _) ?_ parent_der)
    (entails_of_eq (by rw [empty_assn, star_emp, star_comm]; rfl))
  refine CCtxDer.narrowReg CCtxDer.hole (SubD.arr ?_ (Fx.le_refl _))
  exact star_mono (fun _ _ h => ⟨h.1, by rw [h.2]; exact Obs.noConfusion⟩) (entails_refl _)

public theorem idsCtx_der :
    CCtxDer (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (returns 𝔸 idsTy).wk (relayPre 𝔸)
      (.reg (returns 𝔸 idsTy) idsCtx (root 𝔸 [])) := by
  unfold idsCtx
  refine CCtxDer.conseq (CCtxDer.forkR (F := root 𝔸 []) (φ := Fx.one) (ε := Fx.one)
    (fun _ => thr_precise _) ?_ ?_) (entails_of_eq (by rw [empty_assn, emp_star]))
  · refine CDerOn.exit (fun _ h => h) .part .unit (Fx.le_refl _) ?_
    rw [assn_wk, empty_assn, wk_emp, star_emp, star_emp]
    exact fun _ _ h => ⟨h.1, by rw [h.2]; exact Obs.noConfusion⟩
  · refine CCtxDer.conseq CCtxDer.hole (entails_of_eq ?_)
    rw [relayPre, handle_assn]
    rfl

end SSA.ThreadCounterexamples.Proofs
