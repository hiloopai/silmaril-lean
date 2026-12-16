module

public import Silmaril.SSA.MorphismCompleteness.Thms
public import Silmaril.SSA.AllocationFreshness.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/-!
# The typing premise of Neel Krishnaswami's (Ext) on the standard heap

New consequences of the allocation bound and the sequential S8 theorem.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Proofs

open _root_.SSA Ref Std AllocationFreshness
open AssertionCompleteness (realize)
open HeapTypicality (effects)
open Conservativity.Sequential (embed)
open RestrictiveExits.Sequential (Admits)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {E : EffAlg (model N)} {sg : Specs (model N)} {L : LTyR (model N) Γ l}
    {P : Assn (model N) Γ} {r s : Reg sig Γ l}

/-- S8's specification-based backwards calculation, applied independently to
both programs, gives the exact extra conditions on a valid real equation. -/
theorem standard_iff :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P ↔
      (∃ B, Admits (specs N) B L (embed (model N) r) P) ∧
      (∃ B, Admits (specs N) B L (embed (model N) s) P) ∧
      EqReg L (embed (model N) r) (embed (model N) s) P := by
  rw [extReg_iff (Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim))]
  exact and_congr RestrictiveExits.Sequential.reg_iff
    (and_congr RestrictiveExits.Sequential.reg_iff Iff.rfl)

/-- A single typing suffices if there is already an unrefined equation.
Here S8 even gives the original derivation without (Ext). -/
theorem standard_of_LEqv (eq : LEqv r s) (d : Typed (specs N) E L (embed (model N) r) P) :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P := by
  have src : RestrictiveExits.Sequential.Typed (specs N) E .part L r P := d
  obtain ⟨B, h⟩ := RestrictiveExits.Sequential.admits src
  exact standard_iff.mpr ⟨⟨B, h⟩, ⟨B, (RestrictiveExits.Sequential.admits_iff eq).mp h⟩,
    Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ a => a.elim)
      (RestrictiveExits.Sequential.lift_heap eq src)⟩

private def TypingBound : Judg (model N) E → Prop
  | .reg _ L t P _ => ∀ {Δ} (σ : Subst _ Δ), Bounded (L.substS σ) (t.subst σ) (P.substS σ)
  | _ => True

private theorem typing_invariant (hs : sg.sp .alloc = allocSpec)
    (sound : ∀ {j}, Der sg E j → j.Valid) {j} (d : Der sg E j) : TypingBound j := by
  induction d with
  | op v e d _ =>
    intro Δ σ
    have hd := ((sound d).substS σ.lift).typ
    rw [LTyR.substS_wk, Assn.substS_star, Spec.postAt_substS, Assn.substS_wk] at hd
    rw [Assn.substS_star, Spec.preAt_substS]
    exact action hs _ _ _ _ (fun γ w hw => hd γ w hw.1)
  | opFresh v e _ d _ =>
    intro Δ σ
    have hd := ((sound d).substS σ.lift).typ
    rw [LTyR.substS_wk, Assn.substS_and, Assn.substS_star, Spec.postAt_substS, Assn.substS_wk] at hd
    rw [Assn.substS_star, Spec.preAt_substS]
    exact action hs _ _ _ _ (fun γ w hw => hd γ w ⟨hw.1, Assn.fresh_substS σ γ hw.2⟩)
  | conseq _ h ih => exact fun σ => mono (ih σ) (fun _ => h _) (fun _ _ => Set.Subset.rfl)
  | narrowReg _ h ih => exact fun σ => mono (ih σ) (fun _ => Set.Subset.rfl) (h.substS σ).sound.1
  | or _ _ ih ih' =>
    intro Δ σ
    rw [Assn.substS_or]
    exact union (ih σ) (ih' σ)
  | exReg _ ih =>
    intro Δ σ
    rw [Assn.substS_ex]
    apply hide
    rw [← LTyR.substS_wk, ← BaseStructure.subst_wk]
    exact ih σ.lift
  | bot => exact fun _ _ _ _ _ _ => ⟨0, fun _ _ h => h.elim⟩
  | frameReg _ F ih =>
    intro Δ σ
    rw [LTyR.substS_star, Assn.substS_star]
    exact frame (ih σ) (F.substS σ)
  | subEffectReg _ _ ih => exact ih
  | eqEffectReg _ _ _ ih _ _ => exact ih
  | thenReg _ δ ih =>
    intro Δ σ
    rw [LTyR.substS_seq]
    exact mono (ih σ) (fun _ => Set.Subset.rfl) (fun γ a => by rw [LTyR.at_seq])
  | roInv d hr F' F δ _ =>
    intro Δ σ
    rw [LTyR.substS_seq, LTyR.substS_star, LTyR.substS_and, Assn.substS_star, Assn.substS_and]
    exact read_only ((sound d).substS σ) hr (F'.substS σ) (F.substS σ) (E.fx δ)
  | forgetReg _ ih => exact ih
  | app | let_ | letpair | case | abort | sletReg | inhale | exhale | observe | new
  | par | inhaleTotal | refillTotal | newInhaleTotal => intro Δ σ v r eq; cases eq
  | _ => exact True.intro


/-- Identity substitution on the port's refined syntax, including ghost operations. -/
theorem subst_id {W : Type} [NomSepAlg N W] {S : Sig} {I : Model N S W}
    {Δ : Ctx S} {k : S.LTy} {p : S.CTy} (t : RTm I Δ k p) :
    t.subst (Subst.id Δ) = t := by
  induction t <;> simp only [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id, *]

/-- The proof invariant survives arbitrary value substitutions, even when
support shrinks and the effect algebra has no substitution operation. -/
theorem typing_bound_subst (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    {m : Mode} {ε : E.E Γ} {t : RTm (model N) Γ l .reg} (d : Der sg E (.reg m L t P ε))
    {Δ} (σ : Subst Γ Δ) : Bounded (L.substS σ) (t.subst σ) (P.substS σ) := by
  exact typing_invariant hs sound d σ

/-- Unlike the bound on *equations*, the bound on *typings* survives any
sound equation table. In particular entries need no exception bound. -/
theorem typing_bound (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    {m : Mode} {ε : E.E Γ} {t : RTm (model N) Γ l .reg} (d : Der sg E (.reg m L t P ε)) :
    Bounded L t P := by
  simpa only [LTyR.substS_id, subst_id, Assn.substS_id] using typing_bound_subst hs sound d (Subst.id Γ)

/-- Even access to any sound region equations during typing cannot give
the missing typing at this exit. The allocation specification is fixed. -/
theorem no_final_ext (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    (γ : (model N).env Γ) {φ : Fx} {t : RTm (model N) Γ (.arr (.base .loc)) .reg} :
    ¬ ExtReg sg E (.arr _ unreferenced φ) (realize (model N) direct) t .top := by
  intro h
  exact not_uniform γ (direct_uniform (typing_bound hs sound h.left.choose_spec))

/-- For the original specifications neither an original proof nor a final
application of (Ext) suffices, even with the full semantic oracle. -/
theorem standard_gap (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ (Der (specs N) E (.eqReg L r s .top) ∨ ExtReg (specs N) E L r s .top) := by
  obtain ⟨v, no⟩ := counterexample E
  exact ⟨v, fun h => h.elim no (fun ext => not_typable (Γ := []) () ext.left.choose_spec)⟩

end Silmaril.SSA.MorphismCompleteness.Proofs
