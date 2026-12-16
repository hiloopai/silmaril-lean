module

public import Silmaril.SSA.RecordDerivations.Pointwise.Defs
public import Silmaril.Proofs.SSA.RecordDerivations.Logical
import Silmaril.SSA.RuleCorrespondence.Control

/-!
A single stoup let tests the strength of a pointwise induction.
Evaluate the delayed handler by β outside the address binder, using
only the typing already supplied in that context.
-/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref Nom BaseStructure BasePreservation Escape Abstraction RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
    {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}

theorem suspend (d : Proven (.eqReg L r s P)) :
    Outer Suspend (.eqLab L (delay Addr r) (delay Addr s) (.arr Addr P.wk .none)) := by
  have g := weaken_nameFree (heapSubst N) d .unit (fun a => supp_punit a)
  let B := LTyR.arr .unit P.wk .none
  have e : Outer Suspend (.eqLab L (.lam r.wk) (.lam s.wk) B) :=
    .eqLab (X := Outer Suspend) (.inr (.inl rfl)) (.congLam (.eqReg g)) (fun _ a => a)
  have f : Proven (.lab .part B (.lam (.app .stoup .unit)) (.arr Addr P.wk .none)) :=
    .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (.app .stoup .unit (Fx.le_refl _))
  exact .eqLab (X := Outer Suspend) (.inl rfl)
    (.congSletLab e (.eqLab (X := Outer Suspend) (.inr (.inr rfl)) (.reflLab (.lab f)) (fun _ a => a)))
    (fun _ a => a)

private theorem jump {v : Tm sig .pure Γ Addr} (d : Proven (.reg .part L r P Fx.none)) :
    Proven (.eqReg L (.app (delay Addr r) v) r P) := by
  let B := LTyR.arr .unit P.wk .none
  let C := LTyR.arr Addr P.wk .none
  let f := RTm.lam (A := .unit) r.wk
  let u : RTm (model N) Γ (.arr .unit) (.lab (.arr Addr)) := .lam (.app .stoup .unit)
  have df : Proven (.lab .part L f B) :=
    .lam (weaken_nameFree (heapSubst N) d .unit (fun a => supp_punit a))
  have du : Proven (.lab .part B u C) :=
    .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (.app .stoup .unit (Fx.le_refl _))
  have dup : Proven (.lab .part B (.slet .stoup u) C) := .sletLab .stoup du
  have app {k} {K : LTyR (model N) Γ k} {t : RTm (model N) Γ k (.lab (.arr Addr))}
      (dt : Proven (.lab .part K t C)) : Proven (.reg .part K (.app t v) P Fx.none) :=
    .app dt v (Fx.le_refl _)
  have ret : Proven (.reg .part B (.app .stoup .unit) P Fx.none) := .app .stoup .unit (Fx.le_refl _)
  have call : Proven (.reg .part L (.app f .unit) P Fx.none) := .app df .unit (Fx.le_refl _)
  have i : Proven (.eqReg L (.slet f (.app (.slet .stoup u) v)) (.app (delay Addr r) v) P) :=
    .stoupBetaReg (.sletReg df (app dup)) (app (.sletLab df du))
  have j : Proven (.eqReg B (.app (.slet .stoup u) v) (.app u v) P) :=
    .congApp (.stoupBetaLab dup du) (fun _ => rfl)
  have k : Proven (.eqReg B (.app u v) (.app .stoup .unit) P) :=
    .arrBeta (app du) ret
  have m : Proven (.eqReg L (.slet f (.app .stoup .unit)) (.app f .unit) P) :=
    .stoupBetaReg (.sletReg df ret) call
  have n := (RootBeta.ValueStep.contract (.arrow _ .unit) call).2
  rw [RTm.subst₁, wk_eq_subst, subst_subst, Subst.wk_comp_cons,
    RuleCorrespondence.subst_identity, ← wk_eq_subst] at n
  exact i.symmReg.transReg ((df.reflLab.congSletReg (j.transReg k)).transReg (m.transReg n))

private theorem delay_wk (r : RTm (model N) Γ l .reg) :
    (delay Addr r).wk (A := Addr) = delay Addr r.wk := by
  unfold delay
  rw [wk_eq_subst, RTm.subst, RTm.subst, subst_wk, ← wk_eq_subst]
  rfl

private theorem recover_comparison (h : PointwiseDelay N) (d : Proven (.eqReg L r s P))
    (a : Proven (.reg .part (L.wk (A := Addr)) r.wk P.wk Fx.none))
    (b : Proven (.reg .part (L.wk (A := Addr)) s.wk P.wk Fx.none)) :
    Proven (.eqReg (L.wk (A := Addr)) r.wk s.wk P.wk) := by
  have x := jump (v := .var .z) (a.narrowReg (permit _))
  have y := jump (v := .var .z) (b.narrowReg (permit _))
  rw [← delay_wk] at x y
  rcases h (suspend d) a b with f | f
  · rw [f] at x
    exact ChangeExits.region a b (x.symmReg.transReg y)
  · exact ChangeExits.region a b (x.symmReg.transReg (f.transReg y))

theorem pointwise_delay_iff :
    PointwiseDelay N ↔ (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) := by
  constructor
  · intro h
    apply AddressTest.weakening_iff.mpr
    intro s _ _ c a b
    have e := recover_comparison h (AddressTest.before s c a b)
      (a.subEffectReg (Fx.le_none _)) (b.subEffectReg (Fx.le_none _))
    exact e.conseqEq (fun _ _ u => u.1)
  · intro h Γ l L P r s d _ _
    have a := h _ Addr (derive d)
    exact .inr ((Der.congApp (v := .var .z) (v' := .var .z) a (fun _ => rfl)).narrowEq (permit _))

theorem reflect_record {P : Assn (model N) (A :: Γ)} {r s : RTm (model N) (A :: Γ) l .reg} {φ : Fx}
    (d : Outer RecordRule (.eqLab L (.lam r) (.lam s) (.arr A P φ))) :
    Proven (.eqReg L.wk r s P) := by
  obtain ⟨a, b⟩ := presuppose (derive d)
  rcases related d with h | h
  · have eq : RTm.lam r = RTm.lam s := h
    cases eq
    exact (Abstraction.body a).reflReg
  · exact ChangeExits.region (Abstraction.body a) (Abstraction.body b) h

end SSA.RecordDerivations.Proofs
