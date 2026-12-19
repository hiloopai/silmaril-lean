module

public import Silmaril.Proofs.SSA.SchedulerRecords.Route
import Silmaril.SSA.RecordEntailment.Thms
import Silmaril.SSA.BasePreservation.RootBeta.Thms
import Silmaril.SSA.ReturningRecords.Scheduler.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
open BasePreservation.Escape
open SepAlg

variable {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {p q : Bool → RTm (model N) Γ l (.lab k)}

/-- Routing needs no heap and can pass even an argument carrying private names. -/
theorem routing {m : Mode} (M : LTyR (model N) Γ k) :
    Proven (.lab m (M.prod M) (realize I (route none k)) (M.set .none)) := by
  induction M with
  | top => exact .top
  | prod X Y hx hy =>
    exact .pair (.sletLab (.pair (.fst (.fst .stoup)) (.fst (.snd .stoup))) hx)
      (.sletLab (.pair (.snd (.fst .stoup)) (.snd (.snd .stoup))) hy)
  | arr A P φ =>
    let T := LTyR.arr A P φ
    let K := (T.prod T).wk (A := A)
    let H := (((specs N).sp .ch).postAt .unit .unit).star P.wk
    let v : Tm sig .pure (.unit :: Bit :: A :: Γ) A := .var (.s (.s .z))
    have useArg {t : RTm I (.unit :: Bit :: A :: Γ) (.prod (.arr A) (.arr A)) (.lab (.arr A))}
        (d : Proven (.lab m K.wk.wk t T.wk.wk.wk)) :
        Proven (.reg m K.wk.wk (.app t v) H.wk Fx.none) := by
      refine .conseq (.app d v (Fx.le_none _)) ?_
      rintro ⟨⟨⟨γ, x⟩, b⟩, z⟩ w ⟨_, f, rfl, hf, j⟩
      rw [join_func j (join_comm (join_emp f))]
      change f ∈ P.sat (γ, (model N).val v (((γ, x), b), z))
      rw [Model.val_var]
      exact hf
    have left := useArg (.fst .stoup)
    have right := useArg (.snd .stoup)
    have body : Proven (.reg m K.wk (realize I (jump A)) H Fx.none) := by
      refine (Der.case (Sg := specs N) (𝓔 := HeapTypicality.effects N) (v := .var .z)
        (ε := Fx.none) (ε' := Fx.none) (P := H) ?_ ?_).subEffectReg (Fx.le_none _)
      · exact left.conseq (fun _ _ h => h.1)
      · exact right.conseq (fun _ _ h => h.1)
    have ask := Der.op (Sg := specs N) (𝓔 := HeapTypicality.effects N) (f := .ch)
      (F := P) (ε := Fx.none) .unit .unit body
    exact .lam ((ask.conseq (P' := P)
      (fun _ w h => ⟨_, w, rfl, h, join_comm (join_emp w)⟩)).subEffectReg (Fx.le_none _))

/-- Change an ordinary caller without weakening either its handler
or an equation about the complete client. -/
theorem recode {j : sig.LTy} {v : RTm I Γ l (.lab j)}
    {x y : Lbl sig Γ j k} {m : Mode} (e : LEqv x y)
    (a : Proven (.lab m L (.slet v (realize I x)) M)) :
    Proven (.eqLab L (.slet v (realize I x)) (.slet v (realize I y)) M) := by
  obtain ⟨T, h, c⟩ := RecordEntailment.split a
  exact h.reflLab.congSletLab (lift e c)

private theorem restrict {J : LTyR (model N) Γ k} (h : ∀ γ x, M.at γ x ⊆ J.at γ x) :
    SubD (J.set .none) (M.set .none) := by
  induction M with
  | top => cases J; exact .top
  | arr => cases J; exact .arr (fun δ => h δ.1 δ.2) (Fx.le_refl _)
  | prod _ _ a b => cases J; exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem sound {j : Site.J N} (h : Proven j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ a => a.elim) h

/-- At a split of *any* typing, either constant reply can reach the
corresponding copy of every admitted input. Only the router is resolved. -/
theorem branches {m : Mode} (d : Proven (.lab m L (choose p) M)) (b : Bool) :
    Proven (.lab .part L (p b) (M.set .none)) := by
  obtain ⟨J, a, h⟩ := RecordEntailment.split d
  cases J with
  | prod X Y =>
    obtain ⟨dx, dy⟩ := BasePreservation.RootBeta.pair_iff.mp a
    have force (c : Bool) :
        Proven (.lab .part ((X.prod Y).set .none) (realize I (route (some c) k)) (M.set .none)) := by
      rw [← resolved]
      exact preserve c h
    have accept {t : Lbl sig Γ (.prod k k) k} (c : Bool) (e : LEqv (route (some c) k) t)
        (γ : (model N).env Γ) (x : (model N).lab k) (w : Heap N) (hw : w ∈ M.at γ x)
        (z : (model N).lab (.prod k k)) (ret : (realize I t).den γ x = Tree.ret z) :
        w ∈ (X.prod Y).at γ z := by
      have ty := validLab_none_iff.mp (sound (force c))
      have eq := (sound (lift e (force c))).2.2
      have ok := (ty γ x).of_agree (eq γ x)
      rw [ret] at ok
      obtain ⟨v, j, hv⟩ := ok.exits (((X.prod Y).set .none).supports_post γ) hw (join_emp w)
        (.ret z w) (Finset.disjoint_empty_left _)
      obtain rfl := join_func j (join_emp v)
      change w ∈ ((X.prod Y).set .none).at γ z at hv
      rwa [LTyR.at_set] at hv
    cases b with
    | false => exact dx.subLab (restrict (fun γ x w hw => accept false (contracts k).1 γ x w hw (.inl x) rfl))
    | true => exact dy.subLab (restrict (fun γ x w hw => accept true (contracts k).2 γ x w hw (.inr x) rfl))

end SSA.SchedulerRecords.Proofs
