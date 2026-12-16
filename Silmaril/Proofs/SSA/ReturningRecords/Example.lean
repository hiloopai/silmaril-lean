module

public import Silmaril.SSA.ReturningRecords.Example.Defs
public import Silmaril.SSA.ReturningRecords.Thms

/-! Check the public API on a recursive jump carrying a fresh address. -/

public section
namespace SSA.ReturningRecords.Example.Proofs

open SSA.Std Ref HeapTypicality Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "I" => model N
local notation "D" => Der (specs N) (effects N)

private noncomputable abbrev allInputs (Γ : Ctx sig) : LTyR I Γ K := .arr Loc .top .none

private theorem alloc {l : sig.LTy} {L : LTyR I Γ l} {μ : Mode}
    {s : RTm I (Loc :: Loc :: Γ) l (.lab K)}
    (h : D (.lab μ L.wk.wk s (allInputs _))) :
    D (.lab μ L (.lam (.op .alloc (.pop (S := sig) .ptr (.var .z)) (.app s (.var .z)))) (allInputs _)) := by
  let v : Tm sig .pure (Loc :: Γ) (.base .val) := .pop (S := sig) .ptr (.var .z)
  have j : D (.reg μ L.wk.wk (.app s (.var .z))
      ((((specs N).sp .alloc).postAt v .unit).star (Assn.top (Γ := Loc :: Γ)).wk) Fx.none) :=
    .conseq (.app h (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have d := Der.op (Sg := specs N) (𝓔 := effects N) (f := .alloc) (F := .top) (ε := Fx.none) v .unit j
  have e := d.conseq (P' := .top) (fun _ w _ => ⟨_, w, rfl, trivial, SepAlg.join_comm (SepAlg.join_emp w)⟩)
  exact .lam (e.subEffectReg (Fx.le_none _))

private theorem dir : D (.lab .tot (allInputs Γ) (realize I direct) (allInputs Γ)) :=
  alloc .stoup

private theorem recurs : D (.lab .part (allInputs Γ) (realize I loop) (allInputs Γ)) := by
  let U := allInputs (N := N) Γ
  have h : D (.lab .part (.prod U (.prod U U)) (realize I body) (.prod U U)) :=
    .pair (alloc (.snd (.snd .stoup))) (.fst .stoup)
  exact .fst (.fix .stoup h)

private theorem trees (γ : (model N).env Γ) (x : N) :
    (realize I loop).den γ x = (realize I direct).den γ x := by
  let c := (realize I body).den γ
  have last (a : N) : Tree.dagger c (.inr a) = Tree.ret a := by
    rw [Tree.dagger_fix]
    simp only [c, body, realize, RTm.den, Tree.ret_bind, Sum.elim_inl]
  rw [loop, realize, RTm.den, realize, RTm.den]
  change Tree.bind (Tree.dagger c (.inl x)) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_fix]
  simp only [c, body, direct, realize, RTm.den, Model.val_var, Tree.bind_assoc, Tree.ret_bind, Sum.elim_inr]
  congr 1
  funext a
  simpa only [c, body, realize, RTm.den, Model.val_var, Model.var] using last a

theorem returning (P : Assn I (Loc :: Γ)) : ReturnsOn loop (.arr Loc P .none) := by
  have d := dir.subLab (M' := .arr Loc P .none) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  intro γ x h
  rw [trees]
  exact returns_of_total d γ x h

theorem equation (P : Assn I (Loc :: Γ)) :
    BaseRuleRepair.TypedEquation (specs N) (effects N) (.arr Loc .top .none)
      (realize I loop) (realize I direct) (.arr Loc P .none) := by
  have h : SubD (allInputs Γ) (.arr Loc P .none) := .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  have a := recurs.subLab h
  have b := dir.forgetLab.subLab h
  refine ⟨a, b, (label_iff ?_ ?_ (returning P) a b).mpr ?_⟩
  · simp [HeapProgram, loop, body, fragment]
  · simp [HeapProgram, direct, fragment]
  · intro γ x w _
    rw [trees]

end SSA.ReturningRecords.Example.Proofs
