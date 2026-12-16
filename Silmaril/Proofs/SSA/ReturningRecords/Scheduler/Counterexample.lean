module

public import Silmaril.Proofs.SSA.ReturningRecords.Scheduler.Resolve

/-! Compute the two sets of outcomes on arbitrary heaps. Soundness of
the resolved judgments then separates the two total programs. -/

public section
noncomputable section
namespace SSA.ReturningRecords.Scheduler.Proofs

open Nom Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "I" => model N
local notation "D" => Der (specs N) (effects N)

private theorem valid {j : Judg I (effects N)} (h : D j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) h

theorem typed (f : Bool) : D (.reg .tot (exit N Γ) (realize I (query f)) .top Fx.nbOnly) := by
  have h : D (.reg .tot (exit N Γ).wk (.app .stoup (answer f))
      ((((specs N).sp .ch).postAt .unit .unit).star (Assn.top (Γ := Γ)).wk) Fx.one) :=
    .conseq (.app .stoup (answer f) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have g := Der.op (Sg := specs N) (𝓔 := effects N) (f := .ch) (F := .top) (ε := Fx.one) .unit .unit h
  have a := g.conseq (P' := .top) (fun _ w _ =>
    ⟨_, w, rfl, trivial, SepAlg.join_comm (SepAlg.join_emp w)⟩)
  exact a.subEffectReg ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

private def pick (f : Bool) (x : Reply) : Reply := if f then x.swap else x

private theorem answer_eq (f : Bool) (γ : (model N).env Γ) (x : Reply) :
    (model N).val (answer f) (γ, x) = pick f x := by
  simp only [answer, Model.val, Model.var]
  cases f <;> cases x <;> simp [bit, pick, Model.val]

private theorem resolved (f : Bool) (γ : (model N).env Γ) :
    (resolve false (realize I (query f))).den γ = Tree.ret (pick f (.inl ())) := by
  simp only [resolve, query, realize, resolveCall, RTm.den]
  rw [answer_eq]; simp [bit, Model.val]

private theorem resolved_ne (γ : (model N).env Γ) (w : Heap N) :
    (model N).M.out ((resolve false (realize I (query false))).den γ) w ≠
      (model N).M.out ((resolve false (realize I (query true))).den γ) w := by
  intro h
  rw [resolved, resolved, Machine.out_ret, Machine.out_ret] at h
  have e := Option.some.inj (Set.singleton_injective (Option.some.inj h))
  cases (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty e).1).1

private abbrev coin : (model N).T Reply := (model N).act .ch ()

private theorem exits {w w' : Heap N} {x : Reply} {B : Finset N} :
    (model N).M.Exits coin w B x w' ↔ B = ∅ ∧ w' = w := by
  refine (Machine.exits_op_iff (M := (model N).M) (a := (model N).sch.ch)).trans ?_
  rw [(model N).sch.step_eq]
  constructor
  · rintro ⟨_, hs, hx, sub, _⟩
    cases hs
    rcases hx with h | h <;>
      obtain ⟨e, hd⟩ := Res.eq_of_mk_eq_mk_empty h <;>
      exact ⟨Finset.subset_empty.mp (fun _ a => (Finset.disjoint_left.mp hd a (sub a)).elim),
        (Prod.mk.inj e).2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, rfl, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
    cases x with
    | inl => exact .inl rfl
    | inr => exact .inr rfl

private theorem pick_twice (f : Bool) (x : Reply) : pick f (pick f x) = x := by
  cases f <;> cases x <;> rfl

open scoped Pointwise
omit [DecidableEq N] [Infinite N] in
private theorem reply_fixed (π : FinPerm N) (x : Reply) : π • x = x := by
  cases x <;> rfl

theorem possible (γ : (model N).env Γ) (w : Heap N) (f : Bool) :
    (model N).M.OutIs ((realize I (query f)).den γ) w (outcomes w) := by
  let k : Reply → (model N).T Reply := fun x => Tree.ret (pick f x)
  have eq : (realize I (query f)).den γ = Tree.bind coin k := by
    simp only [query, realize, RTm.den, Model.val]
    congr 1
    funext x
    rw [answer_eq]
  rw [eq]
  have hs : Supports (↑(∅ : Finset N) : Set N) (coin (N := N)) :=
    Tree.supports_op (a := (model N).sch.ch) (fun π _ => (model N).sch.fix_ch π)
  have hd : FunSupports (↑(∅ : Finset N) : Set N) k := by
    intro π _ y
    simp only [k, Tree.smul_ret, reply_fixed]
  have op := Machine.outIs_op ((model N).sch.step_eq w)
  have h := Machine.OutIs.bind (M := (model N).M) (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) hs hd op ∅ (Finset.Subset.refl _)
    (O' := fun _ x w' => {Res.mk ∅ (pick f x, w')}) (fun _ x q _ _ => Machine.outIs_ret (pick f x) q)
  apply h.congr
  ext o
  constructor
  · rintro ⟨B, x, w', o', hx, _, rfl, he⟩
    obtain ⟨rfl, rfl⟩ := exits.mp hx
    exact ⟨_, he.trans (Res.nu_empty _)⟩
  · rintro ⟨x, rfl⟩
    refine ⟨∅, pick f x, w, _, exits.mpr ⟨rfl, rfl⟩, Finset.disjoint_empty_left _, rfl, ?_⟩
    rw [Res.nu_empty, pick_twice]

theorem agree (γ : (model N).env Γ) (w : Heap N) :
    (model N).M.out ((realize I (query false)).den γ) w = (model N).M.out ((realize I (query true)).den γ) w :=
  (possible γ w false).out_eq (possible γ w true)

theorem total (f : Bool) :
    D (.lab .tot (exit N Γ) (realize I (label f)) (.arr .unit .top Fx.nbOnly)) :=
  Der.lam (Sg := specs N) (𝓔 := effects N) (L := exit N Γ) (A := .unit) (ε := Fx.nbOnly) (typed f)

theorem label_agree (γ : (model N).env Γ) (x : (model N).lab Entry) (w : Heap N) :
    (model N).M.out ((realize I (label false)).den γ x) w =
      (model N).M.out ((realize I (label true)).den γ x) w :=
  agree (Γ := .unit :: Γ) (γ, x) w

theorem semantic_region :
    EqReg (exit N Γ) (realize I (query false)) (realize I (query true)) .top :=
  ⟨valid ((typed false).forgetReg.subEffectReg (Fx.le_none _)),
    valid ((typed true).forgetReg.subEffectReg (Fx.le_none _)),
    fun γ _ _ _ w _ => agree γ w⟩

theorem semantic_label :
    EqLab (exit N Γ) (realize I (label false)) (realize I (label true)) (.arr .unit .top Fx.nbOnly) :=
  ⟨valid ((total false).forgetLab.subLab (.arr (fun _ _ h => h) (Fx.le_none _))),
    valid ((total true).forgetLab.subLab (.arr (fun _ _ h => h) (Fx.le_none _))),
    fun γ x _ _ _ w _ => label_agree γ x w⟩

theorem region_eq_iff {L : LTyR I Γ Exit} {P : Assn I Γ} :
    D (.eqReg L (realize I (query false)) (realize I (query true)) P) ↔ P.Entails .bot := by
  constructor
  · intro d γ w hw
    exact resolved_ne γ w ((valid (preserve false d)).2.2 γ w hw _ w (SepAlg.join_emp w))
  · intro h
    exact .conseqEq (.botEq _ _) h

theorem label_eq_iff {L : LTyR I Γ Exit} {P : Assn I (.unit :: Γ)} {φ : Fx} :
    D (.eqLab L (realize I (label false)) (realize I (label true)) (.arr .unit P φ)) ↔ P.Entails .bot := by
  constructor
  · rintro d ⟨γ, x⟩ w hw
    exact resolved_ne (Γ := .unit :: Γ) (γ, x) w
      ((valid (preserve false d)).2.2 γ x w hw _ w (SepAlg.join_emp w))
  · intro h
    exact .congLam (region_eq_iff.mpr h)

end SSA.ReturningRecords.Scheduler.Proofs
