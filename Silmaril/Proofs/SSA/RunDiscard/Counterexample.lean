module

public import Silmaril.SSA.RunDiscard.Defs
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Defs
public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms

/-! Neel Krishnaswami's lock counterexample to the discard field of
`lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at `3e4adae77e3afa317270ccc6437a6a327a5cf402`.
See *ssa-v2*, refinement §4.15. Independent Silmaril formalization, 17 December 2026. -/

public section

namespace SSA.RunDiscard.Proofs

open Nom SepAlg Pool Designated Designated.Ref
open scoped Pointwise ProdAlg

variable {A W F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

theorem lockThenBot_equiv (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ q, q ∈ sem φ → π • q ∈ sem (π • φ))
    {R : F} (suppR : Supports (↑D : Set A) R) (prec : Precise sem R)
    {q z : Part A W F} (mem : q ∈ sem R) (join : Join q z p) :
    EquivRet M sem D (lockThenBot R) ⊥ p := by
  have v : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (lockThenBot R) p := by
    refine ValidRuns.newlock hw hm he hi hs (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (supports_newlock_destroy suppR (fun π _ => Tree.smul_bot π)) prec mem join ?_
    intro ℓ _ _ owned
    exact ValidRuns.destroy hw hm he hi hs (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (supports_destroyN (Finset.mem_insert_self ℓ D) (fun π _ => Tree.smul_bot π)) owned
      (fun _ _ _ _ => ValidRuns.bot _ _ _ _)
  exact SSA.SC.Pool.EquivR.newlock_destroy_runs hw he hs v (ValidRuns.bot _ _ _ _)

theorem cut_not_divergent (R : F) (w : W) : ¬ M.Diverges (Tree.cut (lockThenBot (A := A) (S := S) R)) w := by
  erw [Tree.cut_thr (𝔸 := A) (Fml := F) (S := S) .newlock]
  exact M.not_diverges_ret

omit [DecidableEq A] [Infinite A] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem bind_unit (t : Tree (thrSigF A F S).R PUnit) :
    Tree.bind t (fun _ => Tree.ret PUnit.unit) = t := by
  exact Tree.bind_ret t

theorem ret_valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret PUnit.unit) p :=
  ValidRuns.ret (Tree.supports_ret_iff.mpr (fun _ _ => rfl)) (fun _ _ => trivial)

section Model
variable {Ξ : Sig} {B : Ξ.BaseDes} {N : Ξ.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {R : T.Fml} {u v z : Part A W T.Fml}

theorem not_historical (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (hp : supp u ⊆ D) (sup : Supports (↑D : Set A) R) (prec : Precise T.sem R)
    (mem : v ∈ T.sem R) (join : Join v z u) (start : HasStart I.sig PUnit T.sem D u) :
    ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees T := by
  intro old
  have h : LeRet I.Mt T.sem D (lockThenBot R) ⊥ u :=
    (lockThenBot_equiv hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul sup prec mem join).1
  have eq := old.discard (r := Tree.ret PUnit.unit) hp h.valid.sup (.inr h)
    (cut_not_divergent R u.1) (by rw [bind_unit]; exact h.valid) ret_valid
  rw [bind_unit] at eq
  exact LeRet.not_bot start eq.1 h

end Model

namespace Standard
open Designated.SC.Std RunDiscard.Standard
variable (A : Type) [DecidableEq A] [Infinite A]

theorem supports_invariant : Supports (↑(∅ : Finset A) : Set A) (emptyInvariant A) := by
  intro π _; rfl

theorem start : HasStart (model A).sig PUnit (thr A).sem ∅ emp := by
  obtain ⟨t⟩ := (inferInstance : Nonempty A)
  refine ⟨Pool.Env.still PUnit emp, inferInstance, {t}, .unit, t, ⟨FMap.empty, FMap.empty⟩, none,
    Finset.empty_subset _, start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
  exact ⟨_, fitsAt_closed (w := emp) (join_emp emp)⟩

theorem not_historical : ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees (thr A) :=
  RunDiscard.Proofs.not_historical SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (by simp [supp_emp]) (supports_invariant A) (thr_precise _) (SSA.Std.Body.mem_sem_emp.mpr rfl)
    (join_emp _) (start A)

theorem tree_equiv_bot : EquivRet (model A).Mt (thr A).sem ∅ (tree A) ⊥ emp :=
  lockThenBot_equiv Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    (Model.mt_equivariant SSA.Std.equivariantD16) (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1)
    (thr A).sem_smul (supports_invariant A) (thr_precise _) (SSA.Std.Body.mem_sem_emp.mpr rfl) (join_emp _)

theorem not_discard :
    ¬ EquivRet (model A).Mt (thr A).sem ∅
      (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit) (Tree.ret PUnit.unit) emp := by
  rw [bind_unit]
  exact fun h => LeRet.not_bot (start A) h.1 (tree_equiv_bot A).1

theorem outcomes (w : Heap A) :
    (model A).Mt.withSched.out (run (St.init (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit).forget)) w =
      some {none} ∧
    (model A).Mt.withSched.out (run (St.init (Tree.ret PUnit.unit : (thr A).Tr PUnit).forget)) w =
      some {some (Res.mk ∅ (PUnit.unit, w))} := by
  rw [bind_unit]
  have e := Model.mt_equivariant (I := model A) SSA.Std.equivariantD16
  have i := Model.mt_noInvent (I := model A) SSA.Std.noInventD16 Heap.w1
  have h := (EquivRet.out_closed_runs e i (tree_equiv_bot A) (join_comm (join_emp w))).1
  rw [h, Tree.forget_bot, Tree.forget_ret]
  exact ⟨out_sched_bot e w, out_sched_ret e PUnit.unit w⟩

theorem outPlus_ne (w : Heap A) :
    (model A).Mt.withSched.outPlus (run (St.init (Tree.bind (tree A) fun _ => Tree.ret PUnit.unit).forget)) w ≠
    (model A).Mt.withSched.outPlus (run (St.init (Tree.ret PUnit.unit : (thr A).Tr PUnit).forget)) w := by
  intro eq
  obtain ⟨keep, drop⟩ := outcomes A w
  rw [Machine.outPlus, Machine.outPlus, keep, drop, Option.map_some, Option.map_some] at eq
  have h := Set.ext_iff.mp (Option.some.inj eq) (some none)
  simp at h

end Standard
end SSA.RunDiscard.Proofs
