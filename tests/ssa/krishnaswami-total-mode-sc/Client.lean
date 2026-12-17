module

import Silmaril.SSA.KrishnaswamiTotalMode.SC.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiNoUnifEnds.SC.Std.ClosedBelow.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

/-!
Silmaril clients of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
`ssa-v2` at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
The programs, partial derivations and equation are his `SC/Std/EqExample.lean`.
We adapt two derivations to total mode, with only full uniformity disabled,
and exhibit a returning SC schedule.
-/

namespace SSA.TotalMode.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)
open SSA.Std (SEOpD16)
open Nom SepAlg
open scoped ProdAlg

noncomputable section

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private abbrev rules (_ : Bool) (c : CRuleD16) := c ≠ .fixUnif
private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev effects := Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one)
private abbrev goal : TotalMode.Ref.CJudg (thr ℕ) (TotalMode.SC.Std.eff ℕ) :=
  .reg .tot lty7 prog3' entry effects
private abbrev derives := TotalMode.Ref.CDerOn (specs ℕ).lift (TotalMode.SC.Std.eff ℕ) (ax ℕ) rules

private theorem uniform (b : Bool) : rules b .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => (h rfl).elim

theorem enabled (b : Bool) : rules b .law ∧ rules b .det ∧ rules b .fixUnifN := by
  unfold rules
  decide

theorem initial :
    ((emp, Obs.obs ⊤ ∅) : LPart ℕ (Heap ℕ) (thr ℕ).Fml) ∈ entry.sat .unit :=
  ⟨rfl, rfl⟩

/-- Free the cell owned by the precondition and pass 7 to the exit. -/
theorem freeTotal : derives (.reg .tot (lty7 (𝔸 := ℕ)).wk freeExit mid7
    (Fx.both Fx.detNb Fx.one)) := by
  unfold freeExit mid7 lty7 post7
  refine .conseq (by decide) .tot (Va743ddf4.Ref.CDerOn.opL (by decide) .tot
    (f := SEOpD16.free) _ .unit (F := Designated.Ref.obsA (thr ℕ) _ ⊤ ∅) ?_)
    (star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _))
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ⟨?_, h₁.2.1, h₁.2.2⟩, join_comm hj⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, h₁.1⟩

/-- The result of allocation supplies the cell required by the continuation. -/
theorem typed : derives goal := by
  unfold goal prog3'
  refine .conseq (by decide) .tot (Va743ddf4.Ref.CDerOn.opL (by decide) .tot
    (f := SEOpD16.alloc) _ .unit (F := entry) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  lg_simp
  rw [alloc_postAt_num, obsA_wk]
  exact freeTotal

theorem modern : TotalMode.SC.Sem (fun _ => poolEqRuns ℕ) goal :=
  TotalMode.SC.sound_std uniform typed

theorem legacy : Vff77e904.Ref.CJudg.Sem (fun _ => poolEqRuns ℕ) goal :=
  TotalMode.SC.Std.CDerOn.sound_std_lvl uniform typed

theorem promoted : TotalMode.Ref.CJudg.Valid goal :=
  TotalMode.Ref.CJudg.Sem.valid (TotalMode.Ref.CJudg.SemLvl.sem legacy)

/-- The earlier field on the shared carrier keeps the level-indexed reading. -/
theorem oldField : goal.Safe ↔ CValidRegT lty7 (prog3' (𝔸 := ℕ)) entry := Iff.rfl

theorem region : (SSA.Ref.scTotCl (thr ℕ)).ValidReg lty7 prog3' entry ∧
    V4b3f8f5b.SC.CEffRegR lty7 prog3' entry effects :=
  TotalMode.SC.regT_std uniform typed

/-- Partial regions still have run validity, even at the modern entry point. -/
theorem partialRegion : (scRuns (thr ℕ)).ValidReg lty7 prog3' entry :=
  (TotalMode.SC.reg_std uniform
    ((Va743ddf4.SC.Std.prog3'_der (𝔸 := ℕ)).mono fun _ _ h => h.1.2.2)).1

/-- A total label supplies one hereditary triple at each exit. -/
theorem label :
    (SSA.Ref.scTotCl (thr ℕ)).ValidLab lty7 (.stoup (ξ := .nil)) lty7 ∧
      CValidLabT (lty7 (𝔸 := ℕ)) (.stoup (ξ := .nil)) lty7 := by
  have h : derives (.lab .tot lty7 (.stoup (ξ := .nil)) lty7) := .stoup (by decide) .tot
  exact ⟨(TotalMode.SC.sound_std uniform h).1, (TotalMode.SC.sound_std_lvl uniform h).1⟩

/-- The same interpretation of region equations works at either flag. -/
theorem equation (b : Bool) : CEqRegRuns (poolEqRuns ℕ) lty7 prog3 exit7 entry :=
  TotalMode.SC.Std.CDerOn.sound_std uniform
    ((Va743ddf4.SC.Std.prog3_eq b).mono fun _ _ h => h.2.2)

/-- The scheduler has the framed total triple with the upward closure of the exit post. -/
theorem scheduled :
    (model ℕ).Mt.withSched.TripleTotal (run (St.init ((prog3' (𝔸 := ℕ)).den .unit).forget))
      {emp} (Machine.plus (exitPostT post7)) :=
  SSA.SC.Std.scTotCl_run_tripleTotal_std region.1 (by rintro _ rfl; exact initial)

private theorem constantSeven : derives (.reg .tot lty7 exit7 entry Fx.one) := by
  unfold lty7 exit7 post7
  refine Va743ddf4.Ref.CDerOn.exit (fun _ h => h.1.2.2) .tot _ (Fx.le_refl _) fun γ q hq => ?_
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

private theorem equalsSeven (b : Bool) : derives (.eqReg b lty7 prog3 exit7 entry) :=
  (Va743ddf4.SC.Std.prog3_eq b).mono fun _ _ h => h.2.2

private abbrev triple :=
  (model ℕ).Mt.withSched.TripleTotal (run (St.init ((prog3 (𝔸 := ℕ)).den .unit).forget))
    {emp} (Machine.plus (exitPostT post7))

/-- Transfer totality to the original allocate/read/free region using only an equation
at the chosen flag and a total typing of the constant exit. -/
theorem byEquation (b : Bool) : triple :=
  TotalMode.SC.run_tripleTotal_below_std_noUnif (fun _ h => h rfl) (equalsSeven b)
    constantSeven (by rintro _ rfl; exact initial)

/-- The historical scheduler theorem still accepts the same inputs. -/
theorem byEquationLvl (b : Bool) : triple :=
  V48b69ab8.SC.Std.CDerOn.run_tripleTotal_below_std_noUnif (fun _ h => h rfl) (equalsSeven b)
    constantSeven (by rintro _ rfl; exact initial)

/-- These are the two heap actions in the denoted thread, in program order. -/
theorem actions :
    (prog3' (𝔸 := ℕ)).den .unit =
      Tree.bind (Tree.thrF (Tree.op (allocA (𝔸 := ℕ) (.num 7)))) fun l =>
        Tree.bind (Tree.thrF (Tree.op (freeA (𝔸 := ℕ) l))) fun _ => Tree.ret (Val.num 7) := by
  simp only [prog3', freeExit, Designated.Ref.CTm.den]
  lg_simp
  rw [val_numT]
  congr 1
  funext l
  rw [Designated.SC.Std.val_var_z]
  congr 1
  funext x
  erw [Designated.Ref.CTm.den_wk, Designated.Ref.CTm.den_wk]
  simp only [exit7, Designated.Ref.CTm.den]
  lg_simp
  rw [val_numT]

private abbrev store (l : ℕ) := (emp : Heap ℕ).set l (.num 7)

/-- The heap actions of the program can allocate at any name and free that same cell. -/
theorem transitions (l : ℕ) :
    (model ℕ).Mt.Step (Tree.op (allocA (.num 7))) emp {l} (Tree.ret l) (store l) ∧
      (model ℕ).Mt.Step (Tree.op (freeA l)) (store l) ∅ (Tree.ret .unit) emp := by
  refine ⟨step_alloc_iff.2 ⟨rfl, ?_, ?_, rfl⟩, step_free_iff.2 ⟨?_, rfl, ?_⟩⟩
  · rw [NomSepAlg.supp_emp]
    simp
  · rw [Val.supp_num]
    simp
  · simp [store]
  · have hn : l ∉ (emp : Heap ℕ).dom := by
      change l ∉ (∅ : Finset ℕ)
      simp
    exact (Heap.erase_set hn _).symm

private abbrev physical := ((prog3' (𝔸 := ℕ)).den .unit).forget
private abbrev finished := (Tree.ret (Val.num 7) : Tree (thrSig ℕ (model ℕ).sig).R (Val ℕ))
private abbrev release (l : ℕ) : Tree (thrSig ℕ (model ℕ).sig).R (Val ℕ) :=
  Tree.node ⟨.inl (freeA l).kind, l⟩ fun _ => finished

private theorem shape : physical = Tree.node ⟨.inl (allocA (.num 7)).kind, Val.num 7⟩ release := by
  unfold physical
  rw [actions]
  simp only [Tree.forget_bind, Tree.forget_thrF, Tree.forget_ret, Tree.op, Tree.thr_node,
    Tree.bind_node]
  congr 1
  funext l
  erw [Tree.thr_ret, Tree.ret_bind]
  unfold release
  congr 1
  funext x
  erw [Tree.thr_ret, Tree.ret_bind]

private theorem actual {a : (model ℕ).sig.Act} {h h' : Heap ℕ} {B : Finset ℕ} {x : (model ℕ).sig.R a}
    (s : (model ℕ).Mt.Step (Tree.op a) h B (Tree.ret x) h') :
    (model ℕ).Mt.ActStep a h B x h' := by
  obtain ⟨O, y, ho, hy, hs, _, hd, eq⟩ := Machine.step_op_iff.mp s
  rw [Tree.ret_inj eq]
  exact ⟨O, ho, hy, hs, hd⟩

/-- A concrete schedule of the two actions exits with 7 and the entire heap empty. -/
theorem returns :
    ∃ l : ℕ, (model ℕ).Mt.withSched.Exits (run (St.init physical)) emp {l} (.num 7) emp := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) (St.init physical))
  have hc : Supports (↑(supp (𝔸 := ℕ) (PUnit.unit : (model ℕ).env [])) : Set ℕ) physical :=
    Tree.forget_supports ((prog3' (𝔸 := ℕ)).supports_den .unit)
  have first := St.tree_init_main ⟨_, hc⟩
  have second := St.tree_init_main ⟨_, Tree.supports_node_sub (shape ▸ hc) l⟩
  have alloc : (model ℕ).Mt.PoolStep (St.init physical) emp {l} (St.init (release l)) (store l) :=
    .base (first.trans (congrArg some shape)) (actual (transitions l).1)
      (Finset.disjoint_singleton_left.mpr hl)
  have free : (model ℕ).Mt.PoolStep (St.init (release l)) (store l) ∅ (St.init finished) emp :=
    .base second (actual (transitions l).2) (Finset.disjoint_empty_left _)
  have done : (St.init finished).Done (.num 7) :=
    ⟨Tree.fs_val (s := ∅) fun π _ => Tree.smul_ret π _, by simp [St.init]⟩
  refine ⟨l, Machine.exits_of_poolExits ?_⟩
  simpa using Machine.PoolExits.step alloc (.step free (.done done))

end
end SSA.TotalMode.Client
