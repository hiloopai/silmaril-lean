module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.ContractDefs
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Native
import Silmaril.SSA.Krishnaswami7f394f5c.Std.TotCl.Thms

/-! The designated double fork in Neel Krishnaswami's SSA-v2 CSL.
The one-write rule and weakening argument follow Silmaril's serial relay.
The two live cells and two outstanding handles require separate frames. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs.Current

open Silmaril.X86.MemoryModel.Tso (Byte)
open _root_.SSA Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SEOpD16 numTD16 SBase sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg
variable {Γ : Ctx sigD16} {ξ : Comp Γ} {A : sigD16.Ty}

private def cell (x : Var Γ (.base .loc)) (d : Nat) := (cellF (𝔸 := Nat) x d).assn

private def obs (Γ : Ctx sigD16) (n : WithTop Nat := ⊤) := Designated.Ref.obsA (thr Nat) Γ n ∅

private theorem cell_wk (x : Var Γ (.base .loc)) (d : Nat) : (cell x d).wk (A := A) = cell (.s x) d := by
  rw [cell, cellF_assn, liftA_wk, pt_wk_num, cell, cellF_assn]

/-- Give a child the whole cell and its rank-zero observation. -/
private theorem worker (μ : Mode) (x : Var ξ.ctx (.base .loc)) (b d : Byte) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) d.toNat).wk.assn) Fx.one)
      (.op (ξ := ξ) SEOpD16.write (.pair (.var x) (numTD16 d.toNat)) (.app .stoup .unit))
      ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) b.toNat).assn) SSA.Std.eff1c9BA) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.write) _ .unit
    (F := Designated.Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var (ξ.incl x)) (numTD16 b.toNat))) (Designated.Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
        rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h.1.1) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, @join_comm _ (NomSepAlg.toSepAlg Nat) _ _ _ hj⟩
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren] at h₁
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF (ξ.incl x) d.toNat).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

/-- The numeric postcondition depends only on the return binder. -/
private theorem post_wk {A : sigD16.Ty} (v : Byte) :
    (LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.post (Γ := Γ) v) Fx.one).wk (A := A) =
      LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.post (Γ := A :: Γ) v) Fx.one := by
  dsimp only [LTyR.wk, LTyR.map]
  congr 1
  apply Assn.ext
  intro γ
  have num : (isNum (.var .z) v.toNat : Assn (model Nat).toInterpretation
      (Ty.base SBase.val :: Γ)).sat (γ.1.1, γ.2) =
      (isNum (.var .z) v.toNat : Assn (model Nat).toInterpretation (Ty.base SBase.val :: A :: Γ)).sat γ := by
    ext h
    erw [mem_isNum, mem_isNum, Designated.SC.Std.val_var_z, Designated.SC.Std.val_var_z]
  dsimp only [Relay.post, Assn.map, Assn.star, liftA]
  erw [num]
  rfl

private theorem child_wk (x : Var Γ (.base .loc)) (n : Nat) :
    (LTyR.arr (I := (thr Nat).parts) Ty.unit ((obs _ 0).star (cellF x n).wk.assn) Fx.one).wk (A := Ty.unit) =
      LTyR.arr Ty.unit ((obs _ 0).star (cellF (.s x) n).wk.assn) Fx.one := by
  dsimp only [LTyR.wk, LTyR.map]
  congr 1
  apply Assn.ext
  intro γ
  have e := cell_wk (A := Ty.unit) x n
  unfold cell at e
  rw [assn_wk, assn_wk, ← e]
  rfl

/-- Thread the updated assertion into the second write, under the unit reply. -/
private theorem child2 (μ : Mode) (x : Var ξ.ctx (.base .loc)) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) 2).wk.assn) Fx.one)
      (.op (ξ := ξ) SEOpD16.write (.pair (.var x) (numTD16 1))
        (.op SEOpD16.write (.pair (.var (.s x)) (numTD16 2)) (.app .stoup .unit)))
      ((Designated.Ref.obsA (thr Nat) _ 0 ∅).star (cellF (ξ.incl x) 0).assn)
      (Fx.detNb.both SSA.Std.eff1c9BA)) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.write) _ .unit
    (F := Designated.Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var (ξ.incl x)) (numTD16 0))) (Designated.Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by
        dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
        rw [write_preAt]))
  erw [child_wk]
  have child := worker (ξ := ξ.c (A := Ty.unit)) μ (.s x) 1 2
  refine CDerOn.conseq (by decide) μ child (entails_of_eq ?_)
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift]
  rw [write_postAt, obsA_wk, cellF_assn]
  rw [pt_wk_num]
  exact star_comm _ _

private def post {Γ : Ctx sigD16} := LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.post (Γ := Γ) 2) Fx.one

private def effRead := Fx.one.both (Fx.detNb.both (Fx.detNb.both Fx.one))

private def body (x y : Var ξ.ctx (.base .loc)) : CTm (thr Nat) Γ ξ (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var x)
    (.op SEOpD16.free (.var (.s y))
      (.op SEOpD16.free (.var (.s (.s x))) (.app .stoup (.var (.s (.s .z))))))

private theorem rotate4 (P Q R S : CAssn (thr Nat) Γ) :
    (P.star Q).star (R.star S) = R.star (Q.star (P.star S)) := by
  rw [star_comm P Q, star_assoc, star_left_comm P R S, star_left_comm Q R]

/-- Keep the first read alive as a pure fact under both free replies. -/
private theorem cleanup_der (μ : Mode) (x y : Var ξ.ctx (.base .loc)) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      post (body x y) ((cell (ξ.incl x) 2).star ((cell (ξ.incl y) 3).star (obs _))) effRead) := by
  let A := ξ.incl x
  let B := ξ.incl y
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.read) _
    (numTD16 2) (F := (cell B 3).star (obs _)) ?_)
    (entails_of_eq (by dsimp only [Tm.lg, Tm.ren, cell]; rw [cellF_assn, read_preAt]))
  let E : CAssn (thr Nat) (Ty.base SBase.val :: Γ) := liftA (thr Nat) (isNum (.var .z) 2)
  let keep := (cell (.s A) 2).star (E.star (obs _))
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.free) _ .unit
    (F := keep) ?_)
    (entails_frame (liftA (thr Nat) (pt (.var (.s B)) (numTD16 3))) keep
      (liftA_mono (pt_entails_ptAny _ _)) ?_ (by dsimp only [Tm.lg, Tm.ren, Comp.incl, Ren.lift]; rw [free_preAt]; rfl))
  · refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.free) _ .unit
      (F := E.wk.star (obs _)) ?_)
      (entails_frame (liftA (thr Nat) (pt (.var (.s (.s A))) (numTD16 2))) (E.wk.star (obs _))
        (liftA_mono (pt_entails_ptAny _ _)) ?_ (by dsimp only [Tm.lg, Tm.ren, Comp.incl, Ren.lift]; rw [free_preAt]; rfl))
    · refine CDerOn.conseq (by decide) μ (P := (obs _).star (E.wk.wk))
        (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => ?_)
        (entails_of_eq (by
          dsimp only [obs, Tm.lg, Tm.ren]
          rw [free_postAt, liftA_emp, emp_star, wk_star, obsA_wk]
          exact star_comm _ _))
      obtain ⟨p₁, p₂, h₁, ⟨hn, h₃, h₄⟩, hj⟩ := hq
      refine ⟨p₁, p₂, h₁, ⟨?_, h₃, h₄⟩, hj⟩
      rw [mem_isNum] at hn ⊢
      dsimp only [Tm.lg, Tm.ren, Comp.incl, Ren.lift]
      erw [Designated.SC.Std.val_var_z, Designated.SC.Std.val_var_s, Designated.SC.Std.val_var_s]
      exact hn
    · dsimp only [Tm.lg, Tm.ren, keep, obs]
      rw [free_postAt, liftA_emp, emp_star, wk_star, wk_star, obsA_wk, cell_wk, cell, cellF_assn]
  · dsimp only [Tm.lg, Tm.ren, keep, obs]
    rw [read_postAt_num, liftA_star, pt_wk_num, wk_star, obsA_wk, cell_wk, cell, cellF_assn, cell, cellF_assn]
    dsimp only [E, A, B]
    exact rotate4 _ _ _ _

private def forks (x y : Var ξ.ctx (.base .loc)) : CTm (thr Nat) Γ ξ (.arr (Ty.base SBase.val)) .reg :=
  .fork (cellF (ξ.incl x) 0) (cellF (ξ.incl x) 2)
    (.op SEOpD16.write (.pair (.var x) (numTD16 1))
      (.op SEOpD16.write (.pair (.var (.s x)) (numTD16 2)) (.app .stoup .unit)))
    (.fork (cellF (.s (ξ.incl y)) 0) (cellF (.s (ξ.incl y)) 3)
      (.op SEOpD16.write (.pair (.var (.s y)) (numTD16 3)) (.app .stoup .unit))
      (.join (.var (.s .z)) (.join (.var .z) (body (.s (.s x)) (.s (.s y))))))

private def effFork := Fx.nbOnly.both ((Fx.detNb.both SSA.Std.eff1c9BA).both
  (Fx.nbOnly.both (SSA.Std.eff1c9BA.both (Fx.none.both (Fx.none.both effRead)))))

private theorem shiftStar (P Q R : CAssn (thr Nat) Γ) : P.star (Q.star R) = (R.star Q).star P := by
  rw [star_comm P, star_comm Q R]

private theorem swapStar (P Q R : CAssn (thr Nat) Γ) : (P.star Q).star R = (P.star R).star Q := by
  rw [star_assoc, star_assoc, star_comm Q R]

/-- Frame the first handle across the second fork and the second handle across the first join. -/
private theorem fork_der (μ : Mode) (x y : Var ξ.ctx (.base .loc)) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (.reg μ
      post (forks x y) ((cell (ξ.incl x) 0).star ((cell (ξ.incl y) 0).star (obs _))) effFork) := by
  let tid := Ty.base (thr Nat).tid
  let A := ξ.incl x
  let B := ξ.incl y
  let QA := cellF (𝔸 := Nat) A 2
  let QB := cellF (𝔸 := Nat) (Var.s B : Var (tid :: Γ) _) 3
  let H₁ : CAssn (thr Nat) (tid :: Γ) := Designated.Ref.handle (.var .z) QA.wk
  let H₂ : CAssn (thr Nat) (tid :: tid :: Γ) := Designated.Ref.handle (.var .z) QB.wk
  refine CDerOn.forkObs (fun _ h => h.1.1) μ (P := cellF A 0) (Q := QA)
    (F := (cell B 0).star (obs _)) (Φ := Assn.top)
    Assn.isPure_top (fun _ _ _ => trivial) (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq (by decide) μ (child2 μ x) (fun _ _ hw => hw.1)) ?_
  unfold post
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (CDerOn.forkObs (fun _ h => h.1.1) μ
    (P := cellF (.s B) 0) (Q := QB) (F := H₁.star (obs _)) (Φ := Assn.top)
    Assn.isPure_top (fun _ _ _ => trivial) (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq (by decide) μ (worker (ξ := ξ.c (A := tid)) μ (.s y) 0 3) (fun _ _ hw => hw.1)) ?_)
    (entails_of_eq (by
      dsimp only [obs]
      rw [wk_star, cell_wk, obsA_wk]
      exact star_left_comm _ _ _))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h.1.1) μ
    (Q := QA.wk.wk) (F := H₂) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      dsimp only [H₁, obs]
      rw [wk_star, handle_wk, obsA_wk]
      exact shiftStar _ _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h.1.1) μ
    (Q := QB.wk) (F := QA.wk.wk.assn) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (swapStar _ _ _))
  refine CDerOn.conseq (by decide) μ (cleanup_der (ξ := (ξ.c (A := tid)).c (A := tid)) μ (.s (.s x)) (.s (.s y)))
    (entails_of_eq ?_)
  dsimp only [QA, QB]
  rw [assn_wk, assn_wk, assn_wk]
  change ((obs _).star (cell (.s B) 3).wk).star ((cell A 2).wk.wk) = _
  rw [cell_wk, cell_wk, cell_wk]
  exact (shiftStar _ _ _).symm

/-- Bind two fresh cells, then use both handles at the parent observation bound. -/
theorem derived (μ : Mode) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (DesignatedCode.judgment μ) := by
  have effect : Fx.detNb.both (Fx.detNb.both effFork) = Fx.none := by
    dsimp only [effFork, Fx.both, Fx.none]
    simp only [and_false, false_and]
  unfold DesignatedCode.judgment
  rw [← effect]
  let loc := Ty.base SBase.loc
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.alloc) _
    .unit (F := obs []) ?_) (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star, obs]))
  rw [post_wk]
  let F := (cell (Γ := [loc]) .z 0).star (obs _)
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.alloc) _
    .unit (F := F) ?_) (entails_of_eq (by
      dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift, obs, F, cell]
      rw [alloc_postAt_num, obsA_wk, alloc_preAt, liftA_emp, emp_star, cellF_assn]))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (fork_der (Γ := [loc, loc]) (ξ := Comp.nil.c.c) μ (.s .z) .z)
    (entails_of_eq ?_)
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Ren.lift, obs, F]
  rw [alloc_postAt_num, wk_star, cell_wk, obsA_wk]
  have e : liftA (thr Nat) (pt (Γ := [loc, loc]) (.var .z) (numTD16 0)) = cell .z 0 := (cellF_assn ..).symm
  rw [e]
  exact star_left_comm _ _ _

open NativeRunContracts in
theorem native (μ : Mode) : (validContract (sc (thr Nat)) (DesignatedCode.judgment μ)).Valid :=
  valid_of_sem ((sem_iff _ _).2 (SSA.V7f394f5c.SC.Std.CDerOn.sound_std (derived μ)))

open NativeRunContracts RAV

theorem no_faults (V : View) (g : History) :
    ¬ RPoolFaults (mach Nat) (SSA.RAGhostFree.target DesignatedCode.program, Views.init V) g :=
  let safe := ((safety_effects_iff _ _).1 (native .part)).1
  (triple_of_native safe V emp g g ⟨⟨rfl, rfl⟩, cur_emp V⟩ (join_comm (join_emp g))).1

/-- A numeric return survives the permutation in the native exit postcondition. -/
theorem returns {V : View} {g m : History} {B : Finset Nat} {x : Val Nat}
    (go : RPoolExits (mach Nat) (SSA.RAGhostFree.target DesignatedCode.program, Views.init V) g B x m) :
    x = Val.num 2 := by
  have safe := ((safety_effects_iff _ _).1 (native .part)).1
  obtain ⟨_, post⟩ := triple_of_native safe V emp g g ⟨⟨rfl, rfl⟩, cur_emp V⟩ (join_comm (join_emp g))
  obtain ⟨U, exit⟩ := go.exitsV
  obtain ⟨_, y, _, _, _, eq, _, _, _, _, _, ⟨⟨_, _, q, _, hq, _⟩, _⟩, _⟩ := post B x U m exit ∅
  have val : q.1.1 ∈ (isNum (.var .z) 2).sat
      ((PUnit.unit, y) : (model Nat).env [Ty.base Std.SBase.val]) := hq.1
  rw [mem_isNum, Designated.SC.Std.val_var_z] at val
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.1 eq
  have h : π • x = Val.num 2 := (congrArg Prod.fst he).trans val.1
  cases x with
  | num _ => exact h
  | name _ => cases h

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs.Current
