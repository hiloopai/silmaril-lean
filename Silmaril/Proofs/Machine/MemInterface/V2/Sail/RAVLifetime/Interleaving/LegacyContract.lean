module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.ContractDefs

/-! The legacy double fork in Neel Krishnaswami's SSA-v2 CSL.
The one-write rule and weakening argument follow Silmaril's serial relay.
The two live cells and two outstanding handles require separate frames. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs.Old

open Silmaril.X86.MemoryModel.Tso (Byte)
open _root_.SSA Ref Std Nom SepAlg
open scoped Pointwise ProdAlg
variable {Γ : Ctx sig} {A : sig.Ty}

private def cell (x : Var Γ (.base .loc)) (d : Nat) := (cellF (𝔸 := Nat) x d).assn

private def obs (Γ : Ctx sig) (n : WithTop Nat := ⊤) := Ref.obsA (thr Nat) Γ n ∅

private theorem cell_wk (x : Var Γ (.base .loc)) (d : Nat) : (cell x d).wk (A := A) = cell (.s x) d := by
  rw [cell, cellF_assn, liftA_wk, pt_wk_num, cell, cellF_assn]

/-- Give a child the whole cell and its rank-zero observation. -/
private theorem worker (μ : Mode) (x : Var Γ (.base .loc)) (b d : Byte) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x d.toNat).wk.assn) Fx.one)
      (.op SEOp.write (.pair (.var x) (numT d.toNat)) (.app .stoup .unit))
      ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x b.toNat).assn) SSA.Std.eff1c) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write) _ .unit
    (F := Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var x) (numT b.toNat))) (Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, @join_comm _ (NomSepAlg.toSepAlg Nat) _ _ _ hj⟩
  rw [write_postAt] at h₁
  show p₁ ∈ (cellF x d.toNat).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

/-- The numeric postcondition depends only on the return binder. -/
private theorem post_wk {A : sig.Ty} (v : Byte) :
    (LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.Legacy.post (Γ := Γ) v) Fx.one).wk (A := A) =
      LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.Legacy.post (Γ := A :: Γ) v) Fx.one := by
  dsimp only [LTyR.wk, LTyR.map]
  congr 1
  apply Assn.ext
  intro γ
  have num : (isNum (.var .z) v.toNat : Assn (model Nat)
      (Ty.base SBase.val :: Γ)).sat (γ.1.1, γ.2) =
      (isNum (.var .z) v.toNat : Assn (model Nat) (Ty.base SBase.val :: A :: Γ)).sat γ := by
    ext h
    erw [mem_isNum, mem_isNum, Std.val_var_z, Std.val_var_z]
  dsimp only [Relay.Legacy.post, Assn.map, Assn.star, liftA]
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
private theorem child2 (μ : Mode) (x : Var Γ (.base .loc)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x 2).wk.assn) Fx.one)
      (.op SEOp.write (.pair (.var x) (numT 1))
        (.op SEOp.write (.pair (.var (.s x)) (numT 2)) (.app .stoup .unit)))
      ((Ref.obsA (thr Nat) _ 0 ∅).star (cellF x 0).assn)
      (Fx.detNb.both SSA.Std.eff1c)) := by
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write) _ .unit
    (F := Ref.obsA (thr Nat) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var x) (numT 0))) (Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by rw [write_preAt]))
  erw [child_wk]
  have child := worker (Γ := Ty.unit :: Γ) μ (.s x) 1 2
  refine CDerOn.conseq (by decide) μ child (entails_of_eq ?_)
  rw [write_postAt, obsA_wk, cellF_assn]
  rw [pt_wk_num]
  exact star_comm _ _

private def post {Γ : Ctx sig} := LTyR.arr (I := (thr Nat).parts) (Ty.base SBase.val) (Relay.Legacy.post (Γ := Γ) 2) Fx.one

private def effRead := Fx.one.both (Fx.detNb.both (Fx.detNb.both Fx.one))

private def body (x y : Var Γ (.base .loc)) : CTm (thr Nat) Γ (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.read (.var x)
    (.op SEOp.free (.var (.s y))
      (.op SEOp.free (.var (.s (.s x))) (.app .stoup (.var (.s (.s .z))))))

private theorem rotate4 (P Q R S : CAssn (thr Nat) Γ) :
    (P.star Q).star (R.star S) = R.star (Q.star (P.star S)) := by
  rw [star_comm P Q, star_assoc, star_left_comm P R S, star_left_comm Q R]

/-- Keep the first read alive as a pure fact under both free replies. -/
private theorem cleanup_der (μ : Mode) (x y : Var Γ (.base .loc)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      post (body x y) ((cell x 2).star ((cell y 3).star (obs _))) effRead) := by
  let A := x
  let B := y
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.read) _
    (numT 2) (F := (cell B 3).star (obs _)) ?_)
    (entails_of_eq (by dsimp only [cell]; rw [cellF_assn, read_preAt]))
  let E : CAssn (thr Nat) (Ty.base SBase.val :: Γ) := liftA (thr Nat) (isNum (.var .z) 2)
  let keep := (cell (.s A) 2).star (E.star (obs _))
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.free) _ .unit
    (F := keep) ?_)
    (entails_frame (liftA (thr Nat) (pt (.var (.s B)) (numT 3))) keep
      (liftA_mono (pt_entails_ptAny _ _)) ?_ (by rw [free_preAt]))
  · refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.free) _ .unit
      (F := E.wk.star (obs _)) ?_)
      (entails_frame (liftA (thr Nat) (pt (.var (.s (.s A))) (numT 2))) (E.wk.star (obs _))
        (liftA_mono (pt_entails_ptAny _ _)) ?_ (by rw [free_preAt]))
    · refine CDerOn.conseq (by decide) μ (P := (obs _).star (E.wk.wk))
        (CDerOn.exit (fun _ h => h) μ _ (Fx.le_refl _) fun γ q hq => ?_)
        (entails_of_eq (by
          dsimp only [obs]
          rw [free_postAt, liftA_emp, emp_star, wk_star, obsA_wk]
          exact star_comm _ _))
      obtain ⟨p₁, p₂, h₁, ⟨hn, h₃, h₄⟩, hj⟩ := hq
      refine ⟨p₁, p₂, h₁, ⟨?_, h₃, h₄⟩, hj⟩
      rw [mem_isNum] at hn ⊢
      erw [Std.val_var_z, Std.val_var_s, Std.val_var_s]
      exact hn
    · dsimp only [keep, obs]
      rw [free_postAt, liftA_emp, emp_star, wk_star, wk_star, obsA_wk, cell_wk, cell, cellF_assn]
  · dsimp only [keep, obs]
    rw [read_postAt_num, liftA_star, pt_wk_num, wk_star, obsA_wk, cell_wk, cell, cellF_assn, cell, cellF_assn]
    dsimp only [E, A, B]
    exact rotate4 _ _ _ _

private def forks (x y : Var Γ (.base .loc)) : CTm (thr Nat) Γ (.arr (Ty.base SBase.val)) .reg :=
  .fork (cellF x 0) (cellF x 2)
    (.op SEOp.write (.pair (.var x) (numT 1))
      (.op SEOp.write (.pair (.var (.s x)) (numT 2)) (.app .stoup .unit)))
    (.fork (cellF (.s y) 0) (cellF (.s y) 3)
      (.op SEOp.write (.pair (.var (.s y)) (numT 3)) (.app .stoup .unit))
      (.join (.var (.s .z)) (.join (.var .z) (body (.s (.s x)) (.s (.s y))))))

private def effFork := Fx.nbOnly.both ((Fx.detNb.both SSA.Std.eff1c).both
  (Fx.nbOnly.both (SSA.Std.eff1c.both (Fx.none.both (Fx.none.both effRead)))))

private theorem shiftStar (P Q R : CAssn (thr Nat) Γ) : P.star (Q.star R) = (R.star Q).star P := by
  rw [star_comm P, star_comm Q R]

private theorem swapStar (P Q R : CAssn (thr Nat) Γ) : (P.star Q).star R = (P.star R).star Q := by
  rw [star_assoc, star_assoc, star_comm Q R]

/-- Frame the first handle across the second fork and the second handle across the first join. -/
private theorem fork_der (μ : Mode) (x y : Var Γ (.base .loc)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (.reg μ
      post (forks x y) ((cell x 0).star ((cell y 0).star (obs _))) effFork) := by
  let tid := Ty.base (thr Nat).tid
  let A := x
  let B := y
  let QA := cellF (𝔸 := Nat) A 2
  let QB := cellF (𝔸 := Nat) (Var.s B : Var (tid :: Γ) _) 3
  let H₁ : CAssn (thr Nat) (tid :: Γ) := Ref.handle (.var .z) QA.wk
  let H₂ : CAssn (thr Nat) (tid :: tid :: Γ) := Ref.handle (.var .z) QB.wk
  refine CDerOn.forkObs (fun _ h => h) μ (P := cellF A 0) (Q := QA)
    (F := (cell B 0).star (obs _))
    (fun _ => thr_precise _) (fun _ => thr_noHeld _)
    (child2 μ x) ?_
  unfold post
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (CDerOn.forkObs (fun _ h => h) μ
    (P := cellF (.s B) 0) (Q := QB) (F := H₁.star (obs _))
    (fun _ => thr_precise _) (fun _ => thr_noHeld _)
    (worker (Γ := tid :: Γ) μ (.s y) 0 3) ?_)
    (entails_of_eq (by
      dsimp only [obs]
      rw [wk_star, cell_wk, obsA_wk]
      exact star_left_comm _ _ _))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ
    (Q := QA.wk.wk) (F := H₂) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      dsimp only [H₁, obs]
      rw [wk_star, handle_wk, obsA_wk]
      exact shiftStar _ _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ
    (Q := QB.wk) (F := QA.wk.wk.assn) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (swapStar _ _ _))
  refine CDerOn.conseq (by decide) μ (cleanup_der (Γ := tid :: tid :: Γ) μ (.s (.s x)) (.s (.s y)))
    (entails_of_eq ?_)
  dsimp only [QA, QB]
  rw [assn_wk, assn_wk, assn_wk]
  change ((obs _).star (cell (.s B) 3).wk).star ((cell A 2).wk.wk) = _
  rw [cell_wk, cell_wk, cell_wk]
  exact (shiftStar _ _ _).symm

/-- Bind two fresh cells, then use both handles at the parent observation bound. -/
theorem derived (μ : Mode) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect (LegacyCode.judgment μ) := by
  have effect : Fx.detNb.both (Fx.detNb.both effFork) = Fx.none := by
    dsimp only [effFork, Fx.both, Fx.none]
    simp only [and_false, false_and]
  unfold LegacyCode.judgment
  rw [← effect]
  let loc := Ty.base SBase.loc
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.alloc) _
    .unit (F := obs []) ?_) (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star, obs]))
  rw [post_wk]
  let F := (cell (Γ := [loc]) .z 0).star (obs _)
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.alloc) _
    .unit (F := F) ?_) (entails_of_eq (by
      dsimp only [obs, F, cell]
      rw [alloc_postAt_num, obsA_wk, alloc_preAt, liftA_emp, emp_star, cellF_assn]))
  rw [post_wk]
  refine CDerOn.conseq (by decide) μ (fork_der (Γ := [loc, loc]) μ (.s .z) .z)
    (entails_of_eq ?_)
  dsimp only [obs, F]
  rw [alloc_postAt_num, wk_star, cell_wk, obsA_wk]
  have e : liftA (thr Nat) (pt (Γ := [loc, loc]) (.var .z) (numT 0)) = cell .z 0 := (cellF_assn ..).symm
  rw [e]
  exact star_left_comm _ _ _

theorem certified (g : Heap Nat) : RAModelBridge.Certified 0 (LegacyCode.entryAt g) := by
  let s : Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Start Nat :=
    ⟨0, RAModelBridge.Memory.initial g, g⟩
  exact RangeOwnership.typed_region (s := s) (h := emp) (derived .part).toCDer ⟨rfl, rfl⟩
    ⟨by rw [Std.supp_punit]; exact Finset.empty_subset _, RAModelBridge.initial_wf _,
      join_comm (join_emp _), RAModelBridge.initial_visible⟩

open LifetimeOwnership RaceUB
open Silmaril.X86.MemoryModel.Tso (Execution xembed)

theorem memory_models {g : Heap Nat} {es : List Event} {p q : Cut (Val Nat)}
    {m : Silmaril.X86.MemoryModel.Tso.Mem} {h : Alloc.Heap}
    (start : p.site = MixedScheduler.site (LegacyCode.entryAt g)) (eq : SchedulerRA.agrees (p.ledger.heap m).bytes g)
    (offers : Execution (Offer 0) p es q) :
    ((∃ s, Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (es.map Event.action) s ∧
      h = q.ledger.heap (RA.finalMem s.bytes)) ↔ Execution Calls (p.ledger.heap m) es h) ∧
    ((∃ n, Execution Buffered (xembed m) es (xembed n) ∧ h = q.ledger.heap n) ↔
      Execution Calls (p.ledger.heap m) es h) := by
  obtain ⟨o, own⟩ := RangeOwnership.of_certified (certified g) eq
  have inv : RangeOwnership.At 0 p.site (p.ledger.heap m).bytes o := by rw [start]; exact own
  exact ⟨ra_iff_calls inv offers, tso_iff_calls inv offers⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers.Proofs.Old
