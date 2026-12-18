module
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldA.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-forward».Demand.Boundary
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-batch».Delayed

/-! Independent client on Neel Krishnaswami’s standard SC heap. -/

namespace SSA.Pool.StageForward.Client.Allocation
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open SSA.SC.Pool (LibSt LbThr)
abbrev reserve : Finset ℕ := {0, 1, 2}
abbrev book : Finset ℕ := {2}
abbrev v : Y := .num 0
abbrev h := (emp : Heap ℕ).set 2 v
abbrev g : R := (h, (emp : R).2)
abbrev make : Code Y := Tree.node ⟨.inl (Sum.inl Std.SEOpD16.alloc : S.Kind), v⟩ fun _ => Tree.ret v
abbrev ρ := Cfg.one Tbl.nil 1 make (emp : R) none
abbrev ρ' := ρ.setThr 1 (Tree.ret v) g
abbrev initial : lib.Q := ⟨ρ, emp, (), book, ∅⟩
abbrev finalState : lib.Q := ⟨ρ', g, (), ∅, ∅⟩
abbrev learnt := supp (𝔸 := ℕ) (2 : ℕ) ∪ supp (𝔸 := ℕ) h

private theorem support : Supports (↑({1} : Finset ℕ) : Set ℕ) ρ := by
  have start : Start E {1} Tbl.nil 1 emp none () :=
    ⟨back.named.mono (Finset.empty_subset _), Finset.mem_singleton_self _, Tbl.supports_nil,
      by simp [supp_emp], (fun _ h => nomatch h), fun _ _ => rfl⟩
  apply (start.known (c := make) ?_).pool
  intro π _
  unfold make
  rw [Tree.smul_node]
  change Tree.node ⟨.inl (Sum.inl Std.SEOpD16.alloc : S.Kind), v⟩ (fun _ => π • (Tree.ret v : Code Y)) = _
  rw [Tree.smul_ret]
  rfl

private theorem post : ρ' = Cfg.one Tbl.nil 1 (Tree.ret v) g none := by
  have pool : ρ'.pool = FMap.single 1 (Tree.ret v, g) := by
    apply FMap.ext_val
    funext i
    change ((FMap.single 1 (make, emp)).insert 1 (Tree.ret v, g)).val i = _
    by_cases eq : i = 1
    · subst i; rw [FMap.val_insert_self, FMap.val_single_self]
    · rw [FMap.val_insert_of_ne _ eq, FMap.val_single_of_ne eq, FMap.val_single_of_ne eq]
  exact congrArg (fun m => ({ ρ with pool := m } : C Y)) pool

private theorem produced : BigJoin (ρ'.part emp) ρ'.slots g := by
  rw [post]
  exact (fitsAt_one (t := 1) (c := (Tree.ret v : Code Y)) (o := none) (sem := Std.Fml.sem) (join_emp h)).prod

private theorem step : BStep M Std.Fml.sem ρ 1 book learnt .quiet ρ' := by
  have fresh : 2 ∉ supp (𝔸 := ℕ) (emp : Heap ℕ) := by rw [supp_emp]; simp
  have fv : 2 ∉ supp (𝔸 := ℕ) v := by rw [Val.supp_num]; simp
  have act : M.ActStep ⟨(Sum.inl Std.SEOpD16.alloc : S.Kind), v⟩ emp book (2 : ℕ) h := by
    let O : Set (Res ℕ (ℕ × Heap ℕ)) := {r | ∃ i, i ∉ supp (𝔸 := ℕ) (emp : Heap ℕ) ∧
      i ∉ supp (𝔸 := ℕ) v ∧ r = Res.mk {i} (i, (emp : Heap ℕ).set i v)}
    have ok : M.step ⟨.inl Std.SEOpD16.alloc, v⟩ emp = some O :=
      Machine.only_step_of (M := (Std.machD16 ℕ).withGhost (Ref.TyDen (Std.base ℕ)))
        (𝒜 := Machine.TStepD16 ℕ (Std.asigD16 ℕ) (Ref.TyDen (Std.base ℕ)) (Heap ℕ))
        (a := ActSig.Act.mk (S := S) (.inl Std.SEOpD16.alloc) v) trivial emp
    refine ⟨O, ok, ⟨2, fresh, fv, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr fresh⟩
    change book ⊆ supp (𝔸 := ℕ) ((2 : ℕ), h)
    rw [supp_prod, Nom.supp_name]
    exact Finset.subset_union_left
  exact BStep.base (k := (Sum.inl Std.SEOpD16.alloc : S.Kind)) (v := v) (κ := fun _ => Tree.ret v)
    (M := M) (σ₂ := ρ) (s := 1) (p := emp) (show ρ.pool.val 1 = some (make, emp) from FMap.val_single_self _ _)
    (by obtain ⟨_, ok, _⟩ := act; exact fun bad => Option.some_ne_none _ (ok.symm.trans bad))
    (join_emp _) act (join_emp h) (Finset.disjoint_singleton_left.mpr fv) subset_rfl

theorem consumes : LbThr M Std.Fml.sem E initial ∅ learnt .quiet finalState := by
  have made := LbThr.out (E := E) (g₁ := emp) (q := ()) (V := book) (P := ∅) step rfl
    ⟨{1}, support, fun _ _ => rfl, by decide⟩ produced
  rw [Finset.sdiff_self] at made
  exact made

abbrev c := body false
abbrev Rs := StageLink.Rs ∅ J c id
abbrev L := Env.lazyOf M Std.Fml.sem E ∅ Rs F
abbrev P := SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F (Tree.go c)
abbrev x := LzSt.start S Y (emp : R) initial reserve
abbrev σ := one (c 0)
abbrev r : RealSt S E ℕ := (reserve, σ, (x.pool, emp, initial))
abbrev l : LazySt S E ℕ := (reserve, one (Tree.bind (c 0) (Tree.rmap id)), .inl x)
abbrev q' : P.Q := (x.pool, g, finalState)
abbrev dest : RealSt S E ℕ := (reserve ∪ learnt ∪ supp (𝔸 := ℕ) (emp : R).1, σ, q')

private theorem supportO : Supports (↑reserve : Set ℕ) initial :=
  LibSt.supports_iff.mpr ⟨support.mono (Finset.coe_subset.mpr (by decide)),
    fun π _ => NomSepAlg.smul_emp π, fun _ _ => rfl, by decide, Finset.empty_subset _⟩
private theorem supportX : Supports (↑reserve : Set ℕ) x := by
  have idle : Supports (↑reserve : Set ℕ) (cfg0 S Y : C Y) :=
    Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  exact LzSt.supports_iff.mpr ⟨idle, fun π _ => NomSepAlg.smul_emp π, supportO,
    Finset.empty_subset _, Finset.empty_subset _, fun _ h => (List.not_mem_nil h).elim,
    subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
private theorem initpart : lib.part initial = emp := SSA.SC.Pool.stripTok_empty _
private theorem ha : Supports (↑reserve : Set ℕ) (0 : ℕ) := fun _ h => h 0 (by decide)
private theorem mem : (0, emp) ∈ J reserve := ⟨True.intro, by simp [supp_emp]⟩

private theorem pre : PreStart M Std.Fml.sem E ∅ Rs F reserve σ emp initial reserve := by
  have nL := StageLink.named_lazyOf (F := F) (hyp false) subset_rfl hj back.named (fun _ _ _ h => h)
  have st : Start L reserve Tbl.nil 0 emp none (.inl x) :=
    ⟨nL.mono (Finset.empty_subset _), by decide, Tbl.supports_nil, by simp [supp_emp],
      (fun _ hh => nomatch hh), fun π hh => congrArg Sum.inl (supportX π hh)⟩
  refine ⟨st.known (fun π _ => Tree.smul_bot π), ⟨subset_rfl, Finset.empty_subset _, supportO,
    fun π _ => NomSepAlg.smul_emp π⟩, (fitsAt_one (t := 1) (c := make) (o := none)
      (sem := Std.Fml.sem) (join_emp (emp : Heap ℕ))).prod,
    ⟨D, (boundary false).ready.known.pool, by decide⟩, ⟨{1}, support, fun _ _ => rfl, by decide⟩,
    Finset.disjoint_empty_left _, ?_, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
    ⟨Finset.union_subset subset_rfl subset_rfl, Finset.disjoint_empty_right _⟩, ?_,
    Finset.disjoint_empty_left _, fun _ _ => Finset.disjoint_empty_right _⟩
  · change Disjoint ({1} : Finset ℕ) {0}
    decide
  · rw [tkn_emp]
    exact Finset.disjoint_empty_left _

private theorem forward : SSA.Vc314fd3e.SC.Pool.FwdHyp M Std.Fml.sem E Demand.fz Heap.dom ∅ Rs F
    (Sum.map id id) (Tree.go c) (StageLink.Jr ∅ J) := by
  have he : ∀ (π : FinPerm ℕ) z, Demand.fz (π • z) = π • Demand.fz z := by intro π z; cases z <;> rfl
  exact StageLink.fwdHyp (hyp false).hcs (hyp false).hτs hj (StandardLazyBack.backHyp back.named he)
    (fun _ _ _ _ _ _ h => h.2.1.trans h.1.symm) (fun _ _ _ h => h)

theorem s4 : SSA.Vf590ad4c.SC.Pool.S4Inv M Std.Fml.sem E Heap.dom ∅ Rs F (StageLink.Jr ∅ J)
    J c c id ∅ 1 [] x r l := by
  have start := Entry.initial (t := 0) (tk := none) (T := Tbl.nil) (own := Heap.dom)
    (o := initial) (hyp false) subset_rfl hj back.named ha mem
  dsimp only at start
  rw [show (SSA.SC.Pool.Env.liberal M Std.Fml.sem E (fun _ => False)).part initial = emp from initpart] at start
  exact start pre ⟨_, fit _⟩

theorem split : SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem E Heap.dom ∅ Rs F
    (Sum.map id id) (Tree.go c) 1 [] ⟨∅⟩ x r l := by
  have nP : P.Named reserve := Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq
    (hyp false).hcs.resume (Finset.empty_subset _)
    (SSA.SC.Pool.Env.Named.liberal back.w1 back.pers back.equiv back.noInv back.semEq
      (back.named.mono (Finset.empty_subset _)) (fun _ _ _ h => h)) (fun _ _ _ h => h)
  have start := (StageLink.enter (c' := c) Heap.dom subset_rfl (hyp false).hcs (hyp false).hτs ha mem
    nP (initpart.symm ▸ pre) (initpart.symm ▸ (show Fits Std.Fml.sem σ emp from ⟨_, fit _⟩))).2.2
  rw [show (SSA.SC.Pool.Env.liberal M Std.Fml.sem E F).part initial = emp from initpart] at start
  exact start

private theorem obs : P.move r.2.2 ∅ learnt .quiet false q' := by
  have fp : lib.part finalState = g := SSA.SC.Pool.stripTok_empty _
  have old : lib.move initial ∅ learnt .quiet false finalState :=
    .inl ⟨consumes, Bool.false_ne_true⟩
  have ok : MvOk Std.Fml.sem (lib.part initial) (.quiet : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y)
      (lib.part finalState) := by rw [initpart, fp]; rfl
  have prod : BigJoin (x.pool.part (lib.part finalState)) x.pool.slots g := by
    rw [fp]; exact bigJoin_cfg0 _
  exact .inr ⟨.quiet, .quiet, .env old (fun _ hh => nomatch hh) ok prod⟩

private theorem after : Fits Std.Fml.sem σ g :=
  ⟨g, fitsAt_one (join_comm (join_emp h))⟩

theorem edge : (sys M Std.Fml.sem P).move r false dest :=
  EMove.mk (part := P.part) (q := r.2.2) (q' := q') (fit _) obs (.quiet rfl) after (Finset.disjoint_empty_left _)

theorem response : SSA.Vf590ad4c.SC.Pool.FwdMoveTo M Std.Fml.sem E Heap.dom ∅ Rs F
    (Sum.map id id) (Tree.go c) 1 reserve false dest l := by
  refine Entry.move forward split rfl (fit _) obs (.quiet rfl) after (Finset.disjoint_empty_left _)
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ _ no => no.elim) ?_ (fun _ => rfl)
  intro _ _ _ bad
  cases bad

theorem changed : finalState.free ≠ initial.free := by
  change (∅ : Finset ℕ) ≠ {2}
  decide

private theorem ok : SSA.V79f482db.SC.Pool.StageOk M Std.Fml.sem J ∅ ∅ c c id reserve σ emp initial :=
    ⟨subset_rfl, Finset.empty_subset _, ⟨Tbl.nil, 0, 0, emp, none, rfl, mem,
      fun π hp => (Tree.smul_ret π _).trans (congrArg Tree.ret (ha π hp)),
      by decide, stopOk_empty _, pre.conf⟩, ⟨_, fit _⟩⟩

-- Apply the theorem without supplying any disjointness, stop or outbox guard.
theorem held : ∃ θ bs gh x' s l',
    (sys M Std.Fml.sem L).move l false s ∧
    Relation.ReflTransGen (fun a b => (sys M Std.Fml.sem L).move a false b) s l' ∧
    SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem E Heap.dom ∅ Rs F
      (Sum.map id id) (Tree.go c) θ bs gh x' dest l' ∧
    SSA.Vf590ad4c.SC.Pool.S4Inv M Std.Fml.sem E Heap.dom ∅ Rs F (StageLink.Jr ∅ J)
      J c c id ∅ θ bs x' dest l' := by
  obtain ⟨θ, bs, gh, x', s, l', first, tail, _, dst⟩ := (Entry.observer ok forward split edge).2.2.2
  exact ⟨θ, bs, gh, x', s, l', first, tail, dst, Entry.preserved (hyp false) hj ok forward split edge dst.toFwdAtW⟩

-- Dropping the stand-in at the source would invalidate the visible move,
-- even if the set of newly learned names could be chosen freely.
theorem cannot_erase (N : Finset ℕ) :
    ¬ LbThr M Std.Fml.sem E (SSA.Vc314fd3e.SC.Pool.LibSt.noFree initial) ∅ N .quiet
      (SSA.Vc314fd3e.SC.Pool.LibSt.noFree finalState) := by
  intro mv
  have hp := (SSA.Vf0941925.SC.Pool.feo_lbThr_pool back.w1 back.pers back.noInv mv rfl support).1
  change Supports (↑(({1} : Finset ℕ) ∪ ∅ ∪ ∅) : Set ℕ) ρ' at hp
  rw [Finset.union_empty, Finset.union_empty, post] at hp
  have val : (Cfg.one Tbl.nil 1 (Tree.ret v : Code Y) g none).pool.val 1 = some (Tree.ret v, g) :=
    FMap.val_single_self _ _
  have part := (Cfg.supports_thr hp val).2.2
  have cover : supp (𝔸 := ℕ) h ⊆ {1} := part_fst_supp (supports_iff_supp.mpr part)
  have bad := cover (Heap.dom_subset_supp h (show 2 ∈ h.dom from Finset.mem_insert_self _ _))
  exact (by decide : 2 ∉ ({1} : Finset ℕ)) bad

-- The lower observer may mark immediately, even with a stand-in waiting.
theorem marked : (sys M Std.Fml.sem P).move r true r ∧
    SSA.Vf590ad4c.SC.Pool.FwdMoveTo M Std.Fml.sem E Heap.dom ∅ Rs F
      (Sum.map id id) (Tree.go c) 1 reserve true r l := by
  have lower : lib.move initial ∅ ∅ .quiet true initial :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ hh => nomatch hh) rfl pre.libProd, rfl, rfl⟩
  have prod : BigJoin (x.pool.part (lib.part initial)) x.pool.slots emp := by
    rw [initpart]; exact bigJoin_cfg0 _
  have obs : P.move r.2.2 ∅ ∅ .quiet true r.2.2 :=
    .inr ⟨.quiet, .quiet, .env lower (fun _ hh => nomatch hh) rfl prod⟩
  have tick : (sys M Std.Fml.sem P).move r true (reserve ∪ ∅ ∪ supp (emp : Heap ℕ), σ, r.2.2) :=
    EMove.mk (part := P.part) (q := r.2.2) (q' := r.2.2) (fit _) obs (.quiet rfl)
      ⟨_, fit _⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at tick
  exact ⟨tick, (Entry.observer ok forward split tick).2.2.2⟩

end
end SSA.Pool.StageForward.Client.Allocation
