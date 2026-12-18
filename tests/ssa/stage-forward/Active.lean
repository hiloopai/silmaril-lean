module
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Independent tests on Neel Krishnaswami's SC heap with a marked observer. -/

namespace SSA.Pool.StageForward.Client
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F laws J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped Pointwise ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev P := SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F (Tree.go (body false))
abbrev L := Env.lazyOf M Std.Fml.sem E ∅ (StageLink.Rs ∅ J (body false) id) F
abbrev x := LzSt.start S Y (lib.part old) old D
abbrev σ := one (⊥ : Code YN)
abbrev r : RealSt S E ℕ := (D, σ, (x.pool, lib.part old, old))
abbrev l : LazySt S E ℕ := (D, σ, .inl x)

private theorem no_step {v : RealSt S E ℕ} (hs : (sys M Std.Fml.sem P).step r v) : False := by
  cases hs with
  | @mk _ _ _ _ t _ _ _ _ step _ =>
    have eq : t = 0 := Finset.mem_singleton.mp step.mem_pool
    subst t
    exact step.not_bot (FMap.val_single_self _ _)

private theorem lib_only {B N : Finset ℕ} {lbl : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y} {b : Bool} {o : lib.Q}
    (act : lib.move old B N lbl b o) : N = ∅ ∧ lbl = .quiet ∧ b = true ∧ o = old := by
  rcases act with ⟨th, _⟩ | ⟨env, hf, hp⟩
  · cases th with
    | out hs _ _ _ => cases hs <;> contradiction
    | own hs _ _ _ => exact (Finset.notMem_empty _ hs.mem_pool).elim
  obtain ⟨ρ, g, q, a, c⟩ := o
  cases env with
  | take _ ho _ _ _ => cases ho
  | env h _ _ prod =>
    obtain ⟨_, rfl, rfl, rfl⟩ := h
    cases q
    have hg := prod.func (boundary false).ready.libProd
    change g = emp at hg
    change a = ∅ at hf
    change c = ∅ at hp
    subst g; subst a; subst c
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem only {b : Bool} {v : RealSt S E ℕ} (hm : (sys M Std.Fml.sem P).move r b v) :
    b = true ∧ v = r := by
  change (sys M Std.Fml.sem (lib.resume M Std.Fml.sem (Tree.go (body false)) fun _ => False)).move
    (D, σ, ((cfg0 S Y : C Y), lib.part old, old)) b v at hm
  cases hm with
  | @mk _ _ dst _ q' B N lbl w fits act mv _ _ =>
    obtain ⟨ρ, g, q⟩ := q'
    rcases act with ⟨th, _⟩ | ⟨_, cmp, env⟩
    · cases th with
      | thr _ hs => cases hs with | mk step _ => cases step <;> contradiction
      | resume _ _ _ => cases mv.cont_out
    cases env with
    | take _ ho _ _ _ => cases ho
    | env base _ _ prod =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := lib_only base
      cases cmp
      obtain ⟨rfl, _⟩ := mv.quiet_inv
      have hg : g = lib.part old := prod.func (bigJoin_cfg0 _)
      subst g
      have hw : w = emp := fits.unique (show FitsAt Std.Fml.sem σ (lib.part old) emp by rw [part]; exact fit _)
      subst w
      rw [show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty]
      exact ⟨rfl, rfl⟩

private theorem tick : (sys M Std.Fml.sem L).move l true l := by
  have base : lib.move old ∅ ∅ .quiet true old :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ e => nomatch e) rfl (boundary false).ready.libProd, rfl, rfl⟩
  have act : L.move (.inl x) ∅ ∅ .quiet true (.inl x) := by
    refine ⟨.inr (.inr ⟨.quiet, .quiet, .env base (fun _ h => nomatch h) rfl (bigJoin_cfg0 _),
      rfl, rfl, rfl, rfl, ?_, rfl⟩), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.empty_subset _, fun _ _ h => nomatch h⟩
    change D = D ∪ ∅ ∪ ∅
    rw [Finset.union_empty, Finset.union_empty]
  have shown : L.part (.inl x) = emp := (LzSt.shown_start _ _ _).trans part
  have fr : FitsAt Std.Fml.sem σ (L.part (.inl x)) emp := shown.symm ▸ fit _
  have edge : (sys M Std.Fml.sem L).move l true (D ∪ ∅ ∪ supp (emp : Heap ℕ), σ, .inl x) :=
    EMove.mk (part := L.part) (q := .inl x) (q' := .inl x) fr act (.quiet rfl)
      ⟨_, fr⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at edge
  exact edge

/-- This relation has a reachable pair and answers *every* real transition.
In particular the move clause is exercised at a real marked self-loop. -/
theorem launch (n : ℕ) (pos : 0 < n) :
    Launch M Std.Fml.sem E Heap.dom ∅ J (body false) id D Tbl.nil 0 0 emp none old n := by
  let I : Rel S E ℕ ℕ := fun θ bs gh y u v =>
    θ = 1 ∧ bs = [] ∧ gh = ⟨∅⟩ ∧ y = x ∧ u = r ∧ v = l
  have src : I 1 [] ⟨∅⟩ x r l := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Launch
  dsimp only
  rw [botBatch n pos, Tree.bot_bind]
  refine ⟨I, ⟨?_, ?_, ?_⟩, src⟩
  · rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h := (boundary false).split.toFwdAtW
    rw [show body false 0 = ⊥ from rfl, Tree.bot_bind] at h
    exact h
  · rintro _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hs _ _
    exact (no_step hs).elim
  · rintro _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hm _ _ _ _
    obtain ⟨rfl, rfl⟩ := only hm
    exact ⟨1, [], ⟨∅⟩, x, l, l, tick, .refl, fun _ _ _ => rfl, src⟩

/-- The live alternative has unbounded launches and an actual marked input. -/
theorem batches : ∃ k : ℕ, 0 < k ∧ ∀ n, k ≤ n →
    PublicBatch M Std.Fml.sem E ∅ J J (body false) (body false) id D Tbl.nil 0 0 emp none old n := by
  have e := boundary false
  obtain ⟨k, pos, all⟩ := active_batches (own := Heap.dom) (hyp false) (compare false) subset_rfl
    zero inside (back.named.mono (Finset.empty_subset _)) e.ready e.stage.fit e.original active
  exact ⟨k, pos, fun n ge => all n ge (launch n (lt_of_lt_of_le pos ge))⟩

end
end SSA.Pool.StageForward.Client
