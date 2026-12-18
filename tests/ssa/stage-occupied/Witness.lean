module

import Silmaril.SSA.StageOccupied.Thms
import all tests.ssa.«stage-occupied».Matched
import all tests.ssa.«stage-occupied».Heap
import all tests.ssa.«stage-occupied».Trace
import all tests.ssa.«stage-occupied».Reach
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Occupied marked moves on Neel Krishnaswami's standard SC heap.
The body returns its input as feedback. The lower observer can change
its heap at address 0, and cannot collect any result. -/
namespace SSA.Pool.StageOccupied.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D S M R Y J J₀ Code)
open SSA.Pool.StageForward.Client (C one YN zero inside fit)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

open StageForward (LazySt)
open StagePrefix (flagged)

theorem simple : NoNode E := fun _ _ _ _ _ _ e => by cases e.2.2.1

theorem compare : StageForward.Compare M Std.Fml.sem J ∅ c c id := by
  intro K a p _ sup _
  rw [show c a = Tree.ret (.inr a) from rfl, Tree.ret_bind]
  change LeRet M Std.Fml.sem K (Tree.ret (.inr a) : Code YN) (Tree.ret (.inr a)) p
  exact LeR.refl (ValidRuns.ret (by
    intro π h
    rw [Tree.smul_ret, show π • (.inr a : YN) = .inr (π • a) from rfl, Tree.supports_of_ret sup π h])
    (fun _ _ => Set.mem_univ _))

theorem batches : ∃ k, 0 < k ∧ ∀ n, k ≤ n →
    StageForward.PublicBatch M Std.Fml.sem E D J J c c id D Tbl.nil 0 0 emp none (old emp) n :=
  active_batches hyp compare (Finset.empty_subset _) zero inside forward simple rfl rfl
    (fun _ => NoCreate.ret _) boundary.ready boundary.stage.fit boundary.original active

theorem originalValid : Valid M Std.Fml.sem watch (fun _ => Set.univ) (fun _ => ∅) 0 (D, full, old emp) := by
  have pre := boundary.ready
  have hs := pre.known.start
  have hn : watch.Named D := SSA.SC.Pool.Env.Named.liberal
    hyp.hW hyp.hM hyp.hE hyp.hI hyp.hsem named (fun _ _ _ h => h)
  have st : Start watch D Tbl.nil 0 emp none (old emp) := ⟨hn, hs.id, hs.tbl, hs.part, hs.tok, pre.seen.2.2.1⟩
  exact (hyp.valid_dagger (Finset.empty_subset _) (Tree.supports_ret_iff.mpr zero) inside).valid
    hyp.hW subset_rfl st (stopOk_empty _) (by rw [part]; exact ⟨_, fullFit _⟩)

theorem merge : BRel Std.Fml.sem watch (Tree.go c) u₀ (D, full, old emp) := by
  have sp : Split full full (cfg0 S Y) := by
    refine ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, ?_, fun _ _ => rfl, Mix.empty_right _, join_emp _⟩
    intro i hi; change i ∈ (∅ : Finset ℕ) ∪ ∅ at hi; simp at hi
  have read := (Tree.rounds_go c 1 0).symm
  rw [rounds] at read
  exact BRel.of_cont (prel_singleD16 Tbl.nil 0 emp none read)
    (.mk sp (by rw [part]; exact bigJoin_cfg0 _) ⟨_, fullFit _⟩ subset_rfl (Finset.empty_subset _))
    (Cfg.one_idsD16 Tbl.nil (Finset.mem_singleton_self _) _ _ _)

theorem fragment : Fragment (M := M) (sem := Std.Fml.sem) (E := E) (G := D) (Rs := Rs) (F := F) l₀ := by
  refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, Finset.empty_subset _⟩, ?_⟩
  intro i t r v
  change (FMap.single 0 _).val i = _ at v
  by_cases eq : i = 0
  · subst i; rw [FMap.val_single_self] at v; cases v
    exact (NoCreate.ret _).bind (fun z => by cases z <;> exact NoCreate.ret _)
  · rw [FMap.val_single_of_ne eq] at v; cases v

theorem both_flags : ∃ l, T.Reach (flagged l₀ false) (flagged l true) ∧ ∀ b, T.Inf (flagged l b) := by
  obtain ⟨θ, bs, gh, y, l, path, atPair⟩ := occupied_pair
  obtain ⟨_, walk, rfl⟩ := (gate_sim (E₀ := L) (fun _ => False)).reach rfl path
  have loc := (fragment_reach simple fragment walk).1
  have before : (sys M Std.Fml.sem P).Reach u₀ (after emp) :=
    (Sys.Reach.step returns).trans (.move takes)
  obtain ⟨v, p, br⟩ := (resume_merge hyp.hW hyp.hM).reach merge (reach_resume_iff.mp before)
  have live : StageForward.Active M Std.Fml.sem watch 0 v := fun u q => active u (p.trans q)
  have inf : (sys M Std.Fml.sem P).Inf (after emp) := by
    refine ⟨(· = after emp), rfl, ?_⟩
    rintro _ rfl
    exact ⟨_, _, .refl _, changeHeap emp emp (.inl rfl) (.inl rfl), rfl⟩
  have empty : cleared.pool = FMap.empty := by
    change (FMap.single 0 _).erase 0 = _
    apply FMap.ext_val; funext i
    by_cases eq : i = 0
    · subst i; exact FMap.val_erase_self _ _
    · rw [FMap.val_erase_of_ne _ eq, FMap.val_single_of_ne eq]; rfl
  exact ⟨l, path, fun b => suffix forward simple atPair loc empty occ b br (originalValid.reach p) live inf⟩
end
end SSA.Pool.StageOccupied.Example
