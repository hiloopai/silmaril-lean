module
import Silmaril.SSA.StageForward.Entry.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-forward».Demand.Boundary
import all tests.ssa.«stage-forward».Demand.Launch
import all tests.ssa.«stage-forward».Demand.Trace
import all tests.ssa.«stage-forward».Demand.Transitions
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-batch».Delayed

/-! Independent client on Neel Krishnaswami’s standard SC heap. -/

namespace SSA.Pool.StageForward.Client.EntryTest
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev At (e : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Y) [MulAction (FinPerm ℕ) e.Q]
    (G : Finset ℕ) (o : SSA.SC.Pool.LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y e.Q) (d : Bool) (n : ℕ) :=
  let g := (SSA.SC.Pool.Env.liberal M Std.Fml.sem e (fun _ => False)).part o
  let x := LzSt.start S Y g o D
  let c := Tree.rounds (body d) n
  SSA.Vf590ad4c.SC.Pool.S4Inv M Std.Fml.sem e Heap.dom G (StageLink.Rs G J (body d) id)
    (fun _ => False) (StageLink.Jr G J) J c c id ∅ 1 [] x (D, one (c 0), (x.pool, g, o))
    (D, one (Tree.bind (c 0) (Tree.rmap id)), .inl x)

theorem live (n : ℕ) (pos : 0 < n) : At E ∅ old false n :=
  Entry.batches (hyp false) subset_rfl hj back.named zero inside pos (boundary false).ready (boundary false).stage.fit

open StageBatch.Example (demand wait)
theorem delayed (n : ℕ) (pos : 0 < n) : At demand D wait true n :=
  Entry.batches (hyp true) (Finset.empty_subset _) (fun _ _ => Set.smul_set_univ) Demand.named
    zero inside pos Demand.start.ready Demand.start.stage.fit

open Demand (u₀ u₁ pending l₀ x₀ c P L)
open StageBatch.Example (waitPart)

theorem pending_return : ∃ θ gh v,
    (sys M Std.Fml.sem L).step l₀ v ∧
    SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
      (fun _ => False) (Sum.map id id) (Tree.go c) θ [] gh x₀ u₁ v ∧
    SSA.Vf590ad4c.SC.Pool.S4Inv M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
      (fun _ => False) (StageLink.Jr D J) J c c id ∅ θ [] x₀ u₁ v := by
  have src := Demand.initialPair.1
  obtain ⟨_, hs, rfl⟩ := (gate_sim (E₀ := P) (fun _ => False)).step _ _ _ rfl Demand.sentExit
  have sound : Sound M Std.Fml.sem L l₀ := by
    unfold l₀ x₀
    rw [← waitPart]
    exact Demand.start.valid.mapped.sound
  obtain ⟨θ, gh, v, step, _, _, after⟩ :=
    SSA.Vf590ad4c.SC.Pool.fwdStepOk demand Demand.fz Heap.dom D _ _ _ _ _ Demand.forward
      _ _ _ _ _ _ _ src hs (Entry.copy src.toFwdAtW rfl) (StageValid.sound_safeActs sound (.refl _))
      (fun ne => (ne rfl).elim)
  have ok : SSA.V79f482db.SC.Pool.StageOk M Std.Fml.sem J ∅ D c c id D Demand.σ emp wait := by
    rw [← waitPart]; exact Demand.start.stage
  have out : Demand.pending.out ≠ FMap.empty := by
    have v : Demand.pending.out.val 0 = some (.inl StageBatch.Example.y, emp) := FMap.val_insert_self _ _ _
    intro bad
    rw [bad] at v
    cases v
  exact ⟨θ, gh, v, step, after, Entry.stage (hyp true) (fun _ _ => Set.smul_set_univ) Demand.named
    ok waitPart.symm src.knownR after.toFwdAtW (.inr ⟨out, hs⟩)⟩

-- The move lemma covers the exit collection itself. Its endpoint now
-- has an occupied rest, so it is outside the empty-rest source condition.
theorem collects : ∃ θ v,
    (sys M Std.Fml.sem L).step l₀ v ∧
    SSA.Vf590ad4c.SC.Pool.FwdMoveTo M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
      (fun _ => False) (Sum.map id id) (Tree.go c) θ D false Demand.u₂ v ∧
    Demand.u₂.2.2.1.pool ≠ FMap.empty := by
  obtain ⟨θ, _, v, step, after, _⟩ := pending_return
  have good : ∀ i z p, Demand.pending.out.val i = some (z, p) → StageLink.Jr D J z p := by
    intro i z p ho
    by_cases h : i = 0
    · subst i
      have out : Demand.pending.out.val 0 = some (.inl StageBatch.Example.y, emp) := FMap.val_insert_self _ _ _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ho.symm.trans out))
      exact ⟨D, subset_rfl, True.intro⟩
    · have no : Demand.pending.out.val i = none := FMap.val_insert_of_ne _ h _
      rw [no] at ho
      cases ho
  have obs : P.move u₁.2.2 ∅ ∅ (.cont 0 (.inl StageBatch.Example.y) emp none) false Demand.u₂.2.2 :=
    .inl ⟨Demand.exitThr, Bool.false_ne_true⟩
  have response := Entry.move Demand.forward after rfl Demand.pendingFit obs Demand.exitMove
    ⟨_, Demand.clearedFit⟩ (Finset.disjoint_empty_left _) (fun _ _ _ => Finset.disjoint_empty_right _)
    (fun _ _ _ _ => Finset.disjoint_empty_right _) good (fun _ => Demand.noOut)
  rw [show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty] at response
  exact ⟨θ, v, step, response, Demand.failedGuards.2.1⟩

example : At E ∅ old false 1 := by
  fail_if_success
    have _ : At E ∅ old false 0 := live 0 (by decide)
  exact live 1 (by decide)

end
end SSA.Pool.StageForward.Client.EntryTest
