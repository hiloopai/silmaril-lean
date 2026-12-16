module

import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningChild
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-! Public clients for the SC scheduler of **Neel Krishnaswami**’s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.SepAlg SSA.Nom SSA.Pool SSA.Refinement
open SchedulerAdequacy.ReturningChild ClosedOutcomes Outbox.N5
open scoped SSA.ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (l : A)

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

-- The standard machine satisfies I0. Beside any compatible heap frame
-- both directions of inclusion fail, even though neither side faults.
example {f w : Heap A} (_ : Join (Heap.single l (.num 0)) f w) :
    (∀ a h, (M).step a h ≠ some ∅) ∧
    NoFault.EquivS M sem (fun _ => ∅) {l} (once l) (spin l) (part l (.num 0)) ∧
      .fault ∉ observed M (once l) w ∧ .fault ∉ observed M (spin l) w ∧
      ¬ observed M (once l) w ⊆ observed M (spin l) w ∧
      ¬ observed M (spin l) w ⊆ observed M (once l) w :=
  ⟨TypedEndpoints.standard_I0, incomparable Std.mt_equivariantD16 (Finset.mem_singleton_self l) w⟩

-- With no additional frame, an actual named start separates joint pool
-- deadlock from scheduler blocking. The principal-only hypothesis fails.
example (t : A) :
    let k := part l (.num 0)
    let D := insert t (insert l (supp (𝔸 := A) k))
    let idle := Pool.Env.still PUnit (emp : Resources A)
    let c := once l
    let σ := Cfg.closed t c k
    Start idle D Tbl.nil t k none .unit ∧ FitsAt sem σ emp k ∧
      NoFault.Domain M sem (fun _ => ∅) D c k ∧
      ¬ SchedulerAdequacy.PrincipalAt M sem t emp D c k ∧
      StuckAt M sem idle D σ .unit .unit ∧ ¬ ReachesEmpty M sem emp D σ ∧
      .deadlock ∉ observed M c k.1 := by
  let k := part l (.num 0)
  let D := insert t (insert l (supp (𝔸 := A) k))
  have start : Start (Pool.Env.still PUnit (emp : Resources A)) D Tbl.nil t k none .unit :=
    start_still (by simp [supp_emp]) (by simp [D]) (by unfold D; grind)
  have fit : FitsAt sem (Cfg.closed t (once l) k) emp k := fitsAt_closed (join_emp _)
  exact ⟨start, fit, domain (supports_once (by simp)), not_principal ⟨_, fit⟩,
    stuck ⟨_, fit⟩, no_empty, by simp [observed_once Std.mt_equivariantD16]⟩

-- A missing child on the second join gives a scheduler fault.
example : NoFault.Domain M sem (fun _ => ∅) {l} (twice l) (part l (.num 0)) ∧
    .fault ∈ observed M (twice l) (Heap.single l (.num 0)) :=
  ⟨domain (supports_twice (Finset.mem_singleton_self _)), faults_twice Std.mt_equivariantD16 l _⟩

-- The released fifth test holds, but even an arbitrary indexed post
-- cannot give the released validity triple for the upper tree.
example (Q : Finset A → Set (PUnit × Resources A)) :
    Pool.ShowsStuckS M sem (fun _ => ∅) {l} (once l) (spin l) (part l (.num 0)) ∧
    ¬ Pool.ValidRuns M sem Q (fun _ => ∅) {l} (spin l) (part l (.num 0)) := by
  have hl := Finset.mem_singleton_self l
  have h : NoFault.EquivS M sem (fun _ => ∅) {l} (once l) (spin l) (part l (.num 0)) :=
    equivalence (supports_once hl) (supports_spin hl)
  exact ⟨(OpenLock.Correspondence.on_iff.mp h.1).2.2.2, not_validRuns Q⟩
