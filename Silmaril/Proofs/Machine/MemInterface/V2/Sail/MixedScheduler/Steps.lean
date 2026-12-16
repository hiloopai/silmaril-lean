module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Trace

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {es : List (Action Nat)}

variable {c d : Source X} {B : Finset Nat} {a : Action Nat} {op : Sync Nat} {t : Nat} {z : Site X}

theorem silent_step (h : Local root (site c) t z) (res : SSA.Nom.supp c.mem.heap ⊆ c.known) :
    ∃ B d, site d = z ∧ Both root c B d ∧ d.mem.heap = c.mem.heap := by
  cases h with
  | @create i k f node hs hk =>
    have hw : k ∉ SSA.Nom.supp c.mem.heap := fun hv => hk (res hv)
    refine ⟨{k}, ⟨_, c.mem.publish (SSA.Pool.tid root i) (.inr k), _⟩, rfl, ?_, rfl⟩
    exact ⟨⟨.newlock node hs hw, Finset.disjoint_singleton_left.mpr hk, rfl⟩, .newlock node hs hw⟩
  | @destroy i k f node free =>
    refine ⟨∅, ⟨_, c.mem.collect (SSA.Pool.tid root i) (.inr k), _⟩, rfl, ?_, rfl⟩
    exact ⟨⟨.destroy node free, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩, .destroy node free⟩

theorem sync_step (h : Issue root (site c) (.sync t op) z)
    (res : SSA.Nom.supp c.mem.heap ⊆ c.known) :
    ∃ B d, site d = z ∧ Turn root c (.sync t op) B d ∧ d.mem.heap = c.mem.heap := by
  let d : Source X := ⟨z.pool, update c.mem t op, z.known⟩
  have eq : site d = z := rfl
  refine ⟨match op with | .spawn a => {a} | _ => ∅, d, eq, ⟨h, ?_⟩, ?_⟩
  · cases h with
    | @fork i k f node hs hk =>
      have hw : k ∉ SSA.Nom.supp c.mem.heap := fun hv => hk (res hv)
      exact ⟨⟨⟨.fork node hs hw, Finset.disjoint_singleton_left.mpr hk, rfl⟩, .fork node hs hw⟩, rfl⟩
    | join node ready =>
      exact ⟨⟨⟨.join node ready, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩,
        .join node ready⟩, rfl⟩
    | acquire node free =>
      exact ⟨⟨⟨.acquire node free, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩,
        .acquire node free⟩, rfl⟩
    | release node held =>
      exact ⟨⟨⟨.release node held, Finset.disjoint_empty_left _, (Finset.union_empty _).symm⟩,
        .release node held⟩, rfl⟩
    | finish => exact ⟨rfl, rfl⟩
  · cases op <;> rfl

theorem turn_cases (h : Turn root c a B d) : Both root c B d ∨ (B = ∅ ∧ c = d) := by
  cases a with
  | mem => exact .inl h.2.2.1
  | sync t op =>
    cases op with
    | finish => exact .inr h.2
    | acquire | release | spawn | join => exact .inl h.2.1

theorem erase (path : Path root c es B d) :
    SSA.RAModelBridge.Run root c B d ∧
      (SSA.Std.model Nat).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (SSA.Std.model Nat).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap := by
  induction path with
  | nil => exact ⟨.refl _, .refl _ _, fun _ h => .done h⟩
  | localStep _ st _ ih =>
    exact ⟨.step st.1 ih.1, .step st.2 ih.2.1, fun x h => .step st.2 (ih.2.2 x h)⟩
  | visible go _ ih =>
    rcases turn_cases go with st | ⟨rfl, rfl⟩
    · exact ⟨.step st.1 ih.1, .step st.2 ih.2.1, fun x h => .step st.2 (ih.2.2 x h)⟩
    · simpa using ih

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
