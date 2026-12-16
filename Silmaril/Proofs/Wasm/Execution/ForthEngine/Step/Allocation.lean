module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Allocation
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Memory

/-! Choose matching physical commits for the list machine's allocation decisions. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {P : Profile} {ma : Nat} {mi : MemInst} {im : Image} {permit : Nat → Bool}
  {cmd : Cmd} {args : List Cell} {need : Option Cell} {ws : List (Loc × Cell)}

theorem allocator_oracle (o : GrowKind → Nat → Nat → Nat → Bool) (ma : Nat)
    (h32 : mi.type.address = .i32) :
    Allocator (.deterministic o) ma mi (oraclePermit o ma mi) := by
  intro i hi
  obtain ⟨out, grant⟩ := Room.grant_total (.deterministic o) ma mi i
  refine ⟨out, grant, ?_⟩
  have refused := grant.refused_iff h32 hi
  have limit := Room.required_le hi
  change out.isSome = if Room.required i ≤ mi.pages then true
    else if Room.required i > 65536 then false
    else oraclePermit o ma mi (Room.required i - mi.pages)
  by_cases enough : Room.required i ≤ mi.pages
  · simp [enough, Nat.not_lt_of_ge enough] at refused ⊢
    exact Option.isSome_iff_ne_none.mpr refused
  · have shortage := Nat.lt_of_not_ge enough
    have size : mi.pages + (Room.required i - mi.pages) = Room.required i := by omega
    simp only [shortage, true_and] at refused
    rw [ite_eq_right enough, ite_eq_right (Nat.not_lt_of_ge limit), oraclePermit, size]
    rw [Bool.eq_iff_iff, Option.isSome_iff_ne_none, ne_eq, refused]
    cases mi.type.limits.max <;> simp

private abbrev Oracle := GrowKind → Nat → Nat → Nat → Bool

/-- Every deterministic decision is permitted under the nondeterministic
profile. Under an oracle profile use the same oracle. -/
private theorem grant_lift {o : Oracle} (hp : P.grow = .nondet ∨ P.grow = .oracle o)
    {i : Cell} {out : Option MemInst} (g : Room.Grant (.deterministic o) ma mi i out) :
    Room.Grant P ma mi i out := by
  cases g with
  | enough h => exact .enough h
  | grow h hg ok =>
    apply Room.Grant.grow h hg
    rcases hp with hp | hp
    · simp [Profile.growMaySucceed, hp]
    · simpa only [Profile.growMaySucceed, hp, Profile.deterministic] using ok
  | fail h why =>
    apply Room.Grant.fail h
    rcases hp with hp | hp
    · exact .inl (by simp [Profile.growMayFail, hp])
    · simpa only [Profile.growMayFail, hp, Profile.deterministic] using why

private theorem grant_specialize {i : Cell} {out : Option MemInst}
    (g : Room.Grant P ma mi i out) :
    ∃ o : Oracle, (P.grow = .nondet ∨ P.grow = .oracle o) ∧
      Room.Grant (.deterministic o) ma mi i out := by
  cases hp : P.grow with
  | oracle o =>
    refine ⟨o, .inr rfl, ?_⟩
    cases g with
    | enough h => exact .enough h
    | grow h hg ok =>
      exact .grow h hg (by simpa only [Profile.growMaySucceed, hp, Profile.deterministic] using ok)
    | fail h why =>
      exact .fail h (by simpa only [Profile.growMayFail, hp, Profile.deterministic] using why)
  | nondet =>
    refine ⟨fun _ _ _ _ => out.isNone, .inl rfl, ?_⟩
    cases g with
    | enough h => exact .enough h
    | grow h hg _ => exact .grow h hg rfl
    | fail h _ => exact .fail h (.inl rfl)

theorem allocator_of_grant {i : Cell} {out : Option MemInst}
    (h32 : mi.type.address = .i32) (hi : i < maxSlots) (g : Room.Grant P ma mi i out) :
    ∃ permit, Allocator P ma mi permit ∧
      out.isSome = Machine.space mi.pages permit (i.toNat + 1) := by
  obtain ⟨o, hp, h⟩ := grant_specialize g
  have a := allocator_oracle o ma h32
  refine ⟨oraclePermit o ma mi, ?_, ?_⟩
  · intro j hj
    obtain ⟨r, chosen, eq⟩ := a j hj
    exact ⟨r, grant_lift hp chosen, eq⟩
  · obtain ⟨r, chosen, eq⟩ := a i hi
    rw [h.unique chosen]
    exact eq

theorem allocator_exists (P : Profile) (ma : Nat) (h32 : mi.type.address = .i32) :
    ∃ permit, Allocator P ma mi permit := by
  obtain ⟨_, g⟩ := Room.grant_total P ma mi 0
  obtain ⟨permit, alloc, _⟩ := allocator_of_grant h32 (by decide) g
  exact ⟨permit, alloc⟩

theorem safe_commit (hp : 1 ≤ mi.pages)
    (safe : cmd.safe im args mi.pages) (e : cmd.plan im args = .commit need ws) :
    (∀ i, need = some i → i < maxSlots) ∧
    ∀ w ∈ ws, w.1.fits (max mi.pages ((need.map Room.required).getD 0)) := by
  induction cmd with
  | done _ | external => cases e
  | test op x y yes no hy hn =>
    simp only [Cmd.safe, Cmd.plan] at safe e
    split at safe <;> rename_i test
    · rw [ite_eq_left test] at e
      exact hy safe.2.2 e
    · rw [ite_eq_right test] at e
      exact hn safe.2.2 e
  | commit req writes =>
    cases req with
    | none =>
      cases e
      exact ⟨by simp, by simpa using snapshot_fits hp safe⟩
    | some idx =>
      cases e
      exact ⟨by simpa using safe.2.1, snapshot_fits (hp.trans (Nat.le_max_left ..)) safe.2.2⟩

theorem commit_effect (hr : Memory.Rep mi im) (alloc : Allocator P ma mi permit)
    (safe : cmd.safe im args mi.pages) (e : cmd.plan im args = .commit need ws) :
    ∃ out next st, Effect P ma mi im (.commit need ws) out next st ∧
      (st = .ok ↔ accepted mi.pages permit need = true) := by
  obtain ⟨hi, fit⟩ := safe_commit hr.positive safe e
  have pick : ∃ mid, Reserve P ma mi need mid ∧ mid.isSome = accepted mi.pages permit need := by
    cases need with
    | none => exact ⟨some mi, rfl, rfl⟩
    | some i => exact alloc i (hi i rfl)
  obtain ⟨mid, grant, matchSpace⟩ := pick
  cases mid with
  | none => exact ⟨_, _, _, .fail grant, by simp [← matchSpace]⟩
  | some mid =>
    rw [← reserve_pages grant] at fit
    obtain ⟨out, written⟩ := writeMem_exists (reserve_rep hr grant) fit
    exact ⟨_, _, _, .commit grant written, by simp [← matchSpace]⟩

theorem effect_exists (hr : Memory.Rep mi im) (alloc : Allocator P ma mi permit)
    (safe : cmd.safe im args mi.pages) (ordinary : ∀ id, cmd.plan im args ≠ .external id) :
    ∃ out next st, Effect P ma mi im (cmd.plan im args) out next st ∧
      Matches mi.pages permit (cmd.plan im args) st := by
  cases e : cmd.plan im args with
  | external id => exact (ordinary id e).elim
  | done st => exact ⟨_, _, _, .done st, True.intro⟩
  | commit need ws => exact commit_effect hr alloc safe e

theorem effect_total (P : Profile) (ma : Nat)
    (hr : Memory.Rep mi im) (safe : cmd.safe im args mi.pages)
    (ordinary : ∀ id, cmd.plan im args ≠ .external id) :
    ∃ out next st, Effect P ma mi im (cmd.plan im args) out next st := by
  obtain ⟨_, alloc⟩ := allocator_exists P ma hr.mem32
  obtain ⟨out, next, st, h, _⟩ := effect_exists hr alloc safe ordinary
  exact ⟨out, next, st, h⟩

private theorem reserve_match {out : Option MemInst} (h32 : mi.type.address = .i32)
    (hi : ∀ i, need = some i → i < maxSlots) (h : Reserve P ma mi need out) :
    ∃ permit, Allocator P ma mi permit ∧ out.isSome = accepted mi.pages permit need := by
  cases need with
  | none =>
    cases h
    obtain ⟨permit, alloc⟩ := allocator_exists P ma h32
    exact ⟨permit, alloc, rfl⟩
  | some i => exact allocator_of_grant h32 (hi i rfl) h

variable {out : MemInst} {next : Image} {st : Status}

theorem effect_allocator (hr : Memory.Rep mi im) (safe : cmd.safe im args mi.pages)
    (h : Effect P ma mi im (cmd.plan im args) out next st) :
    ∃ permit, Allocator P ma mi permit ∧ Matches mi.pages permit (cmd.plan im args) st := by
  generalize e : cmd.plan im args = plan at h ⊢
  cases h with
  | done st =>
    obtain ⟨permit, alloc⟩ := allocator_exists P ma hr.mem32
    exact ⟨permit, alloc, True.intro⟩
  | fail h =>
    obtain ⟨permit, alloc, he⟩ := reserve_match hr.mem32 (safe_commit hr.positive safe e).1 h
    exact ⟨permit, alloc, by simp [Matches, ← he]⟩
  | commit h _ =>
    obtain ⟨permit, alloc, he⟩ := reserve_match hr.mem32 (safe_commit hr.positive safe e).1 h
    exact ⟨permit, alloc, by simp [Matches, ← he]⟩

theorem effect_matches {o : GrowKind → Nat → Nat → Nat → Bool}
    (hr : Memory.Rep mi im) (alloc : Allocator (.deterministic o) ma mi permit)
    (safe : cmd.safe im args mi.pages)
    (h : Effect (.deterministic o) ma mi im (cmd.plan im args) out next st) :
    Matches mi.pages permit (cmd.plan im args) st := by
  have ordinary : ∀ id, cmd.plan im args ≠ .external id := by
    intro id e
    rw [e] at h
    cases h
  obtain ⟨_, _, _, k, agree⟩ := effect_exists hr alloc safe ordinary
  rw [(effect_unique h k).2.2]
  exact agree

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
