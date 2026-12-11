module

public import Silmaril.Process.Mt.MaurerPGA.Defs

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerPGA

open Silmaril.Process.Mt Silmaril.Process.Mt.MaurerPGA
open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc

variable {γ : Type} {L : MutexLayout} {t : Nat}
  {R : HProp Loc (Val γ)} {B : ResourceHeap γ}

private theorem lock_ne_wait (L : MutexLayout) (t : Nat) : L.lock ≠ L.waitToken t := by
  unfold MutexLayout.waitToken
  have := L.below
  omega

private theorem lock_ne_held (L : MutexLayout) (t : Nat) : L.lock ≠ L.heldToken t := by
  unfold MutexLayout.heldToken
  have := L.below
  omega

private theorem wait_ne_held (L : MutexLayout) (t u : Nat) : L.waitToken t ≠ L.heldToken u := by
  unfold MutexLayout.waitToken MutexLayout.heldToken
  omega

private theorem held_injective (L : MutexLayout) : Function.Injective L.heldToken := by
  intro t u e
  unfold MutexLayout.heldToken at e
  omega

private theorem marker_at (L : MutexLayout) (t : Nat) (except : Option Nat) :
    (L.markers (γ := γ) except) (.lock (L.heldToken t)) =
      if some t ≠ except then some (.lock none) else none := by
  have h : (∃ u, L.heldToken t = L.heldToken u ∧ some u ≠ except) ↔ some t ≠ except := by
    constructor
    · rintro ⟨u, e, hn⟩
      cases held_injective L e
      exact hn
    · exact fun hn => ⟨t, rfl, hn⟩
  simp only [MutexLayout.markers, h]

private theorem marker_wait (L : MutexLayout) (t : Nat) (except : Option Nat) :
    (L.markers (γ := γ) except) (.lock (L.waitToken t)) = none := by
  simp [MutexLayout.markers, wait_ne_held]

private theorem valid_owner {h : ResourceHeap γ} {G : Glob γ} {o : Option (Nat × Nat)}
    (ag : (store γ).Agrees h G) (e : h (.lock L.lock) = some (.lock o)) : G.ps.locks L.lock = o :=
  Val.lock.inj (Option.some.inj (ag _ _ e))

private theorem free_lock (L : MutexLayout) (t : Nat) (B : ResourceHeap γ) :
    ((L.waiting t).union (L.free B)) (.lock L.lock) = some (.lock none) := by
  simp [MutexLayout.waiting, MutexLayout.free, Heap.union, lockCell, lock_ne_wait]

private theorem held_lock (L : MutexLayout) (u t : Nat) :
    ((L.waiting (γ := γ) t).union (L.held u)) (.lock L.lock) = some (.lock (some (u, 1))) := by
  simp [MutexLayout.waiting, MutexLayout.held, Heap.union, lockCell, lock_ne_wait]

private theorem occupied_lock (L : MutexLayout) (u t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) :
    ((L.inside t B).union (L.held u)) (.lock L.lock) = some (.lock (some (u, 1))) := by
  simp [MutexLayout.inside, MutexLayout.held, Heap.union, lockCell, lock_ne_held, noLocks]

private theorem waiting_disjoint (L : MutexLayout) (t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) : Heap.Disjoint (L.waiting t) (L.free B) := by
  rintro (b | _ | b | _ | _ | _)
  all_goals try exact Or.inl rfl
  by_cases eq : b = L.waitToken t
  · subst b
    right
    simp [MutexLayout.free, Heap.union, lockCell, noLocks, Ne.symm (lock_ne_wait L t), marker_wait]
  · exact Or.inl (by simp [MutexLayout.waiting, lockCell, eq])

private theorem occupied_disjoint (L : MutexLayout) (t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) : Heap.Disjoint (L.inside t B) (L.held t) := by
  rintro (b | _ | b | _ | _ | _)
  all_goals try exact Or.inr rfl
  by_cases e : b = L.heldToken t
  · subst b
    right
    simp [MutexLayout.held, MutexLayout.waiting, Heap.union, lockCell, marker_at,
      Ne.symm (lock_ne_held L t), Ne.symm (wait_ne_held L t t)]
  · exact Or.inl (by simp [MutexLayout.inside, Heap.union, lockCell, e, noLocks])

theorem waiting_free_disjoint (L : MutexLayout) (t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) : Heap.Disjoint (L.waiting t) (L.free B) :=
  waiting_disjoint L t B noLocks

private theorem transfer_other (L : MutexLayout) (t : Nat) (B : ResourceHeap γ)
    (noLocks : ∀ b, B (.lock b) = none) (l : Loc) (away : l ≠ .lock L.lock) :
    (L.waiting t).union (L.free B) l = (L.inside t B).union (L.held t) l := by
  cases l with
  | lock b =>
    have na : b ≠ L.lock := fun e => away (congrArg Loc.lock e)
    by_cases wait : b = L.waitToken t
    · subst b
      simp [MutexLayout.waiting, MutexLayout.free, MutexLayout.inside, MutexLayout.held,
        Heap.union, lockCell, noLocks, wait_ne_held, na]
    · by_cases inCS : b = L.heldToken t
      · subst b
        simp [MutexLayout.waiting, MutexLayout.free, MutexLayout.inside, MutexLayout.held,
          Heap.union, lockCell, marker_at, na, wait]
      · have same : (L.markers (γ := γ) none) (.lock b) = (L.markers (some t)) (.lock b) := by
          have e : (∃ u, b = L.heldToken u ∧ some u ≠ none) ↔
              (∃ u, b = L.heldToken u ∧ some u ≠ some t) := by
            constructor
            · rintro ⟨u, hu, _⟩
              exact ⟨u, hu, fun e => inCS ((Option.some.inj e) ▸ hu)⟩
            · rintro ⟨u, hu, _⟩
              exact ⟨u, hu, by simp⟩
          unfold MutexLayout.markers
          by_cases has : ∃ u, b = L.heldToken u ∧ some u ≠ none
          · exact (ite_eq_left has).trans (ite_eq_left (e.mp has)).symm
          · exact (ite_eq_right has).trans (ite_eq_right (fun h => has (e.mpr h))).symm
        simp [MutexLayout.waiting, MutexLayout.free, MutexLayout.inside, MutexLayout.held,
          Heap.union, lockCell, na, wait, inCS, noLocks, same]
  | byte | regions | mode | ghost | status =>
    simp [MutexLayout.waiting, MutexLayout.free, MutexLayout.inside, MutexLayout.held,
      Heap.union, lockCell, MutexLayout.markers]

private theorem act_only_lock (a : Nat) {G : Glob γ} {v : Option (Nat × Nat)} {l : Loc}
    (e : l ≠ .lock a) :
    (store γ).get (setMutex G a v) l = (store γ).get G l := by
  cases l with
  | lock b =>
    have ne : b ≠ a := fun eq => e (congrArg Loc.lock eq)
    simp [store, setMutex, upd, ne]
  | byte | regions | ghost | status | mode => rfl

private theorem redistribute {G : Glob γ} {v w : Option (Nat × Nat)}
    {before after : ResourceHeap γ} (bv : before (.lock L.lock) = some (.lock v))
    (aw : after (.lock L.lock) = some (.lock w))
    (same : ∀ l, l ≠ .lock L.lock → before l = after l) (ag : (store γ).Agrees before G) :
    (store γ).Keeps before G (setMutex G L.lock w) ∧
      Heap.DomLe after before ∧ (store γ).Agrees after (setMutex G L.lock w) := by
  refine ⟨fun l e => act_only_lock _ (fun le => by rw [le, bv] at e; cases e), ?_, ?_⟩
  · intro l has
    by_cases e : l = .lock L.lock
    · subst l
      simp [bv]
    · rwa [same l e]
  · intro l x get
    by_cases e : l = .lock L.lock
    · subst l
      rw [aw] at get
      cases get
      simp [setMutex, store, upd]
    · rw [act_only_lock _ e]
      exact ag l x ((same l e).trans get)

private theorem disjoint_wait_not_self
    (h : Heap.Disjoint (L.waiting (γ := γ) t) (L.held t)) : False := by
  have fail := h (.lock (L.waitToken t))
  simp [MutexLayout.waiting, MutexLayout.held, Heap.union, lockCell,
    Ne.symm (lock_ne_wait L t)] at fail

private theorem disjoint_inside_owner {u : Nat}
    (h : Heap.Disjoint (L.inside t B) (L.held u)) : u = t := by
  by_contra ne
  have fail := h (.lock (L.heldToken t))
  have nt : some t ≠ some u := fun eq => ne (Option.some.inj eq).symm
  simp [MutexLayout.inside, MutexLayout.held, MutexLayout.waiting, Heap.union, lockCell,
    Ne.symm (lock_ne_held L t), Ne.symm (wait_ne_held L u t), marker_at, nt] at fail

private theorem disjoint_inside_free {payload : ResourceHeap γ}
    (h : Heap.Disjoint (L.inside t B) (L.free payload)) : False := by
  have fail := h (.lock (L.heldToken t))
  simp [MutexLayout.inside, MutexLayout.free, Heap.union, lockCell,
    Ne.symm (lock_ne_held L t), marker_at] at fail

theorem acquire_ok (noLocks : ∀ B, R B → ∀ b, B (.lock b) = none) :
    PrimOk (S := store γ) (MutexInvariant L R) acquire
      (fun _ h' => ∃ B, R B ∧ h' = L.inside t B) t [L.lock] (L.waiting t) := by
  intro hI iI disj G ag
  rcases iI with ⟨B, valid, rfl⟩ | ⟨u, rfl⟩
  · have free := valid_owner ag (free_lock L t B)
    change (¬ ∃ d, G.ps.locks L.lock = some (t, d)) ∧ _
    refine ⟨by simp [free], ?_⟩
    rintro r G' ⟨_, _, rfl⟩
    have ⟨keeps, dom, agrees⟩ := redistribute (free_lock L t B)
      (occupied_lock L t t B (noLocks B valid)) (transfer_other L t B (noLocks B valid)) ag
    exact ⟨keeps, L.inside t B, L.held t, occupied_disjoint L t B (noLocks B valid), dom, agrees,
      Or.inr ⟨t, rfl⟩, B, valid, rfl⟩
  · have held := valid_owner ag (held_lock L u t)
    change (¬ ∃ d, G.ps.locks L.lock = some (t, d)) ∧ _
    refine ⟨?_, ?_⟩
    · rintro ⟨d, he⟩
      have same : u = t := congrArg Prod.fst (Option.some.inj (held.symm.trans he))
      subst u
      exact disjoint_wait_not_self disj
    · rintro r G' ⟨free, _, _⟩
      change G.ps.locks L.lock = none at free
      rw [held] at free
      cases free

theorem release_ok (noLocks : ∀ B, R B → ∀ b, B (.lock b) = none) (valid : R B) :
    PrimOk (S := store γ) (MutexInvariant L R) release
      (fun _ h' => h' = L.waiting t) t [L.lock] (L.inside t B) := by
  intro hI iI disj G ag
  rcases iI with ⟨payload, _, rfl⟩ | ⟨u, rfl⟩
  · exact (disjoint_inside_free disj).elim
  · have e := disjoint_inside_owner disj
    subst u
    have locked := occupied_lock L t t B (noLocks B valid)
    have own := valid_owner ag locked
    refine ⟨fun bad => bad own, ?_⟩
    rintro r G' ⟨_, rfl⟩
    have ⟨keeps, dom, agrees⟩ := redistribute locked (free_lock L t B)
      (fun l away => (transfer_other L t B (noLocks B valid) l away).symm) ag
    exact ⟨keeps, L.waiting t, L.free B, waiting_disjoint L t B (noLocks B valid), dom, agrees,
      Or.inl ⟨B, valid, rfl⟩, rfl⟩

end Silmaril.Proofs.Process.Mt.MaurerPGA
