module

public import Silmaril.SSA.DeadlockOutcomes.Locks.Defs
import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-!
# Checking all interleavings of the two-lock example

A finite search is justified by inversion and construction of Krishnaswami's
actual pool steps. A premature cutoff invalidates the certificate.
-/

universe u

namespace SSA.DeadlockOutcomes.Locks.Proofs

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {w : W} {locks : Bool → 𝔸} {tid : 𝔸}

private structure View where
  todo : Bool → List Cmd
  held : Bool → Bool

private def initial (swap : Bool) : View :=
  ⟨fun b => script (b && swap), fun _ => false⟩

private def advance (s : View) (i : Bool) (cs : List Cmd) (k v : Bool) : View :=
  ⟨Function.update s.todo i cs, Function.update s.held k v⟩

private def next (s : View) (i : Bool) : Option View :=
  match s.todo i with
  | [] => none
  | .take k :: cs => if s.held k then none else some (advance s i cs k true)
  | .give k :: cs => some (advance s i cs k false)

private def legal (s : View) (i : Bool) : Bool :=
  match s.todo i with
  | .give k :: _ => s.held k
  | _ => true

private def moves (s : View) := (next s false).toList ++ (next s true).toList

private def finished (s : View) := (s.todo false).isEmpty && (s.todo true).isEmpty

private inductive Mark
  | success | blocked | invalid
  deriving DecidableEq

private def explore : Nat → View → List Mark
  | 0, _ => [.invalid]
  | n + 1, s =>
    if legal s false && legal s true then
      if (moves s).isEmpty then [if finished s then .success else .blocked]
      else (moves s).flatMap (explore n)
    else [.invalid]

private def who (tid : 𝔸) : Bool → Thr 𝔸
  | false => Thr.main
  | true => .inl tid

private def status : Bool → LockSt
  | false => .free
  | true => .held

private structure Models (locks : Bool → 𝔸) (tid : 𝔸) (σ : St 𝔸 S PUnit) (s : View) : Prop where
  distinct : Function.Injective locks
  threads : σ.threads = {Sum.inl tid, Thr.main}
  tree : ∀ i, σ.tree (who tid i) = some (code locks i (s.todo i))
  table : ∀ k, σ.lk.val (locks k) = some (status (s.held k))

variable {σ σ' : St 𝔸 S PUnit} {s s' : View}

private theorem supported (i : Bool) (cs : List Cmd) :
    HasSupp (code (S := S) locks i cs) := by
  induction cs with
  | nil =>
    cases i
    · exact Tree.finSupp_ret PUnit.unit
    · exact Tree.finSupp_node_const _ (Tree.finSupp_ret PUnit.unit)
  | cons c cs ih =>
    cases c <;> exact Tree.finSupp_node_const _ ih

private theorem models_initial (h : Function.Injective locks) (swap : Bool) :
    Models locks tid (start (S := S) locks tid swap) (initial swap) := by
  have hn : locks false ≠ locks true := fun e => Bool.noConfusion (h e)
  unfold start
  refine ⟨h, by rw [St.threads_addThr, St.threads_setLock, St.threads_setLock, St.threads_init],
    ?_, ?_⟩
  · rintro (_ | _) <;> simp only [who, initial, Bool.false_and, Bool.true_and]
    · rw [St.tree_addThr_of_ne (by simp [Thr.main]), St.tree_setLock, St.tree_setLock,
        St.tree_init_main (supported _ _)]
    · exact St.tree_addThr_self _ _ (supported _ _)
  · rintro (_ | _) <;> simp [St.lk_addThr, St.lk_setLock, hn, initial, status]

omit [Infinite 𝔸] in
private theorem Models.index (hm : Models locks tid σ s) {j : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R PUnit} (ht : σ.tree j = some t) :
    ∃ i, j = who tid i ∧ t = code locks i (s.todo i) := by
  have hj := St.mem_threads.mpr ⟨_, ht⟩
  rw [hm.threads, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ⟨true, rfl, Option.some.inj (ht.symm.trans (hm.tree true))⟩
  · exact ⟨false, rfl, Option.some.inj (ht.symm.trans (hm.tree false))⟩

private theorem Models.update (hm : Models locks tid σ s) (i : Bool) (cs : List Cmd) (k v : Bool) :
    Models locks tid ((σ.setTree (who tid i) (code locks i cs)).setLock (locks k) (status v))
      (advance s i cs k v) := by
  refine ⟨hm.distinct, by rw [St.threads_setLock, St.threads_setTree, hm.threads], ?_, ?_⟩
  · intro j
    rw [St.tree_setLock]
    by_cases e : j = i
    · subst j
      rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, hm.tree i⟩) (supported _ _)]
      simp [advance]
    · have hn : who tid j ≠ who tid i := by cases i <;> cases j <;> simp_all [who, Thr.main]
      rw [St.tree_setTree_of_ne hn, hm.tree]
      simp [advance, e]
  · intro j
    rw [St.lk_setLock, St.lk_setTree]
    by_cases e : j = k
    · subst j
      simp [advance]
    · have hn : locks j ≠ locks k := fun eq => e (hm.distinct eq)
      simp [advance, e, hn, hm.table]

private theorem moves_iff : s' ∈ moves s ↔ ∃ i, next s i = some s' := by
  simp [moves, Bool.exists_bool]

private theorem Models.realize (hm : Models locks tid σ s) (hl : ∀ i, legal s i)
    (hmv : s' ∈ moves s) : ∃ σ', M.PoolStep σ w ∅ σ' w ∧ Models locks tid σ' s' := by
  obtain ⟨i, hi⟩ := moves_iff.mp hmv
  have ht := hm.tree i
  specialize hl i
  cases e : s.todo i with
  | nil => simp [next, e] at hi
  | cons c cs =>
    cases c with
    | take k =>
      cases hk : s.held k
      · simp only [next, e, hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hi
        subst s'
        rw [e, code] at ht
        exact ⟨_, .acquire ht (by rw [hm.table, hk]; rfl), hm.update i cs k true⟩
      · simp [next, e, hk] at hi
    | give k =>
      simp only [legal, e] at hl
      simp only [next, e, Option.some.injEq] at hi
      subst s'
      rw [e, code] at ht
      exact ⟨_, .release ht (by rw [hm.table, hl]; rfl), hm.update i cs k false⟩

omit [Infinite 𝔸] in
private theorem Models.head (hm : Models locks tid σ s) {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R PUnit}
    (ht : σ.tree i = some (Tree.node a κ)) :
    a.kind = .inr .stop ∨ a.kind = .inr .acquire ∨ a.kind = .inr .release := by
  obtain ⟨b, _, he⟩ := hm.index ht
  cases e : s.todo b with
  | nil =>
    rw [e, code] at he
    split at he
    · exact .inl (Tree.node_kind_eq he)
    · exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | cons c cs =>
    cases c <;> rw [e, code] at he
    · exact .inr (.inl (Tree.node_kind_eq he))
    · exact .inr (.inr (Tree.node_kind_eq he))

omit [Infinite 𝔸] in
private theorem Models.take (hm : Models locks tid σ s) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ : PUnit → Tree (thrSig 𝔸 S).R PUnit}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ)) :
    ∃ b k cs, i = who tid b ∧ ℓ = locks k ∧ s.todo b = .take k :: cs ∧
      κ PUnit.unit = code locks b cs := by
  obtain ⟨b, hi, he⟩ := hm.index ht
  cases e : s.todo b with
  | nil =>
    rw [e, code] at he
    split at he
    · cases Tree.node_kind_eq he
    · exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | cons c cs =>
    cases c <;> rw [e, code] at he
    · obtain ⟨hl, hk⟩ := Tree.node_mk_inj he
      exact ⟨b, _, cs, hi, hl, e, congrFun hk _⟩
    · cases Tree.node_kind_eq he

omit [Infinite 𝔸] in
private theorem Models.give (hm : Models locks tid σ s) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ : PUnit → Tree (thrSig 𝔸 S).R PUnit}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ)) :
    ∃ b k cs, i = who tid b ∧ ℓ = locks k ∧ s.todo b = .give k :: cs ∧
      κ PUnit.unit = code locks b cs := by
  obtain ⟨b, hi, he⟩ := hm.index ht
  cases e : s.todo b with
  | nil =>
    rw [e, code] at he
    split at he
    · cases Tree.node_kind_eq he
    · exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | cons c cs =>
    cases c <;> rw [e, code] at he
    · cases Tree.node_kind_eq he
    · obtain ⟨hl, hk⟩ := Tree.node_mk_inj he
      exact ⟨b, _, cs, hi, hl, e, congrFun hk _⟩

private theorem Models.reflect (hm : Models locks tid σ s) {B : Finset 𝔸} {v : W}
    (hs : M.PoolStep σ w B σ' v) :
    B = ∅ ∧ v = w ∧ ∃ s' ∈ moves s, Models locks tid σ' s' := by
  cases hs with
  | acquire ht hk =>
    obtain ⟨b, k, cs, rfl, rfl, hs, he⟩ := hm.take ht
    have hf : s.held k = false := by
      rw [hm.table] at hk
      cases e : s.held k <;> simp [e, status] at hk ⊢
    rw [he]
    exact ⟨rfl, rfl, _, moves_iff.mpr ⟨b, by simp [next, hs, hf]⟩, hm.update b cs k true⟩
  | release ht _ =>
    obtain ⟨b, k, cs, rfl, rfl, hs, he⟩ := hm.give ht
    rw [he]
    exact ⟨rfl, rfl, _, moves_iff.mpr ⟨b, by simp [next, hs]⟩, hm.update b cs k false⟩
  | base ht _ _ | fork ht _ _ | newlock ht _ _ | join ht _ | detach ht _ | destroy ht _ =>
    rcases hm.head ht with e | e | e <;> cases e

private theorem Models.noFault (hm : Models locks tid σ s) (hl : ∀ i, legal s i) :
    ¬ M.PoolFault σ w := by
  intro h
  cases h with
  | acquire ht hk =>
    obtain ⟨_, _, _, _, rfl, _⟩ := hm.take ht
    rw [hm.table] at hk
    cases hk
  | release ht hk =>
    obtain ⟨b, k, _, _, rfl, hs, _⟩ := hm.give ht
    have he : s.held k = true := by simpa [legal, hs] using hl b
    exact hk (by rw [hm.table, he]; rfl)
  | base ht _ | join ht _ | detach ht _ | destroy ht _ =>
    rcases hm.head ht with e | e | e <;> cases e

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem ended_code (i : Bool) (cs : List Cmd) :
    Ended (code (S := S) locks i cs) ↔ cs = [] := by
  cases cs with
  | nil =>
    cases i
    · exact iff_of_true (ended_ret _) rfl
    · exact iff_of_true (ended_stop _) rfl
  | cons c cs =>
    cases c
    · exact iff_of_false (not_ended_acquire _ _) (by simp)
    · exact iff_of_false (not_ended_release _ _) (by simp)

omit [Infinite 𝔸] in
private theorem Models.done (hm : Models locks tid σ s) :
    σ.Done PUnit.unit ↔ finished s := by
  have hf : finished s ↔ ∀ i, s.todo i = [] := by
    simp [finished, Bool.forall_bool]
  rw [St.done_iff, hf]
  constructor
  · exact fun h i => (ended_code _ _).mp (h.2 _ _ (hm.tree i))
  · intro h
    refine ⟨?_, fun _ _ ht => ?_⟩
    · simpa [who, h, code] using hm.tree false
    · obtain ⟨i, _, rfl⟩ := hm.index ht
      exact (ended_code _ _).mpr (h i)

omit [Infinite 𝔸] in
private theorem Models.noBot (hm : Models locks tid σ s) : ¬ ∃ i, σ.tree i = some ⊥ := by
  rintro ⟨i, ht⟩
  obtain ⟨j, _, he⟩ := hm.index ht
  cases e : s.todo j with
  | nil => exact not_ended_bot (he.symm ▸ (ended_code j _).mpr e)
  | cons c cs =>
    cases c <;> rw [e, code] at he <;> exact Tree.bot_ne_node _ _ he

omit [Infinite 𝔸] in
private theorem Models.disabled (hm : Models locks tid σ s) (he : moves s = []) :
    ∀ i, ¬ σ.Enabled i := by
  rintro i ⟨_, ht, en⟩
  obtain ⟨j, _, rfl⟩ := hm.index ht
  have hn : next s j = none := by
    cases e : next s j with
    | none => rfl
    | some m =>
      have hh := moves_iff.mpr ⟨j, e⟩
      simp [he] at hh
  cases e : s.todo j with
  | nil => exact en.1 ((ended_code _ _).mpr e)
  | cons c cs =>
    cases c with
    | give k => simp [next, e] at hn
    | take k =>
      have hk : s.held k = true := by simpa [next, e] using hn
      rw [e, code, St.enabledT_acquire_iff, hm.table, hk] at en
      exact en rfl

private theorem Models.stuck (hm : Models locks tid σ s) (hl : ∀ i, legal s i) :
    M.PoolStuck σ w ↔ moves s = [] ∧ ¬ finished s := by
  constructor
  · rintro (⟨hd, he⟩ | ⟨_, _, _, _, ht, _⟩)
    · refine ⟨?_, fun hf => hd ⟨_, hm.done.mpr hf⟩⟩
      cases e : moves s with
      | nil => rfl
      | cons t ts =>
        obtain ⟨_, hs, _⟩ := hm.realize (M := M) (w := w) hl (s' := t) (by simp [e])
        obtain ⟨i, hi⟩ := hs.enabled
        exact (he i hi).elim
    · rcases hm.head ht with e | e | e <;> cases e
  · rintro ⟨hn, hd⟩
    exact .inl ⟨fun ⟨_, hx⟩ => hd (hm.done.mp hx), hm.disabled hn⟩

private def tag (w : W) : Mark → Outcome (Res 𝔸 (PUnit.{u+1} × W))
  | .success => .exit (Res.mk ∅ (PUnit.unit, w))
  | .blocked => .deadlock
  | .invalid => .fault

variable {a : Outcome (Res 𝔸 (PUnit.{u+1} × W))}

private theorem Models.now (hm : Models locks tid σ s) (hl : ∀ i, legal s i) :
    a ∈ here M σ w ↔ moves s = [] ∧ a = tag w (if finished s then .success else .blocked) := by
  constructor
  · intro ha
    cases a with
    | exit r =>
      obtain ⟨_, hx, rfl⟩ := ha
      have hf := hm.done.mp hx
      have hn : s.todo false = [] ∧ s.todo true = [] := by simpa [finished] using hf
      exact ⟨by simp [moves, next, hn.1, hn.2], by simp [hf, tag]⟩
    | deadlock =>
      obtain ⟨hn, hf⟩ := (hm.stuck hl).mp ha
      exact ⟨hn, by simp [hf, tag]⟩
    | fault => exact (hm.noFault hl ha).elim
    | diverge => exact (hm.noBot ha).elim
  · rintro ⟨hn, rfl⟩
    split
    · exact ⟨_, hm.done.mpr ‹_›, rfl⟩
    · exact (hm.stuck hl).mpr ⟨hn, ‹_›⟩

/-- If the search finishes safely, it lists all possible outcomes, including
all blocking paths. This also rules out an infinite interleaving. -/
private theorem Models.exact (hm : Models locks tid σ s) {n : Nat}
    (hok : .invalid ∉ explore n s) :
    a ∈ pool M σ w ↔ ∃ b ∈ explore n s, a = tag w b := by
  induction n generalizing s σ a with
  | zero => simp [explore] at hok
  | succ n ih =>
    have hl : (legal s false && legal s true) = true := by
      by_contra he
      simp only [explore, he, ↓reduceIte, List.mem_singleton, not_true_eq_false] at hok
    have hall : ∀ i, legal s i := by simpa [Bool.forall_bool] using hl
    rw [pool_unfold, hm.now hall]
    by_cases hn : moves s = []
    · have hs : ∀ B τ v, ¬ M.PoolStep σ w B τ v := by
        intro B τ v h
        obtain ⟨_, _, _, hmem, _⟩ := hm.reflect h
        simp [hn] at hmem
      simp [explore, hl, hn, hs]
    · have hr : explore (n + 1) s = (moves s).flatMap (explore n) := by
        simp [explore, hl, hn]
      have safe : ∀ s' ∈ moves s, .invalid ∉ explore n s' := by
        intro s' hs hb
        exact hok (hr.symm ▸ List.mem_flatMap.mpr ⟨s', hs, hb⟩)
      simp only [hn, false_and, false_or, hr, List.mem_flatMap]
      constructor
      · rintro ⟨B, τ, v, b, hs, hb, rfl⟩
        obtain ⟨rfl, rfl, s', hmem, hm'⟩ := hm.reflect hs
        obtain ⟨m, he, eq⟩ := (ih hm' (safe _ hmem)).mp hb
        exact ⟨m, ⟨s', hmem, he⟩, restrict_empty.trans eq⟩
      · rintro ⟨m, ⟨s', hmem, he⟩, eq⟩
        obtain ⟨τ, hs, hm'⟩ := hm.realize (M := M) (w := w) hall hmem
        exact ⟨∅, τ, w, a, hs, (ih hm' (safe _ hmem)).mpr ⟨m, he, eq⟩, restrict_empty.symm⟩

private theorem checked (swap : Bool) (m : Mark) :
    m ∈ explore 9 (initial swap) ↔ m = .success ∨ (swap = true ∧ m = .blocked) := by
  cases swap <;> cases m <;> decide +kernel

/-- Both versions can return. Exactly the version with opposite acquisition
orders can block. Neither faults or diverges, for any base machine. -/
public theorem after_fork (h : Function.Injective locks) (swap : Bool) :
    pool M (start locks tid swap) w = results swap w := by
  have hn : .invalid ∉ explore 9 (initial swap) := by simp [checked]
  ext a
  rw [(models_initial h swap).exact hn]
  simp only [results, Set.mem_ofPred_eq, checked]
  constructor
  · rintro ⟨_, rfl | ⟨hs, rfl⟩, he⟩
    · exact .inl he
    · exact .inr ⟨hs, he⟩
  · rintro (he | ⟨hs, he⟩)
    · exact ⟨.success, .inl rfl, he⟩
    · exact ⟨.blocked, .inr ⟨hs, rfl⟩, he⟩

end SSA.DeadlockOutcomes.Locks.Proofs
