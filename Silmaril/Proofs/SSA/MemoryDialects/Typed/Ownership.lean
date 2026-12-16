module

public import Silmaril.SSA.MemoryDialects.Typed.Ownership.Defs
import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed

variable {X : Type} {pass own : Bool} {c : Code X}

private theorem invert (g : Guarded pass own c) {a : Actions.Act} {κ : Actions.R a → Code X}
    (eq : c = SSA.Tree.node a κ) (hn : a.kind ≠ .inr .stop) :
    (needs pass a.kind → own) ∧ ∀ b, Guarded pass (keeps pass own a.kind b) (κ b) := by
  cases g with
  | ended he _ => exact (not_ended_node hn (eq ▸ he)).elim
  | node required cont =>
    cases SSA.Tree.node_act_inj eq
    cases SSA.Tree.node_inj eq
    exact ⟨required, cont⟩

private theorem exit_permission (g : Guarded pass own c) (he : Ended c) (hp : pass) : own := by
  cases g with
  | ended _ hx => exact hx hp
  | @node _ a κ req _ =>
    have hk : a.kind = .inr .stop := Classical.byContradiction fun hn => not_ended_node hn he
    exact req (by rwa [hk])

private theorem number_inj : Function.Injective number := by
  intro i j eq
  cases i <;> cases j <;> simp_all [number]

variable {t : Nat} {op : Sync} {ctrl next : Control} {o : Holder}

private structure Bank (pass : Bool) (ctrl : Control) (o : Holder) : Prop where
  lock : ∀ l, ctrl.lock l = .free → o = .mutex l
  result : ∀ a, pass → ctrl.thread a = .ended → o = .result a

private def sends (pass : Bool) : Sync → Bool
  | .newLock _ | .release _ => true
  | .fork _ | .finish => pass
  | _ => false

private def moved (pass : Bool) (o : Holder) (t : Nat) : Sync → Holder
  | .newLock l | .release l => .mutex l
  | .acquire _ | .destroy _ => .thread t
  | .fork a => if pass then .thread a else o
  | .finish => if pass then .result t else o
  | .join _ => if pass then .thread t else o
  | .detach _ | .fence => o

private theorem actor_live (ok : ctrl.step t op = .ok next) : (ctrl.thread t).live := by
  cases hv : (ctrl.thread t).live <;> simp_all [Control.step]

private theorem moved_transfer (bank : Bank pass ctrl o) (ok : ctrl.step t op = .ok next)
    (right : sends pass op → o = .thread t) :
    Transfer (fun _ => o) t op (fun _ => moved pass o t op) := by
  intro _
  have live := actor_live ok
  cases op with
  | fence | detach => exact Or.inl rfl
  | newLock | release => exact Or.inr (by rw [right rfl]; rfl)
  | finish | fork =>
    cases pass
    · exact Or.inl rfl
    · exact Or.inr (by rw [right rfl]; rfl)
  | acquire l | destroy l =>
    have free : ctrl.lock l = .free := by
      cases hs : ctrl.lock l <;> simp_all [Control.step]
    exact Or.inr (by rw [bank.lock l free]; rfl)
  | join a =>
    cases pass
    · exact Or.inl rfl
    · have ended : ctrl.thread a = .ended := by
        cases hs : ctrl.thread a <;> simp_all [Control.step]
      exact Or.inr (by rw [bank.result a rfl ended]; rfl)

private theorem peer {u : Nat} (mv : Transfer (fun _ => o) t op (fun _ => moved pass o t op))
    (neq : u ≠ t) (ho : o = .thread u) : moved pass o t op = .thread u := by
  rcases mv 0 with same | link
  · exact same.trans ho
  · cases op <;> simp_all [Sync.link]

private structure Changes (ctrl next : Control) (t : Nat) (op : Sync) : Prop where
  live : ∀ u, (next.thread u).live → (ctrl.thread u).live ∨ op = .fork u
  ended : ∀ u, next.thread u = .ended →
    (ctrl.thread u = .ended ∧ op ≠ .join u) ∨ (op = .finish ∧ u = t)
  free : ∀ l, next.lock l = .free →
    (ctrl.lock l = .free ∧ op ≠ .acquire l ∧ op ≠ .destroy l) ∨
      op = .newLock l ∨ op = .release l

private theorem changes (ok : ctrl.step t op = .ok next) : Changes ctrl next t op := by
  have live := actor_live ok
  cases op <;> simp [Control.step, live] at ok
  all_goals try split at ok
  all_goals try contradiction
  all_goals try simp_all only [Reply.ok.injEq]
  all_goals subst next
  all_goals constructor <;> intro u hx <;> simp_all [Function.update_apply, Thread.live]
  all_goals grind

private theorem Bank.advance (bank : Bank pass ctrl o) (h : Changes ctrl next t op)
    (mv : Transfer (fun _ => o) t op (fun _ => moved pass o t op)) :
    Bank pass next (moved pass o t op) where
  lock l hf := by
    rcases h.free l hf with ⟨old, na, nd⟩ | rfl | rfl
    · have ho := bank.lock l old
      rcases mv 0 with same | link
      · exact same.trans ho
      · cases op <;> simp_all [Sync.link]
    · rfl
    · rfl
  result a hp he := by
    rcases h.ended a he with ⟨old, nj⟩ | ⟨rfl, rfl⟩
    · have ho := bank.result a hp old
      rcases mv 0 with same | link
      · exact same.trans ho
      · cases op <;> simp_all [Sync.link]
    · simp [moved, hp]

variable [Nominal Nat X] {σ σ' : State X} {i : Thr Nat} {h h' : Store}
  {a : Actions.Act} {κ : Actions.R a → Code X} {s s' : World Slot} {e : Event Slot}

theorem continuation (ht : σ.tree i = some (SSA.Tree.node a κ)) (r : Actions.R a) :
    HasSupp (κ r) := by
  rcases a with ⟨k, v⟩
  obtain ⟨D, hd⟩ := Nominal.exists_supports (𝔸 := Nat) σ
  obtain ⟨E, he⟩ := Nominal.exists_supports (𝔸 := Nat) (show Actions.Ret k from r)
  exact ⟨D ∪ E, SSA.Tree.supports_sub_of_supports (St.supports_tree hd ht)
    Finset.subset_union_left (he.mono (by simp))⟩

private def Ready (pass : Bool) (o : Holder) (i : Thr Nat) (c : Code X) : Prop :=
  ∃ own : Bool, (own → o = .thread (number i)) ∧ Guarded pass own c

private structure Inv (pass : Bool) (σ : State X) (ctrl : Control) (o : Holder) : Prop where
  bank : Bank pass ctrl o
  ready : ∀ i c, σ.tree i = some c → (ctrl.thread (number i)).live → Ready pass o i c

private theorem Inv.local (inv : Inv pass σ ctrl o)
    (ht : σ.tree i = some (SSA.Tree.node a κ)) (live : (ctrl.thread (number i)).live)
    (hn : a.kind ≠ .inr .stop) :
    ∃ own : Bool, (own → o = .thread (number i)) ∧ (needs pass a.kind → own) ∧
      ∀ b, Guarded pass (keeps pass own a.kind b) (κ b) := by
  obtain ⟨n, rights, g⟩ := inv.ready i _ ht live
  exact ⟨n, rights, invert g rfl hn⟩

private theorem Inv.base {k : I.sig.Kind} {v : I.sig.Arg k} {κ : I.sig.Ret k → Code X}
    (inv : Inv pass σ ctrl o) (ht : σ.tree i = some (SSA.Tree.node ⟨.inl k, v⟩ κ))
    (live : (ctrl.thread (number i)).live) (b : I.sig.Ret k) :
    o = .thread (number i) ∧ Inv pass (σ.setTree i (κ b)) ctrl o := by
  obtain ⟨n, rights, req, next⟩ := inv.local ht live (fun h => nomatch h)
  have ho := rights (req rfl)
  refine ⟨ho, inv.bank, fun j c hc hj => ?_⟩
  by_cases eq : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht b)] at hc
    cases hc
    exact ⟨_, fun _ => ho, next b⟩
  · rw [St.tree_setTree_of_ne eq] at hc
    exact inv.ready _ _ hc hj

private theorem Inv.peer (inv : Inv pass σ ctrl o)
    (mv : Transfer (fun _ => o) (number i) op (fun _ => moved pass o (number i) op))
    {j : Thr Nat} (hn : j ≠ i) (ht : σ.tree j = some c) (live : (ctrl.thread (number j)).live) :
    Ready pass (moved pass o (number i) op) j c := by
  obtain ⟨n, rights, g⟩ := inv.ready j c ht live
  exact ⟨n, fun h => Typed.peer mv (number_inj.ne hn) (rights h), g⟩

private theorem Inv.resume (inv : Inv pass σ ctrl o) (ok : ctrl.step (number i) op = .ok next)
    (mv : Transfer (fun _ => o) (number i) op (fun _ => moved pass o (number i) op))
    (ht : σ.tree i = some (SSA.Tree.node a κ)) (b : Actions.R a)
    (self : Ready pass (moved pass o (number i) op) i (κ b))
    {j : Thr Nat} (tree : (σ.setTree i (κ b)).tree j = some c)
    (live : (next.thread (number j)).live) (old : op ≠ .fork (number j)) :
    Ready pass (moved pass o (number i) op) j c := by
  by_cases eq : j = i
  · subst j
    rw [St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) (continuation ht b)] at tree
    cases tree
    exact self
  · rw [St.tree_setTree_of_ne eq] at tree
    exact inv.peer mv eq tree (((changes ok).live _ live).resolve_right old)

private theorem Inv.sync (inv : Inv pass σ ctrl o) (ok : ctrl.step (number i) op = .ok next)
    (right : sends pass op → o = .thread (number i))
    (ht : σ.tree i = some (SSA.Tree.node a κ)) (b : Actions.R a)
    (self : Ready pass (moved pass o (number i) op) i (κ b))
    (other : ∀ j c, σ'.tree j = some c →
      Ready pass (moved pass o (number i) op) j c ∨
        ((σ.setTree i (κ b)).tree j = some c ∧ op ≠ .fork (number j))) :
    ∃ q, Transfer (fun _ => o) (number i) op (fun _ => q) ∧ Inv pass σ' next q := by
  have mv := moved_transfer inv.bank ok right
  refine ⟨_, mv, inv.bank.advance (changes ok) mv, fun j c hc live => ?_⟩
  rcases other j c hc with ready | ⟨tree, old⟩
  · exact ready
  · exact inv.resume ok mv ht b self tree live old

private theorem Inv.finish (inv : Inv pass σ ctrl o)
    (ok : ctrl.step (number i) .finish = .ok next) (ht : σ.tree i = some c) (he : Ended c) :
    ∃ q, Transfer (fun _ => o) (number i) .finish (fun _ => q) ∧ Inv pass σ next q := by
  have live := actor_live ok
  obtain ⟨n, rights, g⟩ := inv.ready i c ht live
  have mv := moved_transfer inv.bank ok (fun hp => rights (exit_permission g he hp))
  refine ⟨_, mv, inv.bank.advance (changes ok) mv, fun j tr hc hj => ?_⟩
  have ne : j ≠ i := by
    rintro rfl
    simp [Control.step, live] at ok
    subst next
    simp only [Function.update_self] at hj
    split at hj <;> contradiction
  exact inv.peer mv ne hc (((changes ok).live _ hj).resolve_right (by simp))

private theorem Inv.control (inv : Inv pass σ ctrl o)
    (issue : Issue (fun _ => false) σ h (.sync t op) σ' h')
    (ok : ctrl.step t op = .ok next) :
    ∃ q, Transfer (fun _ => o) t op (fun _ => q) ∧ Inv pass σ' next q := by
  have live := actor_live ok
  cases issue with
  | finish ht he => exact inv.finish ok ht he
  | @choice i b κ ht =>
    simp [Control.step, live] at ok
    subst next
    exact ⟨o, fun _ => .inl rfl, (inv.base ht live b).2⟩
  | @fork i a κ ht _ _ =>
    obtain ⟨n, rights, req, cont⟩ := inv.local ht live (fun h => nomatch h)
    refine inv.sync ok (fun hp => rights (req hp)) ht (.inl a)
      ⟨_, ?_, cont (.inl a)⟩ ?_
    · change (n && !pass) = true → _
      cases pass <;> simp [moved]
      exact rights
    · intro j c hc
      by_cases eq : j = .inl a
      · subst j
        rw [St.tree_addThr_self _ _ (continuation ht (.inr .unit))] at hc
        cases hc
        exact .inl ⟨pass, fun hp => by simp [moved, number, hp], cont (.inr .unit)⟩
      · rw [St.tree_addThr_of_ne eq] at hc
        exact .inr ⟨hc, fun e => eq (number_inj (Sync.fork.inj e).symm)⟩
  | @join i a κ ht _ =>
    obtain ⟨n, rights, _, cont⟩ := inv.local ht live (fun h => nomatch h)
    refine inv.sync ok (by simp [sends]) ht .unit ⟨_, ?_, cont .unit⟩ ?_
    · change (pass || n) = true → _
      cases pass <;> simp [moved]
      exact rights
    · intro j c hc
      by_cases eq : j = .inl a
      · subst j
        rw [St.tree_dropThr_self] at hc
        contradiction
      · rw [St.tree_dropThr_of_ne eq] at hc
        exact .inr ⟨hc, by simp⟩
  | detach ht _ =>
    obtain ⟨n, rights, _, cont⟩ := inv.local ht live (fun h => nomatch h)
    refine inv.sync ok (by simp [sends]) ht .unit ⟨n, rights, cont .unit⟩ ?_
    intro j c hc
    rw [St.tree_detach] at hc
    exact .inr ⟨hc, by simp⟩
  | @newLock i l κ ht _ _ =>
    obtain ⟨n, rights, req, cont⟩ := inv.local ht live (fun h => nomatch h)
    exact inv.sync ok (fun _ => rights (req rfl)) ht l ⟨false, by simp, cont l⟩
      (fun _ _ hc => .inr ⟨hc, by simp⟩)
  | release ht _ =>
    obtain ⟨n, rights, req, cont⟩ := inv.local ht live (fun h => nomatch h)
    exact inv.sync ok (fun _ => rights (req rfl)) ht .unit ⟨false, by simp, cont .unit⟩
      (fun _ _ hc => .inr ⟨hc, by simp⟩)
  | acquire ht _ | destroy ht _ =>
    obtain ⟨n, _, _, cont⟩ := inv.local ht live (fun h => nomatch h)
    exact inv.sync ok (by simp [sends]) ht .unit ⟨true, fun _ => rfl, cont .unit⟩
      (fun _ _ hc => .inr ⟨hc, by simp⟩)

private theorem Inv.memory {addr k} (inv : Inv pass σ ctrl o)
    (issue : Issue (fun _ => false) σ h (.cell t addr k) σ' h') (live : (ctrl.thread t).live) :
    o = .thread t ∧ Inv pass σ' ctrl o := by
  cases issue with
  | read ht | write ht | free ht | alloc ht _ _ _ _ => exact inv.base ht live _
  | cas no => contradiction

private theorem Inv.owns {es : List (Event Slot)} (inv : Inv pass σ s.control o)
    (log : Schedule (fun _ => false) σ h es σ' h') (path : (sc Slot).Path s es s') :
    ∃ q, Owns (fun _ => o) es (fun _ => q) := by
  induction log generalizing s o with
  | nil => exact ⟨o, .nil⟩
  | cons issue log ih =>
    cases path with
    | silent no _ => exact no.elim
    | visible st rest =>
      change SCStep _ _ _ at st
      cases st with
      | @cell _ addr _ v live _ _ =>
        obtain ⟨right, inv'⟩ := inv.memory issue live
        obtain ⟨q, own⟩ := ih (s := s.put addr v) inv' rest
        exact ⟨q, .cell right own⟩
      | sync ok =>
        obtain ⟨_, mv, inv'⟩ := inv.control issue ok
        obtain ⟨q, own⟩ := ih inv' rest
        exact ⟨q, .sync mv own⟩

theorem guarded_owns {es : List (Event Slot)} (check : Guarded pass true c) (hs : HasSupp c)
    (log : prefixes (fun _ => false) (St.init c) h es) (ok : (scObs (start h)).feasible es) :
    ∃ q, Owns (fun _ => .thread 0) es (fun _ => q) := by
  obtain ⟨_, _, log⟩ := log
  obtain ⟨_, path⟩ := ok
  refine Inv.owns (pass := pass) ?_ log path
  constructor
  · constructor
    · intro l bad
      contradiction
    · intro a _ bad
      simp [start, World.initial, Control.initial, Function.update_apply] at bad
      split at bad <;> contradiction
  · intro i tr ht _
    have hi := St.mem_threads.mpr ⟨_, ht⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst i
    rw [St.tree_init_main hs] at ht
    cases ht
    exact ⟨true, fun _ => rfl, check⟩

end Silmaril.Proofs.SSA.MemoryDialects.Typed
