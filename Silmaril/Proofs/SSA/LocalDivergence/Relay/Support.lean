module

public import Silmaril.SSA.LocalDivergence.Relay.Support.Defs
import Silmaril.SSA.Krishnaswami.Ref.Term.Thms

/-! Renamings of thread nodes and iteration in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs

open Nom

variable {X : Type} [MulAction (FinPerm ℤ) X] (π : FinPerm ℤ)

private theorem smul_blocked : π • (blocked : Code X) = blocked := by
  unfold blocked
  erw [Tree.smul_node]
  apply congrArg
  funext e
  exact PEmpty.elim e

private theorem smul_acquire (l : ℤ) (c : Code X) :
    π • acquire l c = acquire (π l) (π • c) := Tree.smul_node π _ _

private theorem smul_release (hw : π wire = wire) (c : Code X) :
    π • release c = release (π • c) := by
  unfold release
  rw [Tree.smul_node]
  change Tree.node ⟨.inr .release, π wire⟩ (fun _ => π • c) = _
  rw [hw]

private theorem smul_newLock (r : Formula) (f : ℤ → Code X) :
    π • newLock r f = newLock (π • r) (fun l => π • f (π⁻¹ l)) :=
  Tree.smul_node π _ _

private theorem smul_readMsg (f : Msg → Code X) :
    π • readMsg f = readMsg (fun m => π • f (π⁻¹ • m)) :=
  Tree.smul_node π _ _

private theorem smul_writeMsg (m : Msg) (c : Code X) :
    π • writeMsg m c = writeMsg (π • m) (π • c) :=
  Tree.smul_node π _ _

private theorem smul_spawn (r : Formula) (child par : Code X) :
    π • spawn r child par = spawn (π • r) (π • child) (π • par) := by
  unfold spawn
  erw [Tree.smul_node]
  apply congrArg
  funext b
  cases b <;> rfl

private theorem smul_chooseKey (f : ℤ × ℕ → Code X) :
    π • chooseKey f = chooseKey (fun z => π • f (π⁻¹ • z)) :=
  Tree.smul_node π _ _

/-! ## Worker -/

private theorem smul_issue (w : Worker) (a : ℤ) (n : ℕ) (t : Task) :
    π • issue w a n t = issue (π • w) (π a) n (π • t) := by
  change Phase.rename π (issue w a n t) = issue (Worker.rename π w) (π a) n (π • t)
  cases h : w.credit <;> simp [issue, h, Worker.rename, π.injective.eq_iff] <;> split <;> rfl

private theorem smul_respond (hs : π seed = seed) (w : Worker) (t : Task) (m : Msg) :
    π • respond w t m = respond (π • w) (π • t) (π • m) := by
  cases t with
  | start b =>
    cases b
    · rfl
    · change π • issue w seed 0 (.awaitId seed) = issue (π • w) seed 0 (.awaitId seed)
      rw [smul_issue]
      change issue (π • w) (π seed) 0 (.awaitId (π seed)) = _
      rw [hs]
  | awaitKey =>
    cases m <;> try rfl
    exact smul_issue π _ _ _ _
  | awaitId a => cases m <;> rfl
  | check a y n =>
    cases m <;> try rfl
    case proof ℓ z x j =>
      change π • (if z = y ∧ x = w.key ∧ j = n then _ else _) =
        if π z = π y ∧ π x = π w.key ∧ j = n then _ else _
      simp only [π.injective.eq_iff]
      split
      · exact smul_issue π _ _ _ _
      · rfl

private theorem smul_workerStep (hs : π seed = seed) (hw : π wire = wire)
    (w : Worker) (f : Phase → Code X) (hf : ∀ q, π • f q = f (π • q)) (q : Phase) :
    π • workerStep w f q = workerStep (π • w) f (π • q) := by
  change π • workerStep w f q = workerStep (π • w) f (Phase.rename π q)
  cases q <;> simp only [Phase.rename, workerStep]
  case take a => rw [smul_acquire, hw, hf]; rfl
  case look a =>
    rw [smul_readMsg]
    apply congrArg
    funext m
    rw [hf, smul_respond π hs, smul_inv_smul]
  case make a n t =>
    rw [smul_newLock, smul_sign]
    apply congrArg
    funext l
    rw [hf]
    change f (.collect (π a) n (π • t) (π (π⁻¹ l))) = _
    rw [FinPerm.apply_inv_self]
  case collect a n t l => rw [smul_acquire, hf]; rfl
  case write m t => rw [smul_writeMsg, hf]; rfl
  case give m t => rw [smul_release π hw, hf]; rfl
  case blocked => exact smul_blocked π

theorem smul_work (hπ : ∀ a ∈ params, π a = a) (w : Worker) (q : Phase) :
    π • work (X := X) w q = work (π • w) (π • q) := by
  apply Tree.smul_dagger
  intro k
  exact smul_workerStep π (hπ seed (by simp [params])) (hπ wire (by simp [params])) w _
    (fun p => Tree.smul_ret π (Sum.inr p)) k

/-! ## Parent -/

private theorem smul_select (prev : Option ℤ) (n : ℕ) :
    π • select prev n = select (π • prev) n := by
  cases prev <;> cases n <;> rfl

private theorem smul_updated (a : Tag) (y : ℤ) :
    π • updated a y = updated (π • a) (π y) := by
  change (a.1, π (if a.1 = 0 then y else a.2)) =
    (a.1, if a.1 = 0 then π y else π a.2)
  split <;> rfl

private theorem smul_advance (a : Tag) : π • advance a = advance (π • a) := rfl

private theorem accepts_smul (hs : π seed = seed) (a : Tag) (m : Msg) :
    accepts (π • a) (π • m) = accepts a m := by
  have h (x : ℤ) : π x = seed ↔ x = seed := by
    nth_rw 1 [← hs]
    exact π.injective.eq_iff
  cases m <;> simp [accepts, h, π.injective.eq_iff]

private theorem smul_look (hs : π seed = seed) (a : Tag) (c : Code X) :
    π • readMsg (fun m => if accepts a m then c else blocked) =
      readMsg (fun m => if accepts (π • a) m then π • c else blocked) := by
  rw [smul_readMsg]
  apply congrArg
  funext m
  rw [← accepts_smul π hs, smul_inv_smul]
  split
  · rfl
  · exact smul_blocked π

theorem smul_parent (hπ : ∀ a ∈ params, π a = a) (f : Tag → ℤ → Code X)
    (hf : ∀ a x, π • f a x = f (π • a) (π x)) (p : Parent) :
    π • parent f p = parent f (π • p) := by
  have hs := hπ seed (by simp [params])
  have hw := hπ wire (by simp [params])
  have ren (w : Worker) : π • w = Worker.mk (π w.id) (π w.key) (π • w.credit) := rfl
  have init (b : Bool) : π • Phase.take (.start b) = .take (.start b) := rfl
  change π • parent f p = parent f (Parent.rename π p)
  cases p <;> simp only [parent, Parent.rename, smul_chooseKey, smul_newLock, smul_spawn,
    smul_acquire, smul_look π hs, smul_release π hw, smul_work π hπ, smul_blocked, hw, hf,
    smul_advance, smul_updated, smul_select, smul_send, smul_credential, ren, init,
    Prod.smul_fst, Prod.smul_snd, smul_nat, smul_int, FinPerm.apply_inv_self]

end SSA.LocalDivergence.Relay.Proofs
