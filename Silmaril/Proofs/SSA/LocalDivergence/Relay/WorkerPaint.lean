module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerPaint.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Thms
public import Silmaril.SSA.LocalDivergence.Relay.StepPaint.Thms
import Silmaril.SSA.LocalDivergence.Relay.BasePaint.Thms
import Silmaril.SSA.LocalDivergence.Relay.Custody.Thms
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms

/-! Worker steps with a replacement credential in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs.WorkerPaint
open Nom Pool SepAlg

variable {w : Worker} {n i : ℕ} {k k' : Phase} {a : ℤ} {task : Task} {m : Msg}

private theorem issue_capacity (hw : Within n (issue w a i task))
    (hk : issue w a i task ≠ .blocked) :
    issue (capacity w n) a i task = issue w a i task := by
  have he : issue w a i task = .make a i task := by
    unfold issue at hk ⊢
    split_ifs at hk ⊢ with h
    · rfl
    · exact (hk rfl).elim
  rw [he]
  simp [issue, capacity, hw _ _ _ he]

theorem respond_capacity (hw : Within n (respond w task m))
    (hk : respond w task m ≠ .blocked) :
    respond (capacity w n) task m = respond w task m := by
  unfold respond at hw hk ⊢
  split at hk
  · exact issue_capacity hw hk
  · rfl
  · exact issue_capacity hw hk
  · rfl
  · simp only at hw ⊢
    split_ifs at hk hw with h
    · rw [ite_eq_left h]
      exact (ite_eq_left h).trans (issue_capacity hw hk)
    · exact (hk rfl).elim
  · exact (hk rfl).elim

variable {X : Type} {σ σ' τ : Config X} {T : Tbl ℤ World Formula}
  {p p' g z r : PartR} {s ℓ : ℤ} {B N D : Finset ℤ}

private theorem acquire_names [Nominal ℤ X]
    (ha : TAct sem σ.toTbl p (.acquire ℓ r) T p') (hd : Supports (↑D : Set ℤ) σ) :
    D ∪ supp (paint w.id (.inl n) r) = D ∪ supp r := by
  have hr : supp r ⊆ D := ha.given_subset (Cfg.supports_iff.mp hd).1
  rw [Finset.union_eq_left.mpr hr, Finset.union_eq_left.mpr ((supp_paint w.id n r).trans hr)]

-- An outgoing badge and the private credential cannot name the same lock.
private theorem give_deposit (ho : Owned w i (.give m task) p)
    (ha : TAct sem σ.toTbl p (.release wire r) T p') : paint w.id (.inl n) r = r := by
  obtain ⟨he, _⟩ := ho.give_act ha
  subst r
  apply paint_eq_of_none
  cases m with
  | idle | hello | key => rfl
  | proof l y x j =>
    have hl : w.id ≠ l := by
      intro h
      subst l
      obtain ⟨_, hv, _⟩ := cell_sub ho.half
      have hc := (cell_sub_fml ho.half hv).1
      obtain ⟨_, _, hj⟩ := ho
      have hb := (attachment_sub_payload (.proof w.id y x j)).trans (Sub.of_join_right hj)
      have hf := (cell_sub_fml hb hv).1
      cases hc.symm.trans hf
    exact FMap.val_single_of_ne hl _

private theorem same_part {v : Code X} (hq : σ.pool.val s = some (v, p'))
    (ht : σ.pool.val s = some (v, p)) : p' = p :=
  (Prod.mk.inj (Option.some.inj (hq.symm.trans ht))).2

private theorem finish {σ₀ τ₀ : Config X} {N' : Finset ℤ} {v : Code X}
    (hp : Painted w.id (.inl n) σ₀ τ₀) (hpool : τ₀.pool = τ.pool)
    (hs : Step engine sem τ g s B N' (τ₀.setThr s v (paint w.id (.inl n) p)))
    (he : D ∪ N' = D ∪ N) (hk : k' ≠ .blocked → v = work (capacity w n) k') :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ g s B N' τ' ∧
      Painted w.id (.inl n) (σ₀.setThr s (work w k') p) τ' ∧
      (k' ≠ .blocked → ∀ p', (σ₀.setThr s (work w k') p).pool.val s = some (work w k', p') →
        τ'.pool.val s = some (work (capacity w n) k', paint w.id (.inl n) p')) ∧
      (∀ t ≠ s, τ'.pool.val t = τ.pool.val t) := by
  refine ⟨N', _, he, hs, hp.setThr _ _ _ _, ?_, ?_⟩
  · intro hb p' hl
    simp only [Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq,
      true_and] at hl
    subst p'
    simp only [Cfg.setThr, FMap.val_insert_self, hk hb]
  · intro t ht
    rw [Cfg.setThr, FMap.val_insert_of_ne _ ht, hpool]

theorem replay [Nominal ℤ X] (he : WEdge w s k σ B N k' σ')
    (hs : Step engine sem σ g s B N σ') (hf : FitsAt sem σ g z)
    (hd : Supports (↑D : Set ℤ) σ) (ht : σ.pool.val s = some (work w k, p))
    (ho : Owned w i k p) (hr : Painted w.id (.inl n) σ τ)
    (ht' : k ≠ .blocked → τ.pool.val s = some (work (capacity w n) k, paint w.id (.inl n) p))
    (hw : Within n k) (hw' : Within n k') :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ g s B N' τ' ∧
      Painted w.id (.inl n) σ' τ' ∧
      (k' ≠ .blocked → ∀ p', σ'.pool.val s = some (work w k', p') →
        τ'.pool.val s = some (work (capacity w n) k', paint w.id (.inl n) p')) ∧
      (∀ t ≠ s, τ'.pool.val t = τ.pool.val t) := by
  have hu := ho.custody hf ht
  have hg : paint w.id (.inl n) g = g := paint_eq_of_none hu.env
  have hk : k ≠ .blocked := by cases he <;> simp
  specialize ht' hk
  cases he with
  | @take a σ q r q' T hq ha =>
    obtain rfl := same_part hq ht
    rw [work_take] at ht'
    exact finish (hr.withTbl T) rfl (hr.step_acquire ht' ha) (acquire_names ha hd) (fun _ => rfl)
  | @look a σ q m N hq hm =>
    obtain rfl := same_part hq ht
    rw [work_look] at ht ht'
    exact finish hr rfl (hr.step_read hg hs ht hm ht') rfl
      (fun hb => congrArg (work (capacity w n)) (respond_capacity hw' hb))
  | @make x j a l σ q r q' T hq ha =>
    obtain rfl := same_part hq ht
    have hl : l ≠ w.id := by
      intro he
      subst l
      obtain ⟨_, _, hn, _⟩ := ha.newlock_inv
      rw [hu.lock] at hn
      cases hn
    have hsign : paintFormula w.id (.inl n) l (.sign w.id x j) = .sign w.id x j :=
      ite_eq_right hl
    have hm : paint w.id (.inl n) r ∈ sem (paintFormula w.id (.inl n) l (.sign w.id x j)) := by
      rw [hsign, (ho.make_act ha).1, paint_seal]
      exact ⟨.inl n, hw _ _ _ rfl, rfl⟩
    rw [work_make] at ht'
    have ht'' : τ.pool.val s = some (newLock (paintFormula w.id (.inl n) l (.sign w.id x j))
        (fun l => work (capacity w n) (.collect x j a l)), paint w.id (.inl n) q) := by
      rw [hsign]
      exact ht'
    exact finish (hr.withTbl T) rfl (hr.step_newLock ht'' ha hm) rfl (fun _ => rfl)
  | @collect x j a l σ q r q' T hq ha =>
    obtain rfl := same_part hq ht
    rw [work_collect] at ht'
    exact finish (hr.withTbl T) rfl (hr.step_acquire ht' ha) (acquire_names ha hd) (fun _ => rfl)
  | @write m a σ q old N hq hm =>
    obtain rfl := same_part hq ht
    rw [work_write] at ht ht'
    exact finish hr rfl (hr.step_write hg hs ht (by simp [hm]) ht') rfl (fun _ => rfl)
  | @give m a σ q r q' T hq ha =>
    obtain rfl := same_part hq ht
    have hn : wire ≠ w.id := by
      intro he
      have hl := (ho.give_act ha).2.1
      rw [he, hu.lock] at hl
      cases hl
    rw [work_give] at ht'
    exact finish (hr.withTbl T) rfl (hr.step_release ht' ha hn (give_deposit ho ha)) rfl
      (fun _ => rfl)

end SSA.LocalDivergence.Relay.Proofs.WorkerPaint
