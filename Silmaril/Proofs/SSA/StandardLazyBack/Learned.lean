module

public import Silmaril.SSA.StandardLazyBack.Learned.Defs
import Silmaril.Proofs.SSA.StandardLazyBack.Observer
import Silmaril.SSA.LazyStopOrigin.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Thms

/-! Independent separation of infinitely marked runs for Neel Krishnaswami's
historical and guarded SC observers. -/

public section

namespace SSA.StandardLazyBack.Proofs.Learned

open Pool Nom SepAlg StandardLazyBack.Quiet StandardLazyBack.Learned
open V292a0645.SC.Pool (LzBd LzSt)
open scoped ProdAlg Pointwise

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

private abbrev Label := MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit

-- An empty inner outbox rules out the take constructor at either layer.
private theorem inherited {E : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit} {q : E.Q}
    {B N : Finset ℕ} {l : Label} {b : Bool} {v : Config × Resource × E.Q}
    (h : BsEnv sem E (empty, emp, q) B N l b v) : E.move q B N l b v.2.2 := by
  cases h with
  | env per _ _ _ => exact per
  | take _ out _ _ _ => cases out

private theorem liberal_shape {B N : Finset ℕ} {l : Label} {b : Bool} {y : (liberal 2).Q}
    (h : (liberal 2).move base B N l b y) : B = ∅ ∧ N.card = 2 ∧ l = .quiet := by
  rcases h with ⟨thr, _⟩ | ⟨env, _⟩
  · rcases thr with ⟨st, _⟩ | ⟨st, _⟩ <;> exact (Finset.notMem_empty _ st.mem_pool).elim
  · obtain ⟨made, card, label, _⟩ := inherited env
    exact ⟨made, card, label⟩

private theorem no_binding {x y : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit (liberal 2).Q}
    {l : Label} (bd : LzBd x l y) : x.wait ≠ ∅ := by
  induction bd with
  | one mem _ _ _ => intro e; rw [e] at mem; exact Finset.notMem_empty _ mem
  | more _ _ _ _ ih => exact ih

theorem blocked {B N : Finset ℕ} {l : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit}
    {b : Bool} {q : (guarded 2).Q} : ¬ (guarded 2).move (.inl rest) B N l b q := by
  intro h
  cases q with
  | inr y =>
    obtain ⟨_, bd, _⟩ := h
    exact no_binding bd rfl
  | inl y =>
    obtain ⟨h, _, _, seen, _⟩ := h
    rcases h with ⟨thr, _⟩ | ⟨pub, _⟩ | ⟨l₀, rel, env, _, _, _, _, sn, _⟩
    · rcases thr with ⟨_, st, _⟩ | ⟨_, st, _⟩ | ⟨_, _, rs, _⟩
      · exact Finset.notMem_empty _ st.mem_pool
      · exact Finset.notMem_empty _ st.mem_pool
      · exact rs
    · rcases pub with ⟨entry, _⟩ | ⟨entry, _⟩ <;> cases entry
    · obtain ⟨rfl, card, rfl⟩ := liberal_shape (inherited env)
      cases rel
      have sub : N ⊆ D := by
        rw [sn] at seen
        simpa [MvLbl.names, rest, LzSt.start] using seen
      have le := Finset.card_le_card sub
      rw [card, D, Finset.card_singleton] at le
      exact Nat.not_succ_le_self 1 le

private theorem no_move {u v : Finset ℕ × Config × (guarded 2).Q} {b : Bool}
    (hq : u.2.2 = .inl rest) : ¬ (sys M sem (guarded 2)).move u b v := by
  intro h
  cases h with
  | mk _ per _ _ _ =>
    dsimp only at hq
    rw [hq] at per
    exact blocked per

theorem noMove_reachable {σ : Config} {v : Finset ℕ × Config × (guarded 2).Q}
    (hr : (sys M sem (guarded 2)).Reach (source σ) v) :
    ∀ b w, ¬ (sys M sem (guarded 2)).move v b w := by
  have same : v.2.2 = .inl rest := by
    induction hr with
    | refl => rfl
    | tail _ h ih =>
      rcases h with st | ⟨_, mv⟩
      · cases st; exact ih
      · exact (no_move ih mv).elim
  exact fun _ _ => no_move same

theorem reported :
    (historical 2).move (.inl rest) ∅ {0, 1} .quiet true (.inl rest) ∧
    stopOnly.move (.inl rest) ∅ {0, 1} .quiet true (.inl rest) := by
  have h := Quiet.permission 2 (N := {0, 1}) (by decide)
  exact ⟨h, StopOrigin.permission_iff.mpr ⟨h, fun _ _ e => (nomatch e)⟩⟩

theorem separation {σ : Config} (fit : Fits sem σ ((guarded 2).part (.inl rest))) :
    (sys M sem (historical 2)).Inf (source σ) ∧ (sys M sem stopOnly).Inf (source σ) ∧
    ¬ (sys M sem (guarded 2)).Inf (source σ) := by
  refine ⟨Quiet.repeat_quiet fit reported.1, Quiet.repeat_quiet fit reported.2, ?_⟩
  intro h
  obtain ⟨_, w, reach, mark, _⟩ := h.unfold
  exact noMove_reachable reach true w mark

theorem starts :
    Start (historical 2) D Tbl.nil 0 emp none (.inl rest) ∧
    Start stopOnly D Tbl.nil 0 emp none (.inl rest) ∧
    Start (guarded 2) D Tbl.nil 0 emp none (.inl rest) := by
  have h : Start (historical 2) D Tbl.nil 0 emp none (.inl rest) :=
    ⟨Quiet.historical_named 2, Finset.mem_singleton_self _, Tbl.supports_nil,
      by simp [NomSepAlg.supp_emp], fun _ e => (nomatch e),
      fun π hp => congrArg Sum.inl (Quiet.rest_supported π hp)⟩
  exact ⟨h, ⟨StopOrigin.named h.env, h.id, h.tbl, h.part, h.tok, h.state⟩,
    ⟨Quiet.guarded_named 2, h.id, h.tbl, h.part, h.tok, h.state⟩⟩

theorem fits (c : Thread) : FitsAt sem (one c) ((guarded 2).part (.inl rest)) emp := by
  change FitsAt sem (one c) rest.shown emp
  rw [Quiet.rest_part]
  refine ⟨?_, Quiet.empty_fits.agree, Quiet.empty_fits.good, Finset.disjoint_empty_right _⟩
  refine V35c1ddb8.BigJoin.of_all_emp ?_
  intro i hi
  simp [one, Cfg.one, Cfg.slots, Tbl.nil, tokOne] at hi
  rcases hi with rfl | rfl | rfl <;> simp [one, Cfg.one, Cfg.part]

end SSA.StandardLazyBack.Proofs.Learned
