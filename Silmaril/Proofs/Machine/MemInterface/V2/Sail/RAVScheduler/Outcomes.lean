module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Programs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

variable {C : Code X} {x y : RawState X} {ts : List Tick}

theorem enabled_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) :
    (∃ B s m, SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem B s m) ↔
      ∃ z y v, Allowed lock c.mem.dom z ∧ (Protocol.schedule (raw root)).Tr x z y ∧
        lift Protocol.step u z v := by
  constructor
  · rintro ⟨B, ⟨σ, V⟩, m, step⟩
    obtain ⟨_, _, y, v, z, go, ok, st, align⟩ := reflect_step (d := ⟨σ, V, m⟩) check ready init step
    exact ⟨z, y, v, ok, go, erase_turn st init.bytes align.bytes⟩
  · rintro ⟨z, y, v, ok, go, sc⟩
    obtain ⟨d, st, _⟩ := lift_turn ready.guarded init go ok sc
    exact ⟨∅, _, _, turn_step st⟩

omit [SSA.Nom.Nominal Nat X] in
private theorem signs (t : SchedulerRA.Tree X) (r : X) :
    (translate t = SSA.Tree.ret r ↔ t = SSA.Tree.ret r) ∧ (SSA.Ended (translate t) ↔ SSA.Ended t) := by
  have bot₁ : ¬ SSA.Ended (⊥ : SchedulerRA.Tree X) := by
    rintro (⟨_, bad⟩ | ⟨_, bad⟩)
    · exact SSA.Tree.bot_ne_ret _ bad
    · exact SSA.Tree.bot_ne_node _ _ bad
  have bot₂ : ¬ SSA.Ended (⊥ : Tree X) := by
    rintro (⟨_, bad⟩ | ⟨_, bad⟩)
    · exact SSA.Tree.bot_ne_ret _ bad
    · exact SSA.Tree.bot_ne_node _ _ bad
  rcases SSA.Tree.cases t with rfl | ⟨b, rfl⟩ | ⟨⟨k, v⟩, f, rfl⟩
  · rw [translate, SSA.Tree.dagger_fix, body, SSA.Tree.elim_bot, SSA.Tree.bot_bind]
    exact ⟨iff_of_false (SSA.Tree.bot_ne_ret _) (SSA.Tree.bot_ne_ret _), iff_of_false bot₂ bot₁⟩
  · rw [translate_ret]
    exact ⟨⟨fun e => congrArg _ (SSA.Tree.ret_inj e), fun e => congrArg _ (SSA.Tree.ret_inj e)⟩,
      iff_of_true (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩)⟩
  · erw [SSA.ended_node_iff]
    rcases k with (k | k) | k
    · cases k
      all_goals first
        | erw [translate_read, SSA.ended_node_iff]
        | erw [translate_write, SSA.ended_node_iff]
        | erw [translate, SSA.Tree.dagger_fix, body, SSA.Tree.elim_node, SSA.Tree.bot_bind]
      all_goals refine ⟨iff_of_false ?_ (Ne.symm (SSA.Tree.ret_ne_node _ _ _)), ?_⟩
      all_goals first | exact Ne.symm (SSA.Tree.ret_ne_node _ _ _) | exact SSA.Tree.bot_ne_ret _ | simp [bot₂]
    · erw [translate, SSA.Tree.dagger_fix, body, SSA.Tree.elim_node, SSA.Tree.bot_bind]
      exact ⟨iff_of_false (SSA.Tree.bot_ne_ret _) (Ne.symm (SSA.Tree.ret_ne_node _ _ _)), by simp [bot₂]⟩
    · erw [translate_thread, SSA.ended_node_iff]
      exact ⟨iff_of_false (Ne.symm (SSA.Tree.ret_ne_node _ _ _)) (Ne.symm (SSA.Tree.ret_ne_node _ _ _)),
        ⟨fun e => congrArg Sum.inr (Sum.inr.inj e), fun e => congrArg Sum.inr (Sum.inr.inj e)⟩⟩

/-- Identical return value and termination of every present thread. -/
theorem done_iff {σ : SSA.RAModelBridge.Scheduler Nat X} {τ : Pool X} (h : Matches σ τ) (r : X) :
    τ.Done r ↔ σ.Done r := by
  rw [St.done_iff, St.done_iff]
  constructor
  · rintro ⟨main, rest⟩
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp ((h.trees _).symm.trans main)
    refine ⟨ht.trans (congrArg some ((signs t r).1.mp he)), fun i t ht => (signs t r).2.mp ?_⟩
    exact rest i _ (by rw [h.trees, ht]; rfl)
  · rintro ⟨main, rest⟩
    refine ⟨by rw [h.trees, main, Option.map_some, translate_ret], ?_⟩
    intro i t ht
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp ((h.trees _).symm.trans ht)
    exact (signs s r).2.mpr (rest i s hs)

theorem path_exit {r : X} (path : Path root lock x u c ts y v d) (done : y.1.pool.Done r) :
    SSA.RAV.RPoolExits (SSA.RAV.mach Nat) c.control c.mem ∅ r d.mem := by
  induction path with
  | nil init => exact .done ((done_iff init.code r).mpr done)
  | cons _ _ st _ ih => simpa using SSA.RAV.RPoolExits.step (turn_step st) (ih done)

/-- Every prior message of the written cell disappears. The surviving
entry has a strictly later local time. -/
theorem write_replaces {a : Nat} {b : Byte} {m n : SSA.RAV.Mem Nat} {V W : SSA.RA.View Nat}
    {old : SSA.RAV.Hist Nat} (cell : m.val a = some ⟨old⟩)
    (st : SSA.RAF.CompactStep m V (.write a (value b)) n W) :
    ∃ h : SSA.RAV.Hist Nat, n.val a = some ⟨h⟩ ∧ old.lastTs < h.lastTs ∧
      ∀ k, old.msg k ≠ none → h.msg k = none := by
  obtain ⟨O, act, mem⟩ := st
  obtain ⟨_, _, t, ht, _, later, _, rfl⟩ := SSA.RAV.write_mem cell act mem (Finset.empty_subset _)
  refine ⟨_, SSA.FMap.val_insert_self .., by simpa using later, ?_⟩
  intro k hk
  by_contra hn
  exact (ne_of_lt (lt_of_le_of_lt (SSA.RAV.Hist.le_lastTs hk) later)) (SSA.RAV.Hist.one_msg_ne ht _ hn)

private theorem exits {s : Pool X × SSA.RAV.Views Nat} {m n : SSA.RAV.Mem Nat} {B : Finset Nat} {r : X}
    (go : SSA.RAV.RPoolExits (SSA.RAV.mach Nat) s m B r n)
    (check : Closed lock m.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u ⟨s.1, s.2, m⟩) :
    B = ∅ ∧ ∃ ts y v d, Path root lock x u ⟨s.1, s.2, m⟩ ts y v d ∧ y.1.pool.Done r ∧ d.mem = n := by
  induction go generalizing x u with
  | done done => exact ⟨rfl, [], x, u, _, .nil init, (done_iff init.code _).mp done, rfl⟩
  | @step c c' m m' _ _ _ _ st _ ih =>
    obtain ⟨empty, dom, y, v, z, go, ok, turn, align⟩ :=
      reflect_step (d := ⟨c'.1, c'.2, m'⟩) check ready init st
    change m'.dom = m.dom at dom
    obtain ⟨none, ts, f, w, d, path, done, eq⟩ := ih (by rw [dom]; exact check) (preserve check ready go ok) align
    exact ⟨by rw [empty, none, Finset.empty_union], z :: ts, f, w, d, .cons init go turn path, done, eq⟩

/-- All concrete exits are accounted for, with the same returned value and
final RAV memory. The initial and final aligned states give the byte observations. -/
theorem exits_iff {B : Finset Nat} {r : X} {n : SSA.RAV.Mem Nat}
    (check : Closed lock c.mem.dom C) (ready : Ready root lock C x) (init : Aligned root lock x u c) :
    SSA.RAV.RPoolExits (SSA.RAV.mach Nat) c.control c.mem B r n ↔
      B = ∅ ∧ ∃ ts y v d, Path root lock x u c ts y v d ∧ y.1.pool.Done r ∧ d.mem = n := by
  constructor
  · exact fun go => exits go check ready init
  · rintro ⟨rfl, _, _, _, _, path, done, rfl⟩
    exact path_exit path done

omit [SSA.Nom.Nominal Nat X] in
private theorem productive {D : Finset Nat} {h : Bool} {t : SchedulerRA.Tree X}
    (check : Closed lock D C) (ok : C h t) (live : t ≠ ⊥) : translate t ≠ ⊥ := by
  rcases SSA.Tree.cases t with rfl | ⟨b, rfl⟩ | ⟨⟨k, v⟩, f, rfl⟩
  · exact (live rfl).elim
  · rw [translate_ret]; exact Ne.symm (SSA.Tree.bot_ne_ret _)
  · have adm := check _ _ _ ok
    rcases k with (k | k) | k
    · cases k
      all_goals first | exact adm.elim | erw [translate_read] | erw [translate_write]
      all_goals exact Ne.symm (SSA.Tree.bot_ne_node _ _)
    · exact adm.elim
    · erw [translate_thread]; exact Ne.symm (SSA.Tree.bot_ne_node _ _)

/-- If the program points exclude bottom and finish acknowledgements,
RAV divergence is exactly existence of an infinite raw weak execution. -/
theorem diverges_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) (ongoing : ∀ h t, C h t → ¬ SSA.Ended t)
    (live : ∀ h t, C h t → t ≠ ⊥) (b : RaceLadder.Model) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) c.control c.mem ↔
      ∃ q k, q 0 = x ∧ RawRuns b root q k u := by
  constructor
  · rintro ⟨D, first, more⟩
    let I (_ : Nat) (r : Config X) := D r.control r.mem ∧
      SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) c.control c.mem r.control r.mem
    let R (_ : Nat) (r s : Config X) :=
      SSA.RAV.RPoolStep (SSA.RAV.mach Nat) r.control r.mem ∅ s.control s.mem
    have grow (n) (r) (hr : I n r) : ∃ s, I (n + 1) s ∧ R n r s := by
      obtain ⟨dom, ts, y, v, ok, path⟩ := reflect_reach check ready init hr.2
      have h := (endpoints path).2.1
      rcases more _ _ hr.1 with ⟨i, bot⟩ | ⟨B, ⟨σ, V⟩, m, go, hs⟩
      · obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp ((h.code.trees i).symm.trans bot)
        obtain ⟨_, flag, point, _⟩ := ok.actors i t ht
        exact (productive check point (live _ _ point) he).elim
      · have empty := (reflect_step (d := ⟨σ, V, m⟩) (by rw [dom]; exact check) ok h go).1
        subst B
        exact ⟨⟨σ, V, m⟩, ⟨hs, hr.2.trans (.step go (.refl ..))⟩, go⟩
    obtain ⟨s, eq, _, turns⟩ := chain (I := I) (R := R) (s := c) ⟨first, .refl ..⟩ grow
    obtain ⟨q, k, _, start, _, _, _, runs, _⟩ :=
      reflect_stream (r := s) (B := fun _ => ∅) (eq.symm ▸ check) ready (eq.symm ▸ init) turns
    exact ⟨q, k, start, runs b⟩
  · rintro ⟨q, k, first, run⟩
    obtain ⟨_, _, h⟩ := (program_iff check (first.symm ▸ ready) (first.symm ▸ init) ongoing).mp run
    exact divergence h

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
