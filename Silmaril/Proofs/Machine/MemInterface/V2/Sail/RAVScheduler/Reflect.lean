module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Fragment
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Step
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms
import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

open Silmaril.SSA.MemoryDialects.Typed (continuation)
variable {C : Code X} {x y : RawState X} {i : Thr Nat} {D : Finset Nat}

private def Image (lock : Nat) (D : Finset Nat) (C : Code X) (h : Bool) (t : SchedulerRA.Tree X) :
    (a : Later.Act) → (Later.R a → Tree X) → Prop
  | ⟨.inl .read, l⟩, g => ∃ f : SSA.Val Nat → SchedulerRA.Tree X,
      t = SSA.Tree.node ⟨.inl (.inl .read), l⟩ f ∧ g = (fun b => translate (f b)) ∧
        Admits lock D C h ⟨.inl (.inl .read), l⟩ f
  | ⟨.inl .write, p⟩, g => ∃ f : PUnit → SchedulerRA.Tree X,
      t = SSA.Tree.node ⟨.inl (.inl .write), p⟩ f ∧ g = (fun b => translate (f b)) ∧
        Admits lock D C h ⟨.inl (.inl .write), p⟩ f
  | ⟨.inr k, v⟩, g => ∃ f : Sig.Ret (.inr k) → SchedulerRA.Tree X,
      t = SSA.Tree.node ⟨.inr k, v⟩ f ∧ g = (fun b => translate (f b)) ∧
        Admits lock D C h ⟨.inr k, v⟩ f
  | _, _ => False

omit [SSA.Nom.Nominal Nat X] in
private theorem image {h : Bool} {t : SchedulerRA.Tree X} {a : Later.Act} {g : Later.R a → Tree X}
    (check : Closed lock D C) (ok : C h t) (node : translate t = SSA.Tree.node a g) :
    Image lock D C h t a g := by
  rcases SSA.Tree.cases t with rfl | ⟨b, rfl⟩ | ⟨⟨k, v⟩, f, rfl⟩
  · rw [translate, SSA.Tree.dagger_fix, body, SSA.Tree.elim_bot, SSA.Tree.bot_bind] at node
    exact (SSA.Tree.bot_ne_node _ _ node).elim
  · rw [translate_ret] at node
    exact (SSA.Tree.ret_ne_node _ _ _ node).elim
  · have adm := check h _ f ok
    rcases k with (k | k) | k
    · cases k
      all_goals first | exact adm.elim | erw [translate_read] at node | erw [translate_write] at node
      all_goals cases SSA.Tree.node_act_inj node
      all_goals exact ⟨f, rfl, (SSA.Tree.node_inj node).symm, adm⟩
    · exact adm.elim
    · erw [translate_thread] at node
      cases SSA.Tree.node_act_inj node
      exact ⟨f, rfl, (SSA.Tree.node_inj node).symm, adm⟩

private theorem source {a : Later.Act} {g : Later.R a → Tree X} (check : Closed lock D C)
    (ready : Ready root lock C x) (h : Aligned root lock x u c)
    (node : c.pool.tree i = some (SSA.Tree.node a g)) :
    ∃ (t : SchedulerRA.Tree X) (b : Bool), x.1.pool.tree i = some t ∧ x.2.status (tid root i) = .active ∧
      (b → x.2.owner lock = some (tid root i)) ∧ Image lock D C b t a g := by
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp ((h.code.trees i).symm.trans node)
  obtain ⟨live, b, mem, own⟩ := ready.actors i t ht
  exact ⟨t, b, ht, live, own, image check mem he⟩

private theorem current {t : SchedulerRA.Tree X} (ready : Ready root lock C x)
    (h : Aligned root lock x u c) (node : x.1.pool.tree i = some t)
    (own : x.2.owner lock = some (tid root i)) : SSA.RAV.Cur (c.views.view i) c.mem := by
  have id := decode (s := x.1) (w := x.2) ready.guarded node
  simpa [carrier, own, id] using h.current

/-- No pending thread faults, including a thread waiting on the held mutex. -/
theorem safe_at (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (h : Aligned root lock x u c) :
    ¬ SSA.RAV.RPoolFault (SSA.RAV.mach Nat) c.control c.mem := by
  obtain ⟨σ, V, m⟩ := c
  intro bad
  cases bad with
  | @base _ _ i k v g _ node fault =>
    obtain ⟨t, b, ht, _, own, adm⟩ := source check ready h node
    cases k
    all_goals first | exact adm | obtain ⟨f, _, _, held, mapped, _⟩ := adm
    all_goals
      have cur := current ready h ht (own held)
      obtain ⟨hist, found⟩ := SSA.RAV.exists_hist (𝔸 := Nat) mapped
      have ts := (cur _ _ found).2
    · exact Option.some_ne_none _ ((SSA.RAV.step_read (𝔸 := Nat) found ts).symm.trans fault)
    · exact Option.some_ne_none _ ((SSA.RAV.step_write found (hist.firstTs_le_lastTs.trans ts)).symm.trans fault)
  | join node _ | detach node _ | destroy node _ =>
    obtain ⟨_, _, _, _, _, _, _, _, bad⟩ := source check ready h node
    exact bad
  | acquire node missing =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := source check ready h node
    have eq := h.code.locks
    dsimp only at eq
    rw [eq, ready.mutex] at missing
    cases missing
  | release node missing =>
    obtain ⟨_, _, _, _, own, _, _, _, held, rfl, _⟩ := source check ready h node
    apply missing
    have eq := h.code.locks
    dsimp only at eq
    rw [eq, ready.mutex, own held]; rfl

/-- Reflect any step of the unlabelled scheduler, retaining its actual successor
history and proving that the binder is empty. -/
theorem reflect_step {B : Finset Nat} (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (h : Aligned root lock x u c)
    (step : SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem B d.control d.mem) :
    B = ∅ ∧ d.mem.dom = c.mem.dom ∧ ∃ y v z, (Protocol.schedule (raw root)).Tr x z y ∧
      Allowed lock c.mem.dom z ∧ Turn root c z d ∧ Aligned root lock y v d := by
  obtain ⟨σ, V, m⟩ := c
  obtain ⟨τ, W, n⟩ := d
  change SSA.RAV.RPoolStep _ (σ, V) m B (τ, W) n at step
  have locks : σ.lk = x.1.pool.lk := h.code.locks
  cases step with
  | fork node _ _ _ | join node _ | detach node _ | newlock node _ _ _ | destroy node _ =>
    obtain ⟨_, _, _, _, _, _, _, _, bad⟩ := source check ready h node
    exact bad.elim
  | @acquire _ _ i k g _ node free =>
    obtain ⟨_, _, ht, live, _, f, rfl, rfl, eq, _⟩ := source check ready h node
    subst k
    have avail : x.1.pool.lk.val lock = some .free := locks ▸ free
    have unowned : x.2.owner lock = none := by
      by_contra hn; rw [ready.mutex, ite_eq_right hn] at avail; cases avail
    let w := {x.2 with owner := Function.update x.2.owner lock (some (tid root i))}
    let y : RawState X := (⟨(x.1.pool.setTree i (f .unit)).setLock lock .held, x.1.known⟩, w)
    refine ⟨rfl, rfl, y, u, .effect (tid root i) (.sync (tid root i) (.acquire lock)), ?_, rfl,
      .acquire (c := ⟨σ, V, m⟩) (i := i) node free,
      set_lock (advance h.code ht (continuation ht _)) _ _, h.bytes, ?_⟩
    · exact ⟨⟨.inr (.acquire lock), (), .acquire (i := i) ht avail, rfl, by
        simp [y, w, Protocol.next, live, unowned]⟩, trivial⟩
    · have cur : SSA.RAV.Cur (V.lock lock) m := by simpa [carrier, unowned] using h.current
      simpa [carrier, y, w, decode ready.guarded ht, SSA.RAV.Views.view_dropLock,
        SSA.RAV.Views.view_setView_self] using cur.mono (SSA.RA.View.le_sup_right (V.view i) _)
  | @release _ _ i k g _ node held =>
    obtain ⟨_, _, ht, live, own, f, rfl, rfl, flag, eq, _⟩ := source check ready h node
    subst k
    let w := {x.2 with owner := Function.update x.2.owner lock none}
    let y : RawState X := (⟨(x.1.pool.setTree i (f .unit)).setLock lock .free, x.1.known⟩, w)
    refine ⟨rfl, rfl, y, u, .effect (tid root i) (.sync (tid root i) (.release lock)), ?_, rfl,
      .release (c := ⟨σ, V, m⟩) (i := i) node held,
      set_lock (advance h.code ht (continuation ht _)) _ _, h.bytes, ?_⟩
    · exact ⟨⟨.inr (.release lock), (), .release (i := i) ht (locks ▸ held), rfl, by
        simp [y, w, Protocol.next, live, own flag]⟩, trivial⟩
    · simpa [y, w, carrier, SSA.RAV.Views.lock_setLock_self] using current ready h ht (own flag)
  | @base _ _ i k arg g _ _ _ reply Z node act _ _ =>
    obtain ⟨t, flag, ht, live, own, adm⟩ := source check ready h node
    obtain ⟨O, run, mem, sub, _⟩ := act
    cases k with
    | alloc | free | flip => exact adm.elim
    | read =>
      obtain ⟨f, rfl, rfl, held, mapped, ⟨addr, rfl⟩, _⟩ := adm
      have cur := current ready h ht (own held)
      obtain ⟨hist, found⟩ := SSA.RAV.exists_hist (𝔸 := Nat) mapped
      obtain ⟨_, rfl, hv, rfl, rfl⟩ := SSA.RAV.read_mem (𝔸 := Nat) found run mem sub
      obtain ⟨b, _, eq⟩ := Option.map_eq_some_iff.mp ((h.bytes _).symm.trans (SSA.RAV.erase_val_some (𝔸 := Nat) found))
      have ret : reply = value b := hv.trans eq.symm
      clear hv; subst reply
      let t := tid root i
      let e := XEvent.load t addr.toNat [b]
      let y : RawState X := (⟨x.1.pool.setTree i (f (value b)), x.1.known⟩, x.2)
      refine ⟨rfl, rfl, y, u, .effect t (.mem e), ?_, mapped, .read (c := ⟨σ, V, n⟩) (i := i) node ⟨O, run, mem⟩,
        advance h.code ht (continuation ht _), h.bytes, ?_⟩
      · obtain ⟨cmd, r, _, _, obs, he⟩ := (BlockBridge.load_iff t addr [e] [] _).mpr ⟨b, rfl, rfl⟩
        rw [← (List.cons.inj he).1] at obs
        exact ⟨⟨.inl cmd, r, ⟨e, obs, .mem (.read (i := i) ht)⟩, live, rfl, obs⟩, trivial⟩
      · simpa [y, carrier, own held, decode ready.guarded ht, SSA.RAV.Views.view_setView_self] using
          cur.mono (SSA.RA.View.le_sup_left (V.view i) hist.lastVw)
    | write =>
      obtain ⟨l, v⟩ := arg
      obtain ⟨f, rfl, rfl, held, mapped, ⟨addr, ha⟩, ⟨b, hb⟩, _⟩ := adm
      change addr.toNat = l at ha
      change v = value b at hb
      subst l; subst v
      have cur := current ready h ht (own held)
      obtain ⟨hist, found⟩ := SSA.RAV.exists_hist (𝔸 := Nat) mapped
      obtain ⟨_, rfl, time, pos, later, _, rfl, rfl⟩ := SSA.RAV.write_mem found run mem sub
      let t := tid root i
      let e := XEvent.store t addr.toNat [b]
      let y : RawState X := (⟨x.1.pool.setTree i (f .unit), x.1.known⟩, x.2)
      change addr.toNat ∈ m.dom at mapped
      refine ⟨rfl, by simp [SSA.RAV.wr, mapped], y, writeMem u addr.toNat [b],
        .effect t (.mem e), ?_, mapped, .write (c := ⟨σ, V, m⟩) (i := i) node ⟨O, run, mem⟩,
        advance h.code ht (continuation ht _), ?_, ?_⟩
      · obtain ⟨cmd, r, _, _, obs, he⟩ := (BlockBridge.store_iff t addr b [e] [] _).mpr ⟨rfl, rfl⟩
        rw [← (List.cons.inj he).1] at obs
        exact ⟨⟨.inl cmd, r, ⟨e, obs, .mem (.write (i := i) ht)⟩, live, rfl, obs⟩, trivial⟩
      · dsimp only; rw [SSA.RAV.erase_wr]; exact store_agrees h.bytes addr.toNat b
      · simpa [y, carrier, own held, decode ready.guarded ht, SSA.RAV.Views.view_setView_self] using
          cur.wr later.le pos (value b)

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Proofs
