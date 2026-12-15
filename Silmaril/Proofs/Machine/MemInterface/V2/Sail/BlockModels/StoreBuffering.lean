module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso BlockBridge

-- Track residual control, including prefixes that do not complete. Each
-- thread can write only to its own byte. Tentative load replies are arbitrary.
private def residual (t : Bool) (q : Cursor) : Prop :=
  q = SB.start t ∨ q.block = .letLoad readAcc () 2 (.yield 0) ∨ q.block = .yield 0

private def own (e : XEvent Bool) : Prop :=
  RaceUB.writes e = true → e = .store e.thread (SB.addr e.thread).toNat [1]

private theorem issued {t : Bool} {q q' : Cursor} {c : Cmd x86Config}
    {r : Reply x86Config c} {e : XEvent Bool} (hq : residual t q)
    (hi : thread.issue q t c r q') (ho : Control.Observes t c r e) :
    own e ∧ residual t q' := by
  obtain ⟨op, arg, rest, v, hn, call, rfl⟩ := hi
  rcases hq with rfl | hl | hy
  · simp only [Cursor.next, SB.start, SB.block, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    have st := (store_iff t (SB.addr t) 1 [e] [] v).mp ⟨c, r, e, call, ho, rfl⟩
    have he : e = .store t (SB.addr t).toNat [1] := (List.cons.inj st.2).1
    subst e
    exact ⟨fun _ => rfl, .inr (.inl rfl)⟩
  · simp only [Cursor.next, hl, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    cases call; cases ho
    exact ⟨by simp [own, RaceUB.writes], .inr (.inr rfl)⟩
  · simp [Cursor.next, hy] at hn

private theorem stores {q q' : Bool → Cursor} {zs : List (Control.Tick Bool (XEvent Bool))}
    (run : program.schedule.MTr q zs q') (hq : ∀ t, residual t (q t)) :
    ∀ e ∈ Visible.events zs, own e := by
  induction run with
  | refl => simp [Visible.events]
  | @stepL x z y zs q' hz _ ih =>
    cases z with
    | silent _ => exact hz.1.elim
    | env =>
      change x = y at hz
      subst x
      exact ih hq
    | effect t e =>
      obtain ⟨_, _, ⟨step, frame⟩, obs⟩ := hz
      obtain ⟨he, ht⟩ := issued (hq t) step obs
      refine List.forall_mem_cons.mpr ⟨he, ih ?_⟩
      intro u
      by_cases eq : u = t
      · subst u; exact ht
      · rw [frame u eq]; exact hq u

private theorem same {e f : XEvent Bool} (he : own e) (hf : own f)
    (h : RaceUB.conflicts .writesOnly e f = true) : e.thread = f.thread := by
  obtain ⟨hm, _⟩ := (RaceUB.conflicts_iff ..).mp h
  obtain ⟨we, wf⟩ := Bool.and_eq_true_iff.mp hm
  rw [he we, hf wf] at h
  cases heq : e.thread <;> cases hfq : f.thread <;>
    simp_all [RaceUB.conflicts, RaceUB.span, SB.addr]

private theorem no_fault {S : Type} (step : S → XEvent Bool → S → Prop) (s : S) :
    ¬ RaceUB.Fault program.schedule RaceUB.Action.mem .writesOnly step SB.start s := by
  rintro ⟨pre, f, q', _, ⟨zs, sched, heq⟩, _, _, bad⟩
  have fixed := stores sched (fun _ => .inl rfl)
  rw [heq] at fixed
  obtain ⟨xs, e, ys, eq, conflict, unordered⟩ := (RaceUB.detects_iff ..).mp bad
  have hm : RaceUB.Action.mem e ∈ pre.map RaceUB.Action.mem := by rw [eq]; simp
  have earlier : e ∈ pre := by simpa using hm
  exact unordered (RaceUB.hb_same_thread ys (same (fixed e (by simp [earlier]))
    (fixed f (by simp)) conflict))

theorem sb_no_write_race (b : RaceLadder.Model) (m : Mem) :
    ¬ RaceLadder.Fault b .writesOnly program SB.start m := by
  cases b <;> exact no_fault _ _

end Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Proofs
