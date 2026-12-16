module

public import Silmaril.Machine.PthreadCSL.Fragment

/-! # Finite ownership histories on SC, TSO and release/acquire -/

public section

namespace Silmaril.Machine.PthreadCSL.Proofs

open MemInterface.V2.Sail AtomicWord.WithFutex
open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

variable {T : Type} [DecidableEq T] {a : Addr} {m n : Mem}
  {zs : List (Tick T)} {q : T → PC} {slots : Futex.Slots T}

private def Inv (a : Addr) (m : Mem) (q : T → PC) (w : Mutex.Owners T) : Prop :=
  Represents a q w ∧ (readWord m a = some 0 → w a.val = none)

private theorem unchanged {p : T → PC} {w : Mutex.Owners T} {t : T}
    (rep : Represents a p w) (others : ∀ u, u ≠ t → q u = p u)
    (before : p t ≠ .held) (after : q t ≠ .held) : Represents a q w := by
  intro u
  rw [rep u]
  by_cases h : u = t
  · subst u
    exact iff_of_false before after
  · rw [others u h]

private theorem atomic_step {p : T → PC} {t : T} {w : Mutex.Owners T}
    {c : AtomicWord.Cmd} {old : Word} {i j : PC}
    (call : Call a i (.inr (.inl c)) old j) (src : p t = i) (dst : q t = j)
    (others : ∀ u, u ≠ t → q u = p u) (write : AtomicWord.Update m c old n)
    (inv : Inv a m p w) :
    (∃ v, Execution Mutex.OwnerStep w (emit (.effect t (.inr (.inl ⟨t, c, old⟩)))) v ∧
      Inv a n q v) ∧ c.addr = a := by
  have post := write.after
  cases call with
  | fast | slow =>
    refine ⟨?_, rfl⟩
    have nonzero : readWord n a ≠ some 0 := by
      simp only [AtomicWord.fast, AtomicWord.contend] at post
      rw [post]
      by_cases h : old = 0#32 <;> simp [AtomicWord.Cmd.next, AtomicWord.Cmd.succeeds, h]
    by_cases zero : old = 0#32
    · have free : w a.val = none := inv.2 (write.1.trans (congrArg some zero))
      refine ⟨Function.update w a.val (some t), ?_, ?_, fun h => (nonzero h).elim⟩
      · simp [emit, AtomicWord.fast, AtomicWord.contend, AtomicWord.Cmd.releases, zero]
        exact .cons ((Mutex.lock_iff ..).mpr ⟨free, rfl⟩) (.nil _)
      · intro u
        rw [Function.update_self]
        by_cases h : u = t
        · subst u; simp [dst, zero]
        · rw [others u h, ← inv.1 u, free]
          simp [Ne.symm h]
    · refine ⟨w, ?_, unchanged inv.1 others (by simp [src]) (by simp [dst, zero]),
        fun h => (nonzero h).elim⟩
      simp [emit, AtomicWord.fast, AtomicWord.contend, AtomicWord.Cmd.releases, zero]
      exact .nil _
  | unlock =>
    have held := (inv.1 t).mpr src
    refine ⟨⟨Function.update w a.val none, ?_, ?_, fun _ => Function.update_self ..⟩, rfl⟩
    · exact .cons ((Mutex.unlock_iff ..).mpr ⟨held, rfl⟩) (.nil _)
    · intro u
      rw [Function.update_self]
      by_cases h : u = t
      · subst u; rw [dst]; split <;> simp
      · rw [others u h, ← inv.1 u, held]
        simp [Ne.symm h]

private theorem parked {i j : PC} {c : Futex.Cmd} {r : Futex.Reply c}
    (h : Call a i (.inr (.inr c)) r j) : i ≠ .held ∧ j ≠ .held := by
  cases h <;> decide

private theorem no_plain {i j : PC} {c : MemInterface.V2.X86.x86Interface.Cmd}
    {r : MemInterface.V2.X86.x86Interface.Reply c} (h : Call a i (.inl c) r j) : False := by
  cases h

private theorem project (M : AtomicWord.Model T) (shared : M.base.State → Mem)
    (ok : M.base.State → Prop)
    (updates : ∀ {s u t c old e}, ok s → M.extra t c old e s u →
      ok u ∧ e = ⟨t, c, old⟩ ∧ AtomicWord.Update (shared s) c old (shared u))
    (noEnv : ∀ {s u}, ok s → ¬ M.base.env s u) {s u : M.base.State} (init : ok s)
    (path : (run M shared (fragment a).interleave).MTr
      ((fun _ => .start), s, Futex.empty) zs (q, u, slots)) :
    Projects a (shared s) zs q (shared u) := by
  let L := run M shared (fragment a).interleave
  let good (x : (T → PC) × (M.base.State × Futex.Slots T)) (w : Mutex.Owners T) :=
    ok x.2.1 ∧ Inv a (shared x.2.1) x.1 w
  let frame (b c : M.base.State) :=
    ∀ x, x < a.val ∨ a.val + 4 ≤ x → shared c x = shared b x
  have step {x z y w} (hz : L.Tr x z y) (hx : good x w) :
      (∃ v, Execution Mutex.OwnerStep w (emit z) v ∧ good y v) ∧ frame x.2.1 y.2.1 := by
    cases z with
    | silent => exact hz.1.1.1.elim
    | env => exact (noEnv hx.1 hz.1.2.1).elim
    | effect t e =>
      obtain ⟨c, r, ⟨call, others⟩, ans⟩ := hz.1
      cases c with
      | inl c => exact (no_plain call).elim
      | inr c =>
        cases e with
        | inl _ => exact ans.elim
        | inr e =>
          cases c <;> cases e
          case inl.inl =>
            obtain ⟨ok', rfl, write⟩ := updates hx.1 ans.2.1
            obtain ⟨⟨v, run, hy⟩, addr⟩ := atomic_step call rfl rfl others write hx.2
            refine ⟨⟨v, run, ok', hy⟩, fun b hb => ?_⟩
            rw [write.2, addr]
            exact AtomicWord.put_frame _ _ _ _ hb
          case inr.inr =>
            have same : y.2.1 = x.2.1 := ans.2.2
            obtain ⟨h, h'⟩ := parked call
            unfold good
            rw [same]
            exact ⟨⟨w, .nil _, hx.1, unchanged hx.2.1 others h h', hx.2.2⟩, fun _ _ => rfl⟩
          case inr.inl | inl.inr => exact ans.elim
  have finite {x y zs} (h : L.MTr x zs y) {w} (hx : good x w) :
      (∃ v, Execution Mutex.OwnerStep w (zs.flatMap emit) v ∧ good y v) ∧ frame x.2.1 y.2.1 := by
    induction h generalizing w with
    | refl => exact ⟨⟨w, .nil _, hx⟩, fun _ _ => rfl⟩
    | stepL hz _ ih =>
      obtain ⟨⟨_, first, mid⟩, f⟩ := step hz hx
      obtain ⟨⟨v, rest, last⟩, g⟩ := ih mid
      exact ⟨⟨v, first.append rest, last⟩, fun x h => (g x h).trans (f x h)⟩
  obtain ⟨⟨v, hist, endInv⟩, f⟩ := finite path (w := fun _ => none)
    ⟨init, by simp [Represents], fun _ => rfl⟩
  exact ⟨⟨v, hist, endInv.2.1⟩, f⟩

theorem sc_projects (h : (run (AtomicWord.scModel T) id (fragment a).interleave).MTr
    ((fun _ => .start), m, Futex.empty) zs (q, n, slots)) : Projects a m zs q n := by
  exact project _ _ (fun _ => True) (fun _ g => ⟨trivial, AtomicWord.sc_iff.mp g⟩)
    (fun _ env => env) trivial h

theorem tso_projects {u : XState T}
    (h : (run (AtomicWord.tsoModel T) XState.memory (fragment a).interleave).MTr
      ((fun _ => .start), xembed m, Futex.empty) zs (q, u, slots)) :
    Projects a m zs q u.memory := by
  refine project (AtomicWord.tsoModel T) XState.memory (fun s => ∀ t, s.buffer t = [])
    ?_ ?_ (fun _ => rfl) h
  · intro s u t c old e drain g
    obtain ⟨ev, _, write, eq⟩ := AtomicWord.tso_iff.mp g
    exact ⟨fun t => by rw [eq, drain], ev, write⟩
  · intro s u drain flush
    cases flush with
    | head t _ _ _ oldest => rw [drain] at oldest; contradiction

theorem ra_projects {s u : RA.State T}
    (h : (run (AtomicWord.raModel T) RA.finalMem (fragment a).interleave).MTr
      ((fun _ => .start), s, Futex.empty) zs (q, u, slots)) :
    Projects a (RA.finalMem s) zs q (RA.finalMem u) := by
  exact project (AtomicWord.raModel T) RA.finalMem (fun _ => True) (fun _ g => ⟨trivial, g.1, AtomicWord.ra_update g⟩)
    (fun _ env => env) trivial h

end Silmaril.Machine.PthreadCSL.Proofs
