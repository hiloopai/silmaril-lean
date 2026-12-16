module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Control

/-! Extend an annotated control prefix before replaying the weak step.
The last tentative offer needs no corresponding machine step. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Site Rights Scheduled)
open InfiniteScheduler (RawState Tick raw)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {x y : RawState X} {z : Tick}
  {o r : Rights} {m : Mem} {es : List (Action Nat)}

variable {b : RaceLadder.Model} {s u v : Store b} {a : Action Nat} {t : Nat}
  {q : MixedScheduler.State X}

theorem observe_initial : observe b o (origin b m) = m := by
  cases b with
  | sc | ra => rfl
  | tso =>
    change MixedScheduler.overlay o (xembed m) = m
    funext x; unfold MixedScheduler.overlay; split <;> rfl

theorem replay (h : Scheduled root q es (label x o)) (mem : Execution (step b) (origin b m) es s) :
    Execution Protocol.step m es (observe b o s) := by
  cases b with
  | sc => exact mem
  | ra => exact Protocol.ra_replay mem (MixedScheduler.clean_word h .conflict)
  | tso => exact MixedScheduler.tso_prefix h mem

private theorem snoc (h : Scheduled root q es (label x o))
    (go : (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) (.effect t a) (label y r)) :
    Scheduled root q (es ++ [a]) (label y r) := by
  obtain ⟨zs, run, rfl⟩ := h
  refine ⟨_, Cslib.LTS.MTr.stepR _ run go, ?_⟩
  clear run
  induction zs with
  | nil => rfl
  | cons z _ ih => cases z <;> simp [Visible.events, ih]

private theorem last {m n v : Mem} (short : Execution Protocol.step m es n)
    (long : Execution Protocol.step m (es ++ [a]) v) : Protocol.step n a v := by
  induction short with
  | nil => cases long with | cons go tail => cases tail; exact go
  | @cons _ z _ _ _ st _ ih =>
    cases long with
    | cons st' tail =>
      have det {a : Action Nat} {i j k : Mem} (h : Protocol.step i a j) (g : Protocol.step i a k) :
          j = k := by
        cases a with
        | sync => exact h.trans g.symm
        | mem => cases h <;> cases g <;> rfl
      rw [← det st st'] at tail
      exact ih tail

theorem extend (inv : At root x.1 (observe b o s) o) (pre : Scheduled root q es (label x o))
    (mem : Execution (step b) (origin b m) es s)
    (ctrl : (Protocol.schedule (raw root)).Tr x (.effect t a) y) (go : step b s a u) :
    ∃ r, At root y.1 (observe b r u) r ∧ Scheduled root q (es ++ [a]) (label y r) ∧
      (Protocol.schedule (MixedScheduler.program root)).Tr (label x o) (.effect t a) (label y r) := by
  obtain ⟨r, st, next⟩ := annotate_offer inv ctrl
  have plus := snoc pre st
  have long := replay plus (Silmaril.Memory.Execution.append mem (.cons go (.nil _)))
  exact ⟨r, next _ (last (replay pre mem) long), plus, st⟩

private theorem annotateTail {zs : List Tick} (path : (Protocol.schedule (raw root)).MTr x zs y)
    (fixed : Static x.1) (inv : At root x.1 (observe b o s) o)
    (pre : Scheduled root q es (label x o)) (mem : Execution (step b) (origin b m) es s)
    (tail : Execution (step b) s (Visible.events zs) v) :
    ∃ r, Static y.1 ∧ At root y.1 (observe b r v) r ∧
      (Protocol.schedule (MixedScheduler.program root)).MTr (label x o) zs (label y r) := by
  induction path generalizing es s o with
  | refl => cases tail; exact ⟨o, fixed, inv, .refl⟩
  | stepL st _ ih =>
    obtain ⟨t, a, rfl⟩ := visible_tick fixed st
    cases tail with
    | cons go rest =>
      obtain ⟨r, ready, plus, turn⟩ := extend inv pre mem st go
      obtain ⟨r', hs, hi, more⟩ := ih (persistent fixed (MixedScheduler.effect turn).1) ready plus
        (Silmaril.Memory.Execution.append mem (.cons go (.nil _))) rest
      exact ⟨r', hs, hi, .stepL turn more⟩

theorem annotate_prefix (fixed : Static x.1) (inv : At root x.1 m o)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x es y)
    (mem : Execution (step b) (origin b m) es s) :
    ∃ r, Static y.1 ∧ At root y.1 (observe b r s) r ∧
      Scheduled root (label x o) es (label y r) ∧ Execution Protocol.step m es (observe b r s) := by
  obtain ⟨zs, path, rfl⟩ := sched
  obtain ⟨r, hs, hit, run⟩ := annotateTail (b := b) (o := o) path fixed
    (by rwa [observe_initial]) ⟨[], .refl, rfl⟩ (.nil _) mem
  have h : Scheduled root (label x o) (Visible.events zs) (label y r) := ⟨zs, run, rfl⟩
  exact ⟨r, hs, hit, h, replay h mem⟩

private theorem pending {zs : List Tick} (path : (Protocol.schedule (raw root)).MTr x zs y)
    (eq : Visible.events zs = es ++ [a]) :
    ∃ u t v, Visible.Runs (Protocol.schedule (raw root)) x es u ∧
      (Protocol.schedule (raw root)).Tr u (.effect t a) v := by
  induction path generalizing es with
  | refl => simp [Visible.events] at eq
  | @stepL _ z _ _ _ go _ ih =>
    cases z with
    | env => exact go.1.2.elim
    | silent =>
      obtain ⟨u, t, v, ⟨_, sched, same⟩, st⟩ := ih eq
      exact ⟨u, t, v, ⟨_, .stepL go sched, same⟩, st⟩
    | effect t e =>
      cases es with
      | nil =>
        obtain rfl := (List.cons.inj eq).1
        exact ⟨_, _, _, ⟨[], .refl, rfl⟩, go⟩
      | cons f more =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq
        obtain ⟨u, i, v, ⟨_, sched, same⟩, st⟩ := ih rest
        exact ⟨u, i, v, ⟨_, .stepL go sched, congrArg (List.cons e) same⟩, st⟩

theorem offered_permissions (fixed : Static x.1) (inv : At root x.1 m o)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x (es ++ [a]) y)
    (mem : Execution (step b) (origin b m) es s) :
    ∃ r, Execution MixedScheduler.Transfer o (es ++ [a]) r := by
  obtain ⟨_, path, eq⟩ := sched
  obtain ⟨u, t, v, pre, st⟩ := pending path eq
  obtain ⟨n, _, ready, run, _⟩ := annotate_prefix fixed inv pre mem
  obtain ⟨r, next, _⟩ := annotate_offer ready st
  exact ⟨r, MixedScheduler.permissions (snoc run next)⟩

theorem no_fault (fixed : Static x.1) (inv : At root x.1 m o) (p : Policy) (b : RaceLadder.Model) :
    ¬ Fault (Protocol.schedule (raw root)) id p (step b) x (origin b m) := by
  rintro ⟨pre, a, y, s, sched, mem, _, bad⟩
  obtain ⟨r, h⟩ := offered_permissions fixed inv sched mem
  have good := MixedScheduler.clean_offer (MixedScheduler.transfer_clean h p)
  simp [good] at bad

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
