module

public import Silmaril.SSA.PoolScripts.History.Defs
import Silmaril.SSA.PoolScripts.Schedule.Thms
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.PoolScripts.Join
import Silmaril.Proofs.SSA.PoolScripts.Pass

public section
namespace SSA.PoolScripts.Proofs

universe u
open Nom Pool PoolTraces.History
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {w : Script A W F X} {D : Finset A} {allow : FinPerm A → Prop}
  {π ρ : FinPerm A} {n i : ℕ}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}

variable {us : ℕ → Whole S E} {u₀ u₁ u₂ : Whole S E} {es es' : ℕ → Option (PoolTraces.Letter E)}

section Original

omit [Nominal A X]

theorem along_stretch {l : List (Event E)} (h : Along M sem E l u₀ u₁)
    (st : (sys M sem E).SReach u₁ u₂) : Along M sem E l u₀ u₂ := by
  induction st with
  | refl => exact h
  | tail _ a ih => exact ih.step a

private theorem along_letter {l : List (Event E)} {a : PoolTraces.Letter E}
    (h : Along M sem E l u₀ u₁) (mv : Tick M sem E u₁ (some a) u₂) :
    Along M sem E (l ++ [eventOf a]) u₀ u₂ := by
  apply Along.move _ h
  change EMove sem E.part _ _ _ at mv
  cases mv with
  | mk before read act after fresh =>
    refine .mk before ?_ act after fresh
    obtain ⟨a', he, hs, hm, hl, hb, _, hd⟩ := read
    obtain rfl := Option.some.inj he
    rw [hs, hm, hl, hb, hd]
    exact ⟨a.legal, rfl⟩

theorem along_schedule
    (run : ∀ i < n, ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (es i) (us (i+1))) :
    Along M sem E (ambientHistory es n) (us 0) (us n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    obtain ⟨r, st, tick⟩ := run n (Nat.lt_succ_self n)
    have start := along_stretch (ih (fun i hi => run i (Nat.lt_succ_of_lt hi))) st
    unfold ambientHistory
    rw [List.range_succ, List.filterMap_append]
    cases eq : es n with
    | none =>
      rw [eq] at tick
      simpa [ambientHistory, eq] using start.step tick
    | some a =>
      rw [eq] at tick
      simpa [ambientHistory, eq] using along_letter start tick

variable [∀ k, Nominal A (S.Arg k)] {q : ℕ → Side S E}

theorem along_tail (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    {l : List (Event E)} {x : Side S E} (path : Along M sem E l u₀ u₁)
    (hj : JRel sem E u₁ (s.withEnv x)) (tailSteps : Steps M sem x.2.1 s t) :
    ∃ u₂, JRel sem E u₂ (t.withEnv x) ∧ Along M sem E l u₀ u₂ := by
  obtain ⟨_, st, h⟩ := merge_stretch hw hm hj
    (steps_lift (f := fun y : Side S E => y.2.1) (a := x) rfl tailSteps)
  exact ⟨_, h, along_stretch path st⟩

theorem along_ambient (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (rc : Recording M sem E w xs q) (tr : Prescribed M sem E w q es)
    (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) (live : ∀ j < n, w.active j)
    (tailSteps : Steps M sem (w.frame n) (xs n) t) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (q n)) ∧ Along M sem E (ambientHistory es n) u₀ u₁ := by
  obtain ⟨us, rfl, run⟩ := rc.stitch_trace hw hm tr hj
  have path := along_schedule (n := n) (fun i hi => (run i (fun j lt => live j (lt.trans hi))).2 (live i hi))
  exact along_tail hw hm path (run n live).1 ((rc.frame n).symm ▸ tailSteps)

end Original

variable [∀ k, Nominal A (S.Arg k)] {q : ℕ → Side S E}

theorem along_recording (ok : allow 1) (rc : Recording M sem E w xs q)
    (live : ∀ j < n, w.active j) (tailSteps : Steps M sem (w.frame n) (xs n) t) :
    Along M sem (w.env D allow) (w.history D allow n)
      ((xs 0).withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) := by
  have path : ∀ k ≤ n, Along M sem (w.env D allow) (w.history D allow k)
      ((xs 0).withEnv (w.atPos D 0)) ((xs k).withEnv (w.atPos D k)) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl _
    | succ k ih =>
      intro hk
      let ev := w.readEvent D allow k
      let mv := fun a B N l a' =>
        (w.env D allow).move a B N l ev.mark a' ∧ ev = ⟨a, B, l, ev.mark, a'⟩
      obtain ⟨r, st, hm⟩ := (pass_iff (s := xs k) (t := xs (k+1)) (a := w.atPos D k)
        (a' := w.atPos D (k+1)) (w.env D allow).part mv (w.line k).outside).mpr
        ⟨_, _, _, ⟨Read.literal ok (live k hk), rfl⟩, rc.pass k (live k hk)⟩
      rw [Script.history, List.range_succ, List.map_append]
      exact (along_stretch (ih (Nat.le_of_lt hk)) st).move ev hm
  exact along_stretch (path n le_rfl) (steps_lift (f := (w.env D allow).part) (a := w.atPos D n)
    rfl tailSteps)

end SSA.PoolScripts.Proofs
