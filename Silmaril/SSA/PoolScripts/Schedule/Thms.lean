module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Schedule
import Silmaril.Proofs.SSA.PoolScripts.Letters

/-! Prescribed schedules and recovery of outside letters.
Silmaril proofs for Neel Krishnaswami’s SC pools. See the [guide](../../../../docs/ssa/ssa-v2/comparisons/pool-scripts.md). -/

public section
namespace SSA.PoolScripts

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

variable {v v' : Apart S E} {u₀ u₁ : Whole S E}

section Ticks

variable {l : Option (PoolTraces.Letter E)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- A tick with a prescribed letter is a transition of the actual system. -/
theorem Tick.reach (h : Tick M sem E u₀ l u₁) : (sys M sem E).Reach u₀ u₁ :=
  Proofs.tick_reach h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Every ambient move has a concrete letter, including its actual mark. -/
theorem Tick.of_move {b : Bool} (h : (sys M sem E).move u₀ b u₁) :
    ∃ e : PoolTraces.Letter E, e.mark = b ∧ Tick M sem E u₀ (some e) u₁ :=
  Proofs.tick_of_move h

/-- Cut a prescribed finite or infinite schedule without changing any outside event. -/
theorem cut_schedule (hw : NomSepAlg.W1 A W) {us : ℕ → Whole S E} {live : ℕ → Prop}
    {events : ℕ → Option (PoolTraces.Letter E)} (hs : Sound M sem E (us 0))
    (hj : JRel sem E (us 0) v) (hd : (us 0).1 = v.1)
    (hr : ∀ i, live i → Tick M sem E (us i) (events i) (us (i+1))) :
    ∃ vs : ℕ → Apart S E, vs 0 = v ∧ ∀ i, (∀ j < i, live j) →
      JRel sem E (us i) (vs i) ∧ (us i).1 = (vs i).1 ∧
      (live i → CutTick M sem E (vs i) (events i) (vs (i+1))) :=
  Proofs.cut_schedule hw hs hj hd hr

omit [Nominal A X]

/-- Join a concrete schedule tick for tick with the very same outside letters. -/
theorem join_schedule (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    {vs : ℕ → Apart S E} {live : ℕ → Prop} {events : ℕ → Option (PoolTraces.Letter E)}
    (hj : JRel sem E u₀ (vs 0))
    (hr : ∀ i, live i → CutTick M sem E (vs i) (events i) (vs (i+1))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ j < i, live j) →
      JRel sem E (us i) (vs i) ∧ (live i → Tick M sem E (us i) (events i) (us (i+1))) :=
  Proofs.join_schedule hw hm hj hr

/-- Recognize a selected stretch followed by a sibling step or a specific outside move. -/
theorem boundary_iff {x y : Side S E} :
    Boundary M sem E (s.withEnv x) l (t.withEnv y) ↔
      ∃ e, e.outside = l.map PoolTraces.Letter.mark ∧
        Source M sem (gate E l) x e y ∧ Pass M sem s x.2.1 e t y.2.1 :=
  Proofs.boundary_iff

/-- Characterize precisely the scripts of a run at its given boundaries.
The optional outside letters also record a result taken from a sibling. -/
theorem record_trace {live : ℕ → Prop} {events : ℕ → Option (PoolTraces.Letter E)} :
    (∀ i, live i → Boundary M sem E ((xs i).withEnv (q i)) (events i)
        ((xs (i+1)).withEnv (q (i+1)))) ↔
      ∃ w, w.active = live ∧ Recording M sem E w xs q ∧ Prescribed M sem E w q events :=
  Proofs.record_trace

/-- Join a new reading with the prescribed outside trace.
Only positions of visible letters are shared between the two schedules. -/
theorem Recording.stitch_trace (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    {events : ℕ → Option (PoolTraces.Letter E)} (h : Recording M sem E w xs q)
    (trace : Prescribed M sem E w q events) (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ j < i, w.active j) →
      JRel sem E (us i) ((xs i).withEnv (q i)) ∧
      (w.active i → ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (events i) (us (i+1))) :=
  Proofs.stitch_trace hw hm h trace hj

/-- Every concrete backing admits a full ambient trace. -/
theorem Backing.prescribe (h : Backing M sem E w q) : ∃ events, Prescribed M sem E w q events :=
  Proofs.prescribe h

end Ticks

variable [MulAction (FinPerm A) E.Q]

/-- The two sibling outboxes uniquely determine even a hidden ambient continuation. -/
theorem Prescribed.unique {events events' : ℕ → Option (PoolTraces.Letter E)}
    (h : Prescribed M sem E w q events) (h' : Prescribed M sem E w q events')
    (hi : w.active i) : events i = events' i :=
  Proofs.unique_trace h h' hi

/-- The full unprojected letter is carried by the same renaming as the visible move. -/
theorem Prescribed.image {events events' : ℕ → Option (PoolTraces.Letter E)}
    (a : Prescribed M sem E w q events)
    (b : Prescribed M sem E (w.relabel ps) (fun i => ps i • q i) events')
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i) (hi : w.active i) :
    Image (ps (i+1)) (events i) (events' i) :=
  Proofs.image_trace a b sync hi

/-- Assemble a possibly different play with a prescribed outside trace, preserving all
fields by coherent renaming. Use `Backing.agreement` for a supported sibling start. -/
theorem replay_trace (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q)
    {events : ℕ → Option (PoolTraces.Letter E)} (trace : Prescribed M sem E w q events)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i)
    {u₀ : Whole S E} (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ (us : ℕ → Whole S E) (events' : ℕ → Option (PoolTraces.Letter E)), us 0 = u₀ ∧
      ∀ i, (∀ j < i, w.active j) → JRel sem E (us i) ((xs i).withEnv (ps i • q i)) ∧
        (w.active i → Image (ps (i+1)) (events i) (events' i) ∧
          ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (events' i) (us (i+1))) :=
  Proofs.replay_trace hw hm he hf hen back trace hp sync hj

end SSA.PoolScripts
