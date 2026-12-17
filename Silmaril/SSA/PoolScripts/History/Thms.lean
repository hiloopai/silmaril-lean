module

public import Silmaril.SSA.PoolScripts.History.Defs
public import Silmaril.SSA.PoolScripts.Runs.Thms
public import Silmaril.SSA.PoolScripts.Schedule.Thms
public import Silmaril.SSA.PoolScripts.Replay.Thms
import Silmaril.Proofs.SSA.PoolScripts.History.Read
import Silmaril.Proofs.SSA.PoolScripts.History.Rename
import Silmaril.Proofs.SSA.PoolScripts.History.Prefix
import Silmaril.Proofs.SSA.PoolScripts.History.Ambient

/-! Literal finite histories of script tests and ambient runs.
Original Silmaril proofs for Neel Krishnaswami's SC pools, Unif §4.15. -/

public section
namespace SSA.PoolScripts

universe u
open Nom Pool PoolTraces.History
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {w : Script A W F X} {D : Finset A} {allow : FinPerm A → Prop}
  {π ρ : FinPerm A} {n i : ℕ}

/-- Exactly the first `n` projected events occur, with the test's marks. -/
theorem Script.mem_history {e : Event (w.env D allow)} :
    e ∈ w.history D allow n ↔ ∃ i < n, w.readEvent D allow i = e := by
  simp only [Script.history, List.mem_map, List.mem_range]

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X] in
/-- Every original outside letter contributes one event. Sibling ticks drop out. -/
theorem mem_ambientHistory {E : Pool.Env A W F X} {es : ℕ → Option (PoolTraces.Letter E)} {e : Event E} :
    e ∈ ambientHistory es n ↔ ∃ i < n, ∃ a, es i = some a ∧ eventOf a = e := by
  simp only [ambientHistory, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}

/-- Any run to this cursor reads the same word. One permutation for the
endpoint determines the entire prefix, even if the script continues. -/
theorem history_eq (hv : Visible w D) {l : List (Event (w.env D allow))}
    (h : Along M sem (w.env D allow) l (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n))) :
    (∀ j < n, w.active j) ∧ l = (w.history D allow n).map (Event.rename π) :=
  Proofs.history_eq hv h

/-- A reachable renamed cursor gives the specified history with the exact
pool and scheduler endpoint. There is no premise about reading future positions. -/
theorem reach_history_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) ↔
      Along M sem (w.env D allow) ((w.history D allow n).map (Event.rename π))
        (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n)) :=
  Proofs.reach_history_iff hv

/-- Reachability at a literal cursor is equivalent to reading its literal
word. This applies in particular to the equivariant test. -/
theorem reach_literal_iff (hv : Visible w D) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) ↔
      Along M sem (w.env D allow) (w.history D allow n)
        (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) :=
  Proofs.reach_literal_iff hv

/-- A prefix of a coherent play reads one consistently renamed history. -/
theorem Play.along (hp : Play M sem w D allow xs ps) (hv : Visible w D)
    (live : ∀ j < n, w.active j) :
    Along M sem (w.env D allow) ((w.history D allow n).map (Event.rename (ps n)))
      ((xs 0).withEnv (w.atPos D 0)) ((xs n).withEnv (ps n • w.atPos D n)) :=
  (reach_history_iff hv).mp (hp.reach live)

variable {us : ℕ → Whole S E} {u₀ u₁ u₂ : Whole S E} {es es' : ℕ → Option (PoolTraces.Letter E)}

omit [Nominal A X] in
/-- Read the exact outside history of a prescribed schedule. Selected
stretches and sibling ticks contribute only pool steps. -/
theorem along_schedule (run : ∀ i < n, ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (es i) (us (i+1))) :
    Along M sem E (ambientHistory es n) (us 0) (us n) :=
  Proofs.along_schedule run

variable [∀ k, Nominal A (S.Arg k)] {q : ℕ → Side S E}

/-- Record the literal prefix as a native history of the test, up to any
position in the next stretch. No visibility premise is needed. -/
theorem Recording.along (ok : allow 1) (rc : Recording M sem E w xs q)
    (live : ∀ j < n, w.active j) (tailSteps : Steps M sem (w.frame n) (xs n) t) :
    Along M sem (w.env D allow) (w.history D allow n)
      ((xs 0).withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) :=
  Proofs.along_recording ok rc live tailSteps

omit [Nominal A X] in
/-- Assemble the same prefix and trailing stretch in the original environment,
keeping its complete observable history, including unmarked moves. -/
theorem Recording.along_ambient (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (rc : Recording M sem E w xs q) (tr : Prescribed M sem E w q es)
    (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) (live : ∀ j < n, w.active j)
    (tailSteps : Steps M sem (w.frame n) (xs n) t) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (q n)) ∧ Along M sem E (ambientHistory es n) u₀ u₁ :=
  Proofs.along_ambient hw hm rc tr hj live tailSteps

variable [MulAction (FinPerm A) E.Q]

/-- The last cursor determines the entire ambient history, even when a
sibling collection projected to a quiet read. Only prefix support is needed. -/
theorem Prescribed.history_image (hv : Visible w D) (tr : Prescribed M sem E w q es)
    (bound : ∀ i ≤ n, Supports (↑(w.seen D i) : Set A) (q i))
    (hp : Play M sem w D allow xs ps) (live : ∀ j < n, w.active j)
    (image : ∀ i < n, Image (ps (i+1)) (es i) (es' i))
    (he : ps n • w.atPos D n = π • w.atPos D n) :
    ambientHistory es' n = (ambientHistory es n).map (Event.rename π) :=
  Proofs.history_image hv tr bound hp live image he

/-- One schedule for all prefixes. Any permutation representing the
cursor at a prefix renames its whole observable history. In particular a
literal cursor recovers a literal history. This also works for a stream. -/
theorem replay_history (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ (us : ℕ → Whole S E) (es' : ℕ → Option (PoolTraces.Letter E)), us 0 = u₀ ∧
      ∀ n, (∀ i < n, w.active i) →
        (w.active n → ∃ r, (sys M sem E).SReach (us n) r ∧ Tick M sem E r (es' n) (us (n+1))) ∧
        ∀ π : FinPerm A, ps n • w.atPos D n = π • w.atPos D n →
          JRel sem E (us n) ((xs n).withEnv (π • q n)) ∧
          ambientHistory es' n = (ambientHistory es n).map (Event.rename π) ∧
          Along M sem E ((ambientHistory es n).map (Event.rename π)) u₀ (us n) :=
  Proofs.replay_history hw hm hn he hf hen back tr h₀ down hp hj

/-- Rejoin a single reachable prefix, including any trailing steps, without
assuming a play of future positions. This preserves the selected endpoint in
the join relation and renames the entire ambient word by the cursor image. -/
theorem assemble_prefix (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (hj : JRel sem E u₀ (s.withEnv (q 0)))
    (hr : (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n))) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (π • q n)) ∧
      Along M sem E ((ambientHistory es n).map (Event.rename π)) u₀ u₁ :=
  Proofs.assemble_prefix hw hm hn he hf hen back tr h₀ hj hr

/-- A matching literal cursor recovers the original siblings and the exact
ambient word. No hypothesis about later positions is required. -/
theorem assemble_literal (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (hj : JRel sem E u₀ (s.withEnv (q 0)))
    (hr : (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n))) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (q n)) ∧ Along M sem E (ambientHistory es n) u₀ u₁ :=
  Proofs.assemble_literal hw hm hn he hf hen back tr h₀ hj hr

/-- Transfer a selected observation at any reachable literal cursor, then
reassemble beside the original siblings. Both histories are literal, with
their distinct marks and labels. Final scheduler knowledge can change. -/
theorem replace_history (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (hv : Visible w D)
    {σ σ' : Cfg A S W F X} {f : Finish A S W F X}
    (ord : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0))
    (hr : (sys M sem (w.test D)).Reach (D, σ, w.atPos D 0) (t.withEnv (w.atPos D n)))
    (ho : f.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ (t' : Core A S W F X) (u₁ : Whole S E),
      Along M sem (w.test D) (w.history D (fun π => ∀ a ∈ D, π a = a) n)
        (D, σ', w.atPos D 0) (t'.withEnv (w.atPos D n)) ∧
      f.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) ∧
      Along M sem E (ambientHistory es n) u₀ u₁ ∧ JRel sem E u₁ (t'.withEnv (q n)) :=
  Proofs.replace_history hw hm hn he hf hen back tr h₀ hv ord hj hr ho

end SSA.PoolScripts
