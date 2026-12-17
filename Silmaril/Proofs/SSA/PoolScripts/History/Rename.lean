module

public import Silmaril.SSA.PoolScripts.History.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.SSA.PoolScripts.Replay.Thms
import Silmaril.SSA.PoolScripts.Schedule.Thms
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Letters
import Silmaril.Proofs.SSA.PoolScripts.History.Read
import Silmaril.Proofs.SSA.PoolScripts.History.Ambient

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

variable [∀ k, Nominal A (S.Arg k)] {q : ℕ → Side S E} [MulAction (FinPerm A) E.Q]

omit [∀ k, Nominal A (S.Arg k)] in
private theorem agree_at (hp : Play M sem w D allow xs ps) (live : ∀ j < n, w.active j)
    (he : ps n • w.atPos D n = π • w.atPos D n) (le : i ≤ n) :
    ∀ a ∈ w.seen D i, ps i a = π a := by
  intro a ha
  exact (hp.agree le (fun j _ hj => live j hj) a ha).trans (agrees he _ (seen_mono w D le ha))

theorem history_image (hv : Visible w D) (tr : Prescribed M sem E w q es)
    (bound : ∀ i ≤ n, Supports (↑(w.seen D i) : Set A) (q i))
    (hp : Play M sem w D allow xs ps) (live : ∀ j < n, w.active j)
    (image : ∀ i < n, Image (ps (i+1)) (es i) (es' i))
    (he : ps n • w.atPos D n = π • w.atPos D n) :
    ambientHistory es' n = (ambientHistory es n).map (Event.rename π) := by
  unfold ambientHistory
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i hi
  have lt := List.mem_range.mp hi
  have on := live _ lt
  have fix := agree_at hp live he (Nat.succ_le_of_lt lt)
  have img := image _ lt
  cases a : es i <;> cases b : es' i <;> rw [a, b] at img
  · rfl
  · exact img.elim
  · exact img.elim
  · rename_i u v
    obtain ⟨mark, src⟩ := tr i on
    rw [a] at mark src
    unfold Source at src
    rw [mark] at src
    have left := eq_on (bound i lt.le) (fun x hx => fix x (seen_mono w D (Nat.le_succ i) hx))
    have right := eq_on (bound (i+1) lt) fix
    obtain ⟨made, label⟩ := event_agrees hv on (eq_on (supports_at (hv.part i on)) fix)
    obtain ⟨hs, hd, hm, hl⟩ := ambient_agrees src left right made label
    obtain ⟨hs', hd', hb, hm', _, hl'⟩ := img
    simp only [Option.map_some, Event.rename, eventOf]
    rw [hs'.trans hs, hd'.trans hd, hm'.trans hm, hl'.trans hl, hb]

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
          Along M sem E ((ambientHistory es n).map (Event.rename π)) u₀ (us n) := by
  have sync := back.agreement hw hm hn hen h₀ down hp
  obtain ⟨us, es', rfl, run⟩ := replay_trace hw hm he hf hen back tr hp sync hj
  refine ⟨us, es', rfl, fun n live => ⟨fun on => ((run n live).2 on).2, ?_⟩⟩
  intro π eq
  have bound := fun i (hi : i ≤ n) =>
    back.support_prefix hw hm hn hen h₀ (fun j lt => live j (lt_of_lt_of_le lt hi))
  have step := fun i (hi : i < n) => (run i (fun j lt => live j (lt.trans hi))).2 (live i hi)
  have path := along_schedule (n := n) (fun i hi => (step i hi).2)
  have same := history_image (back.visible hw hm hn hen h₀ down) tr bound hp live
    (fun i hi => (step i hi).1) eq
  have side : ps n • q n = π • q n := eq_on (bound n le_rfl) (agrees eq)
  exact ⟨side ▸ (run n live).1, same, same ▸ path⟩

theorem replace_history (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (rc : Recording M sem E w xs q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (len : ∀ i, w.active i ↔ i < n)
    {σ σ' : Cfg A S W F X} {f : Finish A S W F X} (hs : xs 0 = (D, σ))
    (ord : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0))
    (ht : Steps M sem (w.frame n) (xs n) t) (ho : f.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ (t' : Core A S W F X) (u₁ : Whole S E),
      Along M sem (w.test D) (w.history D (fun π => ∀ a ∈ D, π a = a) n)
        (D, σ', w.atPos D 0) (t'.withEnv (w.atPos D n)) ∧
      f.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) ∧
      Along M sem E (ambientHistory es n) u₀ u₁ ∧ JRel sem E u₁ (t'.withEnv (q n)) := by
  have down := fun j i (lt : j < i) (h : w.active i) => (len j).mpr (lt.trans ((len i).mp h))
  have live := fun i (hi : i < n) => (len i).mpr hi
  obtain ⟨ys, ps, t', init, hp, fixed, tailSteps, post⟩ := match_word ord len hs rc.pass ht ho
  obtain ⟨us, es', _, run⟩ := replay_history hw hm hn he hf hen rc.toBacking tr h₀ down hp
    (by rw [init]; exact hj)
  obtain ⟨join, _, path⟩ := (run n live).2 1 (fixed.trans (one_smul _ _).symm)
  rw [one_smul] at join
  rw [history_id] at path
  obtain ⟨u, hu, ambient⟩ := along_tail hw hm path join ((rc.frame n).symm ▸ tailSteps)
  refine ⟨t', u, ?_, post, ambient, hu⟩
  have read := hp.reach live
  rw [init, fixed] at read
  have projected := (reach_literal_iff (rc.toBacking.visible hw hm hn hen h₀ down)).mp read
  exact along_stretch projected (steps_lift (f := (w.test D).part) (a := w.atPos D n) rfl tailSteps)

end SSA.PoolScripts.Proofs
