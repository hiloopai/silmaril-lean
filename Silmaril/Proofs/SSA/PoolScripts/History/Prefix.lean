module

public import Silmaril.SSA.PoolScripts.History.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.SSA.PoolScripts.Replay.Thms
import Silmaril.SSA.PoolScripts.Schedule.Thms
import Silmaril.Proofs.SSA.PoolScripts.Replace
import Silmaril.Proofs.SSA.PoolScripts.History.Read
import Silmaril.Proofs.SSA.PoolScripts.History.Rename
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

/-- Stop at the reached cursor. No requirement to read the rest of a stream. -/
private def cutAt (w : Script A W F X) (n : ℕ) : Script A W F X :=
  ⟨w.frame, w.line, (· < n)⟩

private theorem cut_seen (k : ℕ) : (cutAt w n).seen D k = w.seen D k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Script.seen, Script.seen, ih]; rfl

private theorem cut_pos (k : ℕ) : (cutAt w n).atPos D k = w.atPos D k := by
  rw [Script.atPos, Script.atPos, cut_seen]
  rfl

private theorem cut_reach {v v' : Finset A × Cfg A S W F X × Cursor A W F}
    (hr : (sys M sem (w.env D allow)).Reach v v') (h₀ : v.2.2.pos = 0) (le : v'.2.2.pos ≤ n) :
    (∀ j < v'.2.2.pos, w.active j) ∧ (sys M sem ((cutAt w n).env D allow)).Reach v v' := by
  induction hr with
  | refl => exact ⟨fun j hj => (Nat.not_lt_zero _ (h₀ ▸ hj)).elim, .refl _⟩
  | tail _ tr ih =>
    rcases tr with st | ⟨b, mv⟩
    · cases st with
      | mk fit act hd =>
        obtain ⟨live, hr⟩ := ih le
        exact ⟨live, hr.trans (.step (.mk fit act hd))⟩
    · cases mv with
      | mk fit read act after hd =>
        cases read with
        | mk k ρ hk ok =>
          change k+1 ≤ n at le
          obtain ⟨live, hr⟩ := ih (Nat.le_of_lt le)
          refine ⟨fun j hj => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim (live j)
            (fun h => h.symm ▸ hk), ?_⟩
          have rd := Read.mk (w := cutAt w n) (D := D) (allow := allow) k ρ le ok
          rw [cut_pos, cut_pos] at rd
          exact hr.trans (.move (.mk fit rd act after hd))

variable [∀ k, Nominal A (S.Arg k)] {q : ℕ → Side S E} [MulAction (FinPerm A) E.Q]

theorem assemble_prefix (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (hj : JRel sem E u₀ (s.withEnv (q 0)))
    (hr : (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (π • w.atPos D n))) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (π • q n)) ∧
      Along M sem E ((ambientHistory es n).map (Event.rename π)) u₀ u₁ := by
  obtain ⟨live, path⟩ := cut_reach (n := n) hr rfl le_rfl
  let z := cutAt w n
  have len : ∀ i, z.active i ↔ i < n := fun _ => Iff.rfl
  have b : Backing M sem E z q := ⟨back.frame, fun i hi => back.source i (live i hi)⟩
  have p : Prescribed M sem E z q es := fun i hi => tr i (live i hi)
  have read : (sys M sem (z.test D)).Reach (s.withEnv (z.atPos D 0)) (t.withEnv (π • z.atPos D n)) := by
    rw [show z.atPos D 0 = _ from cut_pos 0, show z.atPos D n = _ from cut_pos n]
    exact path
  obtain ⟨xs, ps, init, hp, eq, tailSteps⟩ := (PoolScripts.reach_iff len rfl).mp read
  obtain ⟨us, es', _, run⟩ := replay_history hw hm hn he hf hen b p h₀
    (fun _ _ lt hi => lt.trans hi) hp (by rw [init]; exact hj)
  obtain ⟨join, _, along⟩ := (run n fun _ hi => hi).2 π eq
  have part : (π • q n).2.1 = (π • z.atPos D n).part := congrArg (π • ·) (b.frame n)
  exact along_tail hw hm along join (part.symm ▸ tailSteps)

theorem assemble_literal (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q) (tr : Prescribed M sem E w q es)
    (h₀ : Supports (↑D : Set A) (q 0)) (hj : JRel sem E u₀ (s.withEnv (q 0)))
    (hr : (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n))) :
    ∃ u₁, JRel sem E u₁ (t.withEnv (q n)) ∧ Along M sem E (ambientHistory es n) u₀ u₁ := by
  have h := assemble_prefix hw hm hn he hf hen back tr h₀ hj (π := 1) (t := t) (n := n)
  rw [one_smul, one_smul, history_id] at h
  exact h hr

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
      Along M sem E (ambientHistory es n) u₀ u₁ ∧ JRel sem E u₁ (t'.withEnv (q n)) := by
  obtain ⟨t', read, post⟩ := finite_order ord hr ho
  obtain ⟨u, hu, path⟩ := assemble_literal hw hm hn he hf hen back tr h₀ (s := (D, σ')) hj read
  exact ⟨t', u, (reach_literal_iff (s := (D, σ')) hv).mp read, post, path, hu⟩

end SSA.PoolScripts.Proofs
