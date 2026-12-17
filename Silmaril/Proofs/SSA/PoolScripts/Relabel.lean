module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass

public section
namespace SSA.PoolScripts.Proofs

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

omit [Infinite A] [DecidableEq A] in
theorem line_id (e : Line A W F X) : e.rename 1 = e := by
  simp only [Line.rename, one_smul, map_id]

omit [∀ k, Nominal A (S.Arg k)] in
theorem raw_play (D : Finset A) (ok : allow 1)
    (hl : ∀ i, w.active i → Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1))) :
    Play M sem w D allow xs (fun _ => 1) := by
  refine ⟨rfl, fun _ _ => ok, fun _ _ => rfl, fun i hi => ?_⟩
  simpa only [one_smul, line_id] using hl i hi

theorem play (h : Recording M sem E w xs q) (D : Finset A) (ok : allow 1) :
    Play M sem w D allow xs (fun _ => 1) := by
  exact raw_play D ok h.pass

omit [∀ k, Nominal A (S.Arg k)] in
theorem play_fixes (h : Play M sem w D allow xs ps) {n : ℕ} (live : ∀ i < n, w.active i)
    (he : ps n • w.atPos D n = w.atPos D n) (hi : i ≤ n) :
    ∀ a ∈ w.seen D i, ps i a = a := by
  intro a ha
  have hj := play_agree h hi (fun j _ hj => live j hj) a ha
  exact hj.trans (agrees (he.trans (one_smul _ _).symm) a (seen_mono w D hi ha))

omit [∀ k, Nominal A (S.Arg k)] in
theorem play_literal (h : Play M sem w D allow xs ps) (hv : Visible w D) {n : ℕ}
    (live : ∀ i < n, w.active i) (he : ps n • w.atPos D n = w.atPos D n) (hi : i < n) :
    let z := w.relabel ps
    z.frame i = w.frame i ∧ z.frame (i+1) = w.frame (i+1) ∧
      (z.line i).made = (w.line i).made ∧ (z.line i).label = (w.line i).label ∧
      (z.line i).outside = (w.line i).outside := by
  have fix := play_fixes h live he (Nat.succ_le_of_lt hi)
  have hc := supports_at (hv.part i (live i hi)) _ fix
  have ev := event_agrees hv (live i hi) (hc.trans (one_smul _ _).symm)
  rw [map_id, one_smul] at ev
  refine ⟨?_, congrArg Cursor.part hc, ev.1, ev.2, rfl⟩
  cases i with
  | zero => exact hv.initial _ (play_fixes h live he (Nat.zero_le n))
  | succ j => exact hv.part j (live j (by omega)) _ (play_fixes h live he (Nat.le_of_lt hi))

variable [MulAction (FinPerm A) E.Q]

private theorem support_step (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (hi : w.active i)
    (hs : Supports (↑(w.seen D i) : Set A) (q i)) :
    Supports (↑(w.seen D (i+1)) : Set A) (q (i+1)) ∧
      Supports (↑(w.seen D (i+1)) : Set A) (w.line i).label := by
  have bound := seen_mono w D (Nat.zero_le i)
  have src := h.source i hi
  unfold Source at src
  split at src
  · exact BsThr.made hw hm hn hen bound hs src
  · exact BsEnv.made hen bound hs src

theorem support_prefix (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (live : ∀ k < i, w.active k) : Supports (↑(w.seen D i) : Set A) (q i) := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact (support_step hw hm hn hen h (live i (Nat.lt_succ_self _))
      (ih (fun k hk => live k (Nat.lt_succ_of_lt hk)))).1

theorem visible (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j) : Visible w D := by
  have st := fun i (hi : w.active i) => support_step hw hm hn hen h hi
    (support_prefix hw hm hn hen h h₀ (fun k hk => down k i hk hi))
  refine ⟨?_, ?_, ?_, ?_, fun i hi => (st i hi).2⟩
  · rw [← h.frame]
    exact fun π fix => congrArg (fun v => v.2.1) (h₀ π fix)
  · intro i hi
    have src := h.source i hi
    unfold Source at src
    split at src
    · exact BsThr.known hw src
    · exact BsEnv.known hen src
  · intro i hi
    have src := h.source i hi
    unfold Source at src
    split at src
    · exact BsThr.fresh src
    · exact BsEnv.fresh hen src
  · intro i hi
    rw [← h.frame]
    exact fun π fix => congrArg (fun v => v.2.1) ((st i hi).1 π fix)

theorem relabel (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (h : Backing M sem E w q)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i) :
    Recording M sem E (w.relabel ps) xs (fun i => ps i • q i) := by
  refine ⟨⟨fun i => congrArg (ps i • ·) (h.frame i), ?_⟩, hp.pass⟩
  intro i hi
  have src := h.source i hi
  change Source M sem E (ps i • q i) ((w.line i).rename (ps (i+1))) (ps (i+1) • q (i+1))
  rw [sync i hi]
  simp only [Source, Line.rename] at src ⊢
  cases eq : (w.line i).outside <;> rw [eq] at src
  · exact BsThr.smul hE hsem hen (hp.allowed i hi) src
  · exact BsEnv.smul hsem hen (hp.allowed i hi) src

theorem agreement (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play M sem w D allow xs ps) :
    ∀ i, w.active i → ps i • q i = ps (i+1) • q i := by
  intro i hi
  exact eq_on (support_prefix hw hm hn hen h h₀ (fun k hk => down k i hk hi)) (agrees (hp.glue i hi))

theorem reconstruct (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hE : M.Equivariant) (hsem : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps) :
    Recording M sem E (w.relabel ps) xs (fun i => ps i • q i) := by
  exact relabel hE hsem hen h hp (agreement hw hm hn hen h h₀ down hp)

end SSA.PoolScripts.Proofs
