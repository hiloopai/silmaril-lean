module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Replace

/-! Replacing the pool at a script.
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

/-- A concrete cut runs the literal script or the equivariant test. -/
theorem Recording.play (h : Recording M sem E w xs q) (D : Finset A) (ok : allow 1) :
    Play M sem w D allow xs (fun _ => 1) :=
  Proofs.play h D ok

omit [∀ k, Nominal A (S.Arg k)] in
/-- Matching the literal last cursor fixes all previously exposed names. -/
theorem Play.fixes (h : Play M sem w D allow xs ps) {n : ℕ} (live : ∀ i < n, w.active i)
    (he : ps n • w.atPos D n = w.atPos D n) (hi : i ≤ n) :
    ∀ a ∈ w.seen D i, ps i a = a :=
  Proofs.play_fixes h live he hi

omit [∀ k, Nominal A (S.Arg k)] in
/-- Equality at the last cursor implies literal agreement of all visible events and frames. -/
theorem Play.literal (h : Play M sem w D allow xs ps) (hv : Visible w D) {n : ℕ}
    (live : ∀ i < n, w.active i) (he : ps n • w.atPos D n = w.atPos D n) (hi : i < n) :
    let z := w.relabel ps
    z.frame i = w.frame i ∧ z.frame (i+1) = w.frame (i+1) ∧
      (z.line i).made = (w.line i).made ∧ (z.line i).label = (w.line i).label ∧
      (z.line i).outside = (w.line i).outside :=
  Proofs.play_literal h hv live he hi

section Names

variable [MulAction (FinPerm A) E.Q]

/-- Starting with supported siblings and ambient state, no hidden name appears in the backing. -/
theorem Backing.support_prefix (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (live : ∀ k < i, w.active k) : Supports (↑(w.seen D i) : Set A) (q i) :=
  Proofs.support_prefix hw hm hn hen h h₀ live

/-- Supported siblings automatically discharge the visible name test. -/
theorem Backing.visible (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j) : Visible w D :=
  Proofs.visible hw hm hn hen h h₀ down

/-- Reconstruct with explicit agreement on the backing at each read.
This local condition can be used even if the backing is not initially supported. -/
theorem Backing.relabel (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (h : Backing M sem E w q)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i) :
    Recording M sem E (w.relabel ps) xs (fun i => ps i • q i) :=
  Proofs.relabel hE hsem hen h hp sync

/-- A supported sibling start discharges the pointwise replay condition. -/
theorem Backing.agreement (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play M sem w D allow xs ps) :
    ∀ i, w.active i → ps i • q i = ps (i+1) • q i :=
  Proofs.agreement hw hm hn hen h h₀ down hp

/-- Pull a play back to genuine sibling and ambient moves. No private
steps of the selected pool are synchronized with the original run. -/
theorem Backing.reconstruct (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (hE : M.Equivariant) (hsem : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (h : Backing M sem E w q) (h₀ : Supports (↑D : Set A) (q 0))
    (down : ∀ j i, j < i → w.active i → w.active j)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps) :
    Recording M sem E (w.relabel ps) xs (fun i => ps i • q i) :=
  Proofs.reconstruct hw hm hn hE hsem hen h h₀ down hp

end Names

variable {σ σ' : Cfg A S W F X} {out : Finish A S W F X} {n : ℕ}

/-- Instantiate the five original clauses at a visible script. For `LeRet` use the empty stop post. -/
theorem test_order (hv : Visible w D) {d : Finset A} {T : Tbl A W F} {a : A} {o : Option F}
    {c c' : Tree (thrSigF A F S).R X} {p : Part A W F} {Sp : Finset A → Set (Part A W F)}
    (h : LeR M sem Sp d c c' p) (hd : d ⊆ D) (ha : a ∈ D) (ht : Supports (↑D : Set A) T)
    (hp : supp p ⊆ D) (ho : ∀ f, o = some f → supp f ⊆ D) (hs : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T a c p o) (w.frame 0)) :
    PoolLeR M sem (w.test D) D (Cfg.one T a c p o) (Cfg.one T a c' p o) (w.atPos D 0) :=
  Proofs.test_order hv h hd ha ht hp ho hs hf

omit [∀ k, Nominal A (S.Arg k)] in
/-- Recover a replacement play for any of the four terminal observations,
without needing concrete siblings. -/
theorem match_word (h : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0))
    (len : ∀ i, w.active i ↔ i < n) (hs : xs 0 = (D, σ))
    (hl : ∀ i, w.active i → Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1)))
    (ht : Steps M sem (w.frame n) (xs n) t) (hf : out.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ ys ps t', ys 0 = (D, σ') ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps ∧
      ps n • w.atPos D n = w.atPos D n ∧ Steps M sem (w.frame n) (ys n) t' ∧
      out.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) :=
  Proofs.match_word h len hs hl ht hf

omit [∀ k, Nominal A (S.Arg k)] in
/-- Transfer an entire stream using the original infinite-test clause.
The selected steps per letter can change without a uniform bound. -/
theorem match_stream (h : PoolLe M sem (w.test D) D σ σ' (w.atPos D 0))
    (live : ∀ i, w.active i) (hs : xs 0 = (D, σ))
    (hl : ∀ i, Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1))) :
    ∃ ys ps, ys 0 = (D, σ') ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps :=
  Proofs.match_stream h live hs hl

section Replacement

variable [MulAction (FinPerm A) E.Q]

/-- Return to the original siblings and ambient state at every cursor.
The end condition is on the selected pool, including for a stuck test. -/
theorem replace_word (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (rc : Recording M sem E w xs q) (h₀ : Supports (↑D : Set A) (q 0))
    (len : ∀ i, w.active i ↔ i < n) (hs : xs 0 = (D, σ))
    (ord : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0))
    (ht : Steps M sem (w.frame n) (xs n) t) (ho : out.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ (ys : ℕ → Core A S W F X) (ps : ℕ → FinPerm A) (t' : Core A S W F X) (u₁ : Whole S E),
      ys 0 = (D, σ') ∧ Recording M sem E (w.relabel ps) ys (fun i => ps i • q i) ∧
      Steps M sem (w.frame n) (ys n) t' ∧
      (∀ i ≤ n, ps i • q i = q i) ∧ (∀ i < n, ((w.relabel ps).line i).label = (w.line i).label ∧
        ((w.relabel ps).line i).made = (w.line i).made) ∧
      JRel sem E u₁ (t'.withEnv (q n)) ∧ (sys M sem E).Reach u₀ u₁ ∧
      out.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) :=
  Proofs.replace_word hw hm hn he hf hen rc h₀ len hs ord hj ht ho

/-- Produce a whole execution of the replacement with a common, coherent
renaming on each prefix, even if there are arbitrarily many forks. -/
theorem replace_stream (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (rc : Recording M sem E w xs q) (h₀ : Supports (↑D : Set A) (q 0))
    (live : ∀ i, w.active i) (hs : xs 0 = (D, σ))
    (ord : PoolLe M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0)) :
    ∃ (ys : ℕ → Core A S W F X) (ps : ℕ → FinPerm A) (us : ℕ → Whole S E),
      ys 0 = (D, σ') ∧ us 0 = u₀ ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps ∧
      (∀ i, JRel sem E (us i) ((ys i).withEnv (ps i • q i)) ∧
        Joined M sem E (us i) ((w.relabel ps).line i) (us (i+1))) ∧
      (w.marked → (sys M sem E).Inf u₀) ∧
      ((∀ i, (w.line i).outside = none) → (sys M sem E).Div u₀) :=
  Proofs.replace_stream hw hm hn he hf hen rc h₀ live hs ord hj

end Replacement

end SSA.PoolScripts
