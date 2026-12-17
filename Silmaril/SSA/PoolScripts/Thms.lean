module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Recover
import Silmaril.Proofs.SSA.PoolScripts.Cut
import Silmaril.Proofs.SSA.PoolScripts.Join
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Replace
import Silmaril.Proofs.SSA.PoolScripts.Characterize
import Silmaril.Proofs.SSA.PoolScripts.Selection
import Silmaril.Proofs.SSA.PoolScripts.Schedule
import Silmaril.Proofs.SSA.PoolScripts.Letters

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, SC Unif §4.15 (T1–3).
See the [guide](../../../docs/ssa/ssa-v2/comparisons/pool-scripts.md). -/

public section
namespace SSA.PoolScripts

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

/-- Previously exposed names remain exposed. -/
theorem Script.seen_mono (w : Script A W F X) (D : Finset A) : Monotone (w.seen D) :=
  Proofs.seen_mono w D

/-- One read of the literal template, including the exact learnt set. -/
theorem Read.literal {allow : FinPerm A → Prop} (ok : allow 1) (h : w.active i) :
    Read w D allow (w.atPos D i) (w.line i).made (w.line i).learnt
      (w.line i).label true (w.atPos D (i+1)) :=
  Proofs.read_id ok h

/-- Two readings at the same cursor agree pointwise on the visible names. -/
theorem agrees (h : π • w.atPos D i = ρ • w.atPos D i) :
    ∀ a ∈ w.seen D i, π a = ρ a :=
  Proofs.agrees h

/-- The cursor remembers no names of future moves. -/
theorem supports_at (h : Supports (↑(w.seen D i) : Set A) (w.frame i)) :
    Supports (↑(w.seen D i) : Set A) (w.atPos D i) :=
  Proofs.supports_at h

/-- The explicit visible support bounds suffice for the order on runs. -/
theorem Visible.named (h : Visible w D) : (w.test D).Named D :=
  Proofs.named h

/-- For a word or stream, the visible bounds are also necessary for a named test
with supported start. -/
theorem visible_iff (down : ∀ i, w.active (i+1) → w.active i) :
    Visible w D ↔ (w.test D).Named D ∧ Supports (↑D : Set A) (w.atPos D 0) :=
  Proofs.visible_iff down

/-- The image at the next position determines the entire visible event.
Additional names in the scheduler’s learnt set need not be fixed. -/
theorem event_agrees (h : Visible w D) (hi : w.active i)
    (he : π • w.atPos D (i+1) = ρ • w.atPos D (i+1)) :
    (w.line i).made.map π.toEmbedding = (w.line i).made.map ρ.toEmbedding ∧
      π • (w.line i).label = ρ • (w.line i).label :=
  Proofs.event_agrees h hi he

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

omit [Nominal A X] in
/-- Exact decomposition of a stretch ending in one move of the observer. -/
theorem pass_iff {Q : Type u} (f : Q → Part A W F)
    (mv : Q → Finset A → Finset A → MvLbl A W F X → Q → Prop) (b : Option Bool) {a a' : Q} :
    (∃ r, Relation.ReflTransGen (EStep M sem f) (s.withEnv a) r ∧
      EMove sem f mv r (t.withEnv a')) ↔
    ∃ B N l, mv a B N l a' ∧ Pass M sem s (f a) ⟨B, N, l, b⟩ t (f a') :=
  Proofs.pass_iff f mv b

/-- Every script letter is realized by actual selected steps followed by one marked move. -/
theorem Play.step (h : Play M sem w D allow xs ps) (hi : w.active i) :
    let T := sys M sem (w.env D allow)
    ∃ r, T.SReach ((xs i).withEnv (ps i • w.atPos D i)) r ∧
      T.move r true ((xs (i+1)).withEnv (ps (i+1) • w.atPos D (i+1))) :=
  Proofs.play_step h hi

/-- Every finite prefix reaches its displayed cursor. -/
theorem Play.reach (h : Play M sem w D allow xs ps) {n : ℕ}
    (live : ∀ i < n, w.active i) :
    (sys M sem (w.env D allow)).Reach ((xs 0).withEnv (w.atPos D 0))
      ((xs n).withEnv (ps n • w.atPos D n)) :=
  Proofs.play_reach h live

/-- An endless play is an infinite marked run of the tester. -/
theorem Play.inf (h : Play M sem w D allow xs ps) (live : ∀ i, w.active i) :
    (sys M sem (w.env D allow)).Inf ((xs 0).withEnv (w.atPos D 0)) :=
  Proofs.play_inf h live

/-- The entire prefix uses the same images of visible names as its final cursor. -/
theorem Play.agree (h : Play M sem w D allow xs ps) {j : ℕ} (hij : i ≤ j)
    (live : ∀ k, i ≤ k → k < j → w.active k) :
    ∀ a ∈ w.seen D i, ps i a = ps j a :=
  Proofs.play_agree h hij live

/-- Reads of an entire finite word, including a possible trailing stretch of selected steps. -/
theorem reach_iff {n : ℕ} (len : ∀ i, w.active i ↔ i < n) {v : Cursor A W F} (hv : v.pos = n) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv v) ↔
      ∃ xs ps, xs 0 = s ∧ Play M sem w D allow xs ps ∧ ps n • w.atPos D n = v ∧
        Steps M sem v.part (xs n) t :=
  Proofs.reach_iff len hv

/-- Infinite coverage is equivalent to one coherent play of all positions. -/
theorem inf_iff :
    (sys M sem (w.env D allow)).Inf (s.withEnv (w.atPos D 0)) ↔
      (∀ i, w.active i) ∧ ∃ xs ps, xs 0 = s ∧ Play M sem w D allow xs ps :=
  Proofs.inf_iff

variable [∀ k, Nominal A (S.Arg k)]

variable {v v' : Apart S E} {u₀ u₁ : Whole S E}

/-- Cut a finite, sound whole-pool run. The endpoint retains the exact scheduler knowledge. -/
theorem cut_word (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Reach u₀ u₁) :
    ∃ v' w n, Word M sem E v v' w n ∧ JRel sem E u₁ v' ∧ u₁.1 = v'.1 :=
  Proofs.cut_word hw hs hj hd hr

/-- Cut an infinite run with infinitely many genuine ambient marks. -/
theorem cut_inf (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Inf u₀) :
    ∃ w, Stream M sem E v w ∧ w.marked :=
  Proofs.cut_inf hw hs hj hd hr

/-- Cut a pool-only divergence, keeping the two kinds of infinite tail and both kinds of bottom. -/
theorem cut_div (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Div u₀) :
    Divergent M sem E v :=
  Proofs.cut_div hw hs hj hd hr

section Assembly

omit [Nominal A X]

/-- One sibling event or ambient move against a possibly different selected pool. -/
theorem merge_event (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) {x y : Side S E}
    (hs : Source M sem E x e y) (hp : Pass M sem s x.2.1 e t y.2.1)
    (hj : JRel sem E u₀ (s.withEnv x)) :
    ∃ u₁, Joined M sem E u₀ e u₁ ∧ JRel sem E u₁ (t.withEnv y) :=
  Proofs.merge_event hw hm hs hp hj

/-- Produce a single whole schedule by joining at every position.
Each true or false ambient mark, label projection, made set and learnt set is preserved. -/
theorem Recording.stitch (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (h : Recording M sem E w xs q) (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ k < i, w.active k) →
      JRel sem E (us i) ((xs i).withEnv (q i)) ∧
      (w.active i → Joined M sem E (us i) (w.line i) (us (i+1))) :=
  Proofs.stitch hw hm h hj

omit [∀ k, Nominal A (S.Arg k)] in
/-- Extract an ambient move with its original mark. -/
theorem Joined.move (h : Joined M sem E u₀ e u₁) {b : Bool} (hb : e.outside = some b) :
    ∃ r, (sys M sem E).SReach u₀ r ∧ (sys M sem E).move r b u₁ :=
  Proofs.joined_move h hb

omit [∀ k, Nominal A (S.Arg k)] in
/-- A sibling event always contributes at least one genuine pool step. -/
theorem Joined.step (h : Joined M sem E u₀ e u₁) (hb : e.outside = none) :
    ∃ r, (sys M sem E).SReach u₀ r ∧ (sys M sem E).step r u₁ :=
  Proofs.joined_step h hb

/-- Join a finite word. A sibling-only word uses no ambient moves. -/
theorem join_word (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) {n : ℕ}
    (hj : JRel sem E u₀ v) (word : Word M sem E v v' w n) :
    ∃ u₁, JRel sem E u₁ v' ∧ (sys M sem E).Reach u₀ u₁ ∧
      ((∀ i < n, (w.line i).outside = none) → (sys M sem E).SReach u₀ u₁) :=
  Proofs.join_word hw hm hj word

/-- Recover infinitely many genuine ambient marks from the marked stream. -/
theorem join_inf (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (stream : Stream M sem E v w) (marks : w.marked) :
    (sys M sem E).Inf u₀ :=
  Proofs.join_inf hw hm hj stream marks

/-- All three pool-only cases reconstruct actual divergence. -/
theorem join_div (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (h : Divergent M sem E v) : (sys M sem E).Div u₀ :=
  Proofs.join_div hw hm hj h

end Assembly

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

/-- Joint disabledness tests both pools and the actual environment.
For stuckness also check that the whole pool has a thread. -/
theorem dead_iff (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hs : Sound M sem E u₀) (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) :
    (sys M sem E).Dead u₀ ↔
      ¬ v.2.1.AtBot ∧ ¬ v.2.2.1.AtBot ∧
      (∀ r, ¬ (W3 M sem E).a v r) ∧ (∀ r, ¬ (W3 M sem E).b v r) ∧
      (∀ b r, ¬ (W3 M sem E).m v b r) :=
  Proofs.dead_iff hw hm hs hj hd

section Selections

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- An arbitrary set of initial thread ids determines a split. -/
theorem split (keep : A → Bool) (σ : Cfg A S W F X) : Split σ (select keep σ) (others keep σ) :=
  Proofs.split keep σ

variable [MulAction (FinPerm A) E.Q]

/-- Build the supported sibling state for a prescribed split and residual part. -/
theorem start_split {σ₁ σ₂ : Cfg A S W F X} {a : E.Q} (hk : Known E D σ a)
    (hs : Split σ σ₁ σ₂) (hrest : Supports (↑D : Set A) σ₂.rest) (hf : Fits sem σ (E.part a)) :
    ∃ g, JRel sem E (D, σ, a) (D, σ₁, (σ₂, g, a)) ∧
      Supports (↑D : Set A) (σ₂, g, a) ∧ Fits sem σ₁ g :=
  Proofs.start_split hk hs hrest hf

/-- A named, fitting whole pool supplies a supported initial sibling state for any selection. -/
theorem start (keep : A → Bool) {a : E.Q} (hk : Known E D σ a) (hf : Fits sem σ (E.part a)) :
    ∃ g, JRel sem E (D, σ, a) (D, select keep σ, (others keep σ, g, a)) ∧
      Supports (↑D : Set A) (others keep σ, g, a) ∧ Fits sem (select keep σ) g :=
  Proofs.start keep hk hf

/-- Exact finite endpoint, infinite marked run and divergence tests for any selection.
The finite test observes the entire pool and ambient state, with final knowledge existential. -/
theorem characterize (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (keep : A → Bool) {a : E.Q} (hk : Known E D σ a) (hs : Sound M sem E (D, σ, a)) :
    ∃ g, let v : Apart S E := (D, select keep σ, (others keep σ, g, a))
      JRel sem E (D, σ, a) v ∧
      (∀ τ b, (∃ d, (sys M sem E).Reach (D, σ, a) (d, τ, b)) ↔
        ∃ w n v' d, Visible w D ∧ Word M sem E v v' w n ∧ JRel sem E (d, τ, b) v') ∧
      ((sys M sem E).Inf (D, σ, a) ↔ ∃ w, Visible w D ∧ Stream M sem E v w ∧ w.marked) ∧
      ((sys M sem E).Div (D, σ, a) ↔ Divergent M sem E v) :=
  Proofs.characterize hw hm hn keep hk hs

end Selections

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
