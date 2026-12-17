module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Literal
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Recover
import Silmaril.Proofs.SSA.PoolScripts.Cut
import Silmaril.Proofs.SSA.PoolScripts.Join
import Silmaril.Proofs.SSA.PoolScripts.Selection
import Silmaril.Proofs.SSA.PoolScripts.Characterize

/-! Reading, cutting and joining finite and infinite scripts.
Silmaril proofs for Neel Krishnaswami’s SC pools. See the [guide](../../../../docs/ssa/ssa-v2/comparisons/pool-scripts.md). -/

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

/-- Every live literal cursor has exactly the prescribed move. Off the path there are no moves. -/
theorem literal_move_iff {x y : Cursor A W F} {B N : Finset A} {l : MvLbl A W F X} {b : Bool} :
    (w.literal D).move x B N l b y ↔
      w.active x.pos ∧ x = w.atPos D x.pos ∧ B = (w.line x.pos).made ∧
      N = (w.line x.pos).learnt ∧ l = (w.line x.pos).label ∧ b = true ∧ y = w.atPos D (x.pos+1) :=
  Proofs.literal_move_iff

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

/-- Reading a complete literal word, including its selected tail, is equivalent to running
beside the specified siblings. No support or name-separation premise is needed. -/
theorem Backing.word_iff (back : Backing M sem E w q) {n : ℕ} (len : ∀ i, w.active i ↔ i < n) :
    (sys M sem (w.literal D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) ↔
      Word M sem E (s.withEnv (q 0)) (t.withEnv (q n)) w n :=
  Proofs.literal_word back len

/-- Infinitely many literal reads are equivalent to one whole stream beside the siblings.
The original marks must be checked separately. -/
theorem Backing.stream_iff (back : Backing M sem E w q) :
    (sys M sem (w.literal D)).Inf (s.withEnv (w.atPos D 0)) ↔ Stream M sem E (s.withEnv (q 0)) w :=
  Proofs.literal_stream back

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

variable {σ : Cfg A S W F X}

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

end SSA.PoolScripts
