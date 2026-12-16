module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Frozen
import Silmaril.Proofs.SSA.RAMovingFrame.Read
import Silmaril.Proofs.SSA.RAMovingFrame.Moving
import Silmaril.Proofs.SSA.RAMovingFrame.Iteration
import Silmaril.Proofs.SSA.RAMovingFrame.Readback
import Silmaril.Proofs.SSA.RAMovingFrame.Pool
import Silmaril.Proofs.SSA.RAMovingFrame.Temporary
import Silmaril.Proofs.SSA.RAMovingFrame.Enumeration
import Silmaril.Proofs.SSA.RAMovingFrame.Unrestricted
import Silmaril.Proofs.SSA.RAMovingFrame.Allocate
import Silmaril.Proofs.SSA.RAMovingFrame.Down
import Silmaril.Proofs.SSA.RAMovingFrame.Nominal
import Silmaril.Proofs.SSA.RAMovingFrame.Fixed
import Silmaril.Proofs.SSA.RAMovingFrame.Rename
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes
import Silmaril.Proofs.SSA.RAMovingFrame.Bind
import Silmaril.Proofs.SSA.RAMovingFrame.Closure
import Silmaril.Proofs.SSA.RAMovingFrame.LogLoop
import Silmaril.Proofs.SSA.RAMovingFrame.Overwrites
import Silmaril.Proofs.SSA.RAMovingFrame.Repeat
import Silmaril.Proofs.SSA.RAMovingFrame.Interrupted
import Silmaril.Proofs.SSA.RAMovingFrame.Loop
import Silmaril.Proofs.SSA.RAMovingFrame.Boundary
import Silmaril.Proofs.SSA.RAMovingFrame.Triple
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.Along
import Silmaril.Proofs.SSA.RAMovingFrame.Replay
import Silmaril.Proofs.SSA.RAMovingFrame.Frames
import Silmaril.Proofs.SSA.RAMovingFrame.Names
import Silmaril.Proofs.SSA.RAMovingFrame.Gap
import Silmaril.Proofs.SSA.RAMovingFrame.Append
import Silmaril.Proofs.SSA.RAMovingFrame.History
import Silmaril.Proofs.SSA.RAMovingFrame.Order

/-!
# Refinement with changing frames and iteration

New results for Neel Krishnaswami's *ssa-v2*, §9.5. See [README.md](README.md).
-/

public section

universe u

namespace Silmaril.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA
open scoped Pointwise

section Exact

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {h : WStore A V} {s : Finset A}

/-- Restrict the quantification over all environments to the nominal ones. -/
theorem along_nominal (ref : (raW A V).RefAlong c d h) : (raW A V).RefNom s c d h :=
  ⟨fun E _ D q _ _ _ => ref.exits E D q, fun E _ D q _ _ _ => ref.covers E D q,
    fun E _ D q _ _ _ => ref.divAt E D q, fun E _ D q _ _ _ => ref.infs E D q⟩

/-- Freeze any compatible frame and recover exact nominal outcomes and may-divergence. -/
theorem nominal_refines (hc : Supports (↑s : Set A) c)
    (hd : Supports (↑s : Set A) d) (safe : ¬ (raW A V).Faults c h)
    (ref : (raW A V).RefNom s c d h) : (raW A V).Refines c d {h} :=
  Proofs.SSA.RAMovingFrame.nominal_refines hc hd safe ref

/-- The unrestricted moving-frame order implies fixed-frame refinement of safe threads. -/
theorem along_refines (hc : Supports (↑s : Set A) c) (hd : Supports (↑s : Set A) d)
    (safe : ¬ (raW A V).Faults c h) (ref : (raW A V).RefAlong c d h) :
    (raW A V).Refines c d {h} :=
  nominal_refines hc hd safe (along_nominal ref)

/-- Erase frame changes from a nonfaulting thread's exit, including the exact private names. -/
theorem project_exit {E : Env A (WStore A V)} {q q' : E.Q} {D B N : Finset A} {x : X}
    {k : WStore A V} (e : (raW A V).AExits E D c h q B N x k q')
    (safe : ¬ (raW A V).Faults c h) : (raW A V).Exits c h B x k :=
  Proofs.SSA.RAMovingFrame.project_exit e safe

/-- Continuations need only refine on the ordinary unframed exits of the implementation. -/
theorem nominal_bind {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hd : Supports (↑s : Set A) d) (hh : supp h ⊆ s)
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ¬ (raW A V).Faults c h) (ref : (raW A V).RefNom s c d h)
    (next : ∀ B x k, (raW A V).Exits c h B x k →
      (raW A V).RefNom (s ∪ supp x ∪ supp k) (f x) (g x) k) :
    (raW A V).RefNom s (Tree.bind c f) (Tree.bind d g) h :=
  Proofs.SSA.RAMovingFrame.nominal_bind hc hd hh hf hg safe ref next

/-- One-way refinement of possibly infinite loops. Only unframed back edges must restore I. -/
theorem nominal_dagger {b b' : X → Tree (raSig A V).R (Y ⊕ X)}
    (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑s : Set A) b')
    (I : X → WStore A V → Prop)
    (safe : ∀ x k, I x k → ¬ (raW A V).Faults (b x) k)
    (back : ∀ x k B z l, I x k → (raW A V).Exits (b x) k B (.inr z) l → I z l)
    (body : ∀ x k, I x k → (raW A V).RefNom (s ∪ supp x ∪ supp k) (b x) (b' x) k)
    {x : X} (hi : I x h) :
    (raW A V).RefNom (s ∪ supp x ∪ supp h) (Tree.dagger b x) (Tree.dagger b' x) h :=
  Proofs.SSA.RAMovingFrame.nominal_dagger hb hb' I safe back body hi

/-- The ordinary RA machine has no blocking actions, so refinement preserves total triples. -/
theorem refines_total {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (ref : (raW A V).Refines c d P) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P Q :=
  Proofs.SSA.RAMovingFrame.refines_total ref tr

section Fixed

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {c c' : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sc' sQ sQI : Finset 𝔸}

/-- One-way fixed-frame loop rule under a triple for the specification body. -/
theorem refines_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) (x : X) :
    M.Refines (Tree.dagger c x) (Tree.dagger c' x) {h | (x, h) ∈ I} :=
  Proofs.SSA.RAMovingFrame.refines_dagger hE hI hcs hcs' hQ hQI hc hcc x

end Fixed

end Exact

/-! ## Changing timelines and views -/

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {H K : Hist A V} {w u w' : Store A V}

/-- Reflexivity for any choice of locations where views may move. -/
theorem tracks_refl (loose : A → Prop) (w : Store A V) : Tracks (unshifted loose) w w :=
  Proofs.SSA.RAMovingFrame.tracks_refl loose w

/-- Composing embeddings preserves the vacant-successor and hidden-name conditions. -/
theorem tracks_trans {D : Clock A} (h : Tracks C w u) (k : Tracks D u w') : Tracks (compose C D) w w' :=
  Proofs.SSA.RAMovingFrame.tracks_trans h k

/-- Current-heap observations are closed under forward views and message deletion. -/
theorem tracks_sc (e : Tracks C w u) (wf : WF w) {σ : A → Option V}
    (sc : SC u τ σ) : SC w τ σ :=
  Proofs.SSA.RAMovingFrame.tracks_sc e wf sc

/-- Matching read, including the propagated message view. -/
theorem read_out (e : Tracks C w u) {v : V} (o : Out τ x (readF x) w v w') :
    ∃ u', Out τ x (readF x) u v u' ∧ Tracks C w' u' :=
  Proofs.SSA.RAMovingFrame.read_out e o

/-- Any legal write, including writes into holes, has an embedded free timestamp. -/
theorem write_out (e : Tracks C w u) {v : V} {b : Unit}
    (o : Out τ x (writeF x v) w b w') :
    ∃ u', Out τ x (writeF x v) u b u' ∧ Tracks C w' u' :=
  Proofs.SSA.RAMovingFrame.write_out e o

/-- The successor condition matters only on the successful branch of CAS. -/
theorem cas_out (e : Tracks C w u) {v v' : V} {b : Bool}
    (o : Out τ x (casF x v v') w b w') :
    ∃ u', Out τ x (casF x v v') u b u' ∧ Tracks C w' u' :=
  Proofs.SSA.RAMovingFrame.cas_out e o

/-- Expand one write into two legal writes. The omitted slot is protected by the
short log's message at n + 1. Every older view, including those in messages, fits. -/
theorem expand_write {v b : V} (wf : WF w) (cur : AtLast w τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (step : Out τ x (writeF x v) w () w') :
    ∃ n u₁ u₂, Out τ x (writeF x b) w () u₁ ∧ Out τ x (writeF x v) u₁ () u₂ ∧
      Tracks (gap x n) w' u₂ ∧ ∀ H, w.val x = some (.hist H) → ∀ t, H.msg t ≠ none → t ≤ n :=
  Proofs.SSA.RAMovingFrame.expand_write wf cur.appends names step

/-- No bound name fresh for the implementation can be hidden in an extra message. -/
theorem tracks_support (e : Tracks C w u) : supp (𝔸 := A) u ⊆ supp w :=
  Proofs.SSA.RAMovingFrame.tracks_support e

/-- Enabledness depends only on cell kinds in the well-formed machine. -/
theorem tracks_enabled {w u : WStore A V} (e : Tracks C w.val u.val) (a : (raSig A V).Act) :
    (raW A V).step a w ≠ none ↔ (raW A V).step a u ≠ none :=
  Proofs.SSA.RAMovingFrame.tracks_enabled e a

/-- A visible frame still joins and the whole stores track each other. -/
theorem tracks_join {h k g l : WStore A V} (e : Tracks C h.val k.val)
    (vis : Visible C g.val) (j : Join h g l) :
    ∃ m, Join k g m ∧ Tracks C l.val m.val :=
  Proofs.SSA.RAMovingFrame.tracks_join e vis j

/-! ## Whole-tree simulation -/

variable {X : Type} [Nominal A X] {c d : Tree (raSig A V).R X}
  {h k l : WStore A V} {B D N : Finset A}

/-- Replay all seven ordinary RA actions with identical replies and private names. -/
theorem tracks_step (e : Tracks C h.val k.val) (st : (raW A V).Step c h B d l) :
    ∃ m, (raW A V).Step c k B d m ∧ Tracks C l.val m.val :=
  Proofs.SSA.RAMovingFrame.tracks_step e st

/-- All finite prefixes have matching reached trees. -/
theorem tracks_reaches (e : Tracks C h.val k.val) (run : (raW A V).Reaches c h d l) :
    ∃ m, (raW A V).Reaches c k d m ∧ Tracks C l.val m.val :=
  Proofs.SSA.RAMovingFrame.tracks_reaches e run

/-- Transport the concrete representative, including its returned value. -/
theorem tracks_exits {z : X} (e : Tracks C h.val k.val) (run : (raW A V).Exits c h B z l) :
    ∃ m, (raW A V).Exits c k B z m ∧ Tracks C l.val m.val :=
  Proofs.SSA.RAMovingFrame.tracks_exits e run

/-- A fault reachable from the implementation is reachable from the specification. -/
theorem tracks_faults (e : Tracks C h.val k.val) (f : (raW A V).Faults c h) :
    (raW A V).Faults c k :=
  Proofs.SSA.RAMovingFrame.tracks_faults e f

/-- The replay has no stuttering steps, so even infinite executions transfer. -/
theorem tracks_diverges (e : Tracks C h.val k.val) (dv : (raW A V).Diverges c h) :
    (raW A V).Diverges c k :=
  Proofs.SSA.RAMovingFrame.tracks_diverges e dv

variable {E : Env A (WStore A V)} {q q' : E.Q}

/-- Replay a prefix beside the very same changing environment, with both sets of private names. -/
theorem tracks_runs (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (run : (raW A V).ARuns E D c h q B N d l q') :
    ∃ m, (raW A V).ARuns E D c k q B N d m q' ∧ Tracks C l.val m.val ∧
      ¬ (raW A V).Faults d l :=
  Proofs.SSA.RAMovingFrame.tracks_runs vis e safe run

/-- Replay the full exit representative beside a visible environment. -/
theorem tracks_along_exit {z : X} (vis : ∀ q, Visible C (E.frame q).val)
    (e : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h)
    (run : (raW A V).AExits E D c h q B N z l q') :
    ∃ m, (raW A V).AExits E D c k q B N z m q' ∧ Tracks C l.val m.val :=
  Proofs.SSA.RAMovingFrame.tracks_along_exit vis e safe run

/-- Every covered environment state remains reachable. -/
theorem tracks_covers (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (run : (raW A V).ACovers E D c h q q') :
    (raW A V).ACovers E D c k q q' :=
  Proofs.SSA.RAMovingFrame.tracks_covers vis e safe run

/-- Divergence at a particular environment state is preserved. -/
theorem tracks_divAt (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (dv : (raW A V).ADivAt E D c h q q') :
    (raW A V).ADivAt E D c k q q' :=
  Proofs.SSA.RAMovingFrame.tracks_divAt vis e safe dv

/-- Runs with infinitely many marked environment moves are preserved. -/
theorem tracks_infs (vis : ∀ q, Visible C (E.frame q).val) (e : Tracks C h.val k.val)
    (safe : ¬ (raW A V).Faults c h) (inf : (raW A V).AInfs E D c h q) :
    (raW A V).AInfs E D c k q :=
  Proofs.SSA.RAMovingFrame.tracks_infs vis e safe inf

/-! ## Eliminating an overwritten write -/

variable {v b : V}

/-- Store simulation gives representative-level program refinement. -/
theorem tracks_replay {C : Clock A} (e : Tracks C h.val k.val) : Replay c h c k :=
  Proofs.SSA.RAMovingFrame.tracks_replay e

/-- Even when each run needs a different embedding, replays compose. -/
theorem replay_trans {f : Tree (raSig A V).R X} (r : Replay c h d k) (s : Replay d k f l) :
    Replay c h f l :=
  Proofs.SSA.RAMovingFrame.replay_trans r s

/-- The writer may insert a deleted write just before its retained message.
Frames referring only to the original history are visible to this clock. -/
theorem expand_step (hc : Tree.FinSupp A c) (cur : AtLast h.val τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    B = ∅ ∧ d = c ∧ ∃ n k₁ k₂,
      (raW A V).Step (storeThen τ x b (storeThen τ x v c)) h ∅ (storeThen τ x v c) k₁ ∧
      (raW A V).Step (storeThen τ x v c) k₁ ∅ c k₂ ∧ Tracks (gap x n) k.val k₂.val ∧
      ∀ g, SeesOld x h.val g → Visible (gap x n) g :=
  Proofs.SSA.RAMovingFrame.expand_step hc cur.appends names st

/-- Eliminate an overwritten write before any supported continuation, including a loop. -/
theorem eliminate_write (hc : Tree.FinSupp A c) (cur : AtLast h.val τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    Replay (storeThen τ x v c) h (storeThen τ x b (storeThen τ x v c)) h :=
  Proofs.SSA.RAMovingFrame.eliminate_write hc cur.appends names

omit [Infinite A] in
/-- Distinct keys suffice for a well-formed current singleton with arbitrary nominal payload. -/
theorem atLast_nonempty (τ x : A) (ne : τ ≠ x) (v : V) :
    ∃ h : WStore A V, AtLast h.val τ x :=
  Proofs.SSA.RAMovingFrame.atLast_nonempty τ x ne v

/-- Exact-store refinement fails even on a current history. A one-write run
advances the view by one, whereas every two-write exit advances it by at least two. -/
theorem eliminate_not_exact (cur : AtLast h.val τ x) (b v : V) :
    ¬ (raW A V).RefAt (storeThen τ x v (Tree.ret ()))
      (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h :=
  Proofs.SSA.RAMovingFrame.eliminate_not_exact cur b v

variable {P : Set (WStore A V)} {Q R : Set (X × WStore A V)} {s t : Finset A}

/-- Transport a separation triple from replays on owned parts. The postcondition
may abstract the log. No visibility restriction on the external fixed frame. -/
theorem replay_triple (r : ∀ h ∈ P, Replay c h d h)
    (hq : Supports (↑s : Set A) Q) (hr : Supports (↑t : Set A) R)
    (post : ∀ C z l m, Tracks C l.val m.val → (z, m) ∈ Q → (z, l) ∈ R)
    (spec : (raW A V).Triple d P Q) : (raW A V).Triple c P R :=
  Proofs.SSA.RAMovingFrame.replay_triple r hq hr post spec

/-- Local replay also transports total correctness, including non-divergence. -/
theorem replay_total (r : ∀ h ∈ P, Replay c h d h)
    (hq : Supports (↑s : Set A) Q) (hr : Supports (↑t : Set A) R)
    (post : ∀ C z l m, Tracks C l.val m.val → (z, m) ∈ Q → (z, l) ∈ R)
    (spec : (raW A V).TripleTotal d P Q) : (raW A V).TripleTotal c P R :=
  Proofs.SSA.RAMovingFrame.replay_total r hq hr post spec

/-! ## Overwrites in changing frames and guarded loops -/

/-- Stop rewriting after one deleted write. -/
theorem overwrite_once (hc : Tree.FinSupp A c) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    Overwrites τ x (storeThen τ x v c) (storeThen τ x b (storeThen τ x v c)) :=
  Proofs.SSA.RAMovingFrame.overwrite_once hc names

/-- The cut of the next iteration is above the previous one. -/
theorem last_step (cur : AtLast h.val τ x) (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    AtLast k.val τ x ∧ ∀ g, SeesOld x h.val g → SeesOld x k.val g :=
  Proofs.SSA.RAMovingFrame.last_step cur st

/-- One implementation write can always be expanded even after earlier
iterations have changed the two stores. -/
theorem expand_related {C : Clock A} (e : Tracks C h.val k.val) (hd : Tree.FinSupp A d)
    (cur : AtLast h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (out : Out τ x (writeF x v) h.val () l.val) :
    ∃ F m m', (raW A V).Step (storeThen τ x b (storeThen τ x v d)) k ∅ (storeThen τ x v d) m ∧
      (raW A V).Step (storeThen τ x v d) m ∅ d m' ∧ Tracks F l.val m'.val ∧
      ∀ g, SeesOld x h.val g → Visible C g → Visible F g :=
  Proofs.SSA.RAMovingFrame.expand_related e hd cur.appends names out

/-- Arbitrary supported code can follow a finite or infinite rewrite. -/
theorem overwrites_bind {Y : Type} [Nominal A Y] {f : X → Tree (raSig A V).R Y}
    {s : Finset A} (hf : FunSupports (↑s : Set A) f) (p : Overwrites τ x c d) :
    Overwrites τ x (Tree.bind c f) (Tree.bind d f) :=
  Proofs.SSA.RAMovingFrame.overwrites_bind hf p

/-- Per-run clocks compose in the very same changing environment. -/
theorem along_trans {E : Env A (WStore A V)} {f : Tree (raSig A V).R X}
    (r : AlongReplay E c h d k) (t : AlongReplay E d k f l) : AlongReplay E c h f l :=
  Proofs.SSA.RAMovingFrame.along_trans r t

/-- Any finite or infinite sequence of overwrite eliminations, followed by
an arbitrary common subtree, preserves concrete RA observations up to logs. -/
theorem overwrites_replay (p : Overwrites τ x c d) (cur : AtLast h.val τ x) :
    Replay c h d h :=
  Proofs.SSA.RAMovingFrame.overwrites_replay p cur.appends

/-- Finite or infinite overwrite elimination in any moving environment that
refers only to original timestamps. No equivariance of the environment. -/
theorem overwrites_along (p : Overwrites τ x c d) (cur : AtLast h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ q, SeesOld x h.val (E.frame q).val) :
    AlongReplay E c h d h :=
  Proofs.SSA.RAMovingFrame.overwrites_along p cur.appends safe old

omit [Infinite A] in
/-- Initial compatibility implies the frame only refers to old messages of x.
This criterion also applies pointwise to a changing environment. -/
theorem join_seesOld (cur : AtLast h.val τ x) (j : Join h k l) : SeesOld x h.val k.val :=
  Proofs.SSA.RAMovingFrame.join_seesOld cur j

variable {Y : Type} [Nominal A Y] {f g : X → V} {next : X → Y ⊕ X}

/-- Unroll the actual least-fixed-point loops into the coinductive rewrite. -/
theorem overwrite_dagger (hs : FunSupports (↑s : Set A) (overwriteRound τ x g f next))
    (names : ∀ z, supp (𝔸 := A) (g z) ⊆ insert x (supp (f z))) (z : X) :
    Overwrites τ x (Tree.dagger (writeRound τ x f next) z)
      (Tree.dagger (overwriteRound τ x g f next) z) :=
  Proofs.SSA.RAMovingFrame.overwrite_dagger hs names z

omit [Nominal A X] in
/-- The optimized loop cannot fault on its part. -/
theorem write_loop_safe (cur : AtLast h.val τ x) (z : X) :
    ¬ (raW A V).Faults (Tree.dagger (writeRound τ x f next) z) h :=
  Proofs.SSA.RAMovingFrame.write_loop_safe cur z

/-- Rounds that always return a back edge really have an infinite execution. -/
theorem write_loop_diverges (hs : FunSupports (↑s : Set A) (writeRound τ x f next))
    (back : ∀ i, ∃ j, next i = .inr j) (cur : AtLast h.val τ x) (z : X) :
    (raW A V).Diverges (Tree.dagger (writeRound τ x f next) z) h :=
  Proofs.SSA.RAMovingFrame.write_loop_diverges hs back cur z

/-- Concrete constant-payload loops. Both have infinite executions and the
implementation also replays beside every environment fitting the initial part. -/
theorem spin_pair (cur : AtLast h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    let next := fun _ : Unit => (Sum.inr () : Unit ⊕ Unit)
    let c := Tree.dagger (writeRound τ x (fun _ => v) next) ()
    let d := Tree.dagger (overwriteRound τ x (fun _ => b) (fun _ => v) next) ()
    (raW A V).Diverges c h ∧ (raW A V).Diverges d h ∧
      ∀ E, (∀ q, E.Fits h q) → AlongReplay E c h d h :=
  Proofs.SSA.RAMovingFrame.spin_pair cur names

/-- Overwrite elimination in every round of the loop, including infinite runs. -/
theorem overwrite_loop_along (hs : FunSupports (↑s : Set A) (overwriteRound τ x g f next))
    (names : ∀ z, supp (𝔸 := A) (g z) ⊆ insert x (supp (f z)))
    (cur : AtLast h.val τ x) (old : ∀ q, SeesOld x h.val (E.frame q).val) (z : X) :
    AlongReplay E (Tree.dagger (writeRound τ x f next) z) h
      (Tree.dagger (overwriteRound τ x g f next) z) h :=
  overwrites_along (overwrite_dagger hs names z) cur (write_loop_safe cur z) old

/-! ## Refinement of nominal outcomes up to views and history embeddings -/

variable {shift : Bool} {z : X} {o p q : Res A (X × WStore A V)}

/-- Simultaneous permutation of keys, values and views transports the log comparison. -/
theorem tracks_rename (π : FinPerm A) (e : Tracks C w u) :
    Tracks (rename π C) (π • w) (π • u) :=
  Proofs.SSA.RAMovingFrame.tracks_rename π e

/-- Both log orders are reflexive on stores. -/
theorem logs_refl (shift : Bool) (h : WStore A V) : Logs shift h h :=
  Proofs.SSA.RAMovingFrame.logs_refl shift h

/-- View-only comparison and comparison allowing shifts both preserve the observed heap. -/
theorem logs_sc (a : Logs shift h k) {σ : A → Option V} (sc : SC k.val τ σ) :
    SC h.val τ σ :=
  let ⟨_, _, e⟩ := a
  tracks_sc e h.wf sc

/-- History embeddings compose also with shifts disabled. -/
theorem logs_trans (a : Logs shift h k) (b : Logs shift k l) : Logs shift h l :=
  Proofs.SSA.RAMovingFrame.logs_trans a b

/-- Log comparison is equivariant. -/
theorem logs_smul (π : FinPerm A) (a : Logs shift h k) : Logs shift (π • h) (π • k) :=
  Proofs.SSA.RAMovingFrame.logs_smul π a

/-- Use any requested representative of the implementation outcome. -/
theorem logOrder_rep (m : LogOrder shift (Res.mk B (z, h)) p) :
    ∃ k, p = Res.mk B (z, k) ∧ Logs shift h k :=
  Proofs.SSA.RAMovingFrame.logOrder_rep m

/-- Every nominal outcome is related to itself. -/
theorem logOrder_refl (shift : Bool) (o : Res A (X × WStore A V)) : LogOrder shift o o :=
  Proofs.SSA.RAMovingFrame.logOrder_refl shift o

/-- Changing the middle representative does not affect transitivity. -/
theorem logOrder_trans (a : LogOrder shift o p) (b : LogOrder shift p q) :
    LogOrder shift o q :=
  Proofs.SSA.RAMovingFrame.logOrder_trans a b

/-- The exact fault-top order embeds in both modes of log refinement. -/
theorem refAt_log (shift : Bool) (r : (raW A V).RefAt c d h) : LogRefAt shift c d h :=
  Proofs.SSA.RAMovingFrame.refAt_log shift r

/-- One-way refinement at a state is transitive, including the fault-top case. -/
theorem logRefAt_trans {f : Tree (raSig A V).R X} (a : LogRefAt shift c d h)
    (b : LogRefAt shift d f h) : LogRefAt shift c f h :=
  Proofs.SSA.RAMovingFrame.logRefAt_trans a b

/-- Concrete run replay implies refinement on nominal outcomes. -/
theorem replay_log (r : Replay c h d h) : LogRefAt true c d h :=
  Proofs.SSA.RAMovingFrame.replay_log r

/-- Postcondition closure introduces no new support names. -/
theorem supports_upLogs {Q : Set (X × WStore A V)} {s : Finset A}
    (hq : Supports (↑s : Set A) Q) : Supports (↑s : Set A) (upLogs shift Q) :=
  Proofs.SSA.RAMovingFrame.supports_upLogs hq

/-- Fault-top refinement up to logs is reflexive. -/
theorem logRefAt_refl (shift : Bool) (c : Tree (raSig A V).R X) (h : WStore A V) :
    LogRefAt shift c c h :=
  refAt_log shift (RefAt.refl c h)

/-- Restore the private-name scope after sequencing. -/
theorem logOrder_nu (B : Finset A) {o p : Res A (X × WStore A V)}
    (m : LogOrder shift o p) : LogOrder shift (Res.nu B o) (Res.nu B p) :=
  Proofs.SSA.RAMovingFrame.logOrder_nu B m

/-- A common continuation may use any RA actions, including allocation. -/
theorem logRefAt_bind_left {f : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hf : FunSupports (↑t : Set A) f)
    (r : LogRefAt shift c d h) : LogRefAt shift (Tree.bind c f) (Tree.bind d f) h :=
  Proofs.SSA.RAMovingFrame.logRefAt_bind_left hc hf r

/-- Changing the continuation requires refinement only at exits of the prefix. -/
theorem logRefAt_bind_right {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hg : FunSupports (↑t : Set A) g)
    (next : ∀ B z k, (raW A V).Exits c h B z k → LogRefAt shift (f z) (g z) k) :
    LogRefAt shift (Tree.bind c f) (Tree.bind c g) h :=
  Proofs.SSA.RAMovingFrame.logRefAt_bind_right hc hg next

/-- The exact specification triple gives the implementation triple with the
least postcondition closed under the chosen history comparison. -/
theorem logRefAt_triple (ref : ∀ h ∈ P, LogRefAt shift c d h)
    (hq : Supports (↑s : Set A) Q) (tr : (raW A V).Triple d P Q) :
    (raW A V).Triple c P (upLogs shift Q) :=
  Proofs.SSA.RAMovingFrame.logRefAt_triple ref hq tr

/-- No blocking is possible in raW. Non-divergence transfers under the same closure. -/
theorem logRefAt_total (ref : ∀ h ∈ P, LogRefAt shift c d h)
    (hq : Supports (↑s : Set A) Q) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P (upLogs shift Q) :=
  Proofs.SSA.RAMovingFrame.logRefAt_total ref hq tr

/-- Unrestricted RA bodies, a supported invariant on the implementation,
and fault-top body refinement suffice for one-way loop refinement. -/
theorem logRefAt_dagger {f g : X → Tree (raSig A V).R (Y ⊕ X)}
    {u : Finset A} {I : Set (X × WStore A V)}
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑t : Set A) g)
    (hi : Supports (↑u : Set A) I)
    (back : ∀ z h B a l, (z, h) ∈ I → (raW A V).Exits (f z) h B (.inr a) l → (a, l) ∈ I)
    (body : ∀ z h, (z, h) ∈ I → LogRefAt shift (f z) (g z) h) (init : (z, h) ∈ I) :
    LogRefAt shift (Tree.dagger f z) (Tree.dagger g z) h :=
  Proofs.SSA.RAMovingFrame.logRefAt_dagger hf hg hi back body init

/-! ## Unused reads and downward-pointing views -/

variable {U : View A} {y : A}

/-- Introduce an unused read before any continuation, up to movement of views alone. -/
theorem introduce_read (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H)) :
    LogRefAt false (ignoreRead τ x c) c h :=
  Proofs.SSA.RAMovingFrame.introduce_read key hist

omit [Infinite A] in
/-- A downward-pointing thread view can reread its current message. -/
theorem downward_quiet (down : Downward h.val) (key : h.val.val τ = some (.view U))
    (hist : h.val.val x = some (.hist H)) : QuietRead h.val τ x :=
  Proofs.SSA.RAMovingFrame.downward_quiet down key hist

/-- Eliminate a readable, dominated message in every compatible fixed frame. -/
theorem eliminate_read (q : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    (raW A V).Refines c (ignoreRead τ x c) {h} :=
  Proofs.SSA.RAMovingFrame.eliminate_read q hc

/-- Eliminate the same read beside *arbitrary* changing frames, for the
upstream exact order and all four of its observations. -/
theorem eliminate_read_along (q : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    (raW A V).RefAlong c (ignoreRead τ x c) h :=
  Proofs.SSA.RAMovingFrame.eliminate_read_along q hc

/-- For the standalone discarded read at an enabled key, the local
visibility premise is also necessary, even for the weaker view order. -/
theorem eliminate_read_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H)) :
    LogRefAt false (Tree.ret ()) (ignoreRead τ x (Tree.ret ())) h ↔ QuietRead h.val τ x :=
  Proofs.SSA.RAMovingFrame.eliminate_read_iff key hist

/-- Exactly when a fresh allocation preserves downward-pointing views.
Every prior view at the new key is zero, where the allocator publishes U. -/
theorem downward_alloc_iff (down : Downward h.val) (key : h.val.val τ = some (.view U))
    (fresh : y ∉ supp h.val) (v : V) :
    Downward (h.val.put y (some (.hist (Hist.empty.add 0 (v, U))))) ↔
      ∀ a c M, h.val.val a = some c → c.HasView M → ∀ x, U.ts x ≤ M.ts x :=
  Proofs.SSA.RAMovingFrame.downward_alloc_iff down key fresh v

/-- A successful fresh allocation on the ordinary well-formed machine can
destroy downward closure and invalidate unused-read elimination. -/
theorem allocation_counterexample (τ σ x : A) (ht : τ ≠ x) (hs : σ ≠ x) (ne : σ ≠ τ) (v : V) :
    ∃ (h k : WStore A V) (y : A), Downward h.val ∧ Stamped h.val ∧ (∃ H, h.val.val x = some (.hist H)) ∧
      y ∉ supp h.val ∧ (raW A V).Step (Tree.op (⟨.alloc, (τ, v)⟩ : (raSig A V).Act))
        h {y} (Tree.ret y) k ∧
      ¬ Downward k.val ∧ ¬ LogRefAt false (Tree.ret ()) (ignoreRead σ y (Tree.ret ())) k :=
  Proofs.SSA.RAMovingFrame.allocation_counterexample τ σ x ht hs ne v

/-- Downward closure and self-stamped messages are preserved by all
actions when the allocator respects existing views. -/
theorem downward_step (down : Downward h.val) (stamp : Stamped h.val) (ready : AllocReady c h)
    (st : (raW A V).Step c h B d k) : Downward k.val ∧ Stamped k.val :=
  Proofs.SSA.RAMovingFrame.downward_step down stamp ready st

/-- Without allocation no global dominance premise is needed, even for
an unbounded number of reads, writes, CAS, joins and forks. -/
theorem downward_reaches (down : Downward h.val) (stamp : Stamped h.val)
    (actions : Acts (fun a : (raSig A V).Act => a.kind ≠ .alloc) c)
    (r : (raW A V).Reaches c h d k) : Downward k.val ∧ Stamped k.val :=
  Proofs.SSA.RAMovingFrame.downward_reaches down stamp actions r

/-! ## Composition of visible replay in named environments -/

variable {F : WStore A V → Prop}

/-- Replay at this configuration using one embedding throughout. -/
theorem frame_tracks {q : E.Q} (vis : ∀ q, Visible C (E.frame q).val)
    (rel : Tracks C h.val k.val) (safe : ¬ (raW A V).Faults c h) :
    FrameReplay E D q c h c k :=
  Proofs.SSA.RAMovingFrame.frame_tracks vis rel safe

/-- Visible replay is transitive at a given name bound and state. -/
theorem frame_trans {q : E.Q} {t : Tree (raSig A V).R X} (a : FrameReplay E D q c h d k)
    (b : FrameReplay E D q d k t l) : FrameReplay E D q c h t l :=
  Proofs.SSA.RAMovingFrame.frame_trans a b

/-- Even faulting trees replay themselves. -/
theorem named_refl (c : Tree (raSig A V).R X) (h : WStore A V) : NamedReplay F s c c h :=
  Proofs.SSA.RAMovingFrame.named_refl c h

/-- Two changes under the same frame restriction compose. -/
theorem named_trans {u : Tree (raSig A V).R X} (a : NamedReplay F s c d h)
    (b : NamedReplay F s d u h) : NamedReplay F s c u h :=
  Proofs.SSA.RAMovingFrame.named_trans a b

/-- Each concrete replay specializes to a replay in a named environment. -/
theorem named_of_along (a : ∀ E : Env A (WStore A V), (∀ q, F (E.frame q)) → AlongReplay E c h d h) :
    NamedReplay F s c d h :=
  Proofs.SSA.RAMovingFrame.named_of_along a

/-- Syntactic overwrite elimination supplies the body comparison even when
the unchanged continuation allocates or the writes repeat forever. -/
theorem named_overwrites {τ x : A} (p : Overwrites τ x c d) (cur : AtLast h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ g, F g → SeesOld x h.val g.val) :
    NamedReplay F s c d h :=
  Proofs.SSA.RAMovingFrame.named_overwrites p cur.appends safe old

/-- Elimination preserves concrete private names, so it can be used in
the same rounds as overwrite elimination. -/
theorem named_read (quiet : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    NamedReplay F s c (ignoreRead τ x c) h :=
  Proofs.SSA.RAMovingFrame.named_read quiet hc

/-- Sequence a second rewrite, whose applicability is tested only on
ordinary exits of the implementation prefix. -/
theorem named_bind {f g : X → Tree (raSig A V).R Y}
    (hc : Supports (↑s : Set A) c) (hg : FunSupports (↑s : Set A) g)
    (safe : ¬ (raW A V).Faults c h) (ref : NamedReplay F s c d h)
    (next : ∀ B z l, (raW A V).Exits c h B z l →
      NamedReplay F (s ∪ supp z) (f z) (g z) l ∧ ¬ (raW A V).Faults (g z) l) :
    NamedReplay F s (Tree.bind c f) (Tree.bind d g) h :=
  Proofs.SSA.RAMovingFrame.named_bind hc hg safe ref next

/-- Lift visible, name-preserving replay to arbitrary RA loops. The
implementation alone must restore the invariant on ordinary back edges. -/
theorem named_dagger {I : X → WStore A V → Prop} {x : X}
    {b b' : X → Tree (raSig A V).R (Y ⊕ X)}
    (hb : FunSupports (↑s : Set A) b) (hb' : FunSupports (↑s : Set A) b')
    (safe : ∀ x h, I x h → ¬ (raW A V).Faults (b x) h)
    (safe' : ∀ x h, I x h → ¬ (raW A V).Faults (b' x) h)
    (back : ∀ x h B z l, I x h → (raW A V).Exits (b x) h B (.inr z) l → I z l)
    (body : ∀ x h, I x h → NamedReplay F (s ∪ supp x) (b x) (b' x) h) (init : I x h) :
    NamedReplay F (s ∪ supp x) (Tree.dagger b x) (Tree.dagger b' x) h :=
  Proofs.SSA.RAMovingFrame.named_dagger hb hb' safe safe' back body init

/-- Different rounds may optimize different locations. Each can end in
arbitrary code, including allocation. No comparison of runs is a premise. -/
theorem named_overwrite_rounds {I : X → WStore A V → Prop}
    {f g : X → Tree (raSig A V).R (Y ⊕ X)}
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ∀ z h, I z h → ¬ (raW A V).Faults (f z) h)
    (safe' : ∀ z h, I z h → ¬ (raW A V).Faults (g z) h)
    (back : ∀ z h B a l, I z h → (raW A V).Exits (f z) h B (.inr a) l → I a l)
    (change : ∀ z h, I z h → f z = g z ∨ ∃ τ x, Overwrites τ x (f z) (g z) ∧
      AtLast h.val τ x ∧ ∀ k, F k → SeesOld x h.val k.val) (init : I z h) :
    NamedReplay F (s ∪ supp z) (Tree.dagger f z) (Tree.dagger g z) h :=
  Proofs.SSA.RAMovingFrame.named_overwrite_rounds hf hg safe safe' back
    (fun z h i => (change z h i).imp_right fun ⟨τ, x, p, a, v⟩ => ⟨τ, x, p, a.appends, v⟩) init

/-- Both loops read after each retained write and have actual infinite
executions. All frames fitting the initial part are permitted to move. -/
theorem readback_spin (cur : AtLast h.val τ x) (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    let f := fun _ : Unit => storeThen τ x v (ignoreRead τ x (Tree.ret (Sum.inr () : Unit ⊕ Unit)))
    let g := fun z => storeThen τ x b (f z)
    (raW A V).Diverges (Tree.dagger f ()) h ∧ (raW A V).Diverges (Tree.dagger g ()) h ∧
      ∃ s, NamedReplay (fun a => ∃ w, Join h a w) s (Tree.dagger f ()) (Tree.dagger g ()) h :=
  Proofs.SSA.RAMovingFrame.readback_spin cur names

/-- A named comparison implies ordinary nominal log refinement in each
permitted fixed frame. Only the implementation needs safety and support. -/
theorem named_fixed {g w : WStore A V}
    (hc : Tree.FinSupp A c) (safe : ¬ (raW A V).Faults c h) (ref : NamedReplay F s c d h)
    (ok : F g) (j : Join h g w) : LogRefAt true c d w :=
  Proofs.SSA.RAMovingFrame.named_fixed hc safe ref ok j

/-- If empty frames are admitted, comparison of the owned parts suffices
for a separation triple over all compatible fixed frames. -/
theorem named_triple (ok : F emp) (hc : Tree.FinSupp A c)
    (safe : ∀ h ∈ P, ¬ (raW A V).Faults c h) (ref : ∀ h ∈ P, NamedReplay F s c d h)
    (hq : Supports (↑t : Set A) Q) (tr : (raW A V).Triple d P Q) :
    (raW A V).Triple c P (upLogs true Q) :=
  logRefAt_triple (fun h p => named_fixed hc (safe h p) (ref h p) ok (join_emp h)) hq tr

/-- Total triples transfer with the same hypotheses and postcondition closure. -/
theorem named_total (ok : F emp) (hc : Tree.FinSupp A c)
    (safe : ∀ h ∈ P, ¬ (raW A V).Faults c h) (ref : ∀ h ∈ P, NamedReplay F s c d h)
    (hq : Supports (↑t : Set A) Q) (tr : (raW A V).TripleTotal d P Q) :
    (raW A V).TripleTotal c P (upLogs true Q) :=
  logRefAt_total (fun h p => named_fixed hc (safe h p) (ref h p) ok (join_emp h)) hq tr

/-! ## Parallel executions on separately owned parts -/

/-- Interleave the same local thread with either program. Only the initial
whole store needs log refinement. Each thread is safe on its own part. -/
theorem logRefAt_inter {t : Tree (raSig A V).R Y} {w : WStore A V}
    (ref : LogRefAt shift c d w) (left : ¬ (raW A V).Faults c h)
    (right : ¬ (raW A V).Faults d h) (other : ¬ (raW A V).Faults t k)
    (j : Join h k w) (kn : Known D c t w) (kn' : Known D d t w) :
    LogRefAt shift (raWSched.inter c t) (raWSched.inter d t) w :=
  Proofs.SSA.RAMovingFrame.logRefAt_inter ref left right other j kn kn'

/-- Match both results in the original two-thread pool up to the chosen
log order, and preserve may-divergence. There is no fault-top alternative. -/
theorem logRefAt_pool {t : Tree (raSig A V).R Y} {w : WStore A V}
    (ref : LogRefAt shift c d w) (left : ¬ (raW A V).Faults c h)
    (right : ¬ (raW A V).Faults d h) (other : ¬ (raW A V).Faults t k)
    (j : Join h k w) (kn : Known D c t w) (kn' : Known D d t w) :
    (∀ o, (raW A V).PExitsTo D c t w o → ∃ p, (raW A V).PExitsTo D d t w p ∧ LogOrder shift o p) ∧
      ((raW A V).PDiv D c t w → (raW A V).PDiv D d t w) :=
  Proofs.SSA.RAMovingFrame.logRefAt_pool ref left right other j kn kn'

/-- A moving comparison suffices if the initial partner is an allowed frame.
The partner may later take any steps of its own safe RA program. -/
theorem named_pool {t : Tree (raSig A V).R Y} {w : WStore A V}
    (ref : NamedReplay F s c d h) (left : ¬ (raW A V).Faults c h)
    (right : ¬ (raW A V).Faults d h) (other : ¬ (raW A V).Faults t k)
    (ok : F k) (j : Join h k w) (kn : Known D c t w) (kn' : Known D d t w) :
    (∀ o, (raW A V).PExitsTo D c t w o → ∃ p, (raW A V).PExitsTo D d t w p ∧ LogOrder true o p) ∧
      ((raW A V).PDiv D c t w → (raW A V).PDiv D d t w) :=
  logRefAt_pool (named_fixed ⟨D, kn.s₁⟩ left ref ok j) left right other j kn kn'

/-! ## Why unrestricted moving frames do not admit composition -/

/-- A temporary fork and join can be postponed until after every finite
environment prefix. Its private name disappears in the nominal outcome. -/
theorem temporary_along (key : h.val.val τ = some (.view U)) (z : X) :
    (raW A V).RefAlong (Tree.ret z) (temporary τ (Tree.ret z)) h :=
  Proofs.SSA.RAMovingFrame.temporary_along key z

/-- Unrestricted environments can detect an otherwise forgotten name.
This example works even if the initial bound must contain any given
finite set, including the supports of the code and store. -/
theorem enumeration_witness :
    ∃ h : WStore ℕ Unit, h.val.val 0 = some (.view View.zero) ∧ h.val.val 1 = some (.view View.zero) ∧
      ∀ s : Finset ℕ, ∃ (D : Finset ℕ) (E : Env ℕ (WStore ℕ Unit)) (q : E.Q),
        s ⊆ D ∧ E.Fits h q ∧
        (raW ℕ Unit).AInfs E D (joinThen 0 1 (Tree.ret ())) h q ∧
        ¬ (raW ℕ Unit).AInfs E D (temporary 0 (joinThen 0 1 (Tree.ret ()))) h q :=
  Proofs.SSA.RAMovingFrame.enumeration_witness

/-- Even supported, safe bodies that preserve the same back-edge
invariant and refine in every moving frame need not do so after iteration. -/
theorem unrestricted_loop_counterexample :
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (∀ a, FunSupports (↑s : Set ℕ) (releaseBody a)) ∧
      (∀ a i, ¬ (raW ℕ Unit).Faults (releaseBody a i) h) ∧
      (∀ a i B z k, (raW ℕ Unit).Exits (releaseBody a i) h B (.inr z) k → k = h) ∧
      (∀ i, (raW ℕ Unit).RefAlong (releaseBody false i) (releaseBody true i) h) ∧
      ¬ (raW ℕ Unit).RefAlong (Tree.dagger (releaseBody false) false)
        (Tree.dagger (releaseBody true) false) h :=
  Proofs.SSA.RAMovingFrame.unrestricted_loop_counterexample

/-- Even a common continuation can distinguish a name forgotten in
a prefix's nominal outcome when the environment is unrestricted. -/
theorem unrestricted_bind_counterexample :
    let c := (Tree.ret () : Tree (raSig ℕ Unit).R Unit)
    let d := temporary 0 c
    let f := fun _ : Unit => joinThen 0 1 c
    ∃ h : WStore ℕ Unit, (raW ℕ Unit).RefAlong c d h ∧
      ¬ (raW ℕ Unit).RefAlong (Tree.bind c f) (Tree.bind d f) h :=
  Proofs.SSA.RAMovingFrame.unrestricted_bind_counterexample

/-- The very same loops refine in Krishnaswami's named moving-frame order. -/
theorem release_separates_orders :
    let c := Tree.dagger (releaseBody false) false
    let d := Tree.dagger (releaseBody true) false
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (raW ℕ Unit).RefNom s c d h ∧ ¬ (raW ℕ Unit).RefAlong c d h :=
  Proofs.SSA.RAMovingFrame.release_separates_orders

/-! ## Write elimination when all legal writes append -/

/-- Expand one write into two legal writes. The omitted slot is protected by the
short log's message at n + 1. Every older view, including those in messages, fits. -/
theorem expand_write_appends {v b : V} (wf : WF w) (cur : Appends w τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (step : Out τ x (writeF x v) w () w') :
    ∃ n u₁ u₂, Out τ x (writeF x b) w () u₁ ∧ Out τ x (writeF x v) u₁ () u₂ ∧
      Tracks (gap x n) w' u₂ ∧ ∀ H, w.val x = some (.hist H) → ∀ t, H.msg t ≠ none → t ≤ n :=
  Proofs.SSA.RAMovingFrame.expand_write wf cur names step

/-- Eliminate an overwritten write before any supported continuation, including a loop. -/
theorem eliminate_write_appends (hc : Tree.FinSupp A c) (cur : Appends h.val τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    Replay (storeThen τ x v c) h (storeThen τ x b (storeThen τ x v c)) h :=
  Proofs.SSA.RAMovingFrame.eliminate_write hc cur names

/-- Any finite or infinite sequence of overwrite eliminations, followed by
an arbitrary common subtree, preserves concrete RA observations up to logs. -/
theorem overwrites_replay_appends (p : Overwrites τ x c d) (cur : Appends h.val τ x) :
    Replay c h d h :=
  Proofs.SSA.RAMovingFrame.overwrites_replay p cur

/-- Finite or infinite overwrite elimination in any moving environment that
refers only to original timestamps. No equivariance of the environment. -/
theorem overwrites_along_appends (p : Overwrites τ x c d) (cur : Appends h.val τ x)
    (safe : ¬ (raW A V).Faults c h) (old : ∀ q, SeesOld x h.val (E.frame q).val) :
    AlongReplay E c h d h :=
  Proofs.SSA.RAMovingFrame.overwrites_along p cur safe old

/-- Different rounds may optimize different locations. Each can end in
arbitrary code, including allocation. No comparison of runs is a premise. -/
theorem named_append_rounds {I : X → WStore A V → Prop}
    {f g : X → Tree (raSig A V).R (Y ⊕ X)}
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g)
    (safe : ∀ z h, I z h → ¬ (raW A V).Faults (f z) h)
    (safe' : ∀ z h, I z h → ¬ (raW A V).Faults (g z) h)
    (back : ∀ z h B a l, I z h → (raW A V).Exits (f z) h B (.inr a) l → I a l)
    (change : ∀ z h, I z h → f z = g z ∨ ∃ τ x, Overwrites τ x (f z) (g z) ∧
      Appends h.val τ x ∧ ∀ k, F k → SeesOld x h.val k.val) (init : I z h) :
    NamedReplay F (s ∪ supp z) (Tree.dagger f z) (Tree.dagger g z) h :=
  Proofs.SSA.RAMovingFrame.named_overwrite_rounds hf hg safe safe' back change init

/-- An appending write makes the writer current and preserves old frame references. -/
theorem appends_step (cur : Appends h.val τ x) (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    AtLast k.val τ x ∧ ∀ g, SeesOld x h.val g → SeesOld x k.val g :=
  Proofs.SSA.RAMovingFrame.appends_step cur st

/-- No payload assumption is needed for necessity. Even an embedding
chosen after the run cannot hide an interior writable hole. -/
theorem eliminate_write_requires_appends (key : h.val.val τ = some (.view U))
    (hist : h.val.val x = some (.hist H))
    (ref : LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h) :
    Appends h.val τ x :=
  Proofs.SSA.RAMovingFrame.eliminate_write_requires_appends key hist ref

/-- On enabled keys and under the payload support condition, the
absence of interior writable holes exactly characterizes the rewrite. -/
theorem eliminate_write_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h ↔
      Appends h.val τ x :=
  Proofs.SSA.RAMovingFrame.eliminate_write_iff key hist names

/-- A writer at zero with just two messages, at zero and n. It is stale
in all cases. Even identical payloads permit deletion exactly when n = 1. -/
theorem stale_overwrite_example (τ x : A) (ne : τ ≠ x) (v : V) (n : ℕ) (pos : 0 < n) :
    ∃ (h : WStore A V) (H : Hist A V),
      h.val.val τ = some (.view View.zero) ∧ h.val.val x = some (.hist H) ∧ H.Last n ∧
      Downward h.val ∧ Stamped h.val ∧ ¬ AtLast h.val τ x ∧
      (LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x v (storeThen τ x v (Tree.ret ()))) h ↔
        n = 1) :=
  Proofs.SSA.RAMovingFrame.stale_overwrite_example τ x ne v n pos

end Silmaril.SSA.RAMovingFrame
