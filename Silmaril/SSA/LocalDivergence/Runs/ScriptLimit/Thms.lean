module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reply
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Reading
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Landing
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Preimage
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Limit
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Equation
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Renewal
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Idle

/-!
# Feedback from scripts of projected rounds

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {w : Query v Z}

/-- The original body square provides one coherent target play of
the entire test, including any part of the test beyond the cut. -/
theorem Query.reply (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (offer : w.offered c τ) : Nonempty (Reply w d τ) :=
  Proofs.reply w sq e offer

variable {a : Reply w d τ} {s : World E} {i : ℕ} {side : Peers E}
  {z : Z} {p : Owned A} {o : Option (thr A).Fml}

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- The reassembled pool contains the new loop head at the original ID. -/
theorem Reply.landing_head {σ} (h : a.landing i side z p o σ) :
    σ.pool.val v.root = some (Tree.dagger d z, p) :=
  Proofs.landing_head h

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Fixing the post-collection core, the projected result, its token and
the side pool determines the entire landing, including the shared table. -/
theorem Reply.landing_unique {σ σ'} (h : a.landing i side z p o σ) (h' : a.landing i side z p o σ') :
    σ = σ' :=
  Proofs.landing_unique h h'

/-- A backed prefix and an open return yield a reachable whole pool.
A test suffix beyond the cut need not be backed. -/
theorem Cut.land (k : Cut a) (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (rep : v.represents s) :
    ∃ t, (sys (model A).Mt (thr A).sem E).Reach s t ∧
      (k.marked → ThroughMark (sys (model A).Mt (thr A).sem E) s t) ∧
      t.1 ⊆ (a.cores (k.pos+1)).1 ∧ t.2.2 = k.peers.2.2 ∧ Fits (thr A).sem t.2.1 (E.part t.2.2) ∧
      a.landing k.pos k.peers k.image k.part k.token t.2.1 :=
  Proofs.land e hd rep k

/-- A raw projected feedback line in any offered script identifies
the root and has an invariant preimage at the returned part. -/
theorem Query.preimage (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (offer : w.offered c τ) (hi : w.word.active i)
    {t : A} (label : (w.word.line i).label = .cont t (.inr z) p o) :
    t = v.root ∧ ∃ x, τ x = z ∧ (x, p) ∈ J :=
  Proofs.preimage sq e offer hi label

/-- After a renaming in any reply, a source preimage still exists.
Its private names can avoid an arbitrary finite set chosen at the
cut. This says nothing about future contacts with those names. -/
theorem Cut.fresh_input (k : Cut a) (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (offer : w.offered c τ) (avoid : Finset A) :
    ∃ x, τ x = k.image ∧ (x, k.part) ∈ J ∧
      Disjoint (supp x \ (sc ∪ supp k.image ∪ supp k.part)) avoid :=
  Proofs.fresh_input sq e offer k avoid

/-- An endless backed reply with recurrent outside marks suffices
even if the root never returns. -/
theorem Reply.infs (a : Reply w d τ) (e : Entry sc J d τ v) (hd : FunSupports (↑sc : Set A) d)
    (rep : v.represents s) {q : ℕ → Peers E} (r : Reading w (fun _ => True) q) (marks : w.word.marked) :
    (sys (model A).Mt (thr A).sem E).Inf s :=
  Proofs.read_forever a e hd rep r marks

variable {due : ℕ → Prop} {P : ℕ → Site E X → Prop}

/-- T5 with explicitly chosen compatible batch plays. There is no
condition on the number or lifetime of surviving children. -/
theorem assemble (hd : FunSupports (↑sc : Set A) d)
    (often : ∀ i, ∃ j ≥ i, due j)
    (pick : ∀ i v, P i v → Entry sc J d τ v → ∃ (w : Query v Z) (a : Reply w d τ), a.advances J due P i)
    (e : Entry sc J d τ v) (start : P i v) :
    Infs (model A).Mt (thr A).sem E v.names v.pool v.state :=
  Proofs.assemble hd often pick e start

/-- T5 from the body square and adaptive tests. The plan gives
source offers and checks responses. The square supplies the responses. -/
theorem Plan.infs (plan : Plan sc J c d τ due P) (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (e : Entry sc J d τ v) (start : P i v) :
    Infs (model A).Mt (thr A).sem E v.names v.pool v.state :=
  Proofs.plan_infs sq plan e start

variable {D : Finset A} {x y : X}

/-- §4.15 (O), marked case. One plan in this context suffices
for every supported invariant input with the same image and part. -/
theorem Plan.same_image (plan : Plan sc J c d τ due P) (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
    (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
    {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {t : A} {q : E.Q}
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (hk : Known E D σ q)
    (hs : Sound (model A).Mt (thr A).sem E (D, σ, q))
    (init : P 0 ⟨D, σ.setThr t (Tree.dagger d (τ x)) p, q, t, x, p⟩) :
    Infs (model A).Mt (thr A).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.same_image sq base sx sy mx my image ht hk hs plan init

/-- Plans for the source's marked tests discharge all five clauses
in both directions and both validity obligations with the original post. -/
theorem PlansAt.equation (plans : PlansAt J sc D c d τ x p) (sq : Square (poolEqRuns A) Q J J' sc c d τ)
    (base : sc ⊆ D) (sx : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p :=
  Proofs.equation sq base sx mem plans

/-- A phase predicate on the outside state, projected input and
returned part suffices. The source tests and their local renewal
condition do not mention the target body, plays or loops. -/
theorem Renewal.plan {F : ℕ → E.Q → Z → Owned A → Prop}
    (h : Renewal (E := E) J sc c τ due F) (sq : Square (poolEqRuns A) Q J J' sc c d τ) :
    Plan sc J c d τ due (Site.observed (E := E) F τ) :=
  Proofs.renewal sq h

omit [Nominal A X] in
/-- Extract a backed stream from a sound marked pool with an idle
root. Any open batch can sit in place of that root. Its peers can
fork and communicate arbitrarily. -/
theorem Stutters.stream {u : (thr A).Tr Y} (h : Stutters u v.root v.part (v.pool.tok.val v.root))
    (head : v.pool.pool.val v.root = some (u, v.part))
    (known : Known E v.names v.pool v.state)
    (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (yes : Infs (model A).Mt (thr A).sem E v.names v.pool v.state)
    (c : X → (thr A).Tr (Y ⊕ X)) (τ : X → Z) (n : ℕ) :
    ∃ (w : Query v Z) (side : ℕ → Peers E), w.rounds = n ∧ w.offered c τ ∧
      Reading w (fun _ => True) side ∧ w.word.marked :=
  Proofs.idle_stream h head known sound yes c τ n

end SSA.Designated.SC.Std.ScriptLimit
