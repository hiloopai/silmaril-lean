module

public import Silmaril.SSA.MixedWholeCAS.Defs
import Silmaril.Proofs.SSA.MixedWholeCAS.Runs

public section

namespace SSA.MixedWholeCAS

open Nom SepAlg RAV RAV.Atomic AtomicVisibility
open Silmaril.SSA.MixedSafety Silmaril.SSA.MixedSCBounds
open scoped ProdAlg

variable {A F L I X : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  {sem : RSem A (CMem A F) L} {app : F → Val A → L}

/-- Each local clause implies the corresponding original protocol clause. -/
theorem restricts : Mixed.Restricts sem app (clauses sem app) :=
  Proofs.restricts

variable [Nominal A X] {El : I → Type} [∀ i, Nominal A (El i)]
  {Q : RPostQ A (CMem A F) L X} {Sp : RPostS A (CMem A F) L}
  {g p z : APart A F L} {w : Accounting.Assignment A F L X (signature A F El)}
  {r : Mixed.Restricts sem app (clauses sem app)} {D : Finset A} {V : RA.View A}
  {c : Tree (thrSigF A L (signature A F El)).R X}

/-- Local safety and a compatible frame initialize the covered mixed world. -/
theorem initial [Nonempty L] (hs : Safe sem app El Q Sp D V c p) (j : Join p g z)
    (cells : z.1.2 = FMap.empty) (handles : z.2.1 = FMap.empty)
    (locks : z.2.2.1 = FMap.empty) (names : supp (𝔸 := A) z ⊆ D) :
    ∃ u : Accounting.Assignment A F L X (signature A F El), Mixed.Fits r Q Sp g u ∧
      u.cfg = (St.init (Tree.forget c), Views.init V) ∧ u.mem = z.1.1 :=
  Proofs.initial hs j cells handles locks names

variable {i : Thr A} {v : A × Val A × Val A}
  {κ : Val A ⊕ PUnit → Tree (thrSig A (signature A F El)).R X}

variable (hQ : ∀ s t, s ⊆ t → Q s ⊆ Q t) (hSp : ∀ s t, s ⊆ t → Sp s ⊆ Sp t)
  {d : St A (signature A F El) X × Views A} {n : Mem A}

include hQ hSp

/-- Every thread about to compare already sees the entire live history,
at the actual names of the physical path. No global chain hypothesis. -/
theorem reaches_visible (fit : Mixed.Fits r Q Sp g w)
    (path : RPoolReaches (pool A F El) w.cfg w.mem d n)
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), v⟩ κ)) :
    ∃ h, n.val v.1 = some ⟨h⟩ ∧ Visible v.1 h (d.2.view i) :=
  Proofs.reaches_visible hQ hSp fit path node

/-- Derive the agreement test at every reachable base node. -/
theorem agreement (fit : Mixed.Fits r Q Sp g w) : Matches w.cfg w.mem :=
  Proofs.agreement hQ hSp fit

/-- Restricted safety excludes every reachable RA fault. -/
theorem not_faults (fit : Mixed.Fits r Q Sp g w) : ¬ RPoolFaults (pool A F El) w.cfg w.mem :=
  Good.not_faults (pool_equivariant El) Atomic.cmem_w1 hQ hSp fit.1

/-- The reserve supplies a consecutive history exactly where the
scheduled operation needs one, even when the frame has gaps. -/
theorem reaches_chain (fit : Mixed.Fits r Q Sp g w)
    (path : RPoolReaches (pool A F El) w.cfg w.mem d n)
    {k : (Atomic.asig A).Kind} {a : (Atomic.asig A).Arg k}
    {f : (Atomic.asig A).Ret k → Tree (thrSig A (signature A F El)).R X} {l : A}
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl k), a⟩ f))
    (addr : historyAddr k a = some l) : ∃ h, n.val l = some ⟨h⟩ ∧ h.Chain :=
  Proofs.reaches_chain hQ hSp fit path node addr

/-- Project steps, exits and divergence with the literal scheduler
and allocation names on every reachable RA configuration. -/
theorem projection (fit : Mixed.Fits r Q Sp g w) :
    Projection (pool A F El) (sc A F El) erase (RPoolReaches (pool A F El) w.cfg w.mem) :=
  Proofs.projection hQ hSp fit

/-- Exact strong SC outcomes and possible deadlock, without a global chain premise. -/
theorem exact_of_world (fit : Mixed.Fits r Q Sp g w) : Exact w.cfg w.mem :=
  Proofs.exact_of_world hQ hSp fit

/-- A single local typing at entry suffices. Both posts grow with the reservation. -/
theorem exact_of_safe [Nonempty L] (hs : Safe sem app El Q Sp D V c p) (j : Join p g z)
    (cells : z.1.2 = FMap.empty) (handles : z.2.1 = FMap.empty)
    (locks : z.2.2.1 = FMap.empty) (names : supp (𝔸 := A) z ⊆ D) :
    Exact (St.init (Tree.forget c), Views.init V) z.1.1 := by
  obtain ⟨u, fit, ec, em⟩ := initial (r := restricts) hs j cells handles locks names
  rw [← ec, ← em]
  exact exact_of_world hQ hSp fit

end SSA.MixedWholeCAS
