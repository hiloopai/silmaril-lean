module

public import Silmaril.SSA.RAOrder.Defs
public import Silmaril.SSA.SeparationComparison.History.Thms
import Silmaril.Proofs.SSA.RAOrder.Shared
import Silmaril.Proofs.SSA.RAOrder.Frames
import Silmaril.Proofs.SSA.RAOrder.Contracts
import Silmaril.Proofs.SSA.RAOrder.Composition

/-!
# Greatest contract-preserving order for separating composition

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-par.md` §9.5(c,g).
New Silmaril proofs on the unchanged `raW` machine. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.RAOrder
open Nom SepAlg Machine RA
open scoped Pointwise

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {t u : Tree (raSig A V).R Y}
  {h g w : WStore A V} {P Q : Set (WStore A V)} {D : Finset A}

/-- On a safe part, possible divergence is independent of a compatible fixed frame. -/
theorem diverges_frame_iff (sc : Tree.FinSupp A c) (safe : ¬ (raW A V).Faults c h)
    (j : Join h g w) : (raW A V).Diverges c w ↔ (raW A V).Diverges c h :=
  Proofs.diverges_frame_iff sc safe j

/-- For a safe specification the empty frame suffices. No safety assumption on the implementation. -/
theorem refines_iff_refAt (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (safe : ¬ (raW A V).Faults d h) :
    (raW A V).Refines c d {h} ↔ (raW A V).RefAt c d h :=
  Proofs.refines_iff_refAt sc sd safe

/-- The exit test is supported by any vocabulary covering the specification and input. -/
theorem exitPost_supported (sd : Supports (↑D : Set A) d) (sh : supp h ⊆ D) :
    Supports (↑D : Set A) (exitPost D d h) :=
  Proofs.exitPost_supported sd sh

/-- Every safe specification satisfies its characteristic separation triple. -/
theorem exitPost_triple (sd : Supports (↑D : Set A) d) (sh : supp h ⊆ D)
    (safe : ¬ (raW A V).Faults d h) : (raW A V).Triple d {h} (exitPost D d h) :=
  Proofs.exitPost_triple sd sh safe

/-- One postcondition in partial and total mode detects exact nominal refinement at a store. -/
theorem refAt_iff_exitPost (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (sh : supp h ⊆ D) : (raW A V).RefAt c d h ↔ Preserves c d h (exitPost D d h) :=
  Proofs.refAt_iff_exitPost sc sd sh

/-- Preserving all supported contracts on a singleton is exactly unframed refinement. -/
theorem refAt_iff_contracts (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d) :
    (raW A V).RefAt c d h ↔ Contracts c d h :=
  Proofs.refAt_iff_contracts sc sd

/-- For possibly faulting specifications, test singleton contracts on every extension. -/
theorem refines_iff_contracts (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d) :
    (raW A V).Refines c d P ↔ ∀ h ∈ P, ∀ g w, Join h g w → Contracts c d w := by
  simp only [Machine.Refines, refAt_iff_contracts sc sd]

/-- Extend the owned part without losing fixed-frame refinement. -/
theorem refines_frame (r : (raW A V).Refines c d {h}) (j : Join h g w) :
    (raW A V).Refines c d {w} :=
  Proofs.refines_frame r j

/-- On supported trees, a frame-stable relation preserves contracts iff it is contained
in fixed-frame refinement. This upper bound applies even without composition laws for R. -/
theorem greatest (R : Tree (raSig A V).R X → Tree (raSig A V).R X → WStore A V → Prop)
    (frame : ∀ c d h g w, R c d h → Join h g w → R c d w) :
    (∀ c d h, Tree.FinSupp A c → Tree.FinSupp A d → R c d h → Contracts c d h) ↔
    (∀ c d h, Tree.FinSupp A c → Tree.FinSupp A d → R c d h → (raW A V).Refines c d {h}) :=
  Proofs.greatest R frame

/-- Replace both prefix and continuation. Test continuations only on the specification post. -/
theorem refines_bind {f f' : X → Tree (raSig A V).R Y} {R : Set (X × WStore A V)}
    {a b : Finset A} (sc : Tree.FinSupp A c) (sf : FunSupports (↑a : Set A) f')
    (sr : Supports (↑b : Set A) R) (tr : (raW A V).Triple d P R)
    (r : (raW A V).Refines c d P)
    (next : ∀ x, (raW A V).Refines (f x) (f' x) {k | (x, k) ∈ R}) :
    (raW A V).Refines (c.bind f) (d.bind f') P :=
  Proofs.refines_bind sc sf sr tr r next

/-- Finitely supported threads give a finitely supported interleaving. -/
theorem inter_supported (sc : Tree.FinSupp A c) (st : Tree.FinSupp A t) :
    Tree.FinSupp A (raWSched.inter c t) :=
  Proofs.inter_supported sc st

/-- Simultaneous replacement on a separating conjunction, in every compatible outer frame. -/
theorem refines_inter (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (st : Tree.FinSupp A t) (su : Tree.FinSupp A u)
    (l : (raW A V).Refines c d P) (r : (raW A V).Refines t u Q)
    (safe : ∀ h ∈ P, ¬ (raW A V).Faults d h) (peer : ∀ k ∈ Q, ¬ (raW A V).Faults u k) :
    (raW A V).Refines (raWSched.inter c t) (raWSched.inter d u) (star P Q) :=
  Proofs.refines_inter sc sd st su l r safe peer

/-- Separate parallel tests with supported posts characterize fixed-frame refinement
of a safe specification. The peers may diverge and allocate. -/
theorem refines_iff_peers (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (safe : ¬ (raW A V).Faults d h) :
    (raW A V).Refines c d {h} ↔
      ∀ (Z : Type) [Nominal A Z] (p : Tree (raSig A V).R Z) (k w : WStore A V),
        Tree.FinSupp A p → ¬ (raW A V).Faults p k → Join h k w →
        Contracts (raWSched.inter c p) (raWSched.inter d p) w :=
  Proofs.refines_iff_peers sc sd safe

open SeparationComparison
variable {τ ρ x : A}

/-- Even agreement along every moving frame allows a fault-free, terminating parallel
context to distinguish the two programs if it accesses their history. -/
theorem shared_history (hn : τ ≠ ρ) (ht : τ ≠ x) (hr : ρ ≠ x) {m n : ℕ} (diff : m ≠ n)
    {g w : WStore A (Val A)} (frame : Join (History.initial τ ρ x m) g w) :
    let M := raW A (Val A)
    let h := History.initial τ ρ x m
    let c := Tree.op (⟨.read, (ρ, x)⟩ : (raSig A (Val A)).Act)
    let d := Tree.ret (.num m : Val A)
    let t := Tree.op (⟨.write, (τ, x, .num n)⟩ : (raSig A (Val A)).Act)
    M.Agree c d {h} ∧ M.AgreeAlong c d h ∧
      ¬ M.Faults (raWSched.inter t c) w ∧ ¬ M.Faults (raWSched.inter t d) w ∧
      ¬ M.Diverges (raWSched.inter t c) w ∧ ¬ M.Diverges (raWSched.inter t d) w ∧
      ¬ M.RefAt (raWSched.inter t c) (raWSched.inter t d) w :=
  Proofs.shared_history hn ht hr diff frame

end SSA.RAOrder
