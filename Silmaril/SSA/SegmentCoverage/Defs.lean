module

public import Silmaril.SSA.Krishnaswami.Seg.Wait.Thms

/-!
# Frame sequences in the first segment proposal

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-monad.md` §2.
See NOTICES/KrishnaswamiSSA. This specialization and the counterexample
are new. The original Lean segments use a stronger waiting condition.

Take the one-element separation algebra, discrete results, no fault and
no bound names. Every frame fits. There is one finite frame sequence
per number of moves (`0` includes the initial frame), and one infinite
sequence. Only coverage can observe the latter. Equivariance is automatic.
-/

@[expose] public section

namespace Silmaril.SSA.SegmentCoverage

/-- Finite exits, divergence after a finite sequence, finite and infinite coverage. -/
@[ext] structure OneFrame (X : Type) where
  exit : ℕ → X → Prop
  diverge : ℕ → Prop
  cover : ℕ → Prop
  infinite : Prop

variable {X Y : Type}

/-- The four original conditions in this instance. Fit is automatic.
Adding frames before or after a finite exit has the same effect on length.
Infinite coverage is unchanged by prepending finitely many frames. -/
structure Conditions (s : OneFrame X) : Prop where
  extendExit : ∀ {n m x}, n ≤ m → s.exit n x → s.exit m x
  startDiv : ∀ {n m}, n ≤ m → s.diverge n → s.diverge m
  startCover : ∀ {n m}, n ≤ m → s.cover n → s.cover m
  endInfinite : ∀ {n x}, s.exit n x → s.infinite
  divCover : ∀ {n}, s.diverge n → s.cover n
  exitCover : ∀ {n x}, s.exit n x → s.cover n
  prefixCover : ∀ {n m}, n ≤ m → s.cover m → s.cover n
  prefixInfinite : s.infinite → ∀ n, s.cover n

def ret (x : X) : OneFrame X where
  exit _ y := y = x
  diverge _ := False
  cover _ := True
  infinite := True

/-- The cut frame belongs to both pieces, so their counts of moves add. -/
def bind (s : OneFrame X) (k : X → OneFrame Y) : OneFrame Y where
  exit n y := ∃ j d x, j + d = n ∧ s.exit j x ∧ (k x).exit d y
  diverge n := s.diverge n ∨ ∃ j d x, j + d = n ∧ s.exit j x ∧ (k x).diverge d
  cover n := s.cover n ∨ ∃ j d x, j + d = n ∧ s.exit j x ∧ (k x).cover d
  infinite := s.infinite ∨ ∃ j x, s.exit j x ∧ (k x).infinite

/-- The distinction persists even when the initial frame and every finite sequence are covered. -/
def finiteOnly : OneFrame Unit := ⟨fun _ _ => False, fun _ => False, fun _ => True, False⟩

end Silmaril.SSA.SegmentCoverage
