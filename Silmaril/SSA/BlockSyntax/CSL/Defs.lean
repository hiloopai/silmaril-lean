module

public import Silmaril.SSA.BlockSyntax.CSL
public import Silmaril.SSA.BlockSyntax.Concurrent
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms

/-!
# A child writes to the parent's cell

Neel Krishnaswami wrote this program, its specifications and derivations
in *ssa-v2*, `lean/SSA/Std/Example.lean`. The named quotation and
dialect builders are new. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax.Cell

open _root_.SSA SSA.Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {R : sig.Ty}

noncomputable section

/-- A literal initializer needs no SSA operands. -/
def alloc (n : ℕ) : (Concurrent.backend (thr 𝔸)).Op Γ [.base .loc] R :=
  CTm.op (T := thr 𝔸) SEOp.alloc (numT n)

/-- Build the child's input and output resource formulas from the same operand. -/
def lend (before after : ℕ) (x : Var Γ (.base .loc))
    (child : CTm (thr 𝔸) Γ (.arr .unit) .reg) :
    (Concurrent.backend (thr 𝔸)).Op Γ [.base .tid] R :=
  Concurrent.fork (cellF x before) (cellF x after) child

def write (n : ℕ) (x : Var Γ (.base .loc)) :
    (Concurrent.backend (thr 𝔸)).Op Γ [.unit] R :=
  CTm.op (T := thr 𝔸) SEOp.write (.pair (.var x) (numT n))

variable (𝔸)

/-- The child captures the allocated cell. The two unused unit
results still bind operations and shift older references. -/
def program : CTm (thr 𝔸) [] (.arr (.base .val)) .reg :=
  ssa%[Concurrent.backend (thr 𝔸)] {
    ^entry() : .base .val =>
      %cell = (alloc 0)() : .base .loc;
      %worker = (lend 0 1)(%cell) region {
        ^writer() : .unit =>
          %stored = (write 1)(%cell) : .unit;
          finish Concurrent.done()
      } : .base .tid;
      () = Concurrent.join(%worker);
      %v = (Concurrent.eop (T := thr 𝔸) SEOp.read)(%cell) : .base .val;
      %freed = (Concurrent.eop (T := thr 𝔸) SEOp.free)(%cell) : .unit;
      yield %v
  }

/-- The parent starts at the top level with an empty lockset. -/
def before : CAssn (thr 𝔸) [] := obsA (thr 𝔸) [] ⊤ ∅

/-- Return the parent's obligation token and the assertion for 1
with an empty owned heap. -/
def after : LTyR (thr 𝔸).parts [] (.arr (.base .val)) :=
  .arr _ csl%{obsA (thr 𝔸) _ ⊤ ∅, post1} Fx.one

end

end Silmaril.SSA.BlockSyntax.Cell
