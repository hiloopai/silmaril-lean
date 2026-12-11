module

public import Silmaril.Semantics.Domain.Parameterized.Continuous.Defs
public import Silmaril.Semantics.Domain.Parameterized.Thms
import Silmaril.Semantics.Domain.Kleene.Fusion.Thms
import Silmaril.Semantics.Domain.ScottInduction

/-! # Transport of open recursive computations

The source may be a partial-function domain with no top element. A strict
ω-continuous observation map transports each Kleene stage and its limit. The
target may use either Kleene recursion or complete-lattice induction.
-/

public section

namespace Silmaril.Semantics.Domain.Parameterized

open OmegaCompletePartialOrder

variable {P Q D E : Type*} [OmegaCompletePartialOrder P]

/-- The two solvers agree wherever both apply. -/
theorem fix_eq_lfp [CompleteLattice D] (F : P × D →𝒄 D) :
    (fix F).toMono = lfp F.toMono :=
  DFunLike.ext _ _ fun p => Domain.fix_eq_lfp (curry F p)

variable [OmegaCompletePartialOrder D] [OrderBot D] (F : P × D →𝒄 D)

theorem fix_apply (p : P) : fix F p = Domain.fix (curry F p) := rfl

@[simp] theorem fix_unfold (p : P) : F (p, fix F p) = fix F p :=
  Domain.fix_eq (curry F p)

theorem fix_le {p : P} {d : D} (hd : F (p, d) ≤ d) : fix F p ≤ d :=
  Domain.fix_le (f := curry F p) hd

theorem isLeastPrefixedPoint_fix : IsLeastPrefixedPoint (step F.toMono) (fix F).toMono :=
  .of_le (fun p => (fix_unfold F p).le) fun _ hs p => fix_le F (hs p)

variable {F}

/-- Scott induction bounds the translated result by any pre-fixed target
implementation. Continuity of the target body is unnecessary. -/
theorem LaxSquare.map_fix_le_of_prefixed [Preorder Q] [OmegaCompletePartialOrder E] [OrderBot E]
    {G : Q × E →o E} {k : P →o Q} {h : D →𝒄 E} {g : Q →o E}
    (s : LaxSquare F.toMono G (k.prodMap h.toMono) h.toMono)
    (hs : Strict h) (hg : Parameterized.step G g ≤ g) : LaxSquare (fix F).toMono g k h.toMono :=
  fun p => fix_induction (f := curry F p) (P := fun d => h d ≤ g (k p)) (hs.le.trans bot_le)
    ((ChainClosed.Iic _).preimage h.ωScottContinuous) fun d hd =>
      (s (p, d)).trans (((OrderHom.curry G (k p)).monotone hd).trans (hg (k p)))

section ContinuousTarget

variable [OmegaCompletePartialOrder Q] [OmegaCompletePartialOrder E] [OrderBot E]
  {G : Q × E →𝒄 E} {k : P →o Q} {h : D →𝒄 E}

theorem LaxSquare.map_fix_le (s : LaxSquare F.toMono G.toMono (k.prodMap h.toMono) h.toMono)
    (hs : Strict h) : LaxSquare (fix F).toMono (fix G).toMono k h.toMono :=
  s.map_fix_le_of_prefixed hs (isLeastPrefixedPoint_fix G).prefixed

/-- The parameter translation need only be monotone. Strictness is required
of the observation map on recursive values. -/
theorem fix_fusion (hs : Strict h) (s : h.toMono.comp F.toMono = G.toMono.comp (k.prodMap h.toMono)) :
    h.toMono.comp (fix F).toMono = (fix G).toMono.comp k :=
  DFunLike.ext _ _ fun p => Domain.fix_fusion (curry F p) (curry G (k p)) h hs
    (fun d => DFunLike.congr_fun s (p, d))

end ContinuousTarget

section LatticeTarget

variable [Preorder Q] [CompleteLattice E]
  {G : Q × E →o E} {k : P →o Q} {h : D →o E}

/-- Use the underlying order map so that the choice of chain suprema on
the target (e.g. pointwise or from its complete lattice) is immaterial. -/
theorem LaxSquare.map_fix_le_lfp (s : LaxSquare F.toMono G (k.prodMap h) h)
    (hc : ωScottContinuous h) (hs : Strict h) : LaxSquare (fix F).toMono (lfp G) k h :=
  LaxSquare.map_fix_le_of_prefixed (h := ContinuousHom.ofFun h hc)
    s hs (isLeastPrefixedPoint_lfp G).prefixed

/-- Equality between an observed partial computation and a least inductive
relation follows from equality for one unfolding, even if the relation body
is only monotone. -/
theorem fix_lfp_fusion (hc : ωScottContinuous h) (hs : Strict h)
    (s : h.comp F.toMono = G.comp (k.prodMap h)) :
    h.comp (fix F).toMono = (lfp G).comp k :=
  le_antisymm (LaxSquare.map_fix_le_lfp s.le hc hs) fun p =>
    lfp_le G ((s.ge (p, fix F p)).trans_eq (congrArg h (fix_unfold F p)))

end LatticeTarget

end Silmaril.Semantics.Domain.Parameterized
