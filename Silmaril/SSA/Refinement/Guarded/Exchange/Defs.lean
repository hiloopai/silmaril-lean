module

public import Silmaril.SSA.Refinement.Guarded.Standard.Thms
public import Silmaril.SSA.Refinement.ThreadAxioms.Halves.Thms

/-!
# Two lock exchanges in the standard SC calculus

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

open _root_.SSA.Std (sigD16)
open SC.Std (thr specs eff ax)

namespace Exchange

open ThreadAxioms.Halves (vars left right post)

noncomputable section

/-- Two cells and the live obligation token needed by the typing rule.
The first share varies. The second is one half. -/
def pre (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) : CAssn (thr ℕ) vars :=
  let R : FmlIn (thr ℕ) vars := SC.Std.BodyIn.emp.fml 0
  (obsA (thr ℕ) vars ⊤ ∅).star ((lockA x hx hx' (.var .z) R).star
    (lockA (1 / 2) (by norm_num) (by norm_num) (.var (.s .z)) R))

/-- The same programs with two half shares. -/
def halves : CEqJ (thr ℕ) :=
  .reg post left right (pre (1 / 2) (by norm_num) (by norm_num))

/-- Only the share of the first lock is strengthened. -/
def full : CEqJ (thr ℕ) := .reg post left right (pre 1 one_pos (le_refl 1))

end

end Exchange

end Ref.Guarded

end SSA.Interpreted
