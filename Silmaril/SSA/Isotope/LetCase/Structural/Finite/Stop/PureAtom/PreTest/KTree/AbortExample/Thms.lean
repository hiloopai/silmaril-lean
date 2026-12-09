module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.AbortExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeAbortExample

/-! # Regression: `abort` behind a non-returning request

**Meaning of `abort`.** In the test models, `abort M` runs `M` (of the empty
type) and binds its value into the empty eliminator, so nothing after it runs.
It is **not** bottom: `M`'s effects (here the pending call `halt_h(w)`) are
observable, and a return is neither below nor above it. Its keyed normal form
is `M`'s, the continuation dropped: the request `halt_h(w)` with no reply
shape (built body `abort x`).

The source `t` has a nested reply (`r_l(a) : (() × ()) + unit`) and case with
**one aborting branch** followed by more work:
`… inl _ => (let z = abort (halt_h(w)) in s_m(a)) | inr _ => y …`.

- `knorm_t` / `knorm_u`: the computed tree of `t` drops the unreachable
  `s_m(a)`: it is the tree of `u`, which aborts directly;
- **`t_u`**: `t` and `u` refine each other; `t_u_valid`: hence ordered strong
  Elgot validity of the original terms;
- **`t_tB_not`**: **moving the observable request `s_m(a)` before the `abort`
  is detected** (for any labels): in the aborting branch the first pending calls
  are different operations;
- **`t_tR_not`** / **`tR_t_not`**: replacing the `abort` by a return (`y`) is
  rejected in both directions: the `abort` branch has the pending call
  `halt_h(w)` and no return.

No equations between generators are assumed.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreTest (KTree tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (Δa)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Option Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := htrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem knorm_t (l m h : Lv) : (KTree.knorm (dt l m h) σa).term = (TT l h).term :=
  knorm_t_proof l m h

theorem knorm_u (l h : Lv) : (KTree.knorm (du l h) σa).term = (TT l h).term := knorm_u_proof l h

theorem knorm_tB (l m h : Lv) : (KTree.knorm (dtB l m h) σa).term = (TB l m h).term :=
  knorm_tB_proof l m h

theorem t_u (l m h : Lv) : Ref (t l m h) (u l h) N ∧ Ref (u l h) (t l m h) N := t_u_proof l m h

theorem t_u_valid (l m h : Lv) :
    OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dt l m h)) (Morphism.CaseIter.derivation (du l h)) :=
  (PreTest.kterm_iff_valid PreTestBTreeNormExample.Δa_atom (dt l m h) (du l h)).mp (t_u l m h).1

theorem t_tB_not (l m h l' m' h' : Lv) : ¬ Ref (t l m h) (tB l' m' h') N :=
  t_tB_not_proof l m h l' m' h'

theorem t_tR_not (l m h l' : Lv) : ¬ Ref (t l m h) (tR l') N := t_tR_not_proof l m h l'

theorem tR_t_not (l m h l' : Lv) : ¬ Ref (tR l') (t l m h) N := tR_t_not_proof l m h l'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeAbortExample
