module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.AnfExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeAnfExample

/-! # Regression: mixed computations in bound positions and scrutinees

Hand-written terms, each in `Frag`, with their `BTree`s computed by
`BTree.norm` (no tree is supplied) and compared through `frag_iff_norm`.

- `t2_u2`: the term that binds `z` to `case test(a) of inl _ => a | inr _ => s_m(a)`
  (a test computation whose branches yield a value or a request's reply) and
  then tests `z`, against its hand-written A-normal form, which moves the
  continuation into both branches: refinement in both directions;
- `t2_u2bad_not`: **a reachable change in request scheduling is rejected**:
  issuing `s_m(z)` before testing `z` in the `inr` branch;
- `t3_u1`: a request as a `case` scrutinee,
  `case r_l(a) of inl p => (let (y, w) = p in s_m(w)) | inr _ => a`, against the
  hand-written `u1` of `BTree.NormExample`, which binds the reply first:
  refinement in both directions;
- `t2_normal_form`: the computed normal form of `t2` has test-free leaves and is
  derivably equal to `t2`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa)
open PreTestBTreeNormExample (σa u1)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem t2_normal_form (m : Lv) :
    (PreTest.BTree.norm (dt2 m) σa).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Δa (t2 m) (T2 m).term N :=
  t2_normal m

theorem t2_u2 (m : Lv) : Ref (t2 m) (u2 m) N ∧ Ref (u2 m) (t2 m) N := t2_u2_proof m

theorem t2_u2bad_not (m m' : Lv) : ¬ Ref (t2 m) (u2bad m') N := t2_u2bad_not_proof m m'

theorem t3_u1 (l m : Lv) : Ref (t3 l m) (u1 l m) N ∧ Ref (u1 l m) (t3 l m) N := t3_u1_proof l m

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeAnfExample
