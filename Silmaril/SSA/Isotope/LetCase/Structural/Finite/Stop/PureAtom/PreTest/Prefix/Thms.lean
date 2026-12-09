module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Prefix

/-! # A request producing a tested atom

Scope: closed syntax over `PreTest.TSig`, an **atomic** bound context `Δ`, and
terms `let x = r_p(x_i) in b`:
- `r_p = prim k p` is an effectful primitive whose reply is an atom of the test
  sort (`trg k = a₀`), applied to an input slot `x_i` (`Δ.get i = src k`);
- the body `b` is over `Δ.snoc a₀`; every test in it is applied directly to a
  slot of this extended context, listed in a duplicate-free `S` (`TArgs S b`).
  So `b` may test the reply `x` and the inputs, repeatedly and below binders,
  and may make further requests; it may not test replies of those later
  requests.

**`prefix_iff`**: `let x = r_p(x_i) in b ⊑ let x = r_q(x_i) in c` exactly when
`p ≤ q` and `b ⊑ c`; `prefix_iff_valid`: equivalently, valid in the ordered
strong Elgot class at `TEff.pure`.

Side conditions on replies, exactly:
- in the test models a request may reply with **any** code, including the code
  of an input or of an earlier reply; soundness covers all of them;
- readback needs only one run per reply: the request's logged exchange records
  its reply (`trun_cancel`), and the body is compared at the canonical codes of
  `Δ.snoc a₀`, where the reply carries `input 0`, **fresh** with respect to the
  inputs' codes. Coinciding replies are never needed to separate.

Not covered: tests on replies of later requests (atoms bound below the first
request), terms whose first step is not a request on an input slot, and pure
equations or orders. The next step is the operational readback invariant for
those: along a finite run, each reply code that is tested gets one answer, so a
partial valuation on the reply codes of the run, with fresh replies, extends to
a test model; branch reconstruction (`branch_known`) supplies the matching
derivations.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Restricted iff for a request producing a tested atom.** -/
theorem prefix_iff {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) (k : K) (p q : P k)
    (i : Fin n) (hi : Δ.get i = src k) (htrg : trg k = .base a₀) (S : List (Fin (n + 1)))
    (nd : S.Nodup) (hS : ∀ j ∈ S, (Δ.snoc (trg k)).get j = .base a₀)
    {b c : Tm Empty Σ' (n + 1)} {A : Ty α} (hb : TArgs S b) (hc : TArgs S c)
    (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A) (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) :
    Refinement TEff.pure Γ₀ Q Δ (.let₁ (.op (TSig.eprim k p) (.bv i)) b)
        (.let₁ (.op (TSig.eprim k q) (.bv i)) c) A ↔
      p ≤ q ∧ Refinement TEff.pure Γ₀ Q (Δ.snoc (trg k)) b c A :=
  PreTestProofs.prefix_iff hΔ k p q i hi htrg S nd hS hb hc db dc

/-- The same, with validity in the ordered strong Elgot class. -/
theorem prefix_iff_valid {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) (k : K)
    (p q : P k) (i : Fin n) (hi : Δ.get i = src k) (htrg : trg k = .base a₀)
    (S : List (Fin (n + 1))) (nd : S.Nodup) (hS : ∀ j ∈ S, (Δ.snoc (trg k)).get j = .base a₀)
    {b c : Tm Empty Σ' (n + 1)} {A : Ty α} (hb : TArgs S b) (hc : TArgs S c)
    (db : Derivation Σ' Γ₀ (Δ.snoc (trg k)) b A) (dc : Derivation Σ' Γ₀ (Δ.snoc (trg k)) c A) :
    OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation
          (.let₁ (.op (f := (TSig.eprim k p : Σ')) (varDerivation i hi)) db))
        (Morphism.CaseIter.derivation
          (.let₁ (.op (f := (TSig.eprim k q : Σ')) (varDerivation i hi)) dc)) ↔
      p ≤ q ∧ Refinement TEff.pure Γ₀ Q (Δ.snoc (trg k)) b c A :=
  PreTestProofs.prefix_iff_valid hΔ k p q i hi htrg S nd hS hb hc db dc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
