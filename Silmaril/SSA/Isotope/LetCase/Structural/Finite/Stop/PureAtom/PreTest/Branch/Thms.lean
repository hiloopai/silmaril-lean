module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Branch

/-! # Branch reconstruction for a test on an atom slot

Scope: closed syntax over `PreTest.TSig`, any bound context `Γ`, and one atom
slot `x : a₀` of `Γ`. The slot may be the reply of an effectful request
(`let x = r(a) in …`, `request_branch_known`); it need not be an input. No
equality of atoms is used: replacement compares the de Bruijn index of the one
slot `x`, lifted under binders.

- `bAbs_bsubst` (**lifted replacement invariant**): substituting `R` for the
  fresh Boolean slot of `bAbs ix k t` is `replTest ix k R t`, which replaces each
  test of `x` by `R`, lifted under each binder;
- `bAbs_instantiate` (**capture invariant**): `t` is the instance of
  `bAbs ix 0 t` at `test(x)`;
- **`branch_known`**: at `TEff.pure`,
  `case test(x) of inl _ => M | inr _ => N ≡
   case test(x) of inl _ => knownL ix M | inr _ => knownR ix N`.
  Inside each branch, every test of `x`, also below later binders such as
  further requests, `let`s and cases, becomes the known injection of the
  branch payload. The derivation abstracts the occurrences of `test(x)` to one
  Boolean slot, case-splits that slot (`Sum.case_known`), and substitutes the
  pure `test(x)` back. Requests are not moved, dropped or duplicated;
- `request_branch_known`: the same below the request binding `x`.

Composition with readback: `PreTest/Prefix/Thms.lean` proves a restricted iff
for one request producing a tested atom (`prefix_iff`), where tests on the
reply are tests on an atom slot of the extended context. The next step is the
operational readback invariant for tests on replies of later requests: along a
finite run, each tested reply code gets one answer, so a partial valuation on
the reply codes of the run, with fresh replies, extends to a test model, and
`branch_known` supplies the matching derivation in each branch. Replies may
coincide in code in a model, so the valuation is chosen per run, not per slot.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Equiv HasType Tm)
open Reply (Γ₀)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **Lifted replacement invariant.** -/
theorem bAbs_bsubst (ix : Nat) {m : Nat} (t : Tm Empty Σ' m) (k : Fin (m + 1))
    (σ : Fin (m + 1) → Tm Empty Σ' m) (hσ : ∀ i, σ (k.succAbove i) = .bv i) :
    (bAbs ix k t).bsubst σ = replTest ix k.val (σ k) t :=
  PreTestProofs.bAbs_bsubst ix t k σ hσ

/-- Replacing each test of `x` by itself is the identity. -/
theorem replTest_self (ix : Nat) {m : Nat} (t : Tm Empty Σ' m) (k : Nat) (j : Fin m)
    (hj : j.val = k + ix) : replTest ix k (.op TSig.test (.bv j)) t = t :=
  PreTestProofs.replTest_self ix t k j hj

/-- **Capture invariant**: a term is the instance of its abstraction at `test(x)`. -/
theorem bAbs_instantiate {m : Nat} (x : Fin m) (t : Tm Empty Σ' m) :
    (bAbs x.val 0 t).instantiate (.op TSig.test (.bv x)) = t :=
  PreTestProofs.bAbs_instantiate x t

/-- **Branch reconstruction** for a test on the atom slot `x`. -/
theorem branch_known {m : Nat} {Γ : BoundCtx (Ty α) m} (x : Fin m) (hx : Γ.get x = .base a₀)
    {M N : Tm Empty Σ' (m + 1)} {A : Ty α} (hM : HasType Σ' Γ₀ (Γ.snoc .unit) M A)
    (hN : HasType Σ' Γ₀ (Γ.snoc .unit) N A) :
    Equiv TEff.pure Γ₀ Γ (.case (.op TSig.test (.bv x)) M N)
      (.case (.op TSig.test (.bv x)) (knownL x.val M) (knownR x.val N)) A :=
  PreTestProofs.branch_known x hx hM hN

/-- **Branch reconstruction below a request**: the slot `x` is the reply of the
effectful request `prim k p (a)`. -/
theorem request_branch_known {m : Nat} {Γ : BoundCtx (Ty α) m} (k : K) (p : P k)
    (htrg : trg k = .base a₀) {a : Tm Empty Σ' m} (ha : HasType Σ' Γ₀ Γ a (src k))
    {M N : Tm Empty Σ' (m + 2)} {A : Ty α} (hM : HasType Σ' Γ₀ ((Γ.snoc (trg k)).snoc .unit) M A)
    (hN : HasType Σ' Γ₀ ((Γ.snoc (trg k)).snoc .unit) N A) :
    Equiv TEff.pure Γ₀ Γ (.let₁ (.op (TSig.eprim k p) a) (.case (.op TSig.test (.bv 0)) M N))
      (.let₁ (.op (TSig.eprim k p) a)
        (.case (.op TSig.test (.bv 0)) (knownL 0 M) (knownR 0 N))) A :=
  .let₁ (.refl (.op (f := (TSig.eprim k p : Σ')) ha)) (branch_known (Γ := Γ.snoc (trg k)) 0 htrg hM hN)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
