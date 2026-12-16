module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Cell.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Clauses.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The clauses of the atomic operations (notes/concurrent/ra/cas.md 3.4)

RA-safety for the stage is RA-safety with clauses (`RA/Atomic/Safe.lean`) on the machine beside the
cells, with a clause for each of `alloc_at`, `cas`, `xchg` and `unshare`.  The actions of step 1
keep the clause `base`.  The parts are `APart`: a memory with cells, and tokens.

A family is an element of `Fam`, compared as syntax; `app Q v` is the formula `Q(v)`.  `app` is a
parameter, as the meaning `semR` is.

* `acell l c`: the part with the one cell `c` at `l`.  `hpt l h`: the part with the one history `h`
  at `l`.  `Sat semR F`: some part is in the meaning of `F` at some view.
* `allocAtCl`, `casCl`, `xchgCl`, `unshareCl`: the four clauses, each with the five properties of a
  clause.  None reads the memory: each is "for every way the world can answer, a way to go on".
* `atFam semR app`: the family.  `ASafe semR app`: RA-safety for the stage.
* `aSafe_allocAt_iff`, `aSafe_cas_iff`, `aSafe_xchg_iff`, `aSafe_unshare_iff`: a node of an atomic
  operation is safe exactly if its clause holds of the safety of its subtrees.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- The parts of the stage: a memory with cells, and tokens. -/
abbrev APart (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Fam Fml : Type) [Nominal 𝔸 Fam]
    [Nominal 𝔸 Fml] : Type :=
  Part 𝔸 (CMem 𝔸 Fam) Fml

variable (Fml) in
/-- The part with the one cell `c` at `l`. -/
def acell (l : 𝔸) (c : ACell Fam) : APart 𝔸 Fam Fml :=
  ((FMap.empty, FMap.single l c), FMap.empty, FMap.empty, FMap.empty)

variable (Fam Fml) in
/-- The part with the one history `h` at `l`. -/
def hpt (l : 𝔸) (h : Hist 𝔸) : APart 𝔸 Fam Fml :=
  ((FMap.single l ⟨h⟩, FMap.empty), FMap.empty, FMap.empty, FMap.empty)

/-- Some part is in the meaning of the formula at some view. -/
def Sat {Mem : Type} (semR : RSem 𝔸 Mem Fml) (F : Fml) : Prop := ∃ V p, p ∈ semR F V

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-! ## `alloc_at` -/

/-- The clause of `alloc_at[x. Q](v)`.  Each `Q(u)` is precise.  The part has a sub-part that is in
`Q(v)` at the view of the new entry, for each new location `l` and each timestamp `t`; the rest
goes on with the whole cell `(1, Q, t)` at `l`, at the view `V[l ↦ t]`. -/
def allocAtHolds (v : Val 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) : Prop :=
  ∃ Q : Fam, (∀ u, RPrecise semR (app Q u)) ∧ ∃ pQ p₀ : APart 𝔸 Fam Fml, Join pQ p₀ p ∧
    ∀ l ∉ D, ∀ t, 0 < t → pQ ∈ semR (app Q v) (V.set l t) ∧
      ∀ p', Join p₀ (acell Fml l (ACell.full Q t)) p' → K (insert l D) (V.set l t) l p'

/-! ## `cas` -/

/-- The clause of `cas(l, w, w')`.  The part has a cell `(q, Q, t₀)` at `l`, and the view has seen
`t₀`.  *It failed*: for every value `x ≠ w` with `Q(x)` satisfiable and every view `V_m`, the thread
goes on with its part at `V ⊔ V_m`.  *It wrote*: for every view `V_m`, every timestamp `t` and every
part of `Q(w)` at `V_m` beside the part, the product has a sub-part in `Q(w')` at
`V' = V ⊔ V_m ⊔ [l ↦ t + 1]`, and the thread goes on with the rest at `V'`. -/
def casHolds (a : 𝔸 × Val 𝔸 × Val 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})) : Prop :=
  ∃ (c : ACell Fam) (p₀ : APart 𝔸 Fam Fml), Join p₀ (acell Fml a.1 c) p ∧ c.t0 ≤ V.ts a.1 ∧
    (∀ x, x ≠ a.2.1 → Sat semR (app c.fam x) → ∀ Vm : RA.View 𝔸,
      K (D ∪ supp x ∪ supp Vm) (V ⊔ Vm) (Sum.inl x) p) ∧
    ∀ (Vm : RA.View 𝔸) (t : ℕ), ∀ pQ ∈ semR (app c.fam a.2.1) Vm, ∀ p₁, Join p pQ p₁ →
      ∃ pQ' p', Join pQ' p' p₁ ∧ pQ' ∈ semR (app c.fam a.2.2) (V ⊔ Vm ⊔ RA.View.pt a.1 (t + 1)) ∧
        K (D ∪ supp pQ ∪ supp Vm) (V ⊔ Vm ⊔ RA.View.pt a.1 (t + 1)) (Sum.inr PUnit.unit) p'

/-! ## `xchg` -/

/-- The clause of `xchg(l, w')`: that of a `cas` that wrote, for every value in the place of `w`.
The part has a cell `(q, Q, t₀)` at `l`, and the view has seen `t₀`.  For every view `V_m`, every
timestamp `t`, every value `x` and every part of `Q(x)` at `V_m` beside the part, the product has a
sub-part in `Q(w')` at `V' = V ⊔ V_m ⊔ [l ↦ t + 1]`, and the thread goes on with the rest at `V'`
and the result `x`. -/
def xchgHolds (a : 𝔸 × Val 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) : Prop :=
  ∃ (c : ACell Fam) (p₀ : APart 𝔸 Fam Fml), Join p₀ (acell Fml a.1 c) p ∧ c.t0 ≤ V.ts a.1 ∧
    ∀ (Vm : RA.View 𝔸) (t : ℕ) (x : Val 𝔸), ∀ pQ ∈ semR (app c.fam x) Vm, ∀ p₁, Join p pQ p₁ →
      ∃ pQ' p', Join pQ' p' p₁ ∧ pQ' ∈ semR (app c.fam a.2) (V ⊔ Vm ⊔ RA.View.pt a.1 (t + 1)) ∧
        K (D ∪ supp pQ ∪ supp Vm ∪ supp x) (V ⊔ Vm ⊔ RA.View.pt a.1 (t + 1)) x p'

/-! ## `unshare` -/

/-- The clause of `unshare(l)`.  The part has the whole cell `(1, Q, t₀)` at `l`, and the view has
seen `t₀`.  For every view `V_m`, every value `x`, every part of `Q(x)` at `V_m` and every timestamp
`t` above `(V ⊔ V_m)(l)`: the thread goes on at `V' = (V ⊔ V_m)[l ↦ t]` with the rest of its part,
the part of `Q(x)`, and the history of `l` with the one entry `(t, x, V')`.  The cell is gone. -/
def unshareHolds (l : 𝔸) (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml)
    (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) : Prop :=
  ∃ (Q : Fam) (t₀ : ℕ) (p₀ : APart 𝔸 Fam Fml), Join p₀ (acell Fml l (ACell.full Q t₀)) p ∧
    t₀ ≤ V.ts l ∧
    ∀ (Vm : RA.View 𝔸) (x : Val 𝔸), ∀ pQ ∈ semR (app Q x) Vm, ∀ (t : ℕ) (ht : 0 < t),
      (V ⊔ Vm).ts l < t → ∀ p₁ p', Join p₀ pQ p₁ →
        Join p₁ (hpt Fam Fml l (Hist.one t ht (x, (V ⊔ Vm).set l t))) p' →
          K (D ∪ supp pQ ∪ supp Vm ∪ supp x) ((V ⊔ Vm).set l t) x p'

end Atomic

end RAV

end SSA
