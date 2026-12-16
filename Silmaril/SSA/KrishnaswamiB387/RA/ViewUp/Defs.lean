module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUp.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# View monotonicity

For RA-D, `Over.MsgOrder` relates memories with the same erasure.
The larger state must be current on the owned memory. The safety
comparison requires closure of the assertions and postconditions.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- An order on the memories of an RA machine: `le m m'` is read "`m'` is `m` with larger message
views".  The machine at a larger view, from a larger memory, simulates the machine. -/
structure MsgOrder (R : Over M Mem) where
  /-- the order -/
  le : Mem → Mem → Prop
  refl : ∀ m, le m m
  /-- only the empty memory is above the empty memory -/
  le_emp : ∀ {m}, le emp m → m = emp
  /-- a larger memory has the names -/
  supp_le : ∀ {m m'}, le m m' → supp (𝔸 := 𝔸) m ⊆ supp m'
  /-- and the same erasure -/
  erase_le : ∀ {m m'}, le m m' → R.erase m = R.erase m'
  /-- a memory above a join is a join of memories above the two sides -/
  split : ∀ {a b m m'}, le m m' → Join a b m → ∃ a' b', Join a' b' m' ∧ le a a' ∧ le b b'
  /-- what joins a larger memory joins the memory, below -/
  join : ∀ {a a' b m'}, le a a' → Join a' b m' → ∃ m, Join a b m ∧ le m m'
  /-- the order is kept when the same frame is taken away -/
  cancel : ∀ {a a' g m m'}, Join a g m → Join a' g m' → le m m' → le a a'
  /-- at a larger view, from a larger memory, an action that did not fault does not fault -/
  nofault : ∀ (k : S.Kind) (v : S.Arg k) {V V' : RA.View 𝔸} {m m' : Mem}, V ≤ V' → le m m' →
    R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
    R.MR.step (⟨k, (v, V')⟩ : (S.withView 𝔸).Act) m' ≠ none
  /-- it has an outcome where the action had one -/
  noblock : ∀ (k : S.Kind) (v : S.Arg k) {V V' : RA.View 𝔸} {m m' : Mem}, V ≤ V' → le m m' →
    R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
    R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ some ∅ →
    R.MR.step (⟨k, (v, V')⟩ : (S.withView 𝔸).Act) m' ≠ some ∅
  /-- and each of its steps is above a step from the view and the memory, with the same result and
  the same new names -/
  step : ∀ (k : S.Kind) (v : S.Arg k) {V V' : RA.View 𝔸} {m m' : Mem} (B : Finset 𝔸)
    (b : S.Ret k) (V₁' : RA.View 𝔸) (m₁' : Mem), V ≤ V' → le m m' →
    R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
    R.MR.ActStep (⟨k, (v, V')⟩ : (S.withView 𝔸).Act) m' B (b, V₁') m₁' →
    ∃ V₁ m₁, R.MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V₁) m₁ ∧ V₁ ≤ V₁' ∧
      le m₁ m₁'

namespace MsgOrder

variable {R : Over M Mem} (L : R.MsgOrder) {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

/-- The view `V'` and the part `q'` are above `V` and `q`: a larger view, a larger memory with the
same tokens, and `V'` is current for `q'`. -/
def Up (V V' : RA.View 𝔸) (q q' : Part 𝔸 Mem Fml) : Prop :=
  V ≤ V' ∧ L.le q.1 q'.1 ∧ q.2 = q'.2 ∧ R.Cur V' q'.1

omit [Nominal 𝔸 Fml] in
/-- A part is above itself at a larger view that is current for it. -/
theorem up_refl {V V' : RA.View 𝔸} (hV : V ≤ V') {q : Part 𝔸 Mem Fml} (hc : R.Cur V' q.1) :
    L.Up V V' q q :=
  ⟨hV, L.refl q.1, rfl, hc⟩

theorem part_split {a b p p' : Part 𝔸 Mem Fml} (hle : L.le p.1 p'.1) (htok : p.2 = p'.2)
    (hj : Join a b p) :
    ∃ a' b' : Part 𝔸 Mem Fml, Join a' b' p' ∧ (L.le a.1 a'.1 ∧ a.2 = a'.2) ∧
      (L.le b.1 b'.1 ∧ b.2 = b'.2) := by
  obtain ⟨am, bm, hjm, ha, hb⟩ := L.split hle hj.1
  exact ⟨(am, a.2), (bm, b.2), ⟨hjm, htok ▸ hj.2⟩, ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩

theorem part_join {a a' b p' : Part 𝔸 Mem Fml} (hle : L.le a.1 a'.1) (htok : a.2 = a'.2)
    (hj : Join a' b p') : ∃ p : Part 𝔸 Mem Fml, Join a b p ∧ L.le p.1 p'.1 ∧ p.2 = p'.2 := by
  obtain ⟨pm, hjm, hp⟩ := L.join hle hj.1
  exact ⟨(pm, p'.2), ⟨hjm, htok ▸ hj.2⟩, hp, rfl⟩

omit [Nominal 𝔸 Fml] in
/-- Only a part of tokens is above a part of tokens. -/
theorem tok_eq {t t' : Part 𝔸 Mem Fml} (ht : t.1 = emp) (hle : L.le t.1 t'.1)
    (htok : t.2 = t'.2) : t' = t :=
  Prod.ext ((L.le_emp (ht ▸ hle)).trans ht.symm) htok.symm

end MsgOrder

end Over

end RAV

end SSA
