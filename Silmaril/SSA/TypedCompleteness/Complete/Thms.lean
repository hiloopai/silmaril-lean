module

public import Silmaril.SSA.TypedCompleteness.Complete.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Theorem
import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Example

/-!
# Typed C2 in Neel Krishnaswami's sequential assertion calculus

New proofs for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`. The typing premises matter at
arbitrary refinements on unbounded inputs. No region axioms are added.
-/

public section

namespace SSA.TypedCompleteness.Complete

open Nom Ref SSA.Std HeapTypicality
open Reserve (Prepared)
open Silmaril.SSA.AssertionCompleteness (realize heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {P : Assn (model N) Γ}
  {l : sig.LTy} {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {ε δ : Fx}

/-- Typed C2 for the original real syntax, arbitrary refined exit trees
and arbitrary owned heaps. No bound on surviving private names. -/
theorem typedC2 : TypedC2 N := Proofs.typedC2

/-- Soundness and completeness at the given contract. The two actual
partial typings may have different effects. -/
theorem typed_iff (hr : heapStraight r) (hs : heapStraight s)
    (tr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ)) :
    EqReg L (realize (model N) r) (realize (model N) s) P ↔
      Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  Proofs.typed_iff hr hs tr ts

/-- With both typings, comparing nominal outcomes on the admitted owned
heaps alone is necessary and sufficient for derivability. -/
theorem bare_iff (hr : heapStraight r) (hs : heapStraight s)
    (tr : Der (specs N) (effects N) (.reg .part L (realize (model N) r) P ε))
    (ts : Der (specs N) (effects N) (.reg .part L (realize (model N) s) P δ)) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) ↔
      ∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w :=
  Proofs.bare_iff hr hs tr ts

variable {A : sig.Ty} {t u : RTm (model N) Γ (.arr A) .reg} {d n e m : ℕ}

/-- At a permissive exit, bare safety of one direct block and bare
outcome equality suffice. No supplied typings or input bound. -/
theorem permissive_iff (ht : Block A d n t) (hu : Block A e m u) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) t u P) ↔
      ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (t.den γ) w ∧
        (model N).M.out (t.den γ) w = (model N).M.out (u.den γ) w :=
  Proofs.permissive_iff ht hu

/-- At arbitrary refined exits, a uniform input size bound suffices
for direct blocks without separate typings. See `named_iff_bounded`. -/
theorem named_iff (ht : Block A d n t) (hu : Block A e m u) (hp : Named P)
    {L : LTyR (model N) Γ (.arr A)} :
    EqReg L t u P ↔ Der (specs N) (effects N) (.eqReg L t u P) :=
  Proofs.named_iff ht hu hp

/-- A linked pair of cells can be built in either order. One order
uses a dependent initializer, the other a later write. -/
theorem linked (P : Assn (model N) Γ) :
    Der (specs N) (effects N) (.eqReg (.arr (.base SBase.loc : sig.Ty) .top .one)
      (realize (model N) nodeFirst) (realize (model N) headFirst) P) :=
  Proofs.linked P

/-! ## Comparing concrete representatives -/

variable {γ : (model N).env Γ} {w q : Heap N} {a : (model N).ty A} {B C D : Finset N}

/-- Equal numbers of binders allow a permutation to match all of them
even if some do not occur in the results. It also fixes the protected names. -/
theorem align {X : Type} [Nominal N X] {a b : X} (hc : B.card = C.card)
    (eq : Res.mk B a = Res.mk C b) (hb : Disjoint B D) (hd : Disjoint C D) :
    ∃ π : FinPerm N, π • a = b ∧ B.map π.toEmbedding = C ∧ ∀ x ∈ D, π x = x :=
  Proofs.align hc eq hb hd

/-- The chosen addresses are distinct and avoid the whole initial support. -/
theorem Path.size (h : Path A n t γ w B a q) :
    Disjoint B (supp γ ∪ supp w) ∧ B.card = n :=
  Proofs.size h

/-- A path denotes a safe execution in the original machine. -/
theorem Path.run (h : Path A n t γ w B a q) :
    ¬ (model N).M.Faults (t.den γ) w ∧ (model N).M.Exits (t.den γ) w B a q :=
  Proofs.run h

/-- Compare unframed executions of two programs with the same number
of reservations. No exactness or uniform permutation hypothesis. -/
theorem together_iff (ht : Prepared A n t) (hu : Prepared A n u) :
    Together n t u γ w ↔ ¬ (model N).M.Faults (t.den γ) w ∧
      (model N).M.out (t.den γ) w = (model N).M.out (u.den γ) w :=
  Proofs.together_iff ht hu

/-- Construct a single original derivation from existential choices
of matching executions that can vary across all admitted inputs. -/
theorem of_together (ht : Prepared A n t) (hu : Prepared A n u)
    (h : ∀ γ w, w ∈ P.sat γ → Together n t u γ w) :
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) t u P) :=
  (permissive_iff ht.block.choose_spec hu.block.choose_spec).mpr
    (fun γ w hw => (together_iff ht hu).mp (h γ w hw))

end SSA.TypedCompleteness.Complete
