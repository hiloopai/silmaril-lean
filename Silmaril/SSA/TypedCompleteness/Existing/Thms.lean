module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Existing.WriteFree

/-!
# Completeness for loop-free programs on existing cells

New Silmaril proofs for Neel Krishnaswami's *ssa-v2*, §6.4 of
`notes/lab-assertions.md`. See [the guide](README.md).
-/

public section

namespace SSA.TypedCompleteness.Existing

open Nom SepAlg Ref SSA.Std HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize heapStraight fragment)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

/-- On the C2 fragment the only additional exclusion is allocation. -/
theorem existing_iff : existing r ↔ heapStraight r ∧ fragment True (fun f => f ≠ SEOp.alloc) r :=
  Proofs.existing_iff r

theorem existing_ren {p : sig.CTy} {t : LTm sig Γ l p} {Δ : Ctx sig}
    (ht : existing t) (ρ : Ren Γ Δ) : existing (t.ren ρ) :=
  Proofs.existing_ren ht ρ

/-- A safe execution has a footprint at most the size of a syntactic path.
The input heap itself can be arbitrarily large. -/
theorem footprint (hr : existing r) (γ : (model N).env Γ)
    (w : Heap N) (hs : ¬ (model N).M.Faults ((realize (model N) r).den γ) w) :
    ∃ D a u, D.card ≤ visits r ∧ Replays ((realize (model N) r).den γ) w D a u :=
  Proofs.footprint hr γ w hs

/-- Two agreeing executions have a shared bounded input and output
remainder. The small input need not satisfy the original precondition. -/
theorem shared_core {A : sig.Ty} {r s : Reg sig Γ (.arr A)}
    (hr : existing r) (hs : existing s) {γ : (model N).env Γ}
    {w u : Heap N} {a : (model N).ty A}
    (hx : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u)
    (hy : (model N).M.Exits ((realize (model N) s).den γ) w ∅ a u) :
    ∃ h g q, Join h g w ∧ h.dom.card ≤ visits r + visits s ∧ Join q g u ∧
      (model N).M.Exits ((realize (model N) r).den γ) h ∅ a q ∧
      (model N).M.Exits ((realize (model N) s).den γ) h ∅ a q :=
  Proofs.shared_core hr hs hx hy

/-- One successful unframed run on each input suffices. At identity
exits the derivation certifies determinism and nonblocking. -/
theorem total_of_returns (hr : existing r)
    (h : ∀ γ w, w ∈ P.sat γ → Returns L γ ((realize (model N) r).den γ) w) :
    Der (specs N) (effects N) (.reg .tot (L.set .one) (realize (model N) r) P Fx.detNb) :=
  Proofs.total_of_returns hr h

theorem total_of_typ (hr : existing r) (ht : TypReg L (realize (model N) r) P) :
    Der (specs N) (effects N) (.reg .tot (L.set .one) (realize (model N) r) P Fx.detNb) :=
  Proofs.total_of_typ hr ht

/-- Keep the original exit effects by weakening the region effect. -/
theorem typing_iff (hr : existing r) :
    TypReg L (realize (model N) r) P ↔
      Der (specs N) (effects N) (.reg .tot L (realize (model N) r) P Fx.none) :=
  Proofs.typing_iff hr

/-- The pinned one-name replacement at the given real term. This lemma
also permits allocation and recursion if the stated total typing exists. -/
theorem replace_real {A : sig.Ty} {r : Reg sig Γ (.arr A)} {C : Assn (model N) Γ}
    {U : Assn (model N) (A :: Γ)} {Q : Assn (model N) (A :: .base .loc :: Γ)}
    (hc : Exact C) (hq : NoChoice Q)
    (hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a)) {ε : Fx} (hnb : ε.nb)
    (d : Der (specs N) (effects N) (.reg .tot
      (.arr A ((Q.ren Ren.swap).and Assn.fresh₂).ex .one) (realize (model N) r) C ε)) :
    Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (RTm.specTm C Q) C) :=
  Proofs.replace_real hc hq hu hnb d

/-- One common successful exit per owned input gives an original derivation. -/
theorem derive (hr : existing r) (hs : existing s) (h : Common L r s P) :
    Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  Proofs.derive hr hs h

/-- In this fragment existential comparison on bare heaps characterizes
universal semantic equality, including safety, in every frame. -/
theorem common_iff (hr : existing r) (hs : existing s) :
    Common L r s P ↔ EqReg L (realize (model N) r) (realize (model N) s) P :=
  ⟨fun h => Proofs.sound (derive hr hs h), Proofs.common_of_valid hr hs⟩

/-- Unrestricted C2 for reads, writes and frees. Neither endpoint needs
a prior typing. No bound or closure condition is imposed on the assertions. -/
theorem equation_iff (hr : existing r) (hs : existing s) :
    EqReg L (realize (model N) r) (realize (model N) s) P ↔
      Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) :=
  ⟨fun h => derive hr hs ((common_iff hr hs).mpr h), fun h => Proofs.sound h⟩

/-- Remove a store immediately before freeing the same cell. Any
allocation-free continuation may follow, with any refined exit tree. -/
theorem write_free (x : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (hr : existing r)
    (ok : ∀ γ w, w ∈ P.sat γ → (model N).val x γ ∈ w.dom ∧
      Returns L γ ((realize (model N) r).den γ) (w.erase ((model N).val x γ))) :
    let s : Reg sig Γ l := .op .free x r.wk
    Der (specs N) (effects N) (.eqReg L
      (realize (model N) (.op .write (.pair x v) s.wk)) (realize (model N) s) P) :=
  Proofs.write_free x v hr ok

/-- Exact remaining counterexample search. It suffices to take an
allocating left term, one exit, equal weak typing effects and a comparison
on bare heaps. The allocation occurrence may be unreachable. -/
theorem failure_iff : ¬ TypedC2 N ↔
    ∃ (Γ : Ctx sig) (A : sig.Ty) (U : Assn (model N) (A :: Γ)) (P : Assn (model N) Γ)
      (r s : Reg sig Γ (.arr A)),
      heapStraight r ∧ heapStraight s ∧ ¬ existing r ∧
      Der (specs N) (effects N) (.reg .part (.arr A U .one) (realize (model N) r) P Fx.none) ∧
      Der (specs N) (effects N) (.reg .part (.arr A U .one) (realize (model N) s) P Fx.none) ∧
      (∀ γ w, w ∈ P.sat γ →
        (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w) ∧
      ¬ Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (realize (model N) s) P) :=
  Proofs.failure_iff

end SSA.TypedCompleteness.Existing
