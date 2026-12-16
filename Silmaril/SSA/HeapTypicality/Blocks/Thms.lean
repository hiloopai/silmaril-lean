module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Local
import Silmaril.Proofs.SSA.HeapTypicality.Graph
import Silmaril.Proofs.SSA.HeapTypicality.Normalize
import Silmaril.Proofs.SSA.HeapTypicality.Limit
import Silmaril.Proofs.SSA.HeapTypicality.Named

/-!
# Loop-free heap equations with a single exit

New proofs for Neel Krishnaswami's C2. No instance equations are added
to `Std.specs`. The effect algebra uses the standard predicate table.
-/

public section

namespace SSA.HeapTypicality

open Nom Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)} {φ : Fx}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ}

open Silmaril.SSA.AssertionCompleteness in
/-- Blocks really are programs of the loop-free heap fragment of C2. -/
theorem Block.real (h : Block A d n r) :
    ∃ t : Reg sig Γ (.arr A), heapStraight t ∧ realize (model N) t = r :=
  Proofs.real_block h

theorem Exact.named (h : Exact P) : Named P :=
  ⟨.unit, P.wk, fun γ => h γ.1, Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨PUnit.unit, hw⟩⟩⟩

/-- The pinned ghost sorts can name any bounded heap. Conversely, each
sort has a finite uniform bound on the size of its name support. -/
theorem named_iff_bounded : Named P ↔ ∃ k, ∀ γ w, w ∈ P.sat γ → w.dom.card ≤ k :=
  ⟨Proofs.named_bounded, fun ⟨k, h⟩ => Proofs.bounded_named k h⟩

/-- For any allocation bound, partial correctness on the bare heap
already gives a total, deterministic, nonblocking derivation. -/
theorem block_total (hr : Block A d n r) (hp : Named P) (ok : LocalPost n r P U) :
    Der (specs N) (effects N) (.reg .tot (.arr A U .one) r P Fx.detNb) :=
  Proofs.named_total hr hp ok

theorem local_iff_typ (hr : Block A d n r) (hp : Named P) :
    LocalPost n r P U ↔ TypReg (.arr A U φ) r P :=
  ⟨fun h γ => ((Proofs.sound (block_total hr hp h)) γ).1.1, Proofs.local_of_typ⟩

/-- The live-name premise is automatic for zero or one allocation per branch. -/
theorem oneLive_of_le (h : n ≤ 1) : OneLive n r P :=
  fun _ _ _ _ _ _ _ _ hc => (Finset.card_le_card Finset.inter_subset_left).trans (hc.trans h)

/-- The normal form consumes P, generates one name, then produces the heap
and return value given by the functional graph of the block. -/
theorem normalize (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : OneLive n r P) (φ : Fx) :
    ∃ Q : Assn (model N) (A :: .base .loc :: Γ), NoChoice Q ∧
      (∀ γ y a u, u ∈ Q.sat ((γ, y), a) ↔ Graph r P U γ y a u) ∧
      Der (specs N) (effects N) (.eqReg (.arr A U φ) r (RTm.specTm P Q) P) :=
  Proofs.normalize hr hp ok hb φ

/-- Necessity holds even outside the block fragment and for every exiting run. -/
theorem necessary {Q : Assn (model N) (A :: .base .loc :: Γ)}
    (hp : Exact P) (hq : NoChoice Q) (ha : AgreeReg r (RTm.specTm P Q) P)
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ)
    {B : Finset N} {a : (model N).ty A} {u : Heap N}
    (hx : (model N).M.Exits (r.den γ) w B a u) : (B ∩ supp (a, u)).card ≤ 1 :=
  Proofs.necessary hp hq ha hw hx

theorem normalizable_iff (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) :
    (∃ Q : Assn (model N) (A :: .base .loc :: Γ), NoChoice Q ∧
      Der (specs N) (effects N) (.eqReg (.arr A U φ) r (RTm.specTm P Q) P)) ↔ OneLive n r P :=
  ⟨fun ⟨_, hq, he⟩ _ _ hw _ _ _ hx _ _ => necessary hp hq (Proofs.sound he).2.2 hw hx,
    fun hb => let ⟨q, hq, _, he⟩ := normalize hr hp ok hb φ; ⟨q, hq, he⟩⟩

/-- Only the left-hand program needs a postcondition and a live-name bound.
Compare outcomes only on the bare heaps in P. The right-hand program may
allocate arbitrarily many times. -/
theorem complete (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P)
    (hb : OneLive n r P) (ok : LocalPost n r P U)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.named_complete hr hs hp hb ok ha

/-- C2 on blocks. No extra equational oracle for actions is needed. -/
theorem equation_iff (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P)
    (hb : OneLive n r P) :
    EqReg (.arr A U φ) r s P ↔ Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  ⟨fun h => complete hr hs hp hb (Proofs.local_of_typ h.1.typ)
      (fun γ w hw => h.2.2 γ w hw _ _ (SepAlg.join_emp w)), fun h => Proofs.sound h⟩

end SSA.HeapTypicality
