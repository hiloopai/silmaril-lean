module

public import Silmaril.SSA.BasePreservation.FoldLoop.Defs
public import Silmaril.SSA.BasePreservation.FixBeta.Thms
public import Silmaril.SSA.BasePreservation.Tightening.Thms
import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Context

/-!
# S7 · Fold a loop and reverse contextual β

New proofs for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-fold-loop.md` and
`NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.BasePreservation.FoldLoop
open Ref Nom SSA.Std BaseStructure BaseStructure.Standard FixBeta Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {L : LTyR (model N) Γ l} {M X : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}

local notation "E" => HeapTypicality.effects N

/-! ## Arbitrary contracts and equation tables -/

/-- Collect the invariants of a regular loop proof into one, including under hidden variables. -/
theorem of_loop (d : On S E Regular (.lab m L (.fix s t) M)) : Ranked S m L s t M :=
  Proofs.of_loop d

/-- Combine two invariant checks. In total mode the new order is a well-founded sum. -/
theorem Ranked.merge (d : Ranked S m L s t X) (e : Ranked S m L s t M) :
    Ranked S m L s t (X.meet M) :=
  Proofs.merge d e

/-- Add a first round whose back edges enter an already ranked domain. -/
theorem Ranked.prepend {K : LTyR (model N) Γ i} (d : Ranked S m L s t X)
    (a : Bare S m L s K) (b : Bare S m (.prod K X) t M) : Ranked S m L s t M :=
  Proofs.prepend d a b

/-- Hide a parameter after checking both terms in the extended context. -/
theorem Ranked.close {A : sig.Ty} {Y : LTyR (model N) (A :: Γ) k}
    (d : Ranked S m L.wk s.wk t.wk Y) : Ranked S m L s t Y.ex :=
  Proofs.close d

/-- Check the ranked domain with the base rules. The erased typing omits replacement. -/
theorem Ranked.check (d : Ranked S m L s t M) : Bare S m L (.fix s t) M :=
  Proofs.check d

/-- Infer a single invariant from one unfolding, allowing both effect transfers. -/
theorem of_unfold (d : On S E NoInv (.lab m L (unfoldOnce s t) M)) : Ranked S m L s t M :=
  Proofs.of_unfold d

/-- A ranked domain and any partial proof of the unfolding suffice to restore every grade. -/
theorem Ranked.fold (c : Ranked S m L s t M) (d : Der S E (.lab .part L (unfoldOnce s t) M)) :
    Der S E (.lab m L (.fix s t) M) ∧ Der S E (.eqLab L (.fix s t) (unfoldOnce s t) M) :=
  Proofs.of_ranked c d

/-- Reverse fix β in either mode. The source typing may use every rule except `roInv`. -/
theorem fold (d : On S E NoInv (.lab m L (unfoldOnce s t) M)) :
    Der S E (.lab m L (.fix s t) M) ∧ Der S E (.eqLab L (.fix s t) (unfoldOnce s t) M) :=
  Proofs.fold d

/-! ## Original heap contracts, arbitrary base derivations -/

/-- For root folding only the unfolding must be embedded. -/
theorem real_fold {u : Lbl sig Γ l k} (eq : unfoldOnce s t = embed (model N) u)
    (d : Proven (.lab m L (unfoldOnce s t) M)) :
    Proven (.lab m L (.fix s t) M) ∧ Proven (.eqLab L (.fix s t) (unfoldOnce s t) M) :=
  Proofs.real_fold eq d

variable {u : Reg sig Γ l} {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε : Fx}
  {v : Lbl sig Γ l k} {w : RTm (model N) Γ l (.lab k)}

/-- Reverse any pass of disjoint β contractions in an embedded region. -/
theorem expand_reg (c : Contract (embed (model N) u) r) (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (embed (model N) u) P ε) ∧ Proven (.eqReg L r (embed (model N) u) P) :=
  Proofs.expand_reg c d

/-- Reverse any such pass in an embedded label, including inside total loop bodies. -/
theorem expand_lab (c : Contract (embed (model N) v) w) (d : Proven (.lab m L w M)) :
    Proven (.lab m L (embed (model N) v) M) ∧ Proven (.eqLab L w (embed (model N) v) M) :=
  Proofs.expand_lab c d

/-- The region typing is unchanged in either direction, even with active invariants. -/
theorem reg_iff (c : Contract (embed (model N) u) r) :
    Proven (.reg m L (embed (model N) u) P ε) ↔ Proven (.reg m L r P ε) :=
  ⟨fun d => (Tightening.contract_reg c d).1, fun d => (expand_reg c d).1⟩

/-- The label typing is unchanged in either direction with all entry and exit promises. -/
theorem lab_iff (c : Contract (embed (model N) v) w) :
    Proven (.lab m L (embed (model N) v) M) ↔ Proven (.lab m L w M) :=
  ⟨fun d => (Tightening.contract_lab c d).1, fun d => (expand_lab c d).1⟩

end SSA.BasePreservation.FoldLoop
