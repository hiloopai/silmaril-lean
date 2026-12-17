module

import Silmaril.SSA.RunEffects.ChildStop.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Blocking.Thms

/-! Apply Neel Krishnaswami's fork rule to a child followed by a stop.
The last two examples use the machine from the §7.10 (L10) counterexample. -/

namespace SSA

open Nom Pool SepAlg
open scoped ProdAlg

-- Discharge the child branch at the new thread ID. The child can
-- return a different type from the parent before it stops.
example {A W F X Y : Type} [DecidableEq A] [Infinite A] {S : ActSig}
    [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
    (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {D : Finset A} {Sp : Finset A → Set (Part A W F)} {p : Part A W F} {P Qf : F}
    {c : Tree (thrSigF A F S).R X}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF A F S).R Y}
    (child : κ (Sum.inr PUnit.unit) = c.bind fun _ => Tree.stopT)
    (checked : ∀ pc ∈ sem P,
      ValidRuns M sem (fun _ => {xr | xr.2 ∈ sem Qf}) (fun _ => ∅) D c pc ∧
        NbR M sem (fun _ => ∅) D c pc)
    (node : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (parent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem (fun _ => Set.univ) Sp (insert a D) (κ (Sum.inl a)) pp' ∧
        NbR M sem Sp (insert a D) (κ (Sum.inl a)) pp') :
    NbR M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p := by
  refine SSA.SC.Pool.NbR.fork hW hM hE hI hsem node ?_ parent
  intro a _ pc _ hp _
  rw [child]
  obtain ⟨hv, hn⟩ := checked pc hp
  exact SSA.SC.Pool.NbR.child_stop hW hM hE hI hsem (hv.mono (Finset.subset_insert a D))
    (hn.mono (Finset.subset_insert a D)) (fun _ _ _ _ _ mem => mem)

open RunEffects.Blocking

example (D : Finset ℕ) (p : Part ℕ (Heap ℕ) PUnit) :
    NbR machine sem (fun _ => {p}) D (Tree.stopT : Tree (thrSigF ℕ PUnit sig).R ℕ) p :=
  SSA.SC.Pool.NbR.stop (SSA.SC.Pool.ValidRuns.stopT (Post := fun _ => ∅) (fun _ _ => rfl))

-- The post always admits p. Once one name is known it admits only p.
-- Other machine operations can block. This program returns and stops.
example (p : Part ℕ (Heap ℕ) PUnit) :
    let Sp := fun K : Finset ℕ => {r | r = p ∨ K = ∅}
    let c := (Tree.ret PUnit.unit : Tree (thrSigF ℕ PUnit sig).R PUnit).bind
      fun _ => (Tree.stopT : Tree (thrSigF ℕ PUnit sig).R ℕ)
    ValidRuns machine sem (fun _ => ∅) Sp ∅ c p ∧ NbR machine sem Sp ∅ c p := by
  intro Sp c
  have v : ValidRuns machine sem (fun _ => {xr | xr.2 = p}) Sp ∅ (Tree.ret PUnit.unit) p :=
    ValidRuns.ret (Tree.supports_ret_iff.mpr fun _ _ => rfl) (fun _ _ => rfl)
  exact SSA.SC.Pool.NbR.bind_stop Heap.w1 (fun a => (localAct a).persAct) equivariant noInvent
    (fun _ _ _ h => False.elim h) v (NbR.ret Sp ∅ PUnit.unit p) (fun _ => Set.Subset.rfl)
    (fun _ _ _ _ _ eq _ _ => Or.inl eq)

end SSA
