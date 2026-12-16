module

import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/-! Silmaril clients of Neel Krishnaswami’s pool validity and H2 at `6e048a65`. -/

open SSA Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

-- Fixed posts are monotone. A thread with empty stop post cannot be at a live stop.
example (Q : Set (X × Part 𝔸 W Fml))
    (h : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D c p) :
    SC.Pool.ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c p :=
  h.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

-- Check the stop part before any stop step, using the zero-length run.
example {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml} {o : Option Fml}
    (h : SC.Pool.ValidRuns M sem Q Sp D c p)
    (hs : Pool.Start E D T t p o q) (ho : Pool.StopOk sem Sp o)
    (hf : Pool.Fits sem (Pool.Cfg.one T t c p o) (E.part q))
    (hc : c = SSA.Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) : p ∈ Sp D := by
  subst c
  exact (h.runs E D q t T o (by rfl) hs ho hf D _ q (.refl _)).stop κ p
    (FMap.val_single_self _ _)
