module

import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-! Public clients for stage 2, row 7 of Neel Krishnaswami's pool order. -/

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.RunCong.Closed
open scoped SSA.ProdAlg

section Framed

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A} {h f w : W}
  {c d : SSA.Tree (thrSigF A F S).R X}

-- P6 needs neither W1 nor support bounds on the frame.
example (e : M.Equivariant) (i : M.NoInvent) (i0 : ∀ a w, M.step a w ≠ some ∅)
    (le : LeRet M sem D c d (h, emp)) (j : Join h f w) :
    OutLe (M.withSched.outPlus (run (St.init c.forget)) w)
      (M.withSched.outPlus (run (St.init d.forget)) w) :=
  LeRet.outPlus_closed_runs e i i0 le j

-- P5 keeps D under W1, even when the frame names are outside D.
example (e : M.Equivariant) (w1 : NomSepAlg.W1 A W) (i0 : ∀ a w, M.step a w ≠ some ∅)
    {Q : Finset A → Set (X × Part A W F)} (hv : ValidRuns M sem Q (fun _ => ∅) D c (h, emp))
    (j : Join h f w) {t : A} (ht : t ∈ D) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      some (closedPlus M sem t (f, emp) D (Cfg.closed t c (h, emp))) :=
  hv.outPlus_of_join e w1 i0 j ht

end Framed

open SSA.Refinement.NaturalOrder.N6

example (l : ℕ) :
    let w := Heap.single l (Val.num 0)
    ¬ SafeRetRev (Std.modelD16 ℕ).Mt Std.Fml.sem {l} (program l) (Refinement.Outbox.N5.part l (.num 0)) ∧
      (Std.modelD16 ℕ).Mt.withSched.outPlus (run (St.init (program l).forget)) w =
        some {some (some (Res.mk ∅ (PUnit.unit, w)))} :=
  ⟨not_safe, Examples.n6_outPlus (join_emp _)⟩

#print axioms SSA.Pool.RelRuns.iff_related
#print axioms SSA.Pool.ValidRuns.outPlus_of_join
#print axioms SSA.Pool.EquivRet.outPlus_closed_runs
#print axioms SSA.RunCong.Closed.Examples.without_I0
#print axioms SSA.RunCong.Closed.TokenNames.not_valid_here
