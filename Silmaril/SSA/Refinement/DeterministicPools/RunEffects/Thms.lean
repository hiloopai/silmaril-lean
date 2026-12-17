module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Output

/-!
# An exit of the base bound from totality of the lower term

This variant of `finish` supports Neel Krishnaswami's decision 71.
Only the lower program is known total. A fitting start is essential.
-/

public section

namespace SSA.Refinement.DeterministicPools

open Nom Pool
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F} {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

theorem exit_of_lower_total (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s c p) (le : ShowsLeS M sem Sp s c b.thrF p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) : ∃ B x w, M.Exits b p.1 B x w :=
  let ⟨_, _, _, empty, _, up⟩ := Proofs.common_end le total sub st ok fit
  let ⟨x, w, _, _, seg⟩ := Proofs.finish_shape up empty rfl
  let ⟨B, _, out⟩ := Proofs.output hw hp hi hs st (hb.mono sub) (fits_one_iff.mp fit) nf seg
  ⟨B, x, w, out.exit⟩

end SSA.Refinement.DeterministicPools
