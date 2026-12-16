module

public import Silmaril.SSA.Refinement.Outer.Segment.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Progress

/-!
# Nonblocking lower programs and the fifth observation

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.Outer

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X}

variable (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
  (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

include h0 in
/-- All reachable live non-bottom pools have a transition, even with forked children. -/
theorem not_stuck_of_nb {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p)
    {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {K : Finset 𝔸}
    {q q' : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (sub : D ⊆ K) (st : Start E K T t p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ¬ StuckAt M sem E K (Cfg.one T t c p o) q q' :=
  Proofs.not_stuck_of_nb h0 hs nb sub st ok fit

include h0 in
/-- Add the deadlock comparison to a four-clause order with a nonblocking lower program. -/
theorem five_of_nb {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p)
    (le : Pool.LeSRev M sem Sp D c d p) : NoFault.LeS M sem Sp D c d p :=
  Proofs.five_of_nb h0 nb le

include hW hE hI hP hsem h0 in
/-- The released four tests and a nonblocking lower program give both
orders, including the fifth test, below a deterministic terminating cut. -/
theorem equiv_of_four {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hp : supp p.1 ⊆ D) (le : Pool.LeSRev M sem Sp D d c p)
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D d p)
    (det : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (ends : M.EndsIn (fun _ => Set.univ) D c p.1) (nd : ¬ M.Diverges (Tree.cut c) p.1) :
    NoFault.EquivS M sem Sp D d c p :=
  have h := five_of_nb h0 nb le
  ⟨h, reverse hW hE hI hP hsem h0 hp le.safe' det ends nd h⟩

include hW hE hI hP hsem h0 in
/-- At a return type the deterministic generators permit only returns
at the end of the cut. Neither machine tree need be syntactically a lift. -/
theorem runs_of_four {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hp : supp p.1 ⊆ D) (le : Pool.LeRev M sem D d c p)
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q (fun _ => ∅) D d p)
    (det : M.PiSafeRev sem M.psiDet (thrGen .det) Q' (fun _ => ∅) D c p)
    (nd : ¬ M.Diverges (Tree.cut c) p.1) :
    Pool.EquivRet M sem D d c p :=
  Proofs.runs_of_four hW hE hI hP hsem h0 hp le nb det nd

end SSA.Refinement.Outer
