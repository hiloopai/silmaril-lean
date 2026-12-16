module

public import Silmaril.SSA.Refinement.NoFault.Split.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Replace

/-! P3 for **Neel Krishnaswami**’s *ssa-v2*, `notes/concurrent/refinement.md` §4.11.
Adapts Silmaril’s tested replacement proof to his proposed run invariant.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hM hE hI hsem in
/-- P3 for the four old observations. Only the original **pool** must be
fault-free. The replacement tree must be supported by the start names. -/
theorem replace_four (h : ShowsLeS M sem Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hg : Free M sem E (D, σ, q)) (hc' : Supports (↑D : Set A) c')
    (ho : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t c' p) q :=
  Proofs.replace_four hW hM hE hI hsem h hd ht hk hfit hg hc' ho

include hW hM hE hI hsem in
/-- P3 for tests factoring through a split. Require (R-f) of **both**
whole pools beside this observer. No nodewise safety hypothesis. -/
theorem Order.replace (hf : Factors tests) (h : NoFault.Order M sem tests Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hg : Free M sem E (D, σ, q)) (hg' : Free M sem E (D, σ.setThr t c' p, q))
    (ho : StopOk sem Sp (σ.tok.val t)) :
    PoolOrder M sem tests E D σ (σ.setThr t c' p) q :=
  Proofs.replace hW hM hE hI hsem hf h hd ht hk hfit hg hg' ho

include hW hM hE hI hsem in
/-- Specialization to Neel Krishnaswami's joint stuck observation. -/
theorem LeS.replace (h : NoFault.LeS M sem Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hg : Free M sem E (D, σ, q)) (hg' : Free M sem E (D, σ.setThr t c' p, q))
    (ho : StopOk sem Sp (σ.tok.val t)) :
    PoolOrder M sem {dead} E D σ (σ.setThr t c' p) q :=
  Order.replace hW hM hE hI hsem dead_laws.1 h hd ht hk hfit hg hg' ho

end SSA.Refinement.NoFault
