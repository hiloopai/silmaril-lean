module

public import Silmaril.SSA.RunCong.Closed.Adequacy.Thms
import Silmaril.Proofs.SSA.RunCong.Closed.Names

/-! Keeping the original reservation in Krishnaswami’s closed pool test. -/

public section

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {s D : Finset A} {w : W} {t : A}
  {c d : Tree (thrSigF A F S).R X} {p g : Part A W F} {τ : Tok A F}

/-- Names already present in the machine state need not also be in the
initial reservation. The first step avoids them and learns them. -/
theorem RelRuns.of_whole (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W)
    (hv : ValidRuns M sem Q (fun _ => ∅) D c p)
    (fit : FitsAt sem (Cfg.closed t c p) g (w, τ)) (ids : τ.2.2.dom ⊆ D) (ht : t ∈ D)
    (hp : supp p ⊆ D ∪ supp w) (hg : supp g ⊆ D ∪ supp w) :
    RelRuns M sem Q t g D (St.init c.forget) w (Cfg.closed t c p) :=
  RunCong.Closed.Proofs.initial eqv w1 hv fit ids ht hp hg

/-- For a token-free closed input, W1 covers both sets of state names.
The only extra name required in D is the main thread id. -/
theorem RelRuns.of_join (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W) {h f : W}
    (hv : ValidRuns M sem Q (fun _ => ∅) D c (h, emp)) (hj : Join h f w) (ht : t ∈ D) :
    RelRuns M sem Q t (f, emp) D (St.init c.forget) w (Cfg.closed t c (h, emp)) :=
  RunCong.Closed.Proofs.of_join eqv w1 hv hj ht

/-- (P5) in any compatible frame, at the original name set.
The nominal exit uses the actual run binders and needs no NoInvent law. -/
theorem ValidRuns.outPlus_of_join (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) {h f : W}
    (hv : ValidRuns M sem Q (fun _ => ∅) D c (h, emp)) (hj : Join h f w) (ht : t ∈ D) :
    M.withSched.outPlus (run (St.init c.forget)) w =
      some (closedPlus M sem t (f, emp) D (Cfg.closed t c (h, emp))) :=
  (RelRuns.of_join eqv w1 hv hj ht).outPlus eqv h0

end SSA.Pool
