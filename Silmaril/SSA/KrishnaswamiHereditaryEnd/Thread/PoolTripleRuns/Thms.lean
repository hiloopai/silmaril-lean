module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTripleRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTripleRuns.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **The partial triple of the scheduler, from validity on runs.**  Let the closed tree `c` be
valid on runs with the part `(h, ∅)`, for each `h` of `Pre`, knowing the names of `h` or more, for
`𝒬` at `ret` and for a thread that does not stop.  Then the scheduler on `c` has the triple from
`Pre` to `plus 𝒬`: from a state `h · g`, no run faults, and at an exit the main thread has a part
of `𝒬`, with `g` kept. -/
theorem validRuns_run_triple (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSigF 𝔸 Fml S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) :
    M.withSched.Triple (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) :=
  proof_validRuns_run_triple hE hI hW1 h𝒬 H

section More

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- A state whose names are known, and the same state with the names `D'` known besides. -/
theorem moreRel_start (hK : Known E D σ q) (D' : Finset 𝔸) :
    MoreRel E D D' (D, σ, q) (D ∪ D', σ, q) :=
  proof_moreRel_start hK D'

/-- **A divergence, with more names known.**  If the pool, beside an environment with names, from
a state whose names are known, diverges at the state `q'` of the environment, then with the names
`D'` known besides it diverges at `q'` renamed, by a permutation that fixes the names known. -/
theorem DivAt.more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (D' : Finset 𝔸) {q' : E.Q} (h : DivAt M sem E D σ q q') :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ DivAt M sem E (D ∪ D') σ q (π • q') :=
  DivAt.proof_more hW hE hsem hK D' h

/-- **A stuck state, with more names known.**  If the pool, beside an environment with names, from
a state whose names are known, is stuck at the state `q'` of the environment, then with the names
`D'` known besides it is stuck at `q'` renamed, by a permutation that fixes the names known. -/
theorem StuckAt.more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (D' : Finset 𝔸) {q' : E.Q} (h : StuckAt M sem E D σ q q') :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ StuckAt M sem E (D ∪ D') σ q (π • q') :=
  StuckAt.proof_more hW hE hsem hK D' h

end More

/-- **A divergence beside the environment that does not move, with more names known.** -/
theorem divAt_still_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (D' : Finset 𝔸)
    (h : DivAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit) :
    DivAt M sem (SSA.Pool.Env.still X g) (D ∪ D') σ PUnit.unit PUnit.unit :=
  proof_divAt_still_more hW hE hsem hK D' h

/-- **A stuck state beside the environment that does not move, with more names known.** -/
theorem stuckAt_still_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hK : Known (SSA.Pool.Env.still X g) D σ PUnit.unit) (D' : Finset 𝔸)
    (h : StuckAt M sem (SSA.Pool.Env.still X g) D σ PUnit.unit PUnit.unit) :
    StuckAt M sem (SSA.Pool.Env.still X g) (D ∪ D') σ PUnit.unit PUnit.unit :=
  proof_stuckAt_still_more hW hE hsem hK D' h

end SC.Pool

end SSA
