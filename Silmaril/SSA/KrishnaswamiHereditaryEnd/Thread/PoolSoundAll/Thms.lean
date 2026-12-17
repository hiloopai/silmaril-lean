module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Thread.PoolSoundAll

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSoundAll.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move of the environment keeps the threads of the pool. -/
theorem Move.pool_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.pool = σ.pool :=
  Move.proof_pool_eq h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A pool with no thread has none along a run: it takes no step, and a move of the environment
gives it no thread. -/
theorem reach_pool_empty {E : SSA.Pool.Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') (h0 : u.2.1.pool.dom = ∅) : u'.2.1.pool.dom = ∅ :=
  proof_reach_pool_empty hr h0

/-- A pool with no thread, which fits and whose names are known, has the invariant. -/
theorem sound_of_pool_empty (hW : NomSepAlg.W1 𝔸 W) {E : SSA.Pool.Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) (h0 : σ.pool.dom = ∅) :
    Sound M sem E (D, σ, q) :=
  proof_sound_of_pool_empty hW hK hfit h0

/-- **A pool read as the others beside `E` with one of its threads.**  The others have the table,
the outbox and the rest; the thread has its run token.  If the pool fits and its names are known,
the names of the reading are known, and it fits. -/
theorem Known.split_rest (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ g₂, JRel sem E (D, σ, q) (D, (σ.dropThr t).dropTok t,
          (Cfg.one Tbl.nil t c p (σ.tok.val t), g₂, q)) ∧
      Known (E.beside M sem fun _ => False) D ((σ.dropThr t).dropTok t)
        (Cfg.one Tbl.nil t c p (σ.tok.val t), g₂, q) ∧
      Fits sem ((σ.dropThr t).dropTok t) g₂ :=
  Known.proof_split_rest hW hM hE hI hsem hK hfit ht

/-- **(union), for any number of threads.**  A pool each of whose threads is valid on runs with
its part, knowing some of the names known, for any result and for a part at `stop` that its run
token allows, has the invariant of the simulations beside every environment with names that it
fits, from a state whose names are known: no run of it comes to a fault. -/
theorem sound_all (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {q : E.Q} (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hv : ∀ t c p, σ.pool.val t = some (c, p) →
      ∃ (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D₀ : Finset 𝔸), D₀ ⊆ D ∧
        StopOk sem Sp (σ.tok.val t) ∧ ValidRuns M sem (fun _ => Set.univ) Sp D₀ c p) :
    Sound M sem E (D, σ, q) :=
  proof_sound_all hW hM hE hI hsem hK hfit hv

end SC.Pool

end SSA
