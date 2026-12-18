module

public import Silmaril.SSA.StageAbsorption.Defs
public import Silmaril.SSA.StageAbsorption.Partition.Thms
import Silmaril.Proofs.SSA.StageAbsorption.Reader

/-! Tree and value readers at a collection in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o q : LibSt 𝔸 S W Fml Y E.Q}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {ρ : Cfg 𝔸 S W Fml Y}

variable {bs : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- Read the observer component at a fresh collection using any copy of the bound survivor pool. -/
theorem BackAt.read (h : BackAt M sem E F d bs D σ x q) (bound : x.bound = [])
    (read : PRel (Cont d) NoRes σ ρ) :
    BackLib id (bs.map Prod.snd).toFinset ∅ D ρ x.env (E.part x.env.env) q :=
  Proofs.BackAt.read h bound read

/-- The new observer keeps old threads and reads each absorbed child by binding it to `d`. -/
theorem BackAt.children (h : BackAt M sem E F d bs D σ x q) (a : 𝔸) :
    q.pool.pool.val a = (x.env.pool.pool.val a).orElse fun _ =>
      (σ.pool.val a).map fun e => (Tree.bind e.1 d, e.2) :=
  Proofs.BackAt.children h a

/-- A fixed prophecy at the first collection determines the entire absorbed observer. -/
theorem BackAt.unique (bound : x.bound = [])
    (h : BackAt M sem E F d bs D σ x o) (k : BackAt M sem E F d bs D σ x q) : o = q :=
  Proofs.BackAt.unique bound h k

-- Away from the child trees the released backward relation reads only
-- the table, the run tokens and the rest slot of the round.
/-- If the bindings of every surviving child are literally equal, the tree and value
constructions are equivalent. This includes `d = Tree.ret ∘ fz`. -/
theorem BackAt.value_iff (fz : Z → Y) (read : PRel (Cont d) NoRes σ ρ)
    (agree : ∀ a c p, σ.pool.val a = some (c, p) →
      Tree.bind c d = Tree.bind c (fun z => Tree.ret (fz z))) :
    BackAt M sem E F d bs D σ x q ↔
      LzBackT M sem E F fz bs ⟨∅⟩ D σ (LzSt.shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) q :=
  Proofs.BackAt.value_iff fz read agree

/-- At a tree target with no child hidden by an old thread, this is the exact
condition for the released value reader to produce the same observer.
It compares full trees, including branches that never run. -/
theorem BackAt.matches_iff (h : BackAt M sem E F d bs D σ x q) (fz : Z → Y)
    (apart : Disjoint σ.pool.dom x.env.pool.pool.dom) :
    LzBackT M sem E F fz bs ⟨∅⟩ D σ (LzSt.shown x) x (D ∪ (bs.map Prod.snd).toFinset)
      ((bdPerm bs • x.pool).withTbl σ.toTbl) q ↔
      ∀ a c p, σ.pool.val a = some (c, p) → Tree.bind c d = Tree.bind c (fun z => Tree.ret (fz z)) :=
  Proofs.BackAt.matches_iff h fz apart

end SSA.Pool.StageAbsorption
