module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolEnvHeap.Thread.PoolEnvHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolEnvHeap.lean
   Revision 773b180849813a2c6b48645439f8c85c8ed5727a. See NOTICES/KrishnaswamiSSA. -/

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

/-- The tokens of the product are the same, for two parts of the environment with the same
tokens. -/
theorem prod_tok_env {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (hg : g'.2 = g.2)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z'.2 = z.2 :=
  Proofs.prod_tok_env hg hz hz'

/-- **The fit sees the tokens of the part of the environment, and that the product is defined.** -/
theorem FitsAt.env_heap {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    (h : FitsAt sem σ g z) (hg : g'.2 = g.2) (hz' : BigJoin (σ.part g') σ.slots z') :
    FitsAt sem σ g' z' :=
  Proofs.FitsAt.env_heap h hg hz'

/-- **(V), at a pool.** A pool that fits `g` still fits after renaming its world by a
permutation fixing the owned names. The support of the new whole world is contained in
the union of the supports of the old whole world and the renamed environment world. -/
theorem FitsAt.valSwap (hW : NomSepAlg.W1 𝔸 W) {own : W → Finset 𝔸} (hV : ValSwap own)
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (h : FitsAt sem σ g z) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ own g.1, π a = a) :
    ∃ z', FitsAt sem σ (π • g.1, g.2) z' ∧ supp (𝔸 := 𝔸) z'.1 ⊆ supp z.1 ∪ supp (π • g.1) :=
  Proofs.FitsAt.valSwap hW hV h π hπ

/-- **(V), at a pool.**  A pool that fits `g` fits `g` with its state of the model renamed by a
permutation that fixes the names that the state owns. -/
theorem Fits.valSwap (hW : NomSepAlg.W1 𝔸 W) {own : W → Finset 𝔸} (hV : ValSwap own)
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : Fits sem σ g) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ own g.1, π a = a) : Fits sem σ (π • g.1, g.2) :=
  Proofs.Fits.valSwap hW hV h π hπ

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **A step sees the tokens of the part of the environment, and that the product is defined.**  A
step of the thread `t` beside `g` is a step beside `g'`, to the same pool, with the same names
made, if `g'` has the tokens of `g`, the product of the parts with `g'` is `z'`, the action of the
thread, if it is at one, is safe from the part of the thread alone, and the names made are apart
from those of the action and of `z'`. -/
theorem Step.env_heap (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hg : g'.2 = g.2) (hz' : BigJoin (σ.part g') σ.slots z')
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hB : Disjoint B (supp z'.1)) : ∃ N', Step M sem σ g' t B N' σ' :=
  Proofs.Step.env_heap hW hL h hg hz' hsafe hB

/-- **A step beside a part of the environment with stand-ins.**  A step of a thread of a pool
that fits `g` is a step beside `g` with its state of the model renamed by a permutation that fixes
the names that the state owns, to the same pool, if the action is safe from the part of the
thread alone and the names made are apart from those of the action, of the whole and of the
renamed state. -/
theorem Step.valSwap (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) {own : W → Finset 𝔸}
    (hV : ValSwap own) {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hF : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hBz : Disjoint B (supp z.1)) (π : FinPerm 𝔸) (hπ : ∀ a ∈ own g.1, π a = a)
    (hBπ : Disjoint B (supp (π • g.1))) :
    ∃ N' z', FitsAt sem σ (π • g.1, g.2) z' ∧ Step M sem σ (π • g.1, g.2) t B N' σ' :=
  Proofs.Step.valSwap hW hL hV hF h hsafe hBz π hπ hBπ

end SC.Pool

-- The original pool types are in SSA.Pool. Export the six names there
-- to allow field notation without duplicate declarations.
namespace Pool
export _root_.SSA.SC.Pool (prod_tok_env)
end Pool

namespace Pool.FitsAt
export _root_.SSA.SC.Pool.FitsAt (env_heap valSwap)
end Pool.FitsAt

namespace Pool.Fits
export _root_.SSA.SC.Pool.Fits (valSwap)
end Pool.Fits

namespace Pool.Step
export _root_.SSA.SC.Pool.Step (env_heap valSwap)
end Pool.Step

end SSA
