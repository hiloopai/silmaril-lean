module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Run.Support.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.PoolNamesMade

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolNamesMade.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- Under the local safety and machine hypotheses, fresh allocations suffice to enlarge the pool's
support. -/
theorem Step.supports_made (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N s : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v)) :
    Supports (↑(s ∪ B) : Set 𝔸) σ' :=
  Proofs.Step.supports_made hW hI hM h hσ hsafe

variable {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

/-- Extend a supporting set along a sound run while keeping it disjoint from the protected reservation.
-/
theorem reach_supports_made (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {U : Finset 𝔸}
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hS : Sound M sem E u) (hU : U ⊆ u.1) {s : Finset 𝔸} (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hsU : Disjoint s U) :
    U ⊆ u'.1 ∧ ∃ s' : Finset 𝔸, s ⊆ s' ∧ Supports (↑s' : Set 𝔸) u'.2.1 ∧ Disjoint s' U :=
  Proofs.reach_supports_made hW hI hM hE hr hS hU hσ hsU

/-- No name given by a move from this reachable pool belongs to the protected set. -/
theorem reach_given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {U : Finset 𝔸}
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (hS : Sound M sem E u) (hU : U ⊆ u.1) {s : Finset 𝔸} (hσ : Supports (↑s : Set 𝔸) u.2.1)
    (hsU : Disjoint s U) {l : MvLbl 𝔸 W Fml X} {σ'' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (hmv : Move sem u'.2.1 g l σ'' g') : Disjoint l.given U :=
  Proofs.reach_given_apart hW hI hM hE hr hS hU hσ hsU hmv

end SSA.SC.Pool

namespace SSA.Pool.Step
export _root_.SSA.SC.Pool.Step (supports_made)
end SSA.Pool.Step

namespace SSA.Pool
export _root_.SSA.SC.Pool (reach_supports_made reach_given_apart)
end SSA.Pool
