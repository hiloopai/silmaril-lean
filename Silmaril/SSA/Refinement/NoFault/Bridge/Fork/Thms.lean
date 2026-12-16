module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Pullback.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Fork

/-!
# Fork congruence on the no-fault domain

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.2, 4.11–4.12 (O2), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. Adapted from Krishnaswami's P4 proof
in `SC/Thread/PoolFork.lean`. The proof of the extra observations and
the use of finite coverage to obtain the intermediate invariant are new.
-/

public section

universe u

namespace SSA.Refinement.NoFault

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {tests : Set (Test A S W F X)} {E : Pool.Env A W F X}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Transfer all the observations of a simulation until a handoff to a
pool comparison. Also check any additional observation made before the handoff. -/
theorem poolOrder_of_until
    {R Sw : Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (extra : ∀ u v, R u v → ∀ H ∈ tests, u.2.1.pool.dom ≠ ∅ → ¬ u.2.1.AtBot →
      H u.2.1 (Disabled (sys M sem E) u) → At M sem H E v.1 v.2.1 v.2.2 u.2.2)
    (switch : ∀ u v, Sw u v → v.1 = u.1 ∧ v.2.2 = u.2.2 ∧
      PoolOrder M sem tests E u.1 u.2.1 v.2.1 u.2.2)
    {D : Finset A} {σ σ' : Cfg A S W F X} {q : E.Q} (hr : R (D, σ, q) (D, σ', q)) :
    PoolOrder M sem tests E D σ σ' q :=
  BridgeProofs.until_order h hq extra switch hr

variable {Sp : Finset A → Set (Part A W F)} {D₀ : Finset A} {P Qf : F}
  {κ κ' : (thrSigF A F S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF A F S).R X}
  {t : A} {p : Part A W F}

/-- A supported fork belongs to the domain if its annotation admits a
precise split and both continuations belong to their respective domains. -/
theorem Domain.fork (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (support : Supports (↑D₀ : Set A) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ : Tree (thrSigF A F S).R X))
    (precise : Precise sem P) (split : ∃ pc pp, pc ∈ sem P ∧ Join pc pp p)
    (child : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      Domain M sem (fun _ => sem Qf) (insert a D₀) (κ (.inr PUnit.unit)) pc)
    (parent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      Domain M sem Sp (insert a D₀) (κ (.inl a)) pp') :
    Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p :=
  BridgeProofs.domain_fork hW hM hE hI hsem support precise split child parent

/-- P4 for any family of factoring tests that require a disabled system.
Both composites belong to the fault-only domain. -/
theorem Order.fork (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : Factors tests) (hd : ∀ H ∈ tests, ∀ τ b, H τ b → b)
    (hs : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      NoFault.Order M sem tests (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      NoFault.Order M sem tests Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    NoFault.Order M sem tests Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p :=
  BridgeProofs.fork hW hM hE hI hsem hf hd hs hs' hchild hparent

/-- Fork congruence with exactly the five observations of §4.11. The child
comparison uses its stop formula. The parent keeps the start stop post. -/
theorem LeS.fork (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : Domain M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      NoFault.LeS M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      NoFault.LeS M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    NoFault.LeS M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p :=
  Order.fork hW hM hE hI hsem dead_laws.1 (by rintro _ rfl _ _ h; exact h) hs hs' hchild hparent

end SSA.Refinement.NoFault
