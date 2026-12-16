module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Union.Thms
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Pullback

/-!
# Replacement from fault freedom of the upper pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.11–4.12 (O1–O2), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. The start and transitivity arguments adapt
his P3 proofs in `SC/Thread/PoolReplace.lean` and `PoolFork.lean`.
Pulling back fault freedom along finite coverage is an independent result.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q} {f : E.Q → Prop}
  {σ σ' ρ ρ' : Cfg A S W F X} {y : Cfg A S W F X × Part A W F × E.Q}
  {D s : Finset A} {t : A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)

include hW hM in
/-- Pull back fault freedom across two splits with the same sibling.
Only inclusion of the finite observer endpoints is needed. -/
theorem Free.of_covers (hk : Known E D σ q) (hj : JRel sem E (D, σ, q) (D, ρ, y))
    (hj' : JRel sem E (D, σ', q) (D, ρ', y))
    (hc : ∀ y', Covers M sem (E.beside M sem f) D ρ y y' →
      Covers M sem (E.beside M sem f) D ρ' y y')
    (unitFree : Free M sem (E.beside M sem f) (D, ρ, y))
    (upper : Free M sem E (D, σ', q)) : Free M sem E (D, σ, q) :=
  BridgeProofs.of_covers hW hM hk hj hj' hc unitFree upper

variable (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hM hE hI hsem in
/-- Assemble a nonempty pool with empty outbox from individually fault-free
threads using the union argument. New children stay with their unit. -/
theorem Free.of_domains (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (live : σ.pool.dom.Nonempty) (empty : σ.out.dom = ∅)
    (threads : ∀ t c p, σ.pool.val t = some (c, p) →
      ∃ Sp, StopOk sem Sp (σ.tok.val t) ∧ Domain M sem Sp D c p) :
    Free M sem E (D, σ, q) :=
  BridgeProofs.of_domains hW hM hE hI hsem hk hfit live empty threads

include hW hM hE hI hsem in
/-- For a single replacement, membership of the lower tree and the old
observations suffice. The lower pool need not be assumed fault-free. -/
theorem free_down (dom : Domain M sem Sp s c p) (h : ShowsLeS M sem Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, σ.setThr t c' p, q)) (ho : StopOk sem Sp (σ.tok.val t)) :
    Free M sem E (D, σ, q) :=
  BridgeProofs.free_down hW hM hE hI hsem dom h hd ht hk hfit upper ho

include hW hM hE hI hsem in
/-- P3 for arbitrary factoring tests with one whole-pool invariant. -/
theorem Order.replace_of_upper (hf : Factors tests) (h : NoFault.Order M sem tests Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, σ.setThr t c' p, q)) (ho : StopOk sem Sp (σ.tok.val t)) :
    Free M sem E (D, σ, q) ∧ PoolOrder M sem tests E D σ (σ.setThr t c' p) q :=
  BridgeProofs.replace_upper hW hM hE hI hsem hf h hd ht hk hfit upper ho

include hW hM hE hI hsem in
/-- P3 for two distinct threads of a possibly larger pool. Derive the
fault freedom of the intermediate and original pools from the final one. -/
theorem Order.poolLe₂ (hf : Factors tests)
    {Sp₁ Sp₂ : Finset A → Set (Part A W F)} {s₁ s₂ : Finset A}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF A F S).R X} {p₁ p₂ : Part A W F}
    (h₁ : NoFault.Order M sem tests Sp₁ s₁ c₁ c₁' p₁) (h₂ : NoFault.Order M sem tests Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {t₁ t₂ : A} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, (σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂, q))
    (ho₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (ho₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    Free M sem E (D, σ, q) ∧ Free M sem E (D, σ.setThr t₁ c₁' p₁, q) ∧
      PoolOrder M sem tests E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  BridgeProofs.replace_two hW hM hE hI hsem hf h₁ h₂ hs₁ hs₂ hne ht₁ ht₂ hk hfit upper ho₁ ho₂

end SSA.Refinement.NoFault
