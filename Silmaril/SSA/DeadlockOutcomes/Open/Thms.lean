module

public import Silmaril.SSA.DeadlockOutcomes.Open.Defs
import Silmaril.Proofs.SSA.DeadlockOutcomes.Open.Bridge

/-!
# Blocked observations of Neel Krishnaswami’s pools with parts
-/

public section

universe u

namespace SSA.DeadlockOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' B : Finset 𝔸} {w : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- Decision 30 extends P5 to blocking. Safety forbids the main thread from
stopping. Fresh choices may be renamed and ended threads silently retired. -/
theorem blocked_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeD sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht : t₀ ∈ D) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      BlockedAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) PUnit.unit PUnit.unit :=
  Proofs.blocked_closed_iff hE hs hF hτ ht

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {h f : W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem blockLe_trans (h : BlockLe M sem Sp D c c' p) (k : BlockLe M sem Sp D c' c'' p) :
    BlockLe M sem Sp D c c'' p :=
  fun E _ s q t T o hd hs ho hf q' hb =>
    k E s q t T o hd hs ho (fits_one_iff.mp hf) q' (h E s q t T o hd hs ho hf q' hb)

/-- Both orders are reflexive on their domain of safe trees. -/
theorem mayLe_refl (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p) :
    MayLe M sem Sp D c c p :=
  ⟨LeS.refl hs, fun _ _ _ _ _ _ _ _ _ _ _ _ hb => hb⟩

theorem partialLe_refl (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p) :
    PartialLe M sem Sp D c c p :=
  mayLe_refl hs

theorem mayLe_trans (h : MayLe M sem Sp D c c' p) (k : MayLe M sem Sp D c' c'' p) :
    MayLe M sem Sp D c c'' p :=
  ⟨h.1.trans k.1, blockLe_trans h.2 k.2⟩

theorem partialLe_trans (h : PartialLe M sem Sp D c c' p) (k : PartialLe M sem Sp D c' c'' p) :
    PartialLe M sem Sp D c c'' p :=
  ⟨h.1.trans k.1, blockLe_trans k.2 h.2⟩

theorem same_equivalence :
    (MayLe M sem Sp D c c' p ∧ MayLe M sem Sp D c' c p) ↔
      (PartialLe M sem Sp D c c' p ∧ PartialLe M sem Sp D c' c p) :=
  ⟨fun ⟨a, b⟩ => ⟨⟨a.1, b.2⟩, ⟨b.1, a.2⟩⟩,
   fun ⟨a, b⟩ => ⟨⟨a.1, b.2⟩, ⟨b.1, a.2⟩⟩⟩

/-- An old pool equation holds in the new equality if neither side can block in the tests. -/
theorem lift_equiv (he : EquivS M sem Sp D c c' p)
    (h : NeverBlocks M sem Sp D c p) (h' : NeverBlocks M sem Sp D c' p) :
    MayLe M sem Sp D c c' p ∧ MayLe M sem Sp D c' c p :=
  Proofs.lift_equiv he h h'

/-- The restricted `acquire-acquire` equation of decision 30. -/
theorem acquire_acquire {ℓ m : 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m c)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ c)) p)
    (hn : NeverBlocks M sem Sp D (acquireN ℓ (acquireN m c)) p)
    (hn' : NeverBlocks M sem Sp D (acquireN m (acquireN ℓ c)) p) :
    MayLe M sem Sp D (acquireN ℓ (acquireN m c)) (acquireN m (acquireN ℓ c)) p ∧
      MayLe M sem Sp D (acquireN m (acquireN ℓ c)) (acquireN ℓ (acquireN m c)) p :=
  lift_equiv (Pool.EquivS.acquire_acquire hs hs') hn hn'

/-- D13 for may-inclusion, including blocked runs. -/
theorem mayLe_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hl : MayLe M sem (fun _ => ∅) D c c' (h, emp))
    (hh : supp h ⊆ D) (hf : supp f ⊆ D) (hj : Join h f w) :
    pool M (St.init (Tree.forget c)) w ⊆ pool M (St.init (Tree.forget c')) w :=
  Proofs.mayLe_closed hE hI hW hl hh hf hj

/-- D13 for the order that puts a deadlock-only outcome set below every set. -/
theorem partialLe_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hl : PartialLe M sem (fun _ => ∅) D c c' (h, emp))
    (hh : supp h ⊆ D) (hf : supp f ⊆ D) (hj : Join h f w) :
    Below (pool M (St.init (Tree.forget c)) w) (pool M (St.init (Tree.forget c')) w) :=
  Proofs.partialLe_closed hE hI hW hl hh hf hj

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Waiting is stable under local scheduling. An environment move may change the table. -/
theorem allWaiting_no_step (ha : AllWaiting σ) {t : 𝔸} {N : Finset 𝔸} :
    ¬ Pool.Step M sem σ g t B N σ' :=
  Proofs.allWaiting_no_step ha

/-- Closed total safety with levels and discharged obligations. After *every*
finite prefix of the actual pool with parts, it can reach an empty pool with
a main result, and can neither block nor diverge beside the stationary frame. -/
theorem total_still [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {lvl : Fml → ℕ} {Q : Set (X × Part 𝔸 W Fml)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hs : M.SafeDTot True sem lvl (retPost True Q) (fun _ _ => ∅) D c (h, emp) ⊤ ∅)
    (hh : supp h ⊆ D) (ht : t₀ ∈ D) (hj : Join h f w)
    (hr : (sys M sem (Pool.Env.still X (f, emp))).Reach
      (D, Cfg.closed t₀ c (h, emp), PUnit.unit) (D', σ', PUnit.unit)) :
    ¬ BlockedAt M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit PUnit.unit ∧
      ¬ DivAt M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit PUnit.unit ∧
      ∃ τ x p, Ends M sem (Pool.Env.still X (f, emp)) D' σ' PUnit.unit τ PUnit.unit ∧
        τ.out.val t₀ = some (x, p) :=
  Proofs.total_still hE hI hW hQ hs hh ht hj hr

/-- Transfer a total triple across the open may-order. The frame may use
arbitrary names, since the order quantifies over larger knowledge sets. -/
theorem mayLe_total [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {P : Set W} {Q : Set (X × W)}
    (he : ∀ h ∈ P, ∃ D, MayLe M sem (fun _ => ∅) D c c' (h, emp))
    (ht : M.withSched.TripleTotal (run (St.init (Tree.forget c'))) P Q) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) P Q :=
  Proofs.mayLe_total hE hI hW he ht

end SSA.DeadlockOutcomes
