module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Base

/-! Fault comparison for **Neel Krishnaswami**, *ssa-v2*, refinement §4.11.
Keep each resource test of the original pool except for the action check. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

variable {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
  {o : Option Fml}

theorem threadFault_node :
    ThreadFault M sem D o (Tree.node a κ) p ↔ ¬ Permitted M sem D o p a := by
  refine ⟨?_, fun h => ⟨a, κ, rfl, h⟩⟩
  rintro ⟨b, _, eq, bad⟩
  rwa [Tree.node_act_inj eq]

theorem localFault_iff (hf : Fits sem σ g) :
    LocalFault M sem D σ ↔ Fault M sem σ g ∨
      ∃ (t : 𝔸) (k : S.Kind) (v : S.Arg k), ∃ κ p, σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) ∧
        ActionFault M D ⟨k, v⟩ p.1 := by
  constructor
  · rintro ⟨t, _, p, ht, ⟨k | k, v⟩, κ, rfl, h⟩
    · exact .inr ⟨t, k, v, κ, p, ht, Classical.not_not.mp h⟩
    left
    cases k with
    | fork => cases v; exact .fork ht h
    | stop => cases v; exact .stop ht (fun Q hq hp => h ⟨Q, hq, hp⟩)
    | join => exact .join ht h
    | detach => exact .detach ht h
    | newlock => exact .newlock ht h
    | acquire => exact .acquire ht h
    | release => exact .release ht h
    | destroy => exact .destroy ht h
  · rintro (bad | ⟨t, k, v, κ, p, ht, bad⟩)
    · cases bad with
      | base ht hz hw =>
        obtain ⟨z, hfit⟩ := hf
        obtain rfl := hz.func hfit.prod
        obtain ⟨e, _, hj⟩ := rest hfit ht
        exact ⟨_, _, _, ht, _, _, rfl, fun ok => ok ⟨_, _, hj.1, .inl hw⟩⟩
      | stop ht h => exact ⟨_, _, _, ht, _, _, rfl, fun ⟨Q, hq, hp⟩ => h Q hq hp⟩
      | fork ht h | join ht h | detach ht h | newlock ht h | acquire ht h | release ht h | destroy ht h =>
        exact ⟨_, _, _, ht, _, _, rfl, h⟩
    · exact ⟨t, _, p, ht, _, _, rfl, fun ok => ok bad⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {R : SafeRelD 𝔸 S W Fml X}

theorem safeDF_not_actionFault {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDF sem R Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) : ¬ ActionFault M D ⟨k, v⟩ p.1 := by
  apply not_actionFault_iff.mpr
  intro g w j
  obtain ⟨nf, ok⟩ := hs.base k v κ rfl _ _ j
  exact ⟨nf, fun B b v st dis => (ok B b v st dis).imp fun _ h => h.1⟩

theorem goodQ_not_localFault {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hg : GoodQ M sem Qr D σ g) : ¬ LocalFault M sem D σ := by
  rw [localFault_iff hg.fits]
  rintro (bad | ⟨t, k, v, κ, p, ht, bad⟩)
  · exact hg.not_fault bad
  · exact safeDF_not_actionFault (hg.safe _ _ _ ht).unfold bad

theorem run_not_localFault (hg : Good M sem D σ g)
    {trace : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    {E : Finset 𝔸} {τ : Cfg 𝔸 S W Fml X} {g' : Part 𝔸 W Fml}
    (h : Run M sem D σ g trace E τ g') : ¬ LocalFault M sem E τ :=
  goodQ_not_localFault (hg.run h)

theorem reach_not_localFault {E : Pool.Env 𝔸 W Fml X}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hg : Good M sem s.1 s.2.1 (E.part s.2.2)) (hr : (sys M sem E).Reach s s') :
    ¬ LocalFault M sem s'.1 s'.2.1 :=
  goodQ_not_localFault (Good.reach hr hg)

theorem safeDFRev_not_actionFault {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDFRev sem R Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) : ¬ ActionFault M D ⟨k, v⟩ p.1 := by
  apply not_actionFault_iff.mpr
  intro g w j
  obtain ⟨nf, ok⟩ := hs.base k v κ rfl _ _ j
  exact ⟨nf, fun B b v st dis => (ok B b v st dis).imp fun _ h => h.1⟩

theorem goodQRev_not_localFault {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hg : GoodQRev M sem Qr D σ g) : ¬ LocalFault M sem D σ := by
  rw [localFault_iff hg.fits]
  rintro (bad | ⟨t, k, v, κ, p, ht, bad⟩)
  · exact hg.not_fault bad
  · exact safeDFRev_not_actionFault (hg.safe _ _ _ ht).unfold bad

theorem reachRev_not_localFault {E : Pool.Env 𝔸 W Fml X}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hg : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (hr : (sys M sem E).Reach s s') :
    ¬ LocalFault M sem s'.1 s'.2.1 :=
  goodQRev_not_localFault (GoodRev.reach hr hg)

end SSA.Pool.LocalOutcomes.Proofs
