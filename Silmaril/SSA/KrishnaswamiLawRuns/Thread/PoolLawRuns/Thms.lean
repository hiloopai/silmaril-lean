module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawJoinR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolRoCutR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawRuns.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-! ## From pool comparisons to tree refinement -/

/-- Lift a comparison at known, sound, fitting singleton pools to the order on valid runs. -/
theorem LeR.of_pools (hW : NomSepAlg.W1 𝔸 W) {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D c p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p)
    (h : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
      Sound M sem E (D₁, Cfg.one T t c p o, q) → Sound M sem E (D₁, Cfg.one T t c' p o, q) →
      PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q) : LeR M sem Sp D c c' p :=
  Proofs.LeR.of_pools hW hv hv' h

/-! ## Joins and locks -/

/-- Transfer all five observations after swapping two successive joins. -/
theorem LeR.join_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  Proofs.LeR.join_join_runs hW hE hsem hv hv'

/-- Two successive joins commute if both orders are valid on runs. -/
theorem EquivR.join_join_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    EquivR M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  ⟨LeR.join_join_runs hW hE hsem hv hv', LeR.join_join_runs hW hE hsem hv' hv⟩

/-- Allocating and immediately destroying a fresh lock preserves observations on valid runs. -/
theorem EquivR.newlock_destroy_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p :=
  Proofs.EquivR.newlock_destroy_runs hW hE hsem hv hv'

/-- Cancel an acquire followed by release when the thread owns the whole unlocked cell. -/
theorem EquivR.acquire_release_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  Proofs.EquivR.acquire_release_runs hW hE hsem hfull hv hv'

/-! ## Detach -/

/-- Take a detach in a sound singleton pool and recover one unfolding at the remaining part.
The continuation must be neither a return nor a stop. -/
theorem Sound.detach_one {E : SSA.Pool.Env 𝔸 W Fml X} {t a : 𝔸} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {c₀ : Tree (thrSigF 𝔸 Fml S).R X} (hr : ∀ x, c₀ ≠ Tree.ret x)
    (hs : ∀ κ, c₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hG : Sound M sem E (D, (⟨T, FMap.single t (detachN a c₀, p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X), q)) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml) (D' : Finset 𝔸), Join p₀ (hdl W a Q) p ∧
      (∀ x ∈ sem Q, x = emp) ∧
      M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) Sp D' c₀ p₀ :=
  Proofs.Sound.detach_one hr hs hG

/-- Detach commutes with a table node other than fork or stop when both orders are valid on runs. -/
theorem EquivR.detach_past_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a : 𝔸} {k : ThrKind} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  Proofs.EquivR.detach_past_runs hW hE hsem hk hk' hv hv'

/-- Move detach across fork into the parent branch, leaving the child unchanged. -/
theorem EquivR.detach_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {a : 𝔸} {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p :=
  Proofs.EquivR.detach_fork_runs hW hE hsem hv hv'

/-! ## Read-only segments -/

/-- Discard a read-only segment with unused result when its cut cannot diverge. -/
theorem EquivR.discard_ro_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c fun _ => r) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (Tree.bind c fun _ => r) r p :=
  EquivR.of_cut hW hE hI hsem hnb hv hv'
    (cut_discard_ro hE hI hW hP hc hv'.sup (supp_fst_sub hp) hro htot)

/-- Replace two successive evaluations of a read-only segment with one, using its result twice. -/
theorem EquivR.duplicate_ro_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z}
    (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c fun x => r x x) p) :
    EquivR M sem Sp D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  EquivR.of_cut hW hE hI hsem hnb hv hv' (cut_duplicate_ro hE hI hW hP hc hr (supp_fst_sub hp) hro)

/-- Swap two read-only segments while preserving the argument order at their continuation. -/
theorem EquivR.commute_ro_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hp : supp p ⊆ D)
    (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    EquivR M sem Sp D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  EquivR.of_cut hW hE hI hsem hnb hv hv'
    (cut_commute_ro hE hI hW hP hc₁ hc₂ hr (supp_fst_sub hp) hro₁ hro₂)

/-! ## Base trees -/

/-- Lift nominal agreement of base trees to equivalence of their valid thread embeddings. -/
theorem EquivRet.of_agreeNom_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF c' : Tree (thrSigF 𝔸 Fml S).R X) p)
    (hag : M.AgreeNom D c c' p.1) :
    EquivRet M sem D (Tree.thrF c) (Tree.thrF c') p :=
  Proofs.EquivRet.of_agreeNom_runs hW hE hI hsem hnb hp hc hc' hv hv' hag

end LawRuns.SC.Pool

end SSA

namespace SSA.SC.Pool.LeR
export _root_.SSA.LawRuns.SC.Pool.LeR (of_pools join_join_runs)
end SSA.SC.Pool.LeR

namespace SSA.SC.Pool.EquivR
export _root_.SSA.LawRuns.SC.Pool.EquivR (join_join_runs newlock_destroy_runs acquire_release_runs
  detach_past_runs detach_fork_runs discard_ro_runs duplicate_ro_runs commute_ro_runs)
end SSA.SC.Pool.EquivR

namespace SSA.SC.Pool.Sound
export _root_.SSA.LawRuns.SC.Pool.Sound (detach_one)
end SSA.SC.Pool.Sound

namespace SSA.SC.Pool.EquivRet
export _root_.SSA.LawRuns.SC.Pool.EquivRet (of_agreeNom_runs)
end SSA.SC.Pool.EquivRet
