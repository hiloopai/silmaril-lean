module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed6.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- Without invented names, abstracting a run's made names agrees with abstracting the final
support outside the initial known set. -/
theorem _root_.SSA.Pool.RunG.res_eq_runs (hI : M.NoInvent) (hR : RelRuns M sem t₀ g D σs w σ)
    (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') :=
  SSA.Pool.RunG.proof_res_eq_runs hI hR hw hrun h0 hout hF'

/-- Obtain the nominal result formula from the threadwise relation. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.RunG.res_eq (hI : M.NoInvent)
    (hR : RelRev M sem t₀ g D σs w σ) (hw : supp w ⊆ D)
    {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') (h0 : σ'.pool.dom = ∅) {x : X}
    {p : Part 𝔸 W Fml} (hout : σ'.out.val t₀ = some (x, p)) {τ' : Tok 𝔸 Fml}
    (hF' : FitsAt sem σ' g (w', τ')) :
    Res.mk B (x, w') = Res.mk (supp (x, w') \ D) (x, w') :=
  RunG.res_eq_runs hI hR.toRuns hw hrun h0 hout hF'

/-- Read closed exits from idle-frame endings, abstracting final names outside D. -/
theorem exitsTo_closed_iff_ends_of_rel (hE : M.Equivariant) (hI : M.NoInvent)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
          PUnit.unit σ' PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  proof_exitsTo_closed_iff_ends_of_rel hE hI hR hw

/-- Read closed divergence from the idle environment at its unique state. -/
theorem diverges_closed_iff_divAt_of_rel (hE : M.Equivariant)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
        PUnit.unit PUnit.unit := by
  rw [divAt_still_iff]
  exact diverges_closed_iff_of_rel hE hR

/-- Obtain the idle-frame exit formula from threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.exitsTo_closed_iff_ends (hE : M.Equivariant) (hI : M.NoInvent)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
          PUnit.unit σ' PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  exitsTo_closed_iff_ends_of_rel hE hI (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns hw

/-- Obtain the idle-frame divergence formula from threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.diverges_closed_iff_divAt (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
        PUnit.unit PUnit.unit :=
  diverges_closed_iff_divAt_of_rel hE (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns

/-- Local validity with empty stop post initializes the relation beside a supported idle frame. -/
theorem _root_.SSA.Pool.ValidRuns.relRuns_closed (hW : NomSepAlg.W1 𝔸 W)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) :
    RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) :=
  SSA.Pool.ValidRuns.proof_relRuns_closed hW hs hF hτ ht₀ hg hk

/-- Under local validity and no invention, characterize every nominal scheduler exit by a
completed pool and its fitting final world. -/
theorem exitsTo_closed_iff_ends_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hw : supp w ⊆ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
          PUnit.unit σ' PUnit.unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  exitsTo_closed_iff_ends_of_rel hE hI (hs.relRuns_closed hW hF hτ ht₀ hg hk) hw

/-- Local validity equates closed scheduler divergence with idle-frame divergence. -/
theorem diverges_closed_iff_divAt_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
        PUnit.unit PUnit.unit :=
  diverges_closed_iff_divAt_of_rel hE (hs.relRuns_closed hW hF hτ ht₀ hg hk)

/-- Local validity at a named singleton start rules out reachable scheduler faults. -/
theorem not_faults_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) :
    ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  not_faults_closed_of_rel hE (hs.relRuns_closed hW hF hτ ht₀ hg hk)

end SC.Pool

end SSA

namespace SSA.SC.Pool.RunG
export _root_.SSA.Pool.RunG (res_eq_runs)
end SSA.SC.Pool.RunG

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.Pool.ValidRuns (relRuns_closed)
end SSA.SC.Pool.ValidRuns
