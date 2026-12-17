module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Inv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRAEndRuns.RA.Inv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}
variable {R : Over M Mem}

omit [Nominal 𝔸 X] in
/-- The initial view is current throughout the closed configuration. -/
theorem CurAll.init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {m : Mem}
    {V : RA.View 𝔸} (hc : R.CurAt V k.1 m) :
    CurAll R t₀ (Views.init V) (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) m :=
  CurAll.proof_init hc

/-- The per-thread version of `RInvRuns.init`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.init
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {m : Mem}
    {V : RA.View 𝔸} (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hc : R.CurAt V k.1 m) :
    RInv R sem t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) :=
  ⟨RelRev.init hs hF hτ ht₀, CurAll.init hc⟩

/-- Initialize the invariant from validity beside a fixed frame. -/
theorem RInvRuns.init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    {m : Mem} {V : RA.View 𝔸}
    (hv : Valid M sem (Pool.Env.still X g) (fun _ => Set.univ) (fun _ => Set.univ) t₀
      (D, Cfg.closed t₀ c k, PUnit.unit))
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hc : R.CurAt V k.1 m) :
    RInvRuns R sem t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) :=
  RInvRuns.proof_init hv hF hτ ht₀ hc

/-- The current configuration cannot fault. -/
theorem RInvRuns.not_fault {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) : ¬ RPoolFault R.MR c m :=
  RInvRuns.proof_not_fault hI

/-- The per-thread version of `RInvRuns.not_fault`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.not_fault
    {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInv R sem t₀ g D c m σ) (hsc : ¬ M.PoolFault c.1 (R.erase m)) :
    ¬ RPoolFault R.MR c m := by
  have _ := hsc
  exact hI.toRuns.not_fault

end RAV

end SSA
