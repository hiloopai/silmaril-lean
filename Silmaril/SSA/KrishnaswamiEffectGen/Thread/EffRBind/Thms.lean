module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEffectGen.Thread.EffRBind

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 34af351999ebc09302b5b98103b3078a7c7ba77e.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Nonblocking lock operations, principal stop and iteration on valid runs. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section ThrOp

variable {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {E : Env 𝔸 W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOp.tr (hk : k ≠ .fork) (hk' : k ≠ .stop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) × E.Q}
    (h : AllOp ⟨.inr k, v⟩ u.2.1) (ht : (sys M sem E).tr u u') : AllOp ⟨.inr k, v⟩ u'.2.1 :=
  AllOp.proof_eg_tr hk hk' h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOp.reach (hk : k ≠ .fork) (hk' : k ≠ .stop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) × E.Q}
    (h : AllOp ⟨.inr k, v⟩ u.2.1) (hr : (sys M sem E).Reach u u') : AllOp ⟨.inr k, v⟩ u'.2.1 :=
  AllOp.proof_eg_reach hk hk' h hr

/-- A valid primitive is nonblocking here for detach, newlock, destroy or release. -/
theorem NbR.thrOp (hW : NomSepAlg.W1 𝔸 W) (hk : k ≠ .fork) (hk' : k ≠ .stop) (hj : k ≠ .join)
    (ha : k ≠ .acquire)
    {Post : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p) :
    NbR M sem Sp D (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p :=
  NbR.proof_eg_thrOp hW hk hk' hj ha hv

end ThrOp

section AcquireFull

variable {ℓ : 𝔸} {E : Env 𝔸 W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem AllOpAt.tr {p : Part 𝔸 W Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩) × E.Q}
    (h : AllOpAt ⟨.inr .acquire, ℓ⟩ p u.2.1) (ht : (sys M sem E).tr u u') :
    AllOpAt ⟨.inr .acquire, ℓ⟩ p u'.2.1 :=
  AllOpAt.proof_eg_tr h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem not_held_of_full {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} {R : Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p) (R' : Fml) :
    σ.lk.val ℓ ≠ some (R', .held) :=
  proof_eg_not_held_of_full hF ht hj R'

/-- Full ownership of the unlocked cell rules out blocking at a valid acquisition. -/
theorem NbR.acquireFull (hW : NomSepAlg.W1 𝔸 W) {R : Fml}
    {Post : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p p₀ : Part 𝔸 W Fml}
    (hj : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hv : ValidRuns M sem Post Sp D (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p) :
    NbR M sem Sp D (Tree.op (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act)) p :=
  NbR.proof_eg_acquireFull hW hj hv

end AcquireFull

section Stop

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.stop_pool {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    σ'.pool = σ.pool.erase s :=
  Step.proof_eg_stop_pool h hs

/-- A valid principal stop cannot leave a deadlock with a live thread. -/
theorem NbR.stopNode (hW : NomSepAlg.W1 𝔸 W)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p) :
    NbR M sem Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p :=
  NbR.proof_eg_stopNode hW hv

end Stop

section Dagger

variable {A Y : Type u} [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D
      (c a) p)
  (hn : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    NbR M sem (fun _ => ∅) D (c a) p)

include hW hM hE hI hsem hJ hcs hc hn

theorem NbR.rounds (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D (Tree.rounds c n a) p :=
  NbR.proof_eg_rounds hW hM hE hI hsem hJ hcs hc hn n hsd ha hm

theorem NbR.cutOff (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D
      (Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a) p :=
  NbR.proof_eg_cutOff hW hM hE hI hsem hJ hcs hc hn n hsd ha hm

/-- Nonblocking rounds and their valid feedback invariant exclude joint deadlock of the loop. -/
theorem NbR.dagger {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    NbR M sem (fun _ => ∅) D (Tree.dagger c a) p :=
  NbR.proof_eg_dagger hW hM hE hI hsem hJ hcs hc hn hsd ha hm

end Dagger

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (AllOp AllOpAt not_held_of_full)
end SSA.SC.Pool

namespace SSA.SC.Pool.AllOp
export _root_.SSA.Pool.AllOp (tr reach)
end SSA.SC.Pool.AllOp

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (thrOp acquireFull stopNode rounds cutOff dagger)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.AllOpAt
export _root_.SSA.Pool.AllOpAt (tr)
end SSA.SC.Pool.AllOpAt

namespace SSA.SC.Pool.Step
export _root_.SSA.Pool.Step (stop_pool)
end SSA.SC.Pool.Step
