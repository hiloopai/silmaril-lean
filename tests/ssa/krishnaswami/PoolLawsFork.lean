module

import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/-! Combine Neel Krishnaswami's fork, forgetting and state validity rules. -/

open SSA Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {Q : Set (X × Part 𝔸 W Fml)} {Sp : Set (Part 𝔸 W Fml)}

include hW hE hsem

-- A safety proof for the child and run validity for the parent suffice.
example (hM : ∀ a, M.PersAct a) (hI : M.NoInvent) {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hsup : Supports (↑D : Set 𝔸) (SSA.Tree.node _ κ))
    (hP : Precise sem P) (hp : ∃ pc pp, pc ∈ sem P ∧ Join pc pp p)
    (child : ∀ a ∉ D, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      M.SafeDRev sem (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (.inr PUnit.unit)) pc)
    (parent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      ValidRuns M sem (fun _ => Q) (fun _ => Sp) (insert a D) (κ (.inl a)) pp') :
    ValidRuns M sem (fun _ => Q) (fun _ => Sp) D (SSA.Tree.node _ κ) p :=
  ValidRuns.fork hW hM hE hI hsem hsup hP hp
    (fun a ha pc pp hc hj => (child a ha pc pp hc hj).validRuns
      (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)) parent

-- Forget auxiliary names, start at D, then obtain the invariant at any reachable state.
example {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (hc : Supports (↑D : Set 𝔸) c) (hQ : Supports (↑D : Set 𝔸) Q)
    (hSp : Supports (↑D : Set 𝔸) Sp)
    (hv : ValidRuns M sem (fun _ => Q) (fun _ => Sp) (D ∪ s) c p)
    {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml}
    {q : E.Q} {t : 𝔸} {o : Option Fml} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hk : Start E D T t p o q) (ho : StopOk sem (fun _ => Sp) o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) :
    Sound M sem E v ∧ OkAt M sem (fun _ => Q) (fun _ => Sp) t v.1 v.2.1 := by
  have h := (hv.forget_const hW hE hsem hc hQ hSp).valid hW (Finset.Subset.refl D) hk ho hf
  exact ⟨(h.reach hr).sound, h.okAt hr⟩
