module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackCase.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackBind

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackBind.lean
   Revision e2a996fe3f3f08d3454da360d261b7ca5561746a. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Ve2a996fe.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- A binding of a stand-in `w` to a name `u` that a support of the state has not fixes the tokens
shown, if no token shown names a stand-in. -/
theorem LzSt.bind_shown_tok {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {w u : 𝔸}
    (hd : Disjoint (supp (𝔸 := 𝔸) (LzSt.shown x).2) x.wait) (hw : w ∈ x.wait)
    (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) :
    (LzSt.shown (x.bind w u)).2 = (LzSt.shown x).2 :=
  LzSt.proof_bind_shown_tok hd hw hu

/-- **The bindings at a label fix the tokens shown**, if no token shown names a stand-in. -/
theorem LzBd.shown_tok {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (hw : Disjoint (supp (𝔸 := 𝔸) (LzSt.shown x).2) x.wait) (hbd : LzBd x l y₀) :
    (LzSt.shown y₀).2 = (LzSt.shown x).2 :=
  LzBd.proof_shown_tok hw hbd

/-- **The invariants of the source after one binding.**  The bindings made are not stand-ins by
`bdWait`; no prophecy is used. -/
theorem BackInv.bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {w u : 𝔸}
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env))
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D) :
    BackInv sem own G gh D σ (x.bind w u) ((SSA.SC.Pool.Env.liberal M sem E F).part (x.bind w u).env)
      (E.part (x.bind w u).env.env) :=
  BackInv.proof_bind_one hownE hInv hw hu huD

/-- **Case 6, one binding.** -/
theorem LzBack.bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {w u : 𝔸}
    (hB : LzBack M sem E F fz own G bs gh D σ g x D' σ' x')
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D)
    (hpr : PrAt bs (x.bind w u)) :
    LzBack M sem E F fz own G bs gh D σ g (x.bind w u) D' σ' x' :=
  LzBack.proof_bind_one hownE hB hw hu huD hpr

/-- **Case 6: the bindings at a label, on the relation alone.** -/
theorem LzBack.bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E F fz own G bs gh D σ g x D' σ' x')
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) (hpr : PrAt bs y₀) :
    LzBack M sem E F fz own G bs gh D σ g y₀ D' σ' x' :=
  LzBack.proof_bind hownE hB hbd hgiven hpr

/-- **The bindings at a label keep the invariants of the source.** -/
theorem BackInv.bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    (hI : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (E.part x.env.env))
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) :
    BackInv sem own G gh D σ y₀ ((SSA.SC.Pool.Env.liberal M sem E F).part y₀.env) (E.part y₀.env.env) :=
  BackInv.proof_bind hownE hI hbd hgiven

end

end SSA.Ve2a996fe.SC.Pool
