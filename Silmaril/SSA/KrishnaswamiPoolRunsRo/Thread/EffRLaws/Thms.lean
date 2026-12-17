module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRLaws.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Follow

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- Follow a run of the prefix with a continuation attached. The observer stays fixed. -/
theorem follow_reach {F : Env 𝔸 W Fml Z} (hmv : ∀ q B N l acc q', ¬ F.move q B N l acc q')
    {q : E.Q} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × F.Q} (hr : (sys M sem F).Reach u u')
    (hg : F.part u.2.2 = E.part q) {Dv : Finset 𝔸} {τ : Cfg 𝔸 S W Fml Y}
    {τ₀ : Cfg 𝔸 S W Fml Z} (hDv : Dv ⊆ u.1) (hU : Unret u.2.1.out.dom u.2.1 τ₀)
    (hR : PRel (Cont d) NoRes τ₀ τ) :
    ∃ (Dv' : Finset 𝔸) (τ' : Cfg 𝔸 S W Fml Y) (τ₀' : Cfg 𝔸 S W Fml Z), Dv' ⊆ u'.1 ∧
      Unret u'.2.1.out.dom u'.2.1 τ₀' ∧ PRel (Cont d) NoRes τ₀' τ' ∧
      (sys M sem E).SReach (Dv, τ, q) (Dv', τ', q) ∧ u'.2.2 = u.2.2 :=
  proof_ro_follow_reach hmv hr hg hDv hU hR

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The initial singleton pools stand in the continuation relation. -/
theorem prel_one_bind {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {o : Option Fml} :
    PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) :=
  proof_ro_prel_one_bind

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- After the prefix returns, the related pool consists of its continuation. -/
theorem done_cont {T : Tbl 𝔸 W Fml} {t : 𝔸} {e : Z} {p : Part 𝔸 W Fml} {o : Option Fml}
    {τ : Cfg 𝔸 S W Fml Y} {τ₀ : Cfg 𝔸 S W Fml Z}
    (hU : Unret (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr t).putOut
        t e p).out.dom
      (((Cfg.one T t (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R Z) p o).dropThr t).putOut t e p) τ₀)
    (hR : PRel (Cont d) NoRes τ₀ τ) : τ = Cfg.one T t (d e) p o :=
  proof_ro_done_cont hU hR

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {e : Z}

/-- At any fitting start, the bound program can reach the continuation by pool steps. -/
theorem LeRet.sreach_bind (h : LeRet M sem D c (Tree.ret e) p) [MulAction (FinPerm 𝔸) E.Q]
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ D₂ : Finset 𝔸, (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind c d) p o, q)
      (D₂, Cfg.one T t (d e) p o, q) :=
  LeRet.proof_ro_sreach_bind h hD hK hF

/-- Extract validity of the selected continuation for supported, constant posts. -/
theorem ValidRuns.of_bind_ret (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (Y × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hde : Supports (↑D : Set 𝔸) (d e)) (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D (Tree.bind c d) p) :
    ValidRuns M sem (fun _ => Q₀) (fun _ => S₀) D (d e) p :=
  ValidRuns.proof_ro_of_bind_ret hW hE hsem hQ hS hde h hv

/-- Specialize to arbitrary returns and no principal stop. -/
theorem ValidRuns.of_bind_ret_univ (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (d e) p :=
  ValidRuns.proof_ro_of_bind_ret_univ hW hE hsem hd hsd h hv

end Follow

section Unit

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {p : Part 𝔸 W Fml} {e : Z}

/-- A valid bind with a return bound is equivalent to the selected continuation. -/
theorem EquivRet.bind_of_ret (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    EquivRet M sem D (Tree.bind c d) (d e) p :=
  EquivRet.proof_ro_bind_of_ret hW hM hE hI hsem hd hsd h hv

/-- A valid bind with a bottom bound is equivalent to bottom. -/
theorem EquivRet.bind_of_bot (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (h : LeRet M sem D c ⊥ p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p) :
    EquivRet M sem D (Tree.bind c d) ⊥ p :=
  EquivRet.proof_ro_bind_of_bot hW hM hE hI hsem hd hsd h hv

end Unit

section Laws

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
/-- Omit a prefix bounded by a return when its result is unused. -/
theorem EquivRet.discard_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hro : ∃ e : X, LeRet M sem D c (Tree.ret e) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    EquivRet M sem D (Tree.bind c fun _ => r) r p :=
  EquivRet.proof_ro_discard_roR hW hM hE hI hsem hro hv hv'

/-- Replace two evaluations of a read-only prefix by one and reuse its result. -/
theorem EquivRet.duplicate_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z}
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : RoR M sem D c p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun x => r x x) p) :
    EquivRet M sem D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  EquivRet.proof_ro_duplicate_roR hW hM hE hI hsem hr hro hv hv'

/-- Exchange independent read-only prefixes while keeping the continuation arguments in order. -/
theorem EquivRet.commute_roR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z}
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : RoR M sem D c₁ p)
    (hro₂ : RoR M sem D c₂ p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    EquivRet M sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  EquivRet.proof_ro_commute_roR hW hM hE hI hsem hr hro₁ hro₂ hv hv'

end Laws

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (follow_reach prel_one_bind done_cont)
end SSA.SC.Pool

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (sreach_bind)
end SSA.SC.Pool.LeRet

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.Pool.ValidRuns (of_bind_ret of_bind_ret_univ)
end SSA.SC.Pool.ValidRuns

namespace SSA.SC.Pool.EquivRet
export _root_.SSA.Pool.EquivRet (bind_of_ret bind_of_bot discard_roR duplicate_roR commute_roR)
end SSA.SC.Pool.EquivRet
