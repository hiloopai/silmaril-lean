module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThru.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThru.Thread.DetThruOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruOrder.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

open _root_.SSA.Sys

variable {St St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem Sim.sreach (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.SReach u u') :
    ∃ v', V.SReach v v' ∧ R u' v' :=
  Proofs.Sys.Sim.sreach hS hR h

end Sys

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section Done

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {z : X} {r : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.done_pool : (Cfg.done T t z r o : Cfg 𝔸 S W Fml X).pool.dom = ∅ :=
  Proofs.SC.Pool.Cfg.done_pool

theorem Cfg.smul_done (π : FinPerm 𝔸) :
    π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) =
      Cfg.done (π • T) (π t) (π • z) (π • r) (π • o) :=
  Proofs.SC.Pool.Cfg.smul_done π

theorem Start.smul_done [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {p : Part 𝔸 W Fml} {q : E.Q}
    (hK : Start E D₁ T t p o q) {π : FinPerm 𝔸} (hπ : ∀ a ∈ D₁, π a = a) (z : X)
    (r : Part 𝔸 W Fml) :
    π • (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = Cfg.done T t (π • z) (π • r) o ∧ π • q = q :=
  Proofs.SC.Pool.Start.smul_done hK hπ z r

end Done

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_noMv {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).SReach u u') : (sys M sem E.noMv).SReach u u' :=
  Proofs.SC.Pool.sreach_noMv h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem div_noMv {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Div u) :
    (sys M sem E.noMv).Div u :=
  Proofs.SC.Pool.div_noMv h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_step_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : ¬ (sys M sem E).step (D, σ, q) u' :=
  Proofs.SC.Pool.not_step_empty he u'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_div_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅) :
    ¬ (sys M sem E).Div (D, σ, q) :=
  Proofs.SC.Pool.not_div_empty he

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem reach_noMv_empty {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (he : σ.pool.dom = ∅)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E.noMv).Reach (D, σ, q) u') :
    u' = (D, σ, q) :=
  Proofs.SC.Pool.reach_noMv_empty he h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem exists_end_of_not_div {D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (hnb : ∀ q', ¬ StuckAt M sem E.noMv D₁ σ q q') (hnd : ¬ (sys M sem E).Div (D₁, σ, q)) :
    ∃ D' σf, (sys M sem E).SReach (D₁, σ, q) (D', σf, q) ∧ σf.pool.dom = ∅ :=
  Proofs.SC.Pool.exists_end_of_not_div hnb hnd

section Le

variable [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}

theorem LeRet.sreach_end (h : LeRet M sem D c c' p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q))
    (he : σf.pool.dom = ∅) :
    ∃ D'', (sys M sem E).SReach (D₁, Cfg.one T t c' p o, q) (D'', σf, q) :=
  Proofs.SC.Pool.LeRet.sreach_end h hD hK hF hr he

theorem LeRet.div_start (h : LeRet M sem D c c' p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hd : (sys M sem E).Div (D₁, Cfg.one T t c p o, q)) :
    (sys M sem E).Div (D₁, Cfg.one T t c' p o, q) :=
  Proofs.SC.Pool.LeRet.div_start h hD hK hF hd

end Le

theorem ShLe.names [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G D : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : ShLeB387 M sem E G u (D, σ, q)) (hK : Known E D σ q) (hG : G ⊆ D) (D' : Finset 𝔸) :
    ShLeB387 M sem E G u (D', σ, q) :=
  Proofs.SC.Pool.ShLe.names hW hE hsem h hK hG D'

namespace DetThru

variable [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}

theorem done_of_end (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q)) (he : σf.pool.dom = ∅) :
    ∃ z r, σf = Cfg.done T t z r o :=
  Proofs.SC.Pool.DetThru.done_of_end h hD hK hF hr he

/-- The existence of a contextual end rules out divergence at this start. -/
theorem not_div (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (hend : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t c p o) q σ' q') :
    ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) :=
  Proofs.SC.Pool.DetThru.not_div h hD hK hF hend

/-- Two step-only completions agree up to one permutation fixing the initial names. -/
theorem done_unique (h : DetThru M sem D c p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D₂ D₃ : Finset 𝔸} {z z' : X}
    {r r' : Part 𝔸 W Fml}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q))
    (hr' : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₃, Cfg.done T t z' r' o, q)) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ π • z = z' ∧ π • r = r' :=
  Proofs.SC.Pool.DetThru.done_unique h hD hK hF hr hr'

/-- A nonblocking lower tree inherits replay from an upper tree in the return order. -/
theorem of_le (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c p) : DetThru M sem D c p :=
  Proofs.SC.Pool.DetThru.of_le hW hE hsem hle h hnb

/-- Remove extra reserved names when the smaller set supports the tree. -/
theorem forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (h : DetThru M sem (D ∪ s) c p) : DetThru M sem D c p :=
  Proofs.SC.Pool.DetThru.forget hW hE hsem hc h

/-- Reverse a return refinement when the upper tree replays, cannot block and cannot diverge. -/
theorem conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hle : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (hnb : NbR M sem (fun _ => ∅) D c' p)
    (hnd : ∀ (E : SSA.Pool.Env 𝔸 W Fml X) (D₁ : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml)
      (q : E.Q), D ⊆ D₁ → ¬ (sys M sem E).Div (D₁, Cfg.one T t c' p o, q)) :
    LeRet M sem D c' c p :=
  Proofs.SC.Pool.DetThru.conv hW hE hsem hle h hnb hnd

end DetThru

end SC.Pool

end SSA.V54a6cc9d
