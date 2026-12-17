module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRConv.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Freezing the moves preserves the naming conditions. -/
theorem Env.Named.noMv {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : E.noMv.Named G :=
  Env.Named.proof_ro_noMv hN

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}

/-- The initial observer state remains admissible with moves disabled. -/
theorem Start.noMv [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (h : Start E D T t p o q) :
    Start E.noMv D T t p o q :=
  Start.proof_ro_noMv h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Every finite path with moves disabled consists of pool steps in the original system. -/
theorem noMv_sreach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E.noMv).Reach u u') : (sys M sem E).SReach u u' :=
  proof_ro_noMv_sreach h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Autonomous divergence persists when the observer can move again. -/
theorem noMv_div {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E.noMv).Div u) :
    (sys M sem E).Div u :=
  proof_ro_noMv_div h

section Moves

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Replay an observer move with a different principal tree. -/
theorem Move.one_start {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    (h : Move sem (Cfg.one T t c p o) g l σ₁ g') (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ T₁ : Tbl 𝔸 W Fml, σ₁ = Cfg.one T₁ t c p o ∧
      Move sem (Cfg.one T t c' p o) g l (Cfg.one T₁ t c' p o) g' :=
  Move.proof_ro_one_start h c'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Replay the system move and retain the larger reservation and the fitting frame. -/
theorem emove_one {D₁ : Finset 𝔸} {q : E.Q} {acc : Bool}
    {s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D₁, Cfg.one T t c p o, q) acc s')
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ T' : Tbl 𝔸 W Fml, s'.2.1 = Cfg.one T' t c p o ∧ D₁ ⊆ s'.1 ∧
      Fits sem (Cfg.one T' t c' p o) (E.part s'.2.2) ∧
      (sys M sem E).move (D₁, Cfg.one T t c' p o, q) acc (s'.1, Cfg.one T' t c' p o, s'.2.2) :=
  proof_ro_emove_one hm c'

end Moves

section RetConv

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {e : X}

/-- The configuration after the comparison return refines the initial pool. -/
theorem LeRet.poolLe_done (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRet M sem D c (Tree.ret e) p) [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    PoolLe M sem E D₁ (((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p)
      (Cfg.one T t c p o) q :=
  LeRet.proof_ro_poolLe_done hW hE hsem h hD hK hF

/-- Split a path at the return step, if it occurred. -/
theorem reach_ret_cases [MulAction (FinPerm 𝔸) E.Q] (c : Tree (thrSigF 𝔸 Fml S).R X)
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    (he : Supports (↑D₁ : Set 𝔸) (Tree.ret e : Tree (thrSigF 𝔸 Fml S).R X))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.ret e) p o, q) u') :
    (∃ T' : Tbl 𝔸 W Fml, u'.2.1 = Cfg.one T' t (Tree.ret e) p o ∧ D₁ ⊆ u'.1 ∧
      Start E u'.1 T' t p o u'.2.2 ∧ Fits sem (Cfg.one T' t c p o) (E.part u'.2.2) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (u'.1, Cfg.one T' t c p o, u'.2.2)) ∨
    (∃ (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml) (q₂ : E.Q), D₁ ⊆ D₂ ∧ Start E D₂ T₂ t p o q₂ ∧
      Fits sem (Cfg.one T₂ t c p o) (E.part q₂) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.one T₂ t c p o, q₂) ∧
      (sys M sem E).Reach
        (D₂, ((Cfg.one T₂ t (Tree.ret e) p o).dropThr t).putOut t e p, q₂) u') :=
  proof_ro_reach_ret_cases c hK hF he hr

/-- Refinement of a return is reversible without assuming the existence of a start. -/
theorem LeRet.ret_conv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : LeRet M sem D c (Tree.ret e) p) : LeRet M sem D (Tree.ret e) c p :=
  LeRet.proof_ro_ret_conv hW hE hsem h

end RetConv

section BotConv

variable {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Replay the observer path of a bottom thread beside any replacement tree. -/
theorem reach_bot_one [MulAction (FinPerm 𝔸) E.Q] (c : Tree (thrSigF 𝔸 Fml S).R X)
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t ⊥ p o, q) u') :
    ∃ T' : Tbl 𝔸 W Fml, u'.2.1 = Cfg.one T' t ⊥ p o ∧ D₁ ⊆ u'.1 ∧
      Start E u'.1 T' t p o u'.2.2 ∧ Fits sem (Cfg.one T' t c p o) (E.part u'.2.2) ∧
      (sys M sem E).Reach (D₁, Cfg.one T t c p o, q) (u'.1, Cfg.one T' t c p o, u'.2.2) :=
  proof_ro_reach_bot_one c hK hF hr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A singleton pool has a live principal. -/
theorem one_dom_ne {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {o : Option Fml} :
    (Cfg.one T t c p o).pool.dom ≠ ∅ :=
  proof_ro_one_dom_ne

/-- A tree below bottom admits autonomous divergence at every fitting start. -/
theorem LeRet.div_of_le_bot (h : LeRet M sem D c ⊥ p) [MulAction (FinPerm 𝔸) E.Q]
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    (sys M sem E).Div (D₁, Cfg.one T t c p o, q) :=
  LeRet.proof_ro_div_of_le_bot h hD hK hF

/-- Refinement of bottom is reversible without extra machine laws. -/
theorem LeRet.bot_conv (h : LeRet M sem D c ⊥ p) : LeRet M sem D ⊥ c p :=
  LeRet.proof_ro_bot_conv h

end BotConv

/-- A read-only tree is equivalent on runs to one return or to bottom. -/
theorem RoR.equiv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : RoR M sem D c p) :
    (∃ e : X, EquivRet M sem D c (Tree.ret e) p) ∨ EquivRet M sem D c ⊥ p :=
  RoR.proof_ro_equiv hW hE hsem h

/-- Either two-sided comparison supplies the read-only bound. -/
theorem RoR.of_equiv {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : (∃ e : X, EquivRet M sem D c (Tree.ret e) p) ∨ EquivRet M sem D c ⊥ p) :
    RoR M sem D c p :=
  RoR.proof_ro_of_equiv h

end Pool

end SSA

namespace SSA.SC.Pool.Env.Named
export _root_.SSA.Pool.Env.Named (noMv)
end SSA.SC.Pool.Env.Named

namespace SSA.SC.Pool.Start
export _root_.SSA.Pool.Start (noMv)
end SSA.SC.Pool.Start

namespace SSA.SC.Pool
export _root_.SSA.Pool (noMv_sreach noMv_div emove_one reach_ret_cases reach_bot_one one_dom_ne)
end SSA.SC.Pool

namespace SSA.SC.Pool.Move
export _root_.SSA.Pool.Move (one_start)
end SSA.SC.Pool.Move

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (poolLe_done ret_conv div_of_le_bot bot_conv)
end SSA.SC.Pool.LeRet

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (equiv of_equiv)
end SSA.SC.Pool.RoR
