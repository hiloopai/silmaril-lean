module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffREnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffREnd.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem rest_of_not_div {St : Type*} {U : Sys St} {s : St} (h : ¬ U.Div s) :
    ∃ s', U.SReach s s' ∧ ¬ U.bot s' ∧ ∀ s'', ¬ U.step s' s'' :=
  proof_rest_of_not_div h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Env.quiet_no_move (q : (Env.quiet 𝔸 W Fml X).Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X)
    (acc : Bool) (q' : (Env.quiet 𝔸 W Fml X).Q) : ¬ (Env.quiet 𝔸 W Fml X).move q B N l acc q' :=
  Env.proof_quiet_no_move q B N l acc q'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem Env.quiet_named (G : Finset 𝔸) : (Env.quiet 𝔸 W Fml X).Named G :=
  Env.proof_quiet_named G

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.of_start {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    HasStart S X sem D p :=
  HasStart.proof_of_start hD hK hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.mono (h : HasStart S X sem D' p) (hD : D ⊆ D') : HasStart S X sem D p := by
  obtain ⟨E, _, D₁, q, t, T, o, hD₁, hK, hF⟩ := h
  exact ⟨E, inferInstance, D₁, q, t, T, o, hD.trans hD₁, hK, hF⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.more (h : HasStart S X sem D p) (s : Finset 𝔸) :
    HasStart S X sem (D ∪ s) p :=
  HasStart.proof_more h s

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.quiet (h : HasStart S X sem D p) :
    ∃ (D₁ : Finset 𝔸) (g : Part 𝔸 W Fml) (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ ∧
      Start (Env.quiet 𝔸 W Fml X) D₁ T t p o g ∧
      ∀ c : Tree (thrSigF 𝔸 Fml S).R X, Fits sem (Cfg.one T t c p o) g :=
  HasStart.proof_quiet h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem fitsAt_one_cast {Y : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R Y} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z :=
  proof_fitsAt_one_cast h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem HasStart.cast {Y : Type u} [Nominal 𝔸 Y] (h : HasStart S X sem D p) :
    HasStart S Y sem D p :=
  HasStart.proof_cast h

theorem LeR.of_not_hasStart (h : ¬ HasStart S X sem D p) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') : LeR M sem Sp D c c' p :=
  LeR.proof_of_not_hasStart h hc hc'

theorem RoR.of_not_hasStart (h : ¬ HasStart S X sem D p) (hc : Supports (↑D : Set 𝔸) c) :
    RoR M sem D c p :=
  RoR.proof_of_not_hasStart h hc

section Ret

variable {E : Env 𝔸 W Fml X} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem one_done_pool :
    (((Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o).dropThr t).putOut t x
      p).pool.dom = ∅ :=
  proof_one_done_pool

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem one_done_out :
    (((Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o).dropThr t).putOut t x
      p).out.val t = some (x, p) :=
  proof_one_done_out

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem reach_ret_quiet (hmv : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h0 : u.2.1 = Cfg.one T t (Tree.ret x) p o ∨
      u.2.1 = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) :
    (u'.2.1 = Cfg.one T t (Tree.ret x) p o ∨
      u'.2.1 = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) ∧ u'.2.2 = u.2.2 :=
  proof_reach_ret_quiet hmv hr h0

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_div_ret {D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h0 : σ = Cfg.one T t (Tree.ret x) p o ∨
      σ = ((Cfg.one T t (Tree.ret x) p o).dropThr t).putOut t x p) :
    ¬ (sys M sem E).Div (D₁, σ, q) :=
  proof_not_div_ret h0

end Ret

namespace LeRet

variable {e e' : X}

/-- For a fitting start with a quiet observer the pool can return the bound. -/
theorem exists_end (h : LeRet M sem D c (Tree.ret e) p) {E : Env 𝔸 W Fml X}
    [MulAction (FinPerm 𝔸) E.Q] (hmv : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Ends M sem E D₁ (Cfg.one T t c p o) q
      (((Cfg.one T t (Tree.ret e) p o).dropThr t).putOut t e p) q :=
  proof_exists_end h hmv hD hK hF

/-- On parts admitting a start, two return bounds agree. -/
theorem ret_unique (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    (h' : LeRet M sem D c (Tree.ret e') p) : e = e' :=
  proof_ret_unique hs h h'

theorem not_bot (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    (h0 : LeRet M sem D c ⊥ p) : False :=
  proof_not_bot hs h h0

theorem mem_post (hs : HasStart S X sem D p) (h : LeRet M sem D c (Tree.ret e) p)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) : ∃ D', D ⊆ D' ∧ (e, p) ∈ Post D' :=
  proof_mem_post hs h hv

theorem supp_ret (h : LeRet M sem D c (Tree.ret e) p) : supp e ⊆ D :=
  proof_supp_ret h

end LeRet

theorem Cfg.smul_one (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (Cfg.one T t c p o : Cfg 𝔸 S W Fml X) = Cfg.one (π • T) (π t) (π • c) (π • p) (π • o) :=
  Cfg.proof_smul_one π T t c p o

/-- The initial part and code determine the names needed for an admitted return. -/
theorem LeRet.supp_ret_of_forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} {e : X} (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : HasStart S X sem D p) (h : LeRet M sem (D ∪ s) c (Tree.ret e) p) : supp e ⊆ D :=
  LeRet.proof_supp_ret_of_forget hW hE hsem hc hp hs h

/-- Remove extra names using support for the program and part. -/
theorem RoR.forget (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hp : supp p ⊆ D) (h : RoR M sem (D ∪ s) c p) : RoR M sem D c p :=
  RoR.proof_forget hW hE hsem hv hp h

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool.Cfg
export _root_.SSA.Pool.Cfg (smul_one)
end SSA.SC.Pool.Cfg

namespace SSA.SC.Pool.Env
export _root_.SSA.Pool.Env (quiet quiet_named quiet_no_move)
end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.quiet
export _root_.SSA.Pool.Env.quiet (instMulAction)
end SSA.SC.Pool.Env.quiet

namespace SSA.SC.Pool
export _root_.SSA.Pool (HasStart fitsAt_one_cast not_div_ret one_done_out one_done_pool
  reach_ret_quiet rest_of_not_div)
end SSA.SC.Pool

namespace SSA.SC.Pool.HasStart
export _root_.SSA.Pool.HasStart (cast mono more of_start quiet)
end SSA.SC.Pool.HasStart

namespace SSA.SC.Pool.LeR
export _root_.SSA.Pool.LeR (of_not_hasStart)
end SSA.SC.Pool.LeR

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (exists_end mem_post not_bot ret_unique supp_ret supp_ret_of_forget)
end SSA.SC.Pool.LeRet

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (forget of_not_hasStart)
end SSA.SC.Pool.RoR
