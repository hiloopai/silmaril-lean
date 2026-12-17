module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Defs

/-! Silmaril's comparisons between Neel Krishnaswami's SC backward
obligations at 6807f849 and 710257e1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V710257e1.SC.Pool.Comparison

universe u

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {bs : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

theorem proof_entry_at_false :
    BackStart M sem E own G Rs (fun _ => False) D σ x ↔
      V2e3b0cdc.SC.Pool.BackStart M sem E own G Rs D σ x := by
  constructor <;> intro h
  all_goals
    exact ⟨h.tbl, h.rout, h.priv, h.bound, h.park, h.known, h.fit, h.prodOk, h.libProd,
      h.libFix, h.seenPool, h.seenWait, h.conf, h.libConf, h.noOwn, h.shWait, h.restThr,
      h.libThr, h.libTok, h.libPrivThr, h.libOld, h.tkFree, h.gFree, h.oldTok⟩

theorem proof_step_at_false (hs : BackStepOk M sem E fz own G Rs (fun _ => False) bs) :
    V6807f849.SC.Pool.BackStepOk M sem E fz own G Rs bs := by
  intro D σ q gh v D' σ' x' hB hI hK hSh hStep hSafe hOut hOut' hP hI'
  obtain ⟨d, τ, y, h, mv⟩ := hs D σ q gh v D' σ' x' hB hI hK hSh hStep hSafe hOut hOut' hP hI'
  exact ⟨d, τ, y, Sys.Reach.move (mv false Bool.false_ne_true), h⟩

theorem proof_move_at_false (hm : BackMoveOk M sem E fz own G Rs (fun _ => False) bs) :
    V6807f849.SC.Pool.BackMoveOk M sem E fz own G Rs bs := by
  intro D σ q gh acc v D' σ' x' hB hI hK hMove hOut hOut' hP hI' hSh'
  obtain ⟨d, τ, y, h, tr⟩ := hm D σ q gh acc v D' σ' x' hB hI hK hMove hOut hOut' hP hI' hSh'
  refine ⟨d, τ, y, h, ?_, ?_⟩
  · intro _
    rcases tr with ⟨_, eq⟩ | ⟨step, _⟩ | mv
    · cases eq
      exact .refl _
    · exact Sys.Reach.step step
    · exact Sys.Reach.move mv
  · intro marked
    rcases tr with ⟨unmarked, _⟩ | ⟨_, gate⟩ | mv
    · exact (Bool.false_ne_true (unmarked.symm.trans marked)).elim
    · exact (gate marked).elim
    · subst acc
      exact ⟨_, _, .refl _, mv, .refl _⟩

end SSA.V710257e1.SC.Pool.Comparison
