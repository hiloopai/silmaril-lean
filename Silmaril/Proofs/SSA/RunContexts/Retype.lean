module

public import Silmaril.SSA.RunContexts.Defs
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/-! Embed Neel Krishnaswami's six program formers into the grammar on runs. -/

public section
namespace SSA.RunContexts.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s : Finset A} {r r' r'' : Fill A S F H}
  {X : Type u} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp Sp' : Finset A → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {h f w : W}

-- Generalize the target posts so that consequence can cross an intermediate
-- judgment whose posts need not be monotone.
theorem retype (ctx : HoledRev M sem ty Φ Q Sp D p)
    (hQ : Q ≤ Q') (hS : Sp ≤ Sp') (mQ : Monotone Q') (mS : Monotone Sp') :
    HoledRuns M sem ty Φ Q' Sp' D p := by
  induction ctx generalizing Sp' with
  | tree hs =>
    exact .tree ((hs.conseq hQ hS).validRuns (fun _ _ h => mQ h) (fun _ _ h => mS h))
  | hole hj hp ha hn hpost =>
    exact .hole hj hp ha hn (fun K => (hpost K).trans (hQ K))
  | bind m₁ _ hsub hs _ _ ih ih' =>
    exact .bind m₁ (fun _ _ h => mS h) hsub hs
      (ih le_rfl le_rfl (fun _ _ h => m₁ _ _ h) monotone_const)
      (fun K x q hk hx hq => ih' K x q hk hx hq hQ hS mQ mS)
  | fork hp hc hj hv ha hk _ _ ih ih' =>
    exact .fork hp hc hj hv ha hk
      (fun a ha pc pp hc hj => ih a ha pc pp hc hj le_rfl le_rfl monotone_const monotone_const)
      (fun a ha pc pp pp' hc hj ht => ih' a ha pc pp pp' hc hj ht hQ hS mQ mS)
  | loop mJ hsub hs _ ha hp ih =>
    refine .conseq (.loop mJ hsub hs ?_ ha hp) (fun _ => Set.Subset.rfl) hS
    intro K a q hk ha hq
    refine ih K a q hk ha hq ?_ le_rfl ?_ monotone_const
    · rintro L ⟨x | y, p⟩ hm
      · exact hQ L hm
      · exact hm
    · rintro L N h ⟨x | y, p⟩ hm
      · exact mQ h hm
      · exact mJ L N h hm
  | conseq _ hq hs ih =>
    exact ih (fun K => (hq K).trans (hQ K)) (fun K => (hs K).trans (hS K)) mQ mS

theorem trans (a : CtxLe M sem ty s r r') (b : CtxLe M sem ty s r' r'') :
    CtxLe M sem ty s r r'' := by
  refine ⟨a.left, b.right, fun ctx hd hj => ?_⟩
  obtain ⟨L, K, hl, hk, h⟩ := a.test ctx hd hj
  obtain ⟨K', R, hk', hr, h'⟩ := b.test ctx hd hj
  obtain rfl : K = K' := Option.some.inj (hk.symm.trans hk')
  exact ⟨L, R, hl, hr, h.trans h'⟩

end SSA.RunContexts.Proofs
