module

public import Silmaril.SSA.ContextsComparison.Observed.Defs

/-! # Transferring the original closed comparison to a syntactic context -/

public section

namespace SSA.ContextsComparison.Observed.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {S : Sig} {W : Type} [NomSepAlg A W] {I : Model A S W} {T : ThrModel I}
  {G H : Ctx S} {k l : S.LTy} {K : LTyR T.parts G k} {P : CAssn T G}
  {C : CCtx T G k H l .reg} {L : LTyR T.parts H l} {γ : I.env H} {o : Obs} {D : Finset A}
  {Φ : Pool.Fill A I.sig T.Fml (regHoles I G k) → T.Tr (I.lab l)}
  {h g w : W} {s t : CTm T G k .reg}

theorem plug (rep : Represents K P C L γ o D h Φ)
    (hs : Pool.Fill.Has I.Mt T.sem (regTy K P) ∅ (regFill s)) (hg : supp g ⊆ D) (j : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (Φ (regFill s))))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug s).den γ)))) w := by
  have eq := rep.2 (.ofTerm s) hs g w hg j
  simp only [ContextHoles.Filling.ofTerm_toFill] at eq
  erw [ContextHoles.eval_plug] at eq
  exact eq

theorem transfer (rep : Represents K P C L γ o D h Φ)
    (eq : Pool.Fill.CtxEq I.Mt T.sem (regTy K P) ∅ (regFill s) (regFill t))
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (j : Join h g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug s).den γ)))) w =
      I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug t).den γ)))) w := by
  rw [← plug rep eq.1 hg j, ← plug rep eq.2.1 hg j]
  exact eq.2.2 _ Φ _ D h g w rep.1 (Finset.empty_subset _) hh hg j

end SSA.ContextsComparison.Observed.Proofs
