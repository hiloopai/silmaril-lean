module

public import Silmaril.Calculi.SSABridge.Fragments.Defs
public import Silmaril.Calculi.SSABridge.Labels.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms

/-! # Neel Krishnaswami's parallel regions in LetParIter

This translation extends the clauses of Neel's `LTm.D` to the parallel
constructor of `Ref.RTm`. It rejects ghost operations at any depth.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Parallel

open Isotope.LetParIter (hasCase)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy}

/-- Include the ordinary label calculus in the grammar of assertion-bearing regions. -/
def ofLab (I : SSA.Ref.Model N S W) {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} :
    SSA.LTm S Γ L P → SSA.Ref.RTm I Γ L P
  | .stoup => .stoup
  | .fst t => .fst (ofLab I t)
  | .snd t => .snd (ofLab I t)
  | .pair t u => .pair (ofLab I t) (ofLab I u)
  | .top => .top
  | .lam r => .lam (ofLab I r)
  | .fix s t => .fix (ofLab I s) (ofLab I t)
  | .app t v => .app (ofLab I t) v
  | .let_ v r => .let_ v (ofLab I r)
  | .op f v r => .op f v (ofLab I r)
  | .letpair v r => .letpair v (ofLab I r)
  | .case v r s => .case v (ofLab I r) (ofLab I s)
  | .abort v => .abort v
  | .slet t u => .slet (ofLab I t) (ofLab I u)

abbrev Code (S : SSA.Sig) := Isotope.LetParIter.Tm Empty (Op S)

/-- Substitute the embedded pure value at each in-scope index. -/
def values {Δ : SSA.Ctx S} (σ : SSA.Subst Γ Δ) : Fin Γ.length → Code S Δ.length :=
  fun i => Isotope.LetParIter.embed (substitution σ i)

/-- As in `LTm.sletD`, only a label computation has an ambient argument binder. -/
def sequence (Γ : SSA.Ctx S) : (P : S.CTy) → Code S (P.ext Γ).length →
    Code S (Γ.length + 1) → Code S (P.ext Γ).length
  | .reg, a, b => .let₁ a b
  | .lab _, a, b => .let₁ a b.underBinder

/-- Compile value, label and feedback constructs. Parallel regions evaluate
both branches, then bind their results in the original order. -/
def lower {I : SSA.Ref.Model N S W} :
    {Γ : SSA.Ctx S} → {L : S.LTy} → {P : S.CTy} →
    SSA.Ref.RTm I Γ L P → Option (Code S (P.ext Γ).length)
  | _, _, _, .stoup => some (.bv 0)
  | _, _, _, .fst t => return (← lower t).underBinder.instantiate (.inl hasCase (.bv 0))
  | _, _, _, .snd t => return (← lower t).underBinder.instantiate (.inr hasCase (.bv 0))
  | _, _, _, .pair t u => return .case hasCase (.bv 0) (← lower t).underBinder (← lower u).underBinder
  | _, _, _, .top => some (.abort hasCase (.bv 0))
  | Γ, _, _, .lam (A := A) r => lower (Γ := A :: Γ) (P := .reg) r
  | _, _, _, .fix s t => return .let₁ (.iter rfl (.bv 0) (← lower t).underBinder) (← lower s).underBinder
  | _, _, _, .app t v => return (← lower t).instantiate (toParIter v)
  | _, _, _, .let_ v r => return .let₁ (toParIter v) (← lower r)
  | _, _, _, .op f v r => return .let₁ (.op (.imp f) (toParIter v)) (← lower r)
  | _, _, _, .letpair v r => return .let₂ (toParIter v) (← lower r)
  | _, _, _, .case v r s => return .case hasCase (toParIter v) (← lower r) (← lower s)
  | _, _, _, .abort v => some (.abort hasCase (toParIter v))
  | Γ, _, P, .slet t u => return sequence Γ P (← lower u) (← lower t)
  | _, _, _, .par r s t => return .let₂ (.par (← lower r) (← lower s)) (← lower t)
  | _, _, _, .inhale .. | _, _, _, .exhale .. | _, _, _, .observe .. | _, _, _, .new .. => none

end Silmaril.Calculi.SSABridge.Parallel
