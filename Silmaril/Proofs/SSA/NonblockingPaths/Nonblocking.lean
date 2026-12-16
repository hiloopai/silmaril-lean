module

public import Silmaril.Proofs.SSA.NonblockingPaths.Named
public import Silmaril.Proofs.SSA.NonblockingPaths.Ends

/-! # Testing a history observer recovers same-path completion -/

public section

universe u

namespace SSA.NonblockingPaths.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D B N : Finset A} {c d : Tree S.R X}
  {h h' : W} {q q' : E.Q} {path : List (Move E)}

theorem nbAt_iff : M.NbAt D c h ↔ AlongPaths M D c h := by
  constructor
  · intro nb F _ G s t le hn hs fit p B N d v r
    apply (ends_iff []).mpr
    refine ⟨names_eq r, ?_⟩
    exact nb (history F) G (s, []) (t, p) le (named hn) (start_supported hs) fit B N d v (record r [])
  · intro nb F _ G s t le hn hs fit B N d v r
    obtain ⟨p, k⟩ := annotate r
    exact forget_end (nb F G s t le hn hs fit p B N d v k)

theorem psiNb_eq : M.psiNb = nonblocking M := by
  funext X _ D c h
  simp only [psiNb, nonblocking, nbAt_iff]

end SSA.NonblockingPaths.Proofs
