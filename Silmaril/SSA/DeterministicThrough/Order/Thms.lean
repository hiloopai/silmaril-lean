module

public import Silmaril.SSA.DeterministicThrough.Clean.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
import Silmaril.Proofs.SSA.DeterministicThrough.Order

/-! Refinement and its converse for Neel Krishnaswami's §7.14 (T2, T7). -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

include hw he hs in
/-- (T2) Replay alone is downward closed, even for a blocking lower thread. -/
theorem DetThru.of_le (le : LeRet M sem D c c' p) (h : DetThru M sem D c' p) :
    DetThru M sem D c p :=
  DeterministicThroughProofs.DetThru.of_le hw he hs le h

/-- A clean autonomous return rules out autonomous divergence at the same start. -/
theorem DetThruDone.not_div_of_return (h : DetThruDone M sem D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    {z : X} {r : Part A W F}
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, Cfg.oneRet T t z r o, q)) :
    ¬ (sys M sem E).Div (K, Cfg.one T t c p o, q) :=
  DeterministicThroughProofs.DetThruDone.not_div_of_return h sub st fit run

include hw he hs in
/-- (T2) Conditional existence transfers down to a nonblocking lower thread. -/
theorem DetThruDone.of_le (le : LeRet M sem D c c' p) (nb : NbR M sem (fun _ => ∅) D c p)
    (h : DetThruDone M sem D c' p) : DetThruDone M sem D c p :=
  DeterministicThroughProofs.DetThruDone.of_le hw he hs le nb h

include hw he hs in
/-- (T7) Refinement reverses below a nonblocking upper thread with replay.
Exclude divergence only at fitting quiet starts. -/
theorem DetThru.reverse_of_quiet (le : LeRet M sem D c c' p) (h : DetThru M sem D c' p)
    (nb : NbR M sem (fun _ => ∅) D c' p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t c' p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t c' p o, g)) :
    LeRet M sem D c' c p :=
  DeterministicThroughProofs.DetThru.reverse_of_quiet hw he hs le h nb nd

include hw he hs in
/-- (T7) The revised predicate gives the same converse under quiet nondivergence. -/
theorem DetThruDone.reverse_of_quiet (le : LeRet M sem D c c' p) (h : DetThruDone M sem D c' p)
    (nb : NbR M sem (fun _ => ∅) D c' p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t c' p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t c' p o, g)) :
    LeRet M sem D c' c p :=
  DeterministicThroughProofs.DetThruDone.reverse_of_quiet hw he hs le h nb nd

end SSA.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (of_le reverse_of_quiet)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (not_div_of_return of_le reverse_of_quiet)
end SSA.SC.Pool.DetThruDone
