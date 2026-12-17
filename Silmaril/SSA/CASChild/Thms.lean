module

public import Silmaril.SSA.CASChild.Defs
import Silmaril.Proofs.SSA.CASChild.Frame
import Silmaril.Proofs.SSA.CASChild.Names
import Silmaril.Proofs.SSA.CASChild.Relabel

@[expose] public section
namespace SSA.CASChild

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {p g m n : Mem A} {a : (Atomic.asigV A).Act} {b : (Atomic.asigV A).Ret a.kind}
    {B G : Finset A} {c d : Cfg A X} {v w : Views A} {z : Res A (X × Heap A)}

/-- A physical action safe on the smaller memory has the very same reply
and allocation names there. The extra history memory has not changed. -/
theorem unframe (safe : (Atomic.mach A).step a p ≠ none) (j : Join p g m)
    (h : (Atomic.mach A).ActStep a m B b n) (fr : Disjoint B (supp a)) :
    ∃ q, Join q g n ∧ (Atomic.mach A).ActStep a p B b q :=
  Proofs.unframe safe j h fr

/-- Conversely, run an owned step with any compatible frame its fresh names avoid. -/
theorem frame (j : Join p g m) (h : (Atomic.mach A).ActStep a p B b n)
    (fr : Disjoint B (supp a)) (fg : Disjoint B (supp g)) :
    ∃ q, Join n g q ∧ (Atomic.mach A).ActStep a m B b q :=
  Proofs.frame j h fr fg

/-- No thread, lock, memory history or view can learn an avoided private name. -/
theorem fresh_step (hs : RPoolStep (Atomic.mach A) c m B d n)
    (fr : Disjoint G (supp (𝔸 := A) (c, m))) (hb : Disjoint G B) :
    Disjoint G (supp (𝔸 := A) (d, n)) :=
  Proofs.fresh_step hs fr hb

/-- Reuse of a dead name cannot make it free in a return. -/
theorem Returns.support (h : Returns c m z) : supp z ⊆ supp (𝔸 := A) (c, m) :=
  Proofs.returns_supp h

/-- Transport the previously checked view comparison to any physical pool. -/
theorem garbage (σ : Pool A X) (hv : CASContinuation.ViewsEq G v w)
    (hm : CASContinuation.MemEq G m n) : Le (σ, v) m (σ, w) n :=
  Proofs.garbage σ hv hm

end
end SSA.CASChild
