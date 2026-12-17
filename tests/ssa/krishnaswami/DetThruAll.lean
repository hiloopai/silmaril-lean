module

import Silmaril.SSA.KrishnaswamiDetThruAll.Thms
import Silmaril.SSA.DeterministicThrough.Compatibility.Thms

/-! Neel Krishnaswami's b0560279 release alongside Silmaril's independent
SC replay proofs. Use both versioned pool spellings without changing the
original meaning of `SSA.Pool.DetThru`. -/

universe u

namespace SSA.DetThruAllClient

open Nom SepAlg
open scoped ProdAlg

section Thread

open Pool

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hl : ∀ a, M.LocalAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

-- Same conclusion by two routes. Locality supplies persistence for the independent proof.
include hw he hi hl h0 hs in
example : V4b3f8f5b.SC.Pool.DetConv M sem ∧ Vb0560279.Pool.DetConv M sem :=
  ⟨Vb0560279.SC.Pool.detConv hw he hi hl h0 hs,
    Pool.detConv_of_progress hw he hs hi (fun a => (hl a).persAct) h0⟩

-- Compare arbitrary empty solo endpoints. The result and part use the *same* permutation.
include hw he hi hl h0 hs in
example (support : Supports (↑D : Set A) c) (det : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {K L H : Finset A}
    {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ τ : Cfg A S W F X}
    (sub : D ⊆ K) (start : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (left : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q)) (empty : σ.pool.dom = ∅)
    (right : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (H, τ, q)) (empty' : τ.pool.dom = ∅) :
    ∃ z r z' r', σ = Cfg.oneRet T t z r o ∧ τ = Cfg.oneRet T t z' r' o ∧
      ∃ π : FinPerm A, (∀ a ∈ K, π a = a) ∧ π • z = z' ∧ π • r = r' := by
  obtain ⟨z, r, rfl⟩ := Vb0560279.SC.Pool.DetR.done_of_end hw he hi hl h0 hs
    support det sub start fit left empty
  obtain ⟨z', r', rfl⟩ := Vb0560279.Pool.DetR.done_of_end hw he hi hl h0 hs
    support det sub start fit right empty'
  exact ⟨z, r, z', r', V54a6cc9d.SC.Pool.Cfg.done_eq_oneRet ..,
    V54a6cc9d.SC.Pool.Cfg.done_eq_oneRet ..,
    Vb0560279.Pool.DetR.done_unique hw he hi hl h0 hs support det sub start fit left right⟩

-- Both generations of the return comparison remain available.
example {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    (K : Finset A) (T : Tbl A W F) (t : A) (z : X) (o : Option F) (q : E.Q) :
    ShLeB387 M sem E K (D, Cfg.one T t (Tree.ret z) p o, q)
      (D, Vb0560279.Pool.Cfg.done T t z p o, q) :=
  Vb0560279.Pool.ShLe.ret_done K D T t z p o q

example {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    (K : Finset A) (T : Tbl A W F) (t : A) (z : X) (o : Option F) (q : E.Q)
    (known : Known E D (Cfg.one (S := S) T t (Tree.ret z) p o) q) :
    ShLeB387 M sem E K (D, Cfg.one T t (Tree.ret z) p o, q)
      (D, Vb0560279.SC.Pool.Cfg.done T t z p o, q) :=
  V54a6cc9d.SC.Pool.ShLe.ret_done known

end Thread

section Heap

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16)

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

example (D : Finset A) (w : Heap A) :
    ¬ V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D (Tree.thrF (Tree.op (flipS A).ch)) (w, emp) :=
  (Vb0560279.SC.Std.flip_not_detR D w).2

example (uniform : ∀ b, R b .fixUnif → (poolEqRuns A).Unif) (noRo : ∀ b, ¬ R b .roInv)
    {b : Bool} {j : CEqJ (thr A)}
    (der : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns A) :=
  Vb0560279.SC.Std.CEq.sound_std_order_det uniform (fun b enabled => (noRo b enabled).elim) der

end Heap

end SSA.DetThruAllClient
