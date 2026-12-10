module

public import Silmaril.Semantics.Domain.Parameterized.Defs
public import Mathlib.Order.ScottContinuity
import Silmaril.Semantics.Dataflow.Framework
import Silmaril.Proofs.Semantics.Domain.Parameterized.Continuity

/-! # Composition and least solutions of open implementations

For each rule in an inductive definition, give a monotone map from the
parameters and recursive hypotheses to the immediate conclusions. Join the
maps in the pointwise order and apply `lfp` to the join. When the result
translation is a left adjoint, `LaxSquare.iSup` and `LaxSquare.map_lfp_le`
compose one-step simulations into a simulation of the recursive definition.
With the same adjunction, exact squares give `lfp_fusion`.

The `Continuous.Thms` header adds partial recursion. `Indexed.Thms` gives
the predicate and graph interfaces, and `Iteration.Thms` applies them to
Elgot iteration. See `Silmaril.Proofs.Semantics.Domain.Parameterized.Checks`
for a client that uses these headers.
-/

public section

namespace Silmaril.Semantics.Domain.Parameterized

variable {P Q R D E B : Type*} [Preorder P] [Preorder Q]

namespace LaxSquare

variable [Preorder R] [Preorder D] [Preorder E] [Preorder B]
  {f : P →o D} {g : Q →o E} {k : P →o Q} {h : D →o E}

/-- Refinement at unchanged input and output types. -/
@[simp] theorem id_iff {f' : P →o D} :
    LaxSquare f f' OrderHom.id OrderHom.id ↔ f ≤ f' := Iff.rfl

/-- Identity implementations respect any translation. -/
theorem id (k : P →o Q) : LaxSquare OrderHom.id OrderHom.id k k := le_rfl

/-- Shrink the source or enlarge the target in the pointwise order. -/
theorem mono {f' : P →o D} {g' : Q →o E} (s : LaxSquare f g k h)
    (hf : f' ≤ f) (hg : g ≤ g') : LaxSquare f' g' k h :=
  (OrderHom.comp_mono le_rfl hf).trans (s.trans (OrderHom.comp_mono hg le_rfl))

/-- Paste successive changes of representation. -/
theorem trans {i : R →o B} {k' : Q →o R} {h' : E →o B}
    (s : LaxSquare f g k h) (t : LaxSquare g i k' h') :
    LaxSquare f i (k'.comp k) (h'.comp h) :=
  fun p => (h'.monotone (s p)).trans (t (k p))

/-- Plug the results of one pair of implementations into the next pair. -/
theorem comp {f' : D →o R} {g' : E →o B} {l : R →o B}
    (t : LaxSquare f' g' h l) (s : LaxSquare f g k h) :
    LaxSquare (f'.comp f) (g'.comp g) k l :=
  fun p => (t (f p)).trans (g'.monotone (s p))

/-- Pair implementations with a shared parameter. -/
theorem prod {f' : P →o R} {g' : Q →o B} {l : R →o B}
    (s : LaxSquare f g k h) (t : LaxSquare f' g' k l) :
    LaxSquare (f.prod f') (g.prod g') k (h.prodMap l) :=
  fun p => ⟨s p, t p⟩

/-- A body simulation preserves a simulation between approximations. -/
theorem step {F : P × D →o D} {G : Q × E →o E}
    (s : LaxSquare F G (k.prodMap h) h) (t : LaxSquare f g k h) :
    LaxSquare (step F f) (step G g) k h :=
  s.comp ((id k).prod t)

end LaxSquare

variable [CompleteLattice D] [CompleteLattice E]
  (F : P × D →o D) (G : Q × E →o E)

theorem lfp_apply (p : P) : lfp F p = (OrderHom.curry F p).lfp := rfl

@[simp] theorem lfp_unfold (p : P) : F (p, lfp F p) = lfp F p :=
  (OrderHom.curry F p).map_lfp

/-- Induction at a single parameter, with no monotonicity obligation on the invariant. -/
theorem lfp_le {p : P} {d : D} (hd : F (p, d) ≤ d) : lfp F p ≤ d :=
  (OrderHom.curry F p).lfp_le hd

/-- For a union of rules, prove the invariant once per rule. The rules can
use conclusions of any of the others in subsequent unfoldings. -/
theorem lfp_iSup_le {ι : Sort*} (rules : ι → P × D →o D) {p : P} {d : D}
    (hd : ∀ i, rules i (p, d) ≤ d) : lfp (⨆ i, rules i) p ≤ d :=
  lfp_le _ ((OrderHom.iSup_apply rules (p, d)).le.trans (iSup_le hd))

/-- Solving pointwise gives the least pre-fixed implementation in the hom lattice. -/
theorem isLeastPrefixedPoint_lfp : IsLeastPrefixedPoint (step F) (lfp F) :=
  .of_le (fun p => (lfp_unfold F p).le) fun _ hs p => lfp_le F (hs p)

theorem lfp_eq_step_lfp : lfp F = (step F).lfp :=
  (isLeastPrefixedPoint_lfp F).eq_lfp

/-- Substitute parameters before or after solving. -/
theorem lfp_reindex (k : Q →o P) :
    lfp (F.comp (k.prodMap OrderHom.id)) = (lfp F).comp k := rfl

/-- Joint Scott continuity of the body suffices for preservation of every
existing nonempty directed supremum of parameters. -/
theorem scottContinuous_lfp (hc : ScottContinuous F) : ScottContinuous (lfp F) :=
  Proofs.Semantics.Domain.Parameterized.scottContinuous_lfp F hc

variable {F G} {k : P →o Q} {h : D →o E} {u : E → D}

/-- Assemble simulations rule by rule before solving the combined system. -/
theorem LaxSquare.iSup {ι : Sort*} {f : ι → P →o D} {g : ι → Q →o E}
    (s : ∀ i, LaxSquare (f i) (g i) k h) (gc : GaloisConnection h u) :
    LaxSquare (⨆ i, f i) (⨆ i, g i) k h := fun p => by
  change h ((⨆ i, f i) p) ≤ (⨆ i, g i) (k p)
  rw [OrderHom.iSup_apply, gc.l_iSup, OrderHom.iSup_apply]
  exact iSup_mono (fun i => s i p)

/-- A left adjoint transports a forward body simulation to least solutions. -/
theorem LaxSquare.map_lfp_le (s : LaxSquare F G (k.prodMap h) h)
    (gc : GaloisConnection h u) : LaxSquare (lfp F) (lfp G) k h :=
  fun p => Dataflow.lfp_le_of_galoisConnection gc
    (OrderHom.curry F p) (OrderHom.curry G (k p)) (fun d => s (p, d))

/-- The reverse inequality only requires pre-fixed point induction. -/
theorem lfp_le_map (s : G.comp (k.prodMap h) ≤ h.comp F) :
    (lfp G).comp k ≤ h.comp (lfp F) :=
  fun p => lfp_le G ((s (p, lfp F p)).trans_eq (congrArg h (lfp_unfold F p)))

/-- An exact body square fuses through recursion when the result map is a left adjoint. -/
theorem lfp_fusion (gc : GaloisConnection h u) (s : h.comp F = G.comp (k.prodMap h)) :
    h.comp (lfp F) = (lfp G).comp k :=
  le_antisymm (LaxSquare.map_lfp_le s.le gc) (lfp_le_map s.ge)

end Silmaril.Semantics.Domain.Parameterized
