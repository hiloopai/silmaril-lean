module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.ChildStops.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ChildStops.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# In the tree of a term, no child of a `fork` returns (equations.md 4.12, `fork-join`)

The child of a `fork` in the tree of a term is `c ; stop`.  So no leaf `ret` of the tree of a term is
below the child of a `fork`, which is what `fork-join` asks of its body (`Tree.ChildStops`,
`Thread/ChildStops.lean`).

* `Tree.noRet_stopT`: the tree that stops its thread has no leaf `ret`.
* `Ref.CSemStops`: the property, of the denotation of a label term (at each exit) or of a region.
* `Ref.CTm.den_stops`: **every term has it.**  `CTm.den_childStops`: for a region.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Tree

variable {𝔸 : Type} {Fml : Type} {S : ActSig.{0}} {X : Type}

/-- The tree that stops its thread has no leaf `ret`. -/
theorem noRet_stopTD16 : NoRet (stopT : Tree (thrSigF 𝔸 Fml S).R X) :=
  (congrArg NoRet (thrOp_bind (S := S) (Fml := Fml) (𝔸 := 𝔸) (X := X) .stop PUnit.unit
    fun e : PEmpty => e.elim)).mpr (noRet_node fun e : PEmpty => e.elim)

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- No leaf `ret` of the denotation is below the child of a `fork`. -/
@[reducible]
def CSemStopsD16 (T : ThrModelD16 I) (l : S.LTy) : (P : S.CTy) → CSemD16 T l P → Prop
  | .lab _, f => ∀ e, Tree.ChildStops (f e)
  | .reg, c => Tree.ChildStops c

end Ref

end SSA
