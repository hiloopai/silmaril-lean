module

public import Silmaril.SSA.MLIRSSA.CF.Graph.Defs
public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.Proofs.SSA.MLIRSSA.CF.Graph.Reachability

/-! Finite return correspondence for arbitrary cycles and block-argument profiles. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Frame)

variable {O : OpSignature} {I R : List Width} {D E : List (List Width)}

/-- Relational observation of a graph. The block count is hidden. -/
def returns (ev : Eval O) (g : Graph O D I R) (x : Env I) (y : Env R) : Prop :=
  ∃ fuel, g.run ev fuel x = some y

/-- The well-formed flat SSA program with Krishnaswami's dominance derivation. -/
noncomputable def ordinary (g : Graph O D I R) : SSA.Ord.WfProg (vocab O) [layout I] [layout R] :=
  (lexical g).strict.erase

theorem ordinary_eqv (g : Graph O D I R) :
    SSA.Rgn.Eqv ((ordinary g).der.reg (ordinary g).prog) (lexical g) := by
  unfold ordinary
  rw [SSA.Ord.SRgn.reg_erase]
  exact (lexical g).strict_eqv

/-- The transfer retains the invariant suffix and passes all edge operands simultaneously. -/
theorem successor_eval (ev : Eval O) (g : Graph O D I R) (x : Env I) (fr : Frame (Label D)) :
    (interp ev).interpL (successors g (slot O fr.label)).tr (initial ev x, payload fr.args) =
      {reply ev (execute ev (g.block fr.label) (fr.args.append x))} :=
  Proofs.MLIRSSA.CF.successor_eval ev g x fr

/-- Characterize the entire relation, including the absence of spurious jumps. -/
theorem lexical_returns (ev : Eval O) (g : Graph O D I R) (x : Env I)
    (v : (interp ev).ty (SSA.lty [layout R]).erase) :
    v ∈ (interp ev).interpL (lexical g).tr (initial ev x) ↔
      ∃ n y, g.run ev n x = some y ∧ v = resultTag ev y :=
  Proofs.MLIRSSA.CF.lexical_returns ev g x v

theorem resultTag_injective (ev : Eval O) : Function.Injective (resultTag (R := R) ev) :=
  fun _ _ h => (payloadEquiv R).injective (Sum.inr.inj h)

theorem lexical_iff (ev : Eval O) (g : Graph O D I R) (x : Env I) (y : Env R) :
    resultTag ev y ∈ (interp ev).interpL (lexical g).tr (initial ev x) ↔ returns ev g x y := by
  rw [lexical_returns]
  simp only [(resultTag_injective ev).eq_iff, exists_eq_right', returns]

theorem ordinary_iff (ev : Eval O) (g : Graph O D I R) (x : Env I) (y : Env R) :
    resultTag ev y ∈ (interp ev).interpL ((ordinary g).der.reg (ordinary g).prog).tr (initial ev x)
      ↔ returns ev g x y := by
  rw [(interp ev).sound_lab (ordinary_eqv g)]
  exact lexical_iff ev g x y

/-- An equational proof about extracted regions validates a rewrite even if it
changes the number of blocks or the number of steps to termination. -/
theorem validate_eqv (ev : Eval O) {g : Graph O D I R} {h : Graph O E I R}
    (cert : SSA.Rgn.Eqv (lexical g) (lexical h)) : returns ev g = returns ev h := by
  funext x y
  rw [← lexical_iff, ← lexical_iff, (interp ev).sound_lab cert]

/-- A permutation certificate on the strict blocks with exact free interfaces suffices. -/
theorem validate_reorder (ev : Eval O) {g : Graph O D I R} {h : Graph O E I R}
    (cert : (lexical g).strict.blocks.Reorder (lexical h).strict.blocks) :
    returns ev g = returns ev h :=
  validate_eqv ev ((lexical g).strict_eqv.symm.trans
    ((SSA.Ord.SRgn.eqv_of_reorder _ _ cert).trans (lexical h).strict_eqv))

end Silmaril.MLIRSSA.CF
