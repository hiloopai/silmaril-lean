module

public import Silmaril.SSA.IndexedKrishnaswami.Packets
public import Silmaril.SSA.IndexedKrishnaswami.Nesting
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Packets

/-! # Exact expansion and lexical realization of the pure MLIR compiler -/

@[expose] public section

namespace SSA.Indexed.MLIR

open Silmaril.MLIRSSA (sig packet)

variable {d : Dialect} (layout : Layout d) {S : Silmaril.MLIR.Institution.Signature false}
  {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem term_expand {s : S.Ty} (t : Silmaril.MLIR.Institution.Term S Γ s) :
    (term layout t).expand = Silmaril.MLIRSSA.term t :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.term_expand layout t

/-- Literal equality of intrinsic syntax for every layout and ordered interface. -/
theorem emit_expand (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (emit layout b).expand = Silmaril.MLIRSSA.block b :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.emit_expand layout b

def tree (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Region d (sig S) [packet Γ] [packet Δ] :=
  .br .z (emit layout b)

noncomputable def graph (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Flat d (sig S) [packet Γ] [packet Δ] :=
  (tree layout b).flat

theorem tree_expand (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (tree layout b).expand = .br .z (Silmaril.MLIRSSA.block b) :=
  congrArg (Rgn.br .z) (emit_expand layout b)

theorem graph_correct (b : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Rgn.Eqv (graph layout b).region.expand (.br .z (Silmaril.MLIRSSA.block b)) :=
  (tree layout b).flat_region.trans (Rgn.Eqv.of_eq (tree_expand layout b))

end SSA.Indexed.MLIR
