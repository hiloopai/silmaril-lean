module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
import Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.Basic
import Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.Skip

/-!
# SPARC TSO: program-order denotations are program orders

Every pomset in `P_PO(c)` is a program order in the sense of Def. 2.2
(Kavanagh–Brookes, arXiv:1711.00931v4): its labels lie in `A_PO` and it has the
finite height property, including the infinite unrollings `I^ω` of loops.
It also records the properties of the `δ`-identification `SkipEquiv` that the
paper states: `{δ};P`, `{δ} ∥ P` and `P` are identified when `P ≠ ∅`, while
`{δ};∅ = {δ}` is not identified with `∅`. Transitivity of `SkipEquiv` is not
claimed here. Proofs are in `Silmaril.Proofs.Semantics.SparcTso.ProgramOrder`.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

theorem VExp.ppo_programOrder (e : VExp Loc Val) {p : TPomset Loc Val × Val}
    (h : p ∈ e.ppo) : ProgramOrder p.1 :=
  Proofs.Semantics.SparcTso.ProgramOrder.vexp_po e h

theorem BExp.ppo_programOrder (b : BExp Loc Val) {p : TPomset Loc Val × Bool}
    (h : p ∈ b.ppo) : ProgramOrder p.1 :=
  Proofs.Semantics.SparcTso.ProgramOrder.bexp_po b h

theorem Cmd.ppo_programOrder (c : Cmd Loc Val) {P : TPomset Loc Val} (h : P ∈ c.ppo) :
    ProgramOrder P :=
  Proofs.Semantics.SparcTso.ProgramOrder.cmd_po c P h

open Pomset

theorem SkipEquiv.symm {P P' : TPomset Loc Val} (h : SkipEquiv P P') : SkipEquiv P' P :=
  Proofs.Semantics.SparcTso.ProgramOrder.skipEquiv_symm h

theorem SkipEquiv.refl {P : TPomset Loc Val} (hP : Nonempty P.E) : SkipEquiv P P :=
  Proofs.Semantics.SparcTso.ProgramOrder.skipEquiv_refl hP

theorem SkipEquiv.of_iso {P Q : TPomset Loc Val} (hP : Nonempty P.E) (e : Iso P Q) :
    SkipEquiv P Q :=
  Proofs.Semantics.SparcTso.ProgramOrder.skipEquiv_of_iso hP e

/-- `{δ};P` is identified with `P` when `P ≠ ∅`. -/
theorem SkipEquiv.skip_seq {P : TPomset Loc Val} (hP : Nonempty P.E) :
    SkipEquiv (seq (single .skip) P) P :=
  Proofs.Semantics.SparcTso.ProgramOrder.skipEquiv_skip_seq hP

/-- `{δ} ∥ P` is identified with `P` when `P ≠ ∅`. -/
theorem SkipEquiv.skip_par {P : TPomset Loc Val} (hP : Nonempty P.E) :
    SkipEquiv (par (single .skip) P) P :=
  Proofs.Semantics.SparcTso.ProgramOrder.skipEquiv_skip_par hP

/-- Nothing is identified with `∅`. -/
theorem SkipEquiv.not_empty_right (P : TPomset Loc Val) : ¬ SkipEquiv P empty :=
  Proofs.Semantics.SparcTso.ProgramOrder.not_skipEquiv_empty_right P

/-- `{δ};∅` is not identified with `∅`. -/
theorem SkipEquiv.not_skip_seq_empty :
    ¬ SkipEquiv (seq (single (Act.skip : Act Loc Val)) empty) empty :=
  Proofs.Semantics.SparcTso.ProgramOrder.not_skipEquiv_skip_seq_empty

end Silmaril.Semantics.SparcTso
