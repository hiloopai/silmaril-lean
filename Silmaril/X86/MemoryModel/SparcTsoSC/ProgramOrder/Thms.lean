module

public import Silmaril.X86.MemoryModel.SparcTsoSC.ProgramOrder.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.ProgramOrder

/-!
# SC bridge for the program-order denotation: theorems

SC traces read off `P_PO` (Kavanagh–Brookes, arXiv:1711.00931v4, §3.2) are
compositional: `δ` is a fence, `;` appends, `∥` shuffles (`Silmaril.Memory.shuffles`),
`if` is a union, and `x := e` appends a store to a trace of `e`. The SC runs of a
command are exactly the linearisations of its program orders that are TSO-consistent
(Def. 2.3) from the initial heap. Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.ProgramOrder`.

Scope: finite traces. `while` is covered only through the set-level laws on its
finite unrollings `unrollPo` (which are `seqSet`s); infinite unrollings have no SC
linearisation, and no termination or divergence statement is made. Expressions
(`VExp.ppo`, `BExp.ppo`) are covered through `mem_scTraces_parSet` and
`mem_scTraces_single`, not by dedicated laws.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (shuffles)

universe u v

variable {Tid : Type v} {Addr Val : Type u} {S₁ S₂ : Set (TPomset Addr Val)}
  {es : List (Silmaril.Memory.Event Tid Addr Val)}

/-! ## Sets of program orders -/

theorem mem_scTraces_single {a : Act Addr Val} :
    es ∈ scTraces {Pomset.single a} ↔ ∃ e, es = [e] ∧ eventAct e = a :=
  Proofs.mem_scTraces_single

theorem mem_scTraces_seqSet :
    es ∈ scTraces (seqSet S₁ S₂) ↔
      ∃ l ∈ scTraces (Tid := Tid) S₁, ∃ r ∈ scTraces (Tid := Tid) S₂, es = l ++ r :=
  Proofs.mem_scTraces_seqSet

theorem mem_scTraces_parSet :
    es ∈ scTraces (parSet S₁ S₂) ↔
      ∃ l ∈ scTraces (Tid := Tid) S₁, ∃ r ∈ scTraces (Tid := Tid) S₂, es ∈ shuffles l r :=
  Proofs.mem_scTraces_parSet

theorem scTraces_union : scTraces (Tid := Tid) (S₁ ∪ S₂) = scTraces S₁ ∪ scTraces S₂ :=
  Proofs.scTraces_union

/-! ## Commands -/

theorem mem_scTraces_skip :
    es ∈ scTraces (Cmd.skip (Loc := Addr) (Val := Val)).ppo ↔ ∃ t, es = [.fence t] :=
  Proofs.mem_scTraces_skip

theorem mem_scTraces_assign {x : Addr} {e : VExp Addr Val} :
    es ∈ scTraces (Cmd.assign x e).ppo ↔
      ∃ Q v, (Q, v) ∈ e.ppo ∧ ∃ l ∈ scTraces (Tid := Tid) {Q}, ∃ t, es = l ++ [.store t x v] :=
  Proofs.mem_scTraces_assign

theorem mem_scTraces_seq {c₁ c₂ : Cmd Addr Val} :
    es ∈ scTraces (c₁.seq c₂).ppo ↔
      ∃ l ∈ scTraces (Tid := Tid) c₁.ppo, ∃ r ∈ scTraces (Tid := Tid) c₂.ppo, es = l ++ r :=
  mem_scTraces_seqSet

theorem mem_scTraces_par {c₁ c₂ : Cmd Addr Val} :
    es ∈ scTraces (c₁.par c₂).ppo ↔
      ∃ l ∈ scTraces (Tid := Tid) c₁.ppo, ∃ r ∈ scTraces (Tid := Tid) c₂.ppo, es ∈ shuffles l r :=
  mem_scTraces_parSet

theorem scTraces_ite {b : BExp Addr Val} {c₁ c₂ : Cmd Addr Val} :
    scTraces (Tid := Tid) (Cmd.ite b c₁ c₂).ppo =
      scTraces (seqSet (b.ppoAt true) c₁.ppo) ∪ scTraces (seqSet (b.ppoAt false) c₂.ppo) :=
  scTraces_union

/-! ## SC runs and the TSO axioms -/

/-- The SC runs of `c` are exactly the linearisations of its program orders that are
TSO-consistent from `h`. -/
theorem mem_scRuns_iff_tso [DecidableEq Addr] {c : Cmd Addr Val} {h : Addr → Val} :
    es ∈ scRuns c h ↔ ∃ P ∈ c.ppo, ∃ L : SCLinearization P es,
      TsoConsistent P L.order (fun x => some (h x)) :=
  Proofs.mem_scRuns_iff_tso

/-- Example: `x := v` runs as `δ` followed by the store, from every heap. -/
theorem mem_scRuns_assign_val [DecidableEq Addr] {x : Addr} {v : Val} {h : Addr → Val} :
    es ∈ scRuns (Cmd.assign x (.val v)) h ↔ ∃ t t', es = [.fence t, .store t' x v] :=
  Proofs.mem_scRuns_assign_val

end Silmaril.X86.MemoryModel.SparcTsoSC
