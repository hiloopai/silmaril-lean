module

public import Silmaril.Semantics.SparcTso.Execution.Defs

/-!
# SPARC TSO: a variant with non-flushing relational tests

**This is not the paper's semantics and not a claimed repair by its authors.** It
is a narrowly scoped variant of the §3.3 clauses, kept separate from them, used to
check what the paper's Dekker discussion needs.

The printed clause for `e₁ ⊙ e₂` (and so, as §3.3 reads it, for a relational test
`e₁ ⊙ e₂`) is the fork/join clause: flush the whole buffer, evaluate `e₁ ∥ e₂` from
empty buffers, end with an empty buffer. A test therefore acts as a fence
(`BExp.rel_pt_flush`), and the paper's Dekker failure is impossible under it
(`dekker_program_no_violation`).

The variant changes exactly one clause, `P_B` of a relational test. It evaluates
`e₁` and then `e₂` sequentially under the current buffer, without flushing, so
reads see buffered writes (axiom Vb) and may precede pending flushes:

`P^nf_B_L(e₁ ⊙ e₂) = {(P₁;P₂, v₁ ⊙ v₂, L₂) | (P₁,v₁,L₁) ∈ P_T_L(e₁), (P₂,v₂,L₂) ∈ P_T_{L₁}(e₂)}`.

Every other clause is the printed one. The command clauses are restated only so
that `if` and `while` use the variant tests. `Exec` is unchanged.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

open Pomset

variable [DecidableEq Loc]

/-- Variant `P_B` for boolean expressions: relational tests do not flush. -/
def BExp.pbNF : BExp Loc Val → Buf Loc Val → Set (TPomset Loc Val × Bool × Buf Loc Val)
  | .lit b, L => {(single .skip, b, L)}
  | .not b, L => {q | ∃ P t L', (P, t, L') ∈ b.pbNF L ∧ q = (P, !t, L')}
  | .rel r e₁ e₂, L => {q | ∃ P₁ v₁ L₁ P₂ v₂ L₂, (P₁, v₁, L₁) ∈ e₁.pt L ∧
      (P₂, v₂, L₂) ∈ e₂.pt L₁ ∧ q = (seq P₁ P₂, r v₁ v₂, L₂)}
  | .conn op b₁ b₂, L => forkJoin op (flushAround b₁.pbNF []) (flushAround b₂.pbNF []) L

/-- Variant `P_T` for boolean expressions. -/
def BExp.ptNF (b : BExp Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Bool × Buf Loc Val) :=
  flushAround b.pbNF

/-- Variant `P_T_{L,t}(b)`. -/
def BExp.ptAtNF (b : BExp Loc Val) (t : Bool) (L : Buf Loc Val) :
    Set (TPomset Loc Val × Buf Loc Val) :=
  {q | (q.1, t, q.2) ∈ b.ptNF L}

/-- `unrollTso` with variant tests. -/
def unrollTsoNF (b : BExp Loc Val) (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    ℕ → Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)
  | 0, L => b.ptAtNF false L
  | n + 1, L => bind (bind (b.ptAtNF true L) C) (unrollTsoNF b C n)

/-- `unrollOmegaTso` with variant tests. -/
def unrollOmegaTsoNF (b : BExp Loc Val) (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  {q | ∃ (Ls Ls' : ℕ → Buf Loc Val) (B K : ℕ → TPomset Loc Val), Ls 0 = L ∧
    (∀ n, (B n, Ls' n) ∈ b.ptAtNF true (Ls n)) ∧ (∀ n, (K n, Ls (n + 1)) ∈ C (Ls' n)) ∧
    q = (omegaSeq fun n => seq (B n) (K n), [])}

/-- Variant `P_B` for commands: the printed clauses, with variant tests. -/
def Cmd.pbNF : Cmd Loc Val → Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)
  | .skip, L => {(single .skip, L)}
  | .assign x e, L => {q | ∃ P v L', (P, v, L') ∈ e.pt L ∧
      q = (Pomset.seq P (single (.bufWrite x v)), L' ++ [(x, v)])}
  | .seq c₁ c₂, L => bind (flushAroundCmd c₁.pbNF L) (flushAroundCmd c₂.pbNF)
  | .par c₁ c₂, L => {q | ∃ P₁ P₂, (P₁, []) ∈ flushAroundCmd c₁.pbNF [] ∧
      (P₂, []) ∈ flushAroundCmd c₂.pbNF [] ∧
      q = (Pomset.seq (Buf.pomset L) (Pomset.par P₁ P₂), [])}
  | .ite b c₁ c₂, L =>
      bind (b.ptAtNF true L) (flushAroundCmd c₁.pbNF) ∪
        bind (b.ptAtNF false L) (flushAroundCmd c₂.pbNF)
  | .whileDo b c, L =>
      (⋃ n, unrollTsoNF b (flushAroundCmd c.pbNF) n L) ∪
        unrollOmegaTsoNF b (flushAroundCmd c.pbNF) L

/-- Variant `P_T` for commands. -/
def Cmd.ptNF (c : Cmd Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val) :=
  flushAroundCmd c.pbNF

/-- Variant `P_TSO(p)`. -/
def Cmd.ptsoNF (p : Cmd Loc Val) : Set (TPomset Loc Val) := {P | (P, []) ∈ p.ptNF []}

/-- `Exec(p)` over the variant TSO pomsets. -/
def Cmd.execNF (p : Cmd Loc Val) : Set (BState Loc Val × BState Loc Val) :=
  {r | ∃ P ∈ p.ptsoNF, r ∈ Exec P}

end Silmaril.Semantics.SparcTso
