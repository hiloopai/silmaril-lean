module

public import Silmaril.Semantics.SparcTso.Buffered.Defs

/-!
# SPARC TSO: fences (§3.5)

Kavanagh–Brookes (arXiv:1711.00931v4) §3.5 extends the language with a command
`fence` and the clause `P_T_L(fence) = {(L;{δ}, [])}`: a fence flushes the
thread's buffer. The paper notes that the extension is not used in later
sections, so `Cmd` (and §4) stays fence-free and the extended language is the
separate inductive `FCmd`, with the embedding `FCmd.ofCmd`.

`FCmd.pb` repeats the clauses of `Cmd.pb` and adds
`P_B_L(fence) = {(L;{δ}, [])}`. Its `P_T` is `split ⊳ P_B ⊳ split` like every other
command; `Thms.lean` proves that it agrees with the paper's direct clause
`fencePt` up to isomorphism, and that the embedding does not change `P_T` of a
fence-free command. The paper gives no program-order clause for `fence`, so none
is defined.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

open Pomset

/-- Commands with fences. -/
inductive FCmd (Loc : Type v) (Val : Type w) where
  | skip
  | assign (x : Loc) (e : VExp Loc Val)
  | seq (c₁ c₂ : FCmd Loc Val)
  | par (c₁ c₂ : FCmd Loc Val)
  | ite (b : BExp Loc Val) (c₁ c₂ : FCmd Loc Val)
  | whileDo (b : BExp Loc Val) (c : FCmd Loc Val)
  | fence

/-- Fence-free commands as commands with fences. -/
def FCmd.ofCmd : Cmd Loc Val → FCmd Loc Val
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq c₁ c₂ => .seq (ofCmd c₁) (ofCmd c₂)
  | .par c₁ c₂ => .par (ofCmd c₁) (ofCmd c₂)
  | .ite b c₁ c₂ => .ite b (ofCmd c₁) (ofCmd c₂)
  | .whileDo b c => .whileDo b (ofCmd c)

variable [DecidableEq Loc]

/-- `P_B` for commands with fences. -/
def FCmd.pb : FCmd Loc Val → Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)
  | .skip, L => {(single .skip, L)}
  | .assign x e, L => {q | ∃ P v L', (P, v, L') ∈ e.pt L ∧
      q = (Pomset.seq P (single (.bufWrite x v)), L' ++ [(x, v)])}
  | .seq c₁ c₂, L => bind (flushAroundCmd c₁.pb L) (flushAroundCmd c₂.pb)
  | .par c₁ c₂, L => {q | ∃ P₁ P₂, (P₁, []) ∈ flushAroundCmd c₁.pb [] ∧
      (P₂, []) ∈ flushAroundCmd c₂.pb [] ∧ q = (Pomset.seq (Buf.pomset L) (Pomset.par P₁ P₂), [])}
  | .ite b c₁ c₂, L =>
      bind (b.ptAt true L) (flushAroundCmd c₁.pb) ∪ bind (b.ptAt false L) (flushAroundCmd c₂.pb)
  | .whileDo b c, L =>
      (⋃ n, unrollTso b (flushAroundCmd c.pb) n L) ∪ unrollOmegaTso b (flushAroundCmd c.pb) L
  | .fence, L => fencePt L

/-- `P_T` for commands with fences. -/
def FCmd.pt (c : FCmd Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val) :=
  flushAroundCmd c.pb

/-- `P_TSO(p)` for programs with fences. -/
def FCmd.ptso (p : FCmd Loc Val) : Set (TPomset Loc Val) := {P | (P, []) ∈ p.pt []}

end Silmaril.Semantics.SparcTso
