module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Defs
public import Silmaril.Semantics.SparcTso.Fence.Defs
public import Silmaril.Semantics.SparcTso.Phased.Defs

/-!
# SPARC TSO: executions of pomsets and programs

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, subsection "Executions":

* `⟦P⟧⁰_Λ = {(σ, τ) ∈ ⟦P⟧_Λ | ζ(σ) ∧ ζ(τ)}`, the footsteps with empty buffers;
* `Exec(P) = {(σ, [σ|τ]) | Λ ∈ Lin(P), (σ', τ) ∈ ⟦P⟧⁰_Λ, σ' ⊆ σ}` for a finite
  pomset `P`;
* `Exec(p) = ⋃_{P ∈ P_TSO(p)} Exec(P)`, and TSO executability of `P` and `p`;
  `FCmd.exec` is the same union for programs with fences (§3.5).

Representation choices, each checked against the v4 TeX:

* **`Λ ∈ Lin(P)`.** The paper quantifies over linearisations of `P` alone,
  not over `Γ(P)`: an execution has no foreign writes. `Lin P Λ` is `Λ ∈ Γ(P)`
  (`Gamma`, with event identity) together with the absence of foreign writes.
* **States.** `σ` ranges over the paper's `Σ`, so `Exec` requires `σ.Finite`
  explicitly. Footsteps are already finite (`FP.finite`), hence so is `[σ|τ]`
  (`Exec.finite`). `σ' ⊆ σ` is graph inclusion `BState.Sub`. The definition puts
  no empty-buffer condition on `σ` itself, only on `σ'` and `τ`; `Exec.zeta`
  shows that an empty-buffer `σ` gives an empty-buffer final state.
* **Finite pomsets only.** The paper defines `Exec(P)` for finite `P` and treats
  infinite pomsets separately (§3.6). `Lin(P)` is empty for infinite `P`, so
  `Exec P = ∅` there (`Exec.finite_events`); this is *not* the paper's notion of
  infinite execution, which is the separate phased machinery of §3.6
  (`Silmaril.Semantics.SparcTso.Phased`, instantiated here as `TsoPhasedFrom`
  and `TsoPhasedSeq`). Likewise `Cmd.exec p` collects the executions of the finite
  TSO pomsets of `p` only.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u v w

open Pomset BState Footstep

variable {Loc : Type v} {Val : Type w}

/-- Graph inclusion `σ' ⊆ σ` of partial states. -/
def BState.Sub (σ' σ : BState Loc Val) : Prop :=
  ∀ l c, σ' l = some c → σ l = some c

/-- `Λ ∈ Lin(P)`: an environment for `P` (`Gamma`) without foreign global writes,
i.e. a linearisation of `P` itself. -/
def Lin (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) : Prop :=
  Gamma P Λ ∧ ∀ w : Loc × Val, Sum.inr w ∉ Λ

variable [DecidableEq Loc]

/-- `⟦P⟧⁰_Λ`: the footsteps of `⟦P⟧_Λ` whose states both have empty buffers. -/
def zeroFp (P : Pomset.{u} (Act Loc Val)) (Λ : List (Slot P)) : Set (Footstep Loc Val) :=
  {s | FP P Λ s ∧ Zeta s.1 ∧ Zeta s.2}

/-- `⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*` for a chain of actions with foreign writes
`Eᵢ` after each, right-nested, with unit `{([ ],[ ])}`. -/
def chainFp : List (Act Loc Val × List (Loc × Val)) → Set (Footstep Loc Val)
  | [] => unitFp
  | (a, E) :: r => seqFp (seqFp a.footprint (envFp E)) (chainFp r)

/-- The environment `E₀;{e₁};E₁;⋯;{eₙ};Eₙ` for events `eᵢ` and foreign writes `Eᵢ`. -/
def chainEnv {P : Pomset.{u} (Act Loc Val)} (E₀ : List (Loc × Val))
    (segs : List (P.E × List (Loc × Val))) : List (Slot P) :=
  E₀.map .inr ++ segs.flatMap fun p => .inl p.1 :: p.2.map .inr

/-- `Exec(P)`: the TSO executions of a (finite) pomset `P`,
`{(σ, [σ|τ]) | σ ∈ Σ, Λ ∈ Lin(P), (σ', τ) ∈ ⟦P⟧⁰_Λ, σ' ⊆ σ}`. -/
def Exec (P : Pomset.{u} (Act Loc Val)) : Set (BState Loc Val × BState Loc Val) :=
  {r | r.1.Finite ∧ ∃ Λ, Lin P Λ ∧ ∃ s ∈ zeroFp P Λ, BState.Sub s.1 r.1 ∧ r.2 = upd r.1 s.2}

/-- A finite pomset is TSO executable when it has an execution. -/
def Executable (P : Pomset.{u} (Act Loc Val)) : Prop := (Exec P).Nonempty

/-- `Exec(p) = ⋃_{P ∈ P_TSO(p)} Exec(P)`. -/
def Cmd.exec (p : Cmd Loc Val) : Set (BState Loc Val × BState Loc Val) :=
  {r | ∃ P ∈ p.ptso, r ∈ Exec P}

/-- A program is TSO executable when it has an execution. -/
def Cmd.Executable (p : Cmd Loc Val) : Prop := p.exec.Nonempty

/-- `Exec(p)` for programs with fences (§3.5): `⋃_{P ∈ P_TSO(p)} Exec(P)`. -/
def FCmd.exec (p : FCmd Loc Val) : Set (BState Loc Val × BState Loc Val) :=
  {r | ∃ P ∈ p.ptso, r ∈ Exec P}

/-- §3.6 instantiated with the TSO executions: `E ∈ P_E(σ)`, in the literal
coinductive reading `Phased.PhasedFrom`, with `S = Σ` and the update `[σ|τ]`. -/
abbrev TsoPhasedFrom (σ : BState Loc Val) (E : Phased.EPomset Loc Val (BState Loc Val)) : Prop :=
  Phased.PhasedFrom Exec BState.upd σ E

/-- §3.6 instantiated with the TSO executions, in the sequence reading
`Phased.PhasedSeq` (finite or ω-indexed chains of phases). -/
abbrev TsoPhasedSeq (σ : BState Loc Val) (E : Phased.EPomset Loc Val (BState Loc Val)) : Prop :=
  Phased.PhasedSeq Exec BState.upd σ E

/-- The location an action touches, if any (`none` for `δ`). -/
def Act.loc : Act Loc Val → Option Loc
  | .write x _ | .read x _ | .bufWrite x _ => some x
  | .skip => none

/-! ## Examples (locations `x, y, z, w`, values in `ℕ`) -/

namespace ExecutionExamples

/-- The four locations of the Dekker and IRIW examples. -/
inductive L4 where
  | x | y | z | w
  deriving DecidableEq

open L4

/-- A pomset of two threads of five actions each: events `(t, i)`, ordered by
`i` within each thread `t` and unordered across threads. -/
abbrev twoThreads (lbl : Bool → Fin 5 → Act L4 ℕ) : Pomset.{0} (Act L4 ℕ) where
  E := Bool × Fin 5
  lt a b := a.1 = b.1 ∧ a.2 < b.2
  lt_irrefl _ h := lt_irrefl _ h.2
  lt_trans h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  label e := lbl e.1 e.2

/-- The second family of Dekker TSO pomsets displayed in §3.3 (TeX label
`dekker-tso-poms`):
`x̄:=1 → y=0 → x:=1 → z̄:=1 → z:=1` in parallel with
`ȳ:=1 → x=0 → y:=1 → w̄:=1 → w:=1`. -/
abbrev dekker₂ : Pomset.{0} (Act L4 ℕ) :=
  twoThreads fun t i => match t, i with
    | false, 0 => .bufWrite x 1 | false, 1 => .read y 0 | false, 2 => .write x 1
    | false, 3 => .bufWrite z 1 | false, 4 => .write z 1
    | true, 0 => .bufWrite y 1 | true, 1 => .read x 0 | true, 2 => .write y 1
    | true, 3 => .bufWrite w 1 | true, 4 => .write w 1

/-- The linearisation used in §3.4 for Dekker, with `y=0 < y:=1` and `x=0 < x:=1`:
`[x̄:=1, y=0, ȳ:=1, x=0, x:=1, z̄:=1, z:=1, y:=1, w̄:=1, w:=1]`. -/
def dekkerΛ : List (Slot dekker₂) :=
  [(false, 0), (false, 1), (true, 0), (true, 1), (false, 2), (false, 3), (false, 4),
    (true, 2), (true, 3), (true, 4)].map .inl

/-- The state with every location `0` and every buffer empty:
`[x:0, y:0, z:0, w:0, x̄:v₀, ȳ:v₀, z̄:v₀, w̄:v₀]`. -/
def allAt (v : ℕ) : BState L4 ℕ
  | .glob _ => some v
  | .buf _ => some .zero

end ExecutionExamples

end Silmaril.Semantics.SparcTso
