module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs

/-!
# SPARC TSO: buffered pomset denotation

Kavanagh–Brookes (arXiv:1711.00931v4) §3.3, following the v4 clauses.

* A buffer `L ∈ Ls` is a list of pending global writes `x := v`, oldest first
  (`Buf Loc Val = List (Loc × Val)`). The paper identifies lists with linear
  pomsets; `Buf.pomset L` is that pomset, `{x₁:=v₁};⋯;{xₙ:=vₙ}`.
* `Buf.lookup L` is `β(L)` (eq. (3.1)): the value of the most recent write to each
  location in `L`.
* `Buf.split L` is `split(L) = {(L', L'') | L = L';L''}`.
* `bind` and `bindSnd` are the two typings of the paper's `⊳`.
* `VExp.pb`, `BExp.pb`, `Cmd.pb` are the basic clauses `P_B`, and `VExp.pt`,
  `BExp.pt`, `Cmd.pt` are `P_T = split(L) ⊳ P_B ⊳ split`. Each `P_B` clause refers
  to `P_T` of strict subphrases only, so both are structural.
* `Cmd.ptso` is `P_TSO(p) = {P | (P, []) ∈ P_T_[](p)}`.

Choices, disclosed:

* The paper states only the `¬` clause and the integer binary clause for
  expressions explicitly ("the remainder are analogous"). Boolean literals follow
  `P_B_L(v)`; relations `e₁ ⊙ e₂` and connectives `b₁ ⊙ b₂` follow the binary
  clause (flush `L`, evaluate both sides in parallel from empty buffers). The `¬`
  clause uses `P_B_L(e)`, as printed.
* `I^ω_L(b,c)`: the paper's "all infinite pomsets obtained through countably
  infinitely many unfoldings", paired with the empty buffer. Here: for any
  sequence of buffers `L₀ = L, L₁, …` and pomsets with
  `(Bₙ, L'ₙ) ∈ P_T_{Lₙ,true}(b)` and `(Kₙ, Lₙ₊₁) ∈ P_T_{L'ₙ}(c)`, the ω-fold
  sequential composition of the `Bₙ;Kₙ`, with buffer `[]`. Infinite components
  truncate the composition exactly as `;` does.
* Fences (§3.5) are not part of `Cmd`; see `fencePt` for the clause alone.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

open Pomset

/-- Write buffers `Ls = list(A_w)`, oldest first. -/
abbrev Buf (Loc : Type v) (Val : Type w) := List (Loc × Val)

namespace Buf

/-- The linear pomset of global writes of a buffer. -/
def pomset (L : Buf Loc Val) : TPomset Loc Val :=
  ofList (L.map fun p => .write p.1 p.2)

variable [DecidableEq Loc]

/-- `β(L)`: the most recent value written to each location in `L`. -/
def lookup (L : Buf Loc Val) : Loc → Option Val :=
  L.foldl (fun f p => fun y => if p.1 = y then some p.2 else f y) fun _ => none

end Buf

/-- `split(L)`: every prefix of `L` as a flushed pomset, with the remaining buffer. -/
def Buf.split (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  {p | ∃ L₁ L₂, L = L₁ ++ L₂ ∧ p = (Buf.pomset L₁, L₂)}

/-- `S ⊳ f` for `S ⊆ poms × A` and `f : A → ℘(poms × B)`. -/
def bind {A B : Type*} (S : Set (TPomset Loc Val × A)) (f : A → Set (TPomset Loc Val × B)) :
    Set (TPomset Loc Val × B) :=
  {q | ∃ P a P' b, (P, a) ∈ S ∧ (P', b) ∈ f a ∧ q = (seq P P', b)}

/-- `S ⊳ f` for `S ⊆ poms × A × B` and `f : B → ℘(poms × B)`. -/
def bindSnd {A B : Type*} (S : Set (TPomset Loc Val × A × B))
    (f : B → Set (TPomset Loc Val × B)) : Set (TPomset Loc Val × A × B) :=
  {q | ∃ P a b P' b', (P, a, b) ∈ S ∧ (P', b') ∈ f b ∧ q = (seq P P', a, b')}

/-- `P_T` from `P_B` for a phrase with results in `A`: flush, run, flush. -/
def flushAround {A : Type*} (pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val))
    (L : Buf Loc Val) : Set (TPomset Loc Val × A × Buf Loc Val) :=
  bindSnd (bind (Buf.split L) pb) Buf.split

/-- `P_T` from `P_B` for commands. -/
def flushAroundCmd (pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  bind (bind (Buf.split L) pb) Buf.split

/-- The fork/join clause shared by binary operators and `∥`: flush the whole
buffer, run both sides from empty buffers to empty buffers, and end empty. -/
def forkJoin {A B C : Type*} (op : A → B → C)
    (S₁ : Set (TPomset Loc Val × A × Buf Loc Val)) (S₂ : Set (TPomset Loc Val × B × Buf Loc Val))
    (L : Buf Loc Val) : Set (TPomset Loc Val × C × Buf Loc Val) :=
  {q | ∃ P₁ a P₂ b, (P₁, a, []) ∈ S₁ ∧ (P₂, b, []) ∈ S₂ ∧
    q = (seq (Buf.pomset L) (par P₁ P₂), op a b, [])}

variable [DecidableEq Loc]

/-- `P_B` for integer expressions. -/
def VExp.pb : VExp Loc Val → Buf Loc Val → Set (TPomset Loc Val × Val × Buf Loc Val)
  | .val v, L => {(single .skip, v, L)}
  | .var x, L => {q | ∃ v, (L.lookup x = some v ∨ L.lookup x = none) ∧
      q = (single (.read x v), v, L)}
  | .bin op e₁ e₂, L => forkJoin op (flushAround e₁.pb []) (flushAround e₂.pb []) L

/-- `P_T` for integer expressions. -/
def VExp.pt (e : VExp Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Val × Buf Loc Val) :=
  flushAround e.pb

/-- `P_B` for boolean expressions. -/
def BExp.pb : BExp Loc Val → Buf Loc Val → Set (TPomset Loc Val × Bool × Buf Loc Val)
  | .lit b, L => {(single .skip, b, L)}
  | .not b, L => {q | ∃ P t L', (P, t, L') ∈ b.pb L ∧ q = (P, !t, L')}
  | .rel r e₁ e₂, L => forkJoin r (e₁.pt []) (e₂.pt []) L
  | .conn op b₁ b₂, L => forkJoin op (flushAround b₁.pb []) (flushAround b₂.pb []) L

/-- `P_T` for boolean expressions. -/
def BExp.pt (b : BExp Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Bool × Buf Loc Val) :=
  flushAround b.pb

/-- `P_T_{L,t}(b)`: the TSO pomsets of `b` yielding `t`, with final buffers. -/
def BExp.ptAt (b : BExp Loc Val) (t : Bool) (L : Buf Loc Val) :
    Set (TPomset Loc Val × Buf Loc Val) :=
  {q | (q.1, t, q.2) ∈ b.pt L}

/-- Finite unrollings `I⁰_L = P_T_{L,false}(b)`, `Iⁿ⁺¹_L = P_T_{L,true}(b) ⊳ P_T(c) ⊳ Iⁿ`. -/
def unrollTso (b : BExp Loc Val) (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    ℕ → Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)
  | 0, L => b.ptAt false L
  | n + 1, L => bind (bind (b.ptAt true L) C) (unrollTso b C n)

/-- The infinite unrolling `I^ω_L(b,c)`, paired with the empty buffer. -/
def unrollOmegaTso (b : BExp Loc Val) (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  {q | ∃ (Ls Ls' : ℕ → Buf Loc Val) (B K : ℕ → TPomset Loc Val), Ls 0 = L ∧
    (∀ n, (B n, Ls' n) ∈ b.ptAt true (Ls n)) ∧ (∀ n, (K n, Ls (n + 1)) ∈ C (Ls' n)) ∧
    q = (omegaSeq fun n => seq (B n) (K n), [])}

/-- `P_B` for commands. -/
def Cmd.pb : Cmd Loc Val → Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)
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

/-- `P_T` for commands. -/
def Cmd.pt (c : Cmd Loc Val) : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val) :=
  flushAroundCmd c.pb

/-- `P_TSO(p)`: TSO pomsets of a program, run from and ending with an empty buffer. -/
def Cmd.ptso (p : Cmd Loc Val) : Set (TPomset Loc Val) := {P | (P, []) ∈ p.pt []}

/-- The fence clause of §3.5, `P_T_L(fence) = {(L;{δ}, [])}` (fences are not in `Cmd`). -/
def fencePt (L : Buf Loc Val) : Set (TPomset Loc Val × Buf Loc Val) :=
  {(seq (Buf.pomset L) (single .skip), [])}

end Silmaril.Semantics.SparcTso
