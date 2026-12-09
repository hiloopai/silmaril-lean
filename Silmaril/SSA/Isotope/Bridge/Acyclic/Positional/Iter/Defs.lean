module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Defs
public import Silmaril.SSA.Isotope.LetIter.Defs

/-! # A cyclic positional table as one LetIter loop

`Table.iterTm p i a` compiles a positional table, cycles included, to a
single LetIter `iter`:
- the loop state is the packed sum `packedExitType (List.ofFn p.types)` of
  the block parameter types, entered at block `i` with the value of `a`;
- the body (`dispatchTm`) cases on the state and runs the selected block
  (`blockTm`): the block's primitive, then `routeTm` for each target;
- a local target `j` continues with `inr` of the packed payload; an outward
  target `j` exits with `inl` of the payload packed at position `j` of the
  original ordered exit list (`packedExitType L`).

The typing derivations (`Table.iterD` and its parts) are exact LetIter
`Derivation`s in any free context `Γ` and bound context `β`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open Silmaril.SSA.RVSDG.LambdaSSA
open LinearChain (Site)
open LambdaSSA.Region (packedExitType)

universe u w

open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {ν : Type w} [DecidableEq ν]

namespace Iter

/-- Insert a value at position `i` of a right-nested packed sum. -/
def inj {m : Nat} : Nat → ITm ν Φ m → ITm ν Φ m
  | 0, a => .inl a
  | i + 1, a => .inr (inj i a)

/-- Transport a derivation along a type equality. -/
def castD {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m} {t : ITm ν Φ m} {A B : τ}
    (e : A = B) (d : IDer Φ Γ β t A) : IDer Φ Γ β t B :=
  e ▸ d

/-- The typing of `inj i a` at the packed sum of `L`, given `L[i]? = some A`. -/
def injD {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m} {a : ITm ν Φ m} :
    {L : List τ} → (i : Nat) → {A : τ} → At L i A → IDer Φ Γ β a A →
      IDer Φ Γ β (inj i a) (packedExitType L)
  | [], _, _, h, _ => absurd h (by simp [At])
  | _ :: _, 0, _, h, d => .inl (castD (Option.some.inj h).symm d)
  | _ :: _, i + 1, _, h, d => .inr (injD i h d)

/-- The loop result type: an outward exit or the next packed state. -/
abbrev stepTy (L : LCtx τ) (n : Nat) (types : Fin n → τ) : τ :=
  Silmaril.coprod (packedExitType L) (packedExitType (List.ofFn types))

omit [TypeFormers τ] [HasTy Φ τ] in
theorem ofFn_at {n : Nat} (types : Fin n → τ) (i : Fin n) {A : τ} (ty : types i = A) :
    At (List.ofFn types) i A := by
  subst ty
  simp [At]

/-- The newest bound value, at its declared type. -/
def bvD {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m} {A : τ} :
    IDer Φ Γ (β.snoc A) (.bv 0 : ITm ν Φ (m + 1)) A :=
  .bv

/-- Apply a typed unary primitive to the newest bound value. -/
def opTm {m : Nat} {A B : τ} (op : TwoBlock.Instruction Φ A B) : ITm ν Φ (m + 1) :=
  .op op.op (.bv 0)

def opD {A B : τ} {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m}
    (op : TwoBlock.Instruction Φ A B) : IDer Φ Γ (β.snoc A) (opTm (ν := ν) op) B :=
  castD op.output (.op (castD op.input.symm bvD))

/-- Case on a packed sum held in the newest bound value; summand `i` runs `code i`
with its payload as the newest bound value. -/
def dispatchTm : (Ls : List τ) → ((i : Nat) → i < Ls.length → ∀ {m : Nat}, ITm ν Φ (m + 1)) →
    ∀ {m : Nat}, ITm ν Φ (m + 1)
  | [], _, _ => .abort (.bv 0)
  | _ :: Ls, code, _ =>
      .case (.bv 0) (code 0 (by simp)) (dispatchTm Ls (fun i h => code (i + 1) (by simpa using h)))

def dispatchD {Γ : Isotope.Ctx ν τ} {T : τ} :
    (Ls : List τ) → (code : (i : Nat) → i < Ls.length → ∀ {m : Nat}, ITm ν Φ (m + 1)) →
      (∀ (i : Nat) (h : i < Ls.length) {m : Nat} (β : BoundCtx τ m),
        IDer Φ Γ (β.snoc Ls[i]) (code i h) T) →
      ∀ {m : Nat} (β : BoundCtx τ m), IDer Φ Γ (β.snoc (packedExitType Ls)) (dispatchTm Ls code) T
  | [], _, _, _, _ => .abort (bvD (A := Silmaril.empty))
  | B :: Ls, code, hc, _, β =>
      .case (bvD (A := Silmaril.coprod B (packedExitType Ls))) (hc 0 (by simp) (β.snoc _))
        (dispatchD Ls (fun i h => code (i + 1) (by simpa using h))
          (fun i h {_} β' => hc (i + 1) (by simpa using h) β') _)

/-- Retype the newest bound value along a type equality. -/
def castCtxD {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m} {t : ITm ν Φ (m + 1)} {A B T : τ}
    (e : A = B) (d : IDer Φ Γ (β.snoc A) t T) : IDer Φ Γ (β.snoc B) t T :=
  e ▸ d

end Iter

open Iter

variable {L : LCtx τ} {n : Nat}

/-- Route a value to a classified target. -/
def Destination.tm {p : Table Φ L n} {A : τ} {m : Nat} (d : Destination p A) (v : ITm ν Φ m) :
    ITm ν Φ m :=
  match d with
  | .local i _ => .inr (inj i.val v)
  | .exit j _ => .inl (inj j v)

def Destination.der {p : Table Φ L n} {A : τ} {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m}
    {v : ITm ν Φ m} (d : Destination p A) (hv : IDer Φ Γ β v A) :
    IDer Φ Γ β (d.tm v) (stepTy L n p.types) :=
  match d with
  | .local i ty => .inr (injD i.val (ofFn_at p.types i ty) hv)
  | .exit _ ty => .inl (injD _ ty hv)

/-- The code of one block, reading its parameter as the newest bound value. -/
def Table.blockTm (p : Table Φ L n) {A : τ} {m : Nat} :
    Acyclic.Block Φ (List.ofFn p.types ++ L) A → ITm ν Φ (m + 1)
  | .jump op s => (p.destination s).tm (opTm op)
  | .branch op l r => .case (opTm op) ((p.destination l).tm (.bv 0)) ((p.destination r).tm (.bv 0))

def Table.blockD (p : Table Φ L n) {A : τ} {Γ : Isotope.Ctx ν τ} {m : Nat} (β : BoundCtx τ m) :
    (b : Acyclic.Block Φ (List.ofFn p.types ++ L) A) →
      IDer Φ Γ (β.snoc A) (blockTm (ν := ν) p b) (stepTy L n p.types)
  | .jump op s => (p.destination s).der (opD op)
  | .branch op l r => .case (opD op) ((p.destination l).der bvD) ((p.destination r).der bvD)

/-- The block codes of a table, indexed by position. -/
def Table.codeTm (p : Table Φ L n) (i : Nat) (h : i < (List.ofFn p.types).length) {m : Nat} :
    ITm ν Φ (m + 1) :=
  p.blockTm (p.block ⟨i, by simpa using h⟩)

theorem Table.getElem_ofFn_types (p : Table Φ L n) (i : Nat) (h : i < (List.ofFn p.types).length) :
    p.types ⟨i, by simpa using h⟩ = (List.ofFn p.types)[i] := by
  simp

def Table.codeD (p : Table Φ L n) {Γ : Isotope.Ctx ν τ} (i : Nat) (h : i < (List.ofFn p.types).length)
    {m : Nat} (β : BoundCtx τ m) :
    IDer Φ Γ (β.snoc (List.ofFn p.types)[i]) (p.codeTm (ν := ν) i h) (stepTy L n p.types) :=
  castCtxD (p.getElem_ofFn_types i h) (p.blockD β (p.block ⟨i, by simpa using h⟩))

/-- The loop body. -/
def Table.bodyTm (p : Table Φ L n) {m : Nat} : ITm ν Φ (m + 1) :=
  dispatchTm (List.ofFn p.types) (fun i h => p.codeTm i h)

def Table.bodyD (p : Table Φ L n) {Γ : Isotope.Ctx ν τ} {m : Nat} (β : BoundCtx τ m) :
    IDer Φ Γ (β.snoc (packedExitType (List.ofFn p.types))) (p.bodyTm (ν := ν)) (stepTy L n p.types) :=
  dispatchD _ _ (fun i h {_} β' => p.codeD i h β') β

/-- Enter the table at block `i` with the value of `a`, as one LetIter loop. -/
def Table.iterTm (p : Table Φ L n) (i : Fin n) {m : Nat} (a : ITm ν Φ m) : ITm ν Φ m :=
  .iter (inj i.val a) p.bodyTm

def Table.iterD (p : Table Φ L n) (i : Fin n) {Γ : Isotope.Ctx ν τ} {m : Nat} {β : BoundCtx τ m}
    {a : ITm ν Φ m} (da : IDer Φ Γ β a (p.types i)) :
    IDer Φ Γ β (p.iterTm i a) (packedExitType L) :=
  .iter (injD i.val (ofFn_at p.types i rfl) da) (p.bodyD β)

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
