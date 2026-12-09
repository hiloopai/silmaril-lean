module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs

/-! # Single-block flat graphs with a bounded chain of requests

A *segment* is flat code over one variable with the labels of a one-block
graph, `Flat Φ (1 + exits) 1`. Label `0` means "continue": to the next
segment, or from the last segment back to the loop head. Labels `j + 1`
exit at `j`.

- `Flat.inline0 K f`: replace every jump `br 0 a` in `f` by `let₁ a K`,
  where `K` reads only the bound argument. This is block inlining at
  label `0`.
- `SegChain Φ D S A`: a typed chain of segments from input `A`, with explicit
  intermediate types `M`. The last segment continues to the head parameter
  `S`.
- `SegChain.code`: the single inlined block. Its runs make up to one
  request per segment in straight line, with exits allowed after any
  segment and no jump back to the head before the last segment.
- `chainGraph c a`: the one-block graph `⟨br 0 a, fun _ => c.code⟩`.
- `phaseTm K`: a compiled phase `K` read on the packed state `A + 0`.
- `phaseL A f`: the segment `f` as a loop phase on the packed state
  `A + 0`. It is the compiled body of a one-block graph with block `f`:
  dispatch on the packed parameter, then `flatL f`.
- `SegChain.pchain`, `SegChain.q`: the #7913 phase chain. Every segment
  becomes one phase, with intermediate packed states `M + 0`, and the last
  phase continues to the packed head state `S + 0`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u}

/-- **Inline at label `0`**: every jump `br 0 a` becomes `let₁ a K`, with `K`
reading only the bound argument. -/
def Flat.inline0 {labels : Nat} (K : Flat Φ labels 1) : {m : Nat} → Flat Φ labels m → Flat Φ labels m
  | _, .br i a => if i.val = 0 then .let₁ a (K.bsubst fun _ => .bv 0) else .br i a
  | _, .let₁ a b => .let₁ a (inline0 K b)
  | _, .let₂ a b => .let₂ a (inline0 K b)
  | _, .case e l r => .case e (inline0 K l) (inline0 K r)

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)

variable {α Φ : Type} [HasTy Φ (Ty α)] {exits : Nat}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- A compiled one-variable phase, read on the packed state `A + 0` by cases. -/
def phaseTm (K : LetIter.LocallyNameless.Tm Empty Φ 1) : LetIter.LocallyNameless.Tm Empty Φ 1 :=
  .case (.bv 0) (LetIter.LocallyNameless.Tm.underBinder K) (.abort (.bv 0))

/-- A segment as a loop phase on the packed state `A + 0`. -/
def phaseL (A : Ty α) (f : Flat Φ (1 + exits) 1) : LTm (0 + 0 + 1) :=
  dispL [A] (fun _ _ k => underIterL k (flatL (blocks := 1) f)) 0

/-- Its derivation, from the segment's typing with continuation type `M`. -/
def phaseD {A M : Ty α} {D : Fin exits → Ty α} {f : Flat Φ (1 + exits) 1}
    (w : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) f) :
    LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])) (phaseL A f) (flatTy ![M] D) :=
  dispLD (β := BoundCtx.nil) [A] _
    (fun _ h xs => castCtxLD (List.getElem_singleton h).symm (underIterLD w.letD xs)) []

omit [HasTy Φ (Ty α)] in
theorem append_succ {M S : Ty α} {D : Fin exits → Ty α} (i : Fin (1 + exits)) (h : i.val ≠ 0) :
    append ![M] D i = append ![S] D i := by
  have hlt : i.val - 1 < exits := by omega
  have e : i = Fin.natAdd 1 ⟨i.val - 1, hlt⟩ := Fin.ext (by simp; omega)
  rw [e, SSA.FiniteSum.append_right, SSA.FiniteSum.append_right]

omit [HasTy Φ (Ty α)] in
theorem append_head {M : Ty α} {D : Fin exits → Ty α} (i : Fin (1 + exits)) (h : i.val = 0) :
    append ![M] D i = M := by
  have e : i = Fin.castAdd exits 0 := Fin.ext h
  rw [e, SSA.FiniteSum.append_left]
  rfl

/-- Read a one-variable code at the newest slot. -/
def newestDS {m : Nat} {γ : BoundCtx (Ty α) m} (M : Ty α) :
    LetCase.LocallyNameless.DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M)
      (γ.snoc M) (fun _ => (.bv 0 : LTm (m + 1))) :=
  fun i => Fin.cases .bv (fun j => j.elim0) i

/-- **Typing survives inlining**: the continuation's labels type the result. -/
def Body.inline0 {M S : Ty α} {D : Fin exits → Ty α} {K : Flat Φ (1 + exits) 1}
    (bK : Body Φ (append ![S] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (1 + exits) m} →
      Body Φ (append ![M] D) γ f → Body Φ (append ![S] D) γ (Flat.inline0 K f)
  | _, γ, _, .br i a =>
      if h : i.val = 0 then
        (congrArg (Body Φ (append ![S] D) γ) (by simp only [Flat.inline0, h, ↓reduceIte] :
            Flat.inline0 K (.br i a.1) = .let₁ a.1 (K.bsubst fun _ => .bv 0))).mpr
          (Body.let₁ (A := M) ⟨a.1, castLD (append_head i h) a.2⟩ (Body.bsubst (newestDS (γ := γ) M) bK))
      else
        (congrArg (Body Φ (append ![S] D) γ)
            (by simp only [Flat.inline0, h, ↓reduceIte] : Flat.inline0 K (.br i a.1) = .br i a.1)).mpr
          (Body.br i ⟨a.1, castLD (append_succ (S := S) i h) a.2⟩)
  | _, _, _, .let₁ a tail => .let₁ a (Body.inline0 bK tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.inline0 bK tail)
  | _, _, _, .case e left right => .case e (Body.inline0 bK left) (Body.inline0 bK right)

variable (Φ) (D : Fin exits → Ty α) (S : Ty α) in
/-- **A typed chain of segments** from input `A`. The last segment continues to
the head parameter `S`; each earlier one continues to the next segment's
input `M`. -/
inductive SegChain : Ty α → Type where
  | last {A : Ty α} {s : Flat Φ (1 + exits) 1}
      (w : Body Φ (append ![S] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) : SegChain A
  | cons {A : Ty α} (M : Ty α) {s : Flat Φ (1 + exits) 1}
      (w : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) (rest : SegChain M) : SegChain A

namespace SegChain

variable {D : Fin exits → Ty α} {S : Ty α}

/-- The segments' code. -/
def segs {A : Ty α} : SegChain Φ D S A → List (Flat Φ (1 + exits) 1)
  | @last _ _ _ _ _ _ _ s _ => [s]
  | @cons _ _ _ _ _ _ _ _ s _ rest => s :: rest.segs

/-- **The inlined block**: each segment's continuation runs the rest. -/
def code {A : Ty α} : SegChain Φ D S A → Flat Φ (1 + exits) 1
  | @last _ _ _ _ _ _ _ s _ => s
  | @cons _ _ _ _ _ _ _ _ s _ rest => Flat.inline0 rest.code s

/-- The number of segments. -/
def length {A : Ty α} : SegChain Φ D S A → Nat
  | last _ => 1
  | cons _ _ rest => rest.length + 1

/-- The inlined block's typing. -/
def codeW {A : Ty α} : (c : SegChain Φ D S A) →
    Body Φ (append ![S] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) c.code
  | last w => w
  | cons _ w rest => Body.inline0 rest.codeW w

/-- The input type of the last segment. -/
def lastIn {A : Ty α} : SegChain Φ D S A → Ty α
  | @last _ _ _ _ _ _ A _ _ => A
  | cons _ _ rest => rest.lastIn

/-- The phases before the last, on packed states (#7913). -/
def pchain {A : Ty α} : (c : SegChain Φ D S A) →
    PChain α Φ (packedExitType (List.ofFn D)) (packedExitType [A]) (packedExitType [c.lastIn])
  | last _ => .nil
  | cons _ w rest => .cons (phaseD w) rest.pchain

/-- The last phase. -/
def q {A : Ty α} : SegChain Φ D S A → LTm 1
  | @last _ _ _ _ _ _ A s _ => phaseL A s
  | cons _ _ rest => rest.q

/-- Its derivation: it continues to the packed head state `S + 0`. -/
def qD {A : Ty α} : (c : SegChain Φ D S A) →
    LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [c.lastIn])) c.q (flatTy ![S] D)
  | last w => phaseD w
  | cons _ _ rest => rest.qD

/-- Every intermediate type is an enumeration type. -/
def Enum {A : Ty α} : SegChain Φ D S A → Prop
  | last _ => True
  | cons M _ rest => IsEnum M ∧ rest.Enum

/-- Every segment is a syntactic one-request block (#7939). -/
def OneRequest {A : Ty α} (c : SegChain Φ D S A) : Prop :=
  ∀ s ∈ c.segs, oneRequestBlock s = true

end SegChain

/-- **The one-block graph** whose block is the inlined chain. -/
def chainGraph {D : Fin exits → Ty α} {S : Ty α} (c : SegChain Φ D S S) (a : LTm 0) : FiniteCFG Φ 1 exits 0 :=
  ⟨.br 0 a, fun _ => c.code⟩

/-- Its typing witness, from the entry's typing and the inlined block's. -/
def chainGraphW {D : Fin exits → Ty α} {S : Ty α} (c : SegChain Φ D S S) {a : LTm 0}
    (da : LDer BoundCtx.nil a S) : Witness (chainGraph c a) BoundCtx.nil ![S] D where
  entry := Body.br 0 ⟨a, castLD (append_head 0 rfl).symm da⟩
  block j := Fin.cases c.codeW (fun k => k.elim0) j

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
