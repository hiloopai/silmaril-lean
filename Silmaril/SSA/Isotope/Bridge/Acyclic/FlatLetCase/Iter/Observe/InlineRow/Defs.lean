module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Defs

/-! # One inlined row of request segments in a flat graph

A graph row may be a chain of one-request segments inlined into one block,
inside an otherwise arbitrary graph.

**Segments.**
- An *intermediate segment* is flat code over one variable with labels
  `1 + exits`. Label `0` continues to the next segment, and label `j + 1`
  exits at `j`. It cannot jump to a block.
- The *last segment* is an ordinary graph block, `Flat Φ (blocks + exits) 1`.
  It may jump to any block, including its own row's head, or exit.

**Relabeling** (`Flat.inlineAt K s`).
- `br 0 a` becomes `let₁ a K`, with `K` reading only the bound argument.
- `br (j + 1) a` becomes the graph exit `br (blocks + j) a`.

Exits therefore keep their order and their packet types.

**Typed chains** (`RowChain Φ R D A`).
- The segments run from the row parameter `A`.
- The intermediate types `M` are explicit.
- `RowChain.code` is the inlined block, and `RowChain.codeW` its typing.

**Phases** (#7913).
- Intermediate segment `s` becomes the phase `segL s : M ⊢ B + M'`, with
  `next ↦ inr` and `exit j ↦ inl (injL j)`.
- The last segment becomes `flatL s : L ⊢ B + S`, with the graph's own
  routing into the packed row state `S`.

**The (row, phase) ↦ label map of the normal form.** In the phase-split
loop (#7888, `Chain.splitWith`) the state is `((C + A) + M₁) + … + M_k`:
- `C` packs the other rows, in order;
- `A` is the designated row's parameter, at phase `0`;
- `M_i` is that row's phase `i`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u}

/-- **Inline a segment's continuation**, relabeling its exits into the graph's
exits: `br 0 a ↦ let₁ a K`, `br (j + 1) a ↦ br (blocks + j) a`. -/
def Flat.inlineAt {blocks exits : Nat} (K : Flat Φ (blocks + exits) 1) :
    {m : Nat} → Flat Φ (1 + exits) m → Flat Φ (blocks + exits) m
  | _, .br i a => if h : i.val = 0 then .let₁ a (K.bsubst fun _ => .bv 0) else .br ⟨blocks + (i.val - 1), by omega⟩ a
  | _, .let₁ a b => .let₁ a (inlineAt K b)
  | _, .let₂ a b => .let₂ a (inlineAt K b)
  | _, .case e l r => .case e (inlineAt K l) (inlineAt K r)

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)

variable {α Φ : Type} [HasTy Φ (Ty α)] {exits : Nat}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- An intermediate segment as a phase: continue (`inr`) or exit at `j` (`inl`). -/
def segL : {m : Nat} → Flat Φ (1 + exits) m → LTm m
  | _, .br i a => if i.val = 0 then .inr a else .inl (injL (i.val - 1) a)
  | _, .let₁ a b => .let₁ a (segL b)
  | _, .let₂ a b => .let₂ a (segL b)
  | _, .case e l r => .case e (segL l) (segL r)

omit [HasTy Φ (Ty α)] in
theorem append_exit_succ {M : Ty α} {D : Fin exits → Ty α} (i : Fin (1 + exits)) (h : i.val ≠ 0) :
    At (List.ofFn D) (i.val - 1) (append ![M] D i) := by
  have hb : ¬ i.val < 1 := by omega
  exact append_exit (R := ![M]) i hb

/-- The phase typing of an intermediate segment. -/
def Body.segD {M : Ty α} {D : Fin exits → Ty α} :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (1 + exits) m} →
      Body Φ (append ![M] D) γ f → LDer γ (segL f) (.coprod (packedExitType (List.ofFn D)) M)
  | _, _, _, .br i a =>
      if h : i.val = 0 then
        castLTm (by simp [segL, h]) (.inr (castLD (append_head i h) a.2))
      else
        castLTm (by simp [segL, h]) (.inl (injLD (i.val - 1) (append_exit_succ i h) a.2))
  | _, _, _, .let₁ a tail => .let₁ a.2 tail.segD
  | _, _, _, .let₂ a tail => .let₂ a.2 tail.segD
  | _, _, _, .case e left right => .case e.2 left.segD right.segD

omit [HasTy Φ (Ty α)] in
theorem append_exit_shift {blocks : Nat} {M : Ty α} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    (i : Fin (1 + exits)) (h : i.val ≠ 0) :
    append ![M] D i = append R D ⟨blocks + (i.val - 1), by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin exits, i = Fin.natAdd 1 j := ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  have e' : (⟨blocks + ((Fin.natAdd 1 j).val - 1), by simp⟩ : Fin (blocks + exits)) = Fin.natAdd blocks j :=
    Fin.ext (by simp)
  rw [e', SSA.FiniteSum.append_right, SSA.FiniteSum.append_right]

/-- **Typing survives inlining and relabeling.** -/
def Body.inlineAt {blocks : Nat} {M : Ty α} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}
    {K : Flat Φ (blocks + exits) 1}
    (bK : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K) :
    {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (1 + exits) m} →
      Body Φ (append ![M] D) γ f → Body Φ (append R D) γ (Flat.inlineAt K f)
  | _, γ, _, .br i a =>
      if h : i.val = 0 then
        (congrArg (Body Φ (append R D) γ) (by simp only [Flat.inlineAt, h, ↓reduceDIte] :
            Flat.inlineAt K (.br i a.1) = .let₁ a.1 (K.bsubst fun _ => .bv 0))).mpr
          (Body.let₁ (A := M) ⟨a.1, castLD (append_head i h) a.2⟩ (Body.bsubst (newestDS (γ := γ) M) bK))
      else
        (congrArg (Body Φ (append R D) γ) (by simp only [Flat.inlineAt, h, ↓reduceDIte] :
            Flat.inlineAt K (.br i a.1) = .br ⟨blocks + (i.val - 1), by omega⟩ a.1)).mpr
          (Body.br _ ⟨a.1, castLD (append_exit_shift (R := R) i h) a.2⟩)
  | _, _, _, .let₁ a tail => .let₁ a (Body.inlineAt bK tail)
  | _, _, _, .let₂ a tail => .let₂ a (Body.inlineAt bK tail)
  | _, _, _, .case e left right => .case e (Body.inlineAt bK left) (Body.inlineAt bK right)

variable (Φ) {blocks : Nat} (R : Fin blocks → Ty α) (D : Fin exits → Ty α) in
/-- **A typed row of request segments** from input `A`. The last segment is a
graph block; each earlier one continues to the next segment's input `M`. -/
inductive RowChain : Ty α → Type where
  | last {A : Ty α} {s : Flat Φ (blocks + exits) 1}
      (w : Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) : RowChain A
  | cons {A : Ty α} (M : Ty α) {s : Flat Φ (1 + exits) 1}
      (w : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) (rest : RowChain M) : RowChain A

namespace RowChain

variable {blocks : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **The inlined row**: each segment's continuation runs the rest. -/
def code {A : Ty α} : RowChain Φ R D A → Flat Φ (blocks + exits) 1
  | @last _ _ _ _ _ _ _ _ s _ => s
  | @cons _ _ _ _ _ _ _ _ _ s _ rest => Flat.inlineAt rest.code s

/-- Its typing. -/
def codeW {A : Ty α} : (c : RowChain Φ R D A) →
    Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) c.code
  | last w => w
  | cons _ w rest => Body.inlineAt rest.codeW w

/-- The input type of the last segment. -/
def lastIn {A : Ty α} : RowChain Φ R D A → Ty α
  | @last _ _ _ _ _ _ _ A _ _ => A
  | cons _ _ rest => rest.lastIn

/-- The last segment, a graph block. -/
def lastSeg {A : Ty α} : (c : RowChain Φ R D A) → Flat Φ (blocks + exits) 1
  | @last _ _ _ _ _ _ _ _ s _ => s
  | cons _ _ rest => rest.lastSeg

def lastW {A : Ty α} : (c : RowChain Φ R D A) →
    Body Φ (append R D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc c.lastIn) c.lastSeg
  | last w => w
  | cons _ _ rest => rest.lastW

/-- The intermediate phases (#7913). -/
def pchain {A : Ty α} : (c : RowChain Φ R D A) → PChain α Φ (packedExitType (List.ofFn D)) A c.lastIn
  | last _ => .nil
  | cons _ w rest => .cons w.segD rest.pchain

/-- The intermediate segments. -/
def mids {A : Ty α} : RowChain Φ R D A → List (Flat Φ (1 + exits) 1)
  | last _ => []
  | @cons _ _ _ _ _ _ _ _ _ s _ rest => s :: rest.mids

/-- Every intermediate type is an enumeration type. -/
def Enum {A : Ty α} : RowChain Φ R D A → Prop
  | last _ => True
  | cons M _ rest => IsEnum M ∧ rest.Enum

/-- Every segment is a syntactic one-request block (#7939). -/
def OneRequest {A : Ty α} (c : RowChain Φ R D A) : Prop :=
  (∀ s ∈ c.mids, oneRequestBlock s = true) ∧ oneRequestBlock c.lastSeg = true

end RowChain

section Swap

/-- Swap the newest packed value `A + C` to `C + A`. -/
def swapL {m : Nat} : LTm (m + 1) := .case (.bv 0) (.inr (.bv 0)) (.inl (.bv 0))

/-- Post-compose a result `B + (A + C)` with the swap. -/
def postL {m : Nat} (t : LTm m) : LTm m := .case t (.inl (.bv 0)) (.inr swapL)

def swapD {m : Nat} {γ : BoundCtx (Ty α) m} {A C : Ty α} :
    LDer (γ.snoc (.coprod A C)) swapL (.coprod C A) :=
  .case (A := A) (B := C) .bv (.inr .bv) (.inl .bv)

def postD {m : Nat} {γ : BoundCtx (Ty α) m} {B A C : Ty α} {t : LTm m} (d : LDer γ t (.coprod B (.coprod A C))) :
    LDer γ (postL t) (.coprod B (.coprod C A)) :=
  .case d (.inl .bv) (.inr swapD)

/-- The swap, compiled. -/
abbrev swapI {m : Nat} : LetIter.LocallyNameless.Tm Empty Φ (m + 1) := .case (.bv 0) (.inr (.bv 0)) (.inl (.bv 0))

/-- Post-composition with the swap, compiled. -/
abbrev postI {m : Nat} (t : LetIter.LocallyNameless.Tm Empty Φ m) : LetIter.LocallyNameless.Tm Empty Φ m :=
  .case t (.inl (.bv 0)) (.inr swapI)

end Swap

section Tail

variable {n : Nat}

/-- The packed parameters of rows `1, …, n`. -/
abbrev tailTy (R : Fin (n + 1) → Ty α) : Ty α := packedExitType (List.ofFn fun i : Fin n => R i.succ)

omit [HasTy Φ (Ty α)] in
theorem packed_succ (R : Fin (n + 1) → Ty α) : packedExitType (List.ofFn R) = .coprod (R 0) (tailTy R) := by
  rw [List.ofFn_succ]
  rfl

/-- The dispatch over rows `1, …, n`, with the graph's routing. -/
def tailL (g : FiniteCFG Φ (n + 1) exits 0) (R : Fin (n + 1) → Ty α) : LTm (0 + 0 + 1) :=
  dispL (List.ofFn fun i : Fin n => R i.succ)
    (fun i h k => underIterL k (flatL (g.block ⟨i + 1, by simp at h; omega⟩))) 0

def tailD {g : FiniteCFG Φ (n + 1) exits 0} {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α}
    (w : Witness g BoundCtx.nil R D) :
    LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (tailL g R) (flatTy R D) :=
  dispLD (β := BoundCtx.nil) _ _
    (fun i h xs => castCtxLD (by simp) (underIterLD (w.block ⟨i + 1, by simp at h; omega⟩).letD xs)) []

/-- **The passive dispatcher**: rows `1, …, n`, continuing into `C + A`. -/
def passiveD {g : FiniteCFG Φ (n + 1) exits 0} {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α}
    (w : Witness g BoundCtx.nil R D) :
    LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (postL (tailL g R))
      (.coprod (packedExitType (List.ofFn D)) (.coprod (tailTy R) (R 0))) :=
  postD (castLD (by rw [flatTy, packed_succ]; rfl) (tailD w))

/-- **The designated row's last phase**, continuing into `C + A`. -/
def lastD {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α} {A : Ty α} (c : RowChain Φ R D A) :
    LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc c.lastIn) (postL (flatL c.lastSeg))
      (.coprod (packedExitType (List.ofFn D)) (.coprod (tailTy R) (R 0))) :=
  postD (castLD (by rw [flatTy, packed_succ]; rfl) c.lastW.letD)

/-- `k` left injections. -/
def injlL : Nat → LTm 0 → LTm 0
  | 0, t => t
  | k + 1, t => injlL k (.inl t)

/-- The split loop's entry: swap the packed entry value, then enter phase `0`
behind the row's `k` intermediate states. -/
def rowEntry (k : Nat) (a : LTm 0) : LTm 0 := injlL k (.let₁ a swapL)

/-- The split loop entry's typing. -/
def RowChain.entryD {R : Fin (n + 1) → Ty α} {D : Fin exits → Ty α} :
    {A : Ty α} → (c : RowChain Φ R D A) → {X : Ty α} → {t : LTm 0} → LDer BoundCtx.nil t X →
      LDer BoundCtx.nil (injlL c.mids.length t) (c.pchain.state X)
  | _, .last _, _, _, d => d
  | _, .cons M _ rest, _, _, d => rest.entryD (.inl (B := M) d)

end Tail

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
