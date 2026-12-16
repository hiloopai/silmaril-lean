module

public import Silmaril.SSA.MorphismCompleteness.CellValidity
public import Silmaril.SSA.MorphismCompleteness.Typicality

/-!
# A class of local models of Neel Krishnaswami's heap theory

The pure data, scheduler and nominal separation algebra are fixed.
The cell predicate and four actions may vary together. These are new
definitions for C1 in *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules

open _root_.SSA Nom Ref Std HeapTypicality
open Allocation (Cells)

variable {N : Type} [DecidableEq N] [Infinite N] (I : Implementation N) (C : Cells I.model)

/-- The original five specifications as functions of the interpretation of
points-to. Allocation and choice reuse the existing specifications. -/
def spec : (f : SEOp) → Spec I.model f
  | .read => {
      G := .base .val
      pre := fun l b => C.sat (((), b), l)
      post := fun l b x => {w | x = b ∧ w ∈ C.sat (((), b), l)}
      pre_smul := fun π _ _ _ h => C.smul_mem π _ _ h
      post_smul := fun π _ _ _ _ ⟨e, h⟩ => ⟨congrArg (π • ·) e, C.smul_mem π _ _ h⟩ }
  | .write => {
      G := .unit
      pre := fun a _ => {w | ∃ b, w ∈ C.sat (((), b), a.1)}
      post := fun a _ _ => C.sat (((), a.2), a.1)
      pre_smul := fun π _ _ _ ⟨b, h⟩ => ⟨π • b, C.smul_mem π _ _ h⟩
      post_smul := fun π _ _ _ _ h => C.smul_mem π _ _ h }
  | .free => {
      G := .unit
      pre := fun l _ => {w | ∃ b, w ∈ C.sat (((), b), l)}
      post := fun _ _ _ => {SepAlg.emp}
      pre_smul := fun π _ _ _ ⟨b, h⟩ => ⟨π • b, C.smul_mem π _ _ h⟩
      post_smul := fun π _ _ _ _ h => h.symm ▸ NomSepAlg.smul_emp π }
  | .alloc => Allocation.minimal C
  | .ch => I.spec .ch

/-- The action table before adding the typed region equations. -/
def contracts : Specs I.model := ⟨spec I C, (Std.specs N).fresh, fun _ _ _ _ => False⟩

/-- A sufficient model class for §5.1 on the fixed signature. W1 and W2
hold on the common state space. I1 holds for every set of standard
value equations. We require I9 and reflection of compatibility for
nonfreeing actions, from which the exchange and havoc rules follow.
Both ghost side conditions of the heap schemas hold globally. -/
structure Lawful (impl : Implementation N) (cells : Cells impl.model) : Prop where
  equivariant : impl.machine.Equivariant
  enabled : ∀ a w, impl.machine.step a w ≠ some ∅
  specified : ∀ f, (spec impl cells f).Valid (f = .alloc)
  equations : ∀ {Γ k} {L : LTyR impl.model Γ k} {r s P},
    Rule impl cells (contracts impl cells) P r s → TypReg L r P → TypReg L s P → EqReg L r s P
  precise : ∀ {Γ} (l : Tm sig .pure Γ (.base .loc)), FixIgnores.Precise (occupied impl cells l)
  functional : ∀ {Γ} (l : Tm sig .pure Γ (.base .loc)) (γ : impl.model.env Γ),
    ((point impl cells (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ).Functional
  fit : ∀ f a, f ≠ SEOp.free → ResourceLaws.ReflectsFit impl.model ⟨.inl f, a⟩
  noPrivate : ∀ f a, f ≠ SEOp.alloc → ∀ {w O}, impl.machine.step ⟨f, a⟩ w = some O →
    ∀ {o}, o ∈ O → ∃ x u, o = Res.mk ∅ (x, u)
  readOnly : impl.model.ReadOnly SEOp.read
  deterministic : ∀ f, f ≠ .ch → impl.model.Deterministic f
  allocFresh : ∀ (v : Val N) w O, impl.machine.step ⟨SEOp.alloc, v⟩ w = some O →
    ∀ o ∈ O, ∃ (l : N) (u : Heap N), l ∉ supp w ∧ l ∉ supp (𝔸 := N) v ∧ o = Res.mk {l} (l, u)
  noInvent : impl.machine.NoInvent
  localActions : LocalOutcomes.I9 (contracts impl cells)

/-- A local interpretation on finite-map states. -/
structure LocalHeap (N : Type) [DecidableEq N] [Infinite N] where
  impl : Implementation N
  cells : Cells impl.model
  laws : Lawful impl cells

/-- The model also belongs to the wider class for the C1 allocation equation. -/
def LocalHeap.world (H : LocalHeap N) : Allocation.World where
  interp := ⟨N, Heap N, H.impl.model⟩
  cells := H.cells
  nonempty := (Allocation.standard N).nonempty
  apart := (Allocation.standard N).apart
  equivariant := H.laws.equivariant
  noInvent := H.laws.noInvent
  w1 := Heap.w1
  alloc := by
    have h := H.laws.specified SEOp.alloc
    simpa only [spec, eq_self] using h

/-- Empty, or containing at least one logical cell. Both variables are
bound. This is the formula of `HeapTypicality.Reserved.covered`. -/
def covered (A : Allocation.World) {Γ : Ctx sig} : Assn A.interp.model Γ :=
  let pt : Assn A.interp.model (.base .val :: .base .loc :: Γ) :=
    ⟨fun δ => A.cells.sat (((), δ.2), δ.1.2), fun π _ _ h => A.cells.smul_mem π _ _ h⟩
  .or .emp (pt.star .top).ex.ex

/-- The same common preconditions as the existing two-model language. -/
def language {K : Type*} (A : K → Allocation.World) :
    AssertionCompleteness.Language (fun i => (A i).interp) where
  Pre Γ := Tm sig .pure Γ (.base .val)
  pre i _ v := .or (.eq v (.pop (S := sig) (.num 0) .unit)) (AssertionCompleteness.neg (covered (A i)))
  Post _ _ := Unit
  post i Γ l _ := AssertionCompleteness.Pointers.unrestricted (A i).interp.model Γ l

end Silmaril.SSA.MorphismCompleteness.CellRules
