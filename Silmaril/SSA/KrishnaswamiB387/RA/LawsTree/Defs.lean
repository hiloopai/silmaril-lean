module

public import Silmaril.SSA.KrishnaswamiB387.RA.Laws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsTree.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# Heap equations on trees

For RA-Q, `Code.ofTree` observes finite returns and faults of trees of model
actions. The heap laws compare outcomes after erasure. Safety under a
continuation is established separately for two consecutive writes.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The runs of a thread tree at a view -/

variable {Fml : Type} {X : Type}

/-- A run of the thread tree `c` at the view `V` from the memory `m`, knowing `D`, ends at `ret x`,
at the view `V'` in the memory `m'`, having made the names `B`.  Each step is an action of the model
at the view of the run, by `RAV.mach`; a thread node has no step. -/
inductive TEnds : Finset 𝔸 → RA.View 𝔸 → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X → Mem 𝔸 →
    Finset 𝔸 → X → RA.View 𝔸 → Mem 𝔸 → Prop
  | ret (D : Finset 𝔸) (V : RA.View 𝔸) (x : X) (m : Mem 𝔸) : TEnds D V (Tree.ret x) m ∅ x V m
  | step {D : Finset 𝔸} {V V₁ V₂ : RA.View 𝔸} {k : (Std.asigD16 𝔸).Kind} {a : (Std.asigD16 𝔸).Arg k}
      {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
      {m m₁ m₂ : Mem 𝔸} {B₁ B₂ : Finset 𝔸} {b : (Std.asigD16 𝔸).Ret k} {x : X} :
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ → Disjoint B₁ D →
      TEnds (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁ B₂ x V₂ m₂ →
      TEnds D V (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ) m (B₁ ∪ B₂) x V₂ m₂

/-- A run of the thread tree `c` at the view `V` from the memory `m`, knowing `D`, reaches an
action that faults at the view of the run. -/
inductive TFaults : Finset 𝔸 → RA.View 𝔸 → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X → Mem 𝔸 → Prop
  | here {D : Finset 𝔸} {V : RA.View 𝔸} {k : (Std.asigD16 𝔸).Kind} {a : (Std.asigD16 𝔸).Arg k}
      {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
      {m : Mem 𝔸} : (mach 𝔸).step ⟨k, (a, V)⟩ m = none →
      TFaults D V (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ) m
  | step {D : Finset 𝔸} {V V₁ : RA.View 𝔸} {k : (Std.asigD16 𝔸).Kind} {a : (Std.asigD16 𝔸).Arg k}
      {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
      {m m₁ : Mem 𝔸} {B₁ : Finset 𝔸} {b : (Std.asigD16 𝔸).Ret k} :
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ → Disjoint B₁ D →
      TFaults (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁ →
      TFaults D V (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ) m

/-- The thread tree as code at a view. -/
def Code.ofTree (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) : Code 𝔸 X where
  fault D V m := TFaults D V c m
  ends D V m B x V' m' := TEnds D V c m B x V' m'

/-! ## The heap rules, for the two trees of each rule -/

section Trees

open Code

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} {l : 𝔸}

variable (Fml) in
/-- An action of the model, as an action of a thread. -/
abbrev actA (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act :=
  ⟨.inl k, a⟩

end Trees

end RAV

end SSA
