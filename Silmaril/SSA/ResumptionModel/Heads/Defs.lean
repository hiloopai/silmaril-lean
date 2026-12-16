module

public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegHom.Thms
public import Mathlib.GroupTheory.GroupAction.Hom

/-! # First-segment ends of Neel Krishnaswami's *ssa-v2*, model §5.9 -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

/-- The result or thread node of a segment. In particular a fork has both
the child and the name-indexed parent continuations. -/
inductive RawHead (𝔸 Fml X Y : Type u)
  | ret (x : X)
  | op (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (next : ThrKind.Ret 𝔸 k → Y)

variable {𝔸 Fml X Y Z : Type u} [DecidableEq 𝔸] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

def RawHead.rename (π : FinPerm 𝔸) : RawHead 𝔸 Fml X Y → RawHead 𝔸 Fml X Y
  | .ret x => .ret (π • x)
  | .op k v f => .op k (π • v) (fun r => π • f (π⁻¹ • r))

instance : MulAction (FinPerm 𝔸) (RawHead 𝔸 Fml X Y) where
  smul := RawHead.rename
  one_smul x := by
    change x.rename 1 = x
    cases x <;> simp [RawHead.rename]
  mul_smul π σ x := by
    change x.rename (π * σ) = (x.rename σ).rename π
    cases x <;> simp [RawHead.rename, mul_smul]

def RawHead.map (f : Y → Z) : RawHead 𝔸 Fml X Y → RawHead 𝔸 Fml X Z
  | .ret x => .ret x
  | .op k v next => .op k v (f ∘ next)

variable (𝔸 Fml X Y) in
/-- The uniformly finitely supported part of the polynomial of thread nodes. -/
def Head := {e : RawHead 𝔸 Fml X Y // ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) e}

instance : Nominal 𝔸 (Head 𝔸 Fml X Y) where
  smul π e := ⟨π • e.1, by
    obtain ⟨s, hs⟩ := e.2
    exact ⟨s.map π.toEmbedding, by rw [Finset.coe_map]; exact hs.smul π⟩⟩
  one_smul e := Subtype.ext (one_smul _ e.1)
  mul_smul π σ e := Subtype.ext (mul_smul π σ e.1)
  exists_supports e := by
    obtain ⟨s, hs⟩ := e.2
    exact ⟨s, fun π hπ => Subtype.ext (hs π hπ)⟩

/-- Equivariant maps of nominal carriers. -/
abbrev Arrow (𝔸 Y Z : Type u) [Nominal 𝔸 Y] [Nominal 𝔸 Z] := Y →[FinPerm 𝔸] Z

theorem RawHead.map_rename (f : Arrow 𝔸 Y Z) (π : FinPerm 𝔸) (e : RawHead 𝔸 Fml X Y) :
    (π • e).map f = π • e.map f := by
  change (e.rename π).map f = (e.map f).rename π
  cases e <;> simp [RawHead.map, RawHead.rename, Function.comp_def]

def Head.map (f : Arrow 𝔸 Y Z) : Arrow 𝔸 (Head 𝔸 Fml X Y) (Head 𝔸 Fml X Z) where
  toFun e := ⟨e.1.map f, by
    obtain ⟨s, hs⟩ := e.2
    exact ⟨s, fun π hπ => by rw [← RawHead.map_rename, hs π hπ]⟩⟩
  map_smul' π e := Subtype.ext (RawHead.map_rename f π e.1)

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

abbrev Threads (𝔸 Fml : Type u) (S : ActSig.{u}) (X : Type u) [DecidableEq 𝔸]
    [Nominal 𝔸 Fml] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] :=
  FsTree 𝔸 (thrSigF 𝔸 Fml S) X

/-- A total projection. The dummy stop for a malformed right summand is
unreachable by `AExits.cut_end`. -/
noncomputable def readNode (a : (thrSigF 𝔸 Fml S).Act)
    (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X) :
    RawHead 𝔸 Fml X (Threads 𝔸 Fml S X) :=
  match a with
  | ⟨.inl _, _⟩ => .op .stop .unit PEmpty.elim
  | ⟨.inr k, v⟩ => .op k v fun r => Tree.fs 𝔸 (κ r)

noncomputable def readEnd : Tree.End 𝔸 Fml S X → RawHead 𝔸 Fml X (Threads 𝔸 Fml S X)
  | .inl x => .ret x
  | .inr t => t.1.elim (fun _ => .op .stop .unit PEmpty.elim) readNode
      (.op .stop .unit PEmpty.elim)

end Silmaril.SSA.ResumptionModel
