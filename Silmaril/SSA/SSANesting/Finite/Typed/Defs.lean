module

public import Silmaril.SSA.SSANesting.Finite.Thms
public import Silmaril.SSA.SSANesting.Typed.Thms

/-!
# Checking Neel Krishnaswami's typed interfaces

Compare context positions, so the signature needs neither a finite universe of
base types nor a decision procedure for equality of base types.
-/

@[expose] public section

namespace SSA.Ord

variable {S : Sig} {Γ L : Ctx S}

namespace NestingCheck

def emptyLabels : Lab ([] : Ctx S) ≃ Empty where
  toFun b := nomatch b.2
  invFun := Empty.elim
  left_inv b := nomatch b.2
  right_inv b := nomatch b

def consLabels (A : S.Ty) (N : Ctx S) : Lab (A :: N) ≃ Option (Lab N) where
  toFun
    | ⟨_, .z⟩ => none
    | ⟨B, .s i⟩ => some ⟨B, i⟩
  invFun
    | none => ⟨A, .z⟩
    | some ⟨B, i⟩ => ⟨B, .s i⟩
  left_inv := by rintro ⟨B, i⟩; cases i <;> rfl
  right_inv := by rintro (_ | ⟨B, i⟩) <;> rfl

scoped instance labelEq : (N : Ctx S) → DecidableEq (Lab N)
  | [] => emptyLabels.decidableEq
  | A :: N =>
    letI := labelEq N
    (consLabels A N).decidableEq

scoped instance labelEnum : (N : Ctx S) → Fintype (Lab N)
  | [] => Fintype.ofEquiv Empty emptyLabels.symm
  | A :: N =>
    letI := labelEnum N
    Fintype.ofEquiv _ (consLabels A N).symm

/-- Enumeration in context order for the parent search. -/
def labels : (N : Ctx S) → List (Lab N)
  | [] => []
  | A :: N => ⟨A, .z⟩ :: (labels N).map fun b => ⟨b.1, .s b.2⟩

/-- Global names are disjoint positions in the input, parameter and definition contexts. -/
def vars (P : Iface S Γ L) : ((A : S.Ty) × P.VarName A) ≃
    Lab Γ ⊕ Lab P.N ⊕ ((n : P.Node) × Lab (P.bnd n)) where
  toFun
    | ⟨A, .inp x⟩ => .inl ⟨A, x⟩
    | ⟨A, .param i⟩ => .inr (.inl ⟨A, i⟩)
    | ⟨A, .bnd n x⟩ => .inr (.inr ⟨n, A, x⟩)
  invFun
    | .inl ⟨A, x⟩ => ⟨A, .inp x⟩
    | .inr (.inl ⟨A, i⟩) => ⟨A, .param i⟩
    | .inr (.inr ⟨n, A, x⟩) => ⟨A, .bnd n x⟩
  left_inv := by rintro ⟨A, x⟩; cases x <;> rfl
  right_inv := by rintro (⟨A, x⟩ | ⟨A, i⟩ | ⟨n, A, x⟩) <;> rfl

def targets (P : Iface S Γ L) : ((A : S.Ty) × P.LabName A) ≃ Lab P.N ⊕ Lab L where
  toFun
    | ⟨A, .blk i⟩ => .inl ⟨A, i⟩
    | ⟨A, .exit i⟩ => .inr ⟨A, i⟩
  invFun
    | .inl ⟨A, i⟩ => ⟨A, .blk i⟩
    | .inr ⟨A, i⟩ => ⟨A, .exit i⟩
  left_inv := by rintro ⟨A, i⟩; cases i <;> rfl
  right_inv := by rintro (⟨A, i⟩ | ⟨A, i⟩) <;> rfl

scoped instance varEq (P : Iface S Γ L) : DecidableEq ((A : S.Ty) × P.VarName A) :=
  (vars P).decidableEq

scoped instance varEnum (P : Iface S Γ L) : Fintype ((A : S.Ty) × P.VarName A) :=
  Fintype.ofEquiv _ (vars P).symm

scoped instance targetEq (P : Iface S Γ L) : DecidableEq ((A : S.Ty) × P.LabName A) :=
  (targets P).decidableEq

scoped instance targetEnum (P : Iface S Γ L) : Fintype ((A : S.Ty) × P.LabName A) :=
  Fintype.ofEquiv _ (targets P).symm

/-- Compare whole typed names to avoid enumerating all types. -/
def memNames {T : S.Ty → Type} [DecidableEq ((A : S.Ty) × T A)]
    (ν : ∀ ⦃A : S.Ty⦄, Var Γ A → T A) (x : (A : S.Ty) × T A) : Decidable (x ∈ names ν) :=
  decidable_of_iff (∃ i : Lab Γ, ⟨i.1, ν i.2⟩ = x)
    ⟨fun ⟨i, h⟩ => h ▸ ⟨i.2, rfl⟩, fun ⟨i, h⟩ => ⟨⟨x.1, i⟩, by simp [h]⟩⟩

variable (P : Iface S Γ L)

scoped instance useMem (n x) : Decidable (x ∈ P.flow.use n) := memNames (P.useName n) x

scoped instance jumpMem (n y) : Decidable (y ∈ P.flow.jump n) := memNames (P.jmpName n) y

scoped instance boundMem (n x) : Decidable (x ∈ P.flow.bound n) :=
  @instDecidableOr _ _ (memNames (fun _ y => GVar.bnd n y) x) (memNames (P.entName n) x)

scoped instance inputMem (x) : Decidable (x ∈ P.flow.inp) := memNames P.inpName x

scoped instance exitMem (y) : Decidable (y ∈ P.flow.exit) := memNames P.exitName y

end NestingCheck

open scoped NestingCheck

/-- Decide (N) together with local freshness on the entire typed interface. -/
def Iface.checkNesting (P : Iface S Γ L) : Bool := P.flow.checkNesting

/-- Outer none means no candidate. Inner none means main. -/
def Iface.findNestParent (P : Iface S Γ L) (b : Lab P.N) : Option P.Node :=
  P.flow.findNestParent (NestingCheck.labels P.N) b

end SSA.Ord
