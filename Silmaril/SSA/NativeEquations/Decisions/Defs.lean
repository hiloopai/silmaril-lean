module

public import Silmaril.SSA.NativeEquations.Loops.Thms
public import Silmaril.SSA.NativeEquations.Continuous.Thms
public import Silmaril.SSA.NativeEquations.Regions.Model
public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Prelude.BinTree.Defs

/-! # Recursive decisions in Neel Krishnaswami's calculi and native SSA

Each iteration begins with an observable call to `none`. Test `some e`
chooses its left or right subtree by the response. Leaves either return
or repeat. The repeated state and the final payload are unit.
-/

@[expose] public section

namespace SSA.NativeEquations.Decisions

open Silmaril.Isotope Silmaril.Isotope.LetIter

abbrev U : Silmaril.Ty Empty := .unit
abbrev Bit : Silmaril.Ty Empty := .coprod U U

variable (E : Type)

/-- False leaves return, true leaves restart the whole tree. -/
abbrev Body := Silmaril.ATree E Bool

abbrev sig : Sig := requests (B := Empty) (Option E) (fun _ => .unit) (fun _ => .sum .unit .unit)

@[instance_reducible] def types : Silmaril.HasTy (Option E) (Silmaril.Ty Empty) :=
  ⟨fun _ => U, fun _ => Bit⟩

@[instance_reducible] def effects : Silmaril.HasEff (Option E) Bool := ⟨fun _ => true⟩

attribute [local instance] types effects

variable {E}

def tests {Γ : SSA.Ctx (sig E)} : Body E → SSA.Tm (sig E) .imp Γ (.sum .unit .unit)
  | .leaf false => .inl .unit
  | .leaf true => .inr .unit
  | .node e l r => .case (.eop (some e) .unit) (tests l) (tests r)

def step (b : Body E) : SSA.Tm (sig E) .imp [.unit] (.sum .unit .unit) :=
  .let_ (.eop none .unit) (tests b)

def source (b : Body E) : SSA.Tm (sig E) .imp [] .unit := .iter .unit (step b)

def lexical (b : Body E) : Rgn (sig E) [] [.unit] := loopCFG .z .unit (step b)

def nativeTests {n : Nat} : Body E → LocallyNameless.Tm Empty (Option E) n
  | .leaf false => .inl .unit
  | .leaf true => .inr .unit
  | .node e l r => .case (.op (some e) .unit) (nativeTests l) (nativeTests r)

def native (b : Body E) : LocallyNameless.Tm Empty (Option E) 0 :=
  .iter .unit (.let₁ (.op none .unit) (nativeTests b))

def testsTyped {n : Nat} (β : BoundCtx (Silmaril.Ty Empty) n) (b : Body E) :
    LocallyNameless.Derivation (Option E) .nil β (nativeTests b) Bit :=
  match b with
  | .leaf false => .inl .unit
  | .leaf true => .inr .unit
  | .node _ l r => .case (.op .unit) (testsTyped (β.snoc U) l) (testsTyped (β.snoc U) r)

def typed (b : Body E) : LocallyNameless.Derivation (Option E) .nil .nil (native b) U :=
  .iter .unit (.let₁ (.op .unit) (testsTyped ((.nil : BoundCtx _ 0).snoc U |>.snoc Bit) b))

def regionTests : Body E → LambdaSSA.Tm (Option E)
  | .leaf false => .inl .unit
  | .leaf true => .inr .unit
  | .node e l r => .case (.op (some e) .unit) (regionTests l) (regionTests r)

/-- One local block. Exit 1 leaves the CFG, exit 0 transfers back to the block. -/
def region (b : Body E) : LambdaSSA.Region (Option E) :=
  .let₁ .unit (.cfg (.br 0 (.var 0)) 1 fun _ =>
    .case (.let₁ (.op none .unit) (regionTests b)) (.br 1 (.var 0)) (.br 0 (.var 0)))

end SSA.NativeEquations.Decisions
