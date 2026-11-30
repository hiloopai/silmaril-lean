module

public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Thms
public import Silmaril.SSA.MLIR.Institution.Return.Thms
public import Silmaril.SSA.MLIR.Institution.Arith.Defs

/-! The checked word diamond in a typed MLIR dialect with scalar arithmetic. -/

@[expose] public section

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution

open CategoryTheory
open Silmaril.Machine.Lir (Word)
open Silmaril.SSA.SeaOfNodes.Diamond hiding Signature Model
open Silmaril.SSA.RVSDG.MLIR.Graph (signature profile)
open Silmaril.MLIR.Institution (Block OpArity Profile Term)
open Silmaril.MLIR.Institution renaming Signature → DialectSignature, Model → DialectModel
open Silmaril.MLIR.Institution.Return (Index Sentence)
open Silmaril.MLIR.Arith (BinOp Width)

open Silmaril.MLIR.Institution.Arith renaming model → scalarModel, signature → scalarSignature

abbrev scopedSignature : DialectSignature true := signature (MLIR.source WordOp)
abbrev scopedModel : DialectModel scopedSignature := MLIR.model RTL.model
abbrev i64 : Width := ⟨64, by decide⟩

/-- The scalar operations work at the diamond's word port, and other scoped operations
retain their typed control and region interfaces. -/
inductive WordCode : {a : OpArity true} → Profile a PortTy → Type
  | retained {a : OpArity true} {p : Profile a PortTy} (op : scopedSignature.Op p) : WordCode p
  | constant (value : Word) : WordCode (profile [] [.value word] 0 [] [])
  | binary (op : BinOp) : WordCode (profile args [.value word] 0 [] [])

abbrev wordDialect : DialectSignature true := ⟨PortTy, WordCode⟩

/-- Choose the scalar code for arithmetic at the same word profile. -/
def arithmeticPrimitive {ins : List (ValueSort Unit)} {out : ValueSort Unit}
    (op : WordOp ins out) : WordCode (profile (dataPorts ins) [.value out] 0 [] []) :=
  match op with
  | .const value => .constant value
  | .add => .binary .addi
  | .sub => .binary .subi
  | .eq => .retained (.simple (.pure .eq))
  | .ne => .retained (.simple (.pure .ne))
  | .slt => .retained (.simple (.pure .slt))

def arithmeticOpcode {ins outs : List PortTy} (op : Opcode WordOp ins outs) :
    WordCode (profile ins outs 0 [] []) :=
  match op with
  | .pure op => arithmeticPrimitive op
  | .dispatch sort => .retained (.simple (.dispatch sort))

/-- Replace the word constant, addition and subtraction symbols. Comparisons, dispatch
and isolated gamma regions keep their scoped operations. -/
def arithmetic : scopedSignature ⟶ wordDialect where
  sort := id
  symbol
    | .simple op => arithmeticOpcode op
    | .gamma entry exit extra => .retained (.gamma entry exit extra)

/-- Interpret the replacement symbols with the actual scalar arithmetic MLIR model. -/
def wordModel : DialectModel wordDialect where
  carrier := scopedModel.carrier
  op
    | .retained op, values, regions => scopedModel.op op values regions
    | .constant value, _, _ =>
      Fin.cases (scalarModel.op (.constant i64 value) (fun i => i.elim0) (fun r => r.elim0) 0) (fun i => i.elim0)
    | .binary op, values, _ =>
      Fin.cases (scalarModel.op (.binary i64 op)
        (Fin.cases (values (0 : Fin 2)) (fun _ => values (1 : Fin 2))) (fun r => r.elim0) 0) (fun i => i.elim0)

/-- The target also admits the independent scalar arithmetic vocabulary at every positive
width. The diamond's word ports and the standalone scalar ports are tagged separately. -/
abbrev target : DialectSignature true :=
  Silmaril.MLIR.Institution.Signature.disjointSum wordDialect scalarSignature

def includeWord : wordDialect ⟶ target := Silmaril.MLIR.Institution.Signature.disjointSum.inl _ _

def transport : scopedSignature ⟶ target := arithmetic ≫ includeWord

def targetModel : DialectModel target where
  carrier := Sum.elim wordModel.carrier scalarModel.carrier
  op
    | .inl op, values, regions => wordModel.op op values regions
    | .inr op, values, regions => scalarModel.op op values regions

abbrev resultPorts : List PortTy := [.value word]

def diamondIndex : Index scopedSignature := ⟨⟨2, args.get⟩, ⟨1, resultPorts.get⟩⟩

/-- The actual scoped diamond block transported into the larger dialect. -/
def transported {sigs : List (List PortTy)} (g : WordDiamond sigs) :
    Silmaril.MLIR.Institution.Return.blocks target
      (Silmaril.MLIR.Institution.Return.mapIndex transport diamondIndex) :=
  Silmaril.MLIR.Institution.Return.mapBlock transport diamondIndex (MLIR.lower g)

abbrev EmptyContext : Fin 0 → PortTy := Fin.elim0

def literal (value : Word) {n : Nat} {Γ : Fin n → PortTy} : Term scopedSignature Γ (.value word) :=
  .app (S := scopedSignature) (p := profile [] resultPorts 0 [] [])
    (Silmaril.SSA.RVSDG.MLIR.Graph.Op.simple (.pure (WordOp.const value)))
    (fun i => i.elim0) (fun i => i.elim0) 0

def closedArgs (x y : Word) : Block scopedSignature EmptyContext args.get :=
  Fin.cases (literal x) (Fin.cases (literal y) (fun i => i.elim0))

/-- Observe the sole return of the diamond at concrete inputs, with a proposed final state. -/
def call {State : Type} {sigs : List (List PortTy)} (g : WordDiamond sigs)
    (x y returned : Word) (initial final : State) : Sentence scopedSignature State :=
  ⟨⟨0, 1, EmptyContext, resultPorts.get,
      fun i => (MLIR.lower g i).subst (closedArgs x y),
      Fin.cases (literal returned) (fun i => i.elim0)⟩, initial, final⟩

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Institution
