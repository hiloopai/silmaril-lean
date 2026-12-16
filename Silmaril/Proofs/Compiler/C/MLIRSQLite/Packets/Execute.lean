module

public import Silmaril.Compiler.C.MLIRSQLite.Packets.Defs
public import Silmaril.Compiler.C.CLifting.Views.Execution

public section
namespace Silmaril.Compiler.C.MLIRSQLite.Packets.Proofs

open CLifting.Views (pair? fileSpec journalSpec outputSpec mutexSpec lockSpec sizePacket enterPacket)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.CallsABI.Nominal (PtrContext PtrSpec DataPtr reconstruct? LocalTy)
open Silmaril.MLIR.SQLite.Nominal.Functions (Function size_tree map_memory enter_compatible)

theorem allows {s predicates d v} (ok : SourceFits s predicates d v)
    (t : LocalTy) (ht : { s.locals with allowI1 := predicates }.allows v t) : d.allows v t := by
  cases t with
  | i1 => exact ok.2.2.1 ht
  | atom u => exact decide_eq_true (ok.2.2.2.1 u (of_decide_eq_true ht))
  | record tag =>
    obtain ⟨r, member, name⟩ := List.any_eq_true.mp ht
    exact List.any_eq_true.mpr ⟨r, ok.2.2.2.2 r member, name⟩

theorem size_packet (ctx : PtrContext Nat) (file : DataPtr Nat "void") (journal : PtrSpec)
    (out : DataPtr Nat "void") (g : Grants) (h : Heap) :
    sizeVoid ctx file journal out g h = (sizePacket ctx file journal out g h).map encode := by
  unfold sizeVoid sizePacket
  cases pair? CLifting.Views.size Nominal.fileSize.locals ctx fileSpec journalSpec file journal with
  | none => rfl
  | some pair =>
    obtain ⟨_, j⟩ := pair
    cases reconstruct? Nominal.fileSize.locals ctx outputSpec out with
    | none => rfl
    | some y =>
      simp only [bind, Option.bind]
      erw [Function.run_project, size_tree _ _ 0, map_memory]
      rfl

theorem enter_packet {W E} (ctx : W → PtrContext Nat) (m : Model W E)
    (p : DataPtr Nat "void") (field : PtrSpec) :
    enterVoid ctx m p field = enterPacket ctx m p field := by
  funext w tr r w'
  unfold enterVoid enterPacket
  cases pair? Nominal.enter.locals Nominal.enter.locals (ctx w) mutexSpec lockSpec p field with
  | none => rfl
  | some pair =>
    obtain ⟨parent, member⟩ := pair
    dsimp only
    erw [enter_compatible, MLIR.SQLite.mutexEnter_calls, Nominal.enter_checked]

end Silmaril.Compiler.C.MLIRSQLite.Packets.Proofs
