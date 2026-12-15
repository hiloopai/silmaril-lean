module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Operands

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs


mutual
theorem goodExpr (e : Raw.Expr) (k : Code) (h : canonicalLiterals k) : canonicalLiterals (expr e k) := by
  cases e <;> simp only [expr,canonicalLiterals]
  case const => split <;> (try split) <;> simp_all [canonicalLiterals,bitMod] <;> grind
  case op n es => exact goodArgs es _ h
  case ccall n w es => exact goodArgs es _ h
  case load en w a => exact goodExpr a _ h
  case ite c a b => exact goodExpr c _ (goodExpr a _ (goodExpr b _ h))
  all_goals assumption
termination_by sizeOf e
decreasing_by all_goals subst_vars; simp_wf; omega

theorem goodArgs (es : List Raw.Expr) (k : Code) (h : canonicalLiterals k) : canonicalLiterals (args es k) := by
  cases es with
  | nil => simpa [args,canonicalLiterals]
  | cons a as => rw [args]; exact goodExpr a _ (goodArgs as _ h)
termination_by sizeOf es
decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem goodBody (ss : List Raw.Stmt) (k : Code) (h : canonicalLiterals k) : canonicalLiterals (body ss k) := by
  induction ss with
  | nil => exact h
  | cons a ss ih =>
    cases a
    case' exit => cases ss
    all_goals simp only [body,canonicalLiterals]
    all_goals repeat' first | assumption | apply goodExpr | simp only [canonicalLiterals] | split

theorem goodCode (b : Raw.Block) : canonicalLiterals (code b) := by
  simp only [code,Id.run,pure]
  repeat' first | apply goodBody | simp only [canonicalLiterals] | split
