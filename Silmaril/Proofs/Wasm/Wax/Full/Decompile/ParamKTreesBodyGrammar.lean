module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Join.Defs

public section

/-! # Proofs: a `KTree`'s resolved body is in the Core grammar fragment, hint-free, data-free -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binary.Core

theorem preorderList_append {R : Spelling} : ∀ (l₁ l₂ : List (Instr R)),
    preorderList (l₁ ++ l₂) = preorderList l₁ ++ preorderList l₂
  | [], _ => rfl
  | i :: is, l₂ => by simp [preorderList, preorderList_append is l₂]

theorem hasHints_append (l₁ l₂ : List BInstr) :
    Binary.hasHints (l₁ ++ l₂) = (Binary.hasHints l₁ || Binary.hasHints l₂) := by
  simp only [Binary.hasHints, preorderList_append, List.any_append]

theorem attachList_append (hs : List (Nat × Hints Nat)) : ∀ (l₁ l₂ : List BInstr) (n : Nat),
    (attachList hs (l₁ ++ l₂) n).1 =
      (attachList hs l₁ n).1 ++ (attachList hs l₂ (attachList hs l₁ n).2).1
  | [], _, _ => by simp [attachList]
  | i :: is, l₂, n => by
    simp only [List.cons_append, attachList]
    simp [attachList_append hs is l₂]

theorem frag_append : ∀ (l₁ l₂ : List BInstr),
    Binary.CoreGrammar.Frag.list (l₁ ++ l₂) =
      (Binary.CoreGrammar.Frag.list l₁ && Binary.CoreGrammar.Frag.list l₂)
  | [], _ => by simp [Binary.CoreGrammar.Frag.list]
  | i :: is, l₂ => by
    simp only [List.cons_append, Binary.CoreGrammar.Frag.list, frag_append is l₂, Bool.and_assoc]

theorem frag_bcode {t : Silmaril.Wasm.IntType} :
    ∀ c : KTree t, Binary.CoreGrammar.Frag.list c.bcode = true
  | .param _ => rfl
  | .lit _ => rfl
  | .bin _ a b => by
    simp only [KTree.bcode, frag_append, frag_bcode a, frag_bcode b]; rfl
  | .call _ a b => by
    simp only [KTree.bcode, frag_append, frag_bcode a, frag_bcode b]; rfl

theorem hasHints_bcode {t : Silmaril.Wasm.IntType} :
    ∀ c : KTree t, Binary.hasHints c.bcode = false
  | .param _ => by simp [KTree.bcode, Binary.hasHints, preorderList, Instr.preorder]
  | .lit _ => by simp [KTree.bcode, Binary.hasHints, preorderList, Instr.preorder]
  | .bin _ a b => by
    simp only [KTree.bcode, hasHints_append, hasHints_bcode a, hasHints_bcode b]
    simp [Binary.hasHints, preorderList, Instr.preorder]
  | .call _ a b => by
    simp only [KTree.bcode, hasHints_append, hasHints_bcode a, hasHints_bcode b]
    simp [Binary.hasHints, preorderList, Instr.preorder]

theorem attach_bcode {t : Silmaril.Wasm.IntType} :
    ∀ (c : KTree t) (n : Nat), (attachList [] c.bcode n).1 = c.bcode
  | .param _, _ => by simp [KTree.bcode, attachList, attachInstr, hintAt]
  | .lit _, _ => by simp [KTree.bcode, attachList, attachInstr, hintAt]
  | .bin _ a b, _ => by
    simp only [KTree.bcode, attachList_append, attach_bcode a, attach_bcode b]
    simp [attachList, attachInstr, hintAt]
  | .call _ a b, _ => by
    simp only [KTree.bcode, attachList_append, attach_bcode a, attach_bcode b]
    simp [attachList, attachInstr, hintAt]

theorem attachHints_bcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    attachHints [] c.bcode = .ok c.bcode := by
  unfold attachHints
  simp [attach_bcode c 0]

theorem dataIdxs_code {t : Silmaril.Wasm.IntType} :
    ∀ c : KTree t, Expr.dataIdxs c.code = []
  | .param _ => by simp [KTree.code, Expr.dataIdxs, Instr.dataIdxs]
  | .lit _ => by simp [KTree.code, Expr.dataIdxs, Instr.dataIdxs]
  | .bin _ a b => by
    have ha := dataIdxs_code a; have hb := dataIdxs_code b
    simp only [Expr.dataIdxs] at ha hb
    simp [KTree.code, Expr.dataIdxs, ha, hb, Instr.dataIdxs]
  | .call _ a b => by
    have ha := dataIdxs_code a; have hb := dataIdxs_code b
    simp only [Expr.dataIdxs] at ha hb
    simp [KTree.code, Expr.dataIdxs, ha, hb, Instr.dataIdxs]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP
