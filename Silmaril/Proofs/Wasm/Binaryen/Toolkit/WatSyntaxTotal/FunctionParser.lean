module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Module
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ParserDispatcher

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem function_inverse {I : Text.Core.IdCtx} {type : TypeIdx}
    {b : BitVec IntType.i32.width}
    (hft : ∃ ft, functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    ∃ y, functionSyntax? I (i32ConstFunction type b) = some y ∧
      parseFunction? y = some (i32ConstFunction type b) ∧
      ∃ ys, toList? y = some (.atom (.sym "func") :: ys) := by
  obtain ⟨ft, hft, hparams, hctx⟩ := hft
  have hi : indexSyntax? type = some (K (toString type.toNat)) ∧
      parseIndex? (k := .type_) (K (toString type.toNat)) = some type :=
    index_inverse type
  have hyi := hi.1
  have hpyi : parseTypeUse? (L [K "type", K (toString type.toNat)]) = some type := by
    unfold parseTypeUse?
    rw [toList?_listOf]
    exact hi.2
  have htree : ∀ J, instructionTreeAt? J (.intConst .i32 b) =
      some [K "i32.const", K (toString b.toNat)] := by
    intro J
    change instructionTreeAtFuel? (instructionDepth (.intConst .i32 b)) J
      (.intConst .i32 b) = _
    rw [depth_leaf (.intConst .i32 b), treeAt_leaf (.intConst .i32 b) 0 J]
    exact i32Const_tree b
  have hparse : parseInstructions? [K "i32.const", K (toString b.toNat)] =
      some [.intConst .i32 b] := i32Const_parse b
  let y := L [K "func", L [K "type", K (toString type.toNat)], L [K "local"],
    K "i32.const", K (toString b.toNat)]
  refine ⟨y, ?_, ?_, ⟨_, by rw [toList?_listOf]⟩⟩
  · unfold functionSyntax?
    change (functionType? I type >>= fun ft => _) = some y
    rw [hft]
    have hctx' : (I ++ ({} : Text.Core.IdCtx)).Ok := by
      simpa [hparams] using hctx
    simp [i32ConstFunction, hparams, hctx', hyi, htree, y]
  · have hy : toList? y = some
        [K "func", L [K "type", K (toString type.toNat)], L [K "local"],
          K "i32.const", K (toString b.toNat)] := by
      rw [toList?_listOf]
    unfold parseFunction?
    rw [hy]
    change ((do
      let typ ← parseTypeUse? (L [K "type", K (toString type.toNat)])
      let locals ← parseLocals? (L [K "local"])
      let body ← parseInstructions? [K "i32.const", K (toString b.toNat)]
      pure { type := typ, locals := locals, body := body }) =
      some (i32ConstFunction type b))
    rw [hpyi]
    simp only [parseLocals?, toList?_listOf]
    rw [hparse]
    rfl

theorem parseFields?_single_i32ConstFunction {I : Text.Core.IdCtx} {type : TypeIdx}
    {b : BitVec IntType.i32.width} {f : Func}
    (hf : f = i32ConstFunction type b)
    (hft : ∃ ft, functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    ∃ y, functionSyntax? I f = some y ∧ parseFunction? y = some f ∧
      parseFields? [y] = some { funcs := [f] } := by
  subst hf
  obtain ⟨y, hy, hpy, hh⟩ := function_inverse hft
  exact ⟨y, hy, hpy, parseFields?_single_function hh hpy⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
