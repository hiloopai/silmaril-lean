module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms

@[expose] public section

/-! # WAT identifier-form parsing for nested `STree` bodies -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeSource

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding

private theorem stToks_head : ∀ e : STree, ∃ s tl, stToks e = .atom (.sym s) :: tl
  | .local _ => ⟨_, _, rfl⟩
  | .bin o a b => by
    obtain ⟨s, tl, h⟩ := stToks_head a
    exact ⟨s, tl ++ (stToks b ++ [.atom (.sym (opKeyword .i32 o))]), by simp [stToks, h]⟩
  | .blk _ => ⟨_, _, rfl⟩
  | .ite c a b => by
    obtain ⟨s, tl, h⟩ := stToks_head c
    exact ⟨s, tl ++ (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym "i32")] ::
      (stToks a ++ .atom (.sym "else") :: (stToks b ++ [.atom (.sym "end")] ))),
      by simp [stToks, h]⟩

private theorem stToks_head_exists (e : STree) :
    ∃ a r, stToks e = .atom a :: r := by
  obtain ⟨s, tl, h⟩ := stToks_head e
  exact ⟨.sym s, tl, h⟩

/-- The WAT identifier-form parser consumes an already constructed S-expression for every nested `STree` body. -/
theorem module_st (e : STree) :
    (Source.module? (oneFuncWaxTree .i32 (stToks e))).map Subtype.val =
      some (treeMod .i32 (stCode e)) := by
  exact module_oneFuncWaxTree_of_hints .i32 _ _ (stToks_head_exists e) (fun R => syntaxTypeHints_st e R)
    (fun J h => expr_st e J h)

/-- The supported WAT identifier-form parser has the same exact nested `STree` result. -/
theorem parseSupported_st (e : STree) :
    parseSupported? (oneFuncWaxTree .i32 (stToks e)) = some (treeMod .i32 (stCode e)) := by
  exact parseSupported_oneFuncWaxTree_of_hints .i32 _ _ (stToks_head_exists e) (fun R => syntaxTypeHints_st e R) (fun J h => expr_st e J h)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeSource
