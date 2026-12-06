module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc

@[expose] public section

/-! # Proofs: the field passes and contexts of `Source.module?` on Wax's rendering

* `field_type`, `hint_type`: the type field, under any context. Both hold by kernel reduction:
  the value types `i32`/`i64` do not consult the context.
* `hints_quiet`, `srcToks_quiet`, `hint_func`: the function field's hint is the function name
  `f_0` with no signature hints, because no body token is a block or indirect-call keyword.
* `field_type_eq`, `field_func_eq`, `fields_val`: both fields under `passCtx t`. The function
  field uses `field_waxField`, whose four context premises hold for `passCtx t` by `rfl` and
  `decide`.
* `moduleFields_waxTree`, `provisional_eq`, `refined_eq`, `passCtx_ok`, `ordered_passOuts`,
  `startCount_passOuts`: the field list, the provisional and refined contexts, and the final
  `Ok`, import-order and start checks of `module?`, each stated on its own.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

theorem field_type (I : IdCtx) (t : IntType) :
    (Source.field? I (waxTypeTree t)).map Subtype.val =
      some ([.type (funcRec (treeFT t))], typeCtx t, []) := by
  cases t <;> rfl

theorem hint_type (R : IdCtx) (t : IntType) :
    Source.fieldHintAt R (waxTypeTree t) = (typeCtx t, []) := by
  cases t <;> rfl

/-- A body token that contributes no signature hint. -/
def Quiet (x : SExp) : Prop :=
  (∃ s, x = .atom (.sym s) ∧ s ≠ "call_indirect" ∧ s ≠ "return_call_indirect" ∧
    s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table") ∨ ∃ n, x = .atom (.id n)

theorem hints_quiet (R : IdCtx) :
    ∀ (f : Nat) (xs : List SExp), (∀ x ∈ xs, Quiet x) → Source.syntaxTypeHintsFuel f R xs = []
  | 0, _, _ => by simp [Source.syntaxTypeHintsFuel]
  | _ + 1, [], _ => by simp [Source.syntaxTypeHintsFuel]
  | f + 1, x :: xs, h => by
    have ih := hints_quiet R f xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x List.mem_cons_self with ⟨s, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨n, rfl⟩
    · simp [Source.syntaxTypeHintsFuel, ih, toList?, h1, h2, h3, h4, h5, h6]
    · simp [Source.syntaxTypeHintsFuel, ih, toList?]

theorem opKeyword_quiet (t : IntType) (o : IntBinOp) : Quiet (.atom (.sym (opKeyword t o))) :=
  .inl ⟨_, rfl, by cases t <;> cases o <;> (try rename_i s; cases s) <;> decide⟩

theorem srcToks_quiet (t : IntType) : ∀ (e : OpTree), ∀ x ∈ e.srcToks t, Quiet x
  | .param k, x, hx => by
    simp only [OpTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩
  | .bin o a b, x, hx => by
    simp only [OpTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact srcToks_quiet t a x hx
    · exact srcToks_quiet t b x hx
    · exact opKeyword_quiet t o

theorem hint_func (R : IdCtx) (t : IntType) (e : OpTree) :
    Source.fieldHintAt R (listOf (waxFuncHead t ++ waxBody t e)) =
      ({ funcs := [some "f_0"] }, []) := by
  rw [waxBody_eq_srcToks]
  have hh := header_func t e
  have hq := hints_quiet R ((e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1)
    (e.srcToks t) (srcToks_quiet t e)
  obtain ⟨r, hr⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.srcToks_head t e
  rw [hr] at hh hq ⊢
  simp only [waxFuncHead, List.cons_append] at hh ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh]
  have hi : Source.headed "import" (.atom (.sym "local.get")) = false := rfl
  simp only [Source.signatureHeader, funcHeader, Source.syntaxTypeHints, hi, hq,
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

theorem passCtx_ok (t : IntType) : (passCtx t).Ok := by
  cases t <;> decide

theorem passCtx_locals_ok (t : IntType) :
    (passCtx t ++ { locals := [some "x_0", some "x_1"] }).Ok := by
  cases t <;> decide

theorem typeDecl (I : IdCtx) (t : IntType) :
    DeclT I (waxTypeTree t) [.type (funcRec (treeFT t))] (typeCtx t) [] := by
  obtain ⟨⟨_, p⟩, _, rfl⟩ := Option.map_eq_some_iff.mp (field_type I t)
  exact p

theorem field_type_eq (I : IdCtx) (t : IntType) :
    Source.field? I (waxTypeTree t) =
      some ⟨([.type (funcRec (treeFT t))], typeCtx t, []), typeDecl I t⟩ := by
  obtain ⟨⟨_, p⟩, h, rfl⟩ := Option.map_eq_some_iff.mp (field_type I t)
  exact h

theorem funcDecl (t : IntType) (e : OpTree) :
    DeclT (passCtx t) (listOf (waxFuncHead t ++ waxBody t e)) (funcDecls t e)
      { funcs := [some "f_0"] } [] := by
  obtain ⟨⟨_, p⟩, _, rfl⟩ := Option.map_eq_some_iff.mp
    (field_waxField (passCtx t) [] t e rfl rfl rfl (passCtx_locals_ok t))
  exact p

theorem field_func_eq (t : IntType) (e : OpTree) :
    Source.field? (passCtx t) (listOf (waxFuncHead t ++ waxBody t e)) =
      some ⟨(funcDecls t e, { funcs := [some "f_0"] }, []), funcDecl t e⟩ := by
  obtain ⟨⟨_, p⟩, h, rfl⟩ := Option.map_eq_some_iff.mp
    (field_waxField (passCtx t) [] t e rfl rfl rfl (passCtx_locals_ok t))
  exact h

theorem implicitTypes_nil (xs : List (Option (Wasm.RecType × Nat))) :
    implicitTypes xs [] = [] := rfl

theorem mapCertified_pair {α β : Type} {R : α → β → Prop} (f : (a : α) → Option {b // R a b})
    (a b : α) (va vb : β) (ha : (f a).map Subtype.val = some va)
    (hb : (f b).map Subtype.val = some vb) :
    (Source.mapCertified f [a, b]).map Subtype.val = some [va, vb] := by
  obtain ⟨⟨_, pa⟩, ha', rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨_, pb⟩, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
  simp [Source.mapCertified, ha', hb']

theorem fields_val (I : IdCtx) (t : IntType) (e : OpTree) (hI : I = passCtx t) :
    (Source.mapCertified (Source.field? I) (waxFields t e)).map Subtype.val =
      some (passOuts t e) := by
  subst hI
  exact mapCertified_pair _ _ _ _ _ (by rw [field_type_eq]; rfl) (by rw [field_func_eq]; rfl)

theorem moduleFields_waxTree (t : IntType) (e : OpTree) :
    (Source.moduleFields? (waxTree t e)).map Subtype.val = some (waxFields t e) := by
  simp only [Source.moduleFields?, waxTree, waxFields, toList?_listOf, Option.bind_eq_bind,
    Option.bind_some]
  simp

theorem provisional_eq (t : IntType) (e : OpTree) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (waxFields t e).flatMap Source.rawTypeNames }) (waxFields t e)).flatMap
            Prod.snd)) = passCtx t := by
  simp only [waxFields, List.map_cons, List.map_nil, hint_type, hint_func, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, implicitTypes_nil]
  rfl

theorem refined_eq (t : IntType) (e : OpTree) :
    IdCtx.concat ((passOuts t e).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((passOuts t e).map (·.2.1))).typedefs
        ((passOuts t e).flatMap (·.2.2))) = passCtx t := rfl

theorem ordered_passOuts (t : IntType) (e : OpTree) :
    Source.orderedAfter false ((passOuts t e).flatMap (·.1)) = true := rfl

theorem startCount_passOuts (t : IntType) (e : OpTree) :
    startCount ((passOuts t e).flatMap (·.1)) ≤ 1 :=
  Nat.le_of_ble_eq_true rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext
