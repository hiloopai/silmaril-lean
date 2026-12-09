module

public import Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsThms

@[expose] public section

/-! # Proofs: the module envelope with a global section -/

namespace Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeModuleGlobals

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl

theorem encVec_nil {α : Type} (f : α → Except String (List UInt8)) :
    encVec f [] = .ok [0] := by
  simp [encVec, encList, encU32, encU, bind, Except.bind, pure, Except.pure]

theorem encSection_zero (n : UInt8) (body : List UInt8) : encSection n 0 body = .ok [] := by
  unfold encSection; simp; rfl

theorem encU32_zero : encU32 0 = .ok [0] := by
  simp [encU32, encU, pure, Except.pure]

/-- The global section of `m`, empty or framed, with the bounds of #8913. -/
theorem globals_section (gs : List Global) (hframe : 5 + 14 * gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ v6 s6, encVec encGlobal gs = .ok v6 ∧ encSection 6 gs.length v6 = .ok s6 ∧
      (gs = [] → s6 = []) ∧ s6.length ≤ 11 + 14 * gs.length := by
  by_cases hne : gs = []
  · subst hne
    exact ⟨[0], [], encGlobalSection_nil.1, encGlobalSection_nil.2, fun _ => rfl, by simp⟩
  · obtain ⟨vec, hv, -, hs, hl⟩ := encGlobalSection_ok gs hne hframe hc
    exact ⟨vec, _, hv, hs, fun h => absurd h hne, hl⟩

theorem eq_of_globals {m : Module} {v1 v3 v7 v10 s1 s3 s7 s10 : List UInt8}
    (hempty : m.imports = [] ∧ m.tables = [] ∧ m.memories = [] ∧ m.tags = [] ∧
      m.elems = [] ∧ m.data = [] ∧ m.start = none)
    (hdi : (Binary.Core.codesDataIdxs (m.funcs.map fun f => (f.locals, f.body))).isEmpty = true)
    (h1 : encVec encRecType m.types = .ok v1) (g1 : encSection 1 m.types.length v1 = .ok s1)
    (h3 : encVec (fun f => pure (encIdx f.type)) m.funcs = .ok v3)
    (g3 : encSection 3 m.funcs.length v3 = .ok s3)
    (h7 : encVec encExport m.exports = .ok v7) (g7 : encSection 7 m.exports.length v7 = .ok s7)
    (h10 : encVec encCode m.funcs = .ok v10) (g10 : encSection 10 m.funcs.length v10 = .ok s10)
    (hg : ∀ g ∈ m.globals, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x])))
    (hgframe : 5 + 14 * m.globals.length < 2 ^ 32) :
    ∃ s6, encodeModule? m = .ok (header ++ s1 ++ s3 ++ s6 ++ s7 ++ s10) ∧
      (m.globals = [] → s6 = []) ∧ s6.length ≤ 11 + 14 * m.globals.length := by
  obtain ⟨hi, ht, hm, htg, he, hd, hs⟩ := hempty
  obtain ⟨v6, s6, h6, g6, hnil, hlen⟩ := globals_section m.globals hgframe hg
  refine ⟨s6, ?_, hnil, hlen⟩
  have hc : ((true && !m.data.isEmpty) ||
      (Binary.Core.codesDataIdxs (m.funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
    rw [hdi]; simp
  unfold encodeModule? encodeModuleWith?
  simp only [hc, ↓reduceIte]
  simp only [h1, h3, h6, h7, h10, ok_bind]
  simp only [hi, ht, hm, htg, he, hd, hs, encVec_nil, encU32_zero, ok_bind, List.length_nil,
    encSection_zero, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    Bool.not_true, Bool.and_false, g1, g3, g6, g7, g10, pure_ok, List.append_nil]

end Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeModuleGlobals
