module

public import Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsThms
import Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeModuleGlobals

@[expose] public section

/-! # The module envelope with a global section

`encodeModule?` on a module that has only types, functions, globals, exports and code, and
no imports, tables, memories, tags, element segments, data or start function. The caller
gives the type, function, export and code sections as encoder equations. The global
section comes from #8913, for globals with a numeric type and a constant initializer
(`i32/i64/f32/f64.const` or `global.get`).

* The bytes are `header ++ s1 ++ s3 ++ s6 ++ s7 ++ s10`, in the production section order
  (`encodeModuleWith?`). The empty sections and the omitted start and data-count sections
  contribute nothing.
* The global section `s6` is empty when there are no globals. It is at most
  `11 + 14 · |globals|` bytes, under the frame guard `5 + 14 · |globals| < 2 ^ 32`.
* The data-count `if` needs the code to mention no data index (`hdi`).

The initializer premise is a **shape** condition: a constant form and a numeric type. It is
not validation. In particular, a `global.get` initializer is not checked to name an
imported or earlier global, or to have a matching type. Encoder layer only. -/

namespace Silmaril.Wasm.Binaryen.Exe

open Silmaril.Wasm

/-- **The module envelope with a global section.** -/
theorem encodeModule?_eq_of_globals {m : Module} {v1 v3 v7 v10 s1 s3 s7 s10 : List UInt8}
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
      (m.globals = [] → s6 = []) ∧ s6.length ≤ 11 + 14 * m.globals.length :=
  Proofs.Wasm.Binaryen.Exe.EncodeModuleGlobals.eq_of_globals hempty hdi h1 g1 h3 g3 h7 g7 h10 g10
    hg hgframe

end Silmaril.Wasm.Binaryen.Exe
