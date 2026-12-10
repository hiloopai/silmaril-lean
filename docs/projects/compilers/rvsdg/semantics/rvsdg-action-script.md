# State-threaded action scripts lowered to RVSDG

This slice lowers finite straight-line scripts of typed imports into the
repository's numbered `RVSDG.Graph`, executes those numbered graphs through a
monadic shape evaluator, and proves exact agreement between lowered graph
execution and direct script interpretation, including fault short-circuiting in
`Except`.

- [RVSDG definitions](../../../../../Silmaril/SSA/RVSDG/Defs.lean)
- [ActionScript definitions](../../../../../Silmaril/SSA/RVSDG/ActionScript/Defs.lean)
- [ActionScript theorems](../../../../../Silmaril/SSA/RVSDG/ActionScript/Thms.lean)
- [Agreement proof](../../../../../Silmaril/Proofs/SSA/RVSDG/ActionScript/Agreement.lean)
- [Rust checked-byte fixture](../../../../../Silmaril/Languages/Rust/ActionScript/Defs.lean)
- [Regression tests](../../../../../tests/ssa/RVSDGActionScript.lean)

## Script-to-numbered-RVSDG lowering

Every script boundary fixes one state sort `state : S` at port 0 followed by an
ordered word of value ports:

```lean
def ports (state : S) (word : List V) : Ports (PortType V S) :=
  .state state :: word.map .value
```

A finite straight-line script `Script Op state A B` over a dialect
`Op : Dialect.{u, v} V S` is built from two constructors:

- `.done : Script Op state A A`, the empty script.
- `.call (op : Op (ports state A) (ports state B)) (rest : Script Op state B C) : Script Op state A C`,
  one typed import followed by its continuation.

`Script.vertexSigs` records the output port signature `ports state next` of each
call in script order (`[]` for `.done`). Lowering builds a single acyclic
`RVSDG.Graph Op (ports state A) [] script.vertexSigs (ports state B)` with one
simple vertex per call:

- `Script.lowerFrom` threads the current frontier `wires : Wires args past (ports state A)`.
  - On `.done`, it emits an empty region `.region (fun i => i.elim0) (fun i => i.elim0) wires`
    that returns the current frontier directly.
  - On `.call op rest`, it builds one simple vertex `Lowering.callNode op wires`
    (`Shape.simple op`, zero child regions), lowers `rest` against
    `Lowering.latestWires` (which wires every port of the newly added vertex via
    `Lowering.lastIndex`, `Lowering.lastPort`, and `NestedTheta.identityPorts`),
    and prepends the vertex with `Graph.prepend`.
- `Script.lower` starts `Script.lowerFrom` at `past := []` with
  `Lowering.entryWires (ports state A)`, wiring each entry port `p` to `.arg p`.

In the resulting numbered graph, vertex `0` reads `[.arg 0, .arg 1, ...]`,
vertex `k + 1` reads `[.output k 0, .output k 1, ...]`, and the region's
`results` read the final vertex's outputs (or the entry arguments when the
script is `.done`).

## Monadic graph evaluation and proved agreement

`Silmaril.SSA.RVSDG.Defs` generalizes table evaluation to an arbitrary monad
`M : Type (max u w) → Type x` with `[Monad M]`:

- `ShapeEvaluator Op F M` interprets a node `Shape` given evaluators for its
  child regions and its typed operand tuple.
- `evalTableWith` fires vertices in table order (`0, 1, ...`), binding each
  vertex's monadic result (`let result ← eval ...`) before evaluating the
  remaining suffix.
- `Graph.evalWith` evaluates a numbered `Graph` with `evalTableWith`, entering
  child regions with an empty local store.
- The existing total evaluators `evalTable` and `Graph.eval` specialize
  `evalTableWith` and `Graph.evalWith` to `M := Id` with `fun shape => shape.eval m`,
  keeping existing total RVSDG proofs definitionally unchanged.

In `Silmaril.SSA.RVSDG.ActionScript`, an opcode interpreter has type
`Step Op value snapshot M`:

```lean
abbrev Step (Op : Dialect.{u, v} V S) (value : V → Type w) (snapshot : S → Type w)
    (M : Type (max u w) → Type x) :=
  ∀ {ins outs}, Op ins outs →
    Tuple (PortType.Val value snapshot) ins → M (Tuple (PortType.Val value snapshot) outs)
```

`evalShape step` lifts `step` to a `ShapeEvaluator` (executing `.simple op` via
`step op` and dispatching `.gamma` to `children tag.down payload`), and
`runGraph step graph input` runs `graph.evalWith (evalShape step) (past := []) input PUnit.unit`.

Two public theorems in `Silmaril.SSA.RVSDG.ActionScript.Thms` establish exact
agreement:

1. **`run_lower`**: for every `[Monad M]`, every `step : Step Op value snapshot M`,
   every finite `script : Script Op state A B`, and every boundary tuple
   `input : Tuple Val (ports state A)`:
   ```lean
   runGraph step script.lower input = script.interpret step input
   ```
   `Silmaril.Proofs.SSA.RVSDG.ActionScript.Agreement` proves this by induction
   on `script` generalizing `past` (`eval_lowerFrom`), combining `eval_prepend`
   with wire-readback lemmas `read_latest` and `read_entry`.
2. **`run_lower_call_error`** (fault short-circuit): for `M := Except Fault`, if
   `step op input = .error fault`, then for every well-typed continuation
   `rest : Script Op state B C`:
   ```lean
   runGraph step (Script.call op rest).lower input = .error fault
   ```
   Because `evalTableWith` sequences vertices through `Monad.bind`, a fault
   exits immediately and never evaluates any vertex in `rest`.

Both theorems depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Example execution

`Silmaril.Languages.Rust.ActionScript.Defs` provides a standalone checked-byte
fixture with two imports, `Import.addOne` and `Import.double`, over
`ByteState := ports (V := Unit) () [()]`. Its state port carries a `Nat`
success counter, its value port carries a `UInt8`, and its monad is
`Except Overflow` where `Overflow` records `{ importName, operand }`. Each call
computes `byte.toNat + 1` or `byte.toNat * 2`; results `< 256` succeed and
increment the counter, while results `≥ 256` return `.error ⟨name, byte⟩`.

`tests/ssa/RVSDGActionScript.lean` checks:

- **Exact wiring**: on `addThenDouble` (`addOne; double`), vertex 0 reads
  `[.arg 0, .arg 1]`, vertex 1 reads `[.output 0 0, .output 0 1]`, and the
  region's `results` read `[.output 1 0, .output 1 1]`.
- **Order sensitivity**: starting at `(count := 5, byte := 3)`,
  - `.done` returns `(5, 3)`,
  - `addThenDouble` returns `(7, 8)`,
  - `doubleThenAdd` returns `(7, 7)`.
- **Fault short-circuit with an external attempt trace**: using
  `Traced := ExceptT Overflow (StateM (List Import))` so attempted imports are
  recorded outside `Except`, running `withTail` (`addOne; double; addOne`) from
  `count := 5`:
  - at `byte := 3` returns `.inr (8, 9)` with attempt trace `[.addOne, .double, .addOne]`,
  - at `byte := 127` returns `.inl ⟨.double, 128⟩` with attempt trace `[.addOne, .double]`
    — the trailing `addOne` is never attempted.
- **Theorem applications**: the test instantiates `run_lower` on `traceStep`
  for every `Program` and operand tuple, and instantiates `run_lower_call_error`
  to show `run (.call (.call .double) rest) count 128 = .error ⟨.double, 128⟩`
  for every continuation `rest` and `count`.

## Assumptions and nonclaims

- **Straight-line acyclic scripts only**: `Script` lowers to simple vertices in
  one acyclic `RVSDG.Graph` region. Branching (`γ`), loops (`θ`),
  interprocedural calls (`φ`), arbitrary fan-out/permutations, and side reads
  from earlier vertices are not part of this slice.
- **Single explicit state port at position 0**: every boundary has shape
  `.state state :: word.map .value` with one fixed state sort `state : S`, and
  each vertex consumes the entire preceding result tuple.
- **No fuel or divergence model**: `runGraph` requires no step bound because
  every lowered region is finite and acyclic; nontermination is outside scope.
- **Monad-agnostic equality**: `run_lower` does not require `LawfulMonad M`; it
  proves that `runGraph` and `Script.interpret` perform the exact same
  right-associated `>>=` sequence in script order. Short-circuiting comes from
  the chosen monad (`Except` / `ExceptT`), stated directly for `Except` by
  `run_lower_call_error`.
- **Fixture boundary vs. external Rust semantics**: the checked-byte fixture
  uses the mathematical domains of Rust's `u8::checked_add` by 1 and
  `u8::checked_mul` by 2, plus a host-defined `Overflow` fault and success
  counter. This slice does **not** prove agreement with `rustc`, MIR, Miri, or
  an external Rust specification; relating Rust source or a paper semantics to
  those typed imports requires a separate agreement proof at the import
  boundary.

## Building typed-import and paper adapters on this API

`ActionScript` is parametric over the value and state sort alphabets `V, S`,
dialect `Op : Dialect.{u, v} V S`, carriers `value` and `snapshot`, state sort
`state`, and monad `M`. Downstream adapters reuse the lowering and agreement
theorems without modifying `ActionScript`:

1. **Typed import signatures** (such as `Institution.Imports.Signature.Opcode`
   from a typed import institution):
   - Use the signature's `Opcode` directly as `Op : Dialect V S`.
   - Build scripts `Script Op state A B` from imports whose declared input and
     output port profiles match `ports state A` and `ports state B`.
   - Implement a name-indexed monadic table adapter of type
     `ActionScript.Step Op value snapshot M` that dispatches on the import name,
     transports operand/result tuples along each import's declared profile, and
     returns in the adapter's chosen monad `M` (`Id`, `Except Fault`,
     `ExceptT Fault (StateM Trace)`, etc.).
   - Apply `ActionScript.run_lower` (and `ActionScript.run_lower_call_error`
     when `M := Except Fault`) to transfer script-level results directly to
     `runGraph` on `script.lower`.
2. **Paper and operational-semantics adapters**:
   - Relate a single source/paper step to `step op input` on the
     `Tuple (PortType.Val value snapshot) (ports state _)` boundary, including
     fault cases in `M`.
   - Lift single-step agreement over `Script.interpret` by structural induction
     on `Script`.
   - Compose with `ActionScript.run_lower` to obtain end-to-end agreement
     between the source/paper semantics and numbered `RVSDG.Graph` execution
     without re-proving graph wiring or table traversal.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RVSDG.ActionScript.Thms +Silmaril.Languages.Rust.ActionScript.Defs
make check-integrations-ssa CHECK_TARGETS='+Silmaril.SSA.RVSDG.ActionScript.Thms +Silmaril.Languages.Rust.ActionScript.Defs'
scripts/check-layout.sh
lake env leanchecker Silmaril.SSA.RVSDG.ActionScript.Thms
lake env leanchecker Silmaril.Proofs.SSA.RVSDG.ActionScript.Agreement
```

## Sources

- Nico Reissmann, Jan Christian Meyer, Helge Bahmann and Magnus Själander,
  *RVSDG: An Intermediate Representation for Optimizing Compilers* (2020),
  arXiv:1912.05036v2, §§4.1.1 and 4.3. PDF SHA-256
  `861fb183f8b642327f3231a823bc0d2df7ebff17b39cd10ab7a2cc3a2be4f6a3`.
  [Versioned PDF](https://arxiv.org/pdf/1912.05036v2)
- Rust standard library documentation:
  [u8::checked_add](https://doc.rust-lang.org/std/primitive.u8.html#method.checked_add) ·
  [u8::checked_mul](https://doc.rust-lang.org/std/primitive.u8.html#method.checked_mul)
