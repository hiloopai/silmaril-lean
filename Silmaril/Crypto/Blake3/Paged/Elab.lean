module

public import Silmaril.Crypto.Blake3.Paged.Thms
public meta import Silmaril.Crypto.Blake3.Paged.Defs
public meta import Silmaril.Prelude.Bytes.Elab.Defs
public meta import Lean.Elab.Command

/-! # `blake3_pages_def`: a binary file as zero-padded pages with checked BLAKE3 values

```
blake3_pages_def fx from_file "../../../../tests/crypto/blake3-paged/p5000.bin"
  blake3 "1040a883f6e27eb41a20a0e013719659a5f1c170fd47cdd927c27be8ab1a0bc8"  -- `b3sum` hex
```

This prototype targets the parametric boundary `Silmaril.Crypto.Blake3.Paged`, a logical length
and a list of page literals. It defines no page type. For a file of `L` bytes it adds:

| declaration | meaning | how it is justified |
|---|---|---|
| `fx.len : Nat` | `L` | literal |
| `fx.page_i : Nat` | page `i`: bytes `[4096 i, 4096 i + 4096)`, little-endian, zero past `L` | literal (trusted read, as `include_bytes`) |
| `fx.pages`, `fx.bytes`, `fx.tree` | page list, logical bytes, left-balanced `KBytes` tree | definitions |
| `fx.padded` | `Paged.padded fx.len fx.pages = true` | kernel evaluation |
| `fx.cv_j : O256` | **non-root** chaining value of BLAKE3 chunk `j` | literal |
| `fx.cv_j_eq` | `Paged.leafCV fx.len fx.pages j = fx.cv_j` | kernel evaluation of the proved `chunkOutputNat` |
| `fx.cvs`, `fx.cvs_eq` | the list of `cv_j`, equal to `(List.range n).map (leafCV …)` | congruence of the `cv_j_eq` |
| `fx.root : O256`, `fx.root_eq` | `Paged.rootOfList fx.len fx.pages fx.cvs = fx.root` | kernel evaluation (parents only) |
| `fx.hash_eq` | `hashFold compress32 fx.bytes = digestBytes fx.root.toCV` | `Paged.hashFold_of_cvs` |
| `fx.hash` | `hash? (some ∘ compress32) fx.bytes = some (digestBytes fx.root.toCV)` | `Paged.hash_of_cvs` |

**Indices.** `page_i` counts 4 KiB storage pages, and there are `⌈L / 4096⌉` of them (none for
the empty file). `cv_j` counts BLAKE3 chunks, the chunk counter `j`: there are `max 1 ⌈L / 1024⌉`,
and chunk `j` is sub-chunk `j % 4` of page `j / 4`. Padding bytes past `L` belong to no chunk and
have no CV.

**Root and non-root.** Every `cv_j` is a non-root chaining value. The digest is never one of them,
nor the fold of all of them. With one chunk (`L ≤ 1024`), `fx.root` is the ROOT-flagged chunk
output, and `fx.cv_0` is not an input to it. With more chunks, `fx.root` is the ROOT-flagged
parent of the two left-balanced subtree folds of the `cv_j`.

**Trust.** The page literals are the only data taken from the file without proof: every theorem is
about `fx.bytes`, which the literals define. Every CV and the root are computed at elaboration
time, but they are recorded as literals only next to a theorem that the kernel checks against
the proved functions (`Swar.chunkOutputNat`, `Swar.parentNat`). A wrong literal fails to compile.
`fx.hash_eq` then follows from `Paged.hashFold_of_cvs` without evaluating any chunk again.

**File bytes are never Lean source.** The file is read as bytes into `Nat` literals (`mkNatLit`).
No syntax, string or name is built from its contents. Declaration names come only from the
identifier written in the command.

**Determinism and Lake.** The path is relative to the directory of the current source file, as
for `include_str`, and absolute paths are rejected. Messages contain no host path. Lake does not
track the file (see `Silmaril.Data.IncludeBytes`), so changing it rebuilds nothing, and a cached
`.olean` keeps describing the old bytes. Those bytes are internally consistent, but they are
stale. Two checks close this gap:

* The pin `blake3 "<hex>"` is compared with `digestBytes fx.root.toCV` whenever the module is
  elaborated, and `fx.root` is the value the kernel checks in `fx.root_eq`. Changing the data
  therefore requires editing the source, which Lake tracks. Without a pin the command warns and
  suggests the clause, so builds with `--wfail` require it.
* `tests/crypto/blake3-paged/reference.py pins` (run by `scripts/check-layout.sh`) recomputes
  every pin from the file on disk, with no Lake involved. It catches a changed file even when the
  module comes from the cache.

A missing or unreadable file is an error. There is no fallback and no empty default.

**Size.** The default cap is 1 MiB, and `max_bytes n` raises it. Each chunk adds two
declarations and about 30 ms of kernel time (`cv_j_eq`). The `.olean` is about 2.2 times the
file. A 1 MiB random file elaborated in 35 s and gave a 2.3 MB `.olean` (one run, 18-vCPU
sandbox).
-/

public meta section

namespace Silmaril.Crypto.Blake3.Paged.Elab

open Lean Elab Command Meta
open Silmaril.KBytes.Elab (chunksOf addDefn addThm)

/-- The default size cap, in bytes. -/
def defaultMaxBytes : Nat := 1048576

/-- Lowercase hex of a byte list. -/
def hexOf (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := Nat.toDigits 16 b.toNat
    String.ofList (if d.length < 2 then '0' :: d else d))

/-- `blake3_pages_def x from_file "path" [blake3 "hex"] [max_bytes n]`. -/
syntax (name := blake3PagesDef) "blake3_pages_def " ident &" from_file " str
  (&" blake3 " str)? (&" max_bytes " num)? : command

/-- Read `path`, relative to the directory of the current source file. -/
def readRelative (path : String) : CoreM ByteArray := do
  let p := System.FilePath.mk path
  if path.isEmpty || p.isAbsolute then
    throwError "blake3_pages_def: the path must be relative to the current source file, got {repr path}"
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "blake3_pages_def: cannot locate the current source file"
  let full := dir / p
  match ← (IO.FS.readBinFile full).toBaseIO with
  | .ok b => return b
  | .error e =>
    -- Keep the message independent of the host (no resolved absolute path).
    let why := match e with
      | .noFileOrDirectory .. => "no such file"
      | .permissionDenied .. => "permission denied"
      | e => toString e
    throwError "blake3_pages_def: cannot read {repr path}: {why}. There is no fallback: commit the \
      file or fetch it before building."

/-- The list literal `[x₀, x₁, …] : List ty` (`ty : Type`). -/
def listExpr (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (init := mkApp (mkConst ``List.nil [0]) ty) fun x acc =>
    mkApp3 (mkConst ``List.cons [0]) ty x acc

/-- Build `[a₀, a₁, …] = [b₀, b₁, …]` from proofs of `aᵢ = bᵢ`. -/
def consCongr (ty : Expr) (lvl : Level) (eqs : Array (Expr × Expr × Expr)) : Expr :=
  let nil := mkApp (mkConst ``List.nil [lvl]) ty
  let listTy := mkApp (mkConst ``List [lvl]) ty
  let cons := mkApp (mkConst ``List.cons [lvl]) ty
  let start := (nil, nil, mkApp2 (mkConst ``Eq.refl [lvl.succ]) listTy nil)
  let (_, _, pf) := eqs.foldr (init := start) fun (a, b, h) (as, bs, hs) =>
    -- congr (congrArg cons h) hs : a :: as = b :: bs
    let fa := mkApp cons a
    let fb := mkApp cons b
    let hf := mkApp6 (mkConst ``congrArg [lvl.succ, lvl.succ]) ty (mkForall `_ .default listTy listTy)
      a b cons h
    (mkApp2 cons a as, mkApp2 cons b bs,
      mkApp8 (mkConst ``congr [lvl.succ, lvl.succ]) listTy listTy fa fb as bs hf hs)
  pf

@[command_elab blake3PagesDef] def elabBlake3PagesDef : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let path := stx[3].isStrLit?.getD ""
  let pin? := if stx[4].isNone then none else stx[4][1].isStrLit?
  let maxBytes := if stx[5].isNone then defaultMaxBytes else stx[5][1].isNatLit?.getD 0
  let b ← liftCoreM <| readRelative path
  let len := b.size
  if len > maxBytes then
    throwError "blake3_pages_def: {repr path} has {len} bytes, above the cap of {maxBytes} \
      (add `max_bytes {len}` to raise it)"
  -- Pages, chaining values and root, computed by the same (compiled) definitions the kernel checks.
  let pageLits := chunksOf b 4096
  let pages := pageLits.toList
  let n := chunkCount 1024 len
  let cvs : Array O256 := (Array.range n).map (leafCV len pages)
  let root := rootOfList len pages cvs.toList
  let digest := hexOf (digestBytes root.toCV)
  match pin? with
  | some pin =>
    unless pin.toLower == digest do
      throwError "blake3_pages_def: {repr path} hashes to {digest}, not the pinned {pin}"
  | none =>
    logWarning m!"blake3_pages_def: {repr path} is not pinned; add `blake3 \"{digest}\"` so that \
      a changed file fails the build"
  -- Fail before adding anything if a name is taken.
  let names := #[`len, `pages, `bytes, `tree, `padded, `cvs, `cvs_eq, `root, `root_eq, `hash_eq,
    `hash] ++ (Array.range pageLits.size).map (fun i => Name.mkSimple s!"page_{i}")
    ++ (Array.range n).flatMap fun j => #[Name.mkSimple s!"cv_{j}", Name.mkSimple s!"cv_{j}_eq"]
  for x in names do
    if (← getEnv).contains (base ++ x) then
      throwError "blake3_pages_def: {base ++ x} is already declared"
  let c (x : Name) := mkConst (base ++ x)
  let natT := mkConst ``Nat
  let o256 := mkConst ``O256
  let listNat := mkApp (mkConst ``List [0]) natT
  let o256Lit (v : O256) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 256) (mkNatLit v.toNat)
  let eq (ty a b : Expr) := mkApp3 (mkConst ``Eq [1]) ty a b
  let refl (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty a
  liftCoreM <| withExporting do
    addDefn (base ++ `len) natT (mkNatLit len) false
    for i in [0:pageLits.size] do
      addDefn (base ++ Name.mkSimple s!"page_{i}") natT (mkNatLit pageLits[i]!) false
    addDefn (base ++ `pages) listNat
      (listExpr natT ((Array.range pageLits.size).map fun i => c (Name.mkSimple s!"page_{i}")))
      false
    addDefn (base ++ `bytes) (mkApp (mkConst ``List [0]) (mkConst ``UInt8))
      (mkApp2 (mkConst ``Paged.bytes) (c `len) (c `pages)) false
    addDefn (base ++ `tree) (mkConst ``KBytes) (mkApp2 (mkConst ``Paged.tree) (c `len) (c `pages)) false
    addThm (base ++ `padded)
      (eq (mkConst ``Bool) (mkApp2 (mkConst ``Paged.padded) (c `len) (c `pages)) (mkConst ``Bool.true))
      (refl (mkConst ``Bool) (mkConst ``Bool.true))
    let mut links : Array (Expr × Expr × Expr) := #[]
    for j in [0:n] do
      let cv := base ++ Name.mkSimple s!"cv_{j}"
      addDefn cv o256 (o256Lit cvs[j]!) false
      let lhs := mkApp3 (mkConst ``Paged.leafCV) (c `len) (c `pages) (mkNatLit j)
      let pf := base ++ Name.mkSimple s!"cv_{j}_eq"
      addThm pf (eq o256 lhs (mkConst cv)) (refl o256 (mkConst cv))
      links := links.push (lhs, mkConst cv, mkConst pf)
    let listO := mkApp (mkConst ``List [0]) o256
    addDefn (base ++ `cvs) listO (listExpr o256 (links.map (·.2.1))) false
    let mapped := mkApp4 (mkConst ``List.map [0, 0]) natT o256
      (mkApp2 (mkConst ``Paged.leafCV) (c `len) (c `pages))
      (mkApp (mkConst ``List.range) (mkApp2 (mkConst ``chunkCount) (mkNatLit 1024) (c `len)))
    addThm (base ++ `cvs_eq) (eq listO mapped (c `cvs)) (consCongr o256 0 links)
    addDefn (base ++ `root) o256 (o256Lit root) false
    addThm (base ++ `root_eq)
      (eq o256 (mkApp3 (mkConst ``Paged.rootOfList) (c `len) (c `pages) (c `cvs)) (c `root))
      (refl o256 (c `root))
  -- The remaining statements mention instances (`Function.comp`, `Decidable`): elaborate the
  -- types only. Proofs are built directly and checked by the kernel, never by `isDefEq`.
  let id (x : Name) : Ident := mkCIdent (base ++ x)
  liftTermElabM do
    let stmt (ty : Term) : Term.TermElabM Expr := do
      let ty ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars ty
    let args := #[c `len, c `pages, c `cvs, c `root, c `padded]
    addThm (base ++ `hash_eq)
      (← stmt (← `(hashFold compress32 $(id `bytes) = digestBytes (O256.toCV $(id `root)))))
      (mkAppN (mkConst ``Paged.hashFold_of_cvs) (args ++ #[c `cvs_eq, c `root_eq]))
    let valid ← mkDecideProof (mkApp (mkConst ``validSize) (c `len))
    addThm (base ++ `hash)
      (← stmt (← `(hash? (some ∘ compress32) $(id `bytes) = some (digestBytes (O256.toCV $(id `root))))))
      (mkAppN (mkConst ``Paged.hash_of_cvs) (args ++ #[valid, c `cvs_eq, c `root_eq]))

end Silmaril.Crypto.Blake3.Paged.Elab
