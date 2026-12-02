module

public import Silmaril.Crypto.Blake3.Page.Include.Thms
public import Silmaril.Crypto.Blake3.Page.ChunkPage.Defs
public meta import Silmaril.Crypto.Blake3.Page.Include.Defs
public meta import Silmaril.Crypto.Blake3.Page.ChunkPage.Defs
public meta import Silmaril.Prelude.Bytes.Elab.Defs
public meta import Lean.Elab.Command

/-! # `blake3_pages_def`: a binary file as `PagedBytes ChunkPage` with checked BLAKE3 values

```
blake3_pages_def fx from_file "../../../../../tests/crypto/blake3-paged/p5000.bin"
  blake3 "1040a883f6e27eb41a20a0e013719659a5f1c170fd47cdd927c27be8ab1a0bc8"  -- `b3sum` hex
```

The file becomes a value of the shared storage type `PagedBytes ChunkPage`
(`Silmaril.Prelude.Paged`, with 4 KiB `ChunkPage`s from `Silmaril.Prelude.Sector.ChunkPage`). Its
digest is proved through the hash lemmas of `Silmaril.Crypto.Blake3.Page`. For a file of `L` bytes
the command adds:

| declaration | meaning | how it is justified |
|---|---|---|
| `fx.len : Nat` | `L` | literal |
| `fx.page_i : ChunkPage` | storage page `i`: bytes `[4096 i, 4096 i + 4096)`, zero past `L` | eight `Sector` literals (trusted read, as `include_bytes`), each with a kernel-checked bound |
| `fx.pages : PageTree ChunkPage (pageCount 4096 fx.len)` | the left-balanced page tree, written out | definition |
| `fx.padded` | `chunksPadded fx.len (chunksOfPages fx.pages.toList) = true` | kernel evaluation (number comparisons) |
| `fx.paged : PagedBytes ChunkPage` | `PagedBytes.ofChunkPages fx.len fx.pages fx.padded` | definition; its `zero_suffix` is proved from `fx.padded` |
| `fx.cv_j : O256` | **non-root** chaining value of BLAKE3 chunk `j` | literal |
| `fx.cv_j_eq` | `PageChunk.cvSwar ⟨j, fx.page_(j/4).c(j%4), len⟩ = fx.cv_j` | kernel evaluation of the proved `PageChunk.cvSwar` (two-sector path for full chunks) |
| `fx.cvs`, `fx.cvs_eq` | `fx.paged.blake3Input.chunkCVs = fx.cvs` | congruence of the `cv_j_eq` |
| `fx.root : O256`, `fx.root_eq` | `fx.paged.blake3Input.rootOfCVs fx.cvs = fx.root` | kernel evaluation (parents only) |
| `fx.hash_eq` | `hashFold compress32 fx.paged.toBytes = digestBytes fx.root.toCV` | `PagedBytes.hashFold_of_cvs` |
| `fx.hash` | `hash? (some ∘ compress32) fx.paged.toBytes = some (digestBytes fx.root.toCV)` | `PagedBytes.hash_of_cvs` |

**Logical length and padding.** `fx.paged.size` is `L`, and `fx.paged.toBytes` is exactly the
file (`PagedBytes.length_toBytes`). The bytes past `L` are zero (`fx.paged.zero_suffix`). They are
padding, not message bytes, and they are never hashed.

**Indices.** `page_i` counts 4 KiB storage pages. There are `⌈L / 4096⌉`, none for the empty file,
as in `PagedBytes`. `cv_j` is indexed by the BLAKE3 chunk counter `j`: chunk `j` is field
`c(j % 4)` of page `j / 4`, cut at `L`. There are `max 1 ⌈L / 1024⌉` chunks. The empty file has one
empty chunk (`Blake3Page.zero`, length 0). A padding-only chunk at the end of the last page has no
CV.

**Root and non-root.** Every `cv_j` is a non-root chaining value. With one chunk (`L ≤ 1024`),
`fx.root` is the ROOT-flagged chunk output, and `fx.cv_0` is not an input to it. With more chunks,
`fx.root` is the ROOT-flagged parent of the two left-balanced subtree folds of the `cv_j`.

**Trust.** The sector literals are the only data taken from the file without proof. Every theorem
is about `fx.paged`, which they define. The CV and root literals are computed at elaboration time,
but each is recorded only next to a theorem the kernel checks against the proved functions. The
root check folds `fx.cvs` and recomputes no chunk.

**File bytes are never Lean source.** The file is read as bytes into `Nat` literals (`mkNatLit`).
No syntax, string or name is built from its contents. Declaration names come only from the
identifier written in the command.

**Paths and Lake.** The path is a string literal relative to the directory of the current source
file, as for `include_str`. Absolute paths are rejected, and no environment variable or search
path is consulted. Messages contain no host path. Lake does not track the file (see
`Silmaril.Data.IncludeBytes`), so changing it rebuilds nothing, and a cached `.olean` keeps
describing the old bytes. Two checks close this gap:

* The pin `blake3 "<hex>"` is compared with `digestBytes fx.root.toCV` whenever the module is
  elaborated, and `fx.root` is kernel-checked. Changing the data therefore requires editing the
  source, which Lake tracks. Without a pin the command warns, so builds with `--wfail` require it.
* `tests/crypto/blake3-paged/reference.py pins` (run by `scripts/check-layout.sh`) recomputes
  every pin from the file on disk, independently of Lake and of the Lean code.

A missing or unreadable file is an error. There is no fallback and no empty default.

**Size.** The default cap is 1 MiB, and `max_bytes n` raises it.
-/

public meta section

namespace Silmaril.Crypto.Blake3.Page.Include.Elab

open Lean Elab Command Meta
open Silmaril.KBytes.Elab (encodeRange addDefn addThm)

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
  -- Sectors are cut straight from the file (no page-sized number is built and split again).
  let pageCt := (len + 4095) / 4096
  let sector (i s : Nat) : Nat := encodeRange b (4096 * i + 512 * s) (min len (4096 * i + 512 * s + 512))
  let n := chunkCount 1024 len
  -- Chaining values and root, computed by the same (compiled) definitions the kernel checks.
  let chunkVal (j : Nat) : Blake3Page :=
    ⟨Sector.ofNatWrap (sector (j / 4) (2 * (j % 4))), Sector.ofNatWrap (sector (j / 4) (2 * (j % 4) + 1))⟩
  let input : PagedInput := ⟨0, (List.range (pageCount 1024 len)).map chunkVal, len⟩
  let cvs := input.chunkCVs.toArray
  let root := input.rootOfCVs cvs.toList
  unless cvs.size == n do throwError "blake3_pages_def: internal error: {cvs.size} CVs for {n} chunks"
  let digest := hexOf (digestBytes root.toCV)
  match pin? with
  | some pin =>
    unless pin.toLower == digest do
      throwError "blake3_pages_def: {repr path} hashes to {digest}, not the pinned {pin}"
  | none =>
    logWarning m!"blake3_pages_def: {repr path} is not pinned; add `blake3 \"{digest}\"` so that \
      a changed file fails the build"
  -- Fail before adding anything if a name is taken.
  let pageName (i : Nat) : Name := Name.mkSimple s!"page_{i}"
  let names := #[`len, `pages, `padded, `paged, `cvs, `cvs_eq, `root, `root_eq, `hash_eq, `hash]
    ++ (Array.range pageCt).map pageName
    ++ (Array.range n).flatMap fun j => #[Name.mkSimple s!"cv_{j}", Name.mkSimple s!"cv_{j}_eq"]
  for x in names do
    if (← getEnv).contains (base ++ x) then
      throwError "blake3_pages_def: {base ++ x} is already declared"
  let c (x : Name) := mkConst (base ++ x)
  let natT := mkConst ``Nat
  let o256 := mkConst ``O256
  let pageT := mkConst ``ChunkPage
  let o256Lit (v : O256) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 256) (mkNatLit v.toNat)
  let eq (ty a b : Expr) := mkApp3 (mkConst ``Eq [1]) ty a b
  let refl (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty a
  -- `a ≤ b` for literals, checked by the kernel with one `Nat.ble`.
  let leProof (a b : Expr) := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let pow4096 := mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit 4096)
  let sectorE (v : Nat) : Expr :=
    let lit := mkNatLit v
    mkApp2 (mkConst ``Sector.mk) lit (leProof (mkApp (mkConst ``Nat.succ) lit) pow4096)
  let chunkE (i k : Nat) : Expr :=
    mkApp2 (mkConst ``Blake3Page.mk) (sectorE (sector i (2 * k))) (sectorE (sector i (2 * k + 1)))
  -- The left-balanced page tree over pages `[i, i + k)`, written out as in `LBTree.ofFn`.
  let rec treeE (fuel i k : Nat) : Expr :=
    match fuel with
    | 0 => mkApp2 (mkConst ``LBTree.leaf [0]) pageT (c (pageName i))
    | fuel + 1 =>
      if k ≤ 1 then mkApp2 (mkConst ``LBTree.leaf [0]) pageT (c (pageName i))
      else
        let p := BinTree.leftLeaves k
        mkApp5 (mkConst ``LBTree.node [0]) pageT (mkNatLit k) (leProof (mkNatLit 2) (mkNatLit k))
          (treeE fuel i p) (treeE fuel (i + p) (k - p))
  let chunkFields := #[``ChunkPage.c0, ``ChunkPage.c1, ``ChunkPage.c2, ``ChunkPage.c3]
  liftCoreM <| withExporting do
    addDefn (base ++ `len) natT (mkNatLit len) false
    for i in [0:pageCt] do
      addDefn (base ++ pageName i) pageT
        (mkAppN (mkConst ``ChunkPage.mk) ((Array.range 4).map (chunkE i))) false
    let treeTy := mkApp2 (mkConst ``PageTree [0]) pageT (mkApp2 (mkConst ``pageCount) (mkNatLit 4096) (c `len))
    let tree := if pageCt == 0 then mkApp (mkConst ``PageTree.empty [0]) pageT
      else mkApp3 (mkConst ``PageTree.tree [0]) pageT (mkNatLit pageCt) (treeE 64 0 pageCt)
    addDefn (base ++ `pages) treeTy tree false
  let id (x : Name) : Ident := mkCIdent (base ++ x)
  -- Statements that mention instances are elaborated (types only, or first-order proof terms whose
  -- types match syntactically). Every evaluation is left to the kernel, never to `isDefEq`.
  liftTermElabM do
    let stmt (ty : Term) : Term.TermElabM Expr := do
      let ty ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars ty
    let term (e : Term) (ty : Expr) : Term.TermElabM Expr := do
      let e ← Term.elabTermEnsuringType e ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    addThm (base ++ `padded)
      (← stmt (← `(chunksPadded $(id `len) (chunksOfPages (PageTree.toList $(id `pages))) = true)))
      (refl (mkConst ``Bool) (mkConst ``Bool.true))
    let pagedT ← stmt (← `(PagedBytes ChunkPage))
    withExporting <| addDefn (base ++ `paged) pagedT
      (← term (← `(PagedBytes.ofChunkPages $(id `len) $(id `pages) $(id `padded))) pagedT) false
    let mut links : Array (Expr × Expr × Expr) := #[]
    for j in [0:n] do
      let cv := base ++ Name.mkSimple s!"cv_{j}"
      withExporting <| addDefn cv o256 (o256Lit cvs[j]!) false
      let chunk := if pageCt == 0 then mkConst ``Blake3Page.zero
        else mkApp (mkConst chunkFields[j % 4]!) (c (pageName (j / 4)))
      let lhs := mkApp (mkConst ``PageChunk.cvSwar)
        (mkApp3 (mkConst ``PageChunk.mk) (mkNatLit j) chunk (mkNatLit (min 1024 (len - 1024 * j))))
      let pf := base ++ Name.mkSimple s!"cv_{j}_eq"
      withExporting <| addThm pf (eq o256 lhs (mkConst cv)) (refl o256 (mkConst cv))
      links := links.push (lhs, mkConst cv, mkConst pf)
    let listO := mkApp (mkConst ``List [0]) o256
    withExporting <| addDefn (base ++ `cvs) listO (listExpr o256 (links.map (·.2.1))) false
    withExporting <| addThm (base ++ `cvs_eq)
      (← stmt (← `(PagedInput.chunkCVs (PagedBytes.blake3Input $(id `paged)) = $(id `cvs))))
      (consCongr o256 0 links)
    withExporting <| addDefn (base ++ `root) o256 (o256Lit root) false
    withExporting <| addThm (base ++ `root_eq)
      (← stmt (← `(PagedInput.rootOfCVs (PagedBytes.blake3Input $(id `paged)) $(id `cvs) = $(id `root))))
      (refl o256 (c `root))
    let ty ← stmt (← `(hashFold compress32 (PagedBytes.toBytes $(id `paged)) = digestBytes (O256.toCV $(id `root))))
    withExporting <| addThm (base ++ `hash_eq) ty
      (← term (← `(PagedBytes.hashFold_of_cvs $(id `paged) $(id `cvs_eq) $(id `root_eq))) ty)
    let valid ← mkDecideProof (← stmt (← `(validSize (PagedBytes.size $(id `paged)))))
    let ty ← stmt (← `(hash? (some ∘ compress32) (PagedBytes.toBytes $(id `paged)) =
      some (digestBytes (O256.toCV $(id `root)))))
    withExporting <| addThm (base ++ `hash) ty
      (← term (← `(PagedBytes.hash_of_cvs $(id `paged) $(← Term.exprToSyntax valid) $(id `cvs_eq)
        $(id `root_eq))) ty)

end Silmaril.Crypto.Blake3.Page.Include.Elab
