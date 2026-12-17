module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Tables
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Intern
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Inverse
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Family
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Pipeline

public section

/-! # Structural agreement up to implicit function type allocation

`intern` computes the production interner from an empty type space for any sequence of
signatures. `schedules` allows repetitions and different orders. The induced permutation
preserves allocated definitions, instantiated values and block types. It is invertible
on every Core module with that type section, including nested instruction operands.
`Explicit.correspondence` extends the comparison to a shared, distinct prefix of
closed singleton function definitions eligible for signature reuse.

`agreement` discharges the bridge comparison for interleaved tags and functions.
`compileWat` connects this to the production paths, conditional on the resolver
having the indicated section shape, the rendering, its lexical tree, individual field
elaboration and body translation. The source regressions discharge these conditions.

The comparison makes no assertion about validation or execution of different modules.
In particular a module instance contains the type list in allocation order. The equality
of projected modules required by `PlainReadback.observations` need not hold here.
-/

namespace Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

open Silmaril Wasm.Text.Core Execution.Core

variable {a b : List Wasm.FuncType}

/-- The production interner collects each signature once in first-use order. -/
theorem intern (xs : List Wasm.FuncType) :
    let a := implicitTypes [] xs
    (xs.mapM (fun f => Resolve.internFuncType (Bridge.toTargetFunc f))).run
      (Resolve.TypeUses.ofTypes 0 []) =
      .ok (xs.map a.idxOf, ⟨a.length, (a.map Bridge.toTargetFunc).zipIdx,
        (a.map Bridge.toTargetFunc).toArray⟩) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.intern xs

namespace Explicit

variable {pre xs ys : List Wasm.FuncType}

/-- Run the actual interner from an explicit prefix. Every hit, including a
repeat of a prefix signature, reuses its slot. Only misses enter `added`. -/
theorem intern (hp : pre.Nodup) (xs : List Wasm.FuncType) :
    (xs.mapM (fun f => Resolve.internFuncType (Bridge.toTargetFunc f))).run (seed pre) =
      .ok (xs.map (table pre xs).idxOf, result pre xs) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.seeded hp xs

/-- An explicit index stays fixed even when the implicit suffixes differ. -/
theorem fixed (hp : pre.Nodup) (xs ys : List Wasm.FuncType)
    (i : TypeIdx) (hi : i.toNat < pre.length) :
    move (table pre xs) (table pre ys) i = i :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.fixed hp xs ys i hi

/-- The reader visits `xs` and the resolver visits `ys`. Orders and multiplicities
may differ, and a signature already in the prefix may be omitted on either side.
Each index returned by the resolver is the relocated reader slot. The resulting
`Tables` witness supports lookup preservation and whole-module round trips. -/
theorem correspondence (hp : pre.Nodup)
    (same : ∀ f, f ∈ pre ++ xs ↔ f ∈ pre ++ ys)
    (hc : ∀ f ∈ pre ++ xs, Closed f) (hn : (table pre xs).length ≤ 2 ^ 32) :
    let a := table pre xs
    let b := table pre ys
    Tables a b ∧
      (ys.mapM (fun f => Resolve.internFuncType (Bridge.toTargetFunc f))).run (seed pre) =
        .ok (ys.map (fun f => (move a b (slot a f)).toNat), result pre ys) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.correspondence hp same hc hn

end Explicit

theorem schedules (same : ∀ f, f ∈ a ↔ f ∈ b) (hc : ∀ f ∈ a, Closed f)
    (hn : (implicitTypes [] a).length ≤ 2 ^ 32) :
    Tables (implicitTypes [] a) (implicitTypes [] b) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.schedules same hc hn

theorem Tables.symm (h : Tables a b) : Tables b a :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.reverse h

theorem move_slot (h : Tables a b) {f : Wasm.FuncType} (hf : f ∈ a) :
    move a b (slot a f) = slot b f :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.move_slot h hf

theorem inverse (h : Tables a b) (i : TypeIdx) : move b a (move a b i) = i :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.inverse h i

/-- The semantic type lookup used by Core allocation is unchanged, including misses. -/
theorem allocated_lookup (h : Tables a b) (i : TypeIdx) :
    (allocTypes (b.map funcRec))[(move a b i).toNat]? =
      (allocTypes (a.map funcRec))[i.toNat]? :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.allocated_lookup h i

theorem instantiated (h : Tables a b) (v : Wasm.ValType) :
    ({ types := allocTypes (b.map funcRec) } : ModuleInst).instVal (Rename.val (move a b) v) =
      ({ types := allocTypes (a.map funcRec) } : ModuleInst).instVal v :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.instantiated h v

theorem block (h : Tables a b) (t : BlockType) :
    ({ types := allocTypes (b.map funcRec) } : ModuleInst).blockType?
        (Rename.block (move a b) t) =
      ({ types := allocTypes (a.map funcRec) } : ModuleInst).blockType? t :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.block h t

theorem roundTrip (ht : Tables a b) {m : Wasm.Module}
    (hm : m.types = a.map funcRec) : reorder b a (reorder a b m) = m :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.roundTrip ht hm

variable {fs : List Field}

theorem tables (h : Domain fs) : Tables (textOrder fs) (binaryOrder fs) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.tables h

/-- Compute the projection from the independent binary sections. No read or
projection success hypothesis is needed. -/
theorem agreement (h : Domain fs) :
    Bridge.toCoreModule (payload fs) =
      .ok (reorder (textOrder fs) (binaryOrder fs) (assemble (outputs fs)), {}) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.agreement h

open Pipeline in
theorem compileWat {opts : Options} {src : ByteArray} {p : Module Loc}
    {t : Target.Text.Module} {s : String} {x : Formats.SExpEncoding.SExp}
    {xs : List Formats.SExpEncoding.SExp} {first : List FieldOut}
    (hf : frontEnd opts src = .ok p) (hc : openConds p = [])
    (hl : Lower.lowerModule p (moduleOptions opts) = .ok t)
    (hr : (Resolve.module_ (resolveOptions opts) t).toOption.map (·.payload) = some (payload fs))
    (hw : Wat.renderModule .plain t = .ok s) (hx : Wat.coreReading s = some x)
    (he : Fields x xs first (outputs fs)) (hd : Domain fs) : Readback opts src fs :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.compileWat hf hc hl hr hw hx he hd

end Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder
