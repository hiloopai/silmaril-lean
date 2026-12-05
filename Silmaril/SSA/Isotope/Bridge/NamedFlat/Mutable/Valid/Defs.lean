module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcRow.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs

/-! # Source-checked tables with one internal writable register

`RegTable source exits r T D` certifies a written RTL table whose one
writable register `r` has type `T`. The checks are on the table's versioned
elaboration `compile source exits (fun _ => r)`
(`CFG.Cyclic.Versioning.compile`, then `elaborate`):
- it is accepted;
- every row has the one-register packet type `unit × (T × unit)`. The
  block's argument is `unit` and its packet carries the live value of `r`.
  This holds when `r` is the only register read before it is written;
- each row passes the typing check `Body.check?`, which computes the
  witness (`RegTable.w`). No SSA witness is written by hand;
- each row is a prefixed one-request block (`prefixOneRequest`): the packet
  is unpacked by operation-free `let₂`, then one request is made, then a
  pure exit or jump follows;
- the entry jumps to a row with an operation-free, typed argument. That
  argument reads the initial value of `r` from the store.

Every field is a decidable check on the compiler's output.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

variable (V K α Φ) in
/-- **A source-checked table with one internal writable register.** -/
structure RegTable (source : CFG V K Φ) (exits : List K) (r : V) (T : Ty α) (D : Fin exits.length → Ty α) where
  g : LambdaSSA.FiniteCFG Φ (CFG.Cyclic.Versioning.compile source).blocks.length exits.length 1
  accepted : compile source exits (fun _ => r) = some g
  hcheck : ∀ j, (Body.check? (append (fun _ => packTy T) D)
    (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (g.block j)).isSome
  hpre : ∀ j, prefixOneRequest (g.block j) = true
  entryRow : Fin (CFG.Cyclic.Versioning.compile source).blocks.length
  entryArg : LetCase.LocallyNameless.Tm Empty Φ 1
  hentry : g.entry = .br (Fin.castAdd exits.length entryRow) entryArg
  da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) entryArg (packTy T)
  hfa : opFree entryArg = true

/-- **The witness, computed by the typing check.** -/
def RegTable.w {source : CFG V K Φ} {exits : List K} {r : V} {T : Ty α} {D : Fin exits.length → Ty α}
    (A : RegTable V K α Φ source exits r T D) :
    Witness A.g ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T) (fun _ => packTy T) D where
  entry := (congrArg (Body Φ (append (fun _ => packTy T) D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T))
      A.hentry).mpr
    (Body.br _ ⟨A.entryArg, castLD (SSA.FiniteSum.append_left (fun _ => packTy T) D A.entryRow).symm A.da⟩)
  block j := (Body.check? (append (fun _ => packTy T) D)
    (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc T).snoc (packTy T)) (A.g.block j)).get (A.hcheck j)

end Silmaril.Isotope.Bridge.NamedFlat
