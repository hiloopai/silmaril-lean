module

public import AST
public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Shallow.MaybeClaims
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Observation of the unchanged Bool, Basic_classes, Function and Maybe input

The driver quotes AST.inputs. Original checks those same ASTs against the
complete text before identifying the result with Standard.linkSources.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole
open Core Library.Structural Elaboration
noncomputable section
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def prepared := success (Standard.prepare t AST.inputs (some Standard.fullPredicates))
  (by rcases ht with rfl | rfl <;> lem_rfl)

def plan := (prepared t ht).val

-- The closure also allocates ordering. Use membership, the exact parsed
-- header and the extensional field layout, without assuming a singleton plan.
def family := (plan t ht).groups.families[0]'(by rcases ht with rfl | rfl <;> decide +kernel)
def prior := (family t ht).schema.header.old
theorem header : (family t ht).schema.header = Maybe.header (prior t ht) := by
  rcases ht with rfl | rfl <;> lem_rfl

def group : Datatype.Group (Maybe.header (prior t ht)) := header t ht ▸ (family t ht).schema.group
theorem shape : group t ht = Maybe.group (prior t ht) :=
  Source.shape_injective (by rcases ht with rfl | rfl <;> lem_rfl)
theorem law : (group t ht).Realizes (plan t ht).types :=
  (Source.reheader (header t ht)).mpr ((plan t ht).groups.realizes _ (List.getElem_mem _))

def keys := [["Maybe", "isJustNothing"], ["Maybe", "fromMaybe"], ["Maybe", "maybe_map"], ["Maybe", "maybe_bind"]]

def expected : List ClaimView :=
  let e := shape t ht
  let h := law t ht
  [⟨["Maybe", "isJustNothing"], 128, 3, 0, tagNative e h⟩,
   ⟨["Maybe", "fromMaybe"], 146, 2, 2, fromNative e h⟩,
   ⟨["Maybe", "maybe_map"], 167, 4, 2, mapNative e h⟩,
   ⟨["Maybe", "maybe_bind"], 187, 4, 2, bindNative e h⟩]

-- Reuse the excerpt through its truth tables. The whole Bool file
-- produces different terms for these three functions.
def andOp (x y : Bool) := if x then y else false
def negOp (x : Bool) := if x then false else true
def eqOp (x y : Bool) := if x then y else negOp y

theorem and_eq : conj = andOp := by funext x y; cases x <;> cases y <;> lem_rfl
theorem neg_eq : neg = negOp := by funext x; cases x <;> lem_rfl
theorem equiv_eq : equiv = eqOp := by funext x y; cases x <;> cases y <;> lem_rfl

def result :=
  let p := plan t ht
  linkFilesWith p.rules p.types p.hooks AST.inputs

-- Include every schema and every occurrence of one of the named keys.
def keep {w : World} (q : Obligation w) := q.concrete?.isNone || keys.contains q.key

def inspect {t reg w fs} (b : Build t reg w fs) :=
  (b.obligations.length, b.claims.length, (b.files.jobs.filter Standard.foreignSite).length, views b keep)

def evidence := (result t ht).toOption.map inspect =
  some (58, 54, if t == .hol then 11 else 10, expected t ht)

-- Normalize once with the selection still abstract. Simplification on
-- closed carrier tables can otherwise force the whole preparation.
def reduced : {xs : List ClaimView // xs = expected t ht} := by
  apply Subtype.mk
  simp only [expected, tagNative, fromNative, mapNative, bindNative, laws, and_eq, neg_eq, equiv_eq]
  rfl

theorem evidence_of (h : (result t ht).toOption.map inspect =
    some (58, 54, if t == .hol then 11 else 10, (reduced t ht).val)) : evidence t ht := by
  rw [(reduced t ht).property] at h; exact h

end
end Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole
