module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Admission.Finite.MultiNested.Defs

/-! # Finite nested tables with explicit depth, masks and selected tags -/

@[expose] public section

universe v

namespace Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth

open Semantics.Categorical (CfgRestriction)

variable {Φ : Type v} [HasTy Φ (Ty Empty)]

mutual

/-- A candidate with at most the indicated number of CFG levels. At each
level the selected rows supply independent masks and tags for their children. -/
inductive Shape : Nat → Type
  | table {d : Nat} (mask : InnerMask)
      (children : Fin (mask.retainedTail + 1) → Child d) : Shape (d + 1)

inductive Child : Nat → Type
  | ordinary {d : Nat} : Child d
  | selected {d : Nat} (tag : CaseTag) (shape : Shape d) : Child d

end

def Child.tag {d : Nat} : Child d → Option CaseTag
  | .ordinary => none
  | .selected tag _ => some tag

/-- Local slots precede the complete ordered outward interface. -/
def extend (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
    (out : RouteLayout Empty) : RouteLayout Empty :=
  List.ofFn (fun i => (mask.types i, tags i)) ++ out

/-- A bounded syntax check. The result is the common dispatcher with the
retained payloads and the same outward label order. Ordinary entries and
rows use the existing branch/case checker. Each selected row immediately
cases on its newest input; older captures are kept. -/
def check? : {d : Nat} → Shape d → VCtx (Ty Empty) → RouteLayout Empty → Region Φ → Option (Region Φ)
  | 0, shape, _, _, _ => nomatch shape
  | _d + 1, .table mask children, Γ, out, r =>
    let layout := extend mask (fun i => (children i).tag) out
    (CfgRestriction.check? mask.keep out.length r).bind fun table =>
    if checkTableTags layout table then
      (table.entry.checkRoutes? layout Γ).bind fun entry =>
      (Region.checkFamily (mask.retainedTail + 1) fun i =>
        let row := table.rows (mask.keep i)
        match children i with
        | .ordinary => row.checkRoutes? layout (mask.types i :: Γ)
        | .selected tag child =>
          (selectTag? tag row).bind (check? child (mask.types i :: Γ) layout)).bind fun rows =>
      if (List.finRange (mask.retainedTail + 1)).all (fun i =>
          (anchored entry rows mask.retainedTail).contains i) then
        some (.cfg entry (mask.retainedTail + 1) rows)
      else none
    else none
termination_by structural d _ _ _ _ => d

def compare? {d : Nat} (shape : Shape d) (r : Region Φ) (Γ : VCtx (Ty Empty)) (L : LCtx (Ty Empty)) :
    Comparison :=
  if (check? shape Γ (L.map (fun A => (A, none))) r).isSome then .certified else .unknown

mutual

/-- A checked table retains every written transfer into its local layout,
with exact route checks and a bounded typing path for every retained slot. -/
inductive TableCheck : VCtx (Ty Empty) → RouteLayout Empty → Region Φ → Region Φ → Prop where
  | table {Γ out raw} (mask : InnerMask) (tags : Fin (mask.retainedTail + 1) → Option CaseTag)
      (table : CfgRestriction Φ (mask.writtenTail + 1))
      {entry : Region Φ} {rows : Fin (mask.retainedTail + 1) → Region Φ}
      (restrict : table.Valid mask.keep out.length raw)
      (writtenTags : checkTableTags (extend mask tags out) table = true)
      (entryRoute : table.entry.checkRoutes? (extend mask tags out) Γ = some entry)
      (rowRoutes : ∀ i, RowCheck Γ (extend mask tags out) (tags i) (mask.types i)
        (table.rows (mask.keep i)) (rows i))
      (paths : ∀ i, i ∈ anchored entry rows mask.retainedTail) :
      TableCheck Γ out raw (.cfg entry (mask.retainedTail + 1) rows)

/-- A selected row contributes a child table in its selected payload context. -/
inductive RowCheck : VCtx (Ty Empty) → RouteLayout Empty → Option CaseTag → Ty Empty → Region Φ → Region Φ → Prop where
  | ordinary {Γ out A raw common} (route : raw.checkRoutes? out (A :: Γ) = some common) :
      RowCheck Γ out none A raw common
  | selected {Γ out tag A raw body common}
      (prune : Region.PruneConstructorTests (raw.substVars (Tm.replaceNewest (tag.inject (.var 0)))) body)
      (child : TableCheck (A :: Γ) out body common) :
      RowCheck Γ out (some tag) A raw common

end

end Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth
