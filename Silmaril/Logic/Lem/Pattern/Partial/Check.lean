module

public import Silmaril.Logic.Lem.Pattern.Partial.Thms

/-! # Check explicit matches with the same resolvers, grouping and children -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core Elaboration Linker

variable {P : Profile} {q r : Rules} {D : TypeModel} (part : Component (Partial.rules P q) r D)
  {w : World} (hr : w.rules = some r) (lib : Imports w.frame) (h : P.Evidence w.frame)
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

def check (go : Recur w ns ps) (keys : Option (Keys.Context w ns ps))
    (span : Surface.Span) (src : Surface.Expr) (rows : Expression.Rows) (ne : rows ≠ [])
    (hint : Option (Ty ps.length)) : Check (Synth w ns ps ls Γ (.cases (some src) rows)) :=
  letI := w.types
  letI := P.observations h
  let R := P.resolver h lib ns ps
  let ⟨l, s⟩ := locals ls Γ
  withInput R go l keys src rows span hint fun a b u ok choose => do
    let arities ← TupleArity.check span rows.arities
    match resolved : R.armsWith l a b (fun p => Expression.expect (lower (choose p)) b) rows with
    | .error err => .error err
    | .ok cs =>
      let L := w.listsIncludes hr rfl
      let t := s.outward (atInput R L u cs)
      let children : List (Premise w.frag ps) := child l src u :: bodies rows cs
      have rule : Step P w.frame ns ps ls Γ (.cases (some src) rows) b t children :=
        ⟨src, rows, rfl, ne, arities.down, lib, h, l, s, a, u, cs, aligned_of_resolved resolved,
          rfl, fun δ ρ => by rw [show s.inward t = _ from s.in_out _]; exact (atInput_iff R L u cs δ ρ _).mp rfl⟩
      let law := part.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.inr rule)
      return ⟨b, Checked.adaptStep t children hr law (by
        exact List.forall_mem_cons.mpr ⟨ok, resolved_checkedWith choose resolved⟩)⟩

/-- Refutable function parameters, destructuring declarations and recursive
admission have their own policies. Only a match with a scrutinee is handled. -/
def hooks (supply : (w : World) → w.rules = some r → w.types = D → Imports w.frame × P.Evidence w.frame) :
    Hooks (some r) D where
  expression w hr hd ns ps go ls Γ e hint :=
    match e with
    | ⟨span, .cases (some src) (row :: rows)⟩ =>
      let (lib, h) := supply w hr hd
      some (check part hr lib h go none span src (row :: rows) (by simp) hint)
    | _ => none
  expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
    match e with
    | ⟨span, .cases (some src) (row :: rows)⟩ =>
      let (lib, h) := supply w hr hd
      let k : Option (Keys.Context w ns ps) := some ⟨go, ls, Γ, δ, group⟩
      let plain : Recur w ns ps := fun xs ctx t a => go xs ctx (δ.forward (ls := ls) xs ctx) t a none
      Keys.checkResult δ ⟨span, .cases (some src) (row :: rows)⟩ group
        (some (check part hr lib h plain k span src (row :: rows) (by simp) hint))
    | _ => none

end Silmaril.Logic.Lem.Pattern.Partial
