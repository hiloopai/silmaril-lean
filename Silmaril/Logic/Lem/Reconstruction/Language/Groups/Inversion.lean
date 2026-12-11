module

import all Silmaril.Logic.Lem.Reconstruction.Language.Groups.Tests
meta import Lean.Util.CollectAxioms

/-! # Inversion of the typed recursive equation with no total model -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Tests
open Core

/-- A qualified reference cannot hide a local. Dotted field splitting
needs a nonempty tail. Neither alternative can reinterpret a bare
recursive peer. -/
private def extensionAt (ls : List String) : Surface.ExprNode → Prop
  | .ite .. | .app .. | .lit (.bool _) => False
  | .ident p => p.rest = [] → ls.finIdxOf? p.root.val = none
  | _ => True

private theorem extension {g ns ps sizes backend site n} {qs : Fin n → Expression.Site ps}
    (u : forms g ns ps sizes backend site qs) : extensionAt site.locals site.node := by
  rcases u with p | (((s | v) | (r | b)) | c)
  · cases p with
    | input _ h _ => cases h <;> trivial
    | function _ _ h _ => cases h <;> trivial
  · cases s <;> trivial
  · cases v <;> trivial
  · cases r <;> try trivial
    case split h =>
      have e := h
      cases h with
      | value _ => exact fun q => (Datatype.Adapter.Projects.bare q _ e).elim
      | field _ => trivial
  · cases b <;> trivial
  · cases c with
    | call _ _ free _ _ | rigid _ free _ => exact fun _ => free

private theorem bool_type {g ns ps sizes backend ls Γ a b}
    (h : Judges g ns ps (forms g ns ps sizes backend) ls Γ (.lit (.bool b)) a) : a = .bool := by
  cases h with
  | bool => rfl
  | form f _ => exact (extension f).elim

private theorem local_type {g ns ps sizes backend ls Γ a p i}
    (h : Judges g ns ps (forms g ns ps sizes backend) ls Γ (.ident p) a)
    (bare : p.rest = []) (found : ls.finIdxOf? p.root.val = some i) : Γ i = a := by
  cases h with
  | form f _ => exact (Option.some_ne_none _ (found.symm.trans (extension f bare))).elim
  | global _ free _ _ _ => exact (Option.some_ne_none _ (found.symm.trans free)).elim
  | var _ ok => exact congrArg Γ (Option.some.inj (found.symm.trans ok))

/-- In *any* lexical context containing a local `f`, the parsed body
forces both the type of the nearest `f` and the result type. -/
theorem required {g ns} {c : Demand} (h : c.Judges g ns clause.body.val)
    {i} (f : c.locals.finIdxOf? "f" = some i) : c.type = .bool ∧ c.ctx i = .arr .bool .bool := by
  unfold Demand.Judges at h
  cases h with
  | form f _ => exact (extension f).elim
  | ite cond yes _ =>
    refine ⟨bool_type yes, ?_⟩
    cases cond with
    | form f _ => exact (extension f).elim
    | app fn arg =>
      have eq := bool_type arg
      cases eq
      exact local_type fn rfl f

private abbrev badPeer : Demand := ⟨[], ["f"], Ctx.push Fin.elim0 (.arr .nat .bool), .bool, [], false⟩

-- Any global valuation or same-named qualified scheme is irrelevant.
theorem wrong_peer (g : Store) (ns : Elaboration.Namespace) : ¬ badPeer.Judges g ns clause.body.val := by
  intro h
  have eq := (required h (i := (0 : Fin 1)) rfl).2
  contradiction

run_cmd do
  for n in [``required, ``wrong_peer] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Tests
