module

public import Silmaril.Logic.Lem.Reconstruction.Language.OrdinaryDefs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Ordinary.Proofs
open Core Elaboration Expression
variable {w : World} {g : Store} {ns : Namespace} {ps ls : List String} {X Y : Forms ps}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem scope (t : Expression.Tree g.lookup ns ps (ordinary ps) ls Γ e a) :
    Scoped (t.mapForms (lift (X := X))) ↔ Scoped t := by
  induction t
  case form op _ _ => exact nomatch op
  all_goals first | rfl | simp only [*, Expression.Tree.mapForms, Scoped]

theorem map {F : Fragment} {get : Lookup F} (t : Expression.Tree get ns ps (ordinary ps) ls Γ e a)
    (h : X.Map Y) :
    (t.mapForms lift).mapForms h = t.mapForms lift := by
  induction t
  case form op _ _ => exact nomatch op
  all_goals first | rfl | simp only [*, Expression.Tree.mapForms]

theorem link (t : Expression.Tree g.lookup ns ps (ordinary ps) ls Γ e a) (f : Symbols g w) :
    (t.mapForms (lift (X := X))).linkSymbols f.found = (t.linkSymbols f.found).mapForms lift := by
  induction t
  case form op _ _ => exact nomatch op
  all_goals first | rfl | simp only [*, Expression.Tree.linkSymbols, Expression.Tree.mapForms]

theorem emitted (t : Expression.Tree w.lookup ns ps (ordinary ps) ls Γ e a)
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag) :
    (t.mapForms lift).emit code = t.emit noForms ∧ (t.mapForms lift).Meets code ok := by
  induction t
  case form op _ _ => exact nomatch op
  all_goals simp only [*, Expression.Tree.mapForms, Expression.Tree.emit, Expression.Tree.Meets, and_self]

theorem found (f : Symbols g w) (k : Key) (s : Scheme) (t : Body w.frag s) (group) :
    (g.add [(k, s)]).lookup.Preserves (w.extend k s t group).lookup (f.extendPlain k s) := by
  intro q c h
  obtain ⟨⟨r, hr⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases eq : q = k
  · subst q
    have hx : s = r := by simpa [Store.add] using hr
    cases hx
    simp [Symbols.extendPlain, World.extend, Entry.map]
  · have hx : g.known q r := by simpa [Store.add, Store.known, List.lookup, beq_eq_false_iff_ne.mpr eq] using hr
    have hz := f.found (Store.symbol ⟨q, hx⟩)
    simp [Symbols.extendPlain, World.extend, Entry.map, eq, hz]
    rfl

theorem fits {vs} (f : Symbols g w) : Qualified.Fits (g := g.add vs) w (fun s x => f.qualified s x.prior) := by
  intro s x
  have h := f.fits s x.prior
  cases x <;> exact h

end Silmaril.Logic.Lem.Reconstruction.Language.Ordinary.Proofs
