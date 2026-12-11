module

public import Silmaril.Logic.Lem.NameRestriction.Binders
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Thms

import Silmaril.Proofs.Logic.Lem.NameRestriction.Declarations

/-! # Restricted names at simultaneous pattern declarations -/

public section
namespace Silmaril.Logic.Lem.NameRestriction
open Core Elaboration Pattern Pattern.Linker

variable {rs : Table} {s : Scope} {w v z : World}
  {ts : Surface.Targets} {b : Surface.Binding Surface.Expr} {pub : Publication} {span : Surface.Span}

/-- Every pattern installation in the file keeps all its allowed canonical
exports in the final world, including through subsequent imports. -/
theorem CodeOK.pattern {jobs} {code : Code w jobs v} (ok : CodeOK rs code) (after : Extension v z)
    (job : Job.install s ⟨span,.value (.plain ts b)⟩ pub ∈ jobs) (bare : bindingRhs b = none) :
    PatternOK rs s (.value (.plain ts b)) pub z :=
  Proofs.pattern ok after job bare

/-- The simultaneous matching law fixes the types at those canonical keys. -/
theorem PatternOK.binders {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F} {a : Ty 0}
    {p : Pat M a} {d hd} {u : Closed F a}
    (ok : PatternOK rs s d (publication p) z) (law : Binds z.frame hd s p u) :
    ∀ o ∈ p.occurrences, Allowed rs o.type o.name :=
  Proofs.pattern_binders ok law

/-- Apply to an actual installed job. For Standard, use `Governed.standard`
when the lhs is a pattern. No lexical agreement premise is needed. -/
theorem PatternOK.installed {rules : Rules} {P : Profile} {d : Surface.DeclNode}
    (ok : PatternOK rs s d pub z) (job : Installed z s ⟨span,d⟩ pub)
    (active : z.rules = some rules) (only : Governed P rules d) :
    ∃ (w : World) (f : Extension w z) (lib : Imports w.frame) (ev : P.Evidence w.frame),
      letI := w.frame.types
      letI := P.observations ev
      ∃ (src : Surface.Pattern) (rhs : Surface.Expr) (a : Ty 0)
        (p : Pat w.frame.runtime a) (hp : p.Linear) (u : Closed w.frag a),
      lhs? s.visible d = some (src,rhs) ∧ (P.resolver ev lib s.visible []).resolve [] src a = .ok ⟨p,hp⟩ ∧
      InputNames (n := 0) rs [] Fin.elim0 rhs.val ∧ Justified w s.visible (child (ps := []) [] rhs u) ∧
      pub = publication p ∧
      Hits p u ∧ Binds z.frame f.types_eq s p u ∧ ∀ o ∈ p.occurrences, Allowed rs o.type o.name :=
  Proofs.installed_pattern ok job active only

end Silmaril.Logic.Lem.NameRestriction
