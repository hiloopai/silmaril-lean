module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Defs
public import Silmaril.Logic.Lem.NameRestriction.Declarations
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

import Silmaril.Proofs.Logic.Lem.Pattern.Source.Whole

/-! # All canonical exports denote one match of the written source operand -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole
open Core Elaboration Reconstruction.Whole Reconstruction.Expression
variable {w v z : World} {f : Extension w v} {sig : Scheme} {k : Key} {u : Body w.frag sig}

/-- Original equations survive every later job, even inline replacements. -/
theorem Original.after (ok : Original f k u) (g : Extension v z) : Original (f.comp g) k u :=
  Proofs.after ok g

theorem Original.exported (ok : Original f k u) : Linker.Export v.frame f.types_eq k u w.runtime :=
  Proofs.exported ok

variable {V : Linker.Profile} {s : Scope} {ts b pub} {ps : List String} {P : Profile}
    {A : Alignment P} {h : Header V w s ts b pub ps} {x : h.Tree P}

/-- The entire publication, in lexical scope order. -/
theorem Header.names (h : Header V w s ts b pub ps) :
    letI := w.frame.types
    letI := V.observations h.ev
    pub.values = Pattern.Expression.namesWith ((V.resolver h.ev h.lib s.visible ps).bindsName []) h.src :=
  (congrArg Publication.values h.published).trans
    ((V.resolver h.ev h.lib s.visible ps).resolve_names h.resolved)

/-- Both the canonical signature and the source grouping survive subsequent imports. -/
theorem Header.Registered.after (ok : h.Registered v) (g : Extension v z) : h.Registered z :=
  Proofs.registered_after ok g

/-- The whole-file law entails the linker's simultaneous binding rule. -/
theorem Header.Matches.binds (ok : h.Matches A f x) (g : Extension v z) :
    letI := w.frame.types
    letI := V.observations h.ev
    Linker.Binds z.frame (f.comp g).types_eq s h.pat (x.emit (A.code w s.visible ps)) :=
  Proofs.binds ok g

/-- Apply the original file's restriction table to the recovered occurrence
types. The name pass and the expression reader need not use the same resolver. -/
theorem Header.Matches.allowed {rs} {h : Header V w s ts b pub} {x : h.Tree P}
    (ok : h.Matches A f x) (g : Extension v z)
    (checked : NameRestriction.PatternOK rs s (.value (.plain ts b)) pub z) :
    letI := w.frame.types
    letI := V.observations h.ev
    ∀ o ∈ h.pat.occurrences, NameRestriction.Allowed rs o.type o.name :=
  NameRestriction.PatternOK.binders (h.published ▸ checked) (ok.binds g)

theorem Header.Matches.declaration {sp} (ok : h.Matches A f x) (g : Extension v z) :
    Linker.declaration V w.frame s ⟨sp,.value (.plain ts b)⟩ pub z.frame
      (Linker.child (ps := ps) [] (annotate b.annotation b.body) (x.emit (A.code w s.visible ps))) :=
  ⟨h.lib,h.ev,h.src,_,h.lhs,(f.comp g).types_eq,h.type,h.pat,h.linear,_,h.resolved,
    h.consistent,h.total,h.published,rfl,ok.binds g⟩

/-- In the designated runtime, realization of the child's expression
forms suffices. A single relational match of its direct source meaning
fixes the value at every typed occurrence and every published key. -/
theorem Header.Matches.simultaneous (ok : h.Matches A f x) (g : Extension v z)
    (active : w.rules.isSome) (δ : TyEnv ps.length)
    (μ : Handler (P.forms w s.visible ps) (@Site.Value ps w.types δ))
    (ext : letI := w.types; Realizes (ps := ps) w.runtime δ (A.code w s.visible ps) (A.ok w s.visible ps) μ) :
    letI := w.frame.types
    letI := V.observations h.ev
    let y := x.denote (ps := ps) w.frame.runtime δ μ (fun i => i.elim0)
    ∃ σ, h.pat.Matches δ y [] (fun i => i.elim0) σ ∧ h.pat.Binds δ y [] (fun i => i.elim0) σ ∧
      (∀ τ, h.pat.Matches δ y [] (fun i => i.elim0) τ → τ = σ) ∧
      ∀ i, ∃ op : z.frag.Const (Linker.scheme (h.pat.scope []) i),
        z.lookup (Linker.key s (h.pat.scope []) i) = some ⟨_,op⟩ ∧
        z.runtimeAt (f.comp g).types_eq _ op δ = σ i :=
  Proofs.simultaneous ok g active δ μ ext

end Silmaril.Logic.Lem.Pattern.Source.Whole
