module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Thms

/-! # Reading original pattern family installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families
open Core Elaboration Library Reconstruction.Whole

variable {t : Surface.Target} (p : Standard.Prepared t) {w v : World}

/-- Inspect the actual transition and test registration in the scope
produced by this publication. No job order or source offset is assumed. -/
def issued? (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Option (PLift (Issued p f s d pub)) :=
  match f with
  | .id w =>
    match d with
    | ⟨_, .directive (.patternMatch .all true id [] [e,m] (some elim))⟩ =>
      let node := Surface.DeclNode.directive (.patternMatch .all true id [] [e,m] (some elim))
      if ok : pub = Strings.Patterns.publication ∧ Strings.Patterns.family s.path node ∧
          Strings.Patterns.checked w.frame s ∧ Registered (s.install pub node).visible e m .bytes then
        some ⟨ok.1, .bytes, e, m, .bytes ok.2.1 ok.2.2.1, ok.2.2.2⟩
      else none
    | ⟨_, .directive (.patternMatch .all false id [.ty x] [e,m] (some elim))⟩ =>
      let node := Surface.DeclNode.directive (.patternMatch .all false id [.ty x] [e,m] (some elim))
      if ok : pub = Collections.Patterns.publication ∧ Collections.Patterns.family s.path node ∧
          Collections.Patterns.checked t w.frame s ∧ p.collections?.isSome ∧
          Registered (s.install pub node).visible e m .sets then
        some ⟨ok.1, .sets, e, m, .sets ok.2.1 ok.2.2.1 ok.2.2.2.1, ok.2.2.2.2⟩
      else none
    | _ => none
  | _ => none

/-- The original operands are empty. The enclosing reader retains its
active expression hooks for the preceding definitions and later uses. -/
def reader {r : Rules} (inc : Component p.rules r p.types) : InstallReaderAt (law p inc) (some r) p.types :=
  fun {_ s d pub} hr hd i => (issued? p i.extension s d pub).map fun ⟨h⟩ =>
    ⟨certificate h, certified inc hr hd (certificate h)⟩

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families
