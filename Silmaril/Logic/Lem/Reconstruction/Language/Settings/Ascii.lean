module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transition

/-! # A conservative linker supplement for ASCII printer names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
open Core Elaboration

variable {t : Surface.Target} {s : Scope} {ts : Surface.Targets} {kind : Surface.Component}
    {id : Surface.Path} {name : String} {sp : Surface.Span}

abbrev decl (sp : Surface.Span) (ts : Surface.Targets) (kind : Surface.Component) (id : Surface.Path)
    (name : String) : Surface.Decl := ⟨sp, .directive (.asciiRep ts kind id name)⟩

/-- Record the original directive in the declaring scope. The tables of
values, modules, nominal heads, bindings and selectors stay unchanged. -/
def annotate (s : Scope) (d : Surface.DeclNode) (name : String) (ns : Namespace) : Namespace :=
  .table ns.identity ns.values ns.modules
    {ns.symbols with sources := (s.key ("ascii_rep " ++ name), d) :: ns.symbols.sources}

theorem install_eq :
    let d := (decl sp ts kind id name).val
    s.install (publication name) d =
      s.advance {s with visible := annotate s d name s.visible, exports := annotate s d name s.exports} := by
  simp [Scope.install, Scope.publish, Namespace.overlay, Namespace.aliasFieldKeys, publication, Publication.typeNames,
    Namespace.symbols, Namespace.modules, Namespace.values, annotate]

theorem valid : (publication name).valid s := by
  simp [publication, Publication.valid, Publication.validBindings, Publication.validKeys, Publication.spellings,
    Publication.typeNames]

/-- The only additional rule has a checked subject and the identity frame. -/
def rules (t : Surface.Target) : Rules where
  target := t
  builtins := []
  declaration w s d p v := match d.val with
    | .directive (.asciiRep ts kind id name) => Nonempty (Label t s ts kind id name) ∧ p = publication name ∧ v = w
    | _ => False

variable {w : World} {r : Rules} {g : Store}
  (h : Label t s ts kind id name)

def installed : Installed t g s (decl sp ts kind id name) (publication name) g :=
  ⟨_, .settings (.header (.asciiLabel h) rfl), fun i => i.elim0⟩

include h in
theorem typed (adapted : s.adapted) (cursor : (s.remaining.head?.map (·.span)).getD sp = sp) :
    DeclTyped t s g (decl sp ts kind id name) (s.install (publication name) (decl sp ts kind id name).val) g :=
  .atomic (.install adapted h.selected rfl valid rfl (fun bad => Bool.noConfusion bad) cursor)
    (.install h.selected rfl) (.cons (.install (installs_iff.mpr ⟨installed h⟩)) (.nil g))

variable (inc : (rules t).Included r) (hr : w.rules = some r)

def checked : CheckedInstallation w s (decl sp ts kind id name) (publication name) :=
  ⟨w, .id w, r, hr, .inl (inc.2.2.1 _ _ _ _ _ ⟨⟨h⟩, rfl, rfl⟩)⟩

theorem provided (families : w.validFamilies) : (publication name).provided s w w := by
  simp [publication, Publication.provided, Publication.providedValues, Publication.providedFamilies, families]

variable {D : TypeModel} (I : Language.Basis D) (hd : w.types = D) (f : Language.Symbols g w)
  {js : List Job} {z : World} (tail : Code w js z)

/-- Use the identical symbol map and continuation without an equation
or a foreign interpretation of the spelling. -/
theorem transition (families : w.validFamilies) :
    Transition I hd f f (.install (installed (sp := sp) h)) tail
      (.install (checked h inc hr) (provided families) tail) :=
  .install (x := installed (sp := sp) h) (i := checked h inc hr) (fun i => i.elim0) ⟨fun i => i.elim0, trivial⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Settings.Ascii
