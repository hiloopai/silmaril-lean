module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transitions

/-! # Realizing independently typed source files in the existing linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel} {t : Surface.Target} {a : Selection}

/-- The same symbols are used on both sides of each cut. -/
inductive Run (I : Basis D) :
    {g u : Store} → {w z : World} → w.types = D → Symbols g w → Symbols u z →
    {js : List Job} → Language.Trace t g js u → Code w js z → Prop
  | done {g w hd} {f : Symbols g w} : Run I hd f f (.nil g) (.done w)
  | step {g m u w v z hd j js} {f : Symbols g w} {b : Symbols m v} {c : Symbols u z}
      {x : Item t g j m} {xs : Language.Trace t m js u} {tail : Code v js z} {code : Code w (j :: js) z}
      (next : Transition I hd f b x tail code) :
      Run I next.types b c xs tail → Run I hd f c (.cons x xs) code

def outline {t reg w f v} (c : TypedFile t reg w f v) : Outline :=
  ⟨c.name, c.finalScope, c.jobs⟩

/-- The file outline, boundary scopes, stores and registry transitions
agree exactly, including the exported aliases and transitive requests. -/
inductive History (I : Basis D) :
    {reg out : Registry} → {g u : Store} → {w z : World} → w.types = D → Symbols g w → Symbols u z →
    {fs : List Surface.File} → ChainTree a reg g fs out u → Files a.target reg w fs out z → Prop
  | nil {reg g w hd} {f : Symbols g w} : History I hd f f (.nil reg g) (.nil reg w)
  | cons {reg out g m u w v z hd src fs} {f : Symbols g w} {b : Symbols m v} {c : Symbols u z}
      {first : TypedFile a.target reg w src v} {next : Files a.target first.register v fs out z}
      {x : FileTree a reg g src (outline first) m} {xs : ChainTree a first.register m fs out u} :
      a.scope reg src first.name = fileScope reg w src first.name →
      Run I hd f b x.trace first.code →
      History I (first.code.extension.types_eq.trans hd) b c xs next →
      History I hd f c (.cons x xs) (.cons first next)

/-- Construct the linker's file from the original layout and local
implementation. Name restrictions on the emitted code are separate. -/
def FileTree.lower {reg g src q u w v} (x : FileTree a reg g src q u) (code : Code w q.jobs v)
    (same : a.scope reg src q.name = fileScope reg w src q.name)
    (names : nameRules reg src q.jobs ≠ [] → NameRestriction.CodeOK (nameRules reg src q.jobs) code ∧
      NameRestriction.Inspected a.target (nameRules reg src q.jobs) q.jobs v
        (fileScope reg w src q.name) src.decls q.finalScope) :
    TypedFile a.target reg w src v :=
  ⟨q.name, x.boundary.named, x.boundary.fresh, x.boundary.ready, q.finalScope, q.jobs,
    same ▸ (Whole.block_iff (s := a.scope reg src q.name) rfl).mpr ⟨x.block⟩, code, names⟩

def Development.lower {reg g out u w z} (x : Language.Development a reg g out u)
    (code : Files a.target reg w x.order out z) : Build a.target reg w x.inputs :=
  ⟨x.order, x.perm, out, z, code⟩

end Silmaril.Logic.Lem.Reconstruction.Language
