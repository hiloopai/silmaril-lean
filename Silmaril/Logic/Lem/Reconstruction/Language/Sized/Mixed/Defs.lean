module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transition
public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Thms

/-! # Interleaved ordinary and size-indexed obligations at their original lexical sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
open Core Elaboration
open Shallow.Sized
variable {t : Surface.Target} {ss : Sources}

/-- New fixed obligations issued by exactly one ordinary step. -/
def issued {w z : World} {ys : List Job} : {j : Job} → Code w (j :: ys) z → List (Obligation z)
  | _, .install .. | _, .defn .. => []
  | _, .claim (k := k) (ns := ns) (kind := kind) (e := e) q c => [⟨k, kind, e, ns, w, q, c.extension⟩]

variable (b : History.Linked t ss) (I : Language.Basis b.world.types)

/-- Preserve order and multiplicity, including repeated names. -/
def statements (qs : List (History.Goal b.world)) : Statements := qs.map fun q => (q.key, q.Holds b)

/-- A kept job consumes a transition of the ordinary program. A
family observes the unchanged world *before* the next kept job, and
the exact suffix through the rest of the current file and later files. -/
inductive Visits {z : World} (i : Extension z b.world) {u : Store} (out : Symbols u z) :
    {w : World} → {g : Store} → Symbols g w → {xs ys : List Job} → History.Route xs ys →
    Language.Trace t g xs u → Code w ys z → List (History.Goal b.world) → Prop where
  | done : Visits i out out .done (.nil u) (.done z) []
  | keep {w v g a j xs ys qs} {f : Symbols g w} {next : Symbols a v}
      {x : Item t g j a} {rest : Language.Trace t a xs u} {r : History.Route xs ys}
      {tail : Code v ys z} {c : Code w (j :: ys) z} (fixed : History.indexed j = false) :
      Transition I (c.extension.comp i).types_eq.symm f next x tail c →
      Visits i out next r rest tail qs →
      Visits i out f (.keep fixed r) (.cons x rest) c ((issued c).map (fun q => .fixed (q.map i)) ++ qs)
  | family {w g xs ys qs q k ns kind e} {f : Symbols g w}
      {rest : Language.Trace t g xs u} {r : History.Route xs ys} {c : Code w ys z}
      {s : Schema g ns kind e} {ts : s.Terms} (code : s.Code ts f) :
      Matches b g s k (c.extension.comp i) code.ground q →
      (∀ ν, (code ν).Realized I.inputs (w.runtimeAt (c.extension.comp i).types_eq.symm)) →
      Visits i out f r rest c qs →
      Visits i out f (.family (s.indexed k) r) (.cons (.sized s ts) rest) c (q :: qs)

def outline {w z : World} {reg : Registry} {h : Hooks w.rules w.types} {src : Surface.File}
    (a : History.CheckedFile t reg w h src z) : Outline :=
  ⟨a.name, a.trace.selected.val.1, a.jobs⟩

/-- Read each file where the scheduler picked it. The jobs and the
outgoing registry entry use the very same structural layout. -/
inductive Files (seed : Option Publication) {u : Store} (out : Symbols u b.world) :
    {reg exp : Registry} → {w : World} → {h : Hooks w.rules w.types} → {fs : List Surface.File} →
    {g : Store} → Symbols g w → (c : History.Chain t reg w h fs exp b.world) →
    ChainTree ⟨t, seed⟩ reg g c.order exp u → Prop where
  | nil {reg h} : Files seed out out (.nil reg b.world h) (.nil reg u)
  | next {reg exp w h fs z g a} {f : Symbols g w} {mid : Symbols a z}
      {p : Pick reg fs} {picked : pick reg fs = some p} {file : History.CheckedFile t reg w h p.file z}
      {rest : History.Chain t file.register z (h.forward file.code.extension) p.rest exp b.world}
      {first : FileTree ⟨t, seed⟩ reg g p.file (outline file) a}
      {trees : ChainTree ⟨t, seed⟩ file.register a rest.order exp u} :
      (Selection.mk t seed).scope reg p.file file.name = fileScope reg w p.file file.name →
      Visits b I rest.extension mid f file.path first.trace file.code (file.goals.map (History.Goal.map rest.extension)) →
      Files seed out mid rest trees → Files seed out f (.next p picked file rest) (.cons first trees)

def development {seed g u} (files : ChainTree ⟨t, seed⟩ [] g b.files.order b.exports u) :
    Language.Development ⟨t, seed⟩ [] g b.exports u :=
  ⟨b.parsed.val, b.files.order, b.files.schedule.perm, files⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
