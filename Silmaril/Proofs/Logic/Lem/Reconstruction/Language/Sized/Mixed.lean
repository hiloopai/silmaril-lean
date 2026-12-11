module

public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Defs
public import Silmaril.Logic.Lem.Reconstruction.Language.Transitions

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Proofs
open Core Elaboration
open Shallow.Sized
variable {t : Surface.Target} {ss : Sources} {b : History.Linked t ss} {I : Language.Basis b.world.types}

variable {w v z : World} {g u : Store} {f : Symbols g w} {xs ys : List Job}
    {r : History.Route xs ys} {a : Language.Trace t g xs u} {c : Code w ys z}
    {qs : List (History.Goal b.world)} {i : Extension z b.world} {out : Symbols u z}

theorem head {j : Job} {next : Symbols u v} {x : Item t g j u} {tail : Code v ys z} {c : Code w (j :: ys) z}
    {hd : w.types = b.world.types} (h : Transition I hd f next x tail c) :
    c.obligations = issued c ++ tail.obligations := by cases h <;> rfl

theorem step_sites {j : Job} {next : Symbols u v} {x : Item t g j u} {tail : Code v ys z}
    {c : Code w (j :: ys) z} {hd : w.types = b.world.types} (h : Transition I hd f next x tail c)
    (ok : History.indexed j = false) (r : History.Route xs ys) :
    (History.Route.keep ok r).sites c = (issued c).map History.Site.fixed ++ r.sites tail := by
  cases h <;> rfl

theorem sites (h : Visits b I i out f r a c qs) :
    qs.map History.Goal.site = (r.sites c).map (History.Site.map i) := by
  induction h with
  | done => rfl
  | keep ok step _ ih =>
    rw [step_sites step, List.map_append, List.map_append, ih, List.map_map, List.map_map]
    rfl
  | family code matchGoal _ _ ih =>
    rw [List.map_cons, matchGoal.site, ih]
    rfl

theorem ready (h : Visits b I i out f r a c qs) :
    Whole.Ready (alignment t I) (eraseCode c) := by
  induction h with
  | done => exact fun n => n.elim0
  | keep _ step _ ih => exact step.ready ih
  | family _ _ _ _ ih => exact ih

theorem holds {ns kind e k} {s : Schema g ns kind e} {ts : s.Terms}
    {code : s.Code ts f} {q : History.Goal b.world} {i : Extension w b.world}
    (h : Matches b g s k i code.ground q)
    (law : ∀ ν, (code ν).Realized I.inputs (w.runtimeAt i.types_eq.symm)) :
    q.Holds b ↔ s.Holds ts I.inputs (f.read (w.runtimeAt i.types_eq.symm)) := by
  have eq : ((Development.runtime b.world).reduct i.hom).terms = w.runtimeAt i.types_eq.symm :=
    i.runtimeAt_reduct i.types_eq.symm
  rw [← eq]
  exact (q.targets_iff b).symm.trans (h.targets I.inputs (by rw [eq]; exact law))

theorem key {ns kind e k} {s : Schema g ns kind e} {ground : s.Index → Sentence w.frag}
    {q : History.Goal b.world} {i : Extension w b.world} (h : Matches b g s k i ground q) :
    q.key = k := by cases h <;> rfl

theorem ordinary {a : Symbols u v} {j : Job} {x : Item t g j u} {tail : Code v ys z} {c : Code w (j :: ys) z}
    (h : Transition I (c.extension.comp i).types_eq.symm f a x tail c) :
    statements b ((issued c).map fun q => .fixed (q.map i)) =
      x.statements I (f.read (w.runtimeAt (c.extension.comp i).types_eq.symm)) := by
  have eq := h.statements
  rw [head h, stated, List.map_append] at eq
  unfold statements
  rw [List.map_map]
  exact List.append_cancel_right eq

theorem models (h : Visits b I i out f r a c qs) :
    a.Models I (f.read (w.runtimeAt (c.extension.comp i).types_eq.symm))
      (out.read (z.runtimeAt i.types_eq.symm)) (statements b qs) := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | keep ok step _ ih =>
    refine ⟨_, _, step.means, ih, ?_⟩
    simp only [statements, List.map_append]
    exact congrArg (· ++ _) (ordinary step)
  | family code matchGoal law _ ih =>
    refine ⟨_, _, rfl, ih, ?_⟩
    simp only [statements, List.map_cons, key matchGoal, holds matchGoal law]
    rfl

variable {reg exp : Registry} {hooks : Hooks w.rules w.types} {fs : List Surface.File}
    {seed : Option Publication} {last : Symbols u b.world} {c : History.Chain t reg w hooks fs exp b.world}
    {tree : ChainTree ⟨t, seed⟩ reg g c.order exp u}

theorem files (h : Files b I seed last f c tree) :
    tree.Models I (f.read (w.runtimeAt c.extension.types_eq.symm))
      (last.read b.world.runtime) (statements b c.goals) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | next _ jobs _ ih =>
    refine ⟨_, _, _, models jobs, ih, ?_⟩
    exact List.map_append ..

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Proofs
