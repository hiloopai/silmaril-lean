module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ResultRel)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Source (PrimStep Steps)

variable {target source : Program} {world : World} {observe : ResultRel}

private theorem insert {rank : Nat} {t s : Config} (held : world t.2 s.2)
    (finish : ∀ {v}, t.1.toResult = some v →
      ∃ w count state, Trace source count s (w.toExpr, state) ∧ world t.2 state ∧ observe v w)
    (ready : t.1.toResult = none → ∃ t', Edge target t t')
    (advance : ∀ {t'}, Edge target t t' →
      ∃ count rank' s', Trace source count s s' ∧ (count = 0 → rank' < rank) ∧
        Witness target source world observe rank' t' s') :
    Witness target source world observe rank t s := by
  let simulation : Simulation target source world observe := {
    related := fun r a b => Witness target source world observe r a b ∨ (r = rank ∧ a = t ∧ b = s)
    state := by
      rintro _ _ _ (⟨sim, member⟩ | ⟨rfl, rfl, rfl⟩)
      · exact sim.state member
      · exact held
    finish := by
      rintro _ _ _ _ (⟨sim, member⟩ | ⟨rfl, rfl, rfl⟩) returned
      · exact sim.finish member returned
      · exact finish returned
    ready := by
      rintro _ _ _ (⟨sim, member⟩ | ⟨rfl, rfl, rfl⟩) running
      · exact sim.ready member running
      · exact ready running
    advance := by
      rintro _ _ _ _ (⟨sim, member⟩ | ⟨rfl, rfl, rfl⟩) actual
      · obtain ⟨count, rank', next, trace, decrease, later⟩ := sim.advance member actual
        exact ⟨count, rank', next, trace, decrease, .inl ⟨sim, later⟩⟩
      · obtain ⟨count, rank', next, trace, decrease, later⟩ := advance actual
        exact ⟨count, rank', next, trace, decrease, .inl later⟩ }
  exact ⟨simulation, .inr ⟨rfl, rfl, rfl⟩⟩

theorem result_pair {v w : Source.Result} {t s : Sparse.State}
    (held : world t s) (seen : observe v w) :
    Relates target source world observe (v.toExpr, t) (w.toExpr, s) := by
  have value : v.toExpr.toResult = some v := by cases v <;> rfl
  refine ⟨0, insert held (fun {r} atResult => ?_) (fun running => ?_) (fun actual => ?_)⟩
  · have same := Option.some.inj (value.symm.trans atResult)
    exact ⟨w, 0, s, ⟨rfl, rfl⟩, held, same ▸ seen⟩
  · cases value.symm.trans running
  · cases value.symm.trans (Entry.Scheduled.running_primitive actual)

private theorem moving {rank : Nat} {t s : Config} (held : world t.2 s.2)
    (enabled : ∃ next, Edge target t next)
    (advance : ∀ {t'}, Edge target t t' →
      ∃ count rank' s', Trace source count s s' ∧ (count = 0 → rank' < rank) ∧
        Witness target source world observe rank' t' s') :
    Witness target source world observe rank t s :=
  insert held (fun returned => by
    cases returned.symm.trans (Entry.Scheduled.running_primitive enabled.choose_spec))
    (fun _ => enabled) advance

theorem paired_step {t s t' s' : Config} (held : world t.2 s.2)
    (stepT : PrimStep (Entry.Allocation.Head target) t.1 t.2 t'.1 t'.2 [])
    (stepS : Edge source s s') (later : Relates target source world observe t' s') :
    Relates target source world observe t s := by
  obtain ⟨rank, next⟩ := later
  refine ⟨rank, moving held ⟨t', allocation_step stepT⟩ ?_⟩
  intro out actual
  have same : t' = out := Entry.Scheduled.primitive_unique stepT actual
  exact ⟨1, rank, s', ⟨s'.1, s'.2, stepS, rfl, rfl⟩, nofun, same ▸ next⟩

theorem target_step {t s t' : Config} (held : world t.2 s.2)
    (step : PrimStep (Entry.Allocation.Head target) t.1 t.2 t'.1 t'.2 [])
    (later : Relates target source world observe t' s) :
    Relates target source world observe t s := by
  obtain ⟨rank, next⟩ := later
  refine ⟨rank + 1, moving held ⟨t', allocation_step step⟩ ?_⟩
  intro out actual
  have same : t' = out := Entry.Scheduled.primitive_unique step actual
  exact ⟨0, rank, s, ⟨rfl, rfl⟩, fun _ => Nat.lt_succ_self _, same ▸ next⟩

theorem source_step {t s s' : Config} (held : world t.2 s.2)
    (step : Edge source s s') (later : Relates target source world observe t s') :
    Relates target source world observe t s := by
  obtain ⟨rank, sim, member⟩ := later
  refine ⟨rank, insert held ?_ (sim.ready member) ?_⟩
  · intro v returned
    obtain ⟨w, count, state, trace, kept, seen⟩ := sim.finish member returned
    exact ⟨w, count + 1, state, ⟨s'.1, s'.2, step, trace⟩, kept, seen⟩
  · intro out actual
    obtain ⟨count, rank', next, trace, _, remains⟩ := sim.advance member actual
    exact ⟨count + 1, rank', next, ⟨s'.1, s'.2, step, trace⟩, nofun, sim, remains⟩

theorem prepend {headT headS : Source.HeadRelation}
    (liftT : ∀ {a b t s}, PrimStep headT a t b s [] → PrimStep (Entry.Scheduled.Head target) a t b s [])
    (liftS : ∀ {a b t s}, PrimStep headS a t b s [] → PrimStep (Entry.Scheduled.Head source) a t b s [])
    (unique : ∀ {a b c t s u}, PrimStep headT a t b s [] →
      PrimStep (Entry.Scheduled.Head target) a t c u [] → (b, s) = (c, u))
    {ft fs : Config}
    (during : ∀ {n a b t s}, Steps headT n a t ft.1 ft.2 → Steps headS n b s fs.1 fs.2 → world t s)
    (finish : Relates target source world observe ft fs)
    {n : Nat} {t s : Config} (left : Steps headT n t.1 t.2 ft.1 ft.2)
    (right : Steps headS n s.1 s.2 fs.1 fs.2) :
    Relates target source world observe t s := by
  induction n generalizing t s with
  | zero =>
    have atT : t = ft := Prod.ext left.1 left.2
    have atS : s = fs := Prod.ext right.1 right.2
    exact atT.symm ▸ atS.symm ▸ finish
  | succ n ih =>
    have world := during left right
    obtain ⟨a, t', stepT, tailT⟩ := left
    obtain ⟨b, s', stepS, tailS⟩ := right
    obtain ⟨rank, later⟩ := ih (t := (a, t')) (s := (b, s')) tailT tailS
    refine ⟨rank, moving world ⟨(a, t'), liftT stepT⟩ ?_⟩
    intro out actual
    have same : (a, t') = out := unique stepT actual
    exact ⟨1, rank, (b, s'), ⟨b, s', liftS stepS, rfl, rfl⟩, nofun, same ▸ later⟩

theorem widen {inner : World} {t s : Config} (includes : ∀ {t s}, inner t s → world t s)
    (related : Relates target source inner observe t s) : Relates target source world observe t s := by
  obtain ⟨rank, sim, seed⟩ := related
  let lifted : Simulation target source world observe := {
    related := sim.related
    state := fun h => includes (sim.state h)
    finish := by
      intro _ _ _ _ h returns
      obtain ⟨w, count, state, trace, kept, seen⟩ := sim.finish h returns
      exact ⟨w, count, state, trace, includes kept, seen⟩
    ready := sim.ready
    advance := sim.advance }
  exact ⟨rank, lifted, seed⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
