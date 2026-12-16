module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso CategoryTheory

variable {A : Interface.{0, 0}} {T F Q : Type} {M N : Profile A T F}
    {P : Program (Extension.sum x86Interface A) T Q} {q q' : Q} {m u : Mem}
    {es : List (XEvent T ⊕ F)}

theorem run_eq (all : ∀ t s, M.enabled t s) :
    run M P = P.run M.model.handle M.model.base.env := by
  unfold run
  congr 1
  funext x z y
  cases z <;> simp [Program.run, all]

theorem of_hom (f : M.model ⟶ N.model)
    (gate : ∀ t s, M.enabled t s → N.enabled t (f.base.fn s))
    {s v} (h : Visible.Runs (run M P) (q, s) es (q', v)) :
    Visible.Runs (run N P) (q, f.base.fn s) es (q', f.base.fn v) := by
  have lift {x y zs} (path : (run M P).MTr x zs y) :
      (run N P).MTr (x.1, f.base.fn x.2) zs (y.1, f.base.fn y.2) := by
    induction path with
    | refl => exact .refl
    | @stepL x z v zs y hz _ ih =>
      refine .stepL ?_ ih
      cases z with
      | silent t => exact ⟨⟨hz.1.1, congrArg f.base.fn hz.1.2⟩, gate t _ hz.2⟩
      | env => exact ⟨⟨hz.1.1, f.base.steps hz.1.2⟩, trivial⟩
      | effect t e =>
        obtain ⟨⟨c, r, issue, step⟩, _⟩ := hz
        exact ⟨⟨c, r, issue, Extension.Extended.Hom.handles f step⟩, trivial⟩
  obtain ⟨zs, path, eq⟩ := h
  exact ⟨zs, lift path, eq⟩

theorem replay_of_hom [DecidableEq T] {sync : Edges T F} {p : RaceUB.Policy}
    (f : M.model ⟶ N.model) (start : f.base.fn (M.initial m) = N.initial m)
    (gate : ∀ t s, M.enabled t s → N.enabled t (f.base.fn s))
    (finish : ∀ s u, M.final s u → N.final (f.base.fn s) u) : Replay M N sync p P q m := by
  intro es a s path _
  rw [← start]
  exact ⟨f.base.fn s, of_hom f gate path, fun t => gate t s, finish s⟩

theorem replay_trans [DecidableEq T] {sync : Edges T F} {p : RaceUB.Policy}
    {K : Profile A T F} (f : Replay M N sync p P q m) (g : Replay N K sync p P q m) :
    Replay M K sync p P q m := by
  intro es a s path ok
  obtain ⟨_, path', gate, done⟩ := f path ok
  obtain ⟨v, path'', gate', done'⟩ := g path' ok
  exact ⟨v, path'', fun t ht => gate' t (gate t ht), fun u hu => done' u (done u hu)⟩

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Proofs
