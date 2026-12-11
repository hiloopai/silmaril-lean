module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Thms
import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Proofs
open Core Reconstruction
open Elaboration (Scope Frame World Rules Entry Publication Extension)
variable {w v : World} {s : Scope} {d : Surface.Decl} {p : Publication} {r : Rules}
  (a : Evidence w v s d p) (f : Extension w v)

theorem evidence_iff (h : w.rules = some r) :
    Nonempty (Evidence w v s d p) ↔ Adapter.Justified r.target w.frame s d p v.frame := by
  constructor
  · rintro ⟨x⟩
    cases Option.some.inj (h.symm.trans x.enabled)
    exact ⟨x.prev, x.group, x.assignment, x.same, x.publication, x.advertised, x.meaning, x.after⟩
  · rintro ⟨u, g, Y, same, pub, ha, hi, after⟩
    exact ⟨⟨r, h, u, same, g, pub, ha, Y, hi, after, Syntax.read g.linked⟩⟩

theorem justified {ts ms rs} (on : w.rules = some r) (own : Adapter.OwnsRelations r)
    (src : d.val = .relations ts ms rs) (h : Authorized w v s d p) :
    Adapter.Justified r.target w.frame s d p v.frame := by
  obtain ⟨r', hr, h⟩ := h
  cases Option.some.inj (on.symm.trans hr)
  cases d; cases src
  exact own _ _ _ _ _ _ _ _ (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)

include a in
theorem populated : 0 < (Whole.operands d.val).length := by
  let l := a.group.linked
  have members := l.wf.1
  have covered := l.wf.2.2.2 ⟨0, members⟩
  obtain ⟨_, h, _⟩ := List.mem_map.mp covered
  obtain ⟨k, _⟩ := List.mem_ofFn.mp h
  obtain ⟨i, _⟩ := (locate_bijective a.group.original).2 ⟨k, none⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

private theorem runtime {x y : Frame} (h : x = y) :
    @Model.reduct x.types _ _ (transport h) (y.runtimeAt (congrArg Frame.types h.symm)) = x.runtime := by
  cases h; rfl

private theorem lookup {x y : Frame} (h : x = y) {k c} (found : x.lookup k = some c) :
    y.lookup k = some (c.map (transport h)) := by
  cases h; exact found

theorem batch :
    @Model.reduct a.prev.types _ _ (a.embed f) (v.runtimeAt (congrArg Frame.types a.after)) =
      @Model.sum a.prev.types _ _ a.prev.runtime a.assignment := by
  let _ := a.prev.types
  have before := f.runtimeAt_reduct (congrArg Frame.types a.same)
  have old := (congrArg (Model.reduct (transport a.same.symm)) before).trans (runtime a.same.symm)
  have new := runtime a.after.symm
  funext ty c
  cases c with
  | inl x => exact congrFun (congrFun old ty) x
  | inr x => exact congrFun (congrFun new ty) (.inr x)

theorem names (x : Entry (Adapter.fragment a.group.linked)) :
    v.lookup (s.key (Adapter.spelling a.group.linked x)) = some (x.map (Hom.right.comp (a.embed f))) := by
  have h : (Adapter.frame a.group.linked a.assignment).lookup (s.key (Adapter.spelling a.group.linked x)) =
      some (x.map Hom.right) := by
    simp only [Adapter.frame, World.frame, World.batch, Adapter.lookup_exact _ a.advertised x]
  exact lookup a.after.symm h

theorem source_ready (own : Adapter.OwnsRelations r) {D inputs path ts ms rs}
    (b : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts ms rs)) (on : Elaboration.selected r.target ts) :
    ∃ s span p, let d : Surface.Decl := ⟨span, .relations ts ms rs⟩
      s.path = path ∧ Elaboration.Job.install s d p ∈ b.files.jobs ∧
      ∃ (w : World) (job : Elaboration.CheckedInstallation w s d p) (_ : Extension job.world b.world)
        (x : Whole.Installation contract job.extension s d p), law x := by
  obtain ⟨s, span, pub, pathEq, _, hj⟩ := b.adaptedJob src on rfl
  obtain ⟨w, job, later, _⟩ := b.installed hj
  have enabled : w.rules = some r := (job.extension.comp later).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨a⟩ := (evidence_iff enabled).mpr (justified enabled own rfl job.justified)
  exact ⟨s, span, pub, pathEq, hj, w, job, later, a.installation job.extension, a, rfl⟩

theorem immediate {E ms rs} {b : Linked E w s ms rs} (z : Syntax.Reading b)
    {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)
    (h : Syntax.Meaning (context E w s ms b.ps b.sig) δ) (X : Fact T b.sig δ → Bool) (x : Fact T b.sig δ) :
    Silmaril.Semantics.SOS.immediate (Syntax.ground M δ h z.clauses) (fun y => X y = true) x ↔
      ∃ k ρ, (z.clauses k).premise.tree.denote M δ (Syntax.interpret δ h X) ρ = true ∧
        (z.clauses k).head.fact M δ h ρ = x := by
  constructor
  · rintro ⟨q, ⟨k, ρ, tests, calls, head⟩, hx, hs⟩
    exact ⟨k, ρ, (Syntax.Premise.tree_iff ..).mpr ⟨tests, calls.symm ▸ hs⟩, head.trans hx⟩
  · rintro ⟨k, ρ, hp, hx⟩
    obtain ⟨tests, hs⟩ := (Syntax.Premise.tree_iff ..).mp hp
    exact ⟨⟨_, x⟩, ⟨k, ρ, tests, rfl, hx⟩, rfl, hs⟩

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Proofs
