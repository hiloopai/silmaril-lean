module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Recovery
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Reduction
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Public

namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
open Core Elaboration
open Indreln.Source.Adapter (Represents)

variable {t : Surface.Target} {p : Standard.Prepared t} {fs : List Surface.File}
  {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)

private theorem occurs {d : Surface.Decl} {ds : List Surface.Decl} (mem : d ∈ ds) (k : Elaboration.Key) :
    Occurs d.val k ds k := by
  induction ds with
  | nil => cases mem
  | cons _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head
    · exact .tail (ih mem)

private theorem foreign {v s d pub u} (h : (policy t).declaration v s d pub u) :
    request s d := h.choose_spec.choose.site

public theorem owns (p : Standard.Prepared t) : Nominal.Mutual.Written.Owns p.groups (rules p) := by
  apply Nominal.Mutual.Written.Owns.union _ (.adapter p)
  intro _ _ _ _ _ _ _ _
  exact ⟨fun h => Bool.noConfusion (foreign h), fun _ bad => bad.elim⟩

public theorem constructors : Standard.Variant.Exported b.world (schema a.old) := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp a.declared
  simp only [Standard.Variant.declares, Bool.and_eq_true] at ok
  have path := ok.1
  rcases hm : moduleName f with _ | m <;> rw [hm] at path
  · cases path
  change (["Out10"] == [m]) = true at path
  obtain ⟨⟨l, node⟩, hd, name⟩ := List.any_eq_true.mp ok.2
  dsimp only at name
  split at name
  next x ps r cs =>
    have orig : InSources fs ["Out10"] (.types [⟨x, ps, r, .variant cs⟩]) :=
      ⟨f, hf, m, hm, (eq_of_beq path).symm ▸ occurs hd [m]⟩
    obtain ⟨s, span, pub, hk, valid, w, job, ext, _⟩ := b.adapted orig rfl rfl
    obtain ⟨q, hr, hj⟩ := job.justified
    have rule : some (rules p) = some q :=
      b.files.extension.rules_eq.symm.trans (ext.rules_eq.trans (job.extension.rules_eq.trans hr))
    cases Option.some.inj rule
    have base : p.rules.declaration w.frame s ⟨span, .types [⟨x, ps, r, .variant cs⟩]⟩ pub job.world.frame ∨
        ∃ args, p.rules.declarationStep w.frame s ⟨span, .types [⟨x, ps, r, .variant cs⟩]⟩ pub job.world.frame args := by
      rcases hj with ((bad | bad | h) | ⟨args, bad | bad | h, _⟩)
      · cases foreign bad
      · contradiction
      · exact .inl h
      · contradiction
      · obtain ⟨layout, _⟩ := bad; obtain ⟨_, impossible, _⟩ := layout.site; cases impossible
      · exact .inr ⟨args, h⟩
    have dt := p.datatypeDecl base (by intro y c eq decl; cases List.singleton_inj.mp eq; cases decl)
      (by rw [hk]; simp)
    obtain ⟨_, _, _, shape, o, eq, meaning⟩ := Datatype.Adapter.Declaration.after ext dt
    cases Surface.DeclNode.types.inj shape
    have localDecl : Datatype.Adapter.Declared p.groups b.world ["Out10"] [⟨x, ps, r, .variant cs⟩] :=
      ⟨s, hk, o, eq ▸ valid, meaning⟩
    obtain ⟨h, exp⟩ := localDecl.regular (S := schema a.old) (eq_of_beq name).symm a.unique
    exact ⟨h, exp⟩
  next => cases name

private theorem apart (w : World) (o : Old) (g : Standard.Variant.Exported w (schema o)) : Apart w.frame := by
  let _ := w.types
  intro z found
  let h := g.layout
  let var := h.make Datatype.Adapter.anchor Fin.elim0 (0 : Fin 1) (0 : Fin 3)
    (fun j => (((group o).args Datatype.Adapter.anchor 0 (0 : Fin 3) j).denote Fin.elim0).point)
  refine ⟨var, fun u v => ?_⟩
  let args : Fin 2 → Value w.types := fun j => if j = 0 then u else v
  have law := g.atSymbol (i := (0 : Fin 1)) (c := (2 : Fin 3)) (x := "T_app") rfl rfl found Fin.elim0 args
  change w.runtime _ z Fin.elim0 u v = _ at law
  change var ≠ w.runtime _ z Fin.elim0 u v
  rw [law]
  exact h.make_disjoint _ _ (0 : Fin 1) (0 : Fin 3) _ (2 : Fin 3) (by exact (by decide : (0 : Fin 3) ≠ 2)) args

private theorem pull {w v : World} (f : Extension w v) (ok : Apart v.frame) : Apart w.frame := by
  intro z hk
  have key := f.lookup hk
  have val : ∀ {T} (e : v.types = T), Miss T (v.runtimeAt e _ (f.hom _ z) Fin.elim0) := by
    intro T e
    cases e
    exact ok _ key
  exact (congrArg (fun M : @Model w.types w.frag => Miss w.types (M _ z Fin.elim0))
    f.runtime_reduct).mp (val f.types_eq)

private theorem preserved {w v u s ms rs} (g : Group w s ms rs) (ext : Extension u v)
    (h : Represents g u.frame) : Represents g v.frame := by
  obtain ⟨ht, f, he, hi, hk⟩ := h
  have hr := ext.runtimeAt_reduct ht
  refine ⟨ext.types_eq.trans ht, f.comp ext.hom, ?_, ?_, fun c => ext.lookup (hk c)⟩
  · exact (congrArg (@Model.reduct w.types _ _ (Hom.left.comp f)) hr).trans he
  · exact (congrArg (fun M => Indreln.Source.Adapter.Interprets g
      (@Model.reduct w.types _ _ (Hom.right.comp f) M)) hr).mpr hi

include a in
public theorem no_selector (z : Symbols b.world) : NoTotal (block z) :=
  no_total z (apart _ _ (constructors a))

public theorem justified (p : Standard.Prepared t) {w v : World} {s d pub ts ms rs}
    (hr : w.rules = some (rules p)) (src : d.val = .relations ts ms rs)
    (metadata : pub.metadata = ["eval"]) (origin : Reconstruction.Authorized w v s d pub) :
    Justified t w.frame s d pub v.frame := by
  obtain ⟨r, on, hj⟩ := origin
  cases Option.some.inj (on.symm.trans hr)
  obtain ⟨span, node⟩ := d
  cases src
  have base := (Nominal.Mutual.Written.ownsRelations (P := p.groups) (want := fun _ => true)).union p.ownsRelations rfl
  have excluded : ¬ Indreln.Source.Adapter.Justified t w.frame s ⟨span, .relations ts ms rs⟩ pub v.frame := by
    rintro ⟨_, _, _, _, publication, _⟩
    cases metadata.symm.trans (congrArg Publication.metadata publication)
  rcases hj with ((yes | h) | ⟨_, bad | h, _⟩)
  · exact yes
  · exact (excluded (base _ _ _ _ _ _ _ _ (.inl h))).elim
  · contradiction
  · exact (excluded (base _ _ _ _ _ _ _ _ (.inr ⟨_, h⟩))).elim

include a in
public theorem before_no_total {w v : World} {s d} (e : Evidence t v s d) (same : w.frame = v.frame)
    (f : Extension w b.world) :
    NoTotal (Indreln.Source.Comparison.reindex e.sourceRules.profile e.original.group.linked.block) := by
  rw [e.sourceRules.clauses]
  apply no_total
  rw [← same]
  exact pull f (apart _ _ (constructors a))

public theorem realized : a.Realized ∧ ∀ z : Symbols b.world, ∃ r : Named b.world "reduce" reduction, Exact z r := by
  obtain ⟨w, job, ext, _⟩ := b.installed a.job
  have hr := (job.extension.comp ext).rules_eq.symm.trans b.files.extension.rules_eq
  have exceptional : Justified t w.frame a.scope a.decl a.pub job.world.frame :=
    justified p hr rfl a.metadata job.justified
  obtain ⟨v, e, Y, before, _, ok, after⟩ := exceptional
  have localRep : Represents e.witnesses.group.linked job.world.frame := by
    rw [after]
    refine ⟨rfl, Hom.id _, rfl, ok, fun c => ?_⟩
    simp only [Indreln.Source.Adapter.frame, World.frame, World.batch,
      Indreln.Source.Adapter.lookup_exact _ e.witnesses.advertised c]
    rfl
  have rep := preserved _ ext localRep
  exact ⟨⟨v, e, rep, before_no_total a e before (job.extension.comp ext)⟩, named e rep (job.extension.comp ext) before⟩

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
