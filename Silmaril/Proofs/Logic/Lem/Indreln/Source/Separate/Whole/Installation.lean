module

public import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Whole.Evaluation

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
open Core Development Reconstruction
open Elaboration (Frame World Extension)
open Source.Coverage (ClauseTrees locate transport)

variable {w v : World} {t : Surface.Target} {f : Family} {T : TypeModel} {C : f.Codec T}
  {e : Extension w v} {s d p} (a : Evidence t C e s d p)

private theorem col {x y : Frame} {ns cs} (eq : x = y) (ts : ClauseTrees x ns cs) (j : Source.Coverage.Slot cs) :
    let us : ClauseTrees y ns cs := eq ▸ ts
    (us j).1 = (ts j).1 ∧ HEq (us j).2 (ts j).2 := by cases eq; exact ⟨rfl, HEq.rfl⟩

theorem tree_at (i : Fin (Whole.operands d.val).length) :
    let x := a.installation
    let u := a.group.trees (locate a.original i)
    x.plan i = .single u.1 ∧ HEq (x.trees i ()) u.2 := by
  obtain ⟨ctx, tr⟩ := col a.same.symm a.group.trees (locate a.original i)
  exact ⟨congrArg Whole.Family.single ctx, (a.trees.operand a.original i ()).trans tr⟩

theorem member_slot (j : Fin a.members.length) :
    ∃ i k, locate a.original i = ⟨k, none⟩ ∧ (a.group.clause k).head.rel = a.group.current j := by
  obtain ⟨k, eq⟩ := List.mem_ofFn.mp (a.group.fits j).2.2.2.2.2
  obtain ⟨i, hit⟩ := (Source.Coverage.locate_bijective a.original).2 ⟨k, none⟩
  exact ⟨i, k, hit, eq⟩

private def ops (x : Frame) : Prop :=
  letI := x.types
  x.runtime.reduct x.data = Data.model ∧ x.runtime.reduct x.lists = Lists.model

theorem laws : Mapped.Laws (c := f.ctx a.prev s a.members) (Mapped.runtimeMeaning (f.ctx a.prev s a.members)) := by
  have on : w.rules.isSome := by
    have := a.active
    cases h : w.rules <;> simp_all
  have hw : ops w.frame := ⟨w.dataLaw on, w.listsLaw on⟩
  have ok : ops a.prev.frame := a.same ▸ hw
  let _ := a.prev.types
  exact ⟨ok.1, ok.2, Expression.Installed.realizes _ _⟩

private theorem earlier {x y : Frame} (h : x = y) :
    @Model.reduct x.types _ _ (transport h) (y.runtimeAt (congrArg Frame.types h.symm)) = x.runtime := by
  cases h; rfl

private theorem move {F : Fragment} {U V : TypeModel} (h : U = V) (M : @Model U F) :
    Interpretation.mk U M = Interpretation.mk V (h ▸ M) := by cases h; rfl

theorem reduct {z : World} (tail : Extension v z) :
    (runtime z).reduct (a.embed.comp tail.hom) = join (runtime a.prev) (a.group.model a.codec a.full) := by
  let _ := a.prev.types
  have ht := congrArg Frame.types a.same
  have hv := e.types_eq.trans ht
  have hz := tail.types_eq.trans hv
  have eq := congrArg (Interpretation.reduct (a.embed.comp tail.hom)) (move hz z.runtime)
  refine eq.trans (congrArg (Interpretation.mk a.prev.types) ?_)
  refine (congrArg (Model.reduct a.embed) (tail.runtimeAt_reduct hv)).trans ?_
  have old := (congrArg (Model.reduct (transport a.same.symm)) (e.runtimeAt_reduct ht)).trans (earlier a.same.symm)
  have new := a.represents.choose_spec.choose_spec.1
  funext ty c
  cases c with
  | inl x => exact congrFun (congrFun old ty) x
  | inr x => exact congrFun (congrFun new ty) (.inr x)

theorem specified : specification a.group a.codec (runtime a.prev) (a.group.model a.codec a.full) := by
  have ok := laws a
  exact ⟨rfl, ok.data, ok.lists, fun _ _ => rfl, fun _ => ⟨ok.data, ok.lists, rfl, rfl, fun _ _ _ h => h⟩,
    assigned a.group a.codec a.full ok⟩

theorem designated : realizes a (runtime v) := by
  have eq : (runtime v).reduct a.embed = join (runtime a.prev) (a.group.model a.codec a.full) :=
    reduct a (.id v)
  unfold realizes
  rw [eq]
  exact (admitted_primitives _ _ _).mpr (specified a)

theorem aligned (active : w.rules.map Elaboration.Rules.target = some t) :
    Nonempty (Evidence t C e s d p) ↔ (policy t C).declaration w.frame s d p v.frame := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.targets, a.members, a.clauses, a.prev, a.carriers, a.group, a.full, a.original,
      a.selected, a.same, a.published, a.advertised, a.represents⟩
  · rintro ⟨ts, rs, cs, prev, ht, g, Q, src, sel, same, pub, ad, rep⟩
    exact ⟨⟨active, ts, rs, cs, src, sel, pub, prev, same, ht, g, ad, Q, rep⟩⟩

theorem issued {r span ts rs cs} (inc : (policy t C).Included r) (hr : w.rules = some r) (ht : w.types = T)
    (hook : Elaboration.GroupExpressionHook w) (Q : Adapter.Full w.types) (hints : Surface.Rule → Option Surface.Ty)
    (j : Elaboration.Installation w s ⟨span, .relations ts rs cs⟩ p)
    (ok : install C inc hr ht s ⟨span, .relations ts rs cs⟩ p hook Q hints = .ok j) :
    installs j.extension = true ∧ Nonempty (Evidence t C j.extension s ⟨span, .relations ts rs cs⟩ p) := by
  have active : w.rules.map Elaboration.Rules.target = some t := by rw [hr, Option.map_some, ← inc.1]; rfl
  cases hg : check f w s rs cs span hook hints with
  | error h => simp [install, hg, Except.bind] at ok
  | ok g =>
    simp only [install, hg, Except.bind] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨rfl, ⟨⟨active, ts, rs, cs, rfl, h.1, h.2.1, w, rfl, ht, g, h.2.2.1, Q,
        g.represents_install _ Q h.2.2.1⟩⟩⟩
    · contradiction

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
