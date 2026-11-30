module

public import Silmaril.Semantics.ModuleTranslation.Defs
public import Silmaril.Semantics.Function.Thms
public import Silmaril.Semantics.Operational.Policy.Thms

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.Proofs

open CategoryTheory BodyFamily Operational

universe u v w x y z

variable {Sig : Type u} {B C D E B' C' B'' C'' : BodyFamily.{u,v} Sig}

theorem inl_desc (r : B ⟶ D) (q : C ⟶ D) : inl B C ≫ desc r q = r := by
  funext s
  apply Set.ext
  rintro ⟨b, d⟩
  change (∃ mid, Sum.inl b = mid ∧ (mid, d) ∈ desc r q s) ↔ (b, d) ∈ r s
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨.inl b, rfl, h⟩⟩

theorem inr_desc (r : B ⟶ D) (q : C ⟶ D) : inr B C ≫ desc r q = q := by
  funext s
  apply Set.ext
  rintro ⟨c, d⟩
  change (∃ mid, Sum.inr c = mid ∧ (mid, d) ∈ desc r q s) ↔ (c, d) ∈ q s
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨.inr c, rfl, h⟩⟩

theorem tagged_ext {r q : tagged B C ⟶ D}
    (left : inl B C ≫ r = inl B C ≫ q) (right : inr B C ≫ r = inr B C ≫ q) : r = q := by
  funext s
  apply Set.ext
  rintro ⟨b | c, d⟩
  · have h := Set.ext_iff.mp (congrFun left s) (b, d)
    change (∃ mid, Sum.inl b = mid ∧ (mid, d) ∈ r s) ↔
      (∃ mid, Sum.inl b = mid ∧ (mid, d) ∈ q s) at h
    change (Sum.inl b, d) ∈ r s ↔ (Sum.inl b, d) ∈ q s
    simpa only [exists_eq_left'] using h
  · have h := Set.ext_iff.mp (congrFun right s) (c, d)
    change (∃ mid, Sum.inr c = mid ∧ (mid, d) ∈ r s) ↔
      (∃ mid, Sum.inr c = mid ∧ (mid, d) ∈ q s) at h
    change (Sum.inr c, d) ∈ r s ↔ (Sum.inr c, d) ∈ q s
    simpa only [exists_eq_left'] using h

theorem taggedMap_comp (r : B ⟶ B') (q : C ⟶ C') (r' : B' ⟶ B'') (q' : C' ⟶ C'') :
    taggedMap (r ≫ r') (q ≫ q') = taggedMap r q ≫ taggedMap r' q' := by
  apply tagged_ext
  · rw [← Category.assoc (inl B C) (taggedMap r q)]
    simp only [taggedMap, inl_desc, Category.assoc]
  · rw [← Category.assoc (inr B C) (taggedMap r q)]
    simp only [taggedMap, inr_desc, Category.assoc]

theorem taggedMap_mono {r r' : B ⟶ B'} {q q' : C ⟶ C'} (hr : r ≤ r') (hq : q ≤ q') :
    taggedMap r q ≤ taggedMap r' q' := by
  intro s
  rintro ⟨b | c, out⟩
  · rintro ⟨mid, h, hOut⟩
    exact ⟨mid, hr s h, hOut⟩
  · rintro ⟨mid, h, hOut⟩
    exact ⟨mid, hq s h, hOut⟩

theorem taggedMap_graph (f : ∀ s, B s → B' s) (g : ∀ s, C s → C' s) :
    taggedMap (graph f) (graph g) = graph (fun s => Sum.map (f s) (g s)) := by
  funext s
  apply Set.ext
  rintro ⟨b | c, out⟩
  · change (∃ mid, f s b = mid ∧ Sum.inl mid = out) ↔ Sum.inl (f s b) = out
    simp
  · change (∃ mid, g s c = mid ∧ Sum.inr mid = out) ↔ Sum.inr (g s c) = out
    simp

variable {Ty : Type x} {ABI Contract : Type w} {I J : Interface Ty Sig ABI Contract}

theorem module_rel_id : Module.rel (𝟙 B) I = SetRel.id := by
  apply Set.ext
  rintro ⟨source, target⟩
  change (∀ f, source.body f = target.body f) ↔ source = target
  constructor
  · cases source
    cases target
    intro h
    congr
    exact funext h
  · rintro rfl f
    rfl

theorem module_rel_comp (r : B ⟶ C) (q : C ⟶ D) :
    Module.rel (r ≫ q) I = (Module.rel r I).comp (Module.rel q I) := by
  apply Set.ext
  rintro ⟨source, target⟩
  change (∀ f, ∃ mid, (source.body f, mid) ∈ r (I.signature f) ∧
    (mid, target.body f) ∈ q (I.signature f)) ↔
    ∃ mid : Module I C, (source, mid) ∈ Module.rel r I ∧ (mid, target) ∈ Module.rel q I
  constructor
  · intro witnessed
    choose body h₁ h₂ using witnessed
    exact ⟨⟨body⟩, h₁, h₂⟩
  · rintro ⟨mid, h₁, h₂⟩ f
    exact ⟨mid.body f, h₁ f, h₂ f⟩

variable {S : Type y} {T : Type z} {Obs : Type*}
  {src : HasOpSem (Module I B) S Obs} {dst : HasOpSem (Module J C) T Obs}
  {a : Alignment I J} {r : B ⟶ C} {source : Module I B} {target : Module J C}
  {g : Graph.RelGraph I.Node} {root : I.Def} {seen : Set I.Node}

theorem execution_sim (cert : a.Checked r source target g root seen)
    (run : Execution a r source target src dst g root) :
    OpSim src.semantics dst.semantics (fun s t => run.related s t ∧ run.active s ∈ seen) where
  step {_ _ _} related step := by
    obtain ⟨next, path, hNext⟩ := run.step (cert.rows _ related.2) related.1 step
    have reach := (Function.reachable_iff_mem cert.reach _).mpr related.2
    have nextSeen := (Function.reachable_iff_mem cert.reach _).mp (reach.trans (run.covers step))
    exact ⟨next, path, hNext, nextSeen⟩
  observe {_ _ _} related obs := run.observe (cert.rows _ related.2) related.1 obs
  ub {_ _} related bad := run.ub (cert.rows _ related.2) related.1 bad

theorem execution_may (cert : a.Checked r source target g root seen)
    (run : Execution a r source target src dst g root) {o : Outcome Obs} :
    src.May source o → dst.May target o := by
  rintro ⟨s, hEntry, observed⟩
  obtain ⟨hRoot, t, hTarget, hRel⟩ := run.entry hEntry
  exact ⟨t, hTarget, (execution_sim cert run).may ⟨hRel, hRoot.symm ▸ cert.reach.root_mem⟩ observed⟩

theorem execution_ubReachable (cert : a.Checked r source target g root seen)
    (run : Execution a r source target src dst g root) :
    src.UBReachable source → dst.UBReachable target := by
  rintro ⟨s, hEntry, bad⟩
  obtain ⟨hRoot, t, hTarget, hRel⟩ := run.entry hEntry
  exact ⟨t, hTarget, (execution_sim cert run).ubReachable ⟨hRel, hRoot.symm ▸ cert.reach.root_mem⟩ bad⟩

end Silmaril.Semantics.ModuleTranslation.Proofs
