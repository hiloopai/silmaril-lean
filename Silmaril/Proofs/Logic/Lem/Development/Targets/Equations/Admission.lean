module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs

namespace Silmaril.Logic.Lem.Development.Target
open Core Standard.VerifiedTargets
open Elaboration (Build Extension Key World)
open Silmaril.Inst (Comorphism)

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Comorphism Core.institution B}
  (E : EquationCompiler c) {w z : World}

namespace Proofs

private theorem add_iff {s} (t : Elaboration.Body w.frag s)
    (M : Interpretation (w.frag.sum (Elaboration.single s))) :
    M ∈ (definitions (Elaboration.define t)).admitted ↔
      Lem.ToHOL.family.holds M (definition (Elaboration.define t) s .fresh) := by
  refine ⟨fun h => h.2 _ ⟨s, .fresh, rfl⟩, fun h => ⟨Set.mem_univ _, ?_⟩⟩
  rintro _ ⟨_, ⟨⟩, rfl⟩
  exact h

private theorem mapped {F G : Fragment} (f : Hom F G) (N : B.Mod (c.sig G))
    {n d} {Γ : Ctx n d} {a} (x y : Term F Γ a) :
    (B.I.obj (c.sig G)).Sat N (E.emit (x.map f) (y.map f)) ↔
      Lem.ToHOL.family.holds ((c.mod G N).reduct f) (Lem.ToHOL.equation x y) := by
  rw [E.sat, Lem.ToHOL.equation_map]
  exact Lem.ToHOL.family.plain.sat_map f _ _

private theorem into_iff {G : Fragment} (P : InstallPolicy) (e : Extension w z)
    (C : Contract w.frag) (f : Hom z.frag G) (N : B.Mod (c.sig G)) :
    ((c.mod G N).reduct f) ∈ (follow P e C).admitted ↔
      ((c.mod G N).reduct (e.hom.comp f)) ∈ C.admitted ∧
      installations P e ((c.mod G N).reduct f) ∧
      ∀ row ∈ E.equationsInto e f, (B.I.obj (c.sig G)).Sat N row.2 := by
  induction e with
  | id | note | replace =>
    simp only [follow, installations, EquationCompiler.equationsInto, Compilation.equationsInto, List.not_mem_nil, false_implies,
      implies_true, and_true]; rfl
  | install w p enabled =>
    simp only [follow, installations, EquationCompiler.equationsInto, Compilation.equationsInto, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact Set.ext_iff.mp (C.admitted_extend Hom.left (P p)) _
  | add w k s t fresh group =>
    simp only [follow, installations, true_and, EquationCompiler.equationsInto, Compilation.equationsInto, List.forall_mem_singleton]
    refine (Set.ext_iff.mp (C.admitted_extend Hom.left (definitions (Elaboration.define t))) _).trans ?_
    exact and_congr Iff.rfl ((add_iff t _).trans (mapped E f N _ _).symm)
  | comp a b ih jh =>
    simp only [follow, installations, EquationCompiler.equationsInto, Compilation.equationsInto, List.forall_mem_append]
    rw [jh, ih]
    exact ⟨fun ⟨⟨imp, ia, da⟩, ib, db⟩ => ⟨imp, ⟨ia, ib⟩, da, db⟩,
      fun ⟨imp, ⟨ia, ib⟩, da, db⟩ => ⟨⟨imp, ia, da⟩, ib, db⟩⟩

variable (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag) (N : B.Mod (c.sig z.frag))

public theorem follow_iff :
    c.mod z.frag N ∈ (follow P e C).admitted ↔
      (c.mod z.frag N).reduct e.hom ∈ C.admitted ∧ installations P e (c.mod z.frag N) ∧ E.Solves e N :=
  into_iff E P e C (.id _) N

private abbrev free (F : Fragment) : Contract F := ⟨Set.univ, ∅⟩
private abbrev unrestricted : InstallPolicy := fun _ => free _

private theorem installations_free (M : Interpretation z.frag) : installations unrestricted e M := by
  induction e with
  | id | note | replace | add => trivial
  | install => exact ⟨Set.mem_univ _, fun _ h => h.elim⟩
  | comp a b ih jh => exact ⟨ih _, jh _⟩

private theorem free_iff {G} (f : Hom z.frag G) (X : B.Mod (c.sig G)) :
    (∀ row ∈ E.equationsInto e f, (B.I.obj (c.sig G)).Sat X row.2) ↔
      (c.mod G X).reduct f ∈ (follow unrestricted e (free _)).admitted := by
  rw [into_iff E]; exact ⟨fun eqs => ⟨⟨Set.mem_univ _, fun _ h => h.elim⟩, installations_free e _, eqs⟩,
    fun h => h.2.2⟩

public theorem solves_iff :
    E.Solves e N ↔ restore e ((c.mod z.frag N).reduct (includeImports e)) = c.mod z.frag N := by
  refine (free_iff E e (.id _) N).trans ?_
  exact ⟨fun h => restore_reduct e h,
    fun h => h ▸ (restore_free e ((c.mod z.frag N).reduct (includeImports e))).1⟩

public theorem residual_equation_iff (hs : E.Solves e N) {n d} {Γ : Ctx n d} {a}
    (x y : Term z.frag Γ a) :
    let I := (c.mod z.frag N).reduct (includeImports e)
    letI := I.types
    (B.I.obj (c.sig z.frag)).Sat N (E.emit x y) ↔
      ∀ δ ρ, (residual e x).eval I.terms δ ρ = (residual e y).eval I.terms δ ρ := by
  have adm := (free_iff E e (.id _) N).mp hs
  refine ((E.sat N x y).trans (Lem.ToHOL.equation_holds_iff _ _ _)).trans ?_
  exact forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg₂ Eq (residual_eval e adm x δ ρ).symm (residual_eval e adm y δ ρ).symm)

public theorem reduct_iff {G} (f : Hom z.frag G) (X : B.Mod (c.sig G)) :
    E.Solves e ((B.I.map (c.Φ.map f)).mod.obj X) ↔
      ∀ row ∈ E.equationsInto e f, (B.I.obj (c.sig G)).Sat X row.2 := by
  rw [EquationCompiler.Solves, EquationCompiler.equations, free_iff, free_iff]
  have eq := congrArg (fun d : Institution.Corridor (Core.plain.room z.frag) (B.I.obj (c.sig G)) => d.mod.obj X)
    (c.ρ.naturality f)
  exact iff_of_eq (congrArg (· ∈ (follow unrestricted e (free _)).admitted) eq.symm)

public theorem solves_append {t reg fs gs} (a : Build t reg w fs) (b : Build t a.exports a.world gs)
    (X : B.Mod (c.sig b.world.frag)) :
    E.Solves (a.append b).files.extension X ↔
      E.Solves a.files.extension ((B.I.map (c.Φ.map b.files.extension.hom)).mod.obj X) ∧
        E.Solves b.files.extension X := by
  have h := append_contract unrestricted (free w.frag) a b
  change follow unrestricted (a.append b).files.extension (free _) =
    follow unrestricted b.files.extension (follow unrestricted a.files.extension (free _)) at h
  rw [reduct_iff E, free_iff E]
  refine (free_iff E (a.append b).files.extension (.id _) X).trans ?_
  rw [h]
  refine (follow_iff E unrestricted b.files.extension _ X).trans ?_
  exact and_congr Iff.rfl (and_iff_right (installations_free b.files.extension _))

public theorem admitted_iff :
    c.mod z.frag N ∈ (follow P e C).admitted ↔
      E.Solves e N ∧ permitted P e C ((c.mod z.frag N).reduct (includeImports e)) := by
  rw [follow_iff E]; unfold permitted
  constructor
  · rintro ⟨base, inst, eqs⟩
    rw [(solves_iff E e N).mp eqs]
    exact ⟨eqs, base, inst⟩
  · rintro ⟨eqs, h⟩
    rw [(solves_iff E e N).mp eqs] at h
    exact ⟨h.1, h.2, eqs⟩

public theorem permitted_iff (I : Interpretation (Imports e)) :
    permitted P e C I ↔ restore e I ∈ (follow P e C).admitted := by
  have hs : hol.Solves e (restore e I) := (free_iff hol e (.id _) _).mpr (restore_free e I).1
  exact ⟨fun h => (follow_iff hol P e C _).mpr ⟨h.1, h.2, hs⟩,
    fun h => let h := (follow_iff hol P e C _).mp h; ⟨h.1, h.2.1⟩⟩

public theorem no_install (ok : installs e = false) (M : Interpretation z.frag) : installations P e M := by
  induction e with
  | id | note | replace | add => trivial
  | install => cases ok
  | comp a b ih jh =>
    obtain ⟨p, q⟩ := Bool.or_eq_false_iff.mp ok
    exact ⟨ih p _, jh q _⟩

public theorem pins_iff (M : Interpretation z.frag) (hm : M ∈ (follow P e C).admitted) :
    c.mod z.frag N = M ↔
      E.Solves e N ∧ (c.mod z.frag N).reduct (includeImports e) = M.reduct (includeImports e) := by
  rw [solves_iff E e N]
  constructor
  · intro eq; rw [eq]; exact ⟨restore_reduct e hm, rfl⟩
  · rintro ⟨reconstructed, inputs⟩
    rw [← reconstructed, inputs, restore_reduct e hm]

public theorem cover_inputs_iff (ps : Set (Sentence z.frag)) (A : Set (B.Sen (c.sig z.frag))) :
    (∀ M : (Signature.mk z (follow P e C)).Model, (∀ p ∈ ps, p.holds M.val) →
      ∃ X ∈ (B.I.obj (c.sig z.frag)).modelsOf A, c.mod _ X = M.val) ↔
    ∀ I : Interpretation (Imports e), permitted P e C I → (∀ p ∈ ps, (reduce e p).holds I) →
      ∃ X ∈ (B.I.obj (c.sig z.frag)).modelsOf A,
        E.Solves e X ∧ (c.mod _ X).reduct (includeImports e) = I := by
  constructor
  · intro cover I hi hp
    have adm := (permitted_iff P e C I).mp hi
    have red := (restore_free e I).2
    obtain ⟨X, facts, h⟩ := cover ⟨restore e I, adm⟩ fun p mem =>
      (holds_iff e adm p).mp (red.symm ▸ hp p mem)
    obtain ⟨hs, hI⟩ := (pins_iff E P e C X _ adm).mp h
    exact ⟨X, facts, hs, hI.trans red⟩
  · intro cover M hp
    have inp := (permitted_iff P e C _).mpr ((restore_reduct e M.property).symm ▸ M.property)
    obtain ⟨X, facts, hs, hI⟩ := cover _ inp fun p mem => (holds_iff e M.property p).mpr (hp p mem)
    exact ⟨X, facts, (pins_iff E P e C X _ M.property).mpr ⟨hs, hI⟩⟩

public theorem entails_iff (cover : c.ModelExpansive) {t reg fs} (b : Build t reg w fs)
    (ps : Set (Sentence b.world.frag)) (q : Sentence b.world.frag) :
    (Development.plain.room (linked b P C)).Entails ps q ↔
      ∀ N : B.Mod (c.sig b.world.frag),
        E.Solves b.files.extension N →
        permitted P b.files.extension C ((c.mod _ N).reduct (includeImports b.files.extension)) →
        (∀ p ∈ ps, (B.I.obj (c.sig b.world.frag)).Sat N (c.sen _ p)) →
        (B.I.obj (c.sig b.world.frag)).Sat N (c.sen _ q) := by
  let sat := (c.ρ.app b.world.frag).sat
  constructor
  · intro h X eqs inp hp
    exact (sat X q).mpr (h ⟨_, (admitted_iff E P _ C X).mpr ⟨eqs, inp⟩⟩
      (fun p mem => (sat X p).mp (hp p mem)))
  · intro h ⟨M, adm⟩ hp
    obtain ⟨X, rfl⟩ := cover _ M
    obtain ⟨eqs, inp⟩ := (admitted_iff E P _ C X).mp adm
    exact (sat X q).mp (h X eqs inp fun p mem => (sat X p).mpr (hp p mem))

include E in
public theorem expands_iff (cover : c.ModelExpansive) (I : Interpretation (Imports e)) :
    (∃ N : Model c ⟨z, follow P e C⟩, (read c N).val.reduct (includeImports e) = I) ↔
      permitted P e C I := by
  constructor
  · rintro ⟨N, rfl⟩
    exact ((admitted_iff E P e C N.val).mp N.property).2
  · intro inp
    obtain ⟨X, h⟩ := cover z.frag (restore e I)
    have adm := (permitted_iff P e C I).mp inp
    have hX := (congrArg (· ∈ (follow P e C).admitted) h).mpr adm
    exact ⟨⟨X, hX⟩, (congrArg (Interpretation.reduct (includeImports e)) h).trans (restore_free e I).2⟩

variable {t reg fs} (b : Build t reg w fs)

public theorem runtime_iff (X : B.Mod (c.sig b.world.frag)) :
    c.mod b.world.frag X = runtime b.world ↔
      E.Solves b.files.extension X ∧
        (c.mod _ X).reduct (includeImports b.files.extension) =
          (runtime b.world).reduct (includeImports b.files.extension) :=
  pins_iff E pinned b.files.extension (fixed w) X _
    ((runtime_admitted b.files.extension _).mpr ⟨rfl, fun _ h => h.elim⟩)

public theorem runtime_goals_at (X : B.Mod (c.sig b.world.frag)) (hs : E.Solves b.files.extension X)
    (hi : (c.mod _ X).reduct (includeImports b.files.extension) =
      (runtime b.world).reduct (includeImports b.files.extension)) :
    (∀ row ∈ goals c b, (B.I.obj (c.sig b.world.frag)).Sat X row.2) ↔
      ∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin) := by
  have h := (runtime_iff E b X).mpr ⟨hs, hi⟩
  rw [goals, List.forall_mem_map]
  exact forall₂_congr fun q _ => ((c.ρ.app _).sat X q.sentence).trans
    ((iff_of_eq (congrArg q.sentence.holds h)).trans (obligation_origin q))

public theorem runtime_goals_iff (cover : c.ModelExpansive) :
    (∀ q ∈ b.obligations, q.body.sentence.holds (runtime q.origin)) ↔
      ∃ X : B.Mod (c.sig b.world.frag), E.Solves b.files.extension X ∧
        (c.mod _ X).reduct (includeImports b.files.extension) =
          (runtime b.world).reduct (includeImports b.files.extension) ∧
        ∀ row ∈ goals c b, (B.I.obj (c.sig b.world.frag)).Sat X row.2 := by
  constructor
  · intro h
    obtain ⟨X, hx⟩ := cover _ (runtime b.world)
    obtain ⟨hs, hi⟩ := (runtime_iff E b X).mp hx
    exact ⟨X, hs, hi, (runtime_goals_at E b X hs hi).mpr h⟩
  · rintro ⟨X, hs, hi, h⟩
    exact (runtime_goals_at E b X hs hi).mp h

end Proofs
end Silmaril.Logic.Lem.Development.Target
