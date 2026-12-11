module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
public import Silmaril.Logic.Lem.CrossTarget.Compound.Check

/-! # Comparing source evaluations through the final world of each link -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Proofs
open Core Elaboration CrossTarget.Compound

variable {l r : World} {n m : Nat} {Γ : Ctx n m} {a : Ty n}

theorem transport (t : Term l.frag Γ a) {T : TypeModel} (e : l.types = T) :
    HEq (letI := l.types; t.eval l.runtime) (letI := T; t.eval (l.runtimeAt e)) := by
  cases e; rfl

theorem agree_iff (x : Term l.frag Γ a) (y : Term r.frag Γ a) (eq : l.types = r.types) :
    Agree eq x y ↔ HEq (letI := l.types; x.eval l.runtime) (letI := r.types; y.eval r.runtime) :=
  ⟨fun h => (heq_of_eq (funext fun δ => funext (h δ))).trans (transport y eq.symm).symm,
    fun h δ ρ => congrFun (congrFun (eq_of_heq (h.trans (transport y eq.symm))) δ) ρ⟩

private noncomputable def values (w : World) (s : Sentence w.frag) :=
  letI := w.types; s.body.eval w.runtime

private theorem core_iff (x : Sentence l.frag) (y : Sentence r.frag) (eq : l.types = r.types) :
    Aligned eq x y ↔ telescope x = telescope y ∧ HEq (values l x) (values r y) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨rfl, (agree_iff _ _ eq).mp h⟩
  · rintro ⟨ctx, h⟩
    obtain ⟨_, _, _, a, b, rfl, rfl⟩ := commonContext_iff.mpr ctx
    exact .intro ((agree_iff a b eq).mpr h)

variable {t s : Surface.Target} {ss tt : Sources} {d : Standard.Linked t ss} {f : Standard.Linked s tt}
  {p : Obligation d.development.world} {q : Obligation f.development.world}

private theorem projected (u : Goal d p) : HEq (values _ p.sentence) (Goal.value u) := by
  unfold Obligation.sentence
  rw [← p.body.checked_close]
  refine (transport (p.body.checked.term.map p.extension.hom) (finalWorld d).types_eq).trans ?_
  apply heq_of_eq
  let _ := d.prepared.types
  funext δ ρ
  rw [Term.eval_map, p.extension.runtimeAt_reduct (origin d p).types_eq]
  exact congrFun (Goal.eval u δ) ρ

theorem aligned_iff (u : Goal d p) (v : Goal f q) (eq : d.development.world.types = f.development.world.types) :
    Aligned eq p.sentence q.sentence ↔
      telescope p.sentence = telescope q.sentence ∧ HEq (Goal.value u) (Goal.value v) := by
  rw [core_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => (projected u).symm.trans (h.trans (projected v)), fun h => (projected u).trans (h.trans (projected v).symm)⟩

variable {path path' : Key} {sig : Elaboration.Signature}

private theorem transportSym {S : Scheme} (w : World) {T : TypeModel} (e : w.types = T) (x : w.frag.Const S) :
    HEq (w.runtime S x) (w.runtimeAt e S x) := by cases e; rfl

private theorem public_eq (u : Certificate d path sig) :
    HEq (d.development.world.runtime sig.scheme u.value.symbol) (denote u) :=
  (transportSym _ d.development.files.extension.types_eq _).trans (heq_of_eq (funext (denotes u)))

private theorem registered_iff {k} {S : Scheme} {x : l.frag.Const S} {y : r.frag.Const S}
    (left : l.lookup k = some ⟨S, x⟩) (right : r.lookup k = some ⟨S, y⟩) :
    Nonempty (Registered l r k) ↔ HEq (l.runtime S x) (r.runtime S y) := by
  constructor
  · rintro ⟨⟨⟨s, a, b, e⟩, ha, hb⟩⟩
    have aa := Option.some.inj (left.symm.trans ha)
    have bb := Option.some.inj (right.symm.trans hb)
    cases aa; cases bb
    exact e
  · exact fun eq => ⟨⟨⟨S, x, y, eq⟩, left, right⟩⟩

theorem registered_iff_denote (u : Certificate d path sig) (v : Certificate f path' sig)
    (key : u.value.key = v.value.key) :
    Nonempty (Registered d.development.world f.development.world u.value.key) ↔ HEq (denote u) (denote v) := by
  rw [registered_iff u.value.found (key.symm ▸ v.value.found)]
  exact ⟨fun h => (public_eq u).symm.trans (h.trans (public_eq v)),
    fun h => (public_eq u).trans (h.trans (public_eq v).symm)⟩

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Proofs
