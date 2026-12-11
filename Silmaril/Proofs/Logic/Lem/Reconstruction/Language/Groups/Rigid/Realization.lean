module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Realization

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs} {m : Modes h}
  {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} {I : Inputs D} {A : Valuation D g}
  {B : Valuation D m.publish} {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)}

private theorem point {a : Assignment h D} {Y : Indreln.Relations D (h.sig a.width) a.types}
    (ok : m.Runs xs I A B u a Y) :
    IsLeast {Z | h.Closed u a.width a.types a.dictionaries Z} Y ∧ m.At xs I A B u a := by
  obtain ⟨w, hd, bs, b, e, prog, eq, order, rfl, saved⟩ := ok
  subst D
  refine ⟨eq.least, w, bs, b, e, w.runtime, prog.carriers e.generated, eq, order, fun p => ?_⟩
  obtain ⟨z, same, val⟩ := saved p
  exact ⟨z, same, _, val, prog.generated_value _ _ _⟩

theorem sound (ok : m.Realized xs I A B u) : m.Means xs I A B u := by
  constructor
  · intro v δ
    obtain ⟨table, publicKey, all⟩ := ok v δ
    exact ⟨table, publicKey, fun ds => (point (all ds)).1⟩
  · rintro ⟨v, δ, ds⟩
    obtain ⟨_, _, all⟩ := ok v δ
    exact (point (all ds)).2

theorem observe {v : Store} {ps ls ws Γ ty} (p : Position ms)
    (C : Valuation D v) (saved : m.Saved p B C)
    (r : Qualified.RigidRef v ps ws ls Γ ty) (key : r.key = s.key p.name)
    (δ : TyEnv ps.length) (ρ : @Env _ _ D δ Γ) :
    ∃ a, m.Reads p r δ ρ a ∧ HEq (r.value C.qualified δ ρ) (m.observe p B a) := by
  obtain ⟨k, mark, q, reg, ν, ds, site, args, bound⟩ := r
  change k = _ at key
  subst k
  have eq := Option.some.inj (reg.symm.trans saved.seen)
  subst q
  obtain ⟨n, rfl⟩ := (m.index p).surjective ν
  obtain ⟨rfl, rfl, e, f⟩ := Qualified.RigidSite.mk.inj (site.symm.trans (m.site n p))
  cases eq_of_heq e
  cases eq_of_heq f
  refine ⟨⟨n, δ, args.pull ρ⟩, ⟨rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, heq_of_eq ?_⟩
  unfold Qualified.RigidRef.value Modes.observe
  erw [saved.agrees n]
  rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
