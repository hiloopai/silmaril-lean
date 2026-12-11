module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Defs

namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Proofs
open Core Classes.Reconstruction.Indexed
variable {F : Fragment} {n : Nat} {g h : Goal n} {cmp : F.SymbolEq}

public theorem same {p : Evidence F g} {q : Evidence F h}
    (hg : g = h) (eq : sameTree.go cmp p q) : HEq p q := by
  induction p generalizing h with
  | need a =>
    cases q with
    | need b =>
      have e : a = b := by cases a; cases b; simpa [Requirement.goal, Requirement.at] using hg
      subst b; rfl
    | use => cases eq
  | use r σ ha xs ih =>
    cases q with
    | need => cases eq
    | use s τ hb ys =>
      simp only [sameTree.go] at eq
      split at eq
      next hprof =>
        obtain ⟨hit, sub⟩ := Bool.and_eq_true_iff.mp eq
        have factory := ((cmp _ (hprof ▸ r.factory) s.factory).get hit).down
        have both : r = s := by cases r; cases s; cases hprof; cases factory; rfl
        subst s; subst h
        have args := congrArg Subtype.val (Option.some.inj ((r.match_complete hb).symm.trans (r.match_complete ha)))
        change τ = σ at args
        subst τ
        have ok : xs = ys := funext fun i => eq_of_heq (ih i rfl (of_decide_eq_true sub i))
        rw [ok]
      next => cases eq

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : CrossTarget.Spine t ss}
    {a : CrossTarget.Scheduled.Site d.world} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {f x : Surface.Expr} {b : Ty ps.length} {ys : Final d}
    {c : Call a.before a.prior.context a.scope.visible ps ls Γ f x b}

public theorem retained_iff {ts} (r : Table ys.val ts) : Retained a ys c ↔ ¬ Displaced a c ts := by
  constructor
  · rintro h ⟨i, ks, e, l, old, hr, bad⟩
    exact (a.grouped_iff c.ref.installed ys.property l r old hr).mp (h i) bad
  · intro h i
    obtain ⟨ks, l, e, old, hr⟩ := c.chosen i
    exact (a.grouped_iff c.ref.installed ys.property l r old hr).mpr fun bad => h ⟨i, ks, e, l, old, hr, bad⟩

public theorem supplies (ok : Retained a ys c) {D : TypeModel} (N : @Model D d.world.frag)
    (δ : TyEnv ps.length) (ρ : Env δ Γ) (i : Fin c.ref.symbol.needs.length) (v) :
    Adapter.ValueAt N δ ρ (Adapter.dictionaries ls Γ).env ys.val (c.ref.symbol.signature.goals c.ref.args i)
      (c.inst.args (c.ref.symbol.needs.get i).param) v ↔ v = c.ref.dicts.values (N.reduct a.through.hom) δ ρ i := by
  unfold Adapter.ValueAt
  rw [Bindings.eval_env]
  have h := ((c.ref.dicts.tree i).interpret_map a.through.hom N).trans (c.ref.dicts.interpret_values _ δ ρ i)
  constructor
  · rintro ⟨p, chose, hv⟩
    rw [chose.unique (ok i), h] at hv
    exact Option.some.inj hv.symm
  · rintro rfl; exact ⟨_, ok i, h⟩

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Proofs
