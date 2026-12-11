module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Classes.Resolution.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs
import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Core Indreln.Binders
open Elaboration (World Key Namespace)

variable {w : World} {ctx : Context} {ns : Namespace} {k : Key} {s : Scheme} {q : Qualified}

theorem privateSpec_iff : ctx.privateSpec ns k s = some q ↔ PrivateSpec ctx ns k s q := by
  constructor
  · unfold Context.privateSpec
    split
    · split
      · intro h; cases Option.some.inj h; exact .plain (by assumption) (by assumption)
      · simp
    · split
      · rename_i x hx ok
        intro h; cases Option.some.inj h
        exact .qualified _ ok.1 ok.2.1 hx ok.2.2.1 ok.2.2.2
      · simp
  · intro h
    cases h with
    | plain hp h => simp [Context.privateSpec, h, hp]
    | qualified q hs hn h he hv => simp [Context.privateSpec, h, hs, hn, he, hv]

theorem private_symbol {s} (hidden : ctx.inactive.lookup k = none) (absent : ctx.names w k = none)
    (origin : ns.unavailable k = some s) {g : Elaboration.Entry (source (w.frag.sum privateNames))} :
    (ctx.checkView w ns ns.unavailable).lookup k = some g ↔
      ∃ q, PrivateSpec ctx ns k s q ∧ g = ⟨q.plain, Symbol.qualified q (.inr k)⟩ := by
  change ctx.checkNames w ns ns.unavailable k = some g ↔ _
  simp [Context.checkNames, hidden, absent, origin, Option.bind_eq_some_iff, privateSpec_iff]
  simp only [eq_comm]

variable {F : Fragment} {n d m : Nat} {Γ : Ctx n d} {Δ : Ctx n m} {a : Ty n}
  {rs : List (Entry F)} {ops : Hom Data.fragment F} {ren : Ren Γ Δ} {b : Bindings Δ}
  {t : Term (source F) Γ a} {u : Term F Δ a}

private theorem prerequisites (h : Translates ops rs ren b t u) :
    ∀ ref ∈ ToHOL.refs t, ∀ i, ∃ p : Evidence F ((Symbol.signature ref.sym).goals ref.args i),
      Selected rs p ∧ ∀ q ∈ p.requirements, (b q).isSome := by
  induction h with
  | var | bool => simp [ToHOL.refs]
  | global r b c σ xs he =>
    intro ref hr
    rw [ToHOL.refs, List.mem_singleton] at hr
    subst ref
    intro i
    obtain ⟨p, hp, hb⟩ := he i
    have ok := (p.build_isSome b.env).mp (Option.isSome_iff_exists.mpr ⟨_, Evidence.build_iff.mpr hb⟩)
    exact ⟨p, hp, by simpa [Bindings.env] using ok⟩
  | lam _ ih => simpa [ToHOL.refs, Bindings.push] using ih
  | app _ _ hf hx =>
    intro ref hr
    exact (List.mem_append.mp hr).elim (hf ref) (hx ref)

theorem insertion_needs {B : Backend F} {a : Ty q.plain.arity} {t : Term (source F) Fin.elim0 a} {u}
    (h : Inserts B q t u) {ref} (hr : ref ∈ ToHOL.refs t) (i) :
    ∃ p : Evidence F ((Symbol.signature ref.sym).goals ref.args i),
      Selected B.instances p ∧ p.requirements ⊆ q.needs := by
  obtain ⟨p, hp, ok⟩ := prerequisites h.2 ref hr i
  refine ⟨p, hp, ?_⟩
  intro v hv
  by_contra hm
  have hx := ok v hv
  simp [Qualified.bindings, hm] at hx
  cases hx

theorem insertion_param {B : Backend F} {a : Ty q.plain.arity} {t : Term (source F) Fin.elim0 a} {u}
    (h : Inserts B q t u) {ref} (hr : ref ∈ ToHOL.refs t) (i) (r : Requirement q.plain.arity)
    (he : (Symbol.signature ref.sym).goals ref.args i = r.goal) : r ∈ q.needs := by
  have hh := insertion_needs h hr i
  rw [he] at hh
  obtain ⟨p, hp, ok⟩ := hh
  rw [hp.unique (.need r)] at ok
  exact ok (List.mem_singleton_self _)

private theorem typed_ref {unavailable ps p n} {a : Ty n}
    {t : Term (ctx.checkView w ns unavailable).frag Fin.elim0 a}
    (h : TypedAt (ctx.checkView w ns unavailable) (ctx.inactiveScope ns) ps (.ident p) a t) :
    ∃ k ref, (ctx.inactiveScope ns).Resolves (Elaboration.components p) k ∧
      (ctx.checkView w ns unavailable).lookup k = some ⟨ref.scheme, ref.sym⟩ ∧
      ref ∈ ToHOL.refs t ∧ ref.type = a := by
  cases h with
  | @mk a t ht =>
    generalize he : t.erase = linked at ht
    cases ht with
    | var hp hi => simp at hi
    | adapter v e r b hr hh =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (e.rules_eq.trans hr)
      exact hh.elim
    | step v e r b cs hr hh _ =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (e.rules_eq.trans hr)
      exact hh.elim
    | global ref _ resolve lookup =>
      have same : t = .global ref := Term.erase_injective he
      exact ⟨_, ref, resolve, lookup, same.symm ▸ List.mem_singleton_self _, rfl⟩

theorem forward {inst backend j p}
    (h : InactiveField w ctx ns ns.unavailable inst backend j) (rhs : (inst.bodies j).val = .ident p)
    (name : (ctx.inactiveScope ns).Resolves (Elaboration.components p) k)
    (hidden : ctx.inactive.lookup k = none) (absent : ctx.names w k = none)
    (origin : ns.unavailable k = some s) :
    let r := inst.profile
    ∃ q, PrivateSpec ctx ns k s q ∧ ∃ σ : Fin q.plain.arity → Ty r.spec.plain.arity,
      q.plain.body.subst σ = r.cls.field r.spec.plain.body j ∧
      (∀ i, ∃ e : Evidence (w.frag.sum privateNames) (q.goals σ i),
        Selected (backend.instances.map (Entry.map Hom.left)) e ∧ e.requirements ⊆ r.spec.needs) ∧
      (∀ i (z : Requirement r.spec.plain.arity), q.goals σ i = z.goal → z ∈ r.spec.needs) := by
  obtain ⟨t, u, ht, hu⟩ := h
  rw [rhs] at ht
  obtain ⟨k', ref, key, get, mem, ty⟩ := typed_ref ht
  cases key.unique name
  obtain ⟨spec, hs, he⟩ := (private_symbol hidden absent origin).mp get
  cases ref with
  | mk scheme sym args =>
    dsimp only at he
    cases he
    exact ⟨spec, hs, args, ty, fun i => insertion_needs hu mem i,
      fun i z eq => insertion_param hu mem i z eq⟩

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
