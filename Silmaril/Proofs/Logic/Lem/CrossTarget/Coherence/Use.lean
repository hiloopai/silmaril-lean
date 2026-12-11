module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Defs

public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
open Core Classes
variable {D : TypeModel} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    {M : Model F} {δ : TyEnv n} {locals : Values D δ}
    {rs ts : List (Entry F)} {r : Ref (source F) n} {u : Term (source F) Γ a}

theorem supplies_iff {g : Goal n} {v : Val δ g.dict} {p : Evidence F g} (h : Selected rs p) :
    Supplies M δ locals rs g v ↔ p.interpret M δ locals = some v := by
  constructor
  · rintro ⟨q, sel, eq⟩
    rwa [sel.unique h] at eq
  · exact fun e => ⟨p, h, e⟩

theorem unique {ds es : Args D δ r}
    (x : SuppliesAll M δ locals rs r ds) (y : SuppliesAll M δ locals rs r es) : ds = es := by
  funext i
  obtain ⟨p, hp, he⟩ := x i
  exact Option.some.inj (he.symm.trans ((supplies_iff hp).mp (y i)))

theorem preserves_iff {ds es : Args D δ r}
    (x : SuppliesAll M δ locals rs r ds) (y : SuppliesAll M δ locals ts r es) :
    Preserves M δ locals rs ts r ↔ Symbol.meaning M δ r.sym r.args ds = Symbol.meaning M δ r.sym r.args es := by
  constructor
  · rintro h
    obtain ⟨z, hz, eq⟩ := h ds x
    rwa [unique hz y] at eq
  · exact fun eq z hz => ⟨es, y, by rwa [unique hz x]⟩

theorem global_iff (ρ : Env δ Γ) : Preserves M δ locals rs ts r ↔
    ∀ v, Denotes M rs δ locals (.global r) ρ v → Denotes M ts δ locals (.global r) ρ v := by
  cases r
  constructor
  · rintro h _ ⟨ds, hd, rfl⟩
    exact h ds hd
  · intro h ds hd
    exact h _ ⟨ds, hd, rfl⟩

theorem denotes {ρ : Env δ Γ} {v : Val δ a}
    (h : OnUses M δ locals rs ts u) (e : Denotes M rs δ locals u ρ v) : Denotes M ts δ locals u ρ v := by
  induction u with
  | var _ | bool _ => exact e
  | global r => exact (global_iff ρ).mp (h r (by simp [ToHOL.refs])) v e
  | lam b ih => exact fun x => ih h (e x)
  | app f x hf hx =>
    obtain ⟨g, y, eg, ey, rfl⟩ := e
    exact ⟨g, y, hf (fun r hr => h r (List.mem_append_left _ hr)) eg,
      hx (fun r hr => h r (List.mem_append_right _ hr)) ey, rfl⟩

theorem retained (h : Retains rs ts u) : OnUses M δ locals rs ts u := by
  intro r hr
  induction u with
  | var _ | bool _ => cases hr
  | global ref =>
    have e : r = ref := List.mem_singleton.mp hr
    subst r
    cases ref
    refine fun ds hd => ⟨ds, fun i => ?_, rfl⟩
    obtain ⟨p, ok, eq⟩ := hd i
    exact ⟨p, h i p ok, eq⟩
  | lam b ih => exact ih h hr
  | app f x hf hx => exact (List.mem_append.mp hr).elim (hf h.1) (hx h.2)

/-- Local preservation exactly characterizes preservation for all clients
built from this set of specialized references, including higher-order uses. -/
theorem contexts_iff (refs : List (Ref (source F) n)) :
    (∀ r ∈ refs, Preserves M δ locals rs ts r) ↔
    ∀ (d : Nat) (Γ : Ctx n d) (a : Ty n) (u : Term (source F) Γ a) (ρ : Env δ Γ) (x : Val δ a),
      ToHOL.refs u ⊆ refs → Denotes M rs δ locals u ρ x → Denotes M ts δ locals u ρ x := by
  constructor
  · exact fun h _ _ _ _ _ _ sub e => denotes (fun r hr => h r (sub hr)) e
  · intro h r hr
    apply (global_iff (Γ := Fin.elim0) (fun j => j.elim0)).mpr
    exact fun v => h 0 _ _ (.global r) _ v (fun _ e => (List.mem_singleton.mp e) ▸ hr)

open Indreln.Binders
variable {q : Qualified} {ref : Ref (source F) q.plain.arity}

variable {ops : Hom Data.fragment F} (hm : M.reduct ops = Data.model) {x y : Term F q.ctx ref.type} {depth : Nat}

include hm in
theorem common_of_bodies
    (l : (Backend.mk ops rs depth).body q (.global ref) = some x)
    (t : (Backend.mk ops ts depth).body q (.global ref) = some y)
    (eq : (abstractArgs (q.domains Ty.param) x).value M = (abstractArgs (q.domains Ty.param) y).value M) :
    CommonValue M q rs ts ref := by
  intro δ ds
  let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
  have ex := ((Backend.translate_sound l).eval_iff hm ρ _).mpr rfl
  have ey := ((Backend.translate_sound t).eval_iff hm ρ _).mpr rfl
  have e := congrArg (fun v => Curried.uncurry δ (q.domains Ty.param) ref.type v ds) (congrFun eq δ)
  simp only [Term.value] at e
  erw [eval_abstractArgs, eval_abstractArgs] at e
  exact ⟨_, ex, e.symm ▸ ey⟩

include hm in
/-- Both searches succeeded. An observer can now refute a common value
at one assignment. This reasoning does not apply to failed searches. -/
theorem not_common {α : Type}
    (l : (Backend.mk ops rs depth).body q (.global ref) = some x)
    (t : (Backend.mk ops ts depth).body q (.global ref) = some y)
    (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) (obs : Val δ ref.type → α)
    (diff : let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
      obs (x.eval M δ ρ) ≠ obs (y.eval M δ ρ)) : ¬ CommonValue M q rs ts ref := by
  intro h
  let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
  obtain ⟨v, vx, vy⟩ := h δ ds
  have ex := ((Backend.translate_sound l).eval_iff hm ρ v).mp vx
  have ey := ((Backend.translate_sound t).eval_iff hm ρ v).mp vy
  exact diff (congrArg obs (ex.symm.trans ey))

end Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
