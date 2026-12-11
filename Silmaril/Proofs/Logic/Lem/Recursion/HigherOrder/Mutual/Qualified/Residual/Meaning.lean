module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Source

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Proofs
open Core Indreln.Binders
variable {w s info ps xs S live pub e} (o : Origin w s info ps xs S live pub e)
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model)

public theorem minimal (z : Rows w s info ps xs S) (qs : Needs ps.length) :
    (∀ i, ∃ u, Classes.Translates w.data z.entries (outer (ctx S) (domains qs))
      (inside ps xs S qs) (z.original i) u) ↔ union z.uses ⊆ qs := by
  have atRow (i) := z.exact i (outer (ctx S) (domains qs)) (inside ps xs S qs)
  have key (p) : (inside ps xs S qs p).isSome ↔ p ∈ qs := by
    simpa only [inside, Classes.Bindings.rename, Option.isSome_map] using present qs p
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := (mem_union z.uses p).mp hp
    exact (key p).mp ((atRow i).mp (h i) p hi)
  · exact fun h i => (atRow i).mpr fun p hp => (key p).mpr (h ((mem_union _ _).mpr ⟨i, hp⟩))

public theorem admissible (z : Rows w s info ps xs S) (e : Layout ps S pub) :
    (∃ a : Origin w s info ps xs S (union z.uses) pub e, a.toRows = z) ↔
      (∀ i, Header s info ps xs S (union z.uses) pub e i) ∧ (∀ i, union z.uses ⊆ (pub i).needs) := by
  constructor
  · rintro ⟨a, _⟩
    exact ⟨a.header, a.cover⟩
  · rintro ⟨header, cover⟩
    have impl := (minimal z (union z.uses)).mpr fun _ h => h
    exact ⟨⟨z, rfl, cover, header, fun i => (impl i).choose, fun i => (impl i).choose_spec⟩, rfl⟩

public theorem inferred (z : Rows w s info ps xs S) (qs : Needs ps.length)
    (unique : ∀ i, Inference.Unambiguous (ctx S) (Inference.forget (z.original i).erase) (ctx S i)) :
    (∀ i, ∃ t : Term (Classes.source w.frag) (ctx S) (ctx S i), ∃ u,
      Inference.forget t.erase = Inference.forget (z.original i).erase ∧
      Classes.Translates w.data z.entries (outer (ctx S) (domains qs)) (inside ps xs S qs) t u) ↔
      union z.uses ⊆ qs := by
  rw [← minimal z qs]
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨t, u, ht, hu⟩
    exact ⟨u, (unique i t _ ht rfl) ▸ hu⟩
  · rintro ⟨u, h⟩
    exact ⟨_, u, rfl, h⟩

include hd in
public theorem denotes (f : Table (worker S live) δ Id) (ds : Env δ (domains live)) (i : Fin xs.length)
    (v : Val δ (ctx S i)) :
    Classes.Denotes M o.entries δ ((places live).values ds) (o.original i) (localValues S live f ds) v ↔
      v = localValues S live (step o.bodies M δ f) ds i := by
  have h := (o.inserts i).eval_iff hd (extend (localValues S live f ds) ds) v
  erw [Classes.Bindings.values_rename, pull_inner, pull_outer] at h
  cases live with
  | nil => exact h
  | cons x l =>
    erw [← eval_close (p := ⟨x, l⟩) M δ i (o.code i) f ds] at h
    exact h

include hd in
public theorem equations (f : Table (worker S live) δ Id) :
    o.Equations M δ f ↔ step o.bodies M δ f = f := by
  constructor
  · intro eq
    have atRow i ds := ((denotes o M δ hd f ds i _).mp (eq i ds)).symm
    have same (i) : env (step o.bodies M δ f) i = env f i := by
      cases live with
      | nil => exact atRow i (fun j => j.elim0)
      | cons x l => exact (Datatype.uncurried δ (domains (x :: l)) (ctx S i)).injective (funext (atRow i))
    exact funext fun z => congrFun (same z.1) z.2
  · intro eq i ds
    exact (denotes o M δ hd f ds i _).mpr (by rw [eq])

public theorem projects (W : @Model T (worker S live).fragment) (V : Model e.lowered.fragment) :
    o.Projects W V ↔ Family.table e.lowered.instances V = (exports S pub).table (publish S live pub o.cover W) := by
  constructor
  · intro h
    funext δ ⟨i,x⟩
    have eq := (Datatype.uncurried δ (pub i).domains (ctx S i)).injective
      (funext fun ds => (h δ i ds).trans (forward S live pub o.cover W δ i ds).symm)
    exact congrFun eq x
  · intro eq δ i ds
    rw [eq]
    exact forward S live pub o.cover W δ i ds

include hd in
private theorem lexical_at (i : Fin xs.length) (ds : Env δ (pub i).domains) (ρ : Env δ (ctx S)) :
    o.Lexical M δ i ds ρ ↔
      ∀ j, Classes.Denotes M o.entries δ ((places live).values ((projection (pub i) (o.cover i)).pull ds))
        (o.original j) ρ (ρ j) := by
  unfold Origin.Lexical
  rw [← Prefix.values]
  let args := (projection (pub i) (o.cover i)).pull ds
  have ext (r x) (hx : (places live).values args r = some x) : (pub i).bindings.values ds r = some x := by
    have hr : r ∈ live := (present live r).mp (by
      simpa only [Classes.Bindings.values, Option.isSome_map] using Option.isSome_of_eq_some hx)
    exact (projection_values live (pub i) (o.cover i) ds r hr).symm.trans hx
  refine forall_congr' fun j => ⟨?_, weaken ext⟩
  intro h
  have val := ((o.inserts j).eval_iff hd (extend ρ args) _).mpr rfl
  erw [Classes.Bindings.values_rename, pull_inner, pull_outer] at val
  exact (h.unique (weaken ext val)).symm ▸ val

/-- Curry arbitrary local functions at each residual tuple into one table. -/
private theorem assemble (g : @Env _ _ T δ (domains live) → Env δ (ctx S)) :
    ∃ f, ∀ ds, localValues S live f ds = g ds := by
  cases live with
  | nil =>
    refine ⟨fun z => g (fun j => j.elim0) z.1 z.2, ?_⟩
    intro ds
    rw [show ds = fun j => j.elim0 from funext fun j => j.elim0]
    rfl
  | cons x l =>
    let p := Prefix.mk x l
    let f : Table (shared S p) δ Id :=
      fun z => Curried.curry δ p.domains (ctx S z.1) (fun ds => g ds z.1) z.2
    exact ⟨f, fun ds => funext fun j => Curried.uncurry_curry δ p.domains (ctx S j) (fun es => g es j) ds⟩

include hd in
public theorem lexical (q : Solution o.bodies M δ) (i : Fin xs.length) (ds : Env δ (pub i).domains)
    (ρ : Env δ (ctx S)) :
    o.Lexical M δ i ds ρ ↔ ρ = localValues S live q.eval ((projection (pub i) (o.cover i)).pull ds) := by
  classical
  rw [lexical_at o M δ hd]
  let args := (projection (pub i) (o.cover i)).pull ds
  have ok := (equations o M δ hd _).mpr q.solves
  constructor
  · intro h
    obtain ⟨f, hf⟩ := assemble δ (fun es => if es = args then ρ else localValues S live q.eval es)
    have good : o.Equations M δ f := by
      intro j es
      rw [hf]
      split
      · subst es; exact h j
      · exact ok j es
    rw [(q.solves_iff _).mp ((equations o M δ hd _).mp good)] at hf
    simpa only [ite_true] using (hf args).symm
  · rintro rfl
    exact fun j => ok j args

include hd in
public theorem relation (q : ∀ δ, Solution o.bodies M δ) (V : Model e.lowered.fragment) :
    o.relation ⟨T, M⟩ V ↔
      Family.table e.lowered.instances V = (exports S pub).table (publish S live pub o.cover (Solution.model q)) := by
  rw [← projects o]
  constructor
  · intro h δ i ds
    obtain ⟨ρ, hs, hv⟩ := h δ i ds
    exact hv.trans (congrFun ((lexical o M δ hd (q δ) i ds ρ).mp hs) i)
  · exact fun h δ i ds => ⟨_, (lexical o M δ hd (q δ) i ds _).mpr rfl, h δ i ds⟩

public theorem independent {W : @Model T (worker S live).fragment} {V : Model e.lowered.fragment}
    (h : o.Projects W V) (i : Fin xs.length) (ds es : Env δ (pub i).domains)
    (same : ∀ j, (pub i).needs.get j ∈ live → ds j = es j) :
    Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances V δ) i) ds =
      Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances V δ) i) es := by
  have eq : (projection (pub i) (o.cover i)).pull ds = (projection (pub i) (o.cover i)).pull es := by
    funext j
    unfold Ren.pull
    rw [same _ (by rw [projection_key]; exact List.get_mem live j)]
  rw [h δ i ds, h δ i es, eq]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Proofs
