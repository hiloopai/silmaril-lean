module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
open Core Elaboration
variable {ps : List String} {F : Fragment} {A D : TypeModel} {M R : @Model D F}

theorem slot_eval {n d : Nat} {Γ : Ctx n d} {a : Ty n} (u : Term F Γ a)
    (hs : slots M R u) (δ : TyEnv n) : u.eval M δ = u.eval R δ := by
  induction u with
  | var | bool => rfl
  | global r => exact funext fun _ => hs r (List.mem_singleton_self _) δ
  | lam t ih => exact funext fun ρ => funext fun x => congrFun (ih hs) (ρ.push x)
  | app t u ih jh =>
    have l := ih (fun r hr => hs r (List.mem_append_left _ hr))
    have k := jh (fun r hr => hs r (List.mem_append_right _ hr))
    simp only [Term.eval, l, k]

variable {X : Forms ps} {c : Handler X (Site.Code F)} {ok : Condition X F}
  {q : Site ps} {n : Nat} {qs : Fin n → Site ps} {op : X q qs} {xs : ∀ i, (qs i).Code F}

theorem fixed (root : slots M R (c op xs)) (children : ∀ i, slots M R (xs i)) (h : ok op xs) :
    recheck R M c ok op xs := by
  refine ⟨Hom.id F, root, children, ?_, ?_⟩
  · simp only [Term.map_id]
  · simpa only [Term.map_id] using h

private theorem mapped {a : Ty ps.length} {d} {Γ : Ctx ps.length d}
    {f : Hom F F} {u : Term F Γ a} (hs : slots M (R.reduct f) u) (δ : TyEnv ps.length) :
    (u.map f).eval R δ = u.eval M δ :=
  (funext (Term.eval_map f R δ u)).trans (slot_eval u hs δ).symm

theorem rechecked {δ : TyEnv ps.length} {μ : Handler X (@Site.Value ps D δ)}
    (law : Realizes R δ c ok μ) : Realizes M δ c (recheck R M c ok) μ := by
  rintro q n qs op xs ⟨f, hc, hx, same, hit⟩
  rw [← mapped hc δ, same, law op _ hit]
  exact congrArg (μ op) (funext fun i => mapped (hx i) δ)

section
open Pattern Pattern.Source Pattern.Linker
variable {w : World} {obs : @Observations w.types} {V : @Resolver w.types obs _ w.runtime ps.length}
    {L : @Includes w.types _ _ w.runtime (@Lists.model w.types)}
    {ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a b : Ty ps.length}
    {bind rhs src rows} {s : SameScope l ls Γ} {head : Input V (.letIn bind rhs) src rows}
    {arms : Arms V l a rows} {M : @Model w.types w.frag}

theorem let_hits {xs : ∀ i, Site.Code w.frag (Fin.cons (α := fun _ => Site ps) (atScope l src a) (arms.sites b) i)}
    (ok : recheck w.runtime M (Guard.code V L) strict (.input s head arms) xs) :
    letI := w.types
    ∀ δ ρ, arms.Hits δ ρ ((xs 0).eval M δ (toScope (scope _).property δ ρ)) := by
  let _ := w.types
  obtain ⟨f, _, hm, _, hit⟩ := ok
  intro δ ρ
  rw [← mapped (hm 0) δ]
  exact hit δ ρ
end

variable {w : World} {t : Surface.Target} {ns : Namespace}

theorem inline (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Realizes (X := Inline.Form w t ns ps) M δ Inline.code (inlineLaw M) (Inline.meaning M δ) := by
  intro q n qs tag xs h
  cases tag with
  | ref b args => exact funext (Directives.Linker.eval_insertBody M ⟨b.scheme, b.sym, args⟩ b.term h.symm δ)
  | app => exact funext (Directives.Inline.eval_apply M δ (xs 0) (xs 1))

private theorem transport (e : D = A) {δ : TyEnv ps.length} {μ : Handler X (@Site.Value ps A δ)}
    (law : @Realizes ps X A F (onTypes e M) δ c ok μ) :
    @Realizes ps X D F M δ c ok (Mixed.onTypes e.symm μ) := by cases e; exact law

private theorem data_transport (M : @Model D w.frag) (e : D = A) (data : M.reduct w.data = Data.model) :
    letI := A
    (onTypes e M).reduct w.data = Data.model := by cases e; exact data

variable (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  (s : Mixed.WorldAt r p.types) (ns : Namespace) (h : s.world.types = D) (M : @Model D s.world.frag)

theorem realizes (data : M.reduct s.world.data = Data.model) (δ : TyEnv ps.length) :
    Realizes M δ (Under.code p inc s ps ns) (laws p inc s ns h M) (meaning p inc s ns h M δ) := by
  let i := Mixed.standardWith p inc s
  let dt := Under.datatypes p inc s
  let view := Mixed.resolver i ps ns
  rintro q n qs (((tag | tag) | tag) | ((tag | (pat | tag)) | (tag | sug))) xs law
  · exact Classes.Reconstruction.realizes M δ data tag xs law
  · exact Classes.Reconstruction.Indexed.realizes M δ data tag xs law
  · let e := h.symm.trans (Under.scalarTypes p s)
    exact transport e (Literals.realizes_model δ law (data_transport M e data)) tag xs trivial
  · exact inline M δ tag xs law
  · exact rechecked (Realizes.sum (Pattern.Source.Guard.realizesAt view (s.world.listsIncludes s.rules_eq rfl) h δ)
      (Pattern.Source.Guard.Unary.realizesAt (ns := ns) view h δ)) pat xs law.2
  · let e := h.symm.trans i.vectors.types
    let v : @Pattern.Includes (Numeric.Vector.types p.types) _ _ (onTypes e M) (Numeric.Vector.model p.types) :=
      @Pattern.Includes.mk (Numeric.Vector.types p.types) _ _ (onTypes e M) _ (Mixed.embed i) law
    exact transport e (Numeric.Source.Meaning.Vectors.realizes v δ (fun _ _ => True)) tag xs trivial
  · exact transport h.symm (Datatype.Source.Expression.realizes dt (Datatype.Source.Expression.carriers dt)
      (onTypes h.symm M) δ) tag xs law
  · exact rechecked (Sugar.Source.Meaning.realizesAt (Under.config p inc s ps ns) h δ) sug xs law.2

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
