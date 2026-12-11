module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Callback

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels.Proofs
open Core Elaboration Reconstruction.Expression Pattern.Linker
variable {ns : Namespace} {w : World} {I : TypeModel} {P : Profile}
  {F : Fragment} {M : @Model I F} {D : Hom Data.fragment F}
  {k : Nat} {Γ : Ctx 0 k} {a b r : Ty 0}

private theorem uncurry_eq (data : M.reduct D = Data.model) (t : Term F ((Γ.push a).push b) r)
    (δ : TyEnv 0) (ρ : Env δ Γ) (p : Val δ (.prod a b)) :
    (uncurry D t).eval M δ ρ p = t.eval M δ ((ρ.push p.1).push p.2) := by
  simp only [uncurry, Term.eval, Directives.Inline.eval_subst]
  refine congrArg (t.eval M δ) (funext fun j => ?_)
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl)) j
  · change ((Data.snd a b).map D).eval M δ (ρ.push p) p = p.2
    rw [Term.eval_map, data, Data.eval_snd]
  · change ((Data.fst a b).map D).eval M δ (ρ.push p) p = p.1
    rw [Term.eval_map, data, Data.eval_fst]

private theorem body_eq {l : Pattern.Locals 0} (t : Term F (scope l).val r)
    (δ : TyEnv 0) (ρ : Env δ l.ctx) :
    ((scope l).property.inward t).eval M δ ρ = t.eval M δ (toBody δ ρ) := by
  rw [← (scope l).property.eval_inward M δ t (toBody δ ρ)]
  simp only [SameScope.env, toBody, cast_cast, cast_eq]

theorem realizes (M : @Model I w.frag) (data : M.reduct w.data = Data.model) (δ : TyEnv 0) :
    Realizes (X := Form ns) M δ (code w) (ok P w) (meaning δ) := by
  rintro _ _ _ ⟨l, h, _, _, _⟩ cs _
  funext ρ x
  unfold code meaning
  erw [← h.eval_inward M δ, h.in_out, uncurry_eq data, body_eq]
  rfl

private theorem denotes {O : @Pattern.Observations I}
    {R : @Pattern.Resolver I O F M 0} {p q : Surface.Pattern} {loc : Surface.Span}
    {e : Surface.Expr} {x y : String} {l : Pattern.Locals 0}
    (data : M.reduct D = Data.model) (hx : Bound R l p x a) (hy : Bound R l q y b)
    (ne : y ≠ x) (arity : Pattern.TupleArity.Consistent (Pattern.Expression.Rows.arities [(⟨loc, .tuple [p,q]⟩, e)]))
    (z : Term F ((l.ctx.push a).push b) r) :
    Denotes (ps := []) R l (.lambda [⟨loc, .tuple [p, q]⟩] e) (uncurry D z)
      [child (ps := []) ((y,b) :: (x,a) :: l) e z] := by
  let u := Pattern.Pat.pair R.data (.bind (a := a) x) (.bind (a := b) y)
  have lin : u.Linear := by simpa [u, Pattern.Pat.Linear, Pattern.Pat.pair, Pattern.Pat.scope] using ne
  let c : Pattern.Clause M l (.prod a b) r := ⟨u, lin, z⟩
  let src : Surface.Pattern := ⟨loc, .tuple [p, q]⟩
  have res : R.resolve l src (.prod a b) = .ok ⟨u, lin⟩ :=
    (R.resolve_pair_iff l loc p q _).mpr ⟨_, _, hx, hy, rfl⟩
  have wins (δ : TyEnv 0) (ρ : Env δ l.ctx) (v : Val δ (.prod a b)) :
      Pattern.First δ ρ v [c] 0 (z.eval M δ ((ρ.push v.1).push v.2)) :=
    .hit ((Pattern.Pat.matches_pair R.data δ l ρ (.bind x) (.bind y) v.1 v.2 _).mpr ⟨_, rfl, rfl⟩)
  refine Denotes.function (ps := []) (fun _ : Fin 1 => .prod a b) [c] (uncurry D z)
    (.lambda src [] e) ?_ ?_ ?_ arity
  · refine ⟨rfl, ?_⟩
    rintro (_|i) k found
    · cases Option.some.inj found
      exact ⟨src, e, rfl, res⟩
    · change ([] : List (Pattern.Clause M l (.prod a b) r))[i]? = some k at found
      cases i <;> cases found
  · exact fun δ ρ v => ⟨0, _, wins δ ρ v⟩
  · intro δ ρ vs
    refine ⟨0, ?_⟩
    change Pattern.First δ ρ (vs 0) [c] 0 ((uncurry D z).eval M δ ρ (vs 0))
    rw [uncurry_eq data]
    exact wins δ ρ (vs 0)

theorem licensed {r : Elaboration.Rules} {t D} (on : w.rules = some r)
    (inc : (rulesWith P t D).Included r) :
    Licensed w ns (X := Form ns) (code w) (ok P w) := by
  intro root n qs tag cs ready sub
  cases tag with
  | @pair ls Γ loc p q e a b rhs x y l h pl pr ne =>
    obtain ⟨lib, views, hx, hy, arity⟩ := ready
    let e' : Surface.ExprNode := .lambda [⟨loc, .tuple [p,q]⟩] e
    let inner := (y,b) :: (x,a) :: l
    let z := (scope inner).property.inward (cs 0)
    let b' := h.outward (uncurry (Γ := l.ctx) w.data z)
    let k := child (ps := []) inner e z
    have legal : step P w.frame ns [] ls Γ e' _ b' [k] := by
      refine ⟨lib, views, l, h, ?_⟩
      erw [show h.inward b' = _ from h.in_out _]
      exact denotes (w.dataLaw (by simp [on])) hx hy ne arity z
    have lower : Justified w ns k := by
      unfold k child z Justified
      erw [SameScope.out_in]
      exact sub 0
    exact (Checked.adaptStep (ps := []) b' [k] on (inc.2.2.2 _ _ _ _ _ _ _ _ _ legal)
      (List.forall_mem_singleton.mpr lower)).lowers

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels.Proofs
