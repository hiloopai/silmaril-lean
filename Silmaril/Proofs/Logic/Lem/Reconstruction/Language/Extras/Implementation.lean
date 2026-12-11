module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.ImplementationDefs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras.Proofs
open Core Expression Pattern.Linker
open Sugar.Source (applyT MonadInfo)
variable {F : Fragment} {D : TypeModel} {M : Model F} {g : Store} {ns : Elaboration.Namespace}
  {ps : List String} {sizes : List (String × Nat)} {δ : TyEnv ps.length}

theorem records {v : @Inputs D _ δ} {s n} {qs : Fin n → Site ps}
    {op : Records ns ps s qs} {cs : Children F qs} {t : s.Code F}
    (h : op.Implements v M cs t) :
    t.eval M δ = Records.meaning v.patterns.field v.records op (fun i => (cs i).eval M δ) := by
  cases op with
  | split _ => exact congrArg (fun t : Term _ _ _ => t.eval M δ) h
  | get =>
    obtain ⟨sel, rfl, law⟩ := h
    exact funext fun ρ => congrFun (law ρ) _
  | make r x all => exact funext fun ρ => (x.make_iff _ all h.1 _).mp (h.2 ρ)
  | update r x => exact funext fun ρ => (x.replace_iff _ h.1 _ _).mp (h.2 ρ)

variable {l : Pattern.Locals ps.length} {a b : Ty ps.length} {ρ : Env δ l.ctx}

private theorem inner (t : Term F (scope l).val a) :
    (innerTerm l t).eval M δ ρ = t.eval M δ (Pattern.Source.toScope (scope l).property δ ρ) := by
  rw [← (scope l).property.eval_inward]
  simp only [innerTerm, Pattern.Source.toScope, SameScope.env, cast_cast, cast_eq]

private theorem outer {ls Γ} (s : SameScope l ls Γ) (t : Term F l.ctx a) (σ : Env δ Γ) :
    (s.outward t).eval M δ σ = t.eval M δ (s.env δ σ) := by
  rw [← s.eval_inward, s.in_out]

variable [O : @Pattern.Observations D] (L : Sugar.Library M)
  {ops : @Patterns.Ops D _ δ} {q : Query ps} {p : Pattern.Pat M a} {e : Sugar.Expr M (p.scope l) q.inner}
  {k : Val δ a → Option (Val δ q.result)}

private theorem over (d : Sugar.Domain M l.ctx a) (hq : q.unordered)
    (sets : ∀ a e p, q = .image a e p → Sugar.Sets.Realizes D)
    (h : Branches p ρ e (fun x => (k x).map (q.read δ))) :
    ((q.over d p hq e).lower L).eval M δ ρ = q.read δ (q.range δ (d.mem δ ρ) hq k) := by
  cases q with
  | collect => exact hq.elim
  | test all src =>
    change Branches p ρ e (fun x => Option.map id (k x)) at h
    simp only [Option.map_id] at h
    exact Branches.quant (e := src) L h
  | image a src pred => exact Branches.image (e := src) (pred := pred) L (sets _ _ _ rfl) h

private theorem along (xs : Term F l.ctx (.list a))
    (sets : ∀ a e p, q = .image a e p → Sugar.Sets.Realizes D)
    (h : Branches p ρ e (fun x => (k x).map (q.read δ))) :
    ((q.along xs p e).lower L).eval M δ ρ = q.read δ (q.onList δ (xs.eval M δ ρ) k) := by
  cases q with
  | collect a src pred =>
    change Branches p ρ e (fun x => Option.map id (k x)) at h
    simp only [Option.map_id] at h
    exact Branches.collect (e := src) (pred := pred) L h
  | test | image => exact over L (.list xs) (by trivial) sets h

private theorem transfer {l' : Pattern.Locals ps.length} (eq : l' = p.scope l)
    {get : Val δ a → Option (Env δ l'.ctx)} {next : Env δ l'.ctx → Val δ b} {body : Sugar.Expr M l' b}
    (hit : ∀ x σ, (eq ▸ get x) = some σ ↔ p.Matches δ x l ρ σ)
    (ih : ∀ σ, (body.lower L).eval M δ σ = next σ) :
    Branches p ρ (eq ▸ body) (fun x => (get x).map next) := by
  cases eq
  exact Branches.of_match L hit ih

private theorem branch {src bound} {s : Patterns.Binds ns ps sizes src a bound (l.map Prod.fst) g.values g.ordinary}
    (r : Bound M ops s) {body : Sugar.Expr M (bound ++ l) b} {next : Env δ (bound ++ l).ctx → Val δ b}
    (ih : ∀ σ, (body.lower L).eval M δ σ = next σ) :
    Branches r.pat ρ (r.scope ▸ body) (fun x => (s.match? ops x l ρ).map next) :=
  transfer L r.scope (fun x σ => s.match_iff r.implements r.scope x ρ σ) ih

private theorem branches_read {src bound} {s : Patterns.Binds ns ps sizes src a bound (l.map Prod.fst) g.values g.ordinary}
    (r : Bound M ops s) {body : Sugar.Expr M (bound ++ l) q.inner}
    {next : Env δ (bound ++ l).ctx → Val δ q.result}
    (ih : ∀ σ, (body.lower L).eval M δ σ = q.read δ (next σ)) :
    Branches r.pat ρ (r.scope ▸ body) (fun x => ((s.match? ops x l ρ).map next).map (q.read δ)) := by
  simp only [Option.map_map]
  exact branch L r ih

omit O in
private theorem codec (k : Sugar.Sets.Codec M) (v : Val δ (Sugar.Sets.ty a)) :
    k.members δ a v = members δ a v := by
  rw [members, dite_eq_left k.realizes]; rfl

private theorem singletonList (x : Term F (scope l).val a) (g : Term F (scope l).val .bool) :
    ((Sugar.Expr.guard (innerTerm l g) (.list [innerTerm l x]) (.list [])).lower L).eval M δ ρ =
      if (show Bool from g.eval M δ (Pattern.Source.toScope (scope l).property δ ρ)) then
        [x.eval M δ (Pattern.Source.toScope (scope l).property δ ρ)] else [] := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  simp only [Sugar.Expr.Denotes, List.map_cons, List.map_nil, inner]
  erw [← inner g]
  split <;> rfl

open Classical in
private theorem singletonSet (x : Term F (scope l).val a) (g : Term F (scope l).val .bool)
    (Q : Sugar.EqualityAt M a) (h : Sugar.Sets.Realizes D) :
    ((Sugar.Expr.guard (innerTerm l g) (.set Q [innerTerm l x]) (.set Q [])).lower L).eval M δ ρ =
      members δ a (packSet δ a (fun y => g.eval M δ (Pattern.Source.toScope (scope l).property δ ρ) &&
        decide (x.eval M δ (Pattern.Source.toScope (scope l).property δ ρ) = y))) := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  simp only [Sugar.Expr.Denotes, members_pack h]
  erw [← inner g]
  split <;> simp_all [inner]
  exact fun _ => decide_eq_true_iff

theorem ranges {l seen bs q n} {qs : Fin n → Site ps}
    {s : Ranges g ns ps sizes l seen bs q qs} {cs : Children F qs} {e : Sugar.Expr M l q.inner}
    (sets : ∀ a e p, q = .image a e p → Sugar.Sets.Realizes D)
    (h : s.Implements ops cs e) (ρ : Env δ l.ctx) :
    (e.lower L).eval M δ ρ = q.read δ (s.value ops (fun i => (cs i).eval M δ) ρ) := by
  classical
  induction s with
  | test =>
    subst e
    exact inner (cs 0)
  | collect =>
    subst e
    exact singletonList L (cs 0) (cs 1)
  | image =>
    obtain ⟨Q, rfl⟩ := h
    exact singletonSet L (cs 0) (cs 1) Q (sets _ _ _ rfl)
  | @name l seen x a bs q n qs free ok dup next ih =>
    obtain ⟨Q, body, tail, rfl⟩ := h
    apply over L (.unbounded Q) free sets
    exact Branches.of_match (ρ := ρ) (p := .bind (a := a) x.val) (f := fun y => some (ρ.push y)) L
      (fun _ _ => Option.some.injEq .. |>.to_iff) (ih sets tail)
  | list pat dup next ih =>
    obtain ⟨r, body, tail, rfl⟩ := h
    have step := along L (innerTerm _ (cs 0)) sets (branches_read (ρ := ρ) L r (ih sets tail))
    erw [inner] at step
    exact step
  | set ok pat dup next ih =>
    obtain ⟨k, Q, r, body, tail, rfl⟩ := h
    have step := over L (.set Q (.app k.read (innerTerm _ (cs 0)))) ok sets (branches_read (ρ := ρ) L r (ih sets tail))
    simp only [Sugar.Domain.mem, Term.eval, Sugar.Sets.Codec.read_eq, codec] at step
    erw [inner] at step
    exact step

omit O in
private theorem term (r : Ref F ps.length) (h : r.type = a) :
    (r.term h).eval M δ ρ = cast (congrArg (Val δ) h) (r.eval M δ) := by cases h; rfl

theorem lines {m : MonadInfo g.frag} {f : Hom g.frag F} {l bs n b result} {qs : Fin n → Site ps}
    {s : Lines g ns ps sizes m.t b result l bs qs} {cs : Children F qs}
    {e : Sugar.Expr M l (applyT m.t b)} (h : s.Implements ops f m cs e) (ρ : Env δ l.ctx) :
    (e.lower L).eval M δ ρ = s.value (M.reduct f) ops m (fun i => (cs i).eval M δ) ρ := by
  induction s with
  | done =>
    subst e
    exact inner (cs 0)
  | bind pat next ih =>
    obtain ⟨r, body, tail, impl⟩ := h
    have branches := branch (ρ := ρ) L r (ih tail)
    rcases impl with ⟨total, rfl⟩ | ⟨miss, point, rfl⟩
    · erw [Branches.bind L _ _ total branches, Term.eval_map, MonadInfo.op, term, inner]
      rfl
    · erw [Branches.bindCase L _ _ miss branches point, Term.eval_map, MonadInfo.op, term, inner]
      rfl

theorem binders {f : Hom g.frag F} {s n} {qs : Fin n → Site ps}
    {op : Binders g ns ps sizes s qs} {cs : Children F qs} {t : s.Code F}
    (h : op.Implements ops f L cs t) :
    t.eval M δ = Binders.meaning (M.reduct f) ops op (fun i => (cs i).eval M δ) := by
  classical
  funext ρ
  cases op with
  | set =>
    obtain ⟨k, Q, rfl⟩ := h
    apply (k.write_iff δ ρ _ _).mpr
    erw [codec, Binders.meaning, members_pack k.realizes]
    funext y
    apply Bool.eq_iff_iff.mpr
    erw [Sugar.eval_setLiteral, decide_eq_true_eq]
    simp only [List.mem_ofFn, exists_exists_eq_and]
  | quant sc _ rs | collect sc _ rs =>
    obtain ⟨e, hr, rfl⟩ := h
    exact (outer sc _ ρ).trans (ranges L (by intros; contradiction) hr _)
  | image sc rs =>
    obtain ⟨k, e, hr, rfl⟩ := h
    erw [outer]
    apply (k.write_iff δ (sc.env δ ρ) _ _).mpr
    rw [codec]
    exact ranges L (fun _ _ _ _ => k.realizes) hr _
  | action m sc _ ls =>
    obtain ⟨e, hl, rfl⟩ := h
    exact (outer sc _ ρ).trans (lines L hl _)

end Silmaril.Logic.Lem.Reconstruction.Language.Extras.Proofs
