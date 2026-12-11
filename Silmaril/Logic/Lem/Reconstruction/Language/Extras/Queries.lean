module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Binders
public import Silmaril.Logic.Lem.Reconstruction.Language.PatternMeaning
public import Silmaril.Logic.Lem.Sugar.Sets.Defs

/-! # Open meanings of source quantifiers, comprehensions and do blocks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Elaboration Expression Pattern.Linker
open Pattern.Source (toScope)
open Sugar.Source (MonadInfo applyT)
open Classical

variable {D : TypeModel} {g : Store} {ns : Namespace} {ps : List String}
  {sizes : List (String × Nat)} {δ : TyEnv ps.length}

theorem setCarrier (h : Sugar.Sets.Realizes D) (δ : TyEnv ps.length) (a : Ty ps.length) :
    Val δ (Sugar.Sets.ty a) = (Val δ a → Bool) := Sugar.Sets.carrier h δ a

/-- Outside a model of sets the default is the distinguished point.
The inverse equations below concern only the designated set carrier. -/
noncomputable def packSet (δ : TyEnv ps.length) (a : Ty ps.length)
    (p : Val δ a → Bool) : Val δ (Sugar.Sets.ty a) :=
  if h : Sugar.Sets.Realizes D then cast (setCarrier h δ a).symm p
  else ((Sugar.Sets.ty a).denote δ).point

noncomputable def members (δ : TyEnv ps.length) (a : Ty ps.length)
    (v : Val δ (Sugar.Sets.ty a)) : Val δ a → Bool :=
  if h : Sugar.Sets.Realizes D then cast (setCarrier h δ a) v
  else fun _ => false

theorem members_pack (h : Sugar.Sets.Realizes D) (a : Ty ps.length) (p : Val δ a → Bool) :
    members δ a (packSet δ a p) = p := by
  simp only [members, packSet, dite_eq_left h]
  rw [cast_cast, cast_eq]

theorem pack_members (h : Sugar.Sets.Realizes D) (a : Ty ps.length) (s : Val δ (Sugar.Sets.ty a)) :
    packSet δ a (members δ a s) = s := by
  simp only [members, packSet, dite_eq_left h]
  rw [cast_cast, cast_eq]

/-- A failed pattern contributes no witness. Unbounded quantification
ranges over the carrier, including at higher types. -/
noncomputable def Query.range {α : Type} (δ : TyEnv ps.length) (domain : α → Prop) :
    (q : Query ps) → q.unordered → (α → Option (Val δ q.result)) → Val δ q.result
  | .test true _, _, k => decide (∀ x, domain x → k x ≠ some false)
  | .test false _, _, k => decide (∃ x, domain x ∧ k x = some true)
  | .collect .., h, _ => False.elim h
  | .image a .., _, k => packSet δ a fun y =>
      decide (∃ x v, domain x ∧ k x = some v ∧ members δ a v y = true)

/-- Lists preserve the order and multiplicity of matching occurrences. -/
noncomputable def Query.onList {α : Type} (δ : TyEnv ps.length) (xs : List α) :
    (q : Query ps) → (α → Option (Val δ q.result)) → Val δ q.result
  | .collect .., k => xs.flatMap fun x => (k x).getD []
  | .test all e, k => Query.range δ (· ∈ xs) (.test all e) trivial k
  | .image a e p, k => Query.range δ (· ∈ xs) (.image a e p) trivial k

noncomputable def Ranges.value (ops : @Patterns.Ops D _ δ)
    {l seen bs q n} {qs : Fin n → Site ps} (s : Ranges g ns ps sizes l seen bs q qs)
    (cs : ∀ i, (qs i).Value δ) (ρ : Env δ l.ctx) : Val δ q.result :=
  match s with
  | .test => cs 0 (toScope (scope l).property δ ρ)
  | .collect =>
    let σ := toScope (scope l).property δ ρ
    if (show Bool from cs 1 σ) then [cs 0 σ] else []
  | .image (a := a) =>
    let σ := toScope (scope l).property δ ρ
    packSet δ a (fun y => cs 1 σ && decide (cs 0 σ = y))
  | .name h _ _ rest =>
    Query.range δ (fun _ => True) q h fun x => some (rest.value ops cs (ρ.push x))
  | .list b _ rest =>
    Query.onList δ (cs 0 (toScope (scope l).property δ ρ)) q fun x =>
      (b.match? ops x l ρ).map (rest.value ops (fun i => cs i.succ))
  | .set (a := a) h b _ rest =>
    let v := cs 0 (toScope (scope l).property δ ρ)
    Query.range δ (fun x => members δ a v x = true) q h fun x =>
      (b.match? ops x l ρ).map (rest.value ops (fun i => cs i.succ))

/-- The return scheme is checked at the header. The last line already
has monadic type. A missed action uses the HOL point. -/
noncomputable def Lines.value (M : Model g.frag) (ops : @Patterns.Ops D _ δ) (m : MonadInfo g.frag)
    {b e l bs n} {qs : Fin n → Site ps} (s : Lines g ns ps sizes m.t b e l bs qs)
    (cs : ∀ i, (qs i).Value δ) (ρ : Env δ l.ctx) : Val δ (applyT m.t b) :=
  match s with
  | .done => cs 0 (toScope (scope l).property δ ρ)
  | .bind (a := a) p rest =>
    let op := cast (congrArg (Val δ) (m.ref_type a b)) ((m.ref a b).eval M δ)
    op (cs 0 (toScope (scope l).property δ ρ)) fun x =>
      ((p.match? ops x l ρ).map (rest.value M ops m (fun i => cs i.succ))).getD
        ((applyT m.t b).denote δ).point

noncomputable def Binders.meaning (M : Model g.frag) (ops : @Patterns.Ops D _ δ) :
    Handler (Binders g ns ps sizes) (Site.Value δ)
  | _, _, _, .set (a := a), cs, ρ => packSet δ a fun y => decide (∃ i, cs i ρ = y)
  | _, _, _, .quant s _ q, cs, ρ => q.value ops cs (s.env δ ρ)
  | _, _, _, .collect s _ q, cs, ρ => q.value ops cs (s.env δ ρ)
  | _, _, _, .image s q, cs, ρ => q.value ops cs (s.env δ ρ)
  | _, _, _, .action m s _ q, cs, ρ => q.value M ops m cs (s.env δ ρ)

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
