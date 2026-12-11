module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Defs

/-! # Source values from open child functions, without a Core body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression

variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {e : Surface.Expr} {T : TypeModel} [O : @Observations T]
  {F : Fragment} {M : Model F} {R : Config M ps.length} (δ : TyEnv ps.length)

abbrev Values (qs : Fin n → Site ps) := ∀ i, (qs i).Value δ

def Use.value (u : Use qs l e a) (cs : Values (T := T) δ qs) : Env δ l.ctx → Val δ a :=
  cast (congrArg (fun c : Adapter.Context _ => Env δ c.2 → Val δ a) (Pattern.Linker.scope l).property.types.symm)
    (cast (congrArg (Site.Value δ) u.same) (cs u.index))

def Items.values (cs : Values (T := T) δ qs) (ρ : Env δ l.ctx) :
    {es : List Surface.Expr} → Items qs l a es → List (Val δ a)
  | _, .nil => []
  | _, .cons u rest => u.value δ cs ρ :: rest.values cs ρ

def members : (k : Sets.Representation M) → Val δ (k.type a) → Val δ (setTy a)
  | .predicate, v => v
  | .nominal k, v => k.members δ _ v

def pack : (k : Sets.Representation M) → Val δ (setTy a) → Val δ (k.type a)
  | .predicate, v => v
  | .nominal k, v => cast (Sets.carrier k.realizes δ a).symm v

def Restriction.mem (cs : Values (T := T) δ qs) (ρ : Env δ l.ctx) :
    {s : Binder} → {a : Ty ps.length} → {p : Pat M a} → Restriction qs R l s p → Val δ a → Prop
  | _, _, _, .name _, _ => True
  | _, _, _, .list u _, x => x ∈ (show List _ from u.value δ cs ρ)
  | _, _, _, .set _ u _, x => members δ R.sets (u.value δ cs ρ) x = true
  | _, _, _, .finite _ us _, x => x ∈ us.values δ cs ρ

/-- The relation has at most one output environment. The alternative
is supplied by the consumer and is observed only on a miss. -/
noncomputable def onMatch (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b) : Val δ b := by
  classical
  exact if h : ∃ σ, p.Matches δ x l ρ σ then next h.choose else miss

open Classical in
noncomputable def Binders.value (cs : Values (T := T) δ qs) :
    {l : Locals ps.length} → {seen : List String} → {bs : List Binder} → {a : Ty ps.length} →
    {q : Query a} → Binders qs R l seen bs q → Env δ l.ctx → Val δ a
  | _, _, _, _, _, .test x, ρ => x.value δ cs ρ
  | _, _, _, _, _, .list x g, ρ => if (show Bool from g.value δ cs ρ) then [x.value δ cs ρ] else []
  | _, _, _, _, _, .set _ x g, ρ => fun y => decide (g.value δ cs ρ = true ∧ x.value δ cs ρ = y)
  | l, _, _, _, _, .quant (p := p) (u := u) d _ xs, ρ =>
    if u then decide (∀ x σ, d.mem δ cs ρ x → p.Matches δ x l ρ σ → xs.value cs σ = true)
    else decide (∃ x σ, d.mem δ cs ρ x ∧ p.Matches δ x l ρ σ ∧ xs.value cs σ = true)
  | _, _, _, _, _, .collect (p := p) x _ _ xs, ρ =>
    List.flatMap (fun y => onMatch δ p ρ y (xs.value cs) []) (x.value δ cs ρ)
  | l, _, _, _, _, .image (p := p) d _ xs, ρ => fun y =>
    decide (∃ x σ, d.mem δ cs ρ x ∧ p.Matches δ x l ρ σ ∧ xs.value cs σ y = true)

/-- Specialize the original module reference, including the possible
reversal of the two scheme parameters. No monad laws are postulated. -/
def bindValue (M : Model F) (m : MonadInfo F) (a b : Ty ps.length) : Val δ (bindTy m.t a b) :=
  cast (congrArg (Val δ) (m.ref_type a b)) ((m.ref a b).eval M δ)

noncomputable def Actions.valueIn (N : Model F) {m : MonadInfo F} (cs : Values (T := T) δ qs) :
    {l : Locals ps.length} → {bs : List (Surface.Pattern × Surface.Expr)} →
    Actions qs R m b e l bs → Env δ l.ctx → Val δ (applyT m.t b)
  | _, _, .done x, ρ => x.value δ cs ρ
  | _, _, .bind (a := a) (p := p) x _ h xs, ρ =>
    bindValue δ N m a b (x.value δ cs ρ) fun y =>
      xs.valueIn N cs (p.matches_of_irrefutable δ y ρ h).choose
  | _, _, .bindCase (a := a) (p := p) miss x _ _ xs, ρ =>
    bindValue δ N m a b (x.value δ cs ρ) fun y =>
      onMatch δ p ρ y (xs.valueIn N cs) (N arbitraryScheme miss (fun _ => (applyT m.t b).denote δ))

noncomputable abbrev Actions.value {m : MonadInfo F} (cs : Values (T := T) δ qs)
    {l : Locals ps.length} {bs : List (Surface.Pattern × Surface.Expr)} (xs : Actions qs R m b e l bs) :=
  xs.valueIn δ M cs

open Classical in
noncomputable def Form.valueIn (N : Model F) (cs : Values (T := T) δ qs) :
    {node : Surface.ExprNode} → {a : Ty ps.length} → Form qs R l node a → Env δ l.ctx → Val δ a
  | _, _, .list us, ρ => us.values δ cs ρ
  | _, _, .empty, _ => pack δ R.sets (fun _ => false)
  | _, _, .set _ us, ρ => pack δ R.sets (fun y => decide (y ∈ us.values δ cs ρ))
  | _, _, .quant _ xs, ρ => xs.value δ cs ρ
  | _, _, .collect _ xs, ρ => xs.value δ cs ρ
  | _, _, .image xs, ρ => pack δ R.sets (xs.value δ cs ρ)
  | _, _, .action _ xs, ρ => xs.valueIn δ N cs ρ

noncomputable abbrev Form.value (cs : Values (T := T) δ qs) {node : Surface.ExprNode} {a : Ty ps.length}
    (tag : Form qs R l node a) := tag.valueIn δ M cs

/-- Keep the resolved patterns and nominal carriers. Read the do module's
bind and any licensed completion in the model supplying the children. -/
noncomputable def valueIn (R : Config M ps.length) (N : Model F) (δ : TyEnv ps.length) :
    Handler (forms R) (Site.Value δ) := fun {q} {_} {_} tag cs =>
  cast (congrArg (fun c : Adapter.Context _ => Env δ c.2 → Val δ q.type)
    (Adapter.locals_context q.locals q.ctx)) (Form.valueIn δ N cs tag)

/-- Direct open denotation in the lexical scope of the source form. -/
noncomputable def value (R : Config M ps.length) (δ : TyEnv ps.length) :
    Handler (forms R) (Site.Value δ) := valueIn R M δ

end Silmaril.Logic.Lem.Sugar.Source.Meaning
