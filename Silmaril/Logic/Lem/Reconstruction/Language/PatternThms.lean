module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternBridge
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Pattern

/-! # Reconstruction and preservation of ordered pattern matching -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core
open Pattern (Locals Pat)
open Pattern.Source (toScope)
open Pattern.Linker (scope)

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n} {δ : TyEnv n} {ops : @Ops D n δ} {t : Tree a} {p : Pat M a}

theorem Tree.scope_eq (t : Tree a) (l : Locals n) : t.scope l = t.scope [] ++ l :=
  Proofs.scope_eq t l

theorem Implements.literal {v : Literal a} {c : Pattern.Constant M a}
    (h : c.value.value M δ = v.value ops) : Implements ops (.via (.literal v) .wild) c.pat :=
  .via (by intro x y; simp only [Pattern.Shape.rel, Part.rel, h]) .wild

theorem Implements.constant {k} {c : Pattern.Constant M a}
    (h : c.value.value M δ = ops.constant k a) : Implements ops (.via (.constant k a) .wild) c.pat :=
  .via (by intro x y; simp only [Pattern.Shape.rel, Part.rel, h]) .wild

theorem Implements.ctor {k} {make : Pattern.Closed F (.arr a b)}
    (view : Pattern.View M (.ctor make)) (h : make.value M δ = ops.make k b a)
    (sub : Implements ops t p) : Implements ops (.via (.ctor k b a) t) (.via view p) :=
  .via (by intro x y; simp only [Pattern.Shape.rel, Part.rel, h]) sub

theorem Implements.field {k} (f : Pattern.Field M b a) (h : f.get.value M δ = ops.field k b a)
    (sub : Implements ops t p) : Implements ops (.via (.field k b a) t) (.via f.view p) :=
  .via (by intro x y; simp only [Pattern.Shape.rel, Part.rel, h]) sub

theorem Implements.pair {u : Tree b} {q : Pat M b} (data : Pattern.Includes M Data.model)
    (hp : Implements ops t p) (hq : Implements ops u q) :
    Implements ops (t.pair u) (p.pair data q) := by
  apply Implements.both <;> apply Implements.via <;> first
    | assumption
    | intros; simp [Part.rel, Pattern.Shape.rel, Pattern.Field.fst, Pattern.Field.snd, Term.value]

theorem Implements.scope (h : Implements ops t p) (l : Locals n) : t.scope l = p.scope l :=
  Proofs.scope h l

variable {ns : Elaboration.Namespace} {ps outer : List String} {sizes : List (String × Nat)}
  {values : List (Elaboration.Key × Scheme)} {notes : Notes} {a r : Ty ps.length} {l bound : Locals ps.length}
  {rows : Pattern.Expression.Rows} {R : Pattern.Resolver M ps.length}
  {δ : TyEnv ps.length} {ops : @Ops D _ δ}
  {raw : Surface.Pattern} {b : Binds ns ps sizes raw a bound outer values notes} {p : Pat M a}

theorem binds_iff :
    Nonempty (Binds ns ps sizes raw a bound outer values notes) ↔
      ∃ t : Tree a, Reads ns values ps sizes outer raw t notes ∧ t.scope [] = bound ∧ (bound.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨b⟩; exact ⟨b.tree, b.reads, (b.scope []).trans (List.append_nil _), b.linear⟩
  · rintro ⟨t, h, rfl, lin⟩; exact ⟨⟨t, h, t.scope_eq, lin⟩⟩

/-- Every hit and miss of this original pattern is preserved under the
primitive laws, including the exact assignment on a hit. -/
theorem Binds.match_iff (h : Implements ops b.tree p) (eq : bound ++ l = p.scope l)
    (x : Val δ a) (ρ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx) :
    (eq ▸ b.match? ops x l ρ) = some σ ↔ p.Matches δ x l ρ σ :=
  Proofs.binds_iff h eq x ρ σ

variable {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows}
  {ρ : Env δ l.ctx} {x : Val δ a}

theorem Arms.select_eq {i σ} (h : A.Priority ops ρ x i σ)
    (rhs : ∀ j, (A.sites r j).Value δ) (miss : Val δ r) :
    A.select ops rhs ρ x miss = rhs i (toScope (scope _).property δ σ) :=
  Proofs.select_eq h rhs miss

theorem Arms.sites_eq (h : A.Implements ops B) (r : Ty ps.length) : A.sites r = B.sites r :=
  Proofs.sites_eq h r

/-- Agreement for *all* open branch bodies and miss values. The domains
are indexed by the equal child sites above. -/
theorem Arms.selects (h : A.Implements ops B) (r : Ty ps.length) :
    HEq (A.select (r := r) ops) (B.select (r := r) δ) :=
  Proofs.selects h r

variable {q : Expression.Site ps} {m : Nat} {qs us : Fin m → Expression.Site ps}
  {f : Form ns ps sizes values notes q qs} {g : Pattern.Source.Form R q us}

theorem Aligned.children_eq (h : Aligned ops f g) : qs = us :=
  Proofs.children_eq h

theorem Aligned.meaning_eq (h : Aligned ops f g) : HEq (meaning ops f) (Pattern.Source.meaning δ g) :=
  Proofs.aligned h

/-- The ordered compiler evaluates to the independent source selection.
Strict lowering additionally checks its coverage or initializer hit. -/
theorem Aligned.evaluation {g : Pattern.Source.Form R q qs} (h : Aligned ops f g)
    (lists : Pattern.Includes M Lists.model) (children : ∀ i, (qs i).Code F) :
    (Pattern.Source.code lists g children).eval M δ = meaning ops f (fun i => (children i).eval M δ) := by
  rw [Pattern.Source.evaluation, eq_of_heq h.meaning_eq]

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
