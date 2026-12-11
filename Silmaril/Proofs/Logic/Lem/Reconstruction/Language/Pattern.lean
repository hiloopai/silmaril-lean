module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternBridge

/-! # Correspondence with ordered matching -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Proofs
open Core
open Pattern (Locals Pat)

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n} {δ : TyEnv n} {ops : @Ops D n δ} {t : Tree a} {p : Pat M a}

private abbrev Test (δ : TyEnv n) (a : Ty n) := Σ s : Locals n → Locals n,
  @Val _ D δ a → (l : Locals n) → Env δ l.ctx → Env δ (s l).ctx → Prop

private def project (rel : Val δ a → Val δ b → Prop) (f : @Test D _ δ b) : @Test D _ δ a :=
  ⟨f.1, fun x l ρ σ => ∃ y, rel x y ∧ f.2 y l ρ σ⟩

private def both (f g : @Test D _ δ a) : @Test D _ δ a :=
  ⟨fun l => g.1 (f.1 l), fun x l ρ σ => ∃ τ, f.2 x l ρ τ ∧ g.2 x (f.1 l) τ σ⟩

private theorem same (h : Implements ops t p) :
    (⟨t.scope, t.Matches ops⟩ : @Test D _ δ a) = ⟨p.scope, p.Matches δ⟩ := by
  induction h with
  | wild | bind => rfl
  | via agree _ ih => exact congrArg₂ project (funext fun x => funext fun y => propext (agree x y)) ih
  | both _ _ ih jh => exact congrArg₂ both ih jh

theorem scope (h : Implements ops t p) (l : Locals n) : t.scope l = p.scope l :=
  congrArg (fun T => T.1 l) (same h)

private noncomputable def pick {α : Type} (p : α → Prop) : Option α :=
  open Classical in
  if h : ∃ x, p x then some h.choose else none

private theorem pick_iff {α} {f : α → Prop} (h : ∀ x y, f x → f y → x = y) (x : α) :
    pick f = some x ↔ f x := by
  unfold pick
  split
  next h' => exact ⟨fun e => Option.some.inj e ▸ h'.choose_spec,
    fun k => congrArg some (h _ _ h'.choose_spec k)⟩
  next h' => exact ⟨fun e => (nomatch e), fun k => (h' ⟨x, k⟩).elim⟩

private theorem pick_eq {α} (x : α) : pick (fun y => x = y) = some x :=
  (pick_iff (fun _ _ e f => e.symm.trans f) x).mpr rfl

private theorem match_eq (x : Val δ a) (l : Locals n) (ρ : Env δ l.ctx) :
    t.match? ops x l ρ = pick (t.Matches ops x l ρ) := by
  cases t with
  | wild | bind => exact (pick_eq _).symm
  | via | both => rfl

theorem match_iff (h : Implements ops t p) (x : Val δ a) (l : Locals n) (ρ : Env δ l.ctx)
    (σ : Env δ (p.scope l).ctx) :
    (scope h l ▸ t.match? ops x l ρ) = some σ ↔ p.Matches δ x l ρ σ := by
  have e {f g : @Test D _ δ a} (eq : f = g) (hl : f.1 l = g.1 l) :
      (hl ▸ pick (f.2 x l ρ)) = pick (g.2 x l ρ) := by cases eq; rfl
  rw [match_eq, e (same h)]
  exact pick_iff (fun _ _ => p.matches_unique δ x ρ) σ

variable {ns : Elaboration.Namespace} {ps outer : List String} {sizes : List (String × Nat)}
  {values : List (Elaboration.Key × Scheme)} {notes : Notes} {a r : Ty ps.length} {l bound : Locals ps.length}
  {rows : Pattern.Expression.Rows} {R : Pattern.Resolver M ps.length}
  {δ : TyEnv ps.length} {ops : @Ops D _ δ}
  {raw : Surface.Pattern} {b : Binds ns ps sizes raw a bound outer values notes} {p : Pat M a}

theorem binds_iff (h : Implements ops b.tree p) (eq : bound ++ l = p.scope l)
    (x : Val δ a) (ρ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx) :
    (eq ▸ b.match? ops x l ρ) = some σ ↔ p.Matches δ x l ρ σ := by
  have trans {u v w : Locals ps.length} (f : u = v) (g : v = w) (y : Option (Env δ u.ctx)) :
      (g ▸ (f ▸ y : Option (Env δ v.ctx)) : Option (Env δ w.ctx)) = (f.trans g ▸ y) := by cases f; cases g; rfl
  rw [Binds.match?, trans]
  exact match_iff h x l ρ σ

variable {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows}

theorem locals_eq (h : A.Implements ops B) (i : Fin rows.length) :
    A.bound i ++ l = (B.pat i).scope l :=
  ((A.pat i).scope l).symm.trans (scope (h i) l)

theorem sites_eq (h : A.Implements ops B) (r : Ty ps.length) : A.sites r = B.sites r :=
  funext fun i => congrArg (fun ls => Pattern.Source.atScope ls (rows.get i).2 r) (locals_eq h i)

private abbrev Row (D : TypeModel) (δ : TyEnv n) (a : Ty n) (l : Locals n) :=
  Σ out : Locals n, @Val _ D δ a → Env δ l.ctx → Env δ out.ctx → Prop

private theorem equal_row {u v : Locals ps.length} (e : u = v)
    {f : Val δ a → Env δ l.ctx → Option (Env δ u.ctx)} {g : Val δ a → Env δ l.ctx → Env δ v.ctx → Prop}
    (h : ∀ x ρ σ, (e ▸ f x ρ) = some σ ↔ g x ρ σ) :
    (⟨u, fun x ρ σ => f x ρ = some σ⟩ : Row D δ a l) = ⟨v, g⟩ := by
  cases e
  exact congrArg (Sigma.mk u) (funext fun x => funext fun ρ => funext fun σ => propext (h x ρ σ))

private noncomputable def select (ts : Fin rows.length → Row D δ a l)
    (bs : ∀ i, (Pattern.Source.atScope (ts i).1 (rows.get i).2 r).Value δ)
    (ρ : Env δ l.ctx) (x : Val δ a) (miss : Val δ r) : Val δ r :=
  open Classical in
  if h : ∃ i σ, (ts i).2 x ρ σ ∧ ∀ j < i, ¬ ∃ τ, (ts j).2 x ρ τ then
    bs h.choose (Pattern.Source.toScope (Pattern.Linker.scope _).property δ h.choose_spec.choose)
  else miss

theorem selects (h : A.Implements ops B) (r : Ty ps.length) :
    HEq (A.select (r := r) ops) (B.select (r := r) δ) := by
  let ts : Fin rows.length → Row D δ a l :=
    fun i => ⟨A.bound i ++ l, fun x ρ σ => (A.pat i).match? ops x l ρ = some σ⟩
  let us : Fin rows.length → Row D δ a l := fun i => ⟨(B.pat i).scope l, fun x ρ σ => (B.pat i).Matches δ x l ρ σ⟩
  have eq : ts = us := funext fun i => equal_row (locals_eq h i) (binds_iff (h i) (locals_eq h i))
  change HEq (select (r := r) ts) (select (r := r) us)
  rw [eq]

open Expression (Site)
open Pattern.Source (atScope toScope)
open Pattern.Expression (pack packed)
variable {q : Site ps} {m : Nat} {qs us : Fin m → Site ps}
  {f : Form ns ps sizes values notes q qs} {g : Pattern.Source.Form R q us}

theorem children_eq (h : Aligned ops f g) : qs = us := by
  cases h with
  | input _ _ _ h => rw [sites_eq h]
  | function _ _ _ h => exact sites_eq h _

private abbrev Selection (D : TypeModel) (δ : TyEnv ps.length) (l : Locals ps.length) (a r : Ty ps.length)
    (qs : Fin m → Site ps) :=
  (∀ i, @Site.Value _ D δ (qs i)) → Env δ l.ctx → Val δ a → Val δ r → Val δ r

variable {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}

private def input (s : Pattern.Linker.SameScope l ls Γ) (src : Surface.Expr)
    (qs : Fin m → Site ps) (sel : Selection D δ l a r qs)
    (children : ∀ i, Site.Value δ (Fin.cons (α := fun _ => Site ps) (atScope l src a) qs i)) (ρ : Env δ Γ) : Val δ r :=
  let env := s.env δ ρ
  let x := children 0 (toScope (Pattern.Linker.scope _).property δ env)
  sel (fun i => children i.succ) env x (r.denote δ).point

private def function {k} (s : Pattern.Linker.SameScope l ls Γ) (ts : Ctx ps.length (k+1))
    (qs : Fin m → Site ps) (sel : Selection D δ l (packed ts) r qs)
    (children : ∀ i, (qs i).Value δ) (ρ : Env δ Γ) : Val δ (Ty.arrows ts r) :=
  Curried.curry δ ts r fun xs => sel children (s.env δ ρ) (pack δ ts xs) (r.denote δ).point

private theorem congrSel {φ : (Fin m → Site ps) → Type}
    (z : ∀ xs, Selection D δ l a r xs → φ xs)
    {u : Selection D δ l a r qs} {v : Selection D δ l a r us}
    (eq : qs = us) (eqv : HEq u v) : HEq (z qs u) (z us v) := by cases eq; cases eqv; rfl

theorem aligned (h : Aligned ops f g) : HEq (meaning ops f) (Pattern.Source.meaning δ g) := by
  cases h with
  | input s _ _ h => exact congrSel (input s _) (sites_eq h _) (selects h _)
  | function s ts _ h => exact congrSel (function s ts) (sites_eq h _) (selects h _)

theorem scope_eq {a : Ty n} (t : Tree a) (l : Locals n) : t.scope l = t.scope [] ++ l := by
  induction t generalizing l with
  | wild | bind => rfl
  | via _ _ ih => exact ih l
  | both p q hp hq => simp only [Tree.scope, hq (p.scope [] ++ l), hq (p.scope []), hp l, List.append_assoc]

variable {ρ : Env δ l.ctx} {x : Val δ a}

private theorem unique {i j σ τ} (h : A.Priority ops ρ x i σ) (k : A.Priority ops ρ x j τ) :
    i = j ∧ HEq σ τ := by
  have eq := le_antisymm (le_of_not_gt fun lt => h.2 j lt ⟨τ,k.1⟩) (le_of_not_gt fun lt => k.2 i lt ⟨σ,h.1⟩)
  subst j
  exact ⟨rfl, heq_of_eq (Option.some.inj (h.1.symm.trans k.1))⟩

theorem select_eq {i σ} (h : A.Priority ops ρ x i σ) (rhs : ∀ j, (A.sites r j).Value δ) (miss : Val δ r) :
    A.select ops rhs ρ x miss = rhs i (toScope (Pattern.Linker.scope _).property δ σ) := by
  have hit : ∃ j τ, A.Priority ops ρ x j τ := ⟨i,σ,h⟩
  rw [Arms.select, dite_eq_left hit]
  obtain ⟨rfl,he⟩ := unique h hit.choose_spec.choose_spec
  rw [eq_of_heq he]

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Proofs
