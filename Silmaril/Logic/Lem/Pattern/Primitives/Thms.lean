module

public import Silmaril.Logic.Lem.Pattern.Primitives.Defs
public import Silmaril.Logic.Lem.Pattern.Thms
public import Silmaril.Logic.Lem.Pattern.Observation.Thms

/-! # Certified primitives and derived patterns -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

/-- Sufficient laws for a constructor, without assuming a complete constructor family. -/
theorem ctor_iff {α β : Type} (make : β → α) (test : α → Bool) (select : α → β)
    (intro : ∀ y, test (make y) = true ∧ select (make y) = y)
    (elim : ∀ x, test x = true → make (select x) = x) (x : α) (y : β) :
    x = make y ↔ test x = true ∧ select x = y :=
  ⟨fun h => h.symm ▸ intro y, fun ⟨ht, hy⟩ => hy ▸ (elim x ht).symm⟩

namespace Primitives

theorem offset_iff (k x y : Nat) : x = y + k ↔ decide (k ≤ x) = true ∧ x - k = y := by
  simp only [decide_eq_true_eq]
  omega

theorem cons_iff {α : Type} (point : α) (xs : List α) (y : α × List α) :
    xs = y.1 :: y.2 ↔ (!xs.isEmpty) = true ∧ splitList point xs = y := by
  cases xs <;> cases y <;> simp [splitList]

end Primitives

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat} {a b : Ty n}
  (D : Includes M Data.model) (P : Includes M Primitives.model)

def Field.fst (a b : Ty n) : Field M (.prod a b) a where
  get := (Data.fst a b).map D.hom
  select u := .app ((Data.fst a b).map D.hom) u
  route? := some ⟨[], [false], fun δ x _ =>
    ⟨x.1, by simp only [Shape.rel, Term.value, Includes.eval, Data.eval_fst], fun _ => rfl⟩⟩
  law _ _ _ := rfl

def Field.snd (a b : Ty n) : Field M (.prod a b) b where
  get := (Data.snd a b).map D.hom
  select u := .app ((Data.snd a b).map D.hom) u
  route? := some ⟨[], [true], fun δ x _ =>
    ⟨x.2, by simp only [Shape.rel, Term.value, Includes.eval, Data.eval_snd], fun _ => rfl⟩⟩
  law _ _ _ := rfl

def Constant.bool (v : Bool) : Constant M (.bool : Ty n) where
  value := .bool v
  test u := .app ((Primitives.boolEq v).map P.hom) u
  route? := some ⟨[([], v)], [], fun _ x h => ⟨x, ⟨h _ (.head _), rfl⟩, fun _ => rfl⟩⟩
  law δ ρ u := by
    simp only [Term.eval, Includes.eval]
    exact decide_eq_true_iff (p := (show Bool from u.eval M δ ρ) = v)

/-- Bound unary expansion during coverage checking. Larger patterns still match normally. -/
def unaryLimit : Nat := 64

def Constant.nat (k : Nat) : Constant M (.nat : Ty n) where
  value := (Data.numeral k).map D.hom
  test u := .app ((Primitives.natEq k).map P.hom) u
  route? := if k > unaryLimit then none else some ⟨Cube.numeral k, [], fun δ x h => by
    simp only [Shape.rel, Term.value, Includes.eval, Data.eval_numeral]
    exact ⟨x, ⟨Cube.numeral_sound k x h, rfl⟩, fun _ => rfl⟩⟩
  law δ ρ u := by
    simp only [Term.value, Term.eval, Includes.eval]
    exact decide_eq_true_iff (p := (show Nat from u.eval M δ ρ) = k)

def View.offset (k : Nat) : View M (.offset (n := n) k) where
  test u := .app ((Primitives.atLeast k).map P.hom) u
  select u := .app ((Primitives.subtract k).map P.hom) u
  route? := if k > unaryLimit then none else
    some ⟨Cube.successors k, List.replicate k false, fun _ x h => Cube.successors_sound k x h⟩
  law δ ρ u y := by
    simp only [Term.eval, Includes.eval]
    exact Primitives.offset_iff k (u.eval M δ ρ) y

def View.nil (a : Ty n) : View M (.nil a) where
  test u := .app ((Primitives.empty a).map P.hom) u
  select u := u
  route? := some ⟨[([], false)], [], fun _ xs h => match xs with
    | [] => ⟨[], ⟨rfl, rfl⟩, fun _ => rfl⟩
    | _ :: _ => Bool.noConfusion (h _ (.head _))⟩
  law δ ρ u _ := by
    simp only [Term.eval, Includes.eval]
    exact and_congr_left fun _ => List.isEmpty_iff.symm

def View.cons (a : Ty n) : View M (.cons a) where
  test u := .app ((Primitives.nonempty a).map P.hom) u
  select u := .app ((Primitives.uncons a).map P.hom) u
  route? := some ⟨[([], true)], [false], fun _ xs h => match xs with
    | [] => Bool.noConfusion (h _ (.head _))
    | x :: xs => ⟨(x, xs), rfl, fun _ => rfl⟩⟩
  law δ ρ u y := by
    simp only [Term.eval, Includes.eval]
    exact Primitives.cons_iff (a.denote δ).point (u.eval M δ ρ) y

def Pat.alias (p : Pat M a) (name : String) : Pat M a := .both p (.bind name)

def Pat.pair (p : Pat M a) (q : Pat M b) : Pat M (.prod a b) :=
  .both (.via (Field.fst D a b).view p) (.via (Field.snd D a b).view q)

theorem Pat.linear_pair_iff (p : Pat M a) (q : Pat M b) :
    (Pat.pair D p q).Linear ↔ p.Linear ∧ q.Linear ∧
      ∀ x ∈ (q.scope []).map Prod.fst, x ∉ (p.scope []).map Prod.fst := by
  change ((q.scope (p.scope [])).map Prod.fst).Nodup ↔ _
  rw [scope_eq, List.map_append, List.nodup_append, and_left_comm]
  grind only [Linear]

def Pat.cons (p : Pat M a) (q : Pat M (.list a)) : Pat M (.list a) :=
  .via (View.cons P a) (.pair D p q)

def Pat.sequence (items : List (Pat M a)) : Pat M (.list a) :=
  items.foldr (Pat.cons D P) (.via (View.nil P a) .wild)

variable (δ : TyEnv n) (l : Locals n) (ρ : Env δ l.ctx)

theorem Pat.matches_field (f : Field M a b) (p : Pat M b) (x : Val δ a)
    (σ : Env δ (p.scope l).ctx) :
    (Pat.via f.view p).Matches δ x l ρ σ ↔ p.Matches δ (f.get.value M δ x) l ρ σ := by
  simp only [Pat.Matches, Shape.rel, exists_eq_left']

theorem Constant.matches (c : Constant M a) (x : Val δ a) (σ : Env δ l.ctx) :
    c.pat.Matches δ x l ρ σ ↔ x = c.value.value M δ ∧ ρ = σ := by
  simp [Constant.pat, Pat.Matches, Shape.rel, and_assoc]

theorem Pat.matches_pair (p : Pat M a) (q : Pat M b) (x : Val δ a) (y : Val δ b)
    (σ : Env δ (q.scope (p.scope l)).ctx) :
    (p.pair D q).Matches δ (x, y) l ρ σ ↔
      ∃ τ, p.Matches δ x l ρ τ ∧ q.Matches δ y (p.scope l) τ σ := by
  simp only [Pat.pair, Pat.Matches, Shape.rel, exists_eq_left', Field.fst, Field.snd,
    Term.value, Includes.eval, Data.eval_fst, Data.eval_snd, Pat.scope]

theorem Pat.matches_cons (p : Pat M a) (q : Pat M (.list a)) (xs : List (Val δ a))
    (σ : Env δ (q.scope (p.scope l)).ctx) :
    (p.cons D P q).Matches δ xs l ρ σ ↔
      ∃ h t, xs = h :: t ∧ ∃ τ, p.Matches δ h l ρ τ ∧ q.Matches δ t (p.scope l) τ σ :=
  ⟨fun ⟨⟨h, t⟩, e, m⟩ => ⟨h, t, e, (Pat.matches_pair D δ l ρ p q h t σ).mp m⟩,
   fun ⟨h, t, e, m⟩ => ⟨(h, t), e, (Pat.matches_pair D δ l ρ p q h t σ).mpr m⟩⟩

end Silmaril.Logic.Lem.Pattern
