module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Defs

import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (TypeModel Model TyEnv)

variable {s : Signature} {T : TypeModel} {F : Core.Fragment}
  {ν : Assignment s.params.sizes.length} {ns : Elaboration.Namespace}
  {get : Lookup F} {M : @Model (Vector.types T) F} {ok : Satisfies s.scheme.ranges ν}
  {X : Forms s.params.types} {μ : Meanings (Vector.types T) X}

theorem locals_find (ls : Locals s) (x : String) :
    (names ls).finIdxOf? x = (ls.findFinIdx? fun b => b.1 == x).map (Fin.cast (List.length_map Prod.fst).symm) := by
  induction ls with
  | nil => rfl
  | cons b bs ih =>
    change (b.1 :: names bs).finIdxOf? x = _
    simp only [List.finIdxOf?_cons, List.findFinIdx?_cons]
    split
    · rfl
    · rw [ih, Option.map_map, Option.map_map]; rfl

variable {ps ls : List String} {Γ : Core.Ctx ps.length ls.length} {e : Surface.ExprNode}
  {Y : Forms ps} {a b : Core.Ty ps.length}

theorem cast_denote (t : Tree get ns ps Y ls Γ e a) (h : a = b)
    (δ : TyEnv ps.length) (m : Meanings (Vector.types T) Y) (ρ : @Core.Env _ _ (Vector.types T) δ Γ) :
    letI := Vector.types T
    (h ▸ t : Tree get ns ps Y ls Γ e b).denote M δ (m δ) ρ = h ▸ t.denote M δ (m δ) ρ := by
  cases h; rfl

private theorem cast_eval {n d} {a b : Core.Ty n} {Γ : Core.Ctx n d} (t : Core.Term F Γ a) (h : a = b)
    (δ : TyEnv n) (ρ : @Core.Env _ _ (Vector.types T) δ Γ) :
    letI := Vector.types T
    (h ▸ t : Core.Term F Γ b).eval M δ ρ = h ▸ t.eval M δ ρ := by
  cases h; rfl

private abbrev Subtree (get : Lookup F) (ns : Elaboration.Namespace) (Y : Forms ps) (q : Site ps) :=
  Tree get ns ps Y q.locals q.ctx q.node q.type

private def twins {q r : Site ps} (u : Subtree get ns Y q) (v : Subtree get ns Y r) (i : Fin 2) :
    Subtree get ns Y (two q r i) := Fin.cases u (fun _ => v) i

open Varying (Incoming payloads)
variable {w : Elaboration.Frame} {gs : Resolution w.frag s} {hd : w.types = Vector.types T}
  {P : Incoming w → Prop} {m : Incoming w → Meanings (Vector.types T) X}

theorem close_payloads (M : Incoming w) {a b : s.params.Ty} (c : Capture s a)
    (ls : Locals s) (u : Expr w.frag s.scheme.ranges (ctx (c.scope ls)) b) :
    payloads w M ν ok (c.close ls u) → payloads w M ν ok u := by
  induction c generalizing ls b with
  | wild | bind => exact id
  | both p q hp hq => exact fun h => hq _ _ (hp _ _ h)
  | item _ _ _ ih | part _ _ _ _ ih => exact ih _ _

theorem payloads_bind (M : Incoming w) {n k d} {cs : List (Constraint k)} {Γ : Context n k d}
    (ν : Assignment k) (ok : Satisfies cs ν) (q : Quantifiers.FullMap w.frag) (all : Bool)
    (a : Ty n k) (b : Expr w.frag cs (Γ.push a) .bool) :
    payloads w M ν ok (Quantifiers.bind q all a b) ↔
      M _ (q _ .all) = w.runtime _ (q _ .all) ∧ payloads w M ν ok b := by
  cases all <;> simp [Quantifiers.bind, Quantifiers.negate, payloads, Varying.payload, Core.Term.erase]

private theorem faithful_at {D : TypeModel} (hd : w.types = D) (M : Incoming w)
    {q : Quantifiers.FullMap w.frag} (h : Quantifiers.Faithful w.runtime q)
    (pin : M _ (q _ .all) = w.runtime _ (q _ .all)) :
    Quantifiers.Faithful (Varying.atModel hd M) q := by
  cases hd
  refine Eq.trans ?_ h
  funext s op
  cases op
  exact pin

theorem read_across {ls : Locals s} {a k : s.params.Ty} {u : Expr w.frag s.scheme.ranges (ctx ls) a}
    (globals : ∀ ls p g key, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.valid p g key →
      Varying.Reads hd gs.ns ok P m ls (.ident p) g.expr)
    (inserted : ∀ ls p a t, ls.findFinIdx? (fun x => x.1 == p.root.val) = none → gs.inserted ls p a t →
      Varying.Reads hd gs.ns ok P m ls (.ident p) t)
    (nums : ∀ ls raw n a t, gs.numeral ls raw n a t → Varying.Reads hd gs.ns ok P m ls (.lit (.num raw n)) t)
    (full : ∀ q, gs.full q → Quantifiers.Faithful w.runtime q)
    (h : LowersIn gs ls e u k) : Varying.Reads hd gs.ns ok P m ls e u := by
  let _ := Vector.types T
  induction h with
  | @var ls p i plain hit =>
    let j := i.cast (List.length_map Prod.fst).symm
    have found : (names ls).finIdxOf? p.root.val = some j := by rw [locals_find, hit]; rfl
    have eq : context ν ls j = (ls.get i).2.erase ν := ctx_get ls i ν
    refine ⟨eq ▸ Tree.var plain found, fun M hm h δ ρ => ?_⟩
    rw [cast_denote]
    simp only [Source.var, Expr.eval, cast_eval]
    rfl
  | global h g => exact globals _ _ _ _ h g
  | inserted h g => exact inserted _ _ _ _ h g
  | @quant ls all x bs body a b q logical fresh distinct _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.form (.inr (.inl (.quant a fresh distinct))) (fun _ => t), fun M hm h δ ρ => ?_⟩
    obtain ⟨pin, child⟩ := (payloads_bind M ν ok q all a b).mp h
    have law := faithful_at hd M (full q logical) pin
    exact (congrArg (Quantifiers.truth all) (funext fun y => ht M hm child δ (ρ.push y))).trans
      (Quantifiers.eval_bind_eq law all a b ν ok δ ρ).symm
  | numeral h => exact nums _ _ _ _ _ h
  | bool => exact ⟨.bool, fun _ _ _ _ _ => rfl⟩
  | bit => exact ⟨.form (.inl (.bit (qs := Fin.elim0))) (fun i => i.elim0), fun _ _ _ _ _ => rfl⟩
  | size w => exact ⟨.form (.inr (.inl (.size _ w))) (fun i => i.elim0), fun _ _ _ _ _ => rfl⟩
  | paren _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.paren t, ht⟩
  | block _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.block t, ht⟩
  | binop _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.binop t, ht⟩
  | typed ann _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.form (.inr (.inl (.typed ann))) (fun _ => t), ht⟩
  | @convert ls x a b e same _ ih | @keyedConvert ls x a b e same _ _ _ _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨same ν ok ▸ t, fun M hm h δ ρ => by rw [cast_denote, ht M hm h]; rfl⟩
  | app _ _ hf hx =>
    obtain ⟨f, hf⟩ := hf
    obtain ⟨x, hx⟩ := hx
    exact ⟨.app f x, fun M hm h δ ρ => congr (hf M hm h.1 δ ρ) (hx M hm h.2 δ ρ)⟩
  | lam linear dom _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.form (.inr (.inl (.lam linear dom))) (fun _ => t), fun M hm h δ ρ => funext fun x => ht M hm h δ (ρ.push x)⟩
  | @patternLam ls p rest e a b c v linear cap _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.form (.inr (.inl (.patternLam c linear cap))) (fun _ => t), fun M hm h δ ρ => funext fun x => ?_⟩
    exact (ht M hm (close_payloads M c ls v h.2) δ (c.extend ν ok δ x ls ρ)).trans (c.lambda_eq ν ok δ ls ρ v x).symm
  | functionOne _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.form (.inr (.inl .functionOne)) (fun _ => t), ht⟩
  | @patternLet ls b p e a z u c v shape linear cap _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨t, ht⟩ := hv
    refine ⟨.form (.inr (.inl (.patternLet c shape linear cap))) (twins x t), fun M hm h δ ρ => ?_⟩
    exact (congrArg (fun y => t.denote (Varying.atModel hd M) δ _ (env ν δ _ (c.extend ν ok δ y ls ρ))) (hx M hm h.2 δ ρ)).trans
      ((ht M hm (close_payloads M c ls v h.1.2) δ _).trans (c.lambda_eq ν ok δ ls ρ v _).symm)
  | @matchOne ls x p e a b u c v linear cap _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨t, ht⟩ := hv
    refine ⟨.form (.inr (.inl (.matchOne c linear cap))) (twins x t), fun M hm h δ ρ => ?_⟩
    exact (congrArg (fun y => t.denote (Varying.atModel hd M) δ _ (env ν δ _ (c.extend ν ok δ y ls ρ))) (hx M hm h.2 δ ρ)).trans
      ((ht M hm (close_payloads M c ls v h.1.2) δ _).trans (c.lambda_eq ν ok δ ls ρ v _).symm)
  | letIn shape fresh _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨t, ht⟩ := hv
    refine ⟨.form (.inr (.inl (.letIn shape fresh))) (twins x t), fun M hm h δ ρ => ?_⟩
    exact (congrArg (fun y => t.denote (Varying.atModel hd M) δ _ (env ν δ _ (ρ.push y))) (hx M hm h.2 δ ρ)).trans (ht M hm h.1 δ _)
  | ite _ _ _ hc ht hf =>
    obtain ⟨c, hc⟩ := hc
    obtain ⟨t, ht⟩ := ht
    obtain ⟨f, hf⟩ := hf
    refine ⟨.ite c t f, fun M hm h δ ρ => ?_⟩
    simp only [Tree.denote, Expr.eval, ht M hm h.1.2, hf M hm h.2]
    congr 2
    exact hc M hm h.1.1.2 δ ρ
  | pair _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    exact ⟨.pair x y, fun M hm h δ ρ => congrArg₂ Prod.mk (hx M hm h.1.2 δ ρ) (hy M hm h.2 δ ρ)⟩
  | tuple _ _ _ hu hv =>
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    exact ⟨.tuple x y, fun M hm h δ ρ => congrArg₂ Prod.mk (hx M hm h.1.2 δ ρ) (hy M hm h.2 δ ρ)⟩
  | literal _ ih =>
    exact ⟨.form (.inl .literal) (fun i => (ih i).choose), fun M hm h δ ρ => funext fun i => (ih i).choose_spec M hm (h i) δ ρ⟩
  | @index ls x first a w xs i lt _ pos ih =>
    obtain ⟨t, ht⟩ := ih
    let j : Fin (w.eval ν) := ⟨i.eval ν, lt ν ok⟩
    exact ⟨.form (.inl (.index j ⟨i, pos, rfl⟩)) (fun _ => t), fun M hm h δ ρ => congrFun (ht M hm h δ ρ) j⟩
  | @slice ls x first last a w xs lo hi count eqn fits _ left right ih =>
    obtain ⟨t, ht⟩ := ih
    have bound : lo.eval ν + count.eval ν ≤ w.eval ν := (eqn ν ok).le.trans (fits ν ok)
    exact ⟨.form (.inl (.slice _ ⟨lo, left, rfl⟩ ⟨hi, right, (eqn ν ok).symm⟩ bound)) (fun _ => t),
      fun M hm h δ ρ => funext fun j => congrFun (ht M hm h δ ρ) (Pattern.sliceIndex _ _ bound j)⟩

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
