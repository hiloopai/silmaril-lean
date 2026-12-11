module

public import Silmaril.Logic.Lem.Pattern.Number.Terms
public import Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Number.Proofs
open Core

theorem int32_exact (k : Nat) (x : BitVec 32) (hk : k < 2^31) :
    let q := BitVec.ofNat 32 k
    (q.sle x = true ↔ (k : Int) ≤ x.toInt) ∧
      (q.sle x = true → (x - q).toInt = x.toInt - k) := by
  have step : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
  simp only [BitVec.sle_iff_toInt_le, step, iff_self, true_and]
  intro h
  have hx := BitVec.toInt_le (x := x)
  rw [BitVec.toInt_sub, step, Int.bmod_eq_of_le] <;> omega

theorem hol4_word_le {w} (k x : BitVec w) :
    k.sle x = true ↔ (k.msb = x.msb ∧ k.toNat ≤ x.toNat) ∨ (k.msb = true ∧ x.msb = false) := by
  rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
  have := k.isLt
  have := x.isLt
  have : ((2^w : Nat) : Int) = 2^w := by simp
  cases k.msb <;> cases x.msb <;> simp <;> omega

variable {T : TypeModel} {O : @Observations T} {n : Nat} {F : Fragment} {M : Model F} {a b : Ty n}
  (P : Includes M Primitives.model) (δ : TyEnv n) (l : Locals n) (ρ : Env δ l.ctx)
  (name : String)

theorem matches_iff (o : Offset M a) (x : Val δ a) (σ : Env δ (l.ctx.push a)) :
    (o.pat P name).Matches δ x l ρ σ ↔
      o.atLeast.get.value M δ x = true ∧ ρ.push (o.subtract.get.value M δ x) = σ := by
  simp only [Offset.pat, Constant.pat, Pat.Matches, Shape.rel, Pat.scope, exists_eq_left',
    Constant.bool, Term.value, Term.eval]
  grind

theorem subtract_value (o : Ops F a) (x : Val δ a) :
    (o.offset (M := M)).subtract.get.value M δ x =
      o.sub.value M δ x (o.numeral.value M δ) := by
  simp only [Ops.offset, projection, Term.value, Term.eval, eval_lift]
  rfl

theorem nat_agrees (k x : Nat) (σ : Env δ (l.ctx.push .nat)) :
    ((Offset.nat P k).pat P name).Matches δ x l ρ σ ↔
      (Pat.via (View.offset P k) (.bind name)).Matches δ x l ρ σ := by
  refine (matches_iff P δ l ρ name (Offset.nat P k) x σ).trans ?_
  simp only [Offset.nat, Term.value, Includes.eval]
  change (decide (k ≤ x) = true ∧ ρ.push (a := .nat) (x - k) = σ) ↔
    ∃ y : Nat, x = y + k ∧ ρ.push (a := .nat) y = σ
  simp only [Primitives.offset_iff, and_assoc, exists_and_left, exists_eq_left']

theorem compile_cons (o : Offset M a) (D : Includes M Data.model)
    (u : Term F l.ctx a) (other : Term F l.ctx b) (body : Term F (l.ctx.push a) b)
    (cs : List (Clause M l a b)) :
    (compile D u other (o.clause P name body :: cs)).value.eval M δ ρ =
      if (show Bool from o.atLeast.get.value M δ (u.eval M δ ρ))
      then body.eval M δ (ρ.push (o.subtract.get.value M δ (u.eval M δ ρ)))
      else (compile D u other cs).value.eval M δ ρ := by
  let p := o.pat P name
  let x := u.eval M δ ρ
  let y := o.subtract.get.value M δ x
  split
  · rename_i h
    have hit := (matches_iff P δ l ρ name o x (ρ.push y)).mpr ⟨h, rfl⟩
    exact (compile_hit D δ ρ u other (.hit (c := o.clause P name body) (cs := cs) hit)).2
  · rename_i h
    have no : ¬ (p.test D u).eval M δ ρ = true := by
      intro yes
      obtain ⟨σ, hit⟩ := (Pat.test_iff D δ p u ρ ρ).mp yes
      exact h ((matches_iff P δ l ρ name o x σ).mp hit).1
    change (branch D (p.test D u) _ _).eval M δ ρ = _
    simp only [branch, Term.eval, Includes.eval]
    exact ite_eq_right no

variable (R : Resolver M n) (s : Surface.Span) (x : Surface.Name) (k : Nat)

theorem resolve_nat :
    R.resolve l ⟨s, .add x k⟩ .nat =
      .ok ⟨.via (View.offset R.primitives k) (.bind x.val), by change [x.val].Nodup; simp⟩ := by
  rw [Resolver.resolve, Resolver.check]
  rfl

theorem resolve_other (h : a ≠ .nat) :
    R.resolve l ⟨s, .add x k⟩ a =
      match R.offset? k a with
      | some v => .ok ⟨.via v.2 (.bind x.val), by change [x.val].Nodup; simp⟩
      | none => match R.number? k a with
        | some o => if k = 0 then .ok ⟨.bind x.val, by change [x.val].Nodup; simp⟩
          else .ok ⟨o.pat R.primitives x.val, by change [x.val].Nodup; simp⟩
        | none => .error ⟨s, "unresolved numeric offset"⟩ := by
  rw [Resolver.resolve, Resolver.check]
  · cases R.offset? k a with
    | some v => cases v; rfl
    | none =>
      cases R.number? k a with
      | none => rfl
      | some o => by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] <;> rfl
  · exact h

end Silmaril.Logic.Lem.Pattern.Number.Proofs
