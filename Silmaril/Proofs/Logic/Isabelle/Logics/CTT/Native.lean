module

public import Silmaril.Logic.Isabelle.Logics.CTT.Native
public import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Evaluation
public import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Source

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics.CTT Native Sets
open Silmaril.Logic.TypeTheory.ExtensionalMLTT
open Silmaril.Logic.SetTheory (numeral_mem_omega)

universe u
noncomputable section

variable {xs : List String} {k : ℕ} {s : Kind} {Γ : List (Ty true)} {Δ : ECtx}
variable {ρ : Env.{u}} {ν : String → ZFSet.{u}} {β : Fin k → ZFSet.{u}}

private def Agree (xs : List String) (ν : String → ZFSet.{u})
    (β : Fin k → ZFSet.{u}) (ρ : Env.{u}) : Prop :=
  (∀ i : Fin k, ρ i.val = β i) ∧ ∀ n x, xs[n]? = some x → ρ (n + k) = ν x

private theorem Agree.extend (h : Agree xs ν β ρ) (x : ZFSet.{u}) :
    Agree xs ν (Fin.cons x β) (push ρ x) := by
  constructor
  · intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    simpa using h.1 j
  · exact fun n y g => h.2 n y g

private theorem Agree.drop {x : String} (h : Agree (x :: xs) ν Fin.elim0 ρ) :
    Agree xs ν Fin.elim0 (ρ ∘ Nat.succ) :=
  ⟨fun i => i.elim0, fun n y g => h.2 (n + 1) y g⟩

private theorem rec_eq {z n : ZFSet.{u}} {f g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ ZFSet.omega, ∀ y, f x y = g x y) :
    SetSem.natrec z f n = SetSem.natrec z g n := by
  by_cases hn : ∃ i : ℕ, Silmaril.Logic.SetTheory.numeral i = n
  · obtain ⟨i, rfl⟩ := hn
    simp only [SetSem.natrec_numeral]
    induction i with
    | zero => rfl
    | succ i ih =>
      change f _ _ = g _ _
      rw [ih, h _ (numeral_mem_omega i)]
  · simp only [SetSem.natrec, dite_eq_right hn]

private theorem eval_rep {a : Expr true s} {x : ETm k} (r : Rep xs Γ a x)
    (U : ℕ → ZFSet.{u}) (e : Agree xs ν β ρ) (v : allowed Γ ρ) :
    eval ρ a = x.denoteIn U ν β := by
  induction r generalizing ρ with
  | bv i => exact e.1 i
  | fv g => exact e.2 _ _ g
  | nat | empty | unit | tt | zero | refl | absurd => rfl
  | succ _ ih | fst _ ih | snd _ ih =>
    simp only [eval, ETm.denoteIn, push_succ, push_head, ih e v]
  | app _ _ ih ig | pair _ _ ih ig =>
    simp only [eval, ETm.denoteIn, ih e v, ig e v]
  | pi _ _ ia ib | sigma _ _ ia ib | abs _ _ ia ib =>
    simp only [eval, ETm.denoteIn, ← ia e v]
    first | apply SetSem.pi_congr | apply SetSem.sigma_congr | apply SetSem.lam_congr
    exact fun x hx => ib (e.extend x) ⟨v, hx⟩
  | id _ _ _ ha _ _ ia ib =>
    have ha' := valid_of_proves.{u} ((derives_iff ..).1 ha) ρ v
    simp only [eval, ETm.denoteIn, ← ia e v, ← ib e v, ha', and_true]
  | natrec _ _ _ _ _ ib iz im =>
    simp only [eval, ETm.denoteIn, iz e v, im e v, eval_rename, push_tail, push_head]
    apply rec_eq
    intro m hm y
    rw [ib (e.extend m) ⟨v, hm⟩]

private theorem context_iff (h : Context xs Γ Δ) (U : ℕ → ZFSet.{u})
    (e : Agree xs ν Fin.elim0 ρ) : allowed Γ ρ ↔ Δ.SatIn U ν := by
  induction h generalizing ρ with
  | nil => rfl
  | cons _ _ ra ih =>
    simp only [allowed, ECtx.SatIn]
    have i := ih e.drop
    constructor
    · rintro ⟨g, a⟩
      rw [eval_rep ra U e.drop g, e.2 0 _ rfl] at a
      exact ⟨i.mp g, a⟩
    · rintro ⟨g, a⟩
      refine ⟨i.mpr g, ?_⟩
      rw [eval_rep ra U e.drop (i.mpr g), e.2 0 _ rfl]
      exact a

private theorem deBruijnEnv (xs : List String) (ν : String → ZFSet.{u}) :
    ∃ ρ, Agree xs ν Fin.elim0 ρ :=
  ⟨fun i => ν (xs[i]?.getD ""), fun i => i.elim0, fun n x h => by simp [h]⟩

private theorem namedEnv (c : Context xs Γ Δ) (ρ : Env.{u}) :
    ∃ ν, Agree xs ν Fin.elim0 ρ := by
  induction c generalizing ρ with
  | nil => exact ⟨fun _ => ∅, fun i => i.elim0, by simp⟩
  | @cons xs Γ Δ x _ _ _ hx _ ih =>
    obtain ⟨ν, e⟩ := ih (ρ ∘ Nat.succ)
    refine ⟨Function.update ν x (ρ 0), fun i => i.elim0, ?_⟩
    intro n y g
    cases n with
    | zero => cases g; simp
    | succ n =>
      have hy : y ≠ x := fun he => hx (he ▸ List.mem_of_getElem? g)
      rw [Function.update_of_ne hy]
      exact e.2 n y g

private theorem eqelem_iff (U : ℕ → ZFSet.{u}) (c : Context xs Γ Δ)
    {A : Ty true} {a b : Term true} {X x y : ETm 0}
    (rA : Rep xs Γ A X) (ra : Rep xs Γ a x) (rb : Rep xs Γ b y) :
    Sets.sat.{u} () (.eqelem Γ a b A) ↔ EJdg.ValidIn U ⟨Δ, X, x, y⟩ := by
  constructor
  · intro h ν hv
    obtain ⟨ρ, e⟩ := deBruijnEnv xs ν
    have v := (context_iff c U e).mpr hv
    simpa only [eval_rep rA U e v, eval_rep ra U e v, eval_rep rb U e v] using h ρ v
  · intro h ρ v
    obtain ⟨ν, e⟩ := namedEnv c ρ
    rw [eval_rep rA U e v, eval_rep ra U e v, eval_rep rb U e v]
    exact h ν ((context_iff c U e).mp v)

theorem native_iff (U : ℕ → ZFSet.{u}) {j q} (h : Corresponds j q) :
    Sets.sat.{u} () j ↔ q.ValidIn U := by
  cases h with
  | eqelem c rA ra rb => exact eqelem_iff U c rA ra rb
  | elem c rA ra => simpa only [Sets.sat, true_and, eq_self] using eqelem_iff U c rA ra ra

private theorem rep_bound {a : Expr true s} {x : ETm k} (r : Rep xs Γ a x) :
    x.universeBound = 0 := by
  induction r <;> simp_all [ETm.universeBound]

private theorem context_bound (h : Context xs Γ Δ) : Δ.universeBound = 0 := by
  induction h with
  | nil => rfl
  | cons _ _ ra ih => simp [ECtx.universeBound, ih, rep_bound ra]

theorem usesBelow {j q} (h : Corresponds j q) : q.UsesBelow 0 := by
  cases h with
  | eqelem c rA ra rb =>
    simp [EJdg.UsesBelow, EJdg.universeBound, context_bound c, rep_bound rA, rep_bound ra, rep_bound rb]
  | elem c rA ra =>
    simp [EJdg.UsesBelow, EJdg.universeBound, context_bound c, rep_bound rA, rep_bound ra]

theorem num_rep (n : ℕ) : Rep xs Γ (Expr.num n) (Native.numeral (k := k) n) := by
  induction n with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

private theorem own_num (n : ℕ) :
    ECtx.JEqB 1 ∅ .nil .nats (Native.numeral n) (Native.numeral n) := by
  induction n with
  | zero => exact .zero .nil_ok
  | succ _ ih => exact .succ ih

theorem num_iff (red : Bool) (n m : ℕ) :
    proves true red [] (.eqelem [] (Expr.num n) (Expr.num m) .nat) ↔ n = m := by
  constructor
  · intro h
    have e := (valid_of_proves.{0} h (fun _ => ∅) trivial).1
    rw [eval_num, eval_num] at e
    exact Silmaril.Logic.SetTheory.numeral_injective e
  · rintro rfl
    exact (derives_iff ..).1 (derive .reflElem (by simpa using numeral (w := true) (red := red) (Γ := []) n))

theorem native_num_iff (n m : ℕ) :
    ECtx.JEqB 1 ∅ .nil .nats (Native.numeral n) (Native.numeral m) ↔ n = m := by
  constructor
  · intro h
    have r : Corresponds (.eqelem [] (Expr.num n) (Expr.num m) .nat)
        ⟨.nil, .nats, Native.numeral n, Native.numeral m⟩ :=
      .eqelem .nil .nat (num_rep n) (num_rep m)
    have h' := (native_iff _ r).2 (h.sound_empty Silmaril.Logic.SetTheory.FiniteTower.one.{0})
    have e := (h' (fun _ => ∅) trivial).1
    rw [eval_num, eval_num] at e
    exact Silmaril.Logic.SetTheory.numeral_injective e
  · rintro rfl
    exact own_num n

theorem proof_num (red : Bool) (n m : ℕ) :
    proves true red [] (.elem [] .eq (.id .nat (Expr.num n) (Expr.num m))) ↔ n = m := by
  rw [← num_iff red]
  simp only [← derives_iff]
  exact ⟨fun h => derive (.EqE (p := .eq)) (by simpa using h),
    fun h => derive .EqI (by simpa using h)⟩

theorem native_proof_num (n m : ℕ) :
    ECtx.JEqB 1 ∅ .nil (.id .nats (Native.numeral n) (Native.numeral m))
      (.refl (Native.numeral n)) (.refl (Native.numeral n)) ↔ n = m :=
  ⟨fun h => (native_num_iff n m).1 (.reflect (own_num n) (own_num m) h),
    fun e => e ▸ .refl (own_num n)⟩

end
end Silmaril.Proofs.Logic.Isabelle.Logics.CTT
