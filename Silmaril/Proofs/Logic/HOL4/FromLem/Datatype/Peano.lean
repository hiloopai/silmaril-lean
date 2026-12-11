module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Peano

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype.Peano

variable {O : TypeOps} {B : Library O} {fresh : O head = none}
  (X : Model (sig B fresh)) (R : Ty (pin B fresh).ops 0)

private theorem injectivity_iff :
    (injectivity B fresh).closed X = true ↔ Function.Injective (next X) := by
  trans ∀ x y, next X x = next X y ↔ x = y
  · apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun x => ?_
    apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun y => ?_
    apply (Term.denote_eq_iff _ _ _ _).trans
    classical
    exact decide_eq_decide
  exact ⟨fun h x y => (h x y).1, fun h _ _ => ⟨fun e => h e, congrArg (next X)⟩⟩

private theorem distinct_iff :
    (distinct B fresh).closed X = true ↔ ∀ x, next X x ≠ start X := by
  apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun x => ?_
  apply (Term.denote_eq_iff _ _ _ _).trans
  classical
  exact decide_eq_false_iff_not

private theorem induction_iff : (inductionLaw B fresh).closed X = true ↔
    ∀ P : Carrier X → Prop, P (start X) → (∀ n, P n → P (next X n)) → ∀ n, P n := by
  trans ∀ p : Carrier X → Bool, (p (start X) = true ∧ (∀ n, p n = true → p (next X n) = true)) →
    ∀ n, p n = true
  · apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun p => ?_
    apply (Term.denote_implies_iff _ _ _ _).trans
    apply imp_congr _ (Term.denote_all_iff _ _ _)
    apply (Term.denote_conj_iff _ _ _ _).trans
    apply and_congr Iff.rfl
    apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun n => ?_
    exact Term.denote_implies_iff _ _ _ _
  constructor
  · intro h P a f
    classical
    have e := h (fun x => decide (P x))
    simp only [decide_eq_true_eq] at e
    exact e ⟨a, f⟩
  · exact fun h p e => h (fun x => p x = true) e.1 e.2

theorem holds_iff : Holds X ↔
    Function.Injective (next X) ∧ (∀ x, next X x ≠ start X) ∧
    ∀ P : Carrier X → Prop, P (start X) → (∀ n, P n → P (next X n)) → ∀ n, P n := by
  simp only [Holds, laws, Set.forall_mem_insert, Set.forall_mem_singleton, injectivity_iff, distinct_iff,
    induction_iff]

private theorem clauses_iff (a : Value X.families R) (f : Carrier X → Value X.families R → Value X.families R)
    (h : Carrier X → Value X.families R) :
    (clauses B fresh R).closed X a f h = true ↔ Equations X a f h := by
  apply (Term.denote_conj_iff _ _ _ _).trans
  apply and_congr (Term.denote_eq_iff _ _ _ _)
  apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun x => ?_
  exact Term.denote_eq_iff _ _ _ _

theorem recursion_iff : (recursion B fresh R).closed X = true ↔
    ∀ (a : Value X.families R) f, ∃ h, Equations X a f h := by
  apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun a => ?_
  apply (Term.denote_all_iff _ _ _).trans; refine forall_congr' fun f => ?_
  apply (Term.denote_ex_iff _ _ _).trans; refine exists_congr fun h => ?_
  exact clauses_iff X R a f h

private theorem enumeration {D : Type} (z : D) (s : D → D)
    (inj : Function.Injective s) (dis : ∀ x, s x ≠ z)
    (ind : ∀ P : D → Prop, P z → (∀ n, P n → P (s n)) → ∀ n, P n) :
    ∃ e : Nat ≃ D, e 0 = z ∧ ∀ n, e (n + 1) = s (e n) := by
  let f : Nat → D := Nat.rec z (fun _ x => s x)
  have onto : Function.Surjective f := by
    apply ind (fun x => ∃ n, f n = x)
    · exact ⟨0, rfl⟩
    · rintro x ⟨n, rfl⟩; exact ⟨n+1, rfl⟩
  have one : Function.Injective f := by
    intro n
    induction n with
    | zero =>
      rintro (_ | m) e
      · rfl
      · exact (dis _ e.symm).elim
    | succ n ih =>
      rintro (_ | m) e
      · exact (dis _ e).elim
      · exact congrArg Nat.succ (ih (inj e))
  exact ⟨Equiv.ofBijective f ⟨one, onto⟩, rfl, fun _ => rfl⟩

theorem iso (ok : Holds X) :
    ∃ e : Nat ≃ Carrier X, e 0 = start X ∧ ∀ n, e (n + 1) = next X (e n) := by
  obtain ⟨inj, dis, ind⟩ := (holds_iff X).1 ok
  exact enumeration _ _ inj dis ind

theorem unique (ok : Holds X) {D : Type} (a : D) (f : Carrier X → D → D) :
    ∃! h, Equations X a f h := by
  obtain ⟨e, ze, se⟩ := iso X ok
  let g : Nat → D := Nat.rec a (fun n t => f (e n) t)
  let h := g ∘ e.symm
  have val (n : Nat) : h (e n) = g n := congrArg g (e.symm_apply_apply n)
  have eqs : Equations X a f h := by
    refine ⟨ze ▸ val 0, ?_⟩
    intro x
    obtain ⟨n, rfl⟩ := e.surjective x
    rw [← se, val, val]
  refine ⟨h, eqs, fun k ek => funext ?_⟩
  apply ((holds_iff X).1 ok).2.2 (fun n => k n = h n)
  · exact ek.1.trans eqs.1.symm
  · intro n ih; rw [ek.2, eqs.2, ih]

theorem selected (ok : Holds X) (a : Value X.families R) (f : Carrier X → Value X.families R → Value X.families R) :
    Equations X a f ((recursor B fresh R).closed X a f) := by
  obtain ⟨h, eqs, _⟩ := unique X ok a f
  apply (clauses_iff X R a f _).1
  let _ := X.families.toHOL
  exact HOL.chooseValue_spec (A := ((natTy B fresh).arr R).lower)
    ((clauses B fresh R).closed X a f) h ((clauses_iff X R a f h).2 eqs)

private theorem standard_laws {D : Type} {z : D} {s : D → D}
    (hz : HEq z (0 : Nat)) (hs : HEq s Nat.succ) :
    Function.Injective s ∧ (∀ n, s n ≠ z) ∧ ∀ P : D → Prop, P z → (∀ n, P n → P (s n)) → ∀ n, P n := by
  cases hz; cases hs
  exact ⟨fun _ _ e => Nat.succ.inj e, Nat.succ_ne_zero, fun _ => Nat.rec⟩

theorem peano_laws (h : Agrees (link B fresh) Lem.Indreln.Examples.Peano.model X) : Holds X :=
  (holds_iff X).2 (standard_laws (h _ .z Fin.elim0) (h _ .s Fin.elim0))

section Group

open Silmaril.Logic.HOL4.FromLem.Datatype (Bindings Implements ctorScheme)
open Lem

variable {T : Core.TypeModel} (h : group.Realizes T) (δ : Core.TyEnv 0)

private abbrev nu : Fin 0 → Nat := Fin.elim0
private abbrev Src := Core.Val δ (decl.self Core.Ty.param)
private def sz : @Src T δ := h.model (ctorScheme group nu root base) (.op nu root base .ctor) δ
private def ss : @Src T δ → @Src T δ := h.model (ctorScheme group nu root step) (.op nu root step .ctor) δ

private theorem source_ind (P : @Src T δ → Prop) (az : P (sz h δ))
    (as : ∀ n, P n → P (ss h δ n)) (x : @Src T δ) : P x := by
  let A (i : (Lem.Datatype.Simple.header decl).Index) := Core.Val δ ((Lem.Datatype.Simple.header decl).self nu i)
  let Q (i) (v : A i) := P (cast (congrArg A (Fin.eq_zero i)) v)
  refine h.inductionOn nu δ Q ?_ root x
  intro i c xs ih
  have e : i = root := Fin.eq_zero i
  subst i
  rcases c with ⟨_ | _ | k, hk⟩
  · change P (h.make nu δ root base xs)
    erw [← h.ctor_eq]; exact az
  · change P (h.make nu δ root step xs)
    erw [← h.ctor_eq]; exact as _ (ih (0 : Fin 1))
  · change k + 2 < 2 at hk; omega

private theorem src_inj : Function.Injective (ss h δ) :=
  fun _ _ e => congrFun (h.make_injective nu δ root step e) (0 : Fin 1)

private theorem src_ne (n) : ss h δ n ≠ sz h δ :=
  h.make_disjoint nu δ root step _ base (by decide) _

private theorem transfer {D : Type} (u : D) (v : D → D)
    (hz : HEq u (sz h δ)) (hs : HEq v (ss h δ)) :
    Function.Injective v ∧ (∀ n, v n ≠ u) ∧ ∀ P : D → Prop, P u → (∀ n, P n → P (v n)) → ∀ n, P n := by
  cases hz; cases hs
  exact ⟨src_inj h δ, src_ne h δ, source_ind h δ⟩

theorem group_laws (b : Bindings group Fin.elim0 plan (pin B fresh).library (sig B fresh))
    (ok : Implements b h X Fin.elim0) : Holds X := by
  apply (holds_iff X).2
  apply transfer h (params X.families Fin.elim0)
  · have k := ok root base
    have pick : ∀ r ∈ plan.val, group.constructor? r.source = some ⟨root, base⟩ → r = z := by decide
    have key := pick _ (b root base).listed (b root base).resolved
    simp only [key] at k; exact k
  · have k := ok root step
    have pick : ∀ r ∈ plan.val, group.constructor? r.source = some ⟨root, step⟩ → r = s := by decide
    have key := pick _ (b root step).listed (b root step).resolved
    simp only [key] at k; exact k

end Group

variable (B fresh)

theorem link_injective : Function.Injective (link B fresh).name := by
  rintro ⟨_, a⟩ ⟨_, b⟩ eq
  have ne : z.target ≠ s.target := by decide
  cases a <;> cases b <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Peano
