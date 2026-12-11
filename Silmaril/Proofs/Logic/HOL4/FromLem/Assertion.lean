module

public import Silmaril.Logic.HOL4.FromLem.Assertion.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem

variable {O : TypeOps} {S : Signature O} {B : Library O} {F : Core.Fragment}
variable {types : Core.TypeModel}
variable {n d : Nat} {L : Link B F S} {M : Core.Model F} {N : Model S}

private theorem forall_heq {A C : Type} (e : A = C) {p : A → Prop} {q : C → Prop}
    (agree : ∀ x y, HEq x y → (p x ↔ q y)) : (∀ x, p x) ↔ (∀ y, q y) := by
  cases e
  exact forall_congr' (fun x => agree x x (.refl _))

theorem closeGround_iff {δ : Core.TyEnv n} (σ : Fin n → Ty O 0)
    (val : ∀ a, Value N.families ((ty B a).subst σ) = Core.Val δ a)
    (Γ : Core.Ctx n d) (body : ∀ Δ, Slots B Γ Δ → Term S (Δ.map (Fam.subst σ)) .bool)
    (p : Core.Env δ Γ → Prop)
    (agree : ∀ Δ v ρ η, (∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) →
      ((body Δ v).denote N η = true ↔ p ρ)) :
    (closeGround σ Γ body).closed N = true ↔ ∀ ρ, p ρ := by
  induction d with
  | zero =>
      constructor
      · exact fun h ρ => (agree _ _ ρ _ (fun i => i.elim0)).1 h
      · exact fun h => (agree _ _ _ _ (fun i => i.elim0)).2 (h (fun i => i.elim0))
  | succ d ih =>
      let tail : Core.Ctx n d := fun i => Γ i.succ
      let more : ∀ Δ, Slots B tail Δ → Term S (Δ.map (Fam.subst σ)) .bool := fun Δ v =>
        Term.all ((ty B (Γ 0)).subst σ) (body (_ :: Δ) (Fin.cases .here fun i => .there (v i)))
      let rest (ρ : Core.Env δ tail) :=
        ∀ x, p (Fin.cases x ρ)
      change (closeGround σ tail more).closed N = true ↔ _
      refine (ih tail more rest ?_).trans ?_
      · intro Δ v ρ η vars
        refine (Term.denote_all_iff _ N η).trans ?_
        apply forall_heq (val (Γ 0))
        intro x y hxy
        apply agree
        intro i
        cases i using Fin.cases with
        | zero => exact hxy
        | succ j => exact vars j
      · constructor
        · intro h ρ
          have e : Fin.cases (ρ 0) (fun i => ρ i.succ) = ρ := by
            funext i
            cases i using Fin.cases <;> rfl
          rw [← e]
          exact h (fun i => ρ i.succ) (ρ 0)
        · exact fun h ρ x => h (Fin.cases x ρ)

theorem assertion_uses (std : Standard B N.families)
    (p : Core.Sentence F) (σ : Fin p.params → Ty O 0) (ok : OnUses (AgreesAt L M N σ) p.body) :
    (room S).Sat (.mk N) (assertion L p σ) ↔
      ∀ ρ, p.body.eval M (params N.families σ) ρ = true := by
  unfold assertion
  erw [quantify_subst σ p.ctx (fun _ v => translate L p.body v)]
  apply closeGround_iff σ (value_ty std σ)
  intro Δ v ρ η vars
  exact Iff.of_eq (congrArg (· = true) (eq_of_heq (eval_uses std σ p.body ok v ρ η vars)))

variable {H : Families O}

private noncomputable def withParams (P : Parameters B n) (δ : Core.TyEnv n)
    (H : Families O) : Families O where
  op q k h e :=
    if named : ∃ i, P.key i = q then
      let i := Classical.choose named
      have arity : 0 = k := Option.some.inj
        ((P.visible i).symm.trans ((Classical.choose_spec named).symm ▸ h))
      arity ▸ δ i
    else H.op q k h e

theorem assign (std : Standard B H) (P : Parameters B n) (δ : Core.TyEnv n) :
    ∃ G : Families O, Standard B G ∧ params G P.args = δ := by
  let G := withParams P δ H
  have same {q k} (h : O q = some k) (e) (ne : ¬ ∃ i, P.key i = q) :
      G.op q k h e = H.op q k h e := dite_eq_right ne
  have nonzero {q k} (h : O q = some (k + 1)) : ¬ ∃ i, P.key i = q := by
    rintro ⟨i, rfl⟩
    simp [P.visible] at h
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, funext fun i => ?_⟩
  · exact (same _ _ (fun ⟨i, eq⟩ => P.notNum i eq)).trans std.num
  · exact (same _ _ (nonzero B.list)).trans std.list
  · exact (same _ _ (nonzero B.prod)).trans std.prod
  · intro x
    exact (same _ _ (fun ⟨i, eq⟩ => P.notNamed i x eq)).trans (std.named x)
  · have h : ∃ j, P.key j = P.key i := ⟨i, rfl⟩
    have eq : G.op (P.key i) 0 (P.visible i) (P.external i) = δ (Classical.choose h) :=
      dite_eq_left h
    exact eq.trans (congrArg δ (P.injective (Classical.choose_spec h)))

/-- Fill unused operator slots by arity. The three built-in arities
get the standard Lem carriers. -/
private def ordinary : (k : Nat) → HOL.DenoteKind (kind k)
  | 0 => ⟨Nat, 0⟩
  | 1 => Core.listCarrier
  | 2 => Core.prodCarrier
  | k + 3 => fun _ => ordinary (k + 2)

theorem joint_standard_iff {ι : Type} (B : ι → Library O) (T : ι → Core.TypeModel)
    (sep : ∀ i, (B i).Separated) :
    (∃ H : Families O, ∀ i, @Standard _ (T i) (B i) H) ↔
      ∀ i j x y, (B i).name x = (B j).name y →
        HEq (Core.ToHOL.curry x.1.arity ((T i).interpret x.1 x.2))
          (Core.ToHOL.curry y.1.arity ((T j).interpret y.1 y.2)) := by
  classical
  constructor
  · rintro ⟨H, std⟩ i j x y eq
    rw [← @Standard.named _ (T i) _ _ (std i) x, ← @Standard.named _ (T j) _ _ (std j) y]
    have same (q q' : QName) (k k' : Nat) (h : O q = some k) (h' : O q' = some k')
        (e : q.thy ≠ "min") (e' : q'.thy ≠ "min") (eq : q = q') :
        HEq (H.op q k h e) (H.op q' k' h' e') := by
      subst q'; cases Option.some.inj (h.symm.trans h'); rfl
    exact same _ _ _ _ _ _ _ _ eq
  intro agrees
  let val i (x : Nominal) := Core.ToHOL.curry x.1.arity ((T i).interpret x.1 x.2)
  have existsOp (q : QName) (k : Nat) (h : O q = some k) :
      ∃ v : HOL.DenoteKind (kind k),
        (∀ i x, (B i).name x = q → HEq v (val i x)) ∧ ((∀ i x, (B i).name x ≠ q) → v = ordinary k) := by
    by_cases named : ∃ i x, (B i).name x = q
    · obtain ⟨i, x, rfl⟩ := named
      have eq : x.1.arity = k := Option.some.inj (((B i).arity x).symm.trans h)
      subst k
      exact ⟨val i x, fun j y hy => agrees i j x y hy.symm, fun ne => (ne i x rfl).elim⟩
    · exact ⟨ordinary k, fun i x hx => (named ⟨i, x, hx⟩).elim, fun _ => rfl⟩
  let H : Families O := ⟨fun q k h _ => Classical.choose (existsOp q k h)⟩
  refine ⟨H, fun i => @Standard.mk _ (T i) _ _ ?_ ?_ ?_ ?_⟩
  · exact (Classical.choose_spec (existsOp _ _ (B i).num)).2 (fun j => (sep j).num)
  · exact (Classical.choose_spec (existsOp _ _ (B i).list)).2 (fun j => (sep j).list)
  · exact (Classical.choose_spec (existsOp _ _ (B i).prod)).2 (fun j => (sep j).prod)
  · exact fun x => eq_of_heq ((Classical.choose_spec (existsOp _ _ ((B i).arity x))).1 i x rfl)

theorem realize_types (sep : B.Separated) (T : Core.TypeModel) :
    ∃ H : Families O, @Standard _ T B H := by
  obtain ⟨H, std⟩ := (joint_standard_iff (fun _ : Unit => B) (fun _ => T) (fun _ => sep)).mpr
    (fun _ _ _ _ h => by cases sep.inj h; rfl)
  exact ⟨H, std ()⟩

theorem reflect (sep : B.Separated) (inj : Function.Injective L.name)
    (E : Set (Core.Sentence F)) (p : Core.Sentence F) (P : Parameters B p.params)
    (h : (room S).Entails (instances L E) (assertion L p P.args)) :
    Silmaril.Inst.Institution.Entails Core.institution (S := F) E p := by
  intro M hM δ
  let _ := M.types
  obtain ⟨H, std⟩ := realize_types sep M.types
  obtain ⟨G, st, hδ⟩ := assign std P δ
  obtain ⟨N, rfl, globals⟩ := realize st inj M.terms
  subst δ
  apply (assertion_uses st p P.args (globals.uses _ _)).1
  apply h
  rintro _ ⟨q, hq, σ, rfl⟩
  exact (assertion_uses st q σ (globals.uses _ _)).2 (hM q hq _)

end Silmaril.Proofs.Logic.HOL4.FromLem
