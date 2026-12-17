module

public import Silmaril.SSA.HeapObservationCongruence.Defs

/-! At an unrestricted exit, replace read-only invariance with
consequence and framing. Recover both ordinary partial typings in the
empty table. Only the comparison uses typed allocation expansion. -/

public section
namespace SSA.HeapObservationCongruence.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence StagedObservation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ (.arr A)}
  {d n : ℕ} {ε : Fx} {m : Mode}
local notation "E" => effects N
local macro "nr" : term => `(by unfold NoReplace; decide)

private structure Pairing (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ) : Prop where
  original : On (specs N) E NoReplace (.reg .part (.arr A .top .one) r P Fx.none)
  relay : Proven (.reg .part (.arr A .top .one) (stage true r) P Fx.none)
  equation : WithAlloc (.eqReg (.arr A .top .one) r (stage true r) P)

private theorem Pairing.conseq {Q : Assn (model N) Γ} (h : Pairing r P) (a : Q.Entails P) : Pairing r Q :=
  ⟨.conseq nr h.original a, .conseq h.relay a, .conseqEq h.equation a⟩

private theorem Pairing.frame (h : Pairing r P) (F : Assn (model N) Γ) : Pairing r (P.star F) := by
  have le : SubD (.arr A .top .one) ((LTyR.arr A .top .one).star F) :=
    .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  exact ⟨.narrowReg nr (.frameReg nr h.original F) le, .narrowReg (.frameReg h.relay F) le,
    .narrowEq (.frameEq h.equation F) le⟩

private theorem Pairing.fresh {v : Tm sig .pure Γ (.base .val)}
    {t : RTm (model N) (Addr :: Γ) (.arr A) .reg} (h : Pairing t (post v P)) :
    Pairing (.op .alloc v t) P := by
  let K := LTyR.arr (I := model N) (Γ := Γ) A .top .one
  have a := On.opFresh (𝓔 := E) (L := K) (ε := Fx.none) (f := SEOp.alloc) nr v .unit rfl h.original
  rw [alloc_preAt, emp_star] at a
  have b := (endpoints (L := K) h.relay).1
  have x := expand_eq (L := K) (toDer h.original)
  have y := expand_eq (L := K) h.relay
  exact ⟨.subEffectReg nr a (Fx.le_none _), b,
    .transReg x (.transReg (via_expansion (L := K) h.equation) y.symmReg)⟩

private def Focus {l : sig.LTy} (t : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) : Prop :=
  match l with
  | .arr A => ∀ {d n}, Observed.Path A d n t → Pairing t P
  | _ => True

private def Finite : Site.J N → Prop
  | .reg _ _ t P _ => Focus t P
  | _ => True

private theorem recover {j : Site.J N} (k : WithHeap j) : Finite j := by
  induction k with
  | narrowReg _ _ ih | thenReg _ _ ih | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ | forgetReg _ ih => exact ih
  | @conseq _ _ l _ _ _ _ _ _ a ih =>
    cases l <;> try exact trivial
    exact fun h => (ih h).conseq a
  | @frameReg _ _ l _ _ _ _ _ F ih =>
    cases l <;> try exact trivial
    exact fun h => (ih h).frame F
  | @roInv _ _ l _ P _ _ _ _ G F _ ih =>
    cases l <;> try exact trivial
    exact fun h => ((ih h).conseq (Q := P.and G) (fun _ _ k => k.1)).frame F
  | @bot _ _ l =>
    cases l <;> try exact trivial
    exact fun _ => ⟨.subEffectReg nr (.bot nr) (Fx.one_le _), .subEffectReg .bot (Fx.one_le _), .botEq _ _⟩
  | @or _ _ l _ _ _ _ _ _ _ ih ii =>
    cases l <;> try exact trivial
    intro d n h
    obtain ⟨a, b, e⟩ := ih h
    obtain ⟨c, f, g⟩ := ii h
    exact ⟨.or nr a c, .or b f, .orEq e g⟩
  | @exReg _ _ l _ B _ _ _ _ ih =>
    cases l <;> try exact trivial
    intro d n h
    have t := h.subst (Subst.ofRen (Ren.wk (A := B)))
    rw [← wk_eq_subst] at t
    obtain ⟨a, b, e⟩ := ih t
    simp only [wk_eq_subst, stage_subst] at b e
    simp only [← wk_eq_subst] at b e
    exact ⟨.exReg nr a, .exReg b, .exEq e⟩
  | @app _ _ l _ _ _ _ _ _ _ v _ _ =>
    cases l <;> try exact trivial
    intro d n h
    cases h
    have a := On.app (Sg := specs N) (𝓔 := E) (rules := NoReplace) (m := .part)
      (P := .top) (φ := .one) (ε := Fx.none) nr (.stoup nr) v (Fx.one_le _)
    exact ⟨.conseq nr a (fun _ _ _ => trivial), .conseq (toDer a) (fun _ _ _ => trivial),
      .conseqEq (of_base (toDer a).reflReg) (fun _ _ _ => trivial)⟩
  | @abort _ _ l _ _ v =>
    cases l <;> try exact trivial
    exact fun _ => ⟨.subEffectReg nr (.abort nr v) (Fx.one_le _),
      .subEffectReg (.abort v) (Fx.one_le _), .reflReg (.abort v)⟩
  | @let_ _ _ l _ _ _ _ _ _ _ ih =>
    cases l <;> try exact trivial
    intro d n h
    cases h with
    | let_ _ t =>
      obtain ⟨a, b, e⟩ := ih t
      exact ⟨.let_ nr a, .let_ b, .congLet (fun _ => rfl) e⟩
  | @letpair _ _ l _ _ _ _ _ _ _ _ ih =>
    cases l <;> try exact trivial
    intro d n h
    cases h with
    | letpair _ t =>
      obtain ⟨a, b, e⟩ := ih t
      exact ⟨.letpair nr a, .letpair b, .congLetpair (fun _ => rfl) e⟩
  | @case _ _ l _ _ _ _ _ _ _ _ _ _ _ ih ii =>
    cases l <;> try exact trivial
    intro d n h
    cases h with
    | case _ t u =>
      obtain ⟨a, b, e⟩ := ih t
      obtain ⟨c, f, g⟩ := ii u
      exact ⟨.subEffectReg nr (.case (𝓔 := E) (ε := Fx.none) (ε' := Fx.none) nr a c) (Fx.le_none _),
        .subEffectReg (.case (𝓔 := E) (ε := Fx.none) (ε' := Fx.none) b f) (Fx.le_none _),
        .congCase (fun _ => rfl) e g⟩
  | @new _ _ l _ _ _ _ _ ih =>
    cases l <;> try exact trivial
    intro d n h
    cases h with
    | new t =>
      obtain ⟨a, b, e⟩ := ih t
      exact ⟨.subEffectReg nr (.new (𝓔 := E) (ε := Fx.none) nr a) (Fx.le_none _),
        .subEffectReg (.new (𝓔 := E) (ε := Fx.none) b) (Fx.le_none _), .congNew e⟩
  | @observe _ Γ l _ _ _ F _ _ v hf _ ih =>
    cases l with
    | arr A =>
      intro d n h
      cases h with
      | observe _ _ t =>
        obtain ⟨a, b, e⟩ := ih t
        obtain ⟨c, g⟩ := at_witness (L := .arr A .top .one) (P := F) v hf b
        exact ⟨.subEffectReg nr (.observe (𝓔 := E) (ε := Fx.none) nr v hf a) (Fx.le_none _),
          .subEffectReg c (Fx.le_none _), .transReg (.congObserve v hf e) (of_base g)⟩
    | _ => exact trivial
  | @op _ Γ l _ f v z F _ _ _ ih =>
    cases l <;> try exact trivial
    intro d n h
    cases h with
    | op _ _ t =>
      obtain ⟨a, b, e⟩ := ih t
      have cross : stop true f = false := by cases f <;> rfl
      constructor
      · exact .subEffectReg nr (.op (Sg := specs N) (𝓔 := E) (ε := Fx.none) nr v z a) (Fx.le_none _)
      · simp only [stage, cross, Bool.false_eq_true, ↓reduceIte]
        exact .subEffectReg (.op (Sg := specs N) (𝓔 := E) (ε := Fx.none) v z b) (Fx.le_none _)
      · simp only [stage, cross, Bool.false_eq_true, ↓reduceIte]
        exact .congOp (Sg := allocSpecs N) z (fun _ => rfl) e
  | @opFresh _ _ l _ _ v e _ _ _ hf _ ih =>
    cases l <;> try exact trivial
    cases hf
    intro d n h
    cases h with
    | op _ _ t =>
      change Pairing _ ((((specs N).sp .alloc).preAt v .unit).star _)
      rw [alloc_preAt, emp_star]
      exact Pairing.fresh (ih t)
  | @sletReg _ _ l | @par _ l | @inhale _ l | @exhale _ _ l | @inhaleTotal _ l | @refillTotal _ l =>
    cases l <;> try exact trivial
    intro d n h
    cases h
  | @newInhaleTotal _ l =>
    cases l <;> try exact trivial
    intro d n h
    cases h with | new t => cases t
  | _ => exact trivial

theorem partial_at_top (σ : Subst Γ Δ) (path : Observed.Path A d n r) (t : WithHeap (.reg m L r P ε)) :
    On (specs N) E NoReplace (.reg .part (.arr A .top .one) (r.subst σ) (P.substS σ) Fx.none) :=
  on_subst (heapSubst N) nr (fun _ => nr) (recover t path).original σ (fun e => (e rfl).elim)

theorem compare (σ : Subst Γ Δ) (path : Observed.Path A d n r) (t : WithHeap (.reg m L r P ε)) :
    WithAlloc (.eqReg (.arr A .top .one) (r.subst σ) (stage true (r.subst σ)) (P.substS σ)) := by
  have a := partial_at_top σ path t
  exact (recover (to_heap (of_base (toDer a))) (path.subst σ)).equation

end SSA.HeapObservationCongruence.Proofs
