module

public import Silmaril.SSA.AssertionPowerset.Refinement.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

open SSA.SepAlg

universe u
variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} {C : Spec H S}
    {Γ Δ : SSA.Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {t : SSA.LTm S Γ L P} {U : Set H}
    {Q : Post H (C.Exit L)} {b : Bool}

theorem star_assoc (U F G : Set H) : star (star U F) G = star U (star F G) := by
  ext h
  constructor
  · rintro ⟨w, g, ⟨u, f, hu, hf, j⟩, hg, k⟩
    obtain ⟨v, l, m⟩ := join_assoc j k
    exact ⟨u, v, hu, ⟨f, g, hf, hg, l⟩, m⟩
  · rintro ⟨u, v, hu, ⟨f, g, hf, hg, l⟩, m⟩
    obtain ⟨w, j, k⟩ := join_assoc' m l
    exact ⟨w, g, ⟨u, f, hu, hf, j⟩, hg, k⟩

theorem star_mono_left {U U' : Set H} (p : U ⊆ U') (F : Set H) : star U F ⊆ star U' F :=
  fun _ ⟨a, g, ha, hg, j⟩ => ⟨a, g, p ha, hg, j⟩

theorem frame_free (d : C.Der false t γ x U Q) (F : Set H) :
    C.Der false t γ x (star U F) (fun y => star (Q y) F) := by
  induction d with
  | @stoup _ _ _ Q _ => exact .stoup (Q := fun y => star (Q y) F)
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | lam _ i => exact .lam i
  | app _ i => exact .app i
  | let_ _ i => exact .let_ i
  | letpair _ i => exact .letpair i
  | caseL e _ i => exact .caseL e i
  | caseR e _ i => exact .caseR e i
  | fix K I _ _ s t =>
    refine .fix (fun a => star (K a) F) (fun a => star (I a) F) s ?_
    intro a
    refine .conseq (t a) le_rfl ?_
    intro v
    cases v <;> rfl
  | slet K _ _ t s => exact .slet (fun a => star (K a) F) t s
  | op e G _ i =>
    rw [star_assoc]
    exact .op e (star G F) fun y => by rw [← star_assoc]; exact i y
  | frame _ h => cases h
  | conseq _ h q i => exact .conseq i (star_mono_left h F) (fun y => star_mono_left (q y) F)
  | cover _ i =>
    apply Der.cover
    rintro w ⟨a, g, ha, hg, j⟩
    exact .conseq (i a ha) (Set.singleton_subset_iff.mpr ⟨a, g, rfl, hg, j⟩) le_rfl

theorem remove_frame (d : C.Der b t γ x U Q) : C.Der false t γ x U Q := by
  induction d with
  | stoup => exact .stoup
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | lam _ i => exact .lam i
  | app _ i => exact .app i
  | let_ _ i => exact .let_ i
  | letpair _ i => exact .letpair i
  | caseL e _ i => exact .caseL e i
  | caseR e _ i => exact .caseR e i
  | fix K I _ _ s t => exact .fix K I s t
  | slet K _ _ t s => exact .slet K t s
  | op e G _ i => exact .op e G i
  | frame F _ _ i => exact frame_free i F
  | conseq _ h q i => exact .conseq i h q
  | cover _ i => exact .cover i

theorem eval_case (v : SSA.Tm S .pure Γ (.sum A B)) (t : SSA.Reg S (A :: Γ) L)
    (s : SSA.Reg S (B :: Γ) L) :
    C.eval (.case v t s) γ .unit =
      Sum.elim (fun a => C.eval t (γ, a) .unit) (fun a => C.eval s (γ, a) .unit)
        (C.interp.interpP v γ) := by
  change (Sum.elim (fun a => C.run t (γ, a) .unit) (fun a => C.run s (γ, a) .unit)
    (C.interp.interpP v γ), Sum.elim (fun a => C.need t (γ, a) .unit)
    (fun a => C.need s (γ, a) .unit) (C.interp.interpP v γ)) = _
  cases C.interp.interpP v γ <;> rfl

theorem eval_slet (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P) :
    C.eval (.slet s t) γ x =
      (seq (C.run t γ x) (C.run s γ), Req.bind (C.need t γ x) (C.need s γ)) := by
  cases P <;> rfl

theorem eval_fix (s : SSA.Lbl S Γ L M) (t : SSA.Lbl S Γ (.prod M N) N) (a : C.Exit N) :
    C.eval (.fix s t) γ a =
      (seq (dagger (C.run t γ) a) (C.run s γ), Req.bind (Req.loop (C.need t γ) a) (C.need s γ)) := by
  apply Prod.ext
  · exact congrArg (fun r => seq r (C.run s γ)) (iter_eq_dagger (C.interp.interpL t).1 γ a)
  · rfl

theorem der_need (d : C.Der b t γ x U Q) : U ⊆ C.need t γ x Q := by
  have d' := remove_frame d
  clear d
  induction d' with
  | stoup => rfl
  | fst _ i | snd _ i | left _ i | right _ i | lam _ i
  | app _ i | let_ _ i | letpair _ i => exact i
  | caseL e _ i | caseR e _ i =>
    unfold need
    rw [eval_case, e]
    exact i
  | @fix Γ L M N γ x Q s t K I _ _ hs ht =>
    exact (Req.loop_greatest ht x).trans ((Req.loop (C.need t γ) x).mono hs)
  | @slet Γ L M P γ x U Q s t K _ _ ht hs =>
    unfold need
    rw [eval_slet]
    exact ht.trans ((C.need t γ x).mono hs)
  | op e F _ i => exact fun _ h => ⟨e, F, h, i⟩
  | frame _ h => cases h
  | conseq _ h q i => exact h.trans (i.trans ((C.need _ _ _).mono q))
  | cover _ i => exact fun a ha => i a ha rfl

theorem need_der (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.Der b t γ x (C.need t γ x Q) Q := by
  induction t with
  | stoup => exact Der.stoup (Q := Q)
  | fst _ ih => exact .fst (ih γ (.inl x) Q)
  | snd _ ih => exact .snd (ih γ (.inr x) Q)
  | pair _ _ it is =>
    cases x with
    | inl a => exact .left (it γ a Q)
    | inr a => exact .right (is γ a Q)
  | top => exact x.elim
  | lam _ ih => exact .lam (ih (γ, x) .unit Q)
  | fix s t is it =>
    let K := fun a => C.need s γ a Q
    let I := fun a => Req.loop (C.need t γ) a K
    apply Der.fix K I (fun a => is γ a Q)
    intro a
    exact .conseq (it γ a (Sum.elim K I)) (Req.loop_fix (C.need t γ) K a).le le_rfl
  | app _ v ih => exact .app (ih γ (C.interp.interpP v γ) Q)
  | let_ v _ ih => exact .let_ (ih (γ, C.interp.interpP v γ) .unit Q)
  | letpair v _ ih =>
    exact .letpair (ih ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit Q)
  | case v t s ht hs =>
    cases x
    unfold need
    rw [eval_case]
    cases e : C.interp.interpP v γ with
    | inl a => exact .caseL e (ht (γ, a) .unit Q)
    | inr a => exact .caseR e (hs (γ, a) .unit Q)
  | abort v => exact (C.interp.interpP v γ).elim
  | op f v r ih =>
    apply Der.cover
    rintro a ⟨e, F, ha, hk⟩
    refine .conseq (.op e F ?_) (Set.singleton_subset_iff.mpr ha) le_rfl
    exact fun y => .conseq (ih (γ, y) .unit Q) (hk y) le_rfl
  | slet s t is it =>
    unfold need
    rw [eval_slet]
    exact .slet (fun a => C.need s γ a Q) (it γ x _) (fun a => is γ a Q)

theorem der_iff : C.Der b t γ x U Q ↔ U ⊆ C.need t γ x Q :=
  ⟨der_need, fun h => .conseq (need_der t γ x Q) h le_rfl⟩

theorem op_inversion (f : S.EOp) (v : SSA.Tm S .pure Γ (S.esrc f))
    (r : SSA.Reg S (S.etrg f :: Γ) L) :
    C.Der b (.op f v r) γ .unit U Q ↔
      ∀ h ∈ U, ∃ (e : (C.contract f (C.interp.interpP v γ)).Ghost) (a : H),
        h ∈ star ((C.contract f _).pre e) {a} ∧
        ∀ y, C.Der false r (γ, y) .unit (star ((C.contract f _).post e y) {a}) Q := by
  rw [der_iff]
  constructor
  · intro d h hh
    obtain ⟨e, F, ⟨c, a, hc, ha, j⟩, next⟩ := d hh
    refine ⟨e, a, ⟨c, a, hc, rfl, j⟩, fun y => der_iff.mpr ?_⟩
    rintro w ⟨c', _, hc', rfl, j'⟩
    exact next y ⟨c', _, hc', ha, j'⟩
  · intro d h hh
    obtain ⟨e, a, pre, next⟩ := d h hh
    exact ⟨e, {a}, pre, fun y => der_need (next y)⟩

theorem der_region (d : C.Der b t γ x U Q) {ops : Set S.EOp} (hu : uses t ⊆ ops) :
    Region (C.actions ops) U (C.run t γ x) Q := by
  induction d with
  | stoup => exact .pure _ _
  | fst _ i | snd _ i | lam _ i | app _ i | let_ _ i | letpair _ i => exact i hu
  | left _ i => exact i (Set.subset_union_left.trans hu)
  | right _ i => exact i (Set.subset_union_right.trans hu)
  | caseL e _ i =>
    unfold run
    rw [eval_case, e]
    exact i (Set.subset_union_left.trans hu)
  | caseR e _ i =>
    unfold run
    rw [eval_case, e]
    exact i (Set.subset_union_right.trans hu)
  | fix K I _ _ hs ht =>
    unfold run
    rw [eval_fix]
    exact .bind (.loop (fun a => ht a (Set.subset_union_right.trans hu)) _)
      (fun a => hs a (Set.subset_union_left.trans hu))
  | slet K _ _ ht hs =>
    unfold run
    rw [eval_slet]
    exact .bind (ht (Set.subset_union_right.trans hu)) (fun a => hs a (Set.subset_union_left.trans hu))
  | @op Γ L γ Q f v r e F _ i =>
    let a := C.action f (C.interp.interpP v γ) e
    have ha : a ∈ C.actions ops := ⟨f, hu (Set.mem_insert ..), _, e, rfl⟩
    exact .bind (.frame F (.op a ha)) (fun x => i x ((Set.subset_insert ..).trans hu))
  | frame F _ _ i => exact .frame F (i hu)
  | conseq _ h q i => exact .conseq (i hu) h q
  | cover _ i => exact .cover (fun a ha => i a ha hu)

theorem action_valid (v : C.Valid) (ops : Set S.EOp) :
    ∀ a ∈ C.actions ops, Triple a.pre a.run a.post := by
  rintro _ ⟨f, _, a, e, rfl⟩
  exact v f a e

theorem der_sound (v : C.Valid) (d : C.Der b t γ x U Q) : Triple U (C.run t γ x) Q :=
  region_valid (action_valid v (uses t)) (der_region d le_rfl)

theorem typed_sound (v : C.Valid) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Correct t W R :=
  fun δ a => der_sound v (d δ a)

theorem typed_commute (v : C.Valid) {B : S.CTy} {s : SSA.LTm S Δ M B}
    {δ : C.Env Δ} {y : C.Arg B} {V : Set H} {R : Post H (C.Exit M)}
    (dt : C.Der b t γ x U Q) (ds : C.Der b s δ y V R)
    (comm : ∀ a ∈ C.actions (uses t), ∀ d ∈ C.actions (uses s),
      Commutes (star a.pre d.pre) a.run d.run) :
    Commutes (star U V) (C.run t γ x) (C.run s δ y) :=
  regions_commute (action_valid v _) (action_valid v _) comm (der_region dt le_rfl) (der_region ds le_rfl)

theorem eval_eq {s : SSA.LTm S Γ L P} (h : SSA.LEqv t s) : C.eval t = C.eval s :=
  congrArg (C.atArg P) (C.interp.sound_lab h)

theorem typed_eq {s : SSA.LTm S Γ L P} (h : SSA.LEqv t s)
    (W : C.Refine Γ P) (R : C.Refine Γ (.lab L)) : C.Typed t W R ↔ C.Typed s W R := by
  unfold Typed
  simp only [der_iff, need, eval_eq (C := C) h]

theorem eval_ren (ρ : SSA.Ren Γ Δ) (t : SSA.LTm S Γ L P) (δ : C.Env Δ) (x : C.Arg P) :
    C.eval (t.ren ρ) δ x = C.eval t (C.interp.ren ρ δ) x := by
  unfold eval
  rw [C.interp.interpL_ren]
  cases P <;> rfl

theorem eval_subst (σ : SSA.Subst Γ Δ) (t : SSA.LTm S Γ L P) (δ : C.Env Δ) (x : C.Arg P) :
    C.eval (t.subst σ) δ x = C.eval t (C.interp.subst σ δ) x := by
  unfold eval
  rw [C.interp.interpL_subst]
  cases P <;> rfl

theorem eval_ssubst (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P) :
    C.eval (t.ssubst s) γ x =
      (seq (C.run t γ x) (C.run s γ), Req.bind (C.need t γ x) (C.need s γ)) := by
  rw [← eval_eq (SSA.LEqv.slet_beta s t), eval_slet]

theorem typed_ren (ρ : SSA.Ren Γ Δ) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Typed (t.ren ρ) (W ∘ C.interp.ren ρ) (R ∘ C.interp.ren ρ) := by
  intro δ a
  rw [der_iff, need, eval_ren]
  exact der_need (d _ a)

theorem typed_subst (σ : SSA.Subst Γ Δ) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Typed (t.subst σ) (W ∘ C.interp.subst σ) (R ∘ C.interp.subst σ) := by
  intro δ a
  rw [der_iff, need, eval_subst]
  exact der_need (d _ a)

theorem typed_ssubst_iff (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P)
    (W : C.Refine Γ P) (R : C.Refine Γ (.lab L)) :
    C.Typed (t.ssubst s) W R ↔ ∃ K, C.Typed t W K ∧ C.Typed s K R := by
  rw [← typed_eq (SSA.LEqv.slet_beta s t)]
  constructor
  · intro d
    refine ⟨fun δ a => C.need s δ a (R δ), ?_, fun δ a => need_der s δ a (R δ)⟩
    intro δ a
    have h := der_need (d δ a)
    rw [need, eval_slet] at h
    exact der_iff.mpr h
  · rintro ⟨K, dt, ds⟩ δ a
    exact .slet (K δ) (dt δ a) (ds δ)

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
