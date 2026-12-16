module

public import Silmaril.SSA.BaseRecordEquality.Meet.Defs

/-!
# Label equality over an observable cover

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRecordEquality.Proofs

open Ref Nom SepAlg BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty}

/-- The two sets may overlap. Precision of their union suffices. -/
theorem cover_of_precise {P Q : Assn I Γ}
    (h : ∀ γ, (((P.or Q).wk (A := .unit)).fam γ).Determinate) :
    ObservableCover P Q := by
  let Y : Assn I Γ := ⟨fun γ => Q.sat γ \ P.sat γ, fun π γ w hw =>
    ⟨Q.smul_mem π γ w hw.1, fun z => hw.2 ((P.mem_smul_iff π γ w).mp z)⟩⟩
  refine ⟨P, Y, fun _ _ z => z, fun _ _ z => z.1, ?_, ?_⟩
  · intro γ w hw
    by_cases hp : w ∈ P.sat γ
    · exact .inl hp
    · exact .inr ⟨hw.resolve_left hp, hp⟩
  · intro γ x y a b w hx hy j i
    have e : a = b := (h γ (a₁ := .unit) (a₂ := .unit) j i (.inl hx) (.inr hy.1)).2
    subst b
    exact hy.2 (join_cancel (join_comm j) (join_comm i) ▸ hx)

/-- The larger domain can vary with the environment, including the argument.
No footprint precision is required. -/
theorem cover_of_comparable {P Q : Assn I Γ}
    (h : ∀ γ, Q.sat γ ⊆ P.sat γ ∨ P.sat γ ⊆ Q.sat γ) : ObservableCover P Q := by
  have equiv (π : FinPerm 𝔸) (γ : I.env Γ) :
      Q.sat (π • γ) ⊆ P.sat (π • γ) ↔ Q.sat γ ⊆ P.sat γ := by
    constructor
    · intro a w z
      exact (P.mem_smul_iff π γ w).mp (a (Q.smul_mem π γ w z))
    · intro a w z
      obtain ⟨v, rfl⟩ := (MulAction.surjective π) w
      exact P.smul_mem π γ v (a ((Q.mem_smul_iff π γ v).mp z))
  let X := P.and (.pure (fun γ => Q.sat γ ⊆ P.sat γ) (fun π γ => (equiv π γ).mpr))
  let Y := Q.and (.pure (fun γ => ¬ Q.sat γ ⊆ P.sat γ) (fun π γ => mt (equiv π γ).mp))
  refine ⟨X, Y, fun _ _ z => z.1, fun _ _ z => z.1, ?_, fun _ _ _ _ _ _ x y _ _ => y.2 x.2⟩
  intro γ w hw
  by_cases hp : Q.sat γ ⊆ P.sat γ
  · exact .inl ⟨hw.elim id (fun x => hp x), hp⟩
  · exact .inr ⟨hw.elim (fun x => (h γ).resolve_left hp x) id, hp⟩

private abbrev Tag : S.Ty := .sum .unit .unit
private abbrev Arms (A : S.Ty) : S.LTy := .prod (.arr A) (.arr A)

private def mark (X Y : Assn I Γ) : Assn I (Tag :: Γ) where
  sat δ := match δ.2 with
    | .inl _ => X.sat δ.1
    | .inr _ => Y.sat δ.1
  smul_mem := by
    rintro π ⟨γ, a | a⟩ w hw
    · exact X.smul_mem π γ w hw
    · exact Y.smul_mem π γ w hw

private theorem mark_functional {X Y : Assn I Γ}
    (h : ∀ γ x y a b w, x ∈ X.sat γ → y ∈ Y.sat γ → Join a x w → Join b y w → False) :
    ∀ γ, ((mark X Y).fam γ).Functional := by
  rintro γ w a x b y (i | i) (j | j) hi hj p q
  · rfl
  · exact (h γ x y a b w p q hi hj).elim
  · exact (h γ y x b a w q p hj hi).elim
  · rfl

private def select (b : Bool) : RTm I Γ (Arms A) (.lab (.arr A)) :=
  if b then .fst .stoup else .snd .stoup

private def tag (b : Bool) : Tm S .pure Γ Tag :=
  if b then .inl .unit else .inr .unit

private def call (x : Var Γ A) (b : Bool) : RTm I Γ (Arms A) .reg :=
  .app (select b) (.var x)

private def route (x : Var Γ A) (v : Tm S .pure Γ Tag) : RTm I Γ (Arms A) .reg :=
  .case v (call (.s x) true) (call (.s x) false)

private abbrev ports (P Q : Assn I (A :: Γ)) (φ : Fx) : LTyR I Γ (Arms A) :=
  .prod (.arr A P φ) (.arr A Q φ)

private theorem call_type {P Q : Assn I (A :: Γ)} {R : Assn I Γ} {φ : Fx}
    (x : Var Γ A) (b : Bool) (ε : E.E Γ) (g : φ.le (E.fx ε))
    (h : ∀ γ, R.sat γ ⊆ (if b then P else Q).sat (γ, I.var x γ)) :
    Der Sg E (.reg .part (ports P Q φ) (call x b) R ε) := by
  have d : Der Sg E (.lab .part (ports P Q φ) (select b) (.arr A (if b then P else Q) φ)) := by
    cases b
    · exact .snd .stoup
    · exact .fst .stoup
  refine .conseq (.app d (.var x) g) ?_
  intro γ
  change R.sat γ ⊆ (if b then P else Q).sat (γ, I.val (.var x) γ)
  rw [Model.val_var]
  exact h γ

-- Once the tag is fixed, the case inherits any grade of the direct jump.
private theorem route_at {P Q : Assn I (A :: Γ)} {R : Assn I Γ}
    (x : Var Γ A) (v : Tm S .pure Γ Tag) (b : Bool) (ε : E.E Γ)
    (h : ∀ γ, R.sat γ ⊆ (if b then P else Q).sat (γ, I.var x γ))
    (hv : ∀ γ, (R.sat γ).Nonempty → I.val v γ = I.val (tag b) γ) :
    Der Sg E (.reg .part (ports P Q .one) (route x v) R ε) ∧
    Der Sg E (.eqReg (ports P Q .one) (route x v) (call x b) R) := by
  have jump := call_type (Sg := Sg) x b ε (Fx.one_le _) h
  have d : Der Sg E (.reg .part (ports P Q .one) (route x v) R (E.join ε ε)) := by
    apply Der.case
    · apply call_type (.s x) true (E.wk ε) (Fx.one_le _)
      rintro ⟨γ, a⟩ w ⟨p, eq⟩
      cases b
      · have bad := (hv γ ⟨w, p⟩).symm.trans eq
        simp [tag, Model.val] at bad
      · exact h γ p
    · apply call_type (.s x) false (E.wk ε) (Fx.one_le _)
      rintro ⟨γ, a⟩ w ⟨p, eq⟩
      cases b
      · exact h γ p
      · have bad := (hv γ ⟨w, p⟩).symm.trans eq
        simp [tag, Model.val] at bad
  have sub : ((call (I := I) (.s x) b).subst₁ .unit) = call x b := by
    cases b <;> simp [call, select, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id]
  have eq : Der Sg E (.eqReg (ports P Q .one) (route x v) (call x b) R) := by
    rw [← sub] at jump ⊢
    cases b
    · exact branch_right (x := .unit) hv d jump
    · exact branch_left (x := .unit) hv d jump
  exact ⟨.eqEffectReg d eq jump, eq⟩

private def probe (x : Var Γ A) (X Y : Assn I Γ) : RTm I Γ (Arms A) .reg :=
  .observe Tag (mark X Y) (route (.s x) (.var .z))

private theorem probe_at {P Q : Assn I (A :: Γ)} {X Y : Assn I Γ}
    (func : ∀ γ, ((mark X Y).fam γ).Functional)
    (x : Var Γ A) (b : Bool)
    (h : ∀ γ, (if b then X else Y).sat γ ⊆ (if b then P else Q).sat (γ, I.var x γ)) :
    Der Sg E (.reg .part (ports P Q .none) (probe x X Y) (if b then X else Y)
      (E.seq (E.seq E.observe E.one) E.inhale)) ∧
    Der Sg E (.eqReg (ports P Q .none) (probe x X Y) (call x b) (if b then X else Y)) := by
  let R := if b then X else Y
  let D := (mark X Y).subst (tag b)
  have dom (γ : I.env Γ) : D.sat γ = R.sat γ := by
    cases b <;> simp [D, R, tag, mark, Assn.subst, Model.val]
  have incl : R.Entails (D.star .emp) := fun γ w p =>
    ⟨w, emp, (dom γ).symm ▸ p, rfl, join_emp w⟩
  have body : Der Sg E (.reg .part (ports P Q .one).wk (route (.s x) (.var .z))
      ((D.star .emp).wk.and (Assn.eqTop (tag b))) (E.wk E.one)) := by
    apply And.left (route_at (.s x) (.var .z) b (E.wk E.one) ?_ ?_)
    · rintro ⟨γ, c⟩ w ⟨⟨a, f, ha, rfl, hj⟩, _⟩
      have eq : a = w := join_cancel hj (join_emp w)
      subst a
      have hw := h γ ((dom γ) ▸ ha)
      cases b <;> exact hw
    · rintro ⟨γ, c⟩ ⟨w, _, z⟩
      rw [Model.val_var]
      change c = I.val (tag b) γ at z
      change c = I.val (Γ := Tag :: Γ) (tag b) (γ, c)
      cases b <;> simpa [tag, Model.val] using z
  have typed : Der Sg E (.reg .part (ports P Q .one) (probe x X Y) R (E.seq E.observe E.one)) :=
    .conseq (.observe (tag b) func body) incl
  have sub : (route (I := I) (.s x) (.var .z)).subst₁ (tag b) = route x (tag b) := by
    simp [route, call, select, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id, Subst.lift, Tm.wk, Tm.ren, Ren.wk]
  obtain ⟨d, eq⟩ := route_at (Sg := Sg) x (tag b) b E.one h (fun _ _ => rfl)
  rw [← sub] at d eq
  have law := Der.observeLaw (tag b) (route (.s x) (.var .z)) func
    (fun γ w p => ⟨w, emp, (dom γ).symm ▸ p, trivial, join_emp w⟩) typed d
  have g : Fx.none.le (Fx.one.both (E.fx (E.inhale (Γ := Γ)))) :=
    ⟨fun z => E.not_inhale _ z.2, fun z => E.not_inhale _ z.2, fun z => E.not_inhale _ z.2⟩
  exact ⟨.narrowReg (.thenReg typed E.inhale) (.prod (.arr (fun _ _ p => p) g)
    (.arr (fun _ _ p => p) g)), .effEq (.transReg law eq) rfl⟩

-- Reassociate at a stoup binder. Substitution cannot enter the decoder.
private theorem decode {j : S.LTy} {K : LTyR I Γ j}
    {enc : RTm I Γ k (.lab j)} {dec : RTm I Γ j (.lab k)}
    (d : Der Sg E (.lab .part L t M)) (he : Der Sg E (.lab .part M enc K))
    (hd : Der Sg E (.lab .part K dec M)) (hi : Der Sg E (.eqLab M (.slet enc dec) .stoup M))
    (ht : Der Sg E (.lab .part L (enc.ssubst t) K)) :
    Der Sg E (.eqLab L (.slet (enc.ssubst t) dec) t M) := by
  have h := Der.congSletLab d.reflLab hi
  have a := Der.stoupBetaLab (.sletLab d (.sletLab he hd)) (.sletLab ht hd)
  have b := Der.stoupBetaLab (.sletLab d .stoup) d
  exact a.symmLab.transLab (h.transLab b)

private abbrev dup : RTm I Γ (.arr A) (.lab (Arms A)) := .pair .stoup .stoup

private theorem diagonal {P Q : Assn I (A :: Γ)} :
    Der Sg E (.lab .part (.arr A (P.or Q) .none) dup (ports P Q .none)) :=
  .pair (.subLab .stoup (.arr (fun _ _ => Or.inl) (Fx.le_refl _)))
    (.subLab .stoup (.arr (fun _ _ => Or.inr) (Fx.le_refl _)))

private theorem at_diagonal {P Q : Assn I (A :: Γ)} {R : Assn I Γ}
    (x : Var Γ A) (b : Bool)
    (h : ∀ γ, R.sat γ ⊆ (if b then P else Q).sat (γ, I.var x γ)) :
    Der Sg E (.eqReg (.arr A (P.or Q) .none) (.slet dup (call x b))
      (.app .stoup (.var x)) R) := by
  have g : Fx.none.le (E.fx (E.inhale (Γ := Γ))) :=
    ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩
  have dom : R.Entails ((P.or Q).subst (.var x)) := by
    intro γ w p
    change w ∈ (P.or Q).sat (γ, I.val (.var x) γ)
    rw [Model.val_var]
    cases b
    · exact .inr (h γ p)
    · exact .inl (h γ p)
  let U := LTyR.arr A (P.or Q) .none
  have s : Der Sg E (.lab .part U .stoup U) := .stoup
  have j : Der Sg E (.lab .part U ((select b).ssubst dup) U) ∧
      Der Sg E (.eqLab U ((select b).ssubst dup) .stoup U) := by
    cases b
    · exact ⟨.snd (.pair s s), .andBeta2 (.snd (.pair s s)) s⟩
    · exact ⟨.fst (.pair s s), .andBeta1 (.fst (.pair s s)) s⟩
  have a := Der.stoupBetaReg (.sletReg diagonal (call_type (Sg := Sg) x b E.inhale g h))
    (.conseq (.app j.1 (.var x) g) dom)
  exact a.transReg (.conseqEq (.congApp j.2 (fun _ => rfl)) dom)

private theorem dispatch {P Q : Assn I (A :: Γ)} (h : ObservableCover P Q) :
    let U := LTyR.arr A (P.or Q) .none
    ∃ dec : RTm I Γ (Arms A) (.lab (.arr A)), Der Sg E (.lab .part (ports P Q .none) dec U) ∧
      Der Sg E (.eqLab U (.slet dup dec) .stoup U) := by
  obtain ⟨X, Y, left, right, cover, f⟩ := h
  let R := P.map (fun δ : I.env (A :: A :: Γ) => (δ.1.1, δ.2)) (fun _ _ => rfl)
  let T := Q.map (fun δ : I.env (A :: A :: Γ) => (δ.1.1, δ.2)) (fun _ _ => rfl)
  have side (b : Bool) : ∀ γ, (if b then X else Y).sat γ ⊆
      (if b then R else T).sat (γ, I.var .z γ) := by
    cases b
    · exact right
    · exact left
  let U := LTyR.arr A (P.or Q) .none
  let K := ports P Q .none
  let r := probe .z X Y
  have atSide (b : Bool) := probe_at (Sg := Sg) (E := E) (mark_functional f) .z b (side b)
  have typeR : Der Sg E (.reg .part K.wk r (P.or Q) (E.seq (E.seq E.observe E.one) E.inhale)) :=
    .conseq (.or (atSide true).1 (atSide false).1) cover
  have eqR (b : Bool) : Der Sg E (.eqReg U.wk (.slet dup r) (.app .stoup (.var .z))
      (if b then X else Y)) :=
    (Der.congSletReg diagonal.reflLab (atSide b).2).transReg (at_diagonal .z b (side b))
  let dec : RTm I Γ (Arms A) (.lab (.arr A)) := .lam (.slet .stoup r)
  have hd : Der Sg E (.lab .part K dec U) :=
    .subLab (.lam (.sletReg .stoup typeR)) (.arr (fun _ _ p => p) (Fx.le_none _))
  have hdup : Der Sg E (.lab .part U (.lam (.slet dup r)) U) :=
    .subLab (.lam (.sletReg (diagonal (P := R) (Q := T)) typeR)) (.arr (fun _ _ p => p) (Fx.le_none _))
  have s : Der Sg E (.lab .part U .stoup U) := .stoup
  have j : Der Sg E (.reg .part U.wk (.app .stoup (.var .z)) (P.or Q) E.inhale) := by
    refine .conseq (.app .stoup (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
    rintro ⟨γ, x⟩ w z
    change w ∈ (P.or Q).sat (γ, I.val (.var .z) (γ, x))
    rwa [Model.val_var]
  have beta := Der.stoupBetaLab (.sletLab diagonal hd) hdup
  exact ⟨dec, hd, beta.transLab ((Der.congLam (.conseqEq (.orEq (eqR true) (eqR false))
    cover)).transLab (eta s j).2)⟩

/-- Equality after encoding reflects back along a typed left inverse.
Only the two encodings are substituted. All uses of the client equations
stay in the original value context. -/
theorem cancel_encoding {j : S.LTy} {K : LTyR I Γ j}
    {enc : RTm I Γ k (.lab j)} {dec : RTm I Γ j (.lab k)}
    (ht : Der Sg E (.lab .part L t M)) (hu : Der Sg E (.lab .part L u M))
    (he : Der Sg E (.lab .part M enc K)) (hd : Der Sg E (.lab .part K dec M))
    (hi : Der Sg E (.eqLab M (.slet enc dec) .stoup M))
    (a : Der Sg E (.lab .part L (enc.ssubst t) K))
    (b : Der Sg E (.lab .part L (enc.ssubst u) K))
    (eq : Der Sg E (.eqLab L (enc.ssubst t) (enc.ssubst u) K)) :
    Der Sg E (.eqLab L t u M) := by
  exact (decode ht he hd hi a).symmLab.transLab
    ((Der.congSletLab eq hd.reflLab).transLab (decode hu he hd hi b))

/-- Reassemble equations for the two projections in the original value context. -/
theorem record_ext {j : S.LTy} {K : LTyR I Γ j} {v w : RTm I Γ l (.lab (.prod k j))}
    (ht : Der Sg E (.lab .part L v ((M.prod K).set .none)))
    (hu : Der Sg E (.lab .part L w ((M.prod K).set .none)))
    (d : Der Sg E (.eqLab L (.fst v) (.fst w) M))
    (e : Der Sg E (.eqLab L (.snd v) (.snd w) K)) :
    Der Sg E (.eqLab L v w (.prod M K)) := by
  have a := (Der.andEta (.pair ht.fst ht.snd) ht).effEqLab rfl ((M.prod K).set_set .none .none)
  have b := (Der.andEta (.pair hu.fst hu.snd) hu).effEqLab rfl ((M.prod K).set_set .none .none)
  exact a.symmLab.transLab ((Der.congPair d e).transLab b)

/-- Forgetting output grades commutes with meet. -/
theorem set_none_meet (M N : LTyR I Γ k) :
    (M.set .none).meet (N.set .none) = (M.meet N).set .none := by
  induction M <;> cases N <;> simp_all [LTyR.meet, LTyR.set, Fx.both, Fx.none]

/-- Meet in the original calculus with an observable cover at each entry.
No weakening of the clients, restriction on replacement, support test,
or substitution law for effects is needed. -/
theorem meet_covered (h : Covered M N)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L t u (M.meet N) := by
  have ht := Der.meet d.left e.left
  have hu := Der.meet d.right e.right
  rw [set_none_meet] at ht hu
  refine ⟨ht, hu, ?_⟩
  induction M with
  | top => cases N; exact d.equation
  | prod a b ih ik =>
    cases N with
    | prod x y =>
      apply record_ext ht hu
      · exact ih h.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩
          ⟨e.left.fst, e.right.fst, e.equation.congFst⟩ ht.fst hu.fst
      · exact ik h.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩
          ⟨e.left.snd, e.right.snd, e.equation.congSnd⟩ ht.snd hu.snd
  | arr C P φ =>
    cases N with
    | arr _ Q ψ =>
      obtain ⟨dec, hd, hi⟩ := dispatch (Sg := Sg) (E := E) h
      have eq : Der Sg E (.eqLab L (.pair t t) (.pair u u) (ports P Q .none)) :=
        .effEqLab (.congPair d.equation e.equation) rfl rfl
      have z := cancel_encoding ht hu (diagonal (P := P) (Q := Q)) hd hi
        (.pair d.left e.left) (.pair d.right e.right) eq
      exact .effEqLab z rfl rfl

end SSA.BaseRecordEquality.Proofs
