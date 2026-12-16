module

public import Silmaril.SSA.BaseRecordEquality.Argument.Defs

/-!
# Recovering a label argument by functional observation

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRecordEquality.Proofs

open Ref Nom SepAlg BaseStructure BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A B : S.Ty} {T : LTyR I (B :: Γ) k}

private def shift (R : Assn I (A :: Γ)) (B : S.Ty) : Assn I (A :: B :: Γ) :=
  R.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

private def reader (R : Assn I (A :: Γ)) : RTm I Γ (.arr A) .reg :=
  .observe A R (.app .stoup (.var .z))

private theorem reader_wk (R : Assn I (A :: Γ)) :
    (reader R).wk (A := B) = reader (shift R B) := by
  have e : R.ren (Ren.wk (A := B)).lift = shift R B := by
    apply Assn.ext
    rintro ⟨⟨γ, b⟩, a⟩
    change R.sat (I.renEnv Ren.wk.lift ((γ, b), a)) = R.sat (γ, a)
    rw [Model.renEnv_lift, Model.renEnv_wk]
  simp [reader, RTm.wk, RTm.ren, e, Tm.ren, Ren.lift]

private theorem read_at {R : Assn I (A :: Γ)} (f : ∀ γ, (R.fam γ).Functional)
    (v : Tm S .pure Γ A) (ε : E.E Γ) :
    Der Sg E (.reg .part (.arr A R .one) (reader R) (R.subst v) ε) ∧
    Der Sg E (.eqReg (.arr A R .one) (reader R) (.app .stoup v) (R.subst v)) := by
  let K := LTyR.arr A R .one
  let r : RTm I (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have body : Der Sg E (.reg .part K.wk r (((R.subst v).star .emp).wk.and (Assn.eqTop v))
      (E.wk ε)) := by
    refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
    rintro ⟨γ, a⟩ w ⟨⟨h, _, p, rfl, j⟩, eq⟩
    have e : h = w := join_cancel j (join_emp w)
    subst h
    change w ∈ R.sat (γ, I.val (.var .z) (γ, a))
    rw [Model.val_var]
    change a = I.val v γ at eq
    subst a
    exact p
  have d : Der Sg E (.reg .part K (reader R) (R.subst v) (E.seq E.observe ε)) :=
    .conseq (.observe v f body) (fun _ w p => ⟨w, emp, p, rfl, join_emp w⟩)
  have j : Der Sg E (.reg .part K (.app .stoup v) (R.subst v) ε) := .app .stoup v (Fx.one_le _)
  have sub : r.subst₁ v = .app .stoup v := by
    simp [r, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
  have eq := Der.observeLaw v r f (fun _ w p => ⟨w, emp, p, trivial, join_emp w⟩) d (sub.symm ▸ j)
  rw [sub] at eq
  exact ⟨.eqEffectReg d eq j, eq⟩

private theorem entry_subst (R : Assn I (A :: Γ)) : (shift R A).subst (.var .z) = R := by
  apply Assn.ext
  rintro ⟨γ, a⟩
  change R.sat (γ, I.val (.var .z) (γ, a)) = R.sat (γ, a)
  rw [Model.val_var]
  rfl

private theorem reader_typing {R : Assn I (A :: Γ)} (f : ∀ γ, (R.fam γ).Functional) (ε : E.E Γ) :
    Der Sg E (.reg .part (.arr A R .one) (reader R) R.ex ε) := by
  apply Der.exReg
  rw [reader_wk]
  have a := (read_at (Sg := Sg) (R := shift R A) (fun δ => f δ.1) (.var .z) (E.wk ε)).1
  rwa [entry_subst] at a

-- The observation is independent of the subdomain. Carry membership
-- in the subdomain through the read, then recover the argument by uniqueness.
private theorem restrict_reader {R P : Assn I (A :: Γ)}
    {ε : E.E Γ} (ro : E.pred .ro ε) (f : ∀ γ, (R.fam γ).Functional) (h : P.Entails R) :
    Der Sg E (.reg .part (.arr A P .none) (reader R) P.ex (E.seq ε E.inhale)) := by
  have d := Der.roInv (reader_typing (Sg := Sg) f ε) ro P.ex .emp E.inhale
  have dom : P.ex.Entails ((R.ex.and P.ex).star .emp) := by
    rintro γ w ⟨x, hx⟩
    exact ⟨w, emp, ⟨⟨x, h _ hx⟩, ⟨x, hx⟩⟩, rfl, join_emp w⟩
  have exits : ((R.and P.ex.wk).star Assn.emp.wk).Entails P := by
    rintro ⟨γ, x⟩ w ⟨v, _, ⟨hx, y, hy⟩, rfl, j⟩
    have e := join_cancel j (join_emp w)
    subst v
    have g : x = y := f γ (join_comm (join_emp w)) (join_comm (join_emp w)) hx (h _ hy)
    subst x
    exact hy
  exact .narrowReg (.conseq d dom) (.arr exits
    ⟨fun z => E.not_inhale _ z.2, fun z => E.not_inhale _ z.2, fun z => E.not_inhale _ z.2⟩)

private abbrev thunk (R : Assn I (A :: Γ)) : RTm I Γ (.arr A) (.lab (.arr .unit)) :=
  .lam (reader (shift R .unit))

private abbrev contracted (R : Assn I (A :: Γ)) : LTyR I Γ (.arr .unit) :=
  .arr .unit R.ex.wk .none

private theorem thunk_wk (R : Assn I (A :: Γ)) :
    (thunk R).wk (A := B) = thunk (shift R B) := by
  have h : (shift R .unit).ren (Ren.wk (A := B)).lift.lift = shift (shift R B) .unit := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, b⟩, c⟩, a⟩
    change (shift R .unit).sat (I.renEnv Ren.wk.lift.lift (((γ, b), c), a)) = R.sat (γ, a)
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
    rfl
  simp [thunk, reader, RTm.wk, RTm.ren, Tm.ren, Ren.lift, h]

private theorem thunk_type {R P : Assn I (A :: Γ)} {ε : E.E Γ}
    (ro : E.pred .ro ε) (f : ∀ γ, (R.fam γ).Functional) (h : P.Entails R) :
    Der Sg E (.lab .part (.arr A P .none) (thunk R) (contracted P)) := by
  have d := restrict_reader (Sg := Sg) (R := shift R .unit) (P := shift P .unit)
    (E.pred_wk .ro ε ro) (fun δ => f δ.1) (fun δ => h (δ.1.1, δ.2))
  exact .subLab (.lam d) (.arr (fun _ _ p => p) (Fx.le_none _))

private theorem unit_beta (r : RTm I Γ l .reg) : (r.wk (A := .unit)).subst₁ .unit = r := by
  rw [wk_eq_subst, RTm.subst₁, subst_subst]
  change r.subst (Subst.wk.comp ((Subst.id Γ).cons .unit)) = r
  have h : Subst.wk.comp ((Subst.id Γ).cons .unit) = Subst.id Γ := by
    funext C x
    simp [Subst.comp, Subst.wk, Subst.cons, Tm.subst]
  rw [h, RuleCorrespondence.subst_identity]

private abbrev discardArg : RTm I Γ (.arr .unit) (.lab (.arr A)) :=
  .lam (.app .stoup .unit)

private theorem unit_call {R : Assn I (A :: Γ)}
    {v : RTm I (A :: Γ) l (.lab (.arr .unit))}
    (h : Der Sg E (.lab .part L.wk v (contracted R).wk)) :
    Der Sg E (.reg .part L.wk (.app v .unit) R E.inhale) := by
  refine .conseq (.app h .unit ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, x⟩ w p
  exact ⟨x, p⟩

private theorem restore {R : Assn I (A :: Γ)} {ε : E.E Γ}
    (ro : E.pred .ro ε) (f : ∀ γ, (R.fam γ).Functional) :
    let U := LTyR.arr A R .none
    Der Sg E (.lab .part (contracted R) discardArg U) ∧
    Der Sg E (.eqLab U (.slet (.slet .stoup (thunk R)) discardArg) .stoup U) := by
  let U := LTyR.arr A R .none
  let K := contracted R
  have hd : Der Sg E (.lab .part K discardArg U) :=
    .subLab (.lam (unit_call (R := R) .stoup)) (.arr (fun _ _ p => p) (Fx.le_none _))
  have he := thunk_type (Sg := Sg) ro f (P := R) (fun _ _ p => p)
  have st : Der Sg E (.lab .part U .stoup U) := .stoup
  have un := Der.stoupBetaLab (.sletLab st he) he
  have w : Der Sg E (.lab .part (U.wk (A := A)) (thunk R).wk K.wk) := by
    rw [thunk_wk]
    exact thunk_type (R := shift R A) (P := shift R A) (E.pred_wk .ro ε ro)
      (fun δ => f δ.1) (fun _ _ p => p)
  have a := unit_call (R := R) (L := U) w
  have b : Der Sg E (.lab .part U (.lam (.app (thunk R).wk .unit)) U) :=
    .subLab (.lam a) (.arr (fun _ _ p => p) (Fx.le_none _))
  have beta := Der.stoupBetaLab (.sletLab he hd) b
  let Z := shift R A
  have g : ∀ γ, (Z.fam γ).Functional := fun δ => f δ.1
  have d := restrict_reader (Sg := Sg) (P := Z) (E.pred_wk .ro ε ro) g (fun _ _ p => p)
  have dom : R.Entails Z.ex := fun δ _ p => ⟨δ.2, p⟩
  have e : Der Sg E (.eqReg U.wk (.app (thunk R).wk .unit) (reader Z) R) := by
    rw [thunk_wk] at a ⊢
    have h : (reader (shift Z .unit)).subst₁ .unit = reader Z := by
      rw [← reader_wk, unit_beta]
    rw [← h]
    exact .arrBeta a (h.symm ▸ Der.conseq d dom)
  have eq := (read_at (Sg := Sg) g (.var .z) E.one).2
  have j : Der Sg E (.reg .part U.wk (.app .stoup (.var .z)) (Z.subst (.var .z)) E.inhale) :=
    .app .stoup (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩
  rw [show Z.subst (.var .z) = R from entry_subst R] at eq j
  have idEq := (Der.congLam (φ := Fx.none) (e.transReg (.effEq eq rfl))).transLab (eta st j).2
  exact ⟨hd, (Der.congSletLab un hd.reflLab).transLab (beta.transLab idEq)⟩

private theorem encode {v w : RTm I Γ l (.lab (.arr A))} {P R : Assn I (A :: Γ)} {φ : Fx}
    {ε : E.E Γ} (ro : E.pred .ro ε) (f : ∀ γ, (R.fam γ).Functional) (h : P.Entails R)
    (d : TypedEquation Sg E L v w (.arr A P φ)) :
    TypedEquation Sg E L (.slet v (thunk R)) (.slet w (thunk R)) (contracted P) := by
  have a := thunk_type (Sg := Sg) ro f h
  exact ⟨.sletLab d.left a, .sletLab d.right a,
    .congSletLab (M := .arr A P .none) (.effEqLab d.equation rfl rfl) a.reflLab⟩

private theorem reflect {v w : RTm I Γ l (.lab (.arr A))} {R : Assn I (A :: Γ)} {φ : Fx}
    {ε : E.E Γ} (ro : E.pred .ro ε) (f : ∀ γ, (R.fam γ).Functional)
    (ht : Der Sg E (.lab .part L v (.arr A R .none)))
    (hu : Der Sg E (.lab .part L w (.arr A R .none)))
    (e : Der Sg E (.eqLab L (.slet v (thunk R)) (.slet w (thunk R)) (contracted R))) :
    Der Sg E (.eqLab L v w (.arr A R φ)) := by
  obtain ⟨hd, hi⟩ := restore (Sg := Sg) ro f
  have a := thunk_type (Sg := Sg) ro f (P := R) (fun _ _ p => p)
  have h := cancel_encoding ht hu (.sletLab .stoup a) hd hi (.sletLab ht a) (.sletLab hu a) e
  exact .effEqLab h rfl rfl

private theorem unit_free : ∀ C ∈ arguments (.arr .unit : S.LTy),
    ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅ := by
  intro C h
  simp only [arguments, List.mem_singleton] at h
  subst C
  exact Std.supp_punit

private theorem hide_grade (T : LTyR I (B :: Γ) k) : (T.set .none).ex = T.ex.set .none := by
  induction T <;> simp_all [LTyR.ex, LTyR.set]

/-- Hide any witness if each argument can be recovered after the witness
is hidden. No proof under an argument binder is required. -/
theorem ex_recoverable (g : EffectSubst E) {ε : E.E Γ} (ro : E.pred .ro ε)
    (f : Recoverable T.ex) (d : TypedEquation Sg E L.wk t.wk u.wk T) :
    TypedEquation Sg E L t u T.ex := by
  have ht := Der.exLab d.left
  have hu := Der.exLab d.right
  rw [hide_grade] at ht hu
  refine ⟨ht, hu, ?_⟩
  induction T with
  | top => exact (Der.topEta ht .top).transLab (Der.topEta hu .top).symmLab
  | prod a b ih ik =>
    apply record_ext ht hu
    · exact ih f.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ ht.fst hu.fst
    · exact ik f.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ ht.snd hu.snd
  | arr C P φ =>
    let R := (P.map (fun δ : I.env (B :: C :: Γ) => ((δ.1.1, δ.2), δ.1.2)) (fun _ _ => rfl)).ex
    change ∀ γ, (R.fam γ).Functional at f
    have p : P.Entails (shift R B) := fun δ _ hw => ⟨δ.1.2, hw⟩
    have e := encode (E.pred_wk .ro ε ro) (fun δ => f δ.1) p d
    rw [← thunk_wk] at e
    have a := ex_supported g unit_free (t := .slet t (thunk R)) (u := .slet u (thunk R)) e
    apply reflect ro f ht hu
    refine .subEq a.equation (.arr ?_ (Fx.le_refl _))
    rintro ⟨γ, z⟩ w ⟨x, y, hw⟩
    exact ⟨y, x, hw⟩

/-- A second route to meet. The argument must be recoverable on the
union. The two sides need not be distinguishable there. -/
theorem meet_recoverable (g : EffectSubst E) {ε : E.E Γ} (ro : E.pred .ro ε)
    (f : Recoverable (M.meet N))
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
      · exact ih f.1 ⟨d.left.fst, d.right.fst, d.equation.congFst⟩
          ⟨e.left.fst, e.right.fst, e.equation.congFst⟩ ht.fst hu.fst
      · exact ik f.2 ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩
          ⟨e.left.snd, e.right.snd, e.equation.congSnd⟩ ht.snd hu.snd
  | arr C P φ =>
    cases N with
    | arr _ Q ψ =>
      have a := encode ro f (fun _ _ => Or.inl) d
      have b := encode ro f (fun _ _ => Or.inr) e
      have z := meet_supported g unit_free a b
      apply reflect ro f ht hu
      refine .subEq z.equation (.arr ?_ (Fx.le_none _))
      rintro ⟨γ, c⟩ w ⟨x, hx | hx⟩
      · exact .inl ⟨x, hx⟩
      · exact .inr ⟨x, hx⟩

/-- A heap entry can take an arbitrary argument whose encoding is stored
at a known address. No precision is needed for the rest of the heap.
The address and encoding are proof data, not additional pure operations. -/
theorem recover_from_cell {Δ : Ctx Std.sig} {C : Std.sig.Ty}
    {U : LTyR (Std.model 𝔸) Δ (.arr C)}
    (key : (Std.model 𝔸).env Δ → 𝔸)
    (value : (Std.model 𝔸).ty C → Val 𝔸) (inj : Function.Injective value)
    (stored : ∀ γ x p, p ∈ U.at γ x → p.val (key γ) = some (value x)) :
    Recoverable U := by
  cases U with
  | arr _ P φ =>
    intro γ w a p b q x y j k hp hq
    have hx := Heap.join_val (join_comm j) (stored γ x p hp)
    have hy := Heap.join_val (join_comm k) (stored γ y q hq)
    exact inj (Option.some.inj (hx.symm.trans hy))

end SSA.BaseRecordEquality.Proofs
