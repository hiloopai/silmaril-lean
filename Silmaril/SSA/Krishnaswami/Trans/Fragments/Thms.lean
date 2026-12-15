module

public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.Fragments

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Fragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

open EEC (ofTy ofCtx ofLTy ofCTy)

namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

section direct

variable {Γ : Ctx S} {A B : VTy S.Base}

/-- 8.6(g) at the types `F A`, `F B`: `⟦iter s (z. t)⟧ = ⟦s⟧ ▷ (⟦t⟧°)‡`. -/
theorem interpC_iter_ret (s : Cmp S Γ none (.F A))
    (t : Cmp S Γ (some (.F A)) (.oplus (.F B) (.F A))) :
    I.interpC (Cmp.iter (S₁ := .ret A) (S₂ := .ret B) s t) =
      M.KD.bind (I.interpC s) (M.KD.iter
        (Model.toK (I.ret (.ret A)) (I.ret (.oplus (.ret B) (.ret A))) (I.interpC t))) :=
  proof_interpC_iter_ret I s t

/-- The Kleisli form of the loop body of `E⟦iter a {ιr x : b}⟧` is `⟦E⟦b⟧⟧`
(proofs.md §8.9(a), the iter clause: `T° = ⟦b⟧ ▷ ⌈π₂⌉ = ⟦b⟧`). -/
theorem toK_iterBody (t : Cmp S (A :: Γ) none (.F (.sum B A))) :
    Model.toK (I.ret (.ret A)) (I.ret (.oplus (.ret B) (.ret A))) (I.interpC (Tm.iterBody t)) =
      I.interpC t :=
  proof_toK_iterBody I t

end direct

/-! The clauses of `E` (notes §3.1), one lemma for each: `⟦E⟦a⟧⟧` is the clause of proofs.md §3.1
for `a`, written with the operations of `K_d` and the denotations `⟦E⟦−⟧⟧` of the subterms. -/

section directE

variable {ε : Eff} {Γ : SSA.Ctx S} {A B C : S.Ty}

theorem interpC_E_var (x : SSA.Var Γ A) :
    I.interpC (Tm.var x : Tm S ε Γ A).E = M.KD.pure (I.var x.emb) :=
  proof_interpC_E_var I x

theorem interpC_E_pop (p : S.POp) (a : Tm S ε Γ (S.psrc p)) :
    I.interpC (Tm.pop p a).E = M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ I.pop p)) :=
  proof_interpC_E_pop I p a

theorem interpC_E_eop (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) :
    I.interpC (Tm.eop f a).E =
      M.KD.bind (I.interpC a.E) (M.KD.reidx (snd _ _) (I.eopD f)) :=
  proof_interpC_E_eop I f a

theorem interpC_E_let (a : Tm S ε Γ A) (b : Tm S ε (A :: Γ) B) :
    I.interpC (Tm.let_ a b).E = M.KD.bind (I.interpC a.E) (I.interpC b.E) :=
  proof_interpC_E_let I a b

theorem interpC_E_unit : I.interpC (Tm.unit : Tm S ε Γ .unit).E = M.KD.pure (toUnit _) :=
  proof_interpC_E_unit I

theorem interpC_E_pair (a : Tm S ε Γ A) (b : Tm S ε Γ B) :
    I.interpC (Tm.pair a b).E =
      M.KD.bind (I.interpC a.E) (M.KD.bind (M.KD.reidx (fst _ _) (I.interpC b.E))
        (M.KD.pure (lift (fst _ _ ≫ snd _ _) (snd _ _)))) :=
  proof_interpC_E_pair I a b

theorem interpC_E_letpair (a : Tm S ε Γ (.prod A B)) (c : Tm S ε (B :: A :: Γ) C) :
    I.interpC (Tm.letpair a c).E =
      M.KD.bind (I.interpC a.E) (M.KD.reidx (SSA.Interp.unpair _ _ _) (I.interpC c.E)) :=
  proof_interpC_E_letpair I a c

theorem interpC_E_inl (a : Tm S ε Γ A) :
    I.interpC (Tm.inl (B := B) a).E =
      M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ Distributive.inl _ _)) :=
  proof_interpC_E_inl I a

theorem interpC_E_inr (a : Tm S ε Γ B) :
    I.interpC (Tm.inr (A := A) a).E =
      M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ Distributive.inr _ _)) :=
  proof_interpC_E_inr I a

theorem interpC_E_case (a : Tm S ε Γ (.sum A B)) (b : Tm S ε (A :: Γ) C)
    (c : Tm S ε (B :: Γ) C) :
    I.interpC (Tm.case a b c).E =
      M.KD.bind (I.interpC a.E) (M.KD.case (I.interpC b.E) (I.interpC c.E)) :=
  proof_interpC_E_case I a b c

theorem interpC_E_abort (a : Tm S ε Γ .zero) :
    I.interpC (Tm.abort (A := A) a).E = M.KD.bind (I.interpC a.E) M.KD.abort :=
  proof_interpC_E_abort I a

theorem interpC_E_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    I.interpC (Tm.iter a b).E = M.KD.bind (I.interpC a.E) (M.KD.iter (I.interpC b.E)) :=
  proof_interpC_E_iter I a b

end directE

/-! ## Values -/

section values

variable (K : IndexedElgotFreyd.{w} V)
  (eop : (f : S.EOp) → K.Hom ((S.esrc f).interp I.base) ((S.etrg f).interp I.base))

/-- A variable denotes the same projection in both semantics. -/
theorem var_emb_heq {Γ : SSA.Ctx S} {A : S.Ty} (x : SSA.Var Γ A) :
    HEq (I.var x.emb) ((I.toInterp K eop).var x) :=
  proof_var_emb_heq I K eop x

/-- A pure term of λ_iter, read as a value of EEC†, denotes the map of `V` that it denotes in
λ_iter and λ_lab.  The equation is heterogeneous: see `vty_ofTy`. -/
theorem interpV_toVal_heq : {Γ : SSA.Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq (I.interpV v.toVal) ((I.toInterp K eop).interpP v) :=
  @proof_interpV_toVal_heq V _ _ _ S M I K eop

end values

/-! ## Proposition 8.9(a) -/

section partA

theorem ctx_toD (Γ : SSA.Ctx S) : I.ctx (ofCtx Γ) = I.toD.ctx Γ :=
  proof_ctx_toD I Γ

theorem vt_toD (A : S.Ty) : I.vt (ofTy A) = I.toD.ty A :=
  proof_vt_toD I A

theorem toD_pop_heq (p : S.POp) : HEq (I.pop p) (I.toD.pop p) :=
  proof_toD_pop_heq I p

theorem var_toD {Γ : SSA.Ctx S} {A : S.Ty} (x : SSA.Var Γ A) : HEq (I.var x.emb) (I.toD.var x) :=
  proof_var_toD I x

/-- **Proposition 8.9(a)** of proofs.md.  For `Γ ⊢ a : A` in λ_iter, `⟦E⟦a⟧⟧` is the denotation
of `a` in the indexed Freyd category `K_d` of the model, with `⟦f⟧ = ⟦f⟧_d`.

`E⟦a⟧` has the empty stoup and type `F A`, and for such a map the Kleisli form `(−)°` of
proofs.md §8.4(c) is the identity (`Model.toK₀_free`); `toK₀_interpC_E` is the same statement
with `(−)°` written.

The equation is heterogeneous.  The left side is a map out of `⟦ofCtx Γ⟧` in the semantics of
EEC† and the right side a map out of `⟦Γ⟧` in the semantics of λ_iter, and these objects are
equal but not definitionally (`ctx_toD`, `vt_toD`).  `interpC_E_eqToHom` is the same statement
with the transport written out. -/
theorem interpC_E {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (I.interpC a.E) (I.toD.interp a) :=
  proof_interpC_E I a

/-- Proposition 8.9(a) with the Kleisli form written: `⟦E⟦a⟧⟧° = ⟦a⟧`. -/
theorem toK₀_interpC_E {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (Model.toK₀ (I.ret (.ret (ofTy A))) (I.interpC a.E)) (I.toD.interp a) :=
  proof_toK₀_interpC_E I a

/-- Proposition 8.9(a) with the transport written out. -/
theorem interpC_E_eqToHom {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    I.interpC a.E =
      eqToHom (I.ctx_toD Γ) ≫ (I.toD.interp a : I.toD.ctx Γ ⟶ M.hom M.I (M.cop (I.toD.ty A) M.I)) ≫
        eqToHom (congrArg (fun X => M.hom M.I (M.cop X M.I)) (I.vt_toD A).symm) :=
  HEqC.eq_eqToHom _ _ (I.interpC_E a)

/-- A pure term, read as a value of EEC†, denotes what it denotes in λ_iter. -/
theorem interpV_toD {Γ : SSA.Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    HEq (I.interpV v.toVal) (I.toD.interpP v) := I.interpV_toVal_heq _ _ v

/-- **Corollary of 8.9**, for λ_iter: the calculus is sound in every Elgot model, with no
proviso.  If `a ≈ a'` then `⟦E⟦a⟧⟧ = ⟦E⟦a'⟧⟧`. -/
theorem E_sound {Γ : SSA.Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : a ≈ a') :
    I.interpC a.E = I.interpC a'.E :=
  eq_of_heq ((I.interpC_E a).trans ((heq_of_eq (I.toD.sound h)).trans (I.interpC_E a').symm))

end partA

section label

variable {Γ : Ctx S} {A B : VTy S.Base}

variable (L L' N N₁ N₂ : LTy S.Base)

/-- `k° = ⌈π₂⌉` (8.6(a')). -/
theorem kl_stoup : I.kl L L (.stoup : Cmp S Γ (some L.toC) L.toC) = M.KL.pure (snd _ _) :=
  proof_kl_stoup I L

/-- `(fst t)° = (id × inl)*t°` (8.6(b'), (d')). -/
theorem kl_fst (t : Cmp S Γ (some L.toC) (LTy.with_ N₁ N₂).toC) :
    I.kl L N₁ (.fst t) = M.KL.reidx (_ ◁ Distributive.inl _ _) (I.kl L (.with_ N₁ N₂) t) :=
  proof_kl_fst I L N₁ N₂ t

theorem kl_snd (t : Cmp S Γ (some L.toC) (LTy.with_ N₁ N₂).toC) :
    I.kl L N₂ (.snd t) = M.KL.reidx (_ ◁ Distributive.inr _ _) (I.kl L (.with_ N₁ N₂) t) :=
  proof_kl_snd I L N₁ N₂ t

/-- `⟨t, s⟩° = [t°, s°]` (8.6(d')). -/
theorem kl_pair (t : Cmp S Γ (some L.toC) N₁.toC) (s : Cmp S Γ (some L.toC) N₂.toC) :
    I.kl L (.with_ N₁ N₂) (.pair t s) = M.KL.case (I.kl L N₁ t) (I.kl L N₂ s) :=
  proof_kl_pair I L N₁ N₂ t s

/-- `⟨⟩°` is the element of `K_l(Γ × 0; |L|)`. -/
theorem kl_top : I.kl L .top (.top : Cmp S Γ (some L.toC) .top) = M.KL.abort :=
  proof_kl_top I L

/-- `(λx. r)° = r°` (8.6(e')). -/
theorem kl_lam (r : Cmp S (A :: Γ) (some L.toC) .ans) :
    I.kl L (.arr A) (.lam r) = I.kr L r :=
  proof_kl_lam I L r

/-- `(fix s (k'. t))° = (t°)‡ ▷ s°` (8.6(g')). -/
theorem kl_fix (s : Cmp S Γ (some L.toC) L'.toC)
    (t : Cmp S Γ (some (.with_ L'.toC N.toC)) N.toC) :
    I.kl L N (.fix s t) =
      M.KL.bind (M.KL.iter (I.kl (.with_ L' N) N t))
        (M.KL.reidx (fst _ _ ▷ _) (I.kl L L' s)) :=
  proof_kl_fix I L L' N s t

/-- `(let k' = t; s)° = s° ▷ t°` (8.6(b')). -/
theorem kl_slet (t : Cmp S Γ (some L.toC) L'.toC) (s : Cmp S Γ (some L'.toC) N.toC) :
    I.kl L N (.slet t s) =
      M.KL.bind (I.kl L' N s) (M.KL.reidx (fst _ _ ▷ _) (I.kl L L' t)) :=
  proof_kl_slet I L L' N t s

/-- `(let k' = t; r)° = r° ▷ t°` (8.6(b')). -/
theorem kr_slet (t : Cmp S Γ (some L.toC) L'.toC) (r : Cmp S Γ (some L'.toC) .ans) :
    I.kr L (.slet t r) = M.KL.bind (I.kr L' r) (I.kl L L' t) :=
  proof_kr_slet I L L' t r

/-- `(t(v))° = ⟨id, v⟩*t°` (8.6(f')). -/
theorem kr_app (t : Cmp S Γ (some L.toC) (LTy.arr A).toC) (v : Val S Γ A) :
    I.kr L (.app t v) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) (I.kl L (.arr A) t) :=
  proof_kr_app I L t v

/-- `(f(v; λx. r))° = v*⟦f⟧_l ▷ r°`: the clause for `let x = f(v); r`. -/
theorem kr_opl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (r : Cmp S (ofTy (S.etrg f) :: Γ) (some L.toC) .ans) :
    I.kr L (.opl f v (.lam r)) =
      M.KL.bind (M.KL.reidx (I.interpV v) (I.eopL f)) (I.kr L r) :=
  proof_kr_opl I L f v r

/-- `(let x = v; r)° = ⟨id, v⟩*r°` (8.6(c')). -/
theorem kr_let (v : Val S Γ A) (r : Cmp S (A :: Γ) (some L.toC) .ans) :
    I.kr L (.let_ v r) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) (I.kr L r) :=
  proof_kr_let I L v r

theorem kr_letpair (v : Val S Γ (.prod A B)) (r : Cmp S (B :: A :: Γ) (some L.toC) .ans) :
    I.kr L (.letpair v r) =
      M.KL.reidx (lift (𝟙 _) (I.interpV v) ≫ SSA.Interp.unpair _ _ _) (I.kr L r) :=
  proof_kr_letpair I L v r

theorem kr_case (v : Val S Γ (.sum A B)) (r₁ : Cmp S (A :: Γ) (some L.toC) .ans)
    (r₂ : Cmp S (B :: Γ) (some L.toC) .ans) :
    I.kr L (.case v r₁ r₂) =
      M.KL.reidx (lift (𝟙 _) (I.interpV v)) (M.KL.case (I.kr L r₁) (I.kr L r₂)) :=
  proof_kr_case I L v r₁ r₂

theorem kr_abort (v : Val S Γ .zero) :
    I.kr L (.abort v) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) M.KL.abort :=
  proof_kr_abort I L v

end label

section partB

theorem ctx_toL (Γ : SSA.Ctx S) : I.ctx (ofCtx Γ) = I.toL.ctx Γ :=
  proof_ctx_toL I Γ

theorem vt_toL (A : S.Ty) : I.vt (ofTy A) = I.toL.ty A :=
  proof_vt_toL I A

theorem car_toL (L : S.LTy) : I.vt (ofLTy L).car = I.toL.lty L :=
  proof_car_toL I L

theorem interpV_toL {Γ : SSA.Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    HEq (I.interpV v.toVal) (I.toL.interpP v) :=
  proof_interpV_toL I v

/-- **Proposition 8.9(b)** of proofs.md.  For a label term `t` and a region `r` of λ_lab, the
Kleisli form of the denotation in the model of the embedded term is the denotation of `t`,
respectively `r`, in the indexed Freyd category `K_l` of the model, with `⟦f⟧ = ⟦f⟧_l`.

The equation is heterogeneous, for the reason given at `interpC_E`: here the objects that are
equal but not definitionally so are `⟦ofCtx Γ⟧ = ⟦Γ⟧` and `⟦|ofLTy L|⟧ = ⟦|L|⟧` (`ctx_toL`,
`car_toL`). -/
theorem kform_toCmp {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq (I.kform L P u.toCmp) (I.toL.interpL u) :=
  proof_kform_toCmp I u

/-- Proposition 8.9(b) for label terms: `⟦t⟧° = ⟦t⟧`. -/
theorem kl_toCmp {Γ : SSA.Ctx S} {L N : S.LTy} (t : Lbl S Γ L N) :
    HEq (I.kl (ofLTy L) (ofLTy N) t.toCmp) (I.toL.interpL t) :=
  I.kform_toCmp t

/-- Proposition 8.9(b) for regions: `⟦r⟧° = ⟦r⟧`. -/
theorem kr_toCmp {Γ : SSA.Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    HEq (I.kr (ofLTy L) r.toCmp) (I.toL.interpL r) :=
  I.kform_toCmp r

/-- Proposition 8.9(b) for label terms, with the transport written out. -/
theorem kl_toCmp_eqToHom {Γ : SSA.Ctx S} {L N : S.LTy} (t : Lbl S Γ L N) :
    I.kl (ofLTy L) (ofLTy N) t.toCmp =
      eqToHom (HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL N)) ≫
        (I.toL.interpL t : I.toL.ctx Γ ⊗ I.toL.lty N ⟶ M.hom (M.pow (I.toL.lty L) M.R) M.R) ≫
        eqToHom (congrArg (fun X => M.hom (M.pow X M.R) M.R) (I.car_toL L).symm) :=
  HEqC.eq_eqToHom _ _ (I.kl_toCmp t)

/-- Proposition 8.9(b) for regions, with the transport written out. -/
theorem kr_toCmp_eqToHom {Γ : SSA.Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    I.kr (ofLTy L) r.toCmp =
      eqToHom (I.ctx_toL Γ) ≫
        (I.toL.interpL r : I.toL.ctx Γ ⟶ M.hom (M.pow (I.toL.lty L) M.R) M.R) ≫
        eqToHom (congrArg (fun X => M.hom (M.pow X M.R) M.R) (I.car_toL L).symm) :=
  HEqC.eq_eqToHom _ _ (I.kr_toCmp r)

/-- Equal label terms, and equal regions, have embeddings with the same Kleisli form. -/
theorem kform_sound {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : LEqv u u') : I.kform L P u.toCmp = I.kform L P u'.toCmp :=
  proof_kform_sound I h

/-- **Corollary of 8.9**, for λ_lab: the calculus is sound in every Elgot model, with no
proviso.  If `u = u'` for label terms or regions then the embedded terms have the same
denotation. -/
theorem toCmp_sound {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : LEqv u u') : I.interpC u.toCmp = I.interpC u'.toCmp :=
  proof_toCmp_sound I h

/-- Equal values of λ_lab have embeddings with the same denotation. -/
theorem toVal_sound {Γ : SSA.Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A} (h : VEqv v v') :
    I.interpV v.toVal = I.interpV v'.toVal :=
  eq_of_heq ((I.interpV_toL v).trans
    ((heq_of_eq (I.toL.sound_val h)).trans (I.interpV_toL v').symm))

end partB

end Interp

end EEC

end SSA
