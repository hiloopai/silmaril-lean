module

public import Silmaril.Proofs.SSA.RegionExchange.Composition

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

def Label (k : C.Exit M → Code C L) : Prop :=
  ∃ (Γ : Ctx S) (t : Lbl S Γ L M) (γ : C.Env Γ), atC t γ = k

theorem label (t : Lbl S Γ L M) (γ : C.Env Γ) : Label (atC t γ) := ⟨Γ, t, γ, rfl⟩

def Term (a : Code C L) : Prop := ∃ p, a = cls p

theorem TypedAt.term {a : Code C L} (d : TypedAt a U Q) : Term a :=
  let ⟨p, h, _⟩ := d
  ⟨p, h⟩

theorem E.left {a b : Code C L} (e : E G a b U Q) : TypedAt a U Q :=
  let ⟨p, _, h, _, d⟩ := e
  ⟨p, h, (eqder_typed d).1⟩

variable {a b : Code C M} {k l : C.Exit M → Code C L}

theorem together (p : Term a) (q : Label k) :
    ∃ (Θ : Ctx S) (r : Reg S Θ M) (t : Lbl S Θ L M) (θ : C.Env Θ),
      atC r θ .unit = a ∧ atC t θ = k := by
  obtain ⟨⟨t, γ, x⟩, rfl⟩ := p
  obtain ⟨_, j, δ, rfl⟩ := q
  obtain ⟨_, r, _, θ, h, _⟩ := asReg t .stoup γ x
  obtain ⟨_, ρ, σ, ω, hρ, hσ⟩ := common θ δ
  refine ⟨_, r.ren ρ, j.ren σ, ω, ?_, at_rename σ hσ j⟩
  rw [at_rename ρ hρ, h]; rfl

theorem E.bind (hk : Label k) (hl : Label l) (h : E G a b U K)
    (j : ∀ y, E G (k y) (l y) (K y) Q) : E G (bind a k) (bind b l) U Q := by
  obtain ⟨_, t, s, γ, rfl, rfl⟩ := together h.left.term hk
  obtain ⟨_, v, w, δ, rfl, rfl⟩ := together h.symm.left.term hl
  rw [← at_sub, ← at_sub]
  exact eq_serial h j

theorem TypedAt.bind (hk : Label k) (d : TypedAt a U K)
    (j : ∀ y, TypedAt (k y) (K y) Q) : TypedAt (bind a k) U Q :=
  (E.bind hk hk (E.refl (G := C.noSchemas) d) (fun y => E.refl (j y))).left

theorem bind_assoc {j : C.Exit L → Code C N} (ha : Term a) (hk : Label k) (hj : Label j) :
    bind (bind a k) j = bind a (fun y => bind (k y) j) := by
  obtain ⟨_, r, t, θ, rfl, rfl⟩ := together ha hk
  obtain ⟨_, s, τ, rfl⟩ := hj
  obtain ⟨_, ρ, σ, ω, hρ, hσ⟩ := common θ τ
  rw [← at_rename ρ hρ r, ← at_rename ρ hρ t, ← at_rename σ hσ s,
    ← at_sub, ← at_sub, LTm.ssubst_ssubst, at_sub]
  exact congrArg _ (funext (at_sub _ _ _))

def pureC (x : C.Exit L) : Code C L := atC (C := C) (Γ := []) .stoup .unit x

theorem at_id (γ : C.Env Γ) (x : C.Exit L) : atC .stoup γ x = pureC x := by
  let ρ : Ren ([] : Ctx S) Γ := fun _ v => nomatch v
  exact at_ren ρ .stoup γ x

theorem bind_pure (x : C.Exit M) (hk : Label k) : bind (pureC x) k = k x := by
  obtain ⟨_, t, γ, rfl⟩ := hk
  rw [← at_id γ, ← at_sub, LTm.stoup_ssubst]

theorem typed_pure (y : C.Exit L) : TypedAt (pureC y) (Q y) Q :=
  typed_cls.mpr .stoup

theorem at_tab (r : Reg S (M.erase :: Γ) L) (γ : C.Env Γ) (y : C.Exit M) :
    atC (LTm.tab M r) γ y = atC (C := C) r (γ, y) .unit := by
  induction M generalizing Γ with
  | arr A => exact at_lam r γ y
  | top => exact y.elim
  | prod M N ih jh =>
    unfold LTm.tab
    cases y with
    | inl a =>
      refine (step (.left _ _)).trans ((ih _ _ _).trans ((step (.subst _ r)).trans ?_))
      rw [Interp.subst_cons, Interp.subst_wk]
      simp only [Interp.interpP, Interp.var]
      rfl
    | inr b =>
      refine (step (.right _ _)).trans ((jh _ _ _).trans ((step (.subst _ r)).trans ?_))
      rw [Interp.subst_cons, Interp.subst_wk]
      simp only [Interp.interpP, Interp.var]
      rfl

/-- A continuation abstracted over the region result and a tagged exit. -/
def Binary (k : C.Exit (.arr B) → C.Exit M → Code C L) : Prop :=
  ∃ (Γ : Ctx S) (t : Lbl S (B :: Γ) L M) (γ : C.Env Γ),
    (fun b => atC (C := C) t (γ, b)) = k

theorem binary (t : Lbl S (B :: Γ) L M) (γ : C.Env Γ) :
    Binary (B := B) (fun b => atC (C := C) t (γ, b)) := ⟨Γ, t, γ, rfl⟩

variable {w : C.Exit (.arr B) → C.Exit M → Code C L}

theorem Binary.row (h : Binary w) (b : C.Exit (.arr B)) : Label (w b) := by
  obtain ⟨_, t, γ, rfl⟩ := h
  exact label t (γ, b)

def flip (t : Lbl S (B :: Γ) L M) : Lbl S (M.erase :: Γ) L (.arr B) :=
  .lam (LTm.dispatch M (.var (.s .z)) t.wk₁)

theorem at_flip (t : Lbl S (B :: Γ) L M) (γ : C.Env Γ) (a : C.Exit M) :
    atC (C := C) (flip t) (γ, a) = fun b => atC (C := C) t (γ, b) a := by
  funext b
  rw [flip, at_lam, at_dispatch, LTm.wk₁, at_ren, Interp.ren_lift, Interp.ren_wk]
  simp only [Interp.interpP, Interp.var]
  rfl

theorem Binary.col (h : Binary w) (a : C.Exit M) : Label (M := .arr B) (fun b => w b a) := by
  obtain ⟨_, t, γ, rfl⟩ := h
  exact ⟨_, flip t, (γ, a), at_flip t γ a⟩

/-- Perform the second region after receiving a tagged exit. -/
def delay (s : Reg S Γ (.arr B)) (t : Lbl S (B :: Γ) L M) : Lbl S Γ L M :=
  LTm.tab M (.slet (flip t) s.wk)

theorem at_delay (s : Reg S Γ (.arr B)) (t : Lbl S (B :: Γ) L M) (γ : C.Env Γ) :
    atC (delay s t) γ = fun a => bind (atC s γ .unit) (fun b => atC (C := C) t (γ, b) a) := by
  funext a
  rw [delay, at_tab, at_slet, at_wk, at_flip]

end Silmaril.SSA.RegionExchange.Proofs
