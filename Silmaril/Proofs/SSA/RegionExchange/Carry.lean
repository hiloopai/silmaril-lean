module

public import Silmaril.Proofs.SSA.RegionExchange.Simulation

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

/-- The extra state contains the single result and the original control tag. -/
abbrev State (B : S.Ty) (N : S.LTy) : S.LTy := .arr (.prod B N.erase)

def carry (B : S.Ty) (N : S.LTy) : Lbl S (B :: Γ) (State B N) N :=
  LTm.tab N (.app .stoup (.pair (.var (.s .z)) (.var .z)))

theorem at_carry (γ : C.Env Γ) (b : C.Exit (.arr B)) (a : C.Exit N) :
    atC (C := C) (carry B N) (γ, b) a = pureC (L := State B N) (b, a) := by
  rw [carry, at_tab, at_app, at_id]
  simp only [Interp.interpP, Interp.var]
  rfl

def body (t : Lbl S Γ (.prod M N) N) (k : Lbl S (B :: Γ) L M) :
    Lbl S Γ (.prod L (State B N)) (State B N) :=
  .lam (.letpair (.var .z) (LTm.dispatch N (.var .z) (t.wk.ssubst (sides k (carry B N))).wk₁.wk))

theorem at_body (t : Lbl S Γ (.prod M N) N) (k : Lbl S (B :: Γ) L M)
    (γ : C.Env Γ) (b : C.Exit (.arr B)) (a : C.Exit N) :
    atC (body t k) γ (b, a) =
      bind (atC t γ a) (atC (C := C) (sides k (carry B N)) (γ, b)) := by
  rw [body, at_lam]
  refine (step (.letpair _ _)).trans ?_
  let u := t.wk.ssubst (sides k (carry B N))
  simp only [Interp.interpP, Interp.var]
  change atC (C := C) (LTm.dispatch N (.var .z) (u.wk₁ (C := .prod B N.erase)).wk)
    (((γ, (b, a)), b), a) .unit = _
  rw [at_dispatch, at_wk, LTm.wk₁, at_ren, Interp.ren_lift, Interp.ren_wk]
  simp only [Interp.interpP, Interp.var]
  change atC (C := C) u (γ, b) a = _
  unfold u
  rw [at_sub, at_wk]

variable {O : S.LTy}

theorem at_sides_left (f : Lbl S Γ L M) (h : Lbl S Γ O N) (γ : C.Env Γ) (y : C.Exit M) :
    atC (sides f h) γ (.inl y) =
      bind (atC f γ y) (fun z => pureC (L := .prod L O) (.inl z)) := by
  rw [sides, at_left, at_sub]
  congr 1
  funext z
  rw [at_fst, at_id]

theorem at_sides_right (f : Lbl S Γ L M) (h : Lbl S Γ O N) (γ : C.Env Γ) (y : C.Exit N) :
    atC (sides f h) γ (.inr y) =
      bind (atC h γ y) (fun z => pureC (L := .prod L O) (.inr z)) := by
  rw [sides, at_right, at_sub]
  congr 1
  funext z
  rw [at_snd, at_id]

/-- Regardless of the edge taken, perform the other computation and route
its result to the appropriate block. -/
theorem sides_delay (s : Reg S Γ (.arr B)) (f : Lbl S (B :: Γ) L M)
    (h : Lbl S (B :: Γ) O N) (γ : C.Env Γ) :
    atC (sides (delay s f) (delay s h)) γ =
      fun a => bind (atC s γ .unit) (fun b => atC (C := C) (sides f h) (γ, b) a) := by
  funext a
  have hs : Term (atC s γ .unit) := ⟨_, rfl⟩
  cases a with
  | inl x =>
    simp only [at_sides_left, at_delay]
    apply bind_assoc hs ((binary f γ).col x)
    exact ⟨Γ, .fst .stoup, γ, funext fun z => (at_fst _ _ _).trans (at_id (L := .prod L O) γ (.inl z))⟩
  | inr x =>
    simp only [at_sides_right, at_delay]
    apply bind_assoc hs ((binary h γ).col x)
    exact ⟨Γ, .snd .stoup, γ, funext fun z => (at_snd _ _ _).trans (at_id (L := .prod L O) γ (.inr z))⟩

theorem delay_carry_bind (s : Reg S Γ (.arr B)) (d : Lbl S Γ L (State B N))
    (γ : C.Env Γ) (a : C.Exit N) :
    bind (atC (delay s (carry B N)) γ a) (atC d γ) =
      bind (atC s γ .unit) (fun b => atC d γ (b, a)) := by
  rw [at_delay]
  have hs : Term (atC s γ .unit) := ⟨_, rfl⟩
  rw [bind_assoc hs ((binary (carry B N) γ).col a) (label d γ)]
  simp only [at_carry, bind_pure _ (label d γ)]

theorem carry_label (d : Lbl S Γ L (State B N)) (γ : C.Env Γ) (a : C.Exit N) :
    Label (M := .arr B) (fun b => atC d γ (b, a)) := by
  have hd := ((binary (carry B N) γ).col a).comp (label d γ)
  simpa only [at_carry, bind_pure _ (label d γ)] using hd

end Silmaril.SSA.RegionExchange.Proofs
