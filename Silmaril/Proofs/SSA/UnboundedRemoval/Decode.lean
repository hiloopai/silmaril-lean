module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Cell

/-! # Recover the literal response from one temporary cell -/

public section
noncomputable section

namespace SSA.UnboundedRemoval.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {ε : Fx}

variable {x : Tm sig .pure Γ (.base .loc)}

local notation "I" => model 𝔸
local notation "B" => sig.etrg SEOp.ch
variable {r : CTm (thr 𝔸) (sig.etrg SEOp.ch :: Γ) k .reg}

abbrev encode : Tm sig .pure (B :: Γ) (.base .val) :=
  .case (.var .z) (numT 0) (numT 1)

/-- The unused cell contents also have a decoding, so the thread
formula needs to promise only an arbitrary value at the given key. -/
def decode : Val 𝔸 → PUnit ⊕ PUnit
  | .num 1 => .inr .unit
  | _ => .inl .unit

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem decode_perm (π : Nom.FinPerm 𝔸) (w : Val 𝔸) :
    decode (π • w) = decode w := by
  cases w <;> rfl

private theorem decode_encode (γ : (I).env (B :: Γ)) :
    decode ((I).val encode γ) = γ.2 := by
  rcases γ with ⟨γ, b | b⟩ <;> cases b <;>
    simp only [encode, Model.val, Model.var, numT] <;> rfl

def contents (x : Tm sig .pure Γ (.base .loc)) : Assn I (B :: Γ) where
  sat γ := {h | ∃ w, h = Heap.single ((I).val x γ.1) w ∧ decode w = γ.2}
  smul_mem := by
    rintro π ⟨γ, b⟩ h ⟨w, rfl, hw⟩
    refine ⟨π • w, ?_, ?_⟩
    · change π • Heap.single ((I).val x γ) w = Heap.single ((I).val x (π • γ)) (π • w)
      rw [(I).val_smul, Heap.smul_single]
      rfl
    · rw [decode_perm, hw]
      cases b <;> rfl

private theorem functional (γ : (I).env Γ) : ((contents x).fam γ).Functional := by
  rintro _ _ _ _ _ a b j k ⟨u, rfl, hu⟩ ⟨w, rfl, hw⟩
  have e := (Heap.join_val (SepAlg.join_comm j) (single_val_self _ u)).symm.trans
    (Heap.join_val (SepAlg.join_comm k) (single_val_self _ w))
  exact hu.symm.trans ((congrArg decode (Option.some.inj e)).trans hw)

def receive (x : Tm sig .pure Γ (.base .loc)) (r : CTm T (B :: Γ) k .reg) : CTm T Γ k .reg :=
  .observe B (contents x) (clear x.wk r)

private theorem receive_at (e : Tm sig .pure Γ B) (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (receive x r) ((liftA T ((contents x).subst e)).star F) Fx.none) := by
  have a := clear_type (x := x.wk) h
  rw [← cell_wk] at a
  have sub : ((liftA T ((contents x).subst e)).star F).Entails ((liftA T (ptAny x)).star F) :=
    fun _ _ ⟨p, q, ⟨⟨w, hw, _⟩, ht, ho⟩, hq, j⟩ => ⟨p, q, ⟨⟨w, hw⟩, ht, ho⟩, hq, j⟩
  have o := CDer.observe (Sg := specs 𝔸) (𝓔 := eff 𝔸) (L := L) (F := F) (ε := Fx.none)
    .part e (functional (x := x)) (.conseq .part a fun γ _ hp => sub γ.1 hp.1)
  exact .subEffectReg .part o (Fx.le_none _)

theorem receive_type (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part L (receive x r) ((liftA T (ptAny x)).star F) Fx.none) := by
  refine .conseq .part (.or .part (receive_at (.inl .unit) h) (receive_at (.inr .unit) h)) ?_
  rintro γ _ ⟨p, q, ⟨⟨w, hw⟩, ht, ho⟩, hq, j⟩
  cases e : decode w with
  | inl a => exact .inl ⟨p, q, ⟨⟨w, hw, by simpa only [Model.val] using e⟩, ht, ho⟩, hq, j⟩
  | inr a => exact .inr ⟨p, q, ⟨⟨w, hw, by simpa only [Model.val] using e⟩, ht, ho⟩, hq, j⟩

private theorem contents_wk :
    (contents (𝔸 := 𝔸) x).ren (Ren.wk (A := B)).lift = contents x.wk := by
  apply Assn.ext
  rintro ⟨γ, a⟩
  change (contents x).sat ((I).renEnv Ren.wk.lift (γ, a)) = _
  rw [Model.renEnv_lift]
  change {h | ∃ w, h = Heap.single ((I).val x ((I).renEnv Ren.wk γ)) w ∧ decode w = a} =
    {h | ∃ w, h = Heap.single ((I).val (x.ren Ren.wk) γ) w ∧ decode w = a}
  rw [Model.val_ren]

/-- After storing the branch, the functional observation can be
replaced by the actual bound response using the original observe law. -/
theorem deliver (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L.wk (receive x r).wk (clear x.wk r)
      ((liftA T (pt x.wk encode)).star F.wk)) := by
  have a := (receive_type (x := x) h).wk_reg closed B
  change D (.reg .part L.wk (receive x r).wk ((liftA T (ptAny x).wk).star F.wk) Fx.none) at a
  rw [cell_wk] at a
  have d := clear_type (x := x.wk) h
  have sub : ((liftA T (pt x.wk encode)).star F.wk).Entails
      ((liftA T ((contents x.wk).subst (.var .z))).star .top) := by
    rintro γ _ ⟨p, q, ⟨hp, ht, ho⟩, _, hj⟩
    refine ⟨p, q, ⟨⟨_, hp, ?_⟩, ht, ho⟩, trivial, hj⟩
    simpa only [Std.val_var_z] using decode_encode γ
  have law := CLaw.observe (𝓔 := eff 𝔸) (Ax := ax 𝔸) (Ty := D) (b := true)
    (L := L.wk) (.var .z) ((clear x.wk r).ren Ren.wk.lift) functional sub
  rw [eta, ← contents_wk] at law
  exact CDer.law' law (.conseq .part a forget_value) (.conseq .part d forget_value)

end SSA.UnboundedRemoval.Proofs
