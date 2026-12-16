module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.Conc.EraseLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLab.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Tree

universe u

variable {Act : Type u} {R : Act → Type u} {Δ A B A' B' : Type u}

/-- A loop read through two maps: if the body `g`, at the context `δ`, is the body `f` along
`a` and `b`, then so are the loops. -/
theorem bind_iter_map (g : Δ × A → Tree R (B ⊕ A)) (f : A' → Tree R (B' ⊕ A')) (a : A → A')
    (b : B → B') (δ : Δ)
    (h : ∀ x, bind (g (δ, x)) (fun z => ret (Sum.map b a z)) = f (a x)) (x : A) :
    bind ((contMonad R).iter g (δ, x)) (fun y => ret (b y)) = dagger f (a x) :=
  proof_bind_iter_map g f a b δ h x

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable (T : ThrModelD16 I)

/-! ## Lemmas for the clauses -/

section Lemmas

local notation "S⁺" => Sig.withThr S (ThrModelD16.tid T) (ThrModelD16.lck T)

theorem toM_bind {X : Type} (A : S.Ty) (t : Tree (thrSig 𝔸 I.sig).R X)
    (k : X → Tree (thrSig 𝔸 I.sig).R (A.interp I.base)) :
    toM I A (Tree.bind t k) = Tree.bind t fun y => toM I A (k y) :=
  proof_toM_bind A t k

/-- After `stop` nothing runs. -/
theorem stop₀_bind {X Y : Type} (k : X → Tree (thrSig 𝔸 I.sig).R Y) :
    Tree.bind (Tree.stop₀ : Tree (thrSig 𝔸 I.sig).R X) k = Tree.stop₀ :=
  proof_stop₀_bind k

/-- The semantics of a term weakened by one variable. -/
theorem interpL_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base) :
    T.interp.interpL (u.wk (B := B)) (γ, b) = T.interp.interpL u γ :=
  proof_interpL_wk T u γ b

/-- The semantics of a term weakened by two variables. -/
theorem interpL_wk_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B C : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base)
    (c : C.interp I.base) :
    T.interp.interpL (u.wk (B := B)).wk ((γ, b), c) = T.interp.interpL u γ :=
  proof_interpL_wk_wk T u γ b c

/-- The semantics of a term weakened by one variable, under a binder. -/
theorem interpL_wk₁ {Γ : Ctx S⁺} {L : S⁺.LTy} {A B : S⁺.Ty}
    (u : LTm S⁺ (A :: Γ) L .reg) (γ : T.interp.ctx Γ) (b : B.interp I.base)
    (a : A.interp I.base) :
    T.interp.interpL (u.wk₁ (C := B)) ((γ, b), a) = T.interp.interpL u (γ, a) :=
  proof_interpL_wk₁ T u γ b a

/-- The newest variable, as a value. -/
theorem interpP_var_z {Γ : Ctx S⁺} {A : S⁺.Ty} (p : T.interp.ctx (A :: Γ)) :
    T.interp.interpP (Tm.var (S := S⁺) (Var.z (Γ := Γ) (A := A))) p = p.2 :=
  proof_interpP_var_z T p

/-- The label term that stops is the tree that stops. -/
theorem interpL_stopLbl {Γ : Ctx S⁺} {L : S⁺.LTy} (γ : T.interp.ctx Γ) (x : PUnit) :
    T.interp.interpL (ETm.stopLbl (tid := T.tid) (lck := T.lck) (Γ := Γ) (L := L)) (γ, x) =
      Tree.stop₀ :=
  proof_interpL_stopLbl T γ x

/-- A thread node, then two continuations that agree. -/
theorem toM_thrOp₀ (A : S.Ty) (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k)
    (f : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (A.interp I.base))
    (g : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (I.ty A)) (h : ∀ b, toM I A (f b) = g b) :
    toM I A (Tree.bind (Tree.thrOp₀ (S := I.sig) k v) f) =
      Tree.bind (Tree.thrOp₀ (S := I.sig) k v) g :=
  proof_toM_thrOp₀ A k v f g h

end Lemmas

/-! ## (B2) -/

variable {T}

/-- **(B2)** (bridge.md 2.2): the tree of an erased term is the semantics of its translation to
λ_lab, at the interpretation of the model in the indexed Elgot Freyd category of thread trees. -/
theorem _root_.SSA.ETm.den_toLab : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (e : ETm S T.tid T.lck Γ l P) → LabRel T Γ l P (T.interp.interpL e.toLab) (e.den T) :=
  @_root_.SSA.ETm.proof_den_toLab 𝔸 _ _ S W _ I T

/-- The semantics determines the tree. -/
theorem LabRel.unique {Γ : Ctx S} {l : S.LTy} : {P : S.CTy} →
    {f : T.interp.LSem (T.interp.ctx Γ) (T.interp.lty l) P} → {g g' : I.env Γ → ESem I l P} →
    LabRel T Γ l P f g → LabRel T Γ l P f g' → g = g' :=
  @LabRel.proof_unique 𝔸 _ _ S W _ I T Γ l

/-- (B2) for a region, from the side of the model: the tree of an erased region at an
environment is the semantics of its translation at that environment. -/
theorem _root_.SSA.ETm.den_eq_interpL {Γ : Ctx S} {l : S.LTy} (e : ETm S T.tid T.lck Γ l .reg)
    (γ : I.env Γ) :
    e.den T γ = toM I l.erase (T.interp.interpL e.toLab (T.interp.envOf Γ γ)) :=
  _root_.SSA.ETm.proof_den_eq_interpL e γ

/-- **(B3a)** (bridge.md 2.3): two erased terms whose translations are equal in the equality of
λ_lab over the signature with the thread operations have one tree.  This is the soundness of
λ_lab in every indexed Elgot Freyd category (`Interp.sound_lab`), at the one of thread trees. -/
theorem _root_.SSA.ETm.den_eq_of_toLab {Γ : Ctx S} {l : S.LTy} {P : S.CTy}
    {e e' : ETm S T.tid T.lck Γ l P} (h : LEqv e.toLab e'.toLab) : e.den T = e'.den T := by
  have h₁ := ETm.den_toLab (T := T) e
  rw [T.interp.sound_lab h] at h₁
  exact LabRel.unique h₁ (ETm.den_toLab e')

end Ref

end SSA
