module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace EEC

/-- The erasure `|L|` of notes §4.3 is the type `|L|` of proofs.md §8.4. -/
theorem ofLTy_car {B : Type} : (L : SSA.LTy B) → (ofLTy L).car = ofTy L.erase :=
  proof_ofLTy_car

end EEC

open EEC (ofTy ofCtx ofLTy ofCTy)

@[simp] theorem Var.emb_z {Γ : Ctx S} {A : S.Ty} :
    (Var.z : Var (A :: Γ) A).emb = EEC.Var.z := rfl

@[simp] theorem Var.emb_s {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) :
    (Var.s (B := B) x).emb = EEC.Var.s x.emb := rfl

namespace Tm

section toVal

variable {Γ : Ctx S} {A B C : S.Ty}

@[simp] theorem toVal_var (x : Var Γ A) : (Tm.var x : Tm S .pure Γ A).toVal = .var x.emb := rfl

@[simp] theorem toVal_pop (p : S.POp) (v : Tm S .pure Γ (S.psrc p)) :
    (Tm.pop p v).toVal = .pop p v.toVal := rfl

@[simp] theorem toVal_let (v : Tm S .pure Γ A) (w : Tm S .pure (A :: Γ) B) :
    (Tm.let_ v w).toVal = .let_ v.toVal w.toVal := rfl

@[simp] theorem toVal_unit : (Tm.unit : Tm S .pure Γ .unit).toVal = .unit := rfl

@[simp] theorem toVal_pair (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (Tm.pair v w).toVal = .pair v.toVal w.toVal := rfl

@[simp] theorem toVal_letpair (v : Tm S .pure Γ (.prod A B)) (w : Tm S .pure (B :: A :: Γ) C) :
    (Tm.letpair v w).toVal = .letpair v.toVal w.toVal := rfl

@[simp] theorem toVal_inl (v : Tm S .pure Γ A) :
    (Tm.inl (B := B) v).toVal = .inl v.toVal := rfl

@[simp] theorem toVal_inr (v : Tm S .pure Γ B) :
    (Tm.inr (A := A) v).toVal = .inr v.toVal := rfl

@[simp] theorem toVal_case (v : Tm S .pure Γ (.sum A B)) (w₁ : Tm S .pure (A :: Γ) C)
    (w₂ : Tm S .pure (B :: Γ) C) : (Tm.case v w₁ w₂).toVal = .case v.toVal w₁.toVal w₂.toVal := rfl

@[simp] theorem toVal_abort (v : Tm S .pure Γ .zero) :
    (Tm.abort (A := A) v).toVal = .abort v.toVal := rfl

end toVal

section E

variable {ε : Eff} {Γ : Ctx S} {A B C : S.Ty}

@[simp] theorem E_var (x : Var Γ A) : (Tm.var x : Tm S ε Γ A).E = .ret (.var x.emb) := rfl

@[simp] theorem E_pop (p : S.POp) (a : Tm S ε Γ (S.psrc p)) :
    (Tm.pop p a).E = .letF a.E (.ret (.pop p (.var .z))) := rfl

@[simp] theorem E_eop (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) :
    (Tm.eop f a).E = .letF a.E (.opd f (.var .z)) := rfl

@[simp] theorem E_let (a : Tm S ε Γ A) (b : Tm S ε (A :: Γ) B) :
    (Tm.let_ a b).E = .letF a.E b.E := rfl

@[simp] theorem E_unit : (Tm.unit : Tm S ε Γ .unit).E = .ret .unit := rfl

@[simp] theorem E_pair (a : Tm S ε Γ A) (b : Tm S ε Γ B) :
    (Tm.pair a b).E = .letF a.E (.letF b.E.wk (.ret (.pair (.var (.s .z)) (.var .z)))) := rfl

@[simp] theorem E_letpair (a : Tm S ε Γ (.prod A B)) (c : Tm S ε (B :: A :: Γ) C) :
    (Tm.letpair a c).E = .letF a.E (.letpair (.var .z) (c.E.ren EEC.Ren.wk.lift.lift)) := rfl

@[simp] theorem E_inl (a : Tm S ε Γ A) :
    (Tm.inl (B := B) a).E = .letF a.E (.ret (.inl (.var .z))) := rfl

@[simp] theorem E_inr (a : Tm S ε Γ B) :
    (Tm.inr (A := A) a).E = .letF a.E (.ret (.inr (.var .z))) := rfl

@[simp] theorem E_case (a : Tm S ε Γ (.sum A B)) (b : Tm S ε (A :: Γ) C)
    (c : Tm S ε (B :: Γ) C) :
    (Tm.case a b c).E = .letF a.E (.case (.var .z) b.E.wk₁ c.E.wk₁) := rfl

@[simp] theorem E_abort (a : Tm S ε Γ .zero) :
    (Tm.abort (A := A) a).E = .letF a.E (.abort (.var .z)) := rfl

@[simp] theorem E_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    (Tm.iter a b).E =
      .iter (S₁ := .ret (ofTy A)) (S₂ := .ret (ofTy B)) a.E (iterBody b.E) := rfl

end E

end Tm

namespace LTm

section toCmp

variable {Γ : Ctx S} {L L' M M₁ M₂ : S.LTy} {P : S.CTy} {A B : S.Ty}

@[simp] theorem toCmp_stoup : (LTm.stoup : LTm S Γ L (.lab L)).toCmp = .stoup := rfl

@[simp] theorem toCmp_fst (t : LTm S Γ L (.lab (.prod M₁ M₂))) :
    (LTm.fst t).toCmp = .fst t.toCmp := rfl

@[simp] theorem toCmp_snd (t : LTm S Γ L (.lab (.prod M₁ M₂))) :
    (LTm.snd t).toCmp = .snd t.toCmp := rfl

@[simp] theorem toCmp_pair (t : LTm S Γ L (.lab M₁)) (s : LTm S Γ L (.lab M₂)) :
    (LTm.pair t s).toCmp = .pair t.toCmp s.toCmp := rfl

@[simp] theorem toCmp_top : (LTm.top : LTm S Γ L (.lab .top)).toCmp = .top := rfl

@[simp] theorem toCmp_lam (r : LTm S (A :: Γ) L .reg) : (LTm.lam r).toCmp = .lam r.toCmp := rfl

@[simp] theorem toCmp_fix (s : LTm S Γ L (.lab L')) (t : LTm S Γ (.prod L' M) (.lab M)) :
    (LTm.fix s t).toCmp = .fix (L := ofLTy L') (M := ofLTy M) s.toCmp t.toCmp := rfl

@[simp] theorem toCmp_app (t : LTm S Γ L (.lab (.arr A))) (v : Tm S .pure Γ A) :
    (LTm.app t v).toCmp = .app t.toCmp v.toVal := rfl

@[simp] theorem toCmp_let (v : Tm S .pure Γ A) (r : LTm S (A :: Γ) L .reg) :
    (LTm.let_ v r).toCmp = .let_ v.toVal r.toCmp := rfl

@[simp] theorem toCmp_op (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : LTm S (S.etrg f :: Γ) L .reg) :
    (LTm.op f v r).toCmp = .opl f v.toVal (.lam r.toCmp) := rfl

@[simp] theorem toCmp_letpair (v : Tm S .pure Γ (.prod A B)) (r : LTm S (B :: A :: Γ) L .reg) :
    (LTm.letpair v r).toCmp = .letpair v.toVal r.toCmp := rfl

@[simp] theorem toCmp_case (v : Tm S .pure Γ (.sum A B)) (r₁ : LTm S (A :: Γ) L .reg)
    (r₂ : LTm S (B :: Γ) L .reg) :
    (LTm.case v r₁ r₂).toCmp = .case v.toVal r₁.toCmp r₂.toCmp := rfl

@[simp] theorem toCmp_abort (v : Tm S .pure Γ .zero) :
    (LTm.abort (L := L) v).toCmp = .abort v.toVal := rfl

@[simp] theorem toCmp_slet (t : LTm S Γ L (.lab M)) (u : LTm S Γ M P) :
    (LTm.slet t u).toCmp = .slet t.toCmp u.toCmp := rfl

end toCmp

end LTm

end SSA
