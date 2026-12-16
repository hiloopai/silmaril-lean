module

public import Silmaril.SSA.LexicalReflection.Packing.Defs
import Silmaril.Proofs.SSA.LexicalReflection.Packing

/-! Eliminate mutual recursion and pack exits using only the original lexical equations. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L N : Ctx S} {A B : S.Ty}

theorem single_ext (f g : LSubst S Γ [A] L) (h : f .z = g .z) : f = g :=
  Proofs.single_ext f g h

theorem dispatch_paper (K : Ctx S) (f : LSubst S Γ K L)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), IsPaper (f x)) : IsPaper (dispatch K f) :=
  Proofs.dispatch_paper K f h

theorem wk_cancel (r : Rgn S (A :: Γ) L) (v : Tm S .pure Γ B) :
    (r.ren Ren.wk.lift).subst ((Subst.id Γ).cons v).lift = r :=
  Proofs.wk_cancel r v

theorem case_left (a : Tm S .pure Γ A) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L)
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (.case (.inl a) r s) (r.subst₁ a) :=
  Proofs.case_left a r s hr hs

theorem case_right (b : Tm S .pure Γ B) (r : Rgn S (A :: Γ) L) (s : Rgn S (B :: Γ) L)
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (.case (.inr b) r s) (s.subst₁ b) :=
  Proofs.case_right b r s hr hs

/-- Dispatching an injected tag recovers the corresponding block. -/
theorem dispatch_tag (x : Var K A) (f : LSubst S Γ K L)
    (hf : ∀ ⦃B : S.Ty⦄ (y : Var K B), IsPaper (f y)) (v : Tm S .pure Γ A) :
    RegionEq ((dispatch K f).subst₁ (exitTag x v)) ((f x).subst₁ v) :=
  Proofs.dispatch_tag x f hf v

theorem dispatch_ren (K : Ctx S) (f : LSubst S Γ K L) (ρ : Ren Γ Δ) :
    (dispatch K f).ren ρ.lift = dispatch K (fun _ x => (f x).ren ρ.lift) :=
  Proofs.dispatch_ren K f ρ

theorem unpack_component (K : Ctx S) (f : LSubst S Γ K L)
    (hf : ∀ ⦃B : S.Ty⦄ (y : Var K B), IsPaper (f y)) (x : Var K A) :
    RegionEq (((dispatch K f).ren Ren.wk.lift).subst₁ (exitTag x (.var .z))) (f x) :=
  Proofs.unpack_component K f hf x

/-- CFG dinaturality exchanges an arbitrary mutual group with one
tagged label. The inverse components reduce by ordinary case β. -/
theorem packWhere_eq (K : Ctx S) (r : Rgn S Γ (K ++ L)) (W : Blocks S Γ L K)
    (h : IsPaper (.wh K r W)) : RegionEq (packWhere K r W) (.wh K r W) :=
  Proofs.packWhere_eq K r W h

/-- Each source group can independently use a single label. -/
theorem unary_eq (r : Rgn S Γ L) (h : IsPaper r) : RegionEq (unary r) r :=
  Proofs.unary_eq r h

theorem unary_lsubst {r : Rgn S Γ K} (h : Unary r) {f : LSubst S Γ K L}
    (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), Unary (f x)) : Unary (r.lsubst f) :=
  Proofs.unary_lsubst h hf

theorem unary_shape (r : Rgn S Γ L) : Unary (unary r) :=
  Proofs.unary_shape r

/-- A left inverse to packing exits, in the unextended theory. -/
theorem unpack_pack (r : Rgn S Γ L) (hr : IsPaper r) :
    RegionEq ((r.lsubst (pack L .z)).lsubst (single (dispatch L (LSubst.ofRen (Ren.id L))))) r :=
  Proofs.unpack_pack r hr

theorem pack_reflects (r s : Rgn S Γ L) (hr : IsPaper r) (hs : IsPaper s)
    (h : RegionEq (r.lsubst (pack L (.z : Var [Tag L] _))) (s.lsubst (pack L .z))) :
    RegionEq r s :=
  Proofs.pack_reflects r s hr hs h

/-- At a fixed input context, single-exit programs with unary recursion
suffice for the whole converse. Neither the signature nor the input changes. -/
theorem unary_reflection_iff (Γ : Ctx S) :
    (∀ L (r s : Rgn S Γ L), IsPaper r → IsPaper s → Rgn.Eqv r s → RegionEq r s) ↔
    (∀ A (r s : Rgn S Γ [A]), Unary r → Unary s → IsPaper r → IsPaper s →
      Rgn.Eqv r s → RegionEq r s) :=
  Proofs.unary_reflection_iff Γ

end SSA.LexicalReflection
