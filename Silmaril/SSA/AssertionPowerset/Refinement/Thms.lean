module

public import Silmaril.SSA.AssertionPowerset.Refinement.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Refinement.Typing

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open SSA.SepAlg

universe u
variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} {C : Spec H S}
    {Γ Δ : SSA.Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {t : SSA.LTm S Γ L P} {U : Set H}
    {Q : Post H (C.Exit L)} {b : Bool}

theorem star_assoc (U F G : Set H) : star (star U F) G = star U (star F G) :=
  Proofs.star_assoc U F G

theorem star_mono_left {U U' : Set H} (p : U ⊆ U') (F : Set H) : star U F ⊆ star U' F :=
  Proofs.star_mono_left p F

theorem eval_case (v : SSA.Tm S .pure Γ (.sum A B)) (t : SSA.Reg S (A :: Γ) L)
    (s : SSA.Reg S (B :: Γ) L) :
    C.eval (.case v t s) γ .unit =
      Sum.elim (fun a => C.eval t (γ, a) .unit) (fun a => C.eval s (γ, a) .unit)
        (C.interp.interpP v γ) :=
  Proofs.eval_case v t s

theorem eval_slet (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P) :
    C.eval (.slet s t) γ x =
      (seq (C.run t γ x) (C.run s γ), Req.bind (C.need t γ x) (C.need s γ)) :=
  Proofs.eval_slet s t

theorem eval_fix (s : SSA.Lbl S Γ L M) (t : SSA.Lbl S Γ (.prod M N) N) (a : C.Exit N) :
    C.eval (.fix s t) γ a =
      (seq (dagger (C.run t γ) a) (C.run s γ), Req.bind (Req.loop (C.need t γ) a) (C.need s γ)) :=
  Proofs.eval_fix s t a

theorem eval_eq {s : SSA.LTm S Γ L P} (h : SSA.LEqv t s) : C.eval t = C.eval s :=
  Proofs.eval_eq h

theorem eval_ren (ρ : SSA.Ren Γ Δ) (t : SSA.LTm S Γ L P) (δ : C.Env Δ) (x : C.Arg P) :
    C.eval (t.ren ρ) δ x = C.eval t (C.interp.ren ρ δ) x :=
  Proofs.eval_ren ρ t δ x

theorem eval_subst (σ : SSA.Subst Γ Δ) (t : SSA.LTm S Γ L P) (δ : C.Env Δ) (x : C.Arg P) :
    C.eval (t.subst σ) δ x = C.eval t (C.interp.subst σ δ) x :=
  Proofs.eval_subst σ t δ x

theorem eval_ssubst (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P) :
    C.eval (t.ssubst s) γ x =
      (seq (C.run t γ x) (C.run s γ), Req.bind (C.need t γ x) (C.need s γ)) :=
  Proofs.eval_ssubst s t

/-- (S5) Push a frame through a derivation without structural framing. -/
theorem frame_free (d : C.Der false t γ x U Q) (F : Set H) :
    C.Der false t γ x (star U F) (fun y => star (Q y) F) :=
  Proofs.frame_free d F

theorem remove_frame (d : C.Der b t γ x U Q) : C.Der false t γ x U Q :=
  Proofs.remove_frame d

/-- (S6) The largest derivable precondition, computed without an implementation oracle. -/
theorem der_need (d : C.Der b t γ x U Q) : U ⊆ C.need t γ x Q :=
  Proofs.der_need d

theorem need_der (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.Der b t γ x (C.need t γ x Q) Q :=
  Proofs.need_der t γ x Q

theorem der_iff : C.Der b t γ x U Q ↔ U ⊆ C.need t γ x Q :=
  Proofs.der_iff

theorem op_inversion (f : S.EOp) (v : SSA.Tm S .pure Γ (S.esrc f))
    (r : SSA.Reg S (S.etrg f :: Γ) L) :
    C.Der b (.op f v r) γ .unit U Q ↔
      ∀ h ∈ U, ∃ (e : (C.contract f (C.interp.interpP v γ)).Ghost) (a : H),
        h ∈ star ((C.contract f _).pre e) {a} ∧
        ∀ y, C.Der false r (γ, y) .unit (star ((C.contract f _).post e y) {a}) Q :=
  Proofs.op_inversion f v r

theorem der_region (d : C.Der b t γ x U Q) {ops : Set S.EOp} (hu : uses t ⊆ ops) :
    Region (C.actions ops) U (C.run t γ x) Q :=
  Proofs.der_region d hu

theorem action_valid (v : C.Valid) (ops : Set S.EOp) :
    ∀ a ∈ C.actions ops, Triple a.pre a.run a.post :=
  Proofs.action_valid v ops

theorem der_sound (v : C.Valid) (d : C.Der b t γ x U Q) : Triple U (C.run t γ x) Q :=
  Proofs.der_sound v d

/-- (T1) Validity of the instruction contracts suffices. -/
theorem typed_sound (v : C.Valid) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Correct t W R :=
  Proofs.typed_sound v d

/-- (M8) Independence for the original syntax, including arbitrary nested fix. -/
theorem typed_commute (v : C.Valid) {B : S.CTy} {s : SSA.LTm S Δ M B}
    {δ : C.Env Δ} {y : C.Arg B} {V : Set H} {R : Post H (C.Exit M)}
    (dt : C.Der b t γ x U Q) (ds : C.Der b s δ y V R)
    (comm : ∀ a ∈ C.actions (uses t), ∀ d ∈ C.actions (uses s),
      Commutes (star a.pre d.pre) a.run d.run) :
    Commutes (star U V) (C.run t γ x) (C.run s δ y) :=
  Proofs.typed_commute v dt ds comm

/-- (S7–8) Every intermediate term of an erased equation admits precisely the same refinements. -/
theorem typed_eq {s : SSA.LTm S Γ L P} (h : SSA.LEqv t s)
    (W : C.Refine Γ P) (R : C.Refine Γ (.lab L)) : C.Typed t W R ↔ C.Typed s W R :=
  Proofs.typed_eq h W R

theorem typed_ren (ρ : SSA.Ren Γ Δ) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Typed (t.ren ρ) (W ∘ C.interp.ren ρ) (R ∘ C.interp.ren ρ) :=
  Proofs.typed_ren ρ d

theorem typed_subst (σ : SSA.Subst Γ Δ) {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}
    (d : C.Typed t W R) : C.Typed (t.subst σ) (W ∘ C.interp.subst σ) (R ∘ C.interp.subst σ) :=
  Proofs.typed_subst σ d

/-- (S4, S7) Stoup substitution and expansion with one intermediate refinement. -/
theorem typed_ssubst_iff (s : SSA.Lbl S Γ L M) (t : SSA.LTm S Γ M P)
    (W : C.Refine Γ P) (R : C.Refine Γ (.lab L)) :
    C.Typed (t.ssubst s) W R ↔ ∃ K, C.Typed t W K ∧ C.Typed s K R :=
  Proofs.typed_ssubst_iff s t W R

end Silmaril.SSA.AssertionPowerset.Spec
