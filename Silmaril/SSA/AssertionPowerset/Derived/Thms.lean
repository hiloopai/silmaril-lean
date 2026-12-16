module

public import Silmaril.SSA.AssertionPowerset.Lifting.Thms
import Silmaril.Proofs.SSA.AssertionPowerset.Derived.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open _root_.SSA SSA.SepAlg
universe u
variable {H X Y Z : Type u} [SepAlg H]

theorem star_comm (U V : Set H) : star U V = star V U :=
  Proofs.star_comm U V

theorem star_emp (U : Set H) : star U {emp} = U :=
  Proofs.star_emp U

theorem star_union {I : Type*} (U : I → Set H) (F : Set H) :
    star (⋃ i, U i) F = ⋃ i, star (U i) F :=
  Proofs.star_union U F

/-- (§4.8) Both orders are typed with the common continuation and a spare frame. -/
theorem commute_equal {U V F : Set H} {c : Beh H X} {d : Beh H Y}
    {P : Post H X} {Q : Post H Y} {R : Post H Z} {k : X → Y → Beh H Z}
    (tc : Triple U c P) (td : Triple V d Q) (comm : Commutes (star U V) c d)
    (tk : ∀ x y, Triple (star (star (P x) (Q y)) F) (k x y) R) :
    Equal (star (star U V) F) (seq c fun x => seq d (k x)) (seq d fun y => seq c fun x => k x y) R :=
  Proofs.commute_equal tc td comm tk

variable {S : Sig} {C : Spec H S} {G : C.Schemas} {Γ : Ctx S}
    {L M : S.LTy} {A B : S.Ty} {P : S.CTy} {ext : Bool}

theorem sub_meet (U V W : C.Refine Γ (.lab L)) :
    C.Sub W (U ⊔ V) ↔ C.Sub W U ∧ C.Sub W V :=
  Proofs.sub_meet U V W

theorem branch_left (t : Reg S (A :: Γ) L) (s : Reg S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) (w : Tm S .pure Γ A)
    {U : C.Refine Γ .reg} {Q : C.Refine Γ (.lab L)}
    (test : ∀ γ a, a ∈ U γ .unit → C.interp.interpP v γ = .inl (C.interp.interpP w γ))
    (d : C.Typed (.case v t s) U Q) : C.Proves G ext (.case v t s) (t.subst₁ w) U Q :=
  Proofs.branch_left t s v w test d

theorem dead_block (t s : Lbl S Γ L M) (r : LTm S Γ (.prod L M) P)
    {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)}
    (h : C.Typed r U (fun γ => Sum.elim (Q γ) (fun _ => ∅))) :
    C.Proves G ext (.slet (.pair .stoup t) r) (.slet (.pair .stoup s) r) U Q :=
  Proofs.dead_block t s r h

theorem label_ext (t s : Lbl S Γ L (.arr A)) {U : C.Refine Γ (.lab (.arr A))}
    {Q : C.Refine Γ (.lab L)}
    (e : C.Proves G ext (.app t.wk (.var .z)) (.app s.wk (.var .z))
      (fun p _ => U p.1 p.2) (fun p => Q p.1)) : C.Proves G ext t s U Q :=
  Proofs.label_ext t s e

end Silmaril.SSA.AssertionPowerset
