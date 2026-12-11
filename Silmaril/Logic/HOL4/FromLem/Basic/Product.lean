module

public import Silmaril.Logic.HOL4.FromLem.Basic.Defs
public import Silmaril.Logic.HOL4.Declaration.Thms

@[expose] public section

/-! # The three imported operations of HOL4's pair theory -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Product

variable {O : TypeOps} (L : Library O) {n : Nat}

def prod (A B : Ty O n) : Ty O n := .arg (.arg (.op _ 2 L.prod (by decide)) A) B

def mkScheme : Scheme O :=
  ⟨2, .arr (.var 0) (.arr (.var 1) (prod L (.var 0) (.var 1))),
    by change ∀ i : Fin 2, i ∈ [0, 1, 0, 1]; decide⟩

def projScheme (i : Fin 2) : Scheme O :=
  ⟨2, .arr (prod L (.var 0) (.var 1)) (.var i),
    by change ∀ j : Fin 2, j ∈ [0, 1, i]; revert i; decide⟩

def comma : FreshName (Signature.empty O) := ⟨⟨"pair", ","⟩, by decide, rfl⟩
def fstName : FreshName (comma.declare (mkScheme L)) := ⟨⟨"pair", "FST"⟩, by decide, rfl⟩
def sndName : FreshName ((fstName L).declare (projScheme L 0)) := ⟨⟨"pair", "SND"⟩, by decide, rfl⟩

/-- Minimal import signature. Use Term.map and Model.reduct along an inclusion. -/
def sig := (sndName L).declare (projScheme L 1)

variable (A B : Ty O n) {Γ : List (Ty O n)}

def mkT : Term (sig L) Γ (.arr A (.arr B (prod L A B))) :=
  .const ⟨(comma (O := O)).key, mkScheme L, fun i => if i.val = 0 then A else B⟩ rfl

def fstT : Term (sig L) Γ (.arr (prod L A B) A) :=
  .const ⟨(fstName L).key, projScheme L 0, fun i => if i.val = 0 then A else B⟩ rfl

def sndT : Term (sig L) Γ (.arr (prod L A B) B) :=
  .const ⟨(sndName L).key, projScheme L 1, fun i => if i.val = 0 then A else B⟩ rfl

/-- Explicit implementation at arbitrary comparators. The source does
not select a HOL target_rep for pairEqualBy. -/
def byT : Term (sig L) Γ (.arr (cmpTy A) (.arr (cmpTy B) (cmpTy (prod L A B)))) :=
  hol4%[fun f g p q =>
    f ([fstT L A B] p) ([fstT L A B] q) ∧ g ([sndT L A B] p) ([sndT L A B] q)]

section Ground

private theorem const_heq {S : Signature O} {Γ : List (Ty O 0)} {c e : Instance O 0}
    {hc : c.visible S} {he : e.visible S} (k : c.key = e.key) (t : c.type = e.type) :
    HEq (Term.const (Γ := Γ) c hc) (Term.const (Γ := Γ) e he) := by
  cases Instance.eq_of_key_type hc he k t; rfl

/-- The imported constructor at a computed substitution is exactly the
quoted constructor at its two arguments. -/
theorem mkT_args {Γ : List (Ty O 0)} (σ : Fin 2 → Ty O 0) :
    mkT (Γ := Γ) L (σ 0) (σ 1) = .const ⟨(comma (O := O)).key, mkScheme L, σ⟩ rfl :=
  eq_of_heq (const_heq rfl rfl)

/-- FST, SND and PAIR at the specified pair of types. -/
def equations (A B : Ty O 0) : Sentence (sig L) :=
  hol4%[(∀ x y, [fstT L A B] ([mkT L A B] x y) = x) ∧
    (∀ x y, [sndT L A B] ([mkT L A B] x y) = y) ∧
    (∀ p, [mkT L A B] ([fstT L A B] p) ([sndT L A B] p) = p)]

variable {L} (N : Model (sig L)) (A B : Ty O 0)

/-- Semantic content of FST, SND and PAIR at an instance. Importing
the three declared names alone does not impose these identities. -/
structure Laws : Prop where
  left : ∀ x y, (fstT L A B).closed N ((mkT L A B).closed N x y) = x
  right : ∀ x y, (sndT L A B).closed N ((mkT L A B).closed N x y) = y
  eta : ∀ p, (mkT L A B).closed N ((fstT L A B).closed N p) ((sndT L A B).closed N p) = p

/-- The equations give coordinates even in a nonstandard product carrier. -/
noncomputable def Laws.coordinates (h : Laws N A B) :
    Value N.families (prod L A B) ≃ Value N.families A × Value N.families B where
  toFun p := ((fstT L A B).closed N p, (sndT L A B).closed N p)
  invFun p := (mkT L A B).closed N p.1 p.2
  left_inv := h.eta
  right_inv p := Prod.ext (h.left p.1 p.2) (h.right p.1 p.2)

variable {T : Lem.Core.TypeModel} {H : Families O} (std : Standard L H)

include std in
theorem carrier : Value H (prod L A B) = (Value H A × Value H B) :=
  let σ : Fin 2 → _ := fun i => if i.val = 0 then A else B
  (value_ty std σ (.prod (.param 0) (.param 1))).trans
    (congrArg₂ Prod (value_ty std σ (.param 0)).symm (value_ty std σ (.param 1)).symm)

/-- All ground instances simultaneously, with the ordinary Lean pair
and projections transported to the indicated product carrier. -/
def model : Model (sig L) :=
  let m := comma.assign (mkScheme L) (Model.empty H)
    (fun (σ : Fin 2 → _) x y => cast (carrier (σ 0) (σ 1) std).symm (x, y))
  let f := (fstName L).assign (projScheme L 0) m
    (fun (σ : Fin 2 → _) p => (cast (carrier (σ 0) (σ 1) std) p).1)
  (sndName L).assign (projScheme L 1) f
    (fun (σ : Fin 2 → _) p => (cast (carrier (σ 0) (σ 1) std) p).2)

end Ground
end Silmaril.Logic.HOL4.FromLem.Basic.Product
