module

public import Silmaril.Logic.Hoare.Fragment.Category

/-! # Sequencing and Hoare rules on classes of fragments -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed Algebra

variable {P : Program} [Algebra P] [Lawful P]

/-- Quotienting changes only the code. In particular, the final output
of a composite need not be a possible entry. -/
instance : Algebra (quotientProgram P) where
  out := out (P := P)
  skip i := ofCode (skip (P := P) i)
  seq := comp

/-- The algebra laws on classes hold by equality. -/
instance : Lawful (quotientProgram P) where
  equiv := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  skip_seq a := Quotient.inductionOn a fun a => Quotient.sound (Lawful.skip_seq a)
  seq_skip a := Quotient.inductionOn a fun a => Quotient.sound (Lawful.seq_skip a)
  assoc a b c := Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (Lawful.assoc a b c)
  seq_congr := congrArg₂ comp

variable {L : HoareLogic P} [Respects L]

instance : Respects (quotientLogic L) where
  partial_iff e := by cases e; rfl
  must_iff e := by cases e; rfl

instance [IdentityRules L] : IdentityRules (quotientLogic L) where
  idPost := IdentityRules.idPost (L := L)
  partial_skip := IdentityRules.partial_skip (L := L)
  must_skip := IdentityRules.must_skip (L := L)

/-- The compatibility condition concerns the assertions, so it is
identical for classes and raw code. -/
instance [Rules L] : Rules (quotientLogic L) where
  Compatible := Rules.Compatible (L := L)
  partial_seq {_ _ _ _ _ _ _ _ a b} :=
    Quotient.inductionOn₂ a b fun _ _ => Rules.partial_seq (L := L)
  must_seq {_ _ _ _ _ _ _ _ a b} :=
    Quotient.inductionOn₂ a b fun _ _ => Rules.must_seq (L := L)

instance [PostMono L] : PostMono (quotientLogic L) where
  mono {_ _ _ a _ _} := Quotient.inductionOn a fun _ => PostMono.mono (logic := L)

variable {i : P.Input} {o : P.Output} {a b : P.Code i o}

variable (L) in
@[simp] theorem must_ofCode (p : L.Pre i) (c : P.Code i o) :
    (quotientLogic L).must p (ofCode c) ↔ L.must p c := Iff.rfl

/-- A preorder yields mutual entailment for equivalent programs. -/
theorem Respects.wlp_equiv [WLP L] (e : Lawful.equiv.r a b) (q : L.Post i o) :
    wlp L a q ≤ wlp L b q ∧ wlp L b q ≤ wlp L a q :=
  wlp_unique (fun _ => (Respects.partial_iff e).symm.trans partial_iff_le_wlp)

theorem Respects.wp_equiv [WP L] (e : Lawful.equiv.r a b) (q : L.Post i o) :
    wp L a q ≤ wp L b q ∧ wp L b q ≤ wp L a q :=
  wp_unique (fun _ => (Respects.total_iff e).symm.trans total_iff_le_wp)

/-! Antisymmetry makes these entailments equalities. The transformers
can then be evaluated on classes without choosing representatives. -/

variable [anti : ∀ i, Std.Antisymm (α := L.Pre i) (· ≤ ·)]

instance [WLP L] : WLP (quotientLogic L) where
  wlp c q := Quotient.liftOn c (fun a => wlp L a q) fun _ _ e =>
    (Respects.wlp_equiv e q).elim ((anti _).antisymm _ _)
  spec p c q := Quotient.inductionOn c fun a => WLP.spec (logic := L) p a q

instance [WP L] : WP (quotientLogic L) where
  wp c q := Quotient.liftOn c (fun a => wp L a q) fun _ _ e =>
    (Respects.wp_equiv e q).elim ((anti _).antisymm _ _)
  spec p c q := Quotient.inductionOn c fun a => WP.spec (logic := L) p a q

variable (L)

@[simp] theorem wlp_ofCode [WLP L] (c : P.Code i o) (q : L.Post i o) :
    wlp (quotientLogic L) (ofCode c) q = wlp L c q := rfl

@[simp] theorem wp_ofCode [WP L] (c : P.Code i o) (q : L.Post i o) :
    wp (quotientLogic L) (ofCode c) q = wp L c q := rfl

end Silmaril.Logic.Hoare.Fragment
