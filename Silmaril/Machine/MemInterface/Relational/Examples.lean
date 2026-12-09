module

public import Silmaril.Machine.MemInterface.Relational.Thms

/-! # Examples of nondeterminism and request-only observations -/

noncomputable section

namespace Silmaril.Machine.MemInterface.Interface.RelHom

private abbrev bit : Interface := ⟨Unit, fun _ => Bool⟩

private def constant (v : Bool) : Hom bit bit where
  cmdMap _ := ()
  replyMap _ _ := v

/-- The same incoming reply can yield either bit. -/
example (b : Bool) :
    let R := ofHom (constant false) ⊔ ofHom (constant true)
    R.reply () () b false ∧ R.reply () () b true :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private def common : RelHom bit bit := ofHom (constant false) ⊓ ofHom (constant true)

/-- Intersecting the two graphs retains a request even though they agree on no reply. -/
example : common ≠ ⊥ := fun h => (eq_bot_iff common).mp h () () ⟨rfl, rfl⟩

example (b a : Bool) : ¬ common.reply () () b a := by
  rintro ⟨⟨_, hf⟩, ⟨_, ht⟩⟩
  exact Bool.false_ne_true (hf.trans ht.symm)

/-! ## Matching an intermediate command -/

private abbrev bounded : Interface := ⟨Nat, Fin⟩

private def forward : RelHom bit bounded where
  request _ n := n = 1 ∨ n = 2
  reply _ n _ _ := n = 1
  support h := Or.inl h

private def onward : RelHom bounded bit where
  request n _ := n = 1 ∨ n = 2
  reply n _ _ _ := n = 2
  support h := Or.inr h

example : forward.request () 1 ∧ forward.request () 2 := ⟨Or.inl rfl, Or.inr rfl⟩

example : (forward.comp onward).request () () := ⟨1, Or.inl rfl, Or.inl rfl⟩

/-- Each leg admits a zero reply, but the command indices differ. -/
example : forward.reply () 1 (0 : Fin 1) false ∧ onward.reply 2 () false (0 : Fin 2) :=
  ⟨rfl, rfl⟩

example (b a : Bool) : ¬ (forward.comp onward).reply () () b a := by
  rintro ⟨n, _, h₁, h₂⟩
  exact (by decide : (1 : Nat) ≠ 2) (h₁.symm.trans h₂)

/-! ## Empty families and fibers -/

private def toEmpty : Hom bit bounded where
  cmdMap _ := 0
  replyMap _ := Fin.elim0

/-- Even a total adapter can forward to a command with no possible reply. -/
example : ofHom toEmpty ≠ ⊥ := fun h => (eq_bot_iff _).mp h () 0 rfl

example : (sInf ∅ : RelHom bit bounded).request () 0 := by simp

example : (sInf ∅ : RelHom bit bounded).reply () 2 (0 : Fin 2) true := by simp

example : ¬ (sSup ∅ : RelHom bit bounded).request () 0 := by simp

/-! ## The two categories coexist -/

open CategoryTheory

example {A B : Interface} (f g : A ⟶ B)
    (h : RelInterface.totalGraph.map f = RelInterface.totalGraph.map g) :
    f = g := RelInterface.totalGraph.map_injective h

example {X Y Z : RelInterface} (R : X ⟶ Y) (S : Y ⟶ Z)
    (c : X.toInterface.Cmd) (e : Z.toInterface.Cmd) :
    (R ≫ S).request c e ↔ ∃ d, R.request c d ∧ S.request d e := by
  rw [RelInterface.comp_eq, request_comp]

example {X Y Z : RelInterface} (R : X ⟶ Y) (S : Y ⟶ Z)
    {c e rZ rX} (h : (R ≫ S).reply c e rZ rX) :
    ∃ d rY, R.request c d ∧ S.request d e ∧ R.reply c d rY rX ∧ S.reply d e rZ rY :=
  reply_comp_path h

end Silmaril.Machine.MemInterface.Interface.RelHom
