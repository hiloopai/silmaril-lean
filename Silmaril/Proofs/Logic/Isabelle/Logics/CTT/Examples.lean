module

public import Silmaril.Logic.Isabelle.Logics.CTT.Thms
public import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Source

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics.CTT Silmaril.Logic.TypeTheory.ExtensionalMLTT

theorem dependent_pair (w red : Bool) : (system w red).derives []
    (.elem [.nat] (.pair (.var 0) .eq) (.sigma .nat (.id .nat (.var 1) (.var 0)))) := by
  have x : (system w red).derives [] (.elem [.nat] (.var 0) .nat) :=
    derive (.var (A := .nat)) (by simp)
  have e : (system w red).derives [] (.eqelem [.nat] (.var 0) (.var 0) .nat) :=
    derive .reflElem (by simpa using x)
  have q : (system w red).derives [] (.elem [.nat] .eq (.id .nat (.var 0) (.var 0))) :=
    derive .EqI (by simpa using e)
  exact derive .SumI (by simp; exact ⟨x, q⟩)

theorem corresponding_pair (x : String) : Native.Corresponds
    (.elem [.nat] (.pair (.var 0) .eq) (.sigma .nat (.id .nat (.var 1) (.var 0))))
    ⟨.cons .nil x .nats, .sigma .nats (.id .nats (.fv x) (.bv 0)),
      .pair (.fv x) (.refl (.fv x)), .pair (.fv x) (.refl (.fv x))⟩ := by
  have h : (system true true).derives [] (.elem [.nat] (.var 0) .nat) :=
    derive (.var (A := .nat)) (by simp)
  have hx : (system true true).derives [] (.elem [.nat, .nat] (.var 1) .nat) :=
    derive (.weak (B := .nat) (j := .elem [.nat] (.var 0) .nat)) (by simpa using h)
  have hy : (system true true).derives [] (.elem [.nat, .nat] (.var 0) .nat) :=
    derive (.var (A := .nat)) (by simp)
  have p : Native.Rep [x] [.nat] (.var 0) (.fv x : ETm 0) := .fv (n := 0) rfl
  exact .elem (.cons .nil (by simp) .nat)
    (.sigma .nat (.id .nat (.fv (n := 0) rfl) (.bv 0) hx hy)) (.pair p (.refl p))

theorem native_pair (x : String) :
    ECtx.JEqB 1 ∅ (.cons .nil x .nats) (.sigma .nats (.id .nats (.fv x) (.bv 0)))
      (.pair (.fv x) (.refl (.fv x))) (.pair (.fv x) (.refl (.fv x))) := by
  let Γ := ECtx.cons .nil x .nats
  have h : ECtx.JEqB 1 ∅ Γ .unit .star .star :=
    .cons_ok (n := 0) (by decide) .nil_ok (by simp [ECtx.dv]) (.nats (by decide) .nil_ok)
  have a : ECtx.JEqB 1 ∅ Γ .nats (.fv x) (.fv x) := .var h (.here _ _ _)
  refine .pair (n := 0) (L := {x}) (by decide) (.nats (by decide) h) ?_ a ?_
  · intro y hy
    have ne : x ≠ y := Ne.symm (by simpa using hy)
    have g : ECtx.JEqB 1 ∅ (Γ.cons y .nats) .unit .star .star :=
      .cons_ok (n := 0) (by decide) h (by simpa [Γ, ECtx.dv] using hy) (.nats (by decide) h)
    simp only [ETm.open]
    exact .id (n := 0) (by decide) (.nats (by decide) g) (.var g (.there _ _ _ _ _ (.here _ _ _) ne))
      (.var g (.here _ _ _))
  · simp only [ETm.lst, ETm.castLE]
    exact .refl a

/-- Compute one recursion step and then reduce the recursive call by NC0. -/
theorem recursion (w red : Bool) : (system w red).derives []
    (.eqelem [] (.recN (.succ .zero) .zero (.succ (.var 0))) (.succ .zero) .nat) := by
  let step : Term w := .succ (.var 0)
  let f : Term w → Term w := fun p => .recN p .zero step
  have z : (system w red).derives [] (.elem [] .zero .nat) := numeral 0
  have v : (system w red).derives [] (.elem [.nat, .nat] (.var 0) .nat) :=
    derive (.var (A := .nat)) (by simp)
  have g : (system w red).derives [] (.elem [.nat, .nat] step .nat) :=
    derive .NISucc (by simpa using v)
  have h₀ : (system w red).derives [] (.eqelem [] (f .zero) .zero .nat) :=
    derive (.NC0 (C := .nat) (b := step)) (by simp; exact ⟨z, g⟩)
  have h₁ : (system w red).derives []
      (.eqelem [] (f (.succ .zero)) (.succ (f .zero)) .nat) :=
    derive (.NCSucc (C := .nat) (b := step)) (by simp; exact ⟨z, z, g⟩)
  have hs : (system w red).derives [] (.eqelem [] (.succ (f .zero)) (.succ .zero) .nat) :=
    derive .NISuccL (by simpa using h₀)
  exact derive (.transElem (b := .succ (f .zero))) (by simp; exact ⟨h₁, hs⟩)

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT
