module

public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
public import Silmaril.Cerberus.Bmc.ScopedBody.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreVariadic

open Silmaril.Cerberus
open Core Core.Dynamics Bmc.CoreAdapter Bmc.Preexec
open Silmaril.Cerberus.Bmc.CoreVariadic hiding certify generate

variable {M : MemoryModel} {σ a : Type}

private theorem two_arms {ρ : Bmc.CoreGuard.Bindings Sym σ} {p : Path} {x y : E M a}
    {rs : List (Result σ)} (h : LowersArms ρ p 0 [x, y] rs) :
    ∃ l r, Bmc.CoreVariadic.Lowers ρ (child p 0) x l ∧ Bmc.CoreVariadic.Lowers ρ (child p 1) y r := by
  cases h with
  | cons hx h =>
    cases h with
    | cons hy _ => exact ⟨_, _, hx, hy⟩

theorem to_scoped (ρ : Bmc.CoreGuard.Bindings Sym σ) (p : Path) (e : E M a) (r : Result σ)
    (h : Bmc.CoreVariadic.Lowers ρ p e r) (hb : BinaryPar e) : ∃ t, Bmc.ScopedBody.Scoped ρ e t := by
  cases h with
  | pure => exact ⟨_, .pure⟩
  | action _ => exact ⟨_, .action⟩
  | weak hl hr =>
    obtain ⟨l, hl'⟩ := to_scoped ρ _ _ _ hl (by rw [BinaryPar] at hb; exact hb.1)
    obtain ⟨r, hr'⟩ := to_scoped ρ _ _ _ hr (by rw [BinaryPar] at hb; exact hb.2)
    exact ⟨_, .weak hl' hr'⟩
  | strong hl hr =>
    obtain ⟨l, hl'⟩ := to_scoped ρ _ _ _ hl (by rw [BinaryPar] at hb; exact hb.1)
    obtain ⟨r, hr'⟩ := to_scoped ρ _ _ _ hr (by rw [BinaryPar] at hb; exact hb.2)
    exact ⟨_, .strong hl' hr'⟩
  | weakDirect _ _ _ | strongDirect _ _ _ => simp [BinaryPar] at hb
  | branch hc hl hr =>
    obtain ⟨l, hl'⟩ := to_scoped ρ _ _ _ hl (by rw [BinaryPar] at hb; exact hb.1)
    obtain ⟨r, hr'⟩ := to_scoped ρ _ _ _ hr (by rw [BinaryPar] at hb; exact hb.2)
    exact ⟨_, .branch hc hl' hr'⟩
  | let_ hg h =>
    obtain ⟨t, ht⟩ := to_scoped _ _ _ _ h (by simpa [BinaryPar] using hb)
    exact ⟨_, .let_ hg ht⟩
  | bound h =>
    obtain ⟨t, ht⟩ := to_scoped ρ _ _ _ h (by simpa [BinaryPar] using hb)
    exact ⟨_, .bound ht⟩
  | @par _ _ _ xs _ _ hs =>
    cases xs with
    | nil => simp [BinaryPar] at hb
    | cons x xs =>
      cases xs with
      | nil => simp [BinaryPar] at hb
      | cons y xs =>
        cases xs with
        | cons z zs => simp [BinaryPar] at hb
        | nil =>
          have hb' : BinaryPar x ∧ BinaryPar y := by simpa [BinaryPar] using hb
          obtain ⟨l, r, hx, hy⟩ := two_arms hs
          obtain ⟨tx, hx'⟩ := to_scoped ρ _ _ _ hx hb'.1
          obtain ⟨ty, hy'⟩ := to_scoped ρ _ _ _ hy hb'.2
          exact ⟨_, .par hx' hy'⟩
termination_by sizeOf e

theorem let_rhs_sound {ρ : Bmc.CoreGuard.Bindings Sym σ} {p : Path} {s : Sym} {ann pann : List Annot}
    {rhs : Pexpr Codec.wireModel BaseType Sym} {e : E Codec.wireModel a} {r : Result σ}
    (h : Bmc.CoreVariadic.Lowers ρ p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) rhs e)) r) :
    ∃ (g : Guard σ) (rhs' : PE) (n : Nat),
      Bmc.CoreVariadic.Lowers (Bmc.CoreLet.extend ρ s g) (child p 0) e r ∧ Bmc.CoreGuard.Lowers ρ rhs rhs' g ∧
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ t b, ρ t = some b → env.lookup t = some (boolean (b v))) →
        evalUpdate ∅ fuel file rhs' env = .ok (boolean (g v)) ∧
        matchPattern (.mk pann (.base (some s, .boolean))) (boolean (g v)) = some [(s, boolean (g v))] ∧
        (∀ t b, Bmc.CoreLet.extend ρ s g t = some b →
          (extendEnv [(s, boolean (g v))] env).lookup t = some (boolean (b v))) := by
  cases h with
  | let_ hg hbody =>
    obtain ⟨rhs', n, hguard, henv⟩ := Bmc.ScopedBody.let_rhs_sound ρ s pann rhs _ hg
    exact ⟨_, rhs', n, hbody, hguard, henv⟩

end Silmaril.Proofs.Cerberus.Bmc.CoreVariadic
