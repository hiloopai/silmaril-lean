module

public import Silmaril.Cerberus.Bmc.ConcreteSelection.Defs
public import Silmaril.Cerberus.Bmc.ScopedBody.Thms
public import Silmaril.Cerberus.Bmc.CoreGuard.Thms
public import Silmaril.Cerberus.Bmc.CoreAdapter.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms
public import Silmaril.Cerberus.Bmc.Preexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ConcreteSelection

open Silmaril.Cerberus
open Core Core.Dynamics
open Bmc.CoreAdapter Bmc.CorePreexec Bmc.Preexec Bmc.ScopedBody Bmc.ConcreteSelection

variable {σ : Type}

theorem erases_of_lowers {ρ : Bmc.CoreGuard.Bindings Sym σ}
    {p : TypedPure} {p' : PE} {g : Guard σ} (h : Bmc.CoreGuard.Lowers ρ p p' g) : Erases p p' := by
  induction h with
  | true_ ann => exact .true_ ann
  | false_ ann => exact .false_ ann
  | @sym ann s _ _ => exact .sym ann s
  | not _ ih => exact .not ih
  | if_ _ _ _ ic ip iq => exact .if_ ic ip iq

private theorem erases_unique {p : TypedPure} {p' p'' : PE}
    (h : Erases p p') (h' : Erases p p'') : p' = p'' := by
  induction h generalizing p'' with
  | true_ | false_ | sym => cases h'; rfl
  | not _ ih =>
    cases h' with
    | not hh => rw [ih hh]
  | if_ _ _ _ ic ip iq =>
    cases h' with
    | if_ hc hp hq => rw [ic hc, ip hp, iq hq]

theorem evaluates_unique {file : Program} {fuel : Nat} {env : Env} {p : TypedPure}
    {a b : Bool} (h : Evaluates file fuel env p a) (h' : Evaluates file fuel env p b) : a = b := by
  obtain ⟨p', hp, ha⟩ := h
  obtain ⟨p'', hp', hb⟩ := h'
  rw [← erases_unique hp hp', ha] at hb
  cases a <;> cases b <;> simp_all [boolean]

theorem collects_unique {leaf : Leaves} {file : Program} {fuel : Nat} {env : Env}
    {p : Path} {e : TypedBody} {xs ys : List ActionId}
    (h : Collects leaf file fuel env p e xs) (h' : Collects leaf file fuel env p e ys) : xs = ys := by
  induction h generalizing ys with
  | pure => cases h'; rfl
  | action _ ha =>
    cases h' with
    | action _ hb => rw [ha] at hb; cases hb; rfl
  | branch hv _ ih =>
    cases h' with
    | branch hv' hc => cases evaluates_unique hv hv'; exact ih hc
  | weak _ _ il ir =>
    cases h' with
    | weak hl hr => rw [il hl, ir hr]
  | strong _ _ il ir =>
    cases h' with
    | strong hl hr => rw [il hl, ir hr]
  | par _ _ il ir =>
    cases h' with
    | par hl hr => rw [il hl, ir hr]
  | let_ hv hb _ ih =>
    cases h' with
    | let_ hv' hb' hc =>
      cases evaluates_unique hv hv'
      rw [hb] at hb'
      cases hb'
      exact ih hc
  | bound _ ih => cases h' with | bound hc => exact ih hc

private abbrev TypedFacts (σ : Type) := Facts Codec.wireModel Unit BaseType Sym σ

private def Aligned (f : TypedFacts σ) (p : Path) (t : Scope σ) : Prop :=
  ∀ q pe, f.condition (p ++ q) pe = t.condition q

private theorem aligned_unary {f : TypedFacts σ} {p : Path} {t : Scope σ}
    (h : Aligned f p (.unary t)) : Aligned f (child p 0) t := by
  intro q pe
  simpa [child, List.append_assoc, Scope.condition] using h (0 :: q) pe

private theorem aligned_left {f : TypedFacts σ} {p : Path} {g : Option (Guard σ)} {l r : Scope σ}
    (h : Aligned f p (.binary g l r)) : Aligned f (child p 0) l := by
  intro q pe
  simpa [child, List.append_assoc, Scope.condition] using h (0 :: q) pe

private theorem aligned_right {f : TypedFacts σ} {p : Path} {g : Option (Guard σ)} {l r : Scope σ}
    (h : Aligned f p (.binary g l r)) : Aligned f (child p 1) r := by
  intro q pe
  simpa [child, List.append_assoc, Scope.condition] using h (1 :: q) pe

private theorem collects_of_scoped {ρ : Bmc.CoreGuard.Bindings Sym σ} {e : TypedBody} {t : Scope σ}
    (hs : Scoped ρ e t) : ∃ n, ∀ (f : TypedFacts σ) (p : Path) (b : Body σ),
      Aligned f p t → Bmc.CoreAdapter.Lowers f p e b →
      ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
        (∀ s g, ρ s = some g → env.lookup s = some (boolean (g v))) →
        ∃ xs, Collects f.leaf file fuel env p e xs ∧ ∀ id, id ∈ xs ↔ b.ActiveAt v id := by
  induction hs with
  | pure =>
    refine ⟨0, ?_⟩
    intro f p b _ hb file env v fuel _ _
    cases hb
    exact ⟨[], .pure, by simp [Body.ActiveAt]⟩
  | action =>
    refine ⟨0, ?_⟩
    intro f p b _ hb file env v fuel _ _
    cases hb with
    | action hs hl => exact ⟨_, .action hs hl, by simp [Body.ActiveAt, Leaf.action, eq_comm]⟩
  | @branch ρ ann pe x y l r g hg hl hr il ir =>
    obtain ⟨pe', np, hp, he⟩ := Bmc.CoreGuard.produce_sound ρ pe g hg
    obtain ⟨nl, il⟩ := il
    obtain ⟨nr, ir⟩ := ir
    refine ⟨max np (max nl nr), ?_⟩
    intro f p b ha hb file env v fuel hf henv
    cases hb with
    | branch hg' hbl hbr =>
      have hv : f.condition p pe = some g := by simpa [Scope.condition] using ha [] pe
      rw [hv] at hg'
      cases hg'
      have hval : Evaluates file fuel env pe (g v) :=
        ⟨pe', erases_of_lowers hp, he file env v fuel (by omega) henv⟩
      cases hv' : g v with
      | true =>
        obtain ⟨xs, hx, hm⟩ := il f _ _ (aligned_left ha) hbl file env v fuel (by omega) henv
        exact ⟨xs, .branch (takeThen := true) (hv' ▸ hval) hx, by simpa [Body.ActiveAt, hv'] using hm⟩
      | false =>
        obtain ⟨xs, hx, hm⟩ := ir f _ _ (aligned_right ha) hbr file env v fuel (by omega) henv
        exact ⟨xs, .branch (takeThen := false) (hv' ▸ hval) hx, by simpa [Body.ActiveAt, hv'] using hm⟩
  | weak hl hr il ir =>
    obtain ⟨nl, il⟩ := il
    obtain ⟨nr, ir⟩ := ir
    refine ⟨max nl nr, ?_⟩
    intro f p b ha hb file env v fuel hf he
    cases hb with
    | weak hbl hbr =>
      obtain ⟨xs, hx, hmx⟩ := il f _ _ (aligned_left ha) hbl file env v fuel (by omega) he
      obtain ⟨ys, hy, hmy⟩ := ir f _ _ (aligned_right ha) hbr file env v fuel (by omega) he
      exact ⟨_, .weak hx hy, by simp [Body.ActiveAt, dropCont_false, hmx, hmy]⟩
  | readPointer h => contradiction
  | strong hl hr il ir =>
    obtain ⟨nl, il⟩ := il
    obtain ⟨nr, ir⟩ := ir
    refine ⟨max nl nr, ?_⟩
    intro f p b ha hb file env v fuel hf he
    cases hb with
    | strong hbl hbr =>
      obtain ⟨xs, hx, hmx⟩ := il f _ _ (aligned_left ha) hbl file env v fuel (by omega) he
      obtain ⟨ys, hy, hmy⟩ := ir f _ _ (aligned_right ha) hbr file env v fuel (by omega) he
      exact ⟨_, .strong hx hy, by simp [Body.ActiveAt, dropCont_false, hmx, hmy]⟩
  | par hl hr il ir =>
    obtain ⟨nl, il⟩ := il
    obtain ⟨nr, ir⟩ := ir
    refine ⟨max nl nr, ?_⟩
    intro f p b ha hb file env v fuel hf he
    cases hb with
    | par hbl hbr =>
      obtain ⟨xs, hx, hmx⟩ := il f _ _ (aligned_left ha) hbl file env v fuel (by omega) he
      obtain ⟨ys, hy, hmy⟩ := ir f _ _ (aligned_right ha) hbr file env v fuel (by omega) he
      exact ⟨_, .par hx hy, by simp [Body.ActiveAt, hmx, hmy]⟩
  | @let_ ρ ann pann s pe x t g hg hx ih =>
    obtain ⟨pe', np, hp, hev⟩ := Bmc.ScopedBody.let_rhs_sound ρ s pann pe g hg
    obtain ⟨nx, ih⟩ := ih
    refine ⟨max np nx, ?_⟩
    intro f p b ha hb file env v fuel hf he
    cases hb with
    | let_ hbx =>
      obtain ⟨heval, hpat, hchild⟩ := hev file env v fuel (by omega) he
      obtain ⟨xs, hx, hm⟩ := ih f _ _ (aligned_unary ha) hbx file _ v fuel (by omega) hchild
      exact ⟨xs, .let_ ⟨pe', erases_of_lowers hp, heval⟩ hpat hx, hm⟩
  | bound hx ih =>
    obtain ⟨nx, ih⟩ := ih
    refine ⟨nx, ?_⟩
    intro f p b ha hb file env v fuel hf he
    cases hb with
    | bound hbx =>
      obtain ⟨xs, hx, hm⟩ := ih f _ _ (aligned_unary ha) hbx file env v fuel hf he
      exact ⟨xs, .bound hx, hm⟩

theorem active_ids (ρ : Bmc.CoreGuard.Bindings Sym σ) (leaf : Leaves) (e : TypedBody)
    (deps : DependencyCandidates) (out : Preexecution σ)
    (h : Bmc.ScopedBody.lowerPreexec ρ leaf e deps = .ok out) :
    idsUnique out ∧ ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat), n ≤ fuel →
      (∀ s g, ρ s = some g → env.lookup s = some (boolean (g v))) →
      ∃ xs, Collects leaf file fuel env [] e xs ∧
        ∀ id, id ∈ xs ↔ id ∈ (ids out).filter (activeB out v) := by
  obtain ⟨t, b, hs, hl, hg⟩ := Bmc.ScopedBody.lowerPreexec_sound ρ leaf e deps out h
  obtain ⟨heq, hu⟩ := (generate_eq_some b deps out).mp hg
  obtain ⟨n, hn⟩ := collects_of_scoped hs
  refine ⟨hu, n, ?_⟩
  intro file env v fuel hf he
  have ha : Aligned (t.facts leaf) [] t := fun _ _ => rfl
  obtain ⟨xs, hx, hm⟩ := hn _ [] b ha hl file env v fuel hf he
  refine ⟨xs, hx, fun id => (hm id).trans ?_⟩
  have hactive : Active out v id ↔ b.ActiveAt v id := heq ▸ active_build b deps v id
  rw [← hactive, List.mem_filter, activeB_iff]
  refine ⟨fun hact => ⟨?_, hact⟩, And.right⟩
  obtain ⟨a, hmem, hi, _⟩ := hact
  exact List.mem_map.mpr ⟨a, hmem, hi⟩

end Silmaril.Proofs.Cerberus.Bmc.ConcreteSelection
