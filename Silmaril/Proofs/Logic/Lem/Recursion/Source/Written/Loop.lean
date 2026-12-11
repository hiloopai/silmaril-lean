module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Loop

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop.Proofs
open Core
open Elaboration (Scope)

variable (s : Scope) (ok : Eligible s)

private def entry : Row (table s ok) src (.bind (a := .list .bool) "xs") .bool where
  head := ⟨_, arg, rfl, .bind (p := arg) ⟨_, none, rfl, rfl, by simp⟩⟩
  binders := by simpa [Pattern.locals] using ok.2.2.2.2
  rhs := ⟨conditional start.data (sig.apply (Γ := ctx) 0 (.var 0)) (.bool false) (.bool true), by
    let h := table s ok
    have found : h.declarations.lookup (s.key "loop") = some (h.entry (0 : Fin 1)) := by
      have slot := (h.member (0 : Fin 1)).slot
      change index s h.names (s.key "loop") = some (0 : Fin 1) at slot
      simp only [Header.declarations, Header.provisional, Header.lookup, slot, Header.entry]
      rfl
    refine .ite (.app (a := .list .bool) ?_
      (.var (i := (0 : Fin 1)) (p := ⟨⟨span 55 57, "xs"⟩, []⟩) (ls := ["xs"]) rfl (by decide))) .bool .bool
    exact .global (w := h.declarations) (ps := []) (ls := ["xs"]) (p := ⟨⟨span 50 54, "loop"⟩, []⟩)
      ⟨sig.scheme 0, .inr (.fn (0 : Fin 1)), Ty.param⟩ (by decide) (.value ok.2.2.2.1) found⟩
  body := body
  demand := .branch (.ordinary (.tail (S := sig) (Γ := ctx) 0 (.var 0)))
    (.ordinary (.ret (.bool false))) (.ordinary (.ret (.bool true)))

theorem rows (i : Fin (table s ok).names.length) :
    Rows (table s ok) ((table s ok).bindings i) (group.rules i) := by
  have : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  exact .inl (.inl (.cons ⟨_, entry s ok, rfl⟩ .nil))

variable {I : TypeModel}

theorem diverges (M : Model start.frag) (δ : TyEnv 0) (x : Key sig δ) :
    ¬(group.denote M δ x).Dom := by
  have no (n : Nat) : ∀ y, group.eval M δ n y = none := by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      rintro ⟨i, xs⟩
      change body.run M (group.eval M δ n) ((emptyEnv δ).push xs) = none
      rw [body, Body.run_choose]
      simp only [Body.tail, Body.run]
      rw [ih]; rfl
  rintro dom
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨n, hn⟩ := (group.mem_denote_iff M δ x v).mp hv
  rw [no] at hn; cases hn

theorem impossible (N : Model (start.frag.sum sig.fragment)) : ¬group.Valid N := by
  intro valid
  have eq := congrFun ((group.valid_iff N).mp valid Fin.elim0) ⟨0, []⟩
  let b : Bool := N _ (.inr (.fn 0)) Fin.elim0 []
  change body.run (N.reduct Hom.left) (sig.table (N.reduct Hom.right) Fin.elim0) ((emptyEnv Fin.elim0).push []) = b at eq
  rw [body, Body.run_choose] at eq
  change (if b then false else true) = b at eq
  cases hh : b <;> simp [hh] at eq

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop.Proofs
