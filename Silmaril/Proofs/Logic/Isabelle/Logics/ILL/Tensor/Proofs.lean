module

public import Silmaril.Logic.Isabelle.Logics.ILL.Tensor.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor

open Silmaril.Logic.Isabelle.Logics.ILL
open Restricted

theorem perm_context {f g : Context} (h : f.Perm g) : restricted.derives [] (.ctx f g) := by
  induction f generalizing g with
  | nil =>
    rw [List.nil_perm.mp h]
    exact infer (.context1 []) (by decide) (by simp)
  | cons p f ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (h.subset (.head _))
    have hi := ih (h.trans List.perm_middle).cons_inv
    exact infer (.context3 [] f l r p) (by decide) (List.forall_mem_singleton.mpr hi)

/-- Build the desired tensor, splitting the exact resources at each branch. -/
private theorem build {p} (hp : Tensor p) {g} (h : (factors p).Perm g) :
    restricted.derives [] (.seq g p) := by
  induction hp generalizing g with
  | atom i =>
    rw [← List.singleton_perm.mp h]
    exact infer (.identity _) (by decide) (by simp)
  | @tens a b _ _ ia ib =>
    apply infer (.tensr (factors a) (factors b) g a b) (by decide)
    exact List.forall_mem_cons.mpr ⟨perm_context h, List.forall_mem_cons.mpr
      ⟨ia (.refl _), List.forall_mem_singleton.mpr (ib (.refl _))⟩⟩

/-- Fold the leaves of a tensor in the middle of an arbitrary context. -/
private theorem fold_one {p} (hp : Tensor p) (l r : Context) (b : Formula)
    (h : restricted.derives [] (.seq (l ++ factors p ++ r) b)) :
    restricted.derives [] (.seq (l ++ p :: r) b) := by
  induction hp generalizing l r with
  | atom => simpa [factors] using h
  | @tens a c _ _ ia ic =>
    have h₁ := ia l (factors c ++ r) (by simpa [factors, List.append_assoc] using h)
    have h₂ := ic (l ++ [a]) r (by simpa [List.append_assoc] using h₁)
    exact infer (.tensl l a c r b) (by decide) (by simpa using h₂)

private theorem fold_all (g : Context) (hg : ∀ p ∈ g, Tensor p) (l : Context) (b : Formula)
    (h : restricted.derives [] (.seq (l ++ g.flatMap factors) b)) :
    restricted.derives [] (.seq (l ++ g) b) := by
  induction g generalizing l with
  | nil => exact h
  | cons p g ih =>
    apply fold_one (hg p (.head _))
    exact ih (fun a ha => hg a (.tail _ ha)) (l ++ factors p) (by simpa using h)

theorem of_perm {g : Context} {p} (hg : ∀ a ∈ g, Tensor a) (hp : Tensor p)
    (h : (g.flatMap factors).Perm (factors p)) : restricted.derives [] (.seq g p) :=
  fold_all g hg [] p (build hp h.symm)

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor
