module

public import Silmaril.Proofs.Logic.Isabelle.Logics.Cube.Basic

public section

/-!
The native abstraction rule consumes a derivation of a product's sort.
Isabelle's rule instead consumes the domain and codomain derivations.
Carry this generation information through conversion and weakening. To
weaken *under* a binder, translate under any typed renaming of the telescope.
-/

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Cube

open Silmaril.Logic.Isabelle.Logics.Cube Silmaril.Calculi.LambdaCube

private abbrev WT (c : Corner) (Γ : List Term) (t A : Term) :=
  (system c .typed).derives [] (.typing Γ t A)

variable {c : Corner} {Γ Δ : List Term} {t A B : Term} {s : CubeSort} {r : ℕ → ℕ}

private theorem weak (h : WT c Γ t A) (g : WT c Γ B (.sort s)) :
    WT c (B :: Γ) (t.rename Nat.succ) (A.rename Nat.succ) :=
  derive (.weak (s := s)) (by simpa using And.intro h g)

private theorem rename_id (x : Term) : x.rename id = x := by
  induction x <;> simp_all [Pseudo.rename]

private def Env (c : Corner) (Δ : List Term) : List Term → (ℕ → ℕ) → Prop
  | [], _ => WT c Δ (.sort .star) (.sort .box)
  | A :: Γ, ρ => WT c Δ (.var (ρ 0)) (A.rename (ρ ∘ Nat.succ)) ∧ Env c Δ Γ (ρ ∘ Nat.succ)

private theorem Env.shift (e : Env c Δ Γ r) (h : WT c Δ A (.sort s)) :
    Env c (A :: Δ) Γ (Nat.succ ∘ r) := by
  induction Γ generalizing r with
  | nil => exact weak e h
  | cons B Γ ih =>
    refine ⟨?_, ih e.2⟩
    simpa only [Pseudo.rename, Pseudo.rename_rename, Function.comp_assoc, Function.comp_apply]
      using weak e.1 h

private theorem Env.extend (e : Env c Δ Γ r) (h : WT c Δ (A.rename r) (.sort s)) :
    Env c (A.rename r :: Δ) (A :: Γ) (DeBruijn.lift r) := by
  refine ⟨?_, e.shift h⟩
  change WT c _ (.var 0) (A.rename (Nat.succ ∘ r))
  rw [← Pseudo.rename_rename]
  exact derive (.var (s := s)) (by simpa using h)

private def Generated (c : Corner) (Γ : List Term) : Term → Prop
  | .pi A B => ∃ s t : CubeSort, c.specification.Rule s t t ∧
      WT c Γ A (.sort s) ∧ WT c (A :: Γ) B (.sort t)
  | _ => True

private theorem translate {Γ t A} (h : HasType c.specification Γ t A) (e : Env c Δ Γ r) :
    WT c Δ (t.rename r) (A.rename r) ∧ Generated c Δ (t.rename r) := by
  induction h generalizing Δ r with
  | start a => obtain ⟨rfl, rfl⟩ := a; exact ⟨e, trivial⟩
  | var =>
    erw [Pseudo.rename_rename]
    exact ⟨e.1, trivial⟩
  | weak _ _ ih _ =>
    erw [Pseudo.rename_rename, Pseudo.rename_rename]
    exact ih e.2
  | pi _ _ hr ia ib =>
    obtain ⟨rfl, hr⟩ := hr
    have ha := (ia e).1
    have hb := (ib (e.extend ha)).1
    refine ⟨derive (.pi ⟨rfl, hr⟩) ?_, _, _, ⟨rfl, hr⟩, ha, hb⟩
    simpa [Pseudo.rename] using And.intro ha hb
  | lam _ _ ib ip =>
    obtain ⟨s, u, hr, ha, hB⟩ := (ip e).2
    have hb := (ib (e.extend ha)).1
    exact ⟨derive (.lam hr) (by simpa using And.intro ha (And.intro hb hB)), trivial⟩
  | @app _ _ A _ _ _ _ ifn ia =>
    erw [Pseudo.rename_substOne]
    refine ⟨derive (.app (A := A.rename r)) ?_, trivial⟩
    simpa [Pseudo.rename] using And.intro (ifn e).1 (ia e).1
  | @conv _ _ A _ s _ he _ it ib =>
    have hc := conversion (c := c) (p := .typed) (he.rename r)
    refine ⟨derive (.conv (A := A.rename r) (s := s)) ?_, (it e).2⟩
    simp
    exact ⟨(it e).1, hc, (ib e).1⟩

private theorem identityEnv {Γ t A} (h : HasType c.specification Γ t A) : Env c Γ Γ id := by
  induction h with
  | start => exact derive .start (by simp)
  | var ha ih | weak _ ha _ ih =>
    have g := ih.extend (translate ha ih).1
    erw [rename_id, DeBruijn.lift_id] at g
    exact g
  | pi _ _ _ ih _ | lam _ _ _ ih | app _ _ ih _ | conv _ _ _ ih _ => exact ih

theorem of_typing (h : HasType c.specification Γ t A) :
    (system c .typed).derives [] (.typing Γ t A) := by
  simpa only [rename_id] using (translate h (identityEnv h)).1

theorem pts_iff (c : Corner) (j : PTSJudgment) :
    j.Derivable c ↔ (system c .typed).derives [] (ofPTS j) := by
  cases j with
  | typing => exact ⟨of_typing, fun h => sound h rfl⟩
  | equation Γ t u A =>
    constructor
    · rintro ⟨ht, hu, hc⟩
      refine derive .equation ?_
      simpa using And.intro (of_typing ht) (And.intro (of_typing hu)
        (conversion (c := c) (p := .typed) hc))
    · intro h
      obtain ⟨g, e⟩ := sound h
      exact ⟨(g rfl).1, (g rfl).2, e⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Cube
