module

public import Silmaril.SSA.TypedHoare.Sequential.Defs
import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

public section

namespace Silmaril.SSA.TypedHoare.Sequential.Proofs

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} (F : Frontend (Region I)) {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, I.M.Triple ((F.lower r).den γ) (slice p γ) (q γ) := by
  constructor
  · exact fun h γ w hw => h (γ, w) hw w rfl
  · rintro h ⟨γ, w⟩ hw x rfl
    exact h γ x hw

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, I.M.TripleTotal ((F.lower r).den γ) (slice p γ) (q γ) := by
  constructor
  · exact fun h γ => ⟨(partial_iff F).mp h.1 γ, fun w hw => h.2 (γ, w) hw⟩
  · exact fun h => ⟨(partial_iff F).mpr fun γ => (h γ).1, fun ⟨γ, w⟩ hw => (h γ).2 w hw⟩

section Return

variable {γ : I.env (F.context i)} {h : W} {x : I.lab (F.exits o)} {D : Finset A}

theorem mem_wlp_ret (hr : (F.lower r).den γ = Tree.ret x)
    (hq : Supports (↑D : Set A) (q γ)) :
    h ∈ slice (wlp (logic F) r q) γ ↔ (x, h) ∈ q γ := by
  change I.M.Triple ((F.lower r).den γ) {h} (q γ) ↔ _
  rw [hr]
  constructor
  · intro t
    obtain ⟨u, j, hu⟩ := t.exits hq rfl (join_emp h) (.ret x h) (Finset.disjoint_empty_left _)
    exact (join_cancel j (join_emp h)) ▸ hu
  · intro hx
    exact Machine.Triple.ret hq (fun _ he => he.symm ▸ hx)

theorem mem_wp_ret (hr : (F.lower r).den γ = Tree.ret x)
    (hq : Supports (↑D : Set A) (q γ)) :
    h ∈ slice (wp (logic F) r q) γ ↔ (x, h) ∈ q γ := by
  refine ⟨fun t => (mem_wlp_ret F hr hq).mp t.1, fun hx => ⟨(mem_wlp_ret F hr hq).mpr hx, ?_⟩⟩
  intro g w _
  change ¬ I.M.Diverges ((F.lower r).den γ) w ∧ ¬ I.M.Blocked ((F.lower r).den γ) w
  rw [hr]
  exact ⟨I.M.not_diverges_ret, Machine.not_blocked_ret'⟩

end Return

theorem sound {Sg : Specs I} {E : EffAlg I}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hw' : NomSepAlg.W2 A W) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Γ l} (L : LTyR I Γ l) (t u : Region I Γ l) P, Sg.ax L t u P → EqReg L t u P) :
    Sound (proofs F Sg E) := by
  constructor
  · rintro i o p r q ⟨P, L, ε, hp, rfl, d⟩
    have v := Der.sound he hi hw hw' hs ha d
    exact (partial_iff F).mpr fun γ w h => (v γ).1 w (hp h)
  · rintro i o p r q ⟨P, L, ε, hp, rfl, d⟩
    have v := Der.sound he hi hw hw' hs ha d
    exact (total_iff F).mpr fun γ =>
      ⟨fun w h => (v γ).1.1 w (hp h), fun w h => (v γ).1.2 w (hp h)⟩

end Silmaril.SSA.TypedHoare.Sequential.Proofs
