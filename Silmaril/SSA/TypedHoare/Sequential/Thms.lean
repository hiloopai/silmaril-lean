module

public import Silmaril.SSA.TypedHoare.Sequential.Defs
public import Silmaril.SSA.TypedHoare.Completion.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Machine
import Silmaril.Proofs.SSA.TypedHoare.Sequential

/-! # Exact framed triples and soundness for sequential SSA -/

public section

namespace Silmaril.SSA.TypedHoare.Sequential

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} (F : Frontend (Region I)) {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, I.M.Triple ((F.lower r).den γ) (slice p γ) (q γ) :=
  Proofs.partial_iff F

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, I.M.TripleTotal ((F.lower r).den γ) (slice p γ) (q γ) :=
  Proofs.total_iff F

/-- The generic WLP and WP agree with Neel Krishnaswami's institutional
execution contracts on every environment, even when the syntax has loops. -/
theorem le_wlp_iff :
    p ≤ wlp (logic F) r q ↔ ∀ γ,
      SeparationInstitution.Native.Runs I.M .part ((F.lower r).den γ) (slice p γ) (q γ) :=
  (partial_iff_le_wlp.symm.trans (partial_iff F)).trans
    (forall_congr' fun _ => (SeparationInstitution.Native.runs_iff I.M .part _ _ _).symm)

theorem le_wp_iff :
    p ≤ wp (logic F) r q ↔ ∀ γ,
      SeparationInstitution.Native.Runs I.M .tot ((F.lower r).den γ) (slice p γ) (q γ) :=
  (total_iff_le_wp.symm.trans (total_iff F)).trans
    (forall_congr' fun _ => (SeparationInstitution.Native.runs_iff I.M .tot _ _ _).symm)

section Return

variable {γ : I.env (F.context i)} {h : W} {x : I.lab (F.exits o)} {D : Finset A}

/-- At an immediate jump, substitute the computed exit value and keep the heap.
Only the postcondition at this input needs finite support. -/
theorem mem_wlp_ret (hr : (F.lower r).den γ = Tree.ret x)
    (hq : Supports (↑D : Set A) (q γ)) :
    h ∈ slice (wlp (logic F) r q) γ ↔ (x, h) ∈ q γ :=
  Proofs.mem_wlp_ret F hr hq

theorem mem_wp_ret (hr : (F.lower r).den γ = Tree.ret x)
    (hq : Supports (↑D : Set A) (q γ)) :
    h ∈ slice (wp (logic F) r q) γ ↔ (x, h) ∈ q γ :=
  Proofs.mem_wp_ret F hr hq

end Return

theorem sound {Sg : Specs I} {E : EffAlg I}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hw' : NomSepAlg.W2 A W) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Γ l} (L : LTyR I Γ l) (t u : Region I Γ l) P, Sg.ax L t u P → EqReg L t u P) :
    Sound (proofs F Sg E) :=
  Proofs.sound F he hi hw hw' hs ha

/-- For every compatible initial frame, every reachable prefix
admits a finite completion. The region supplies finite support. -/
theorem total_completion (ht : TotalCorrectness (logic F) p r q)
    {γ : I.env (F.context i)} {h g w : W} (hp : (γ, h) ∈ p) (j : Join h g w)
    {d : Tree I.sig.R (I.lab (F.exits o))} {v : W}
    (hr : I.M.Reaches ((F.lower r).den γ) w d v) :
    ∃ B x w', I.M.Exits d v B x w' := by
  have t := (total_iff F).mp ht γ
  have n := t.2 h hp g w j
  exact Completion.after ((F.lower r).supports_den γ) (t.1 h hp g w j).1 n.2 n.1 hr

theorem total_exit (ht : TotalCorrectness (logic F) p r q)
    {γ : I.env (F.context i)} {h g w : W} (hp : (γ, h) ∈ p) (j : Join h g w) :
    ∃ B x w', I.M.Exits ((F.lower r).den γ) w B x w' :=
  total_completion F ht hp j (.refl _ _)

variable {G : I.env (F.context i) → Set W} {sQ sG : I.env (F.context i) → Finset A}
  (hq : ∀ γ, Supports (↑(sQ γ) : Set A) (q γ)) (hg : ∀ γ, Supports (↑(sG γ) : Set A) (G γ))

include hq hg

theorem partial_frame (h : PartialCorrectness (logic F) p r q) :
    PartialCorrectness (logic F) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  (partial_iff F).mpr fun γ => ((partial_iff F).mp h γ).frame (hq γ) (hg γ)

theorem total_frame (h : TotalCorrectness (logic F) p r q) :
    TotalCorrectness (logic F) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  (total_iff F).mpr fun γ => ((total_iff F).mp h γ).frame (hq γ) (hg γ)

end Silmaril.SSA.TypedHoare.Sequential
