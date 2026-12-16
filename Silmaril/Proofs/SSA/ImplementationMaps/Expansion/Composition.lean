module

public import Silmaril.SSA.ImplementationMaps.Pullback.Thms

/-! Heterogeneous composition, using Neel Krishnaswami's nominal transport of runs. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X Y : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W} {c : Tree S.R X} {c' : Tree T.R X} {w : W}

theorem fault_perm (he : N.Equivariant) (π : FinPerm 𝔸) (a : S.Act) (w : W)
    (h : N.step a w = none) : N.step (π • a) (π • w) = none := by
  rw [he, h]; rfl

theorem match_exit (he : M.Equivariant)
    (hx : ∀ o, N.ExitsTo c w o → M.ExitsTo c' w o)
    {B x v} (e : N.Exits c w B x v) (D : Finset 𝔸) :
    ∃ A y u, M.Exits c' w A y u ∧ Res.mk B (x, v) = Res.mk A (y, u) ∧ Disjoint A D := by
  obtain ⟨B', x', w', e', eq⟩ := hx _ ⟨_, _, _, e, rfl⟩
  obtain ⟨A, y, u, h, eq', ha⟩ := e'.exists_rep_disjoint he D
  exact ⟨A, y, u, h, eq.trans eq', ha⟩

variable {d : X → Tree S.R Y} {d' : X → Tree T.R Y} {s s' t t' : Finset 𝔸}

theorem safe_head (he : N.Equivariant) (hd : FunSupports (↑t : Set 𝔸) d)
    (h : ¬ N.Faults (Tree.bind c d) w) : ¬ N.Faults c w :=
  fun k => h (Halts.bind_left he (fault_perm he) hd k)

theorem safe_tail (he : N.Equivariant) (hd : FunSupports (↑t : Set 𝔸) d)
    (h : ¬ N.Faults (Tree.bind c d) w) {B x v}
    (e : N.ExitsTo c w (Res.mk B (x, v))) (hB : Disjoint B t) : ¬ N.Faults (d x) v := by
  intro k
  obtain ⟨B', x', w', e', eq⟩ := e
  obtain ⟨A, y, u, hy, eq', ha⟩ := e'.exists_rep_disjoint he t
  exact h (Halts.bind_right hd hy ha (Halts.transport he (fault_perm he) hd (eq.trans eq') hB ha k))

theorem attach (he : M.Equivariant) (hi : M.NoInvent) (hd : FunSupports (↑t' : Set 𝔸) d')
    {B x v} (hx : M.ExitsTo c' w (Res.mk B (x, v))) (hB : Disjoint B t')
    {o} (hy : M.ExitsTo (d' x) v o) : M.ExitsTo (Tree.bind c' d') w (Res.nu B o) := by
  obtain ⟨A, x', v', h, eq⟩ := hx
  obtain ⟨A', y, u, e, eq', ha⟩ := h.exists_rep_disjoint he t'
  obtain ⟨D, z, u', k, rfl⟩ := hy
  obtain ⟨D', z', u'', k', hk⟩ := k.transport he hi hd (eq.trans eq') hB ha
  rw [Res.nu_mk]
  exact ⟨_, _, _, e.bind hd ha k', hk⟩

private theorem chain (en : N.Equivariant) (em : M.Equivariant) (im : M.NoInvent)
    (hc : Supports (↑s : Set 𝔸) c) (hd' : FunSupports (↑t' : Set 𝔸) d')
    (hx : ∀ o, N.ExitsTo c w o → M.ExitsTo c' w o) (hv : N.Diverges c w → M.Diverges c' w)
    (D : Finset 𝔸)
    (next : ∀ B x v, N.Exits c w B x v → Disjoint B D →
      (∀ o, N.ExitsTo (d x) v o → M.ExitsTo (d' x) v o) ∧
      (N.Diverges (d x) v → M.Diverges (d' x) v)) :
    (∀ o, N.ExitsTo (Tree.bind c d) w o → M.ExitsTo (Tree.bind c' d') w o) ∧
      (N.Diverges (Tree.bind c d) w → M.Diverges (Tree.bind c' d') w) := by
  constructor
  · rintro o ⟨B, y, u, e, rfl⟩
    obtain ⟨A, x, v, A', y', u', e₁, e₂, hA, eq⟩ := e.of_bind en hc (D ∪ t')
    have h := hA.mono_left Finset.subset_union_left
    rw [eq, ← Res.nu_mk]
    exact attach em im hd' (hx _ ⟨_, _, _, e₁, rfl⟩) (h.mono_right Finset.subset_union_right)
      ((next _ _ _ e₁ (h.mono_right Finset.subset_union_left)).1 _ ⟨_, _, _, e₂, rfl⟩)
  · intro v
    rcases v.of_bind en hc (D ∪ t') with h | ⟨B, x, u, e, hB, v'⟩
    · exact (hv h).bind_left em hd'
    obtain ⟨A, y, u', e', eq, ha⟩ := match_exit em hx e t'
    have k := (next _ _ _ e (hB.mono_right Finset.subset_union_left)).2 v'
    exact Diverges.bind_right hd' e' ha
      (k.transport em hd' eq (hB.mono_right Finset.subset_union_right) ha)

theorem bind (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s' : Set 𝔸) c')
    (hd : FunSupports (↑t : Set 𝔸) d) (hd' : FunSupports (↑t' : Set 𝔸) d')
    (p : Preserves M N c c') (q : ∀ x, Preserves M N (d x) (d' x)) :
    Preserves M N (Tree.bind c d) (Tree.bind c' d') := by
  intro w h
  have hf := safe_head en hd h
  obtain ⟨hf', hx, hv⟩ := (out_iff hf).mp (p w hf)
  have tail : ∀ B x v, N.ExitsTo c w (Res.mk B (x, v)) → Disjoint B t →
      ¬ M.Faults (d' x) v ∧ (∀ o, N.ExitsTo (d x) v o ↔ M.ExitsTo (d' x) v o) ∧
        (N.Diverges (d x) v ↔ M.Diverges (d' x) v) := by
    intro B x v e hb
    have k := safe_tail en hd h e hb
    exact (out_iff k).mp (q x v k)
  apply (out_iff h).mpr
  refine ⟨?_, ?_⟩
  · intro k
    rcases Halts.of_bind em (fault_perm em) hc' k t with h₁ | ⟨B, x, v, e, hb, h₂⟩
    · exact hf' h₁
    exact (tail _ _ _ ((hx _).mpr ⟨_, _, _, e, rfl⟩) hb).1 h₂
  have f := chain en em hm hc hd' (fun o => (hx o).mp) hv.mp t (d := d) fun B x v e hb =>
    let k := tail B x v ⟨_, _, _, e, rfl⟩ hb
    ⟨fun o => (k.2.1 o).mp, k.2.2.mp⟩
  have b := chain em en hn hc' hd (fun o => (hx o).mpr) hv.mpr t (d := d') fun B x v e hb =>
    let k := tail B x v ((hx _).mpr ⟨_, _, _, e, rfl⟩) hb
    ⟨fun o => (k.2.1 o).mpr, k.2.2.mpr⟩
  exact ⟨fun o => ⟨f.1 o, b.1 o⟩, f.2, b.2⟩

end SSA.Ref.ImplementationMaps.Proofs
