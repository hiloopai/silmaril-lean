module

public import Silmaril.SSA.SignatureRestriction.RA.Runs.Defs

/-! Renaming the private atoms of a target run removes the need for injectivity. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 (U.withView 𝔸) W}
  {σ : St 𝔸 S X} {τ : St 𝔸 U X} {w w' : W} {𝒱 : Views 𝔸} {B : Finset 𝔸}

private abbrev Next (L : Machine 𝔸 (S.withView 𝔸) W) (a : (St 𝔸 S X × Views 𝔸) × W)
    (B : Finset 𝔸) (b : (St 𝔸 S X × Views 𝔸) × W) :=
  RPoolStep L a.1 a.2 B b.1 b.2

private theorem finish {L : Machine 𝔸 (S.withView 𝔸) W} {a b : (St 𝔸 S X × Views 𝔸) × W}
    (h : Machine.Chain (Next L) a B b) {x : X} (hx : b.1.1.Done x) :
    RPoolExitsV L a.1 a.2 B x (b.1.2.view Thr.main) b.2 := by
  induction h with
  | refl => exact .done hx
  | step hs _ ih => exact .step hs (ih hx)

private theorem exit_back (hE : M.Equivariant) (h : PRelab f hf σ τ)
    {o : Res 𝔸 (X × RA.View 𝔸 × W)} (ho : ExitsTo M (τ, 𝒱) w o) :
    ExitsTo (M.restrict f.withView) (σ, 𝒱) w o := by
  obtain ⟨B, x, V, u, hs, rfl⟩ := ho
  let P (c : St 𝔸 U X × Views 𝔸) (m : W) (a : (St 𝔸 S X × Views 𝔸) × W) :=
    PRelab f hf a.1.1 c.1 ∧ a.1.2 = c.2 ∧ a.2 = m
  let F (a : (St 𝔸 S X × Views 𝔸) × W) := supp (𝔸 := 𝔸) a.1.1
  have next : ∀ c m a B c' m', P c m a → RPoolStep M c m B c' m' → Disjoint B (F a) →
      ∃ a', Next (M.restrict f.withView) a B a' ∧ P c' m' a' := by
    rintro ⟨t,v⟩ m ⟨⟨s,v'⟩,u⟩ B c' m' ⟨hr,rfl,rfl⟩ ht hd
    obtain ⟨s', hs, hr'⟩ := (step_back_iff hr ht).mpr hd
    exact ⟨((s', c'.2), m'), hs, hr', rfl, rfl⟩
  have start : P (τ, 𝒱) w ((σ, 𝒱), w) := ⟨h, rfl, rfl⟩
  obtain ⟨C, y, v, t, a, path, ⟨hr, hv, hm⟩, hy, eq⟩ :=
    RPoolExitsV.chain hE P F (Next (M.restrict f.withView)) next hs start
  refine ⟨C, y, _, _, finish path (hr.done_iff.mpr hy), ?_⟩
  rwa [hv, hm]

private theorem faults_back (hE : M.Equivariant) (h : PRelab f hf σ τ)
    (hb : RPoolFaults M (τ, 𝒱) w) : RPoolFaults (M.restrict f.withView) (σ, 𝒱) w := by
  obtain ⟨n, hn⟩ := hb.faultsIn
  clear hb
  induction n generalizing σ τ 𝒱 w with
  | zero => exact ⟨_, _, .refl _ _, h.fault_iff.mp hn⟩
  | succ n ih =>
    obtain ⟨B, ⟨t,v⟩, m, hs, hd, rest⟩ := RPoolFaultsIn.avoid hE hn (supp σ)
    obtain ⟨s, ht, hr⟩ := (step_back_iff h hs).mpr hd
    obtain ⟨z, u, path, hz⟩ := ih hr rest
    exact ⟨z, u, .step ht path, hz⟩

private theorem deadlocks_back (hE : M.Equivariant) (h : PRelab f hf σ τ)
    (hb : RPoolDeadlocks9BA M (τ, 𝒱) w) : RPoolDeadlocks9BA (M.restrict f.withView) (σ, 𝒱) w := by
  obtain ⟨n, hn⟩ := hb.deadlocksIn
  clear hb
  induction n generalizing σ τ 𝒱 w with
  | zero => exact ⟨_, _, .refl _ _, h.stuck_iff.mp hn⟩
  | succ n ih =>
    obtain ⟨B, ⟨t,v⟩, m, hs, hd, rest⟩ := RPoolDeadlocksIn.avoid hE hn (supp σ)
    obtain ⟨s, ht, hr⟩ := (step_back_iff h hs).mpr hd
    obtain ⟨z, u, path, hz⟩ := ih hr rest
    exact ⟨z, u, .step ht path, hz⟩

private theorem diverges_back (hE : M.Equivariant) (h : PRelab f hf σ τ)
    (hi : RPoolDiverges M (τ, 𝒱) w) : RPoolDiverges (M.restrict f.withView) (σ, 𝒱) w := by
  refine ⟨fun c m => ∃ t, PRelab f hf c.1 t ∧ RPoolDiverges M (t, c.2) m, ⟨τ, h, hi⟩, ?_⟩
  rintro ⟨s,v⟩ m ⟨t, hr, hd⟩
  rcases RPoolDiverges.step_avoid hE hd (supp s) with ⟨i, ht⟩ | ⟨B, ⟨t',v'⟩, m', hs, hn, rest⟩
  · obtain ⟨_, hs, e⟩ := hr.left ht
    exact .inl ⟨i, hs.trans (congrArg some (Tree.relabel₀_eq_bot.mp e.symm))⟩
  · obtain ⟨s', ht, hr'⟩ := (step_back_iff hr hs).mpr hn
    exact .inr ⟨B, (s', v'), m', ht, t', hr', rest⟩

/-- Agreement from arbitrary views and memory. Replies are bijective.
Action kinds and arguments may merge, and the pools need not be safe. -/
theorem scheduled (hE : M.Equivariant) (h : PRelab f hf σ τ) :
    Agrees (M.restrict f.withView) M σ τ := by
  refine ⟨fun _ _ _ => ⟨?_, exit_back hE h⟩, fun _ _ => ⟨?_, faults_back hE h⟩,
    fun _ _ => ⟨h.diverges_right, diverges_back hE h⟩, fun _ _ => ⟨?_, deadlocks_back hE h⟩⟩
  · rintro ⟨B, x, V, m, hs, rfl⟩
    exact ⟨B, x, V, m, PRelab.exitsV_right hs τ h, rfl⟩
  · rintro ⟨⟨s, v⟩, m, hs, hb⟩
    obtain ⟨t, ht, h'⟩ := PRelab.reaches_right hs τ h
    exact ⟨(t, v), m, ht, h'.fault_iff.mpr hb⟩
  · rintro ⟨⟨s, v⟩, m, hs, hb⟩
    obtain ⟨t, ht, h'⟩ := PRelab.reaches_right hs τ h
    exact ⟨(t, v), m, ht, h'.stuck_iff.mpr hb⟩

end SSA.SignatureRestriction.Viewed.Proofs
