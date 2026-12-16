module

public import Silmaril.Proofs.SSA.EffectResults.Solo
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

public section
universe u
namespace SSA.EffectResults.Proofs
open Nom SepAlg Machine Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {w w' : W} {s s' : St A S X} {B D : Finset A}
variable {F : Type u} [Nominal A F] {t : Tree (thrSigF A F S).R X}

namespace Match

theorem diverges (h : Match M D t s w) (hE : M.Equivariant) :
    M.withSched.Diverges (run s) w ↔ M.Diverges (Tree.cut t) w := by
  constructor
  · intro hd
    refine ⟨fun r v => ∃ d q z, Match M d q z v ∧ Tree.cut q = r ∧ M.withSched.Diverges (run z) v,
      ⟨_, _, _, h, rfl, hd⟩, ?_⟩
    rintro _ _ ⟨d, _, _, hq, rfl, hv⟩
    rcases diverges_run_step hE hv d with hb | ⟨_, _, _, hs, ha, hr⟩
    · exact .inl (hq.bot.mp hb)
    · obtain ⟨_, _, hc, hg⟩ := hq.forward hs ha
      exact .inr ⟨_, _, _, hc, _, _, _, hg, rfl, hr⟩
  · intro hd
    apply diverges_of_poolDiverges hE
    refine ⟨fun z v => ∃ (d : Finset A) (q : Tree (thrSigF A F S).R X), Match M d q z v ∧ M.Diverges (Tree.cut q) v,
      ⟨_, _, h, hd⟩, ?_⟩
    rintro _ _ ⟨d, _, hq, hv⟩
    rcases hv.unfold with hb | ⟨_, _, _, hs, hr⟩
    · exact .inl (hq.bot.mpr hb)
    · obtain ⟨π, hs', ha⟩ := hs.rename hE d
      obtain ⟨_, hs''⟩ := hs'.stepN
      obtain ⟨_, _, hu, hg, eq⟩ := hq.backward hs'' ha
      exact .inr ⟨_, _, _, hu, _, _, hg, eq.symm ▸ hr.smul hE π⟩

private abbrev Config (A F : Type u) (S : ActSig.{u}) (X W : Type u) :=
  Finset A × Tree (thrSigF A F S).R X × W

private def turnCut (M : Machine A S W) (a : Config A F S X W) (B : Finset A)
    (b : Config A F S X W) : Prop :=
  M.Step (Tree.cut a.2.1) a.2.2 B (Tree.cut b.2.1) b.2.2

private theorem chainExit {a b : Config A F S X W} {x : X} (h : Chain (turnCut M) a B b)
    (he : Tree.cut b.2.1 = Tree.ret (.inl x)) :
    M.Exits (Tree.cut a.2.1) a.2.2 B (.inl x) b.2.2 := by
  induction h with
  | refl => rw [he]; exact .ret _ _
  | step hs _ ih => exact .step hs (ih he)

theorem to_cut (h : Match M D t s w) (hE : M.Equivariant) {o : Res A (X × W)}
    (he : M.withSched.ExitsTo (run s) w o) :
    ∃ B x v, M.Exits (Tree.cut t) w B (.inl x) v ∧ o = Res.mk B (x, v) := by
  obtain ⟨_, _, _, hx, rfl⟩ := (exitsTo_run_iff hE).mp he
  let R := fun s w (a : Config A F S X W) => Match M a.1 a.2.1 s w ∧ w = a.2.2
  have hs : ∀ s w a B s' w', R s w a → M.PoolStep s w B s' w' → Disjoint B a.1 →
      ∃ a', turnCut M a B a' ∧ R s' w' a' := by
    rintro _ _ _ _ _ w' ⟨hh, rfl⟩ hu hd
    obtain ⟨D', t', hc, hg⟩ := hh.forward hu hd
    exact ⟨(D', t', w'), hc, hg, rfl⟩
  obtain ⟨B, x, _, _, _, hch, ⟨hg, rfl⟩, hd, eq⟩ :=
    hx.chain hE R Prod.fst (turnCut M) hs (a := (D, t, w)) ⟨h, rfl⟩
  exact ⟨B, x, _, chainExit hch (hg.done.mp hd), eq⟩

private theorem of_av {e : Tree.End A F S X} {r} (he : M.ExitsAv D r w B e w')
    (h : Match M D t s w) (ht : Tree.cut t = r) :
    ∃ x, e = .inl x ∧ M.PoolExits s w B x w' := by
  induction he generalizing s t with
  | ret =>
    obtain ⟨x, rfl, _⟩ := h.ends _ _ _ (ht.symm ▸ SegEnd.ret _ _ _)
    exact ⟨x, rfl, .done (h.done.mpr ht)⟩
  | step hu hd _ ih =>
    obtain ⟨_, _, hs, hg, eq⟩ := h.backward (ht.symm ▸ hu) hd
    obtain ⟨x, hx, he⟩ := ih hg eq
    exact ⟨x, hx, .step hs he⟩

theorem of_cut (h : Match M D t s w) (hE : M.Equivariant) {o : Res A (Tree.End A F S X × W)}
    (he : M.ExitsTo (Tree.cut t) w o) :
    ∃ B x v, M.withSched.Exits (run s) w B x v ∧ o = Res.mk B (Sum.inl x, v) := by
  obtain ⟨_, _, _, hx, rfl⟩ := he
  obtain ⟨B, _, v, hav, eq⟩ := hx.avoiding hE D
  obtain ⟨x, rfl, hu⟩ := of_av hav h rfl
  exact ⟨B, x, v, exits_of_poolExits hu, eq⟩

/-- Restriction and alpha equivalence reflect through the injection of plain results. -/
private theorem untag {x y : X} {C : Finset A}
    (e : Res.mk B ((Sum.inl x : Tree.End A F S X), w) = Res.mk C (.inl y, w')) :
    Res.mk B (x, w) = Res.mk C (y, w') := by
  obtain ⟨π, he, hh⟩ := Res.mk_eq_mk.mp e
  have hx : π • x = y := Sum.inl.inj (congrArg Prod.fst he)
  have hw : π • w = w' := congrArg Prod.snd he
  apply Res.mk_eq_mk.mpr
  refine ⟨π, by rw [← hx, ← hw]; rfl, ?_⟩
  rwa [supp_prod, supp_inl, ← supp_prod] at hh

theorem one (h : Match M D t s w) (hE : M.Equivariant) (hc : M.OneOut (Tree.cut t) w) :
    NoThreads M s w ∧ M.withSched.OneOut (run s) w := by
  obtain ⟨ht, hf⟩ := h.safe_solo hE hc.1
  refine ⟨ht, hf, ?_⟩
  rcases hc.2 with ⟨hd, hn⟩ | ⟨o, he, hd, hu⟩
  · refine .inl ⟨(h.diverges hE).mpr hd, fun _ he => ?_⟩
    obtain ⟨_, _, _, hx, _⟩ := h.to_cut hE he
    exact hn _ ⟨_, _, _, hx, rfl⟩
  · obtain ⟨B, x, v, hex, eq⟩ := h.of_cut hE he
    refine .inr ⟨Res.mk B (x, v), ⟨_, _, _, hex, rfl⟩, mt (h.diverges hE).mp hd, fun _ ho => ?_⟩
    obtain ⟨_, _, _, hx, rfl⟩ := h.to_cut hE ho
    exact untag ((hu _ ⟨_, _, _, hx, rfl⟩).trans eq)

theorem ro (h : Match M D t s w) (hE : M.Equivariant) (hc : M.RoOut (Tree.cut t) w) :
    NoThreads M s w ∧ M.withSched.RoOut (run s) w := by
  obtain ⟨ht, hf, ho⟩ := h.one hE hc.oneOut
  refine ⟨ht, hf, ?_⟩
  rcases ho with hd | ⟨_, he, hd, hu⟩
  · exact .inl hd
  obtain ⟨B, x, v, hx, rfl⟩ := h.to_cut hE he
  have hec : M.ExitsTo (Tree.cut t) w (Res.mk B (Sum.inl x, v)) := ⟨_, _, _, hx, rfl⟩
  rcases hc.2 with ⟨_, hn⟩ | ⟨e, _, _, heq⟩
  · exact (hn _ hec).elim
  have eq := heq _ hec
  obtain ⟨π, hh, _⟩ := Res.mk_eq_mk.mp eq
  have ey : Sum.inl (π • x) = e := congrArg Prod.fst hh
  rw [← ey] at eq
  have ez := untag eq
  exact .inr ⟨_, ez ▸ he, hd, fun _ hv => (hu _ hv).trans ez⟩

end Match

end
end SSA.EffectResults.Proofs
