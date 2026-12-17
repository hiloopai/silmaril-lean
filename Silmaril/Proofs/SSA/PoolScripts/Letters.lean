module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Mathlib.Tactic.Choose
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Schedule

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

/-- An unchanged sibling outbox passes the label through. Otherwise the
difference of the two outboxes determines the unique returned entry. -/
private def Restores (σ τ : Cfg A S W F X) (localLabel original : MvLbl A W F X) : Prop :=
  (σ.out = τ.out ∧ original = localLabel) ∨
  ∃ a x r, σ.out.val a = some (x, r) ∧ τ.out = σ.out.erase a ∧
    original = .cont a x r (σ.tok.val a)

variable {a b : PoolTraces.Letter E} {x y : Side S E} {B N : Finset A} {l : MvLbl A W F X}

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem unique {σ τ : Cfg A S W F X} {l₁ l₂ : MvLbl A W F X}
    (h : Restores σ τ l l₁) (h' : Restores σ τ l l₂) : l₁ = l₂ := by
  rcases h with ⟨he, rfl⟩ | ⟨a, x, p, ha, he, rfl⟩ <;>
    rcases h' with ⟨hf, rfl⟩ | ⟨b, y, r, hb, hf, rfl⟩
  · rfl
  · rw [he, hf, FMap.val_erase_self] at hb
    cases hb
  · rw [hf, he, FMap.val_erase_self] at ha
    cases ha
  · have eq : a = b := by
      by_contra hn
      have ee := congrArg (fun m => m.val a) (he.symm.trans hf)
      rw [FMap.val_erase_self, FMap.val_erase_of_ne _ hn, ha] at ee
      cases ee
    subst b
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
    rfl

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem restores {x y : Side S (gate E (some a))}
    (h : BsEnv sem (gate E (some a)) x B N l a.mark y) :
    a.src = x.2.2 ∧ a.dst = y.2.2 ∧ a.made = B ∧ a.learnt = N ∧ Restores x.1 y.1 l a.label := by
  cases h with
  | env mv _ _ _ =>
    obtain ⟨a', eq, hs, hB, hN, hl, _, hd⟩ := mv
    obtain rfl := Option.some.inj eq
    exact ⟨hs.symm, hd.symm, hB.symm, hN.symm, .inl ⟨rfl, hl.symm⟩⟩
  | take mv hout _ _ _ =>
    obtain ⟨a', eq, hs, hB, hN, hl, _, hd⟩ := mv
    obtain rfl := Option.some.inj eq
    exact ⟨hs.symm, hd.symm, hB.symm, hN.symm, .inr ⟨_, _, _, hout, rfl, hl.symm⟩⟩

omit [Infinite A] in
private theorem rename_restore {σ τ : Cfg A S W F X} {k : MvLbl A W F X}
    (h : Restores σ τ l k) (π : FinPerm A) :
    Restores (π • σ) (π • τ) (π • l) (π • k) := by
  rcases h with ⟨eq, rfl⟩ | ⟨a, x, p, ha, he, rfl⟩
  · exact .inl ⟨by rw [Cfg.smul_out, Cfg.smul_out, eq], rfl⟩
  · refine .inr ⟨π a, π • x, π • p, FMap.smul_val_of_some π ha, ?_, ?_⟩
    · rw [Cfg.smul_out, Cfg.smul_out, he, FMap.smul_erase]
    · rw [MvLbl.smul_cont, Cfg.smul_tok_val]

omit [Nominal A X] in
private theorem prescribe_one (h : Source M sem E x e y) :
    ∃ a : Option (PoolTraces.Letter E), e.outside = a.map PoolTraces.Letter.mark ∧
      Source M sem (gate E a) x e y := by
  obtain ⟨B, N, l, mark⟩ := e
  cases mark with
  | none =>
    cases h with
    | mk st hg => exact ⟨none, rfl, .mk st hg⟩
  | some b =>
    cases h with
    | env mv hn ho hg =>
      let a : PoolTraces.Letter E := ⟨_, _, _, _, b, _, mv⟩
      exact ⟨some a, rfl, .env ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hn ho hg⟩
    | take mv ht hr hj hg =>
      let a : PoolTraces.Letter E := ⟨_, _, _, _, b, _, mv⟩
      exact ⟨some a, rfl, .take ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ht hr hj hg⟩

omit [Nominal A X] in
theorem prescribe (h : Backing M sem E w q) : ∃ events, Prescribed M sem E w q events := by
  have get : ∀ i, ∃ e, w.active i → (w.line i).outside = e.map PoolTraces.Letter.mark ∧
      Source M sem (gate E e) (q i) (w.line i) (q (i+1)) := by
    intro i
    by_cases hi : w.active i
    · obtain ⟨e, h⟩ := prescribe_one (h.source i hi)
      exact ⟨e, fun _ => h⟩
    · exact ⟨none, fun h => (hi h).elim⟩
  choose f hf using get
  exact ⟨f, hf⟩

variable [MulAction (FinPerm A) E.Q]

/-- Recover the same visible outside data under two permutations that
agree on the projected event and the side endpoints. Learnt sets may differ. -/
theorem ambient_agrees {x y : Side S E}
    (h : BsEnv sem (gate E (some a)) x B N l a.mark y)
    (src : π • x = ρ • x) (dst : π • y = ρ • y)
    (made : B.map π.toEmbedding = B.map ρ.toEmbedding) (label : π • l = ρ • l) :
    π • a.src = ρ • a.src ∧ π • a.dst = ρ • a.dst ∧
      a.made.map π.toEmbedding = a.made.map ρ.toEmbedding ∧ π • a.label = ρ • a.label := by
  obtain ⟨hs, hd, hm, _, hl⟩ := restores h
  rw [hs, hd, hm]
  refine ⟨congrArg (·.2.2) src, congrArg (·.2.2) dst, made, ?_⟩
  have hπ := rename_restore hl π
  have hsrc : π • x.1 = ρ • x.1 := congrArg Prod.fst src
  have hdst : π • y.1 = ρ • y.1 := congrArg Prod.fst dst
  rw [hsrc, hdst, label] at hπ
  exact unique hπ (rename_restore hl ρ)


private theorem image_one {a b : Option (PoolTraces.Letter E)}
    (ha : e.outside = a.map PoolTraces.Letter.mark ∧ Source M sem (gate E a) x e y)
    (hb : e.outside = b.map PoolTraces.Letter.mark ∧
      Source M sem (gate E b) (π • x) (e.rename π) (π • y)) : Image π a b := by
  have eq := hb.1.symm.trans ha.1
  cases a <;> cases b
  · trivial
  · cases eq
  · cases eq
  · rename_i a b
    obtain ⟨mark, h⟩ := ha
    obtain ⟨mark', h'⟩ := hb
    unfold Source at h h'
    rw [mark] at h
    simp only [Line.rename, mark'] at h'
    obtain ⟨asrc, adst, am, an, al⟩ := restores h
    obtain ⟨bsrc, bdst, bm, bn, bl⟩ := restores h'
    exact ⟨asrc.symm ▸ bsrc, adst.symm ▸ bdst, Option.some.inj eq,
      am.symm ▸ bm, an.symm ▸ bn, unique bl (rename_restore al π)⟩

theorem image_trace {events events' : ℕ → Option (PoolTraces.Letter E)}
    (a : Prescribed M sem E w q events)
    (b : Prescribed M sem E (w.relabel ps) (fun i => ps i • q i) events')
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i) (hi : w.active i) :
    Image (ps (i+1)) (events i) (events' i) := by
  have h := b i hi
  dsimp only [Script.relabel] at h
  rw [sync i hi] at h
  exact image_one (a i hi) h

theorem unique_trace {events events' : ℕ → Option (PoolTraces.Letter E)}
    (h : Prescribed M sem E w q events) (h' : Prescribed M sem E w q events')
    (hi : w.active i) : events i = events' i := by
  have a : Image (1 : FinPerm A) (events i) (events' i) :=
    image_one (h i hi) (by simpa only [one_smul, line_id] using h' i hi)
  cases aa : events i <;> cases bb : events' i <;> rw [aa, bb] at a
  · exact a.elim
  · exact a.elim
  · rename_i x y
    cases x
    cases y
    simp only [Image, one_smul, map_id] at a
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := a
    rfl

theorem replay_trace (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (back : Backing M sem E w q)
    {events : ℕ → Option (PoolTraces.Letter E)} (trace : Prescribed M sem E w q events)
    (hp : Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps)
    (sync : ∀ i, w.active i → ps i • q i = ps (i+1) • q i)
    {u₀ : Whole S E} (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ (us : ℕ → Whole S E) (events' : ℕ → Option (PoolTraces.Letter E)), us 0 = u₀ ∧
      ∀ i, (∀ j < i, w.active j) → JRel sem E (us i) ((xs i).withEnv (ps i • q i)) ∧
        (w.active i → Image (ps (i+1)) (events i) (events' i) ∧
          ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (events' i) (us (i+1))) := by
  have h := relabel he hf hen back hp sync
  obtain ⟨events', htrace⟩ := prescribe h.toBacking
  have init : JRel sem E u₀ ((xs 0).withEnv (ps 0 • q 0)) := by
    rw [hp.start, one_smul]
    exact hj
  obtain ⟨us, h₀, run⟩ := stitch_trace hw hm h htrace init
  refine ⟨us, events', h₀, fun i hi => ?_⟩
  obtain ⟨rel, step⟩ := run i hi
  exact ⟨rel, fun hk => ⟨image_trace trace htrace sync hk, step hk⟩⟩

end SSA.PoolScripts.Proofs
