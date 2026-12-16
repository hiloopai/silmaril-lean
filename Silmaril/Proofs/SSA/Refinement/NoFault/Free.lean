module

public import Silmaril.SSA.Refinement.NoFault.Defs

/-! Domain and observation laws for Neel Krishnaswami's SC order.
Independent Silmaril proofs for *ssa-v2*, `notes/concurrent/refinement.md` §§4.5, 4.11. -/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d e : Tree (thrSigF A F S).R X} {p : Part A W F}
  {L K : Set (Tree (thrSigF A F S).R X)}
variable {E : Pool.Env A W F X} {q : E.Q} {σ : Cfg A S W F X}
  {u v : Finset A × Cfg A S W F X × E.Q}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem coind {I : Finset A × Cfg A S W F X × E.Q → Prop} (hu : I u)
    (safe : ∀ v, I v → ¬ LocalFault M sem v.1 v.2.1)
    (stable : ∀ v w, I v → (sys M sem E).tr v w → I w) : Free M sem E u := by
  intro v hr
  apply safe v
  induction hr with
  | refl => exact hu
  | tail _ h ih => exact stable _ _ ih h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem halt (h : Free M sem E (D, σ, q)) (H : E.Q → Prop) (b : Bool) :
    Free M sem (E.halt H) (D, σ, (q, b)) := by
  intro v hr
  obtain ⟨_, run, rfl⟩ := (halt_sim H).reach rfl hr
  exact h _ run

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem local_anti (hd : s ⊆ D) (hf : LocalFault M sem D σ) :
    LocalFault M sem s σ := by
  obtain ⟨t, c, p, ht, ⟨k, v⟩, κ, hc, hn⟩ := hf
  refine ⟨t, c, p, ht, ⟨k, v⟩, κ, hc, fun hp => hn ?_⟩
  cases k with
  | inr k => cases k <;> exact hp
  | inl k =>
    rintro ⟨g, w, hj, bad | ⟨B, b, w', step, dis, no⟩⟩
    · exact hp ⟨g, w, hj, .inl bad⟩
    · exact hp ⟨g, w, hj, .inr ⟨B, b, w', step, dis.mono_right hd, no⟩⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem more (h : Free M sem E (s, σ, q)) (hd : s ⊆ D) : Free M sem E (D, σ, q) := by
  intro v hr hf
  obtain ⟨v', run, sub, eq⟩ := fewer_sim.reach (u := (D, σ, q)) (v := (s, σ, q)) ⟨hd, rfl⟩ hr
  apply h _ run
  rw [eq]
  exact local_anti sub hf

theorem good_free (hg : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) : Free M sem E u := by
  intro v hr hf
  have h := GoodRev.reach hr hg
  rcases (localFault_iff h.fits).mp hf with bad | ⟨t, k, a, κ, p, ht, bad⟩
  · exact h.not_fault bad
  · apply not_actionFault_iff.mpr ?_ bad
    intro g w hj
    obtain ⟨step, each⟩ := (h.safe _ _ _ ht).unfold.base k a κ rfl g w hj
    refine ⟨step, fun B b w' act fresh => ?_⟩
    obtain ⟨r, kept, _⟩ := each B b w' act fresh
    exact ⟨r, kept⟩

theorem of_safe (h : M.SafeDRev sem (fun _ => Set.univ) Sp s c p) :
    Domain M sem Sp s c p := by
  refine ⟨h.supports, ?_⟩
  intro E _ B q t T o hd _ ho hf
  exact good_free (good_one_of_safeDRev h hd ho hf)

theorem of_original (h : M.SafeD sem (fun _ => Set.univ) Sp s c p) :
    Domain M sem Sp s c p := by
  refine ⟨h.supports, ?_⟩
  intro E _ B q t T o hd _ ho hf v hr
  exact goodQ_not_localFault (Good.reach hr (good_one_of_safeD h hd ho hf))

end SSA.Refinement.NoFault.Proofs
