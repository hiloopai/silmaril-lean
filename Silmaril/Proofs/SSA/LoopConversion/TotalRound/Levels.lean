module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/-! Compare total certificates in Neel Krishnaswami's revised SC model.
The main thread can start with fewer obligations when its final
lockset is unobserved. Children keep their original certificates. -/

public section
namespace SSA.LoopConversion.TotalRound.Proofs
open Nom SepAlg Machine
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {Q : PostT A W F X} {Sp : PostP A W F} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {p : Part A W F} {m : WithTop ℕ} {O : Finset ℕ}

/-- Forget the main thread's postconditions and relax its level checks.
This certificate is used only to rule out autonomous divergence. -/
theorem relax (cert : M.SafeDTotRev True sem lvl Q Sp D c p m O) :
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ) D c p ⊤ ∅ := by
  let P : SafeRelDT A S W F X := fun _ _ V a r _ H => ∀ U ⊆ H,
    M.SafeDTotRev True sem lvl (fun _ _ => Set.univ) (fun _ _ => Set.univ) V a r ⊤ U
  refine SafeDTotRev.induction (P := P) ?_ cert ∅ (Finset.empty_subset _)
  intro Q Sp V a r m H s U sub
  have lower (n : ℕ) (h : True → Below n m H) : True → Below n ⊤ U :=
    fun t => ⟨lt_of_lt_of_le (h t).1 le_top, fun i hi => (h t).2 i (sub hi)⟩
  apply SafeDTotRev.fold
  refine ⟨s.sup, s.bot, fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v κ eq g w j
    obtain ⟨ok, nb, all⟩ := s.base k v κ eq g w j
    refine ⟨ok, nb, fun B b w' st dis => ?_⟩
    obtain ⟨h', j', _, ih⟩ := all B b w' st dis
    exact ⟨h', j', ih U sub⟩
  · intro f q κ eq
    obtain ⟨pre, pc, pp, mem, j, no, all⟩ := s.fork f q κ eq
    exact ⟨pre, pc, pp, mem, j, no, fun i hi => ⟨(all i hi).1.1, fun _ h => ((all i hi).2 _ h).2 U sub⟩⟩
  · intro i κ eq
    obtain ⟨q, p, j, lt, all⟩ := s.join i κ eq
    exact ⟨q, p, j, lower _ lt, fun _ h _ b => (all _ h _ b).2 U sub⟩
  · intro i κ eq
    obtain ⟨q, p, j, emp, _, ih⟩ := s.detach i κ eq
    exact ⟨q, p, j, emp, ih U sub⟩
  · intro f κ eq
    obtain ⟨pre, x, p, mem, j, no, all⟩ := s.newlock f κ eq
    exact ⟨pre, x, p, mem, j, no, fun _ h _ b => (all _ h _ b).2 U sub⟩
  · intro i κ eq
    obtain ⟨cl, p, held, j, lt, all⟩ := s.acquire i κ eq
    exact ⟨cl, p, held, j, lower _ lt, fun _ h _ _ b d => (all _ h _ _ b d).2 _ (Finset.insert_subset_insert _ sub)⟩
  · intro i κ eq
    obtain ⟨cl, p, x, y, held, pre, j, mem, b, no, all⟩ := s.release i κ eq
    exact ⟨cl, p, x, y, held, pre, j, mem, b, no, fun _ h => (all _ h).2 _ (Finset.erase_subset_erase _ sub)⟩
  intro i κ eq
  obtain ⟨f, p, j, all⟩ := s.destroy i κ eq
  exact ⟨f, p, j, fun _ h _ b => (all _ h _ b).2 U sub⟩

end SSA.LoopConversion.TotalRound.Proofs
