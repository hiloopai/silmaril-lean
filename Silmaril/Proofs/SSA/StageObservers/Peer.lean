module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms

/-! Peer steps in Neel Krishnaswami's split for resumption.
The proof adapts the two non-return cases of his `resume_split_sound`.
See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Real)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

namespace Proofs

variable {Z : Type u} [Nominal 𝔸 Z] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {u u' : Full S E} {v : Real S E Z}

-- Validity of the raw round rules out a peer at a return. The merged
-- peer's step thus splits into one step, without starting a continuation.
private theorem split_peer (hw : NomSepAlg.W1 𝔸 W)
    (rel : FRelOf sem E (Sound M sem E) d u v)
    (valid : Valid M sem (E.resume M sem d fun _ => False) Q Sp t v)
    (hs : PeerStep M sem E t u u') :
    ∃ v', (W3r M sem E d).joined.step v v' ∧ FRelOf sem E (Sound M sem E) d u' v' := by
  obtain ⟨L, r, w, g, q'⟩ := v
  obtain ⟨ρ, bodies, joined, sub, bound, sound, keys⟩ := rel
  cases hs with
  | @mk D σ σ' q i B N z other fit step fresh =>
    cases joined with
    | mk sides prod _ _ rest =>
      have fd := fresh.mono_right (Finset.union_subset (bound z fit) Finset.subset_union_right)
      have same : L ∪ N ∪ supp z.1 = D ∪ N ∪ supp z.1 := by
        ext j
        have small := @sub j
        have large : j ∈ L → j ∈ D ∪ supp z.1 := fun h => bound z fit h
        simp only [Finset.mem_union] at large ⊢
        tauto
      have snd := sound.step (EStep.mk fit step fresh)
      have fits := step.fits ⟨z, fit⟩
      have mono : L ⊆ L ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
      obtain ⟨⟨e, p⟩, hit⟩ := FMap.mem_dom_iff.mp step.mem_pool
      rcases sides.pool.cases hit with ⟨left, _⟩ | ⟨right, _⟩
      · obtain ⟨a, raw, eq⟩ := bodies.thr' left
        have no : ∀ y, a ≠ Tree.ret y := by
          rintro y rfl
          exact other (valid.ret_id raw)
        obtain ⟨ρ', localStep, sides'⟩ := step.split_left sides prod fit left
        obtain ⟨r', rawStep, bodies'⟩ := localStep.rel bodies.flip (fun e' a' _ he ha nb => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans left))
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans raw))
          rw [show e' = Tree.bind a' d from eq] at nb ⊢
          exact (head_cont d (fun h => nb (by rw [h, Tree.bot_bind])) no).flip)
        have rawFit := bodies.fitsAt_iff.mp (sides.fitsAt_left prod fit)
        refine ⟨(L ∪ N ∪ supp z.1, r', w, g, q), .inl (EStep.mk rawFit rawStep fd),
          ρ', bodies'.flip, .mk sides' prod fits subset_rfl (rest.trans mono), ?_, ?_, snd, ?_⟩
        · rw [same]
        · intro _ _; rw [same]; exact Finset.subset_union_left
        · exact rawStep.ids.trans ((Finset.union_subset_union_left keys).trans Finset.subset_union_left)
      · have safe := sound.thread hit
        obtain ⟨r', ρ', w', g', tick, bodies', sides', prod', ids, ids'⟩ :=
          resume_split_b_of hw bodies sides prod fit step right
            (fun k x f h => not_thrFault_step (h ▸ safe.1)) safe.2
            (fresh.mono_right Finset.subset_union_left) fd
        refine ⟨_, .inr tick, ρ', bodies', .mk sides' prod' fits subset_rfl ?_, ?_, ?_, snd,
          ids'.trans (keys.trans mono)⟩
        · exact ids.trans ((Finset.union_subset_union_left rest).trans Finset.subset_union_left)
        · rw [same]
        · intro _ _; rw [same]; exact Finset.subset_union_left

-- A single step of the joined system can read the continuation only
-- when the first pool already has a pending result.
omit [Nominal 𝔸 Z] [Nominal 𝔸 Y] in
private theorem change_step {w : Real S E Z}
    (empty : v.2.1.out.dom = ∅) (edge : (W3r M sem E d).joined.step v w) :
    (W3r M sem E d').joined.step v w := by
  rcases edge with main | side
  · exact .inl main
  right
  cases side with
  | mk fit act mv out fresh =>
    cases act with
    | thr rel th => exact EMove.mk fit (.thr rel th) mv out fresh
    | resume _ _ _ =>
      have hit := FMap.mem_dom_of_eq_some mv.cont_out
      rw [empty] at hit
      exact (Finset.notMem_empty _ hit).elim

/-- Peer steps and all observer moves need no new continuation reading.
The round before binding is valid. Already started rest threads are retained. -/
theorem peer_suffix (hw : NomSepAlg.W1 𝔸 W) (rel : FRelOf sem E (Sound M sem E) d u v)
    (valid : Valid M sem (E.resume M sem d fun _ => False) Q Sp t v)
    (hi : (peers M sem E t).Inf u) :
    (W3r M sem E d').joined.Inf v := by
  let V := { peers M sem E t with bot := fun _ => False }
  let R := fun u v => FRelOf sem E (Sound M sem E) d u v ∧
    Valid M sem (E.resume M sem d fun _ => False) Q Sp t v
  have sim : V.Sim (W3r M sem E d').joined R := by
    refine ⟨?_, ?_, fun _ _ _ h => h.elim⟩
    · rintro _ _ _ ⟨hv, ok⟩ step
      obtain ⟨_, edge, after⟩ := split_peer hw hv ok step
      obtain ⟨_, bodies, _⟩ := hv
      exact ⟨_, change_step bodies.out_empty edge, after, ok.reach (reach_resume_iff.mpr (.step edge))⟩
    · rintro _ _ _ _ ⟨hv, ok⟩ move
      obtain ⟨b, w, edge, flag, after⟩ := (resume_split_sound hw).move _ _ _ _ hv move
      exact ⟨b, w, edge, flag, after, ok.reach (reach_resume_iff.mpr (.move edge))⟩
  exact sim.inf ⟨rel, valid⟩ hi

end Proofs
end SSA.Pool.StageObservers
