module

public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.MixedDerivations.World.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open Silmaril.SSA.MixedSafety Silmaril.SSA.MixedDerivations
open scoped ProdAlg

variable {𝔸 F X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X]

/-- Hiding the view and projecting histories is well defined on
nominal results, even when the view holds additional names. -/
theorem erase_result {B C : Finset 𝔸} {x y : X} {V U : RA.View 𝔸} {m n : Mem 𝔸}
    (h : Res.mk B (x, V, m) = Res.mk C (y, U, n)) :
    Res.mk B (x, erase m) = Res.mk C (y, erase n) := by
  let f (p : X × RA.View 𝔸 × Mem 𝔸) := (p.1, erase p.2.2)
  have hf : ∀ (π : FinPerm 𝔸) p, f (π • p) = π • f p :=
    fun π p => Prod.ext rfl (erase_smul π p.2.2)
  have he := congrArg (Res.map f hf) h
  simpa only [Res.map_mk] using he

section World
variable {I L : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] [Nominal 𝔸 L]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {P : Post 𝔸 F L X} {D : Finset 𝔸} {vs : Views 𝔸} {s : St 𝔸 (signature 𝔸 F El) X}
  {g z : Atomic.APart 𝔸 F L} {o : Obs}

/-- Recover information about the *physical* final memory. The
main thread owns a subpart of the whole producing this memory.
The original frame still fits in its complement. -/
theorem world_ra_post {B : Finset 𝔸} {x : X} {U : RA.View 𝔸} {n : Mem 𝔸}
    (h : ∃ d, AGoodG El sem app (fun _ => resultSet P o) (fun _ => ∅) g D s vs z.1.1 d z)
    (hx : RPoolExitsV (pool 𝔸 F El) (s, vs) z.1.1 B x U n) :
    ∃ (C : Finset 𝔸) (y : X) (W : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F L),
      Res.mk B (x, U, n) = Res.mk C (y, W, whole.1.1) ∧
      (y, W, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest := by
  obtain ⟨d, hd⟩ := h
  let Aux := Finset 𝔸 × WData 𝔸 (signature 𝔸 F El) (Atomic.CMem 𝔸 F) L X × Atomic.APart 𝔸 F L
  let inv (s : St 𝔸 (signature 𝔸 F El) X × Views 𝔸) m (a : Aux) :=
    AGoodG El sem app (fun _ => resultSet P o) (fun _ => ∅) g a.1 s.1 s.2 m a.2.1 a.2.2
  obtain ⟨C, y, m, s, ⟨D', d', w⟩, _, hg, hs, he⟩ :=
    hx.chain (pool_equivariant El) inv Prod.fst (fun a _ b => a.1 ⊆ b.1)
      (by
        intro _ _ _ _ _ _ h₁ h₂ h₃
        obtain ⟨E, e, p, hE, he⟩ := Good.step Atomic.cmem_w1 (fun _ _ _ => subset_rfl)
          (fun _ _ _ => subset_rfl) h₁ h₂ h₃
        exact ⟨(E, e, p), hE, he⟩) (a := (D, d, z)) hd
  have hm : w.1.1 = m := hg.mem
  obtain ⟨r, hr, hj⟩ := hg.prod.take (thr_mem_wslots.mpr (St.main_mem_threads s.1))
  obtain ⟨q, _, hq⟩ := hr.take (Finset.mem_erase.mpr ⟨by simp, env_mem_wslots⟩)
  exact ⟨C, y, _, _, r, w, hm.symm ▸ he, (hg.done hs).1, hj, q, join_comm hq⟩

/-- Every strong SC exit also satisfies the typed postcondition
on a holding in the final heap beside the original frame. -/
theorem world_sc_post {B : Finset 𝔸} {x : X} {w : Heap 𝔸}
    (h : ∃ d, AGoodG El sem app (fun _ => resultSet P o) (fun _ => ∅) g D s vs z.1.1 d z)
    (hx : (sc 𝔸 F El).PoolExits s (erase z.1.1) B x w) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (p rest whole : Atomic.APart 𝔸 F L),
      Res.mk B (x, w) = Res.mk C (y, erase whole.1.1) ∧
      (y, U, p) ∈ resultSet P o ∧ Join p rest whole ∧ SSA.Sub g rest := by
  have hn := Silmaril.SSA.MixedSafety.not_faults (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) h.choose_spec
  obtain ⟨C, y, U, n, hr, eq⟩ := (sc_below F El).exits (sc_equivariant F El) hn hx
  obtain ⟨K, a, W, p, r, t, he, hp⟩ := world_ra_post h hr
  exact ⟨K, a, W, p, r, t, eq.trans (erase_result he), hp⟩

end World

variable {S : Sig} {I : SSA.Guarded.Ref.Interpretation 𝔸 S (State 𝔸 F)}
  {T : SSA.Guarded.Ref.ThrModel I} {f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)}
  {app : F → Val 𝔸 → T.Fml} {hb : f.RetBij} {P : Post 𝔸 F T.Fml X} {D : Finset 𝔸}
  {V : RA.View 𝔸} {c : T.Tr X} {g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

end Silmaril.Proofs.SSA.MixedSCBounds
