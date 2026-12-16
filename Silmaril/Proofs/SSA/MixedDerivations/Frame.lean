module

public import Silmaril.SSA.MixedDerivations.Control.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F L X Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) (Atomic.CMem 𝔸 F)} {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L}
  {E : XFam 𝔸 S (Atomic.CMem 𝔸 F) L} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {A : Post 𝔸 F L X} {B : Post 𝔸 F L Y} {D s : Finset 𝔸} {o : Obs}
  {c : SSA.Tree (thrSigF 𝔸 L S).R X}

private theorem keep_frame {r f t : Obs} (hj : Join r f t) (O : Finset ℕ) :
    ∃ O', Join (r.set O) f (t.set O') := by
  rcases Obs.join_iff.mp hj with ⟨he, ht⟩ | ⟨he, ht⟩
  · obtain ⟨O', hO'⟩ := f.exists_set
    refine ⟨O', ?_⟩
    rw [he, ht, hO']
    exact Obs.join_none_left _
  · refine ⟨O, ?_⟩
    rw [he, ht]
    exact Obs.join_none_right _

/-- Frame a logical assertion, including its obligation token. The
history supporting the frame stays current as the view grows. -/
theorem held_frame (hg : ViewGrows N) {P R : Set (LPart 𝔸 (State 𝔸 F) L)}
    (h : ∀ q t, (project q, t) ∈ P → Known D V q → Held N sem E A D V c q t)
    (hp : (project p, o) ∈ star P R) (hk : Known D V p) :
    Held N sem E (fun x => star (A x) R) D V c p o := by
  obtain ⟨⟨x, t⟩, ⟨y, u⟩, hx, hy, hj, ho⟩ := hp
  obtain ⟨a, b, hab, rfl, rfl, ha, hb⟩ := split hk hj
  have hs := RSafeX.frame_sem hg (F := fun V => {q | (project q, u) ∈ R ∧ Current V q.1})
    (fun _ _ hV _ hz => ⟨hz.1, hz.2.mono hV⟩) (h a t hx ha) hab ⟨hy, hb.1⟩
  refine hs.conseq ?_ fun _ _ ⟨_, _, _, he, _⟩ => he.elim
  rintro _ _ ⟨a', b', hj', ⟨⟨O, hy'⟩, ca⟩, hf, cb⟩
  obtain ⟨O', ho'⟩ := keep_frame ho O
  exact ⟨⟨O', _, _, hy', hf, project_join hj', ho'⟩, (current_join hj'.1).mpr ⟨ca, cb⟩⟩

end Silmaril.Proofs.SSA.MixedDerivations
