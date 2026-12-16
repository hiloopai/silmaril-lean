module

public import Silmaril.SSA.SpawnLaws.Multiple.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

theorem close_collapse {s : STm I Γ l} (h : maySpawn s = false) (γ : I.env Γ) :
    Sched.close (s.den γ) = (collapse s).den γ := by
  rw [collapse_eq s h, Sched.close_lift]

theorem close_seq_lift {A : S.Ty} {a : STm I Γ (.arr A)} (b : STm I (A :: Γ) l)
    (ha : maySpawn a = false) (γ : I.env Γ) :
    Sched.close ((STm.seq a b).den γ) =
      (Sched.close (a.den γ)).bind (fun x => Sched.close (b.den (γ, x))) := by
  simp only [STm.den, collapse_eq a ha, Sched.close_lift, I.sch.seqS_lift]
  exact Tree.bind_assoc _ _ _

theorem close_par_lift {A B : S.Ty} {a : STm I Γ (.arr A)} {b : STm I Γ (.arr B)}
    (k : STm I (B :: A :: Γ) l) (ha : maySpawn a = false) (hb : maySpawn b = false) (γ : I.env Γ) :
    Sched.close ((STm.par a b k).den γ) =
      (I.sch.inter (Sched.close (a.den γ)) (Sched.close (b.den γ))).bind
        (fun p => Sched.close (k.den ((γ, p.1), p.2))) := by
  simp only [STm.den, collapse_eq a ha, collapse_eq b hb, Sched.close_lift, joinP_lift, I.sch.seqS_lift]
  exact Tree.bind_assoc _ _ _

theorem close_iter_lift {A : S.Ty} (v : Tm S .pure Γ A) {a : STm I (A :: Γ) (.prod l (.arr A))}
    (ha : maySpawn a = false) (γ : I.env Γ) :
    Sched.close ((STm.iter v a).den γ) =
      Tree.dagger (fun x => Sched.close (a.den (γ, x))) (I.val v γ) := by
  simp only [STm.den, collapse_eq a ha, iterS_lift, Sched.close_lift]

theorem collapse_noInhale {s : STm I Γ l} (n : Structured s) : NoInhale (collapse s) := by
  induction s with
  | lift => exact n.1
  | spawn _ _ ha hb => exact ⟨(noInhale_ren _ Ren.wk).mpr (hb n.2), ha n.1⟩
  | seq _ _ ha hb => exact ⟨hb n.2.2, ha n.2.1⟩
  | par _ _ _ ha hb hk => exact ⟨ha n.2.2.1, hb n.2.2.2.1, hk n.2.2.2.2⟩
  | case _ _ _ ha hb => exact ⟨ha n.1, hb n.2⟩
  | iter _ _ ha => exact ⟨trivial, ha n.2⟩

theorem local_closed {s : STm I Γ l} (n : Structured s) (γ : I.env Γ) :
    Acts (fun a => GLocal (TyDen I.base) I.mach a ∨ a = I.sch.ch) (Sched.close (s.den γ)) := by
  induction s with
  | lift =>
    rw [STm.den, Sched.close_lift]
    exact local_of_noInhale n.1 n.2 γ
  | spawn a b ha hb =>
    rw [close_spawn_terms]
    exact (Acts.inter I.sch (Or.inr rfl) (ha n.1 γ) (hb n.2 γ)).bind fun _ => Acts.ret _ _
  | seq a b ha hb =>
    rw [close_seq_lift b n.1 γ]
    exact (ha n.2.1 γ).bind fun x => hb n.2.2 (γ, x)
  | par a b k ha hb hk =>
    rw [close_par_lift k n.1 n.2.1 γ]
    exact (Acts.inter I.sch (Or.inr rfl) (ha n.2.2.1 γ) (hb n.2.2.2.1 γ)).bind
      fun p => hk n.2.2.2.2 ((γ, p.1), p.2)
  | case v a b ha hb =>
    simp only [STm.den]
    cases I.val v γ with
    | inl x => exact ha n.1 (γ, x)
    | inr y => exact hb n.2 (γ, y)
  | iter v a ha =>
    rw [close_iter_lift v n.1 γ]
    exact Acts.dagger (fun x => ha n.2 (γ, x)) _

theorem thread_closed {s : STm I Γ l} (n : Structured s) (γ : I.env Γ) :
    Acts I.TAct (Sched.close (s.den γ)) :=
  (local_closed n γ).mono fun _ h => h.imp_left GAct.loc

theorem supports_closed (s : STm I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Sched.close (s.den γ)) :=
  fun π hπ => by rw [Sched.smul_close, s.supports_den γ π hπ]

end Silmaril.SSA.SpawnLaws.Proofs
