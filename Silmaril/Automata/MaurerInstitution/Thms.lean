module

public import Silmaril.Automata.MaurerInstitution.Defs
import Silmaril.Proofs.Automata.MaurerInstitution.Words

/-! Word semantics, strict Hoare reasoning, and institutions indexed by the
type of observations. Model categories are discrete. -/

@[expose] public section

namespace Silmaril.Automata.MaurerInstitution

open CategoryTheory Silmaril.Semantics
open Silmaril.Logic.Institution (Room Corridor)

variable {A B C : Sig} {R T : Type}

namespace Model

theorem run_fst (M : Model R A) (w : List A.base.Lb) (s : M.S) :
    (M.run w s).map Prod.fst = MaurerWP.run M.step w s :=
  Proofs.Automata.MaurerInstitution.run_fst M w s

theorem run_none_iff (M : Model R A) (w : List A.base.Lb) (s : M.S) :
    M.run w s = none ↔ MaurerWP.run M.step w s = none := by
  simp [← M.run_fst]

theorem run_reduct (f : A ⟶ B) (M : Model R B) (w : List A.base.Lb) (s : M.S) :
    (M.reduct f).run w s = M.run (w.map f.base.lb) s :=
  Proofs.Automata.MaurerInstitution.run_reduct f M w s

theorem run_observe (g : T → R) (M : Model T A) (w : List A.base.Lb) (s : M.S) :
    (M.observe g).run w s = (M.run w s).map (fun z => (z.1, z.2.map g)) :=
  Proofs.Automata.MaurerInstitution.run_observe g M w s

theorem run_mono (M : Model R A) {n : MaurerWP.Model A.base.Lb M.S}
    (h : MaurerWP.Submodel M.step n) {w s z} (r : M.run w s = some z) :
    ({ M with step := n } : Model R A).run w s = some z :=
  Proofs.Automata.MaurerInstitution.run_mono M h w s z r

theorem run_append (M : Model R A) {v w s t u xs ys}
    (h : M.run v s = some (t, xs)) (k : M.run w t = some (u, ys)) :
    M.run (v ++ w) s = some (u, xs ++ ys) :=
  Proofs.Automata.MaurerInstitution.run_append M v w s t u xs ys h k

theorem graph_reduct (f : A ⟶ B) (M : Model R B) :
    (M.reduct f).graph = M.graph.reduct f.base := rfl

end Model

theorem sat_triple_iff (M : Model R A) (p w q) :
    Sat M (.triple p w q) ↔ ∀ s, M.pred p s → MaurerWP.wp M.step w (M.pred q) s := by
  simp [Sat, Sen.triple, MaurerWP.wp, ← M.run_fst, Option.map_eq_some_iff, Prod.exists]

theorem sat_exact_iff (M : Model R A) (p w rs q) :
    Sat M (.exact p w rs q) ↔
      ∀ s, M.pred p s → ∃ t, M.run w s = some (t, rs) ∧ M.pred q t := by
  simp [Sat, Sen.exact]

/-- Even a test accepting every trace fails when one allowed input encounters UB. -/
theorem not_sat_of_ub (M : Model R A) {p w k q s} (hp : M.pred p s)
    (h : MaurerWP.run M.step w s = none) : ¬ Sat M (.check p w k q) := by
  intro hs
  obtain ⟨_, _, hr, _⟩ := hs s hp
  rw [(M.run_none_iff w s).mpr h] at hr; cases hr

/-- With readout and predicate interpretations fixed, every strict specification
survives defining more transitions. Negated LTS sentences need not survive. -/
theorem sat_check_mono (M : Model R A) {n : MaurerWP.Model A.base.Lb M.S}
    (h : MaurerWP.Submodel M.step n) {p w k q} (hs : Sat M (.check p w k q)) :
    Sat { M with step := n } (.check p w k q) := by
  intro s hp
  obtain ⟨t, rs, r, hk, hq⟩ := hs s hp
  exact ⟨t, rs, M.run_mono h r, hk, hq⟩

theorem Sen.map_id (φ : Sen R A) : φ.map (𝟙 A) = φ := by
  cases φ with
  | lts ψ => exact congrArg Sen.lts ψ.map_id
  | check p w k q => exact congrArg (fun v => Sen.check p v k q) (List.map_id w)

theorem Sen.map_comp (f : A ⟶ B) (g : B ⟶ C) (φ : Sen R A) :
    φ.map (f ≫ g) = (φ.map f).map g := by
  cases φ with
  | lts ψ => exact congrArg Sen.lts (ψ.map_comp f.base g.base)
  | check => simp only [Sen.map, List.map_map]; rfl

theorem sat_map_iff (f : A ⟶ B) (M : Model R B) (φ : Sen R A) :
    Sat M (φ.map f) ↔ Sat (M.reduct f) φ := by
  cases φ with
  | lts ψ => exact Inst.sat_map_iff f.base M.graph ψ
  | check => simp only [Sen.map, Sat, Model.run_reduct]; rfl

theorem sat_pull_iff (g : T → R) (M : Model T A) (φ : Sen R A) :
    Sat M (φ.pull g) ↔ Sat (M.observe g) φ :=
  Proofs.Automata.MaurerInstitution.sat_pull g M φ

def room (R : Type) (A : Sig) : Room.{0, 1, 1} :=
  ⟨Sen R A, Cat.of (Discrete (Model R A)), fun M φ => Sat M.as φ⟩

def corridor (R : Type) (f : A ⟶ B) : Corridor (room R A) (room R B) :=
  ⟨Sen.map f, Discrete.functor fun (M : Model R B) => Discrete.mk (M.reduct f),
    fun M φ => sat_map_iff f M.as φ⟩

/-- Unit records no reply data. Bool records each named action's Boolean reply. -/
def institution (R : Type) : Logic.Institution.Inst where
  Sign := Sig
  I :=
    { obj := room R
      map := corridor R
      map_id _ := Room.hom_ext (funext Sen.map_id)
        (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
          @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
      map_comp f g := Room.hom_ext (funext (Sen.map_comp f g))
        (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
          @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)) }

/-- Bundle the existing relational machine institution for the bridge. -/
def ltsInstitution : Logic.Institution.Inst := ⟨Inst.Sig, Inst.inst⟩

/-- Models go to their graphs and LTS sentences travel back unchanged. -/
def toLTS (R : Type) : Logic.Institution.Inst.Hom (institution R) ltsInstitution where
  Φ := Sig.forget
  η :=
    { app A := ⟨Sen.lts, Discrete.functor fun (M : Model R A) => Discrete.mk M.graph,
        fun _ _ => Iff.rfl⟩
      naturality _ _ _ := Room.hom_ext rfl
        (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
          @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)) }

/-- An observation map translates specifications in the opposite direction.
For example, Bool → Unit embeds state-only reasoning into action reasoning. -/
def observations (g : T → R) : Logic.Institution.Inst.CoHom (institution R) (institution T) where
  Φ := 𝟭 Sig
  ρ :=
    { app A := ⟨Sen.pull g, Discrete.functor fun (M : Model T A) => Discrete.mk (M.observe g),
        fun M φ => sat_pull_iff g M.as φ⟩
      naturality _ _ _ := Room.hom_ext (funext fun φ => by cases φ <;> rfl)
        (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
          @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)) }

end Silmaril.Automata.MaurerInstitution
