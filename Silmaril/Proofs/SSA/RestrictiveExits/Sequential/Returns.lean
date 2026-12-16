module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Transform
public import Silmaril.Proofs.SSA.RestrictiveExits.RelatedSteps

/-! Track fault freedom and exact restoration in the sequential machine. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.Std
open RestrictiveExits.Proofs.Allocation (World match_step)

variable {X : Type} [Nominal 𝔸 X] {start g : Heap 𝔸} {w : World 𝔸}

def tree : {p : S.CTy} → RTm I Γ l p → I.env Γ → I.lab (shape p) → I.T (I.lab l)
  | .reg, r, γ, _ => r.den γ
  | .lab _, t, γ, e => t.den γ e

def Tracks (start : Heap 𝔸) (w : World 𝔸) (c : (model 𝔸).T X) (g : Heap 𝔸) :=
  ∃ h, w.Cells h g ∧ (∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c) ∧
    ¬ (model 𝔸).M.Faults c h ∧ ∀ B x h', (model 𝔸).M.Exits c h B x h' → h' = start

theorem Tracks.ret {x : X} (init : w.Cells start start)
    (run : Tracks start w (Tree.ret x) g) : g = start := by
  obtain ⟨h, cells, _, _, he⟩ := run
  have e : h = start := he _ _ _ (.ret x h)
  subst h
  exact cells.unique init

theorem Tracks.step {f : SEOp} {a b : (model 𝔸).ty (sig.esrc f)}
    {k : (model 𝔸).ty (sig.etrg f) → (model 𝔸).T X}
    (run : Tracks start w (Tree.bind ((model 𝔸).act f a) k) g)
    (arg : w.ty (sig.esrc f) a b) {z y} {q q' d g' : Heap 𝔸}
    (pre : q ∈ ((specs 𝔸).sp f).pre b z)
    (post : q' ∈ ((specs 𝔸).sp f).post b z y) (j : Join q d g) (j' : Join q' d g') :
    ∃ u x, w ≤ u ∧ u.ty (sig.etrg f) x y ∧ Tracks start u (k x) g' := by
  erw [Model.act, actT, Tree.op, Tree.bind_node] at run
  obtain ⟨h, cells, ⟨D, sup⟩, safe, ends⟩ := run
  have ok : (model 𝔸).mach.step ⟨f, a⟩ h ≠ none :=
    fun bad => safe ⟨_, _, _, _, .refl _ _, rfl, bad⟩
  obtain ⟨u, B, x, h', m, ⟨O, hs, hm, hb, hd⟩, fresh, rel, cells'⟩ :=
    match_step f D cells arg ok pre post j j'
  have step : (model 𝔸).M.Step (_root_.SSA.Tree.node (⟨.inl f, a⟩ : (model 𝔸).sig.Act) (fun x => Tree.bind (Tree.ret x) k)) h B (k x) h' :=
    ⟨⟨.inl f, a⟩, _, O, x, rfl, hs, hm, hb, ⟨D, sup, fresh⟩, hd, (Tree.ret_bind _ _).symm⟩
  refine ⟨u, x, m, rel, h', cells', step.fs sup, ?_, fun _ _ _ e => ends _ _ _ (.step step e)⟩
  rintro ⟨_, _, _, _, path, node, fault⟩
  exact safe ⟨_, _, _, _, .step step path, node, fault⟩

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
