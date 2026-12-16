module

public import Silmaril.SSA.SSAClosurePaths.Schedule.Defs

/-!
# Operational transfers of an ordinary SSA program

The machine reads one block from the flat `Ord.Prog` per transition.
Its dominance derivation supplies the variable and label renamings and
tells us which activation to save for entry into each child.
-/

@[expose] public section

namespace SSA.Closure.Paths.Graph

open SSA.Ord

variable {M : Schema} (I : Runtime M) {Γ L : Ctx M.sig}
    {Q : Iface M.sig Γ L} {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}

/-- Lexical addresses of destinations, indexed by their global names.
Saving a group extends the stack. Entering an older group drops newer ones. -/
inductive Bank (I : Runtime M) (Q : Iface M.sig Γ L) (keep : Lab Q.N → Prop)
    (D : Q.KLab keep → Option (Q.KLab keep)) :
    (K : Ctx M.sig) → (∀ ⦃A⦄, Var K A → Q.LabName A) → Type
  | exits : Bank I Q keep D L Q.exitName
  | save {K ν Δ μ} (old : Bank I Q keep D K ν) (C : Ctx M.sig)
      (ch : Ren C Q.N) (hk : ∀ ⦃A⦄ (x : Var C A), keep ⟨A, ch x⟩)
      (sub : ∀ ⦃A⦄ (x : Var C A),
        Q.Der keep D Δ μ (C ++ K) (Q.labName C ch ν) (some ⟨⟨A, ch x⟩, hk x⟩))
      (δ : I.ctx Δ) : Bank I Q keep D (C ++ K) (Q.labName C ch ν)

/-- A block number, the typed scope at its entry and its available labels. -/
inductive PC (I : Runtime M) (Q : Iface M.sig Γ L) (keep : Lab Q.N → Prop)
    (D : Q.KLab keep → Option (Q.KLab keep)) where
  | enter {Δ μ K ν n} (d : Q.Der keep D Δ μ K ν n) (δ : I.ctx (ent (n.map Subtype.val) ++ Δ))
      (s : Bank I Q keep D K ν)

variable {I}

def PC.node : PC I Q keep D → Q.Node
  | .enter (n := n) _ _ _ => n.map Subtype.val

def Bank.lookup : {K : Ctx M.sig} → {ν : ∀ ⦃A⦄, Var K A → Q.LabName A} →
    Bank I Q keep D K ν → Target I K → Target I L ⊕ PC I Q keep D
  | _, _, .exits => Sum.inl
  | _, _, s@(.save old _ _ _ sub δ) =>
      cat (fun | .mk c v => .inr (.enter (sub c) (δ, v) s)) old.lookup

variable (I)

/-- Only the selected arm supplies a successor. Abort cannot send a payload. -/
def target {J : Ctx M.sig} : {Δ : Ctx M.sig} → Tmr M.sig Δ J → I.ctx Δ → Target I J
  | _, .br i a, γ => .mk i (I.model.interpP a.tm γ)
  | _, .case a l r, γ => Sum.elim (fun v => target l (γ, v)) (fun v => target r (γ, v))
      (I.model.interpP a.tm γ)
  | _, .abort a, γ => (I.model.interpP a.tm γ).elim

/-- Execute the actual ordered bindings. Effects branch on successful
replies. An empty reply type yields no completed transfer. -/
def locals : {Δ E J : Ctx M.sig} → Blk M.sig Δ E J → I.ctx Δ → Plan I (I.ctx (ext Δ E))
  | _, _, _, .end_ _, γ => .done γ
  | _, _, _, .let_ a b, γ => let next := locals b; next (γ, I.model.interpP a.tm γ)
  | _, _, _, .pop p a b, γ => let next := locals b; next (γ, I.pop p (I.model.interpP a.tm γ))
  | _, _, _, .eop f a b, γ => .ask ⟨f, I.model.interpP a.tm γ⟩ fun y => let next := locals b; next (γ, y.val)
  | _, _, _, .letpair a b, γ =>
    let v := I.model.interpP a.tm γ
    let next := locals b; next ((γ, v.1), v.2)

/-- Use the original jump interface J. Resolve its selected label by
the derivation's name-preserving map only after running the block. -/
def machine (G : Prog Q) : Machine I (PC I Q keep D) (Target I L)
  | .enter (.dom n C ch hk _ _ _ ρ _ κ _ sub) γ s =>
    let b := (G.blk (n.map Subtype.val)).ren (Ren.id _) (Ren.appLift _ ρ)
    (locals I b γ).bind fun δ =>
      .done ((s.save C ch hk sub δ).lookup ((target I b.tmr δ).map κ))

def start (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ) : PC I Q keep D :=
  .enter d γ .exits

variable {R : M.T} (P : Program M Γ R)

/-- The exact block table and the scope maps retained by erasure. -/
noncomputable def compiled : Machine I (PC I P.strict.blocksIface (fun _ => True) P.strict.par)
    (Target I [R]) := machine I P.ordinary

noncomputable def entry (γ : I.ctx Γ) := start I P.strict.blocksDer γ

end SSA.Closure.Paths.Graph
