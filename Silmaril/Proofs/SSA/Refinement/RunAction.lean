module

public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts
public import Silmaril.SSA.Krishnaswami9BA.Conc.Step.Thms

/-! SC action and observation clauses for Neel Krishnaswami's run validity. -/

public section

namespace SSA.Refinement.RunAction.Proofs

open Nom Ref RunValidity.Bridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)
include he hw hi hl

theorem bind_at {k l : S.LTy} {Mid : PostL T k} {Post : PostL T l}
    {s : Finset A} {Pre : Set (LPart A W T.Fml)} {c : T.Tr (I.lab k)}
    {d : I.lab k → T.Tr (I.lab l)} (hd : FunSupports (↑s : Set A) d)
    (first : (scPart T).ValidAt Mid s c Pre)
    (next : ∀ x, (livePart T).ValidAt Post (s ∪ supp x) (d x) (Mid x)) :
    (livePart T).ValidAt Post s (Tree.bind c d) Pre := by
  intro q hq D hs hk
  have safe : SafeP Mid D c q := first q hq D hs hk
  have start := Machine.SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl)
    (fun _ _ _ => Set.Subset.rfl) safe
  refine RunBind.bind hw (ModelD16.mt_persAct hl hw) (ModelD16.mt_equivariant he)
    (ModelD16.mt_noInvent hi hw) T.sem_smul (hd.mono hs) start ?_
  rintro B x r more hx hr ⟨O, hO⟩
  have h := next x (r, q.2.set O) hO B (Finset.union_subset (hs.trans more) hx) hr
  change Pool.ValidRuns I.Mt T.sem (fun _ => postP Post (q.2.set O)) (fun _ => ∅) B (d x) r at h
  rwa [postP_set] at h

theorem opAt {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) :
    (livePart T).OpAt sp fr := by
  intro Γ l Post v e F γ d hd next
  let Mid : PostL T (.arr (S.etrg f)) := fun x =>
    {q | (fr → Disjoint (supp (𝔸 := A) x) (supp γ)) ∧
      q ∈ ((liftAD16 T (sp.postAt v e)).star F.wk).sat (γ, x)}
  refine bind_at he hw hi hl (Mid := Mid) hd ?_ ?_
  · have first := scPart_opAt (T := T) he hw hi hl sp hsp (Post := Mid)
      v e (F := F) (γ := γ) (d := Tree.ret)
      (fun π _ x => Tree.smul_ret π x) fun x fresh q hq D hs hk =>
        scPart_ret (Finset.union_subset_right ((supp_consD16 γ x) ▸ hs)) hk ⟨fresh, hq⟩
    rwa [Tree.bind_ret] at first
  · intro x q hq D hs hk
    exact next x hq.1 q hq.2 D ((supp_consD16 γ x).symm ▸ hs) hk

theorem exchange {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr)
    {Γ : Ctx S} {l : S.LTy} {Post : PostL T l}
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
    {F : CAssnD16 T Γ} {F' : CAssnD16 T (S.etrg f :: Γ)}
    {γ : I.env Γ} {d : I.ty (S.etrg f) → T.Tr (I.lab l)}
    (hd : FunSupports (↑(supp (𝔸 := A) γ) : Set A) d)
    (keep : ∀ x, F.sat γ ⊆ F'.sat (γ, x))
    (next : ∀ x, (fr → Disjoint (supp (𝔸 := A) x) (supp γ)) →
      (livePart T).ValidAt Post (supp ((γ, x) : I.env (S.etrg f :: Γ))) (d x)
        (((liftAD16 T (sp.postAt v e)).star F').sat (γ, x))) :
    (livePart T).ValidAt Post (supp γ)
      (Tree.bind (Tree.thrF (𝔸 := A) (Fml := T.Fml) (I.act f (I.val v γ))) d)
      (((liftAD16 T (sp.preAt v e)).star F).sat γ) := by
  refine opAt he hw hi hl sp hsp v e hd ?_
  rintro x hx q ⟨a, b, ha, hb, hj⟩
  exact next x hx q ⟨a, b, ha, keep x hb, hj⟩

theorem observe : (livePart T).Observe := by
  intro Γ l Post B P F e γ d funP hd next
  let Mid : PostL T (.arr B) := fun x =>
    (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e)).sat (γ, x)
  refine bind_at he hw hi hl (Mid := Mid) hd ?_ ?_
  · have first := scPart_observe (T := T) he hw (Post := Mid)
      (P := P) (F := F) e (γ := γ) (d := Tree.ret) funP
      (fun π _ x => Tree.smul_ret π x) fun x q hq D hs hk =>
        scPart_ret (Finset.union_subset_right ((supp_consD16 γ x) ▸ hs)) hk hq
    rwa [Tree.bind_ret] at first
  · intro x q hq D hs hk
    exact next x q hq D ((supp_consD16 γ x).symm ▸ hs) hk

end SSA.Refinement.RunAction.Proofs
