module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Judgments

/-! Action and ghost prefixes use the original framed heap test. Locks exchange an invariant for a token. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {γ : (model 𝔸).env Γ} {z : Owned 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

theorem At.bindVal (v : Tm sig .pure Γ A) (h : At γ z (F.sat γ) s) :
    At (Γ := A :: Γ) (γ, (I).val v γ) z ((F.wk.and (Assn.eqTop v)).sat (γ, (I).val v γ)) s :=
  (h.push (knows_val v h.known)).map (fun _ i => ⟨i, ((T).val_eq v γ).symm⟩)

def Pre (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Owned 𝔸) (x : (I).ty A) :=
  At (Γ := A :: Γ) (γ, x) z (R.sat (γ, x))

def Prefix (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Owned 𝔸) (a b : Prop) :=
  Good a b (Pre R γ z) (fun _ => True)

variable {R : CAssn (thr 𝔸) (A :: Γ)} {u : Cmd 𝔸 ((model 𝔸).ty A)} {μ : Mode}
  {r r' : CTm (thr 𝔸) (A :: Γ) l .reg} {ε : Fx}

theorem Prefix.then_ (h : Prefix R γ z (total μ) b s u) (i : Holds (.reg μ L.wk r R ε)) :
    Valid L γ z (total μ) (b ∧ ε.ro) s (seq u fun x => test r (γ, x) ()) :=
  Good.seq (Good.mono h id And.left (fun _ _ => id) (fun _ k _ => k.2))
    (fun x t p => (i (γ, x) z t p).drop)

theorem Prefix.cong (h : Prefix R γ z a b s u) (i : Holds (.eqReg false L.wk r r' R)) :
    Equal L γ z s (seq u fun x => test r (γ, x) ()) (seq u fun x => test r' (γ, x) ()) :=
  ⟨h.safe.seq (fun x t j => (i rfl (γ, x) z t j).drop.1),
   h.safe.cong (fun x t j => (i rfl (γ, x) z t j).2)⟩

theorem At.pair {B} (v : Tm sig .pure Γ (.prod A B)) (h : At γ z (P.sat γ) s) :
    Pre (P.wk.wk.and (Assn.pairTop v)) (γ, ((I).val v γ).1) z ((I).val v γ).2 s := by
  obtain ⟨u, t⟩ := (knows_pair ..).mp (knows_val v h.known)
  exact ((h.push u).push t).map (fun _ j => ⟨j, (T).val_eq v γ⟩)

theorem At.left {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : At γ z (P.sat γ) s) (e : (I).val v γ = .inl y) : Pre (P.wk.and (Assn.inlTop v)) γ z y s := by
  have t := knows_val v h.known
  rw [e] at t
  exact (h.push ((knows_inl ..).mp t)).map (fun _ j => ⟨j, ((T).val_eq v γ).trans e⟩)

theorem At.right {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : At γ z (P.sat γ) s) (e : (I).val v γ = .inr y) : Pre (P.wk.and (Assn.inrTop v)) γ z y s := by
  have t := knows_val v h.known
  rw [e] at t
  exact (h.push ((knows_inr ..).mp t)).map (fun _ j => ⟨j, ((T).val_eq v γ).trans e⟩)

theorem At.jump {U : CAssn T (A :: Γ)} {φ} {v : Tm sig .pure Γ A} (h : At γ z ((U.subst v).sat γ) s) :
    arrive (.arr A U φ) γ z ((I).val v γ) s := by
  refine ⟨knows_val v h.known, ?_⟩
  rw [← (T).val_eq]; exact h

theorem prefix_of_box {v : Box 𝔸} (i : Covers z v) (h : HeapTest.Prefix R γ v a b s u) :
    Prefix R γ z a b s u :=
  h.mono id id (fun _ _ j => ⟨v, i, j⟩) (fun _ _ j => j)

local notation "Sg" => specs 𝔸
variable {H : Assn (model 𝔸) (A :: Γ)} {v : Tm sig .pure Γ A}

theorem action {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (h : At γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix ((liftA T (((Sg).sp o).postAt v e)).star F.wk) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.action v e j)

theorem actionFresh {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (f : (Sg).fresh o) (h : At γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix (((liftA T (((Sg).sp o).postAt v e)).star F.wk).and Assn.fresh) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.actionFresh v e f j)

theorem inhale (h : At γ z (F.sat γ) s) (k : a → H.Avail) :
    Prefix ((liftA T H).star F.wk) γ z a False s (run false (takeIn (H.fam γ))) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.inhale j k)

theorem exhale (h : At γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Determinate) :
    Prefix (F.wk.and (Assn.eqTop v)) γ z a False s (run false (giveOut (H.fam γ))) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.exhale j d)

theorem observe (h : At γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) :
    Prefix (((liftA T (H.subst v)).star F).wk.and (Assn.eqTop v)) γ z a True s (run false (see (H.fam γ))) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.observe j d)

theorem new (h : At γ z (P.sat γ) s) :
    Prefix (A := .base .loc) (P.wk.and Assn.fresh) γ z a False s (run false fresh) := by
  obtain ⟨_, i, j⟩ := h
  exact prefix_of_box i (HeapTest.new j)

private theorem lock_set (v : Tm sig .pure Γ (.base .lck)) (U : FmlIn T Γ) :
    (lockA 1 one_pos (le_refl 1) v U).sat γ = {key ((I).val v γ) (U.at γ)} := by
  ext w
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

theorem destroy {v : Tm sig .pure Γ (.base .lck)} {U : FmlIn T Γ}
    (h : At γ z (((lockA 1 one_pos (le_refl 1) v U).star F).sat γ) s) :
    At γ z ((U.assn.star F).sat γ) s := by
  change At γ z (star _ _) s at h
  rw [lock_set] at h
  exact h.redeem

theorem newlock {U : FmlIn T Γ} (h : At γ z ((U.assn.star F).sat γ) s) :
    Prefix ((lockA 1 one_pos (le_refl 1) (.var .z) U.wk).star F.wk) γ z a False s
      (run false fresh) := by
  apply nonread _ (fun _ => fresh_has s)
  rintro _ y ⟨E, g⟩ ⟨_, i, _, n, rfl, rfl⟩
  have k : s.1.Knows (U.at γ) := fun _ d => h.known (supp_map_subset U.at U.at_smul γ d)
  have q := h.deposit k i n
  change At (Γ := .base .lck :: Γ) (γ, y) z (star _ _) _
  rw [lock_set, Std.val_var_z]
  exact q.push (A := .base .lck) (x := y) ((knows_name y).mpr (n (Finset.mem_singleton_self y)).1)

end SSA.HeapTest.Locks
