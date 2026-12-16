module

public import Silmaril.Proofs.SSA.RestrictiveExits.Structural

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

open ConcurrentSyntax (Within)

def enabled (F : S.EOp → Prop) : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → Prop
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => enabled F t
  | _, _, _, .lam r | _, _, _, .let_ _ r | _, _, _, .letpair _ r => enabled F r
  | _, _, _, .pair t u | _, _, _, .fix t u | _, _, _, .slet t u | _, _, _, .case _ t u =>
    enabled F t ∧ enabled F u
  | _, _, _, .op f _ r => F f ∧ enabled F r
  | _, _, _, _ => True

theorem enabled_emb {F : S.EOp → Prop} (u : LTm S Γ l p) : enabled F (u.emb T) = Within F u := by
  induction u <;> simp only [LTm.emb, enabled, Within, *]

theorem enabled_ren {F : S.EOp → Prop} {Δ : Ctx S} (u : CTm T Γ l p) (ρ : Ren Γ Δ) :
    enabled F (u.ren ρ) = enabled F u := by
  induction u generalizing Δ <;> simp only [CTm.ren, enabled, *]

inductive Check where
  | off | graded | all

def Check.need : Check → Prop → Prop
  | .off, _ => False
  | .graded, p => p
  | .all, _ => True

variable {c : Check} {a d : Prop}

theorem Check.map (c : Check) (h : a → d) : c.need a → c.need d := by cases c <;> first | exact h | exact id

theorem Check.both (c : Check) : c.need a → c.need d → c.need (a ∧ d) := by
  cases c <;> first | exact And.intro | exact fun h _ => h

def gate (c : Check) (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : Owned T) (a : Prop) :
    Family T (I.lab l) := fun e => {v | v ∈ L.at γ e ∧ (c.need a → v = w ∧ c.need (L.fx e).ro)}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {γ : I.env Γ} {w v : Owned T}

theorem gate_drop {A : S.Ty} (x : I.ty A) :
    gate c L.wk (γ, x) w a = gate c L γ w a := by
  unfold gate; rw [wk_at, LTyR.fx_wk]

theorem gate_down (h : c.need a → c.need d) : gate c L γ w d ≤ gate c L γ w a :=
  fun _ _ ⟨hp, hd⟩ => ⟨hp, hd ∘ h⟩

theorem gate_comp (h : c.need a → v = w ∧ c.need d) : gate c L γ v d ≤ gate c L γ w a :=
  fun _ _ ⟨hp, hd⟩ => ⟨hp, fun n => ⟨(hd (h n).2).1.trans (h n).1, (hd (h n).2).2⟩⟩

theorem gate_narrow {M : LTyR T.parts Γ l} (h : SubD M L) : gate c L γ w a ≤ gate c M γ w a :=
  fun e _ ⟨hp, hd⟩ => ⟨h.sound.1 γ e hp, fun n => ⟨(hd n).1, c.map (h.sound.2 e).1 (hd n).2⟩⟩

theorem gate_seq (δ : Fx) (h : a → d ∧ δ.ro) :
    gate c L γ w d ≤ gate c (L.seq δ) γ w a := by
  rintro e v ⟨hp, hd⟩
  refine ⟨by rwa [LTyR.at_seq], fun n => ?_⟩
  obtain ⟨he, hn⟩ := hd (c.map (fun k => (h k).1) n)
  rw [LTyR.fx_seq_apply]
  exact ⟨he, c.both hn (c.map (fun k => (h k).2) n)⟩

theorem gate_frame {F : CAssn T Γ} {z} (hz : z ∈ F.sat γ) (j : Join w z v) :
    Framed z (gate c L γ w a) (gate c (L.star F) γ v a) := by
  rintro e u t ⟨hp, hd⟩ hj
  refine ⟨by rw [LTyR.at_star]; exact ⟨_, _, hp, hz, hj⟩, fun n => ?_⟩
  obtain ⟨rfl, hn⟩ := hd n
  exact ⟨join_func hj j, by rwa [LTyR.fx_star]⟩

theorem gate_and {F : CAssn T Γ} (hn : c.need a) (hf : w ∈ F.sat γ) :
    gate c L γ w a ≤ gate c (L.and F) γ w a := by
  rintro e v ⟨hp, hd⟩
  obtain ⟨rfl, _⟩ := hd hn
  exact ⟨by rw [LTyR.at_and]; exact ⟨hp, hf⟩, by rwa [LTyR.fx_and]⟩

def Valid (c : Check) (Sg : Specs I) (B : S.Ty) (L : LTyR T.parts Γ l)
    (s : CTm T Γ l (.lab k)) (K : LTyR T.parts Γ k) :=
  ∀ γ e w, w ∈ K.at γ e → w ∈ wp Sg B s γ (gate c L γ w (K.fx e).ro) e

variable {s : CTm T Γ l (.lab k)}

theorem Valid.compose (hs : Valid c Sg B L s K) :
    gate c K γ w a ≤ wp Sg B s γ (gate c L γ w a) :=
  fun e v ⟨hp, hd⟩ => mono s γ (gate_comp hd) e (hs γ e v hp)

theorem Valid.loop {m : S.LTy} {M : LTyR T.parts Γ m} {t : CTm T Γ (.prod k m) (.lab m)}
    (hs : Valid c Sg B L s K) (ht : Valid c Sg B (.prod K M) t M) : Valid c Sg B L (.fix s t) M := by
  intro γ x w hw
  refine ⟨gate c M γ w (M.fx x).ro, ?_, hw, fun n => ⟨rfl, n⟩⟩
  refine ht.compose.trans (mono t γ ?_)
  rintro (e|e)
  · exact hs.compose e
  · exact le_rfl

theorem Valid.variant {m : S.LTy} {O : S.Ty} {M : LTyR T.parts (O :: Γ) m}
    {t : CTm T Γ (.prod k m) (.lab m)} {ρ : T.parts.ty O → T.parts.ty O → Prop} {equi}
    (ht : Valid c Sg B (.prod K.wk (M.lower ρ equi)) t.wk M) :
    Valid c Sg B (.prod K M.ex) t M.ex := by
  intro γ e w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  have h := ht (γ, n) e w hn
  rw [wp_wk] at h
  rw [LTyR.fx_ex]
  refine mono t γ ?_ e h
  rintro (x|x) v ⟨hv, hd⟩
  · exact ⟨by change v ∈ K.wk.at _ _ at hv; rwa [LTyR.at_wk] at hv,
      by change _ → _ ∧ c.need (K.wk.fx x).ro at hd; rwa [LTyR.fx_wk] at hd⟩
  · change v ∈ (M.lower ρ equi).at (γ, n) x at hv
    rw [LTyR.at_lower] at hv
    obtain ⟨j, _, hj⟩ := hv
    change _ → _ ∧ c.need ((M.lower ρ equi).fx x).ro at hd
    rw [LTyR.fx_lower] at hd
    change v ∈ M.ex.at γ x ∧ (_ → _ ∧ c.need (M.ex.fx x).ro)
    rw [LTyR.at_ex, LTyR.fx_ex]
    exact ⟨⟨j, hj⟩, hd⟩

end Silmaril.SSA.RestrictiveExits.Proofs
