module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Action

/-! # Inner separation at any exit contract, using finite response paths -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill.Scene

open Ref SSA.Std Nom SepAlg HavocIndependence HavocDerivations
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] (b : Scene 𝔸) (n : Size) (a : Instruction)

def tailCall := seq (b.call a) fun x => seq (b.reset n) fun _ => pureC x

private theorem form (p : Placement) :
    test (program n a p) b.env () =
      (match p with
       | .before => seq (b.reset n) fun _ => b.call a
       | .after => b.tailCall n a
       | .both => seq (b.reset n) fun _ => b.tailCall n a) := by
  cases p <;>
    simp only [program, Placement.region, test_havoc, test, response, Std.val_var_z,
      havoc, reset, tailCall, call, seq_assoc, run_pure] <;> rfl

private theorem early (p : Placement) (h : p = .before ∨ (p = .both ∧ n = .two))
    {t : State 𝔸} (r : Reaches (test (program n a p) b.env ()) (b.start n a) t) :
    b.read n t.2.log = some (peek (b.start n a)) := by
  rw [form] at r
  rcases h with rfl | ⟨rfl, rfl⟩
  · obtain ⟨u, d, x, h, j⟩ := (reaches_seq ..).mp r
    rw [(b.call_out n a j).2, (b.reset_out n ⟨d, x, h⟩ rfl).2]
    cases n <;> rfl
  · obtain ⟨u, d, x, h, j⟩ := (reaches_seq ..).mp r
    obtain ⟨v, e, y, k, l⟩ := (reaches_seq ..).mp j
    obtain ⟨w, f, z, m, _, _, i⟩ := (reaches_seq ..).mp l
    have p := b.reset_out .two ⟨d, x, h⟩ rfl
    have q := b.call_out .two a ⟨e, y, k⟩
    have u := (b.reset_out .two ⟨f, z, m⟩ (q.1.trans p.1)).2
    have o : v.2.log.first = some (peek (b.start .two a)) := q.2.trans p.2
    rw [(pure_out.mp i).2.2.2, u, o]
    rfl

private theorem late :
    ∃ t, Reaches (test (program n a .after) b.env ()) (b.start n a) t ∧
      b.read n t.2.log ≠ some (peek (b.start n a)) := by
  obtain ⟨t, h, e⟩ := b.later n a
  obtain ⟨u, d, x, i, f, z, j⟩ := (reaches_seq ..).mp h
  obtain ⟨E, k⟩ := t.1.next
  refine ⟨(E, t.2), ?_, e⟩
  rw [form]
  exact (reaches_seq ..).mpr ⟨u, d, x, i,
    (reaches_seq ..).mpr ⟨t, f, z, j, false, x, pure_out.mpr ⟨rfl, k, rfl, rfl⟩⟩⟩

theorem no_inner (p : Placement) (h : p = .before ∨ (p = .both ∧ n = .two))
    (L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg false L (program n a p) (program n a .after) (entry n a)) := by
  intro d
  obtain ⟨b⟩ := exists_scene (𝔸 := 𝔸)
  have e := (rules d rfl b.env box _ (b.here n a)).2
  obtain ⟨t, u, v⟩ := b.late n a
  unfold Reaches at u
  rw [← e] at u
  exact v (b.early n a p h u)

theorem entry_exists : ∃ γ, ((entry (𝔸 := 𝔸) n a).sat γ).Nonempty :=
  let b := Classical.choice (exists_scene (𝔸 := 𝔸))
  ⟨b.env, _, b.inhabited n a⟩

end SSA.HeapTest.Refill.Scene
