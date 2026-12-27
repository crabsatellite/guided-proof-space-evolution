import ProofSearchControl.Paper.Witness
import ProofSearchControl.Paper.Coverage

namespace ProofSearchControl.Paper

/-- The helper wordRank consumes digits from the final digit to the first.
Public words have their most significant digit at the head. -/
def shortlex {b : ℕ} (w : List (Fin b)) : ℕ := wordRank w.reverse

theorem shortlex_bijective {b : ℕ} (hb : 0 < b) : Function.Bijective (@shortlex b) := by
  constructor
  · intro u v h
    have eq : u.reverse = v.reverse := rank_injective h
    simpa using congrArg List.reverse eq
  · intro n
    obtain ⟨t,ht⟩ := rank_surjective hb n
    exact ⟨t.reverse,by simpa [shortlex] using ht⟩

theorem shortlex_snoc {b : ℕ} (w : List (Fin b)) (a : Fin b) :
    shortlex (w ++ [a]) = 1 + a.val + b * shortlex w := by simp [shortlex,wordRank]

theorem shortlex_length (T : MachineCheckableSystem) (w : List (Fin T.alphabet)) :
    codeLength T (shortlex w) = w.length := by simpa [shortlex] using word_length T w.reverse

theorem word_provable_iff (T : MachineCheckableSystem) (v : List (Fin T.alphabet)) :
    Provable T (shortlex v) ↔ ∃ w : List (Fin T.alphabet), T.verify (shortlex w) (shortlex v) = true := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨w,rfl⟩ := (shortlex_bijective T.positive).2 n
    exact ⟨w,hn⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw⟩

theorem shortest_word (T : MachineCheckableSystem) (v : List (Fin T.alphabet))
    (h : Provable T (shortlex v)) :
    ∃ w : List (Fin T.alphabet),
      T.verify (shortlex w) (shortlex v) = true ∧
      w.length = proofRadius T (shortlex v) h ∧
      shortlex w + 1 ≤ candidateStringCount T.alphabet w.length ∧
      ∀ u : List (Fin T.alphabet), T.verify (shortlex u) (shortlex v) = true → w.length ≤ u.length := by
  obtain ⟨w,hw⟩ := (shortlex_bijective T.positive).2 (firstProof T (shortlex v) h)
  have hlen : w.length = proofRadius T (shortlex v) h := by
    rw [← shortlex_length T w,hw]; rfl
  have hp := proofRadius_verified T _ h
  refine ⟨w,by rw [hw]; exact hp.1,hlen,by rw [hw,hlen]; exact hp.2,?_⟩
  intro u hu
  rw [hlen,← shortlex_length T u]
  exact proofRadius_minimal T _ h hu

noncomputable def fullRadius (T : MachineCheckableSystem) (φ : Target) : WithTop ℕ := by
  classical
  exact if h : Provable T φ then ↑(proofRadius T φ h) else ⊤

theorem radius_top_iff (T : MachineCheckableSystem) (φ : Target) :
    fullRadius T φ = ⊤ ↔ ¬ Provable T φ := by
  classical
  by_cases h : Provable T φ <;> simp [fullRadius,h]

theorem word_no_bound (T : MachineCheckableSystem) (h : ¬ ComputablePred (Provable T))
    (B : Target → ℕ) (hc : Computable B) :
    ¬ ∀ v : List (Fin T.alphabet), ∀ hv : Provable T (shortlex v),
       proofRadius T (shortlex v) hv ≤ B (shortlex v) := by
  intro hall
  apply no_uniform_bound_of_no_boolean_decider T h
  refine ⟨B,hc,?_⟩
  intro φ
  obtain ⟨v,rfl⟩ := (shortlex_bijective T.positive).2 φ
  exact hall v

end ProofSearchControl.Paper
