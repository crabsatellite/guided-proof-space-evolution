import ProofSearchControl.Paper.FairSearch

open Filter Topology
namespace ProofSearchControl.Paper

theorem distance_at_zero (T : MachineCheckableSystem) (φ : Target) (π : ProposalProtocol)
    (h : proofMassReal T φ π = 0) : policyRelativeDistance T φ π = ⊤ := by
  simp [policyRelativeDistance,h]

theorem distance_positive_mass (T : MachineCheckableSystem) (φ : Target)
    (π : ProposalProtocol) (h : 0 < proofMassReal T φ π) :
    policyRelativeDistance T φ π = (↑(-Real.log (proofMassReal T φ π)) : EReal) := by
  simp [policyRelativeDistance,h.ne']

/-- S(n) is the chance that the first n trials miss the specified event. -/
theorem adaptive_reserve (S hazard : ℕ → ℝ) (p : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : S 0 = 1) (hn : ∀ t, 0 ≤ S t)
    (hstep : ∀ t, S (t+1) = S t * (1 - hazard t))
    (hfloor : ∀ t, 0 < S t → p ≤ hazard t) :
    (∀ n, S n ≤ (1-p)^n) ∧ Tendsto S atTop (𝓝 0) ∧
      Summable S ∧ (∑' n, S n) ≤ p⁻¹ := by
  have hb : ∀ n, S n ≤ (1-p)^n := by
    intro n
    induction n with
    | zero => simp [hs]
    | succ t ih =>
      rw [hstep, pow_succ]
      rcases (hn t).eq_or_lt with hz|hz
      · rw [← hz,zero_mul]
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp') _) (sub_nonneg.mpr hp')
      · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hfloor t hz) 1) (hn t))
          (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp'))
  have hg : Summable (fun n : ℕ => (1-p)^n) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hp') (sub_lt_self _ hp)
  have hsum := Summable.of_nonneg_of_le hn hb hg
  refine ⟨hb,hsum.tendsto_atTop_zero,hsum,?_⟩
  exact (hsum.tsum_le_tsum hb hg).trans_eq (expectedAttempts_eq_tsum_failureTail hp hp')

theorem scheduled_baseline (work : ℕ → ℕ) (q : ℕ)
    (step : ∀ t, work t + 1 ≤ work (t + q)) (n : ℕ) : n ≤ work (q*n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ]
    exact le_trans (Nat.succ_le_succ ih) (step _)

theorem portfolio_hits {ι : Type*} (T : MachineCheckableSystem)
    (target : ι → Target) (work : ℕ → ι → ℕ)
    (hunbounded : ∀ i N, ∃ t, N ≤ work t i) :
    ∀ i, Provable T (target i) → ∃ t, boundedDecision T (target i) (work t i) = true := by
  intro i h
  obtain ⟨t,ht⟩ := hunbounded i (firstProof T (target i) h + 1)
  exact ⟨t,(scan_spec ..).2 ⟨_,ht,(proofRadius_verified T _ h).1⟩⟩

end ProofSearchControl.Paper
