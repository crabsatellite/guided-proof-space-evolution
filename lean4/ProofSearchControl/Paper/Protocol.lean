import ProofSearchControl.Paper.Words

open Filter Topology
namespace ProofSearchControl.Paper

theorem proposal_reserve (T : MachineCheckableSystem) (φ : Target)
    (hφ : Provable T φ) (baseline : Target → ProposalProtocol)
    (hbase : SupportComplete T baseline)
    (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1)
    (guided : ℕ → ProposalProtocol) (S : ℕ → ℝ)
    (start : S 0 = 1) (nonneg : ∀ n, 0 ≤ S n)
    (step : ∀ n, S (n+1) = S n *
      (1 - mixedMass ε (proofMassReal T φ (guided n)) (proofMassReal T φ (baseline φ)))) :
    (∀ n, S n ≤ (1 - ε * proofMassReal T φ (baseline φ))^n) ∧
      Tendsto S atTop (𝓝 0) ∧ Summable S ∧
        (∑' n, S n) ≤ (ε * proofMassReal T φ (baseline φ))⁻¹ := by
  have pos := hbase φ hφ
  have hl : proofMassReal T φ (baseline φ) ≤ 1 := by
    simpa [proofMassReal] using
      ENNReal.toReal_mono ENNReal.one_ne_top (proofMass_le_one T φ (baseline φ))
  have top : ε * proofMassReal T φ (baseline φ) ≤ 1 :=
    le_trans (mul_le_of_le_one_left pos.le hu) hl
  exact adaptive_reserve S _ _ (mul_pos he pos) top start nonneg step
    (fun n _ => fairComponent_le_mixedMass hu ENNReal.toReal_nonneg)

theorem accumulated_cost (M c : ℝ) (hm : 0 < M) (hu : M ≤ 1) :
    (∑' n : ℕ, c * failureTail M n) = c / M := by
  rw [tsum_mul_left,expectedAttempts_eq_tsum_failureTail hm hu]
  exact (div_eq_mul_inv c M).symm

theorem scheduled_hit (T : MachineCheckableSystem) (φ : Target) (h : Provable T φ)
    (work : ℕ → ℕ) (q : ℕ) (step : ∀ t, work t + 1 ≤ work (t+q)) :
    boundedDecision T φ (work (q*(firstProof T φ h + 1))) = true :=
  (scan_spec ..).2 ⟨_,scheduled_baseline work q step _,(proofRadius_verified T φ h).1⟩

theorem portfolio_schedule {ι : Type*} (T : MachineCheckableSystem)
    (target : ι → Target) (work : ℕ → ι → ℕ)
    (share : ∀ i, ∃ q : ℕ, ∀ t, work t i + 1 ≤ work (t+q) i) :
    ∀ i, Provable T (target i) → ∃ t, boundedDecision T (target i) (work t i) = true := by
  apply portfolio_hits
  intro i n
  obtain ⟨q,h⟩ := share i
  exact ⟨q*n,scheduled_baseline (fun t => work t i) q h n⟩

end ProofSearchControl.Paper
