import Mathlib.Computability.Halting
import Mathlib.Data.EReal.Basic
import ProofSearchControl.Basic

open scoped ENNReal

namespace ProofSearchControl.Paper

abbrev Target := ℕ
abbrev ProofCode := ℕ

/-- A checker on length-lex ranks, with an effective verifier and a nonempty alphabet. -/
structure MachineCheckableSystem where
  alphabet : ℕ
  positive : 0 < alphabet
  verify : ProofCode → Target → Bool
  effective : Computable₂ verify

def Provable (T : MachineCheckableSystem) (φ : Target) : Prop :=
  ∃ p : ProofCode, T.verify p φ = true

def candidateStringCount (b radius : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (radius + 1), b ^ k

theorem count_succ (b r : ℕ) :
    candidateStringCount b (r+1) = candidateStringCount b r + b^(r+1) := by
  simp only [candidateStringCount, Finset.sum_range_succ]

theorem count_rec (b r : ℕ) :
    candidateStringCount b (r+1) = 1 + b * candidateStringCount b r := by
  induction r with
  | zero => simp [candidateStringCount, Finset.sum_range_succ]
  | succ r ih => 
    rw [count_succ b (r+1)]
    conv_lhs => rw [ih]
    rw [count_succ b r, pow_succ b (r+1)]
    ring

theorem count_strict {b : ℕ} (hb : 0 < b) : StrictMono (candidateStringCount b) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [count_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hb _)

theorem rank_finite (T : MachineCheckableSystem) (p : ℕ) :
    ∃ r, p < candidateStringCount T.alphabet r := by
  refine ⟨p, ?_⟩
  induction p with
  | zero => simp [candidateStringCount]
  | succ n ih =>
    exact lt_of_le_of_lt ih ((count_strict T.positive) (Nat.lt_succ_self n))

noncomputable def codeLength (T : MachineCheckableSystem) (p : ℕ) : ℕ :=
  Nat.find (rank_finite T p)

noncomputable def firstProof (T : MachineCheckableSystem) (φ : Target)
    (h : Provable T φ) : ℕ := Nat.find h

noncomputable def proofRadius (T : MachineCheckableSystem) (φ : Target)
    (h : Provable T φ) : ℕ := codeLength T (firstProof T φ h)

/-- A proposal protocol is a probability mass function on complete finite outputs. -/
abbrev ProposalProtocol := PMF ProofCode

/-- Paper Definition `def:proof-mass`: total proposal mass on accepted codes. -/
noncomputable def proofMass
    (T : MachineCheckableSystem) (φ : Target) (π : ProposalProtocol) : ℝ≥0∞ :=
  ∑' p : ProofCode, if T.verify p φ then π p else 0

/-- Real-valued proof mass used by the paper's search-distance formulas. -/
noncomputable def proofMassReal
    (T : MachineCheckableSystem) (φ : Target) (π : ProposalProtocol) : ℝ :=
  (proofMass T φ π).toReal

/-- Paper Definition `def:proof-mass`: negative log of total accepted mass. -/
noncomputable def policyRelativeDistance
    (T : MachineCheckableSystem) (φ : Target) (π : ProposalProtocol) : EReal :=
  if proofMassReal T φ π = 0 then ⊤ else ↑(-Real.log (proofMassReal T φ π))

/-- Scalar expected-attempt accounting used after a proof mass is fixed. -/
noncomputable def expectedAttempts (M : ℝ) : ℝ := M⁻¹

/-- Log proof-mass improvement from an old protocol to a new protocol. -/
noncomputable def guidanceGain (oldMass newMass : ℝ) : ℝ :=
  Real.log (newMass / oldMass)

/-- Failure probability after `n` independent attempts of mass `M`. -/
def failureTail (M : ℝ) (n : ℕ) : ℝ := (1 - M) ^ n

/-- A fair baseline gives every provable target strictly positive proof mass. -/
def SupportComplete
    (T : MachineCheckableSystem) (πf : Target → ProposalProtocol) : Prop :=
  ∀ φ, Provable T φ → 0 < proofMassReal T φ (πf φ)

/-- Mixture of a guided proof mass and a fair-lane proof mass. -/
def mixedMass (ε guided fair : ℝ) : ℝ :=
  (1 - ε) * guided + ε * fair

/-- Paper Definition `def:and-response`: one edge's homogeneous attempt response. -/
def edgeSuccess (q : ℝ) (n : ℕ) : ℝ :=
  1 - q ^ n

/-- Paper Definition `def:and-response`: a two-edge AND slice with remainder `R`. -/
def andRouteResponse (R q : ℝ) (a b : ℕ) : ℝ :=
  R * edgeSuccess q a * edgeSuccess q b

/-- A typed hyperedge: all inputs jointly produce one output. -/
structure ClaimEdge (Claim : Type*) where
  inputs : Finset Claim
  output : Claim
  deriving DecidableEq

/-- Paper Definition `def:earned-graph`: only listed edges are earned. -/
structure EarnedClaimGraph (Claim : Type*) [DecidableEq Claim] where
  roots : Finset Claim
  earnedEdges : Finset (ClaimEdge Claim)

/-- One monotone reachability step through earned hyperedges. -/
def reachStep {Claim : Type*} [DecidableEq Claim]
    (G : EarnedClaimGraph Claim) (current : Finset Claim) : Finset Claim :=
  current ∪ (G.earnedEdges.filter (fun e ↦ e.inputs ⊆ current)).image ClaimEdge.output

/-- Claims reachable after at most `n` earned-edge composition rounds. -/
def reachableAt {Claim : Type*} [DecidableEq Claim]
    (G : EarnedClaimGraph Claim) : ℕ → Finset Claim
  | 0 => G.roots
  | n + 1 => reachStep G (reachableAt G n)

/-- Unbounded earned reachability is finite-stage membership. -/
def Reachable {Claim : Type*} [DecidableEq Claim]
    (G : EarnedClaimGraph Claim) (claim : Claim) : Prop :=
  ∃ n, claim ∈ reachableAt G n

/-- Paper Definition `def:control-action`: one schedulable research action. -/
structure SearchControlAction
    (TargetId Claim Route Tool Boundary : Type*) where
  target : TargetId
  edge : ClaimEdge Claim
  route : Route
  tool : Tool
  boundary : Boundary

/-- A budget-indexed belief that an action will earn its edge. -/
structure BudgetedClosureBelief where
  probability : ℕ → ℝ
  nonnegative : ∀ B, 0 ≤ probability B
  atMostOne : ∀ B, probability B ≤ 1

/-- Paper's closure-aware myopic allocation index. -/
noncomputable def allocationIndex
    (estimatedReachabilityGain closureWithinBudget expectedTotalCost
      explorationBonus : ℝ) : ℝ :=
  estimatedReachabilityGain * closureWithinBudget / expectedTotalCost +
    explorationBonus

/-- Portfolio objective: expected earned reachability utility minus total cost. -/
def portfolioObjective (expectedUtility expectedTotalCost penalty : ℝ) : ℝ :=
  expectedUtility - penalty * expectedTotalCost

/-- Paper's graph-level verification and composition cost decomposition. -/
def totalEvidenceCost (generation verification transport composition : ℝ) : ℝ :=
  generation + verification + transport + composition

end ProofSearchControl.Paper
