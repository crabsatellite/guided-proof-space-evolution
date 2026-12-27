import ProofSearchControl.Paper.Definitions

namespace ProofSearchControl.Paper

/-- The empty word has rank zero. The last digit varies fastest. -/
def wordRank {b : ℕ} : List (Fin b) → ℕ
  | [] => 0
  | a :: t => 1 + a.val + b * wordRank t

theorem codeLength_le_iff (T : MachineCheckableSystem) (p r : ℕ) :
    codeLength T p ≤ r ↔ p < candidateStringCount T.alphabet r := by
  constructor
  · intro h
    exact lt_of_lt_of_le (Nat.find_spec (rank_finite T p)) ((count_strict T.positive).monotone h)
  · exact fun h => Nat.find_min' (rank_finite T p) h

theorem rank_lt_count {b : ℕ} (w : List (Fin b)) (r : ℕ) :
    wordRank w < candidateStringCount b r ↔ w.length ≤ r := by
  induction w generalizing r with
  | nil =>
    have h : 0 < candidateStringCount b r := by
      cases r with
      | zero => simp [candidateStringCount]
      | succ n => rw [count_rec]; omega
    simp [wordRank, h]
  | cons a t ih =>
    cases r with
    | zero => simp [wordRank, candidateStringCount]
    | succ r =>
      rw [wordRank, count_rec, List.length_cons, Nat.succ_le_succ_iff, ← ih]
      constructor
      · intro h
        by_contra! he
        have := Nat.mul_le_mul_left b he
        omega
      · intro h
        have hm := Nat.mul_le_mul_left b h
        rw [Nat.mul_succ] at hm
        have := a.isLt
        omega

theorem rank_surjective {b : ℕ} (hb : 0 < b) :
    Function.Surjective (@wordRank b) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨t,ht⟩ := ih (n/b) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      refine ⟨⟨n%b,Nat.mod_lt n hb⟩::t,?_⟩
      rw [wordRank,ht]
      have := Nat.mod_add_div n b
      dsimp
      omega

theorem rank_injective {b : ℕ} : Function.Injective (@wordRank b) := by
  intro w v
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons a t => simp [wordRank]; omega
  | cons a t ih =>
    cases v with
    | nil => simp [wordRank]
    | cons c s =>
      simp only [wordRank]
      intro h
      have ha := a.isLt
      have hc := c.isLt
      have he : wordRank t = wordRank s := by
        rcases lt_trichotomy (wordRank t) (wordRank s) with hl|he|hg
        · have hh := Nat.mul_le_mul_left b hl
          rw [Nat.mul_succ] at hh
          omega
        · exact he
        · have hh := Nat.mul_le_mul_left b hg
          rw [Nat.mul_succ] at hh
          omega
      rw [he] at h
      rw [ih he, show a = c from Fin.ext (by omega)]

theorem word_length (T : MachineCheckableSystem) (w : List (Fin T.alphabet)) :
    codeLength T (wordRank w) = w.length := by
  exact le_antisymm ((codeLength_le_iff ..).2 ((rank_lt_count ..).2 le_rfl))
    ((rank_lt_count ..).1 ((codeLength_le_iff ..).1 le_rfl))

theorem proofRadius_verified
    (T : MachineCheckableSystem) (φ : Target) (h : Provable T φ) :
    T.verify (firstProof T φ h) φ = true ∧
    firstProof T φ h + 1 ≤ candidateStringCount T.alphabet (proofRadius T φ h) :=
  ⟨Nat.find_spec h, (codeLength_le_iff ..).1 le_rfl⟩

theorem proofRadius_minimal
    (T : MachineCheckableSystem) (φ : Target) (h : Provable T φ)
    {p : ProofCode} (hp : T.verify p φ = true) :
    proofRadius T φ h ≤ codeLength T p := by
  apply (codeLength_le_iff ..).2
  exact lt_of_le_of_lt (Nat.find_min' h hp) ((codeLength_le_iff ..).1 le_rfl)

theorem candidateStringCount_closedForm
    {b radius : ℕ} (hb : 1 < b) :
    (candidateStringCount b radius : ℝ) =
      (((b : ℝ) ^ (radius + 1) - 1) / ((b : ℝ) - 1)) := by
  simp only [candidateStringCount, Nat.cast_sum, Nat.cast_pow]
  exact geom_sum_eq (by exact_mod_cast hb.ne') (radius + 1)

theorem count_computable (b : ℕ) : Computable (candidateStringCount b) := by
  have h : Primrec₂ (fun (_ t : ℕ) => 1 + b * t) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const b) Primrec.snd)
  apply (Primrec.nat_rec₁ 1 h).to_comp.of_eq
  intro n
  induction n with
  | zero => simp [candidateStringCount]
  | succ n ih => rw [count_rec, ← ih]

def boundedDecision (T : MachineCheckableSystem) (φ : Target) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun k acc => cond (T.verify k φ) true acc) n

theorem scan_spec (T : MachineCheckableSystem) (φ : Target) (n : ℕ) :
    boundedDecision T φ n = true ↔ ∃ p < n, T.verify p φ = true := by
  induction n with
  | zero => simp [boundedDecision]
  | succ n ih =>
    change cond (T.verify n φ) true (boundedDecision T φ n) = true ↔ _
    rw [show (∃ p < n+1, T.verify p φ = true) ↔
      T.verify n φ = true ∨ ∃ p < n, T.verify p φ = true from by
        constructor
        · rintro ⟨p,hp,hv⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with rfl|hl
          · exact Or.inl hv
          · exact Or.inr ⟨p,hl,hv⟩
        · rintro (hv|⟨p,hp,hv⟩)
          · exact ⟨n,Nat.lt_succ_self _,hv⟩
          · exact ⟨p,by omega,hv⟩]
    cases T.verify n φ <;> simp [ih]

def UniformRadiusBound (T : MachineCheckableSystem) (B : Target → ℕ) : Prop :=
  ∀ φ (h : Provable T φ), proofRadius T φ h ≤ B φ

theorem bounded_computable (T : MachineCheckableSystem) (B : Target → ℕ)
    (hB : Computable B) :
    Computable fun φ => boundedDecision T φ (candidateStringCount T.alphabet (B φ)) := by
  have hstep : Computable₂ (fun φ (v : ℕ × Bool) => cond (T.verify v.1 φ) true v.2) :=
    Computable.cond (T.effective.comp (Computable.fst.comp Computable.snd) Computable.fst)
      (Computable.const true) (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec ((count_computable _).comp hB) (Computable.const false) hstep

theorem decisionProcedureOfUniformBound
    (T : MachineCheckableSystem) (B : Target → ℕ) (hc : Computable B)
    (hB : UniformRadiusBound T B) : ComputablePred (Provable T) := by
  classical
  refine ⟨inferInstance, (bounded_computable T B hc).of_eq ?_⟩
  intro φ
  apply Bool.eq_iff_iff.mpr
  rw [scan_spec, decide_eq_true_eq]
  constructor
  · rintro ⟨p,_,hp⟩
    exact ⟨p,hp⟩
  · intro h
    exact ⟨firstProof T φ h, (codeLength_le_iff ..).1 (hB φ h), (proofRadius_verified T φ h).1⟩

theorem no_uniform_bound_of_no_boolean_decider
    (T : MachineCheckableSystem) (hUndecidable : ¬ ComputablePred (Provable T)) :
    ¬ ∃ B : Target → ℕ, Computable B ∧ UniformRadiusBound T B := by
  rintro ⟨B,hc,hB⟩
  exact hUndecidable (decisionProcedureOfUniformBound T B hc hB)

end ProofSearchControl.Paper
