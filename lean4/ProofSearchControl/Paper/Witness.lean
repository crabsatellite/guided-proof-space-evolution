import ProofSearchControl.Paper.FiniteRadius

namespace ProofSearchControl.Paper

theorem length_succ (T : MachineCheckableSystem) (n : ℕ) :
    codeLength T (n+1) =
      if n+1 < candidateStringCount T.alphabet (codeLength T n) then
        codeLength T n else codeLength T n + 1 := by
  have hn := (codeLength_le_iff T n _).1 (le_refl (codeLength T n))
  have hm : codeLength T n ≤ codeLength T (n+1) :=
    (codeLength_le_iff ..).2 (lt_trans (Nat.lt_succ_self _) ((codeLength_le_iff ..).1 le_rfl))
  split
  · rename_i h
    exact le_antisymm ((codeLength_le_iff ..).2 h) hm
  · rename_i h
    have hlo := mt (codeLength_le_iff T (n+1) (codeLength T n)).1 h
    have hhi := (count_strict T.positive) (Nat.lt_succ_self (codeLength T n))
    exact le_antisymm ((codeLength_le_iff ..).2 (lt_of_le_of_lt hn hhi)) (by omega)

theorem length_computable (T : MachineCheckableSystem) : Computable (codeLength T) := by
  have hc : Primrec (candidateStringCount T.alphabet) := by
    have h : Primrec₂ (fun (_ t : ℕ) => 1 + T.alphabet * t) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const T.alphabet) Primrec.snd)
    apply (Primrec.nat_rec₁ 1 h).of_eq
    intro n
    induction n with
    | zero => simp [candidateStringCount]
    | succ n ih => rw [count_rec, ← ih]
  have hs : Primrec₂ (fun n r : ℕ =>
      if n+1 < candidateStringCount T.alphabet r then r else r+1) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.fst) (hc.comp Primrec.snd))
      Primrec.snd (Primrec.succ.comp Primrec.snd)
  apply (Primrec.nat_rec₁ 0 hs).to_comp.of_eq
  intro n
  induction n with
  | zero =>
    apply le_antisymm (Nat.zero_le _)
    exact (codeLength_le_iff ..).2 (by simp [candidateStringCount])
  | succ n ih => rw [length_succ, ← ih]

theorem no_statement_length_bound (T : MachineCheckableSystem)
    (hu : ¬ ComputablePred (Provable T)) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ UniformRadiusBound T (B ∘ codeLength T) := by
  rintro ⟨B,c,h⟩
  exact no_uniform_bound_of_no_boolean_decider T hu
    ⟨B ∘ codeLength T, c.comp (length_computable T), h⟩

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

/-- The witness is a finite simulation budget, encoded as a shortlex rank. -/
noncomputable def haltingSystem : MachineCheckableSystem where
  alphabet := 2
  positive := by decide
  verify k φ := (evaln k (ofNat Code φ) 0).isSome
  effective := (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair (Primrec.const 0)))).to_comp

theorem halting_iff (c : Code) :
    Provable haltingSystem (encode c) ↔ (eval c 0).Dom := by
  change (∃ k, (evaln k (ofNat Code (encode c)) 0).isSome = true) ↔ _
  rw [ofNat_encode]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact (evaln_sound (c := c) (n := 0) (x := x) (k := k) hx).fst
  · intro h
    obtain ⟨k,hk⟩ := evaln_complete.mp (Part.get_mem h)
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩

theorem halting_undecidable : ¬ ComputablePred (Provable haltingSystem) := by
  intro h
  apply ComputablePred.halting_problem 0
  classical
  refine ⟨inferInstance, (h.decide.comp Computable.encode).of_eq ?_⟩
  intro c
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, halting_iff])

theorem halting_no_bound :
    ¬ ∃ B : Target → ℕ, Computable B ∧ UniformRadiusBound haltingSystem B :=
  no_uniform_bound_of_no_boolean_decider haltingSystem halting_undecidable

end ProofSearchControl.Paper
