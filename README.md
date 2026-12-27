# Guided Proof-Space Evolution

An accepted proof can be short yet receive no probability from a proposal method. This edition separates word length from code rank, gives a computable bounded scan and supplies a concrete undecidable verifier. It also treats adaptive search, the cost of a reserve and the allocation of trials between two required steps.

[Paper and archive history](https://doi.org/10.5281/zenodo.21996987)

## Reproduce the checks

Start from the lean4 directory in this edition. Install the Lean version selected by lean-toolchain and leave the revisions in lake-manifest.json unchanged.

```
lake exe cache get
lake build ProofSearchControl.Root ProofSearchControl.TheoremMap ProofSearchControl.AxiomAudit
lake env lean --trust=0 ProofSearchControl/AxiomAudit.lean
```

The root imports the proof modules. The theorem map checks the declaration names and the audit lists the dependencies of 65 results. The permitted foundations are propext, Classical.choice and Quot.sound. The halting example uses the Mathlib proof of fixed-input halting undecidability. The new project uses the default Lake directories.

Words are encoded in length-lexicographic order by shortlex. The wordRank helper reads the reversed list. Computability is on these natural-number encodings. The proof radius is measured in symbols. A reserve covers each provable target under continued trials with a conditional success floor. It need not find each particular proof. The cost calculation starts from a series of expected expenditures. See the manuscript for the probabilistic interpretation. The three research questions in the final section have no claimed machine proof.

Code and documentation are under Apache-2.0. The paper is under CC BY 4.0. Historical releases retain their own manifests.