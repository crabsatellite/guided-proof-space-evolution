import ProofSearchControl.Basic

namespace ProofSearchControl.ReferenceGate

/-- Bibliographic metadata carried beside every external theorem assumption. -/
structure Citation where
  key : String
  locator : String
  title : String
  sourceUrl : String
  statementSha256 : String
  deriving Repr, DecidableEq

/-- An exact external proposition together with the source that supplies it. -/
structure Gate where
  id : String
  citation : Citation
  statement : Prop
  supplied : statement

end ProofSearchControl.ReferenceGate
