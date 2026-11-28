/-
ChemGenealogy.Domains.Kinetics.PairCertificates

First-class certificates for the KIN pair-census records that are ready for
promotion after the Core `DefinitionalIdentityCertificate` API became available.

The MIX-COMP, MIX-NCOMP, and MIX-UNCOMP certificates use the same explicit real
parameter context, identity translations, and `DefEq.refl` witnesses. They carry
no hidden premises: the definitional specializations are algebraic identities
for all real parameter values, and the chemical domain is documented by the
inhibition model rather than smuggled into the certificate.

The COMP-NCOMP and NCOMP-UNCOMP refutation certificates use the explicit
single-point witnesses

```text
COMP alpha = 3  versus NCOMP alpha = 2 at V = 2, K = 1, S = 1
NCOMP alpha = 2 versus UNCOMP alpha = 3 at V = 2, K = 1, S = 1
```

Both branches give rate `1/2` and carry distinct mechanism tags under the
declared positivity/same-condition premise. These are refutations of the
tag-entailment proposition, not refutations of the pure rate laws.

These declarations are not in the accepted registry. They are ready-certificate
evidence for the pair-census fragment and require the normal lead/registry
acceptance before integration.
-/
import ChemGenealogy.Domains.Kinetics.Audit

namespace ChemGenealogy
namespace Kinetics
namespace PairCertificates

/-! ## First-class theory identifiers -/

/-- First-class identifiers for the inhibition theory versions used by the KIN
pair census. These are intentionally inductive values, not free-form strings. -/
inductive KineticsTheoryId where
  | QSSA
  | BIND
  | MIX
  | COMP
  | NCOMP
  | UNCOMP
  deriving DecidableEq, Repr

/-- Stable manifest spelling of a first-class theory identifier. -/
def KineticsTheoryId.tag : KineticsTheoryId → String
  | .QSSA => "QSSA"
  | .BIND => "BIND"
  | .MIX => "MIX"
  | .COMP => "COMP"
  | .NCOMP => "NCOMP"
  | .UNCOMP => "UNCOMP"

/-- Artifact version for newly authorized pair-census statements that were not
part of the original `kin-v1` statement inventory. -/
def kinPairArtifactVersion : String := "kin-pair-v1"

/-- A statement reference with the theory field taken from the first-class ID.
The artifact version defaults to the pre-existing `kin-v1` inventory; newly
authorized statements must pass `kin-pair-v1` explicitly. -/
def theoryStatement (t : KineticsTheoryId) (statementId : String)
    (artifactVersion : String := "kin-v1") : StatementRef where
  theory := t.tag
  statementId := statementId
  artifactVersion := artifactVersion
  context := "kineticsCtx.v1"
  provenance := "ChemGenealogy.Domains.Kinetics.PairCertificates"

/-! ## Explicit QSSA rate and uninhibited-baseline implications -/

/-- Explicit QSSA rate statement for the pair census:
`qssaRate Vmax Km S = Vmax * S / (Km + S)`.

The shared variable names `Vmax` and `Km` are deliberate: the approved
identification is that the inhibition `V` and `K` in the baseline certificates
are the QSSA `Vmax` and `Km`, not hidden parameters with a different meaning.
-/
noncomputable def qssaRate (Vmax Km S : ℝ) : ℝ :=
  Vmax * S / (Km + S)

/-- Stable statement version for the explicit QSSA rate statement. This is a
new `kin-pair-v1` statement, not a silent extension of the original `kin-v1`
inventory. -/
def qssaRateStatementVersion : String := "kin.mm.qssaRate@kin-pair-v1"

/-- Statement reference for the explicit QSSA rate statement. The artifact
version is `kin-pair-v1`; the pre-existing MIX/COMP/NCOMP/UNCOMP statement
cores remain on `kin-v1`. -/
def qssaRateStatement : StatementRef :=
  theoryStatement .QSSA "kin.mm.qssaRate" kinPairArtifactVersion

/-- Shared QSSA/inhibition baseline context for the three pure models. The
field names `Vmax` and `Km` make the approved identification explicit. -/
structure QssaBaselineContext where
  Vmax : ℝ
  Km : ℝ
  S : ℝ
  alpha : ℝ

/-- Shared QSSA/MIX baseline context. `beta` is explicit because the MIX
baseline condition is `alpha = 1 ∧ beta = 1`. -/
structure MixedBaselineContext where
  Vmax : ℝ
  Km : ℝ
  S : ℝ
  alpha : ℝ
  beta : ℝ

/-- `0 < Vmax` for the pure baseline context. -/
def qssaBaselineVmaxPositive : Premise QssaBaselineContext where
  id := "pair.qssa.baseline.VmaxPositive"
  predicate := fun p => 0 < p.Vmax

/-- `0 < Km` for the pure baseline context. -/
def qssaBaselineKmPositive : Premise QssaBaselineContext where
  id := "pair.qssa.baseline.KmPositive"
  predicate := fun p => 0 < p.Km

/-- `0 < S` for the pure baseline context. -/
def qssaBaselineSPositive : Premise QssaBaselineContext where
  id := "pair.qssa.baseline.SPositive"
  predicate := fun p => 0 < p.S

/-- Positive-domain premises for the pure baseline certificates. -/
def qssaBaselinePremises : List (Premise QssaBaselineContext) :=
  [qssaBaselineVmaxPositive, qssaBaselineKmPositive, qssaBaselineSPositive]

/-- Explication of the pure baseline premises. -/
theorem qssaBaselinePremises_iff (p : QssaBaselineContext) :
    PremisesHold qssaBaselinePremises p ↔
      0 < p.Vmax ∧ 0 < p.Km ∧ 0 < p.S := by
  simp [qssaBaselinePremises, qssaBaselineVmaxPositive, qssaBaselineKmPositive,
    qssaBaselineSPositive, PremisesHold, ChemGenealogy.Kinetics.Audit.premisesHold_cons]

/-- `0 < Vmax` for the mixed baseline context. -/
def mixedBaselineVmaxPositive : Premise MixedBaselineContext where
  id := "pair.qssa.mixedBaseline.VmaxPositive"
  predicate := fun p => 0 < p.Vmax

/-- `0 < Km` for the mixed baseline context. -/
def mixedBaselineKmPositive : Premise MixedBaselineContext where
  id := "pair.qssa.mixedBaseline.KmPositive"
  predicate := fun p => 0 < p.Km

/-- `0 < S` for the mixed baseline context. -/
def mixedBaselineSPositive : Premise MixedBaselineContext where
  id := "pair.qssa.mixedBaseline.SPositive"
  predicate := fun p => 0 < p.S

/-- Positive-domain premises for the mixed baseline certificate. -/
def mixedBaselinePremises : List (Premise MixedBaselineContext) :=
  [mixedBaselineVmaxPositive, mixedBaselineKmPositive, mixedBaselineSPositive]

/-- Explication of the mixed baseline premises. -/
theorem mixedBaselinePremises_iff (p : MixedBaselineContext) :
    PremisesHold mixedBaselinePremises p ↔
      0 < p.Vmax ∧ 0 < p.Km ∧ 0 < p.S := by
  simp [mixedBaselinePremises, mixedBaselineVmaxPositive, mixedBaselineKmPositive,
    mixedBaselineSPositive, PremisesHold, ChemGenealogy.Kinetics.Audit.premisesHold_cons]

/-- Pure baseline witness: positive `Vmax,Km,S` and `alpha = 1`. -/
def qssaPureBaselineWitness : QssaBaselineContext where
  Vmax := 2
  Km := 1
  S := 1
  alpha := 1

/-- Mixed baseline witness: positive `Vmax,Km,S`, `alpha = 1`, and `beta = 1`. -/
def qssaMixedBaselineWitness : MixedBaselineContext where
  Vmax := 2
  Km := 1
  S := 1
  alpha := 1
  beta := 1

/-- QSSA–MIX uninhibited-baseline implication. The antecedent is exactly
`alpha = 1 ∧ beta = 1`; the positive-domain premises `0 < Vmax`, `0 < Km`,
and `0 < S` are explicit, and the shared field names `Vmax`/`Km` record the
approved identification. -/
noncomputable def qssaMixBaselineCertificate :
    ImplicationCertificate MixedBaselineContext where
  left := qssaRateStatement
  right := theoryStatement .MIX "kin.inh.mixedRate"
  premises := mixedBaselinePremises
  antecedent := fun p => p.alpha = 1 ∧ p.beta = 1
  consequent := fun p =>
    mixedRate p.Vmax p.Km p.S p.alpha p.beta = qssaRate p.Vmax p.Km p.S
  sound := by
    intro p hprem h
    rcases (mixedBaselinePremises_iff p).mp hprem with ⟨hVmax, hKm, hS⟩
    have hKS : p.Km + p.S ≠ 0 := by linarith
    rcases h with ⟨halpha, hbeta⟩
    rw [halpha, hbeta]
    unfold mixedRate qssaRate
    field_simp [hKS]

/-- QSSA–COMP uninhibited-baseline implication at `alpha = 1`. -/
noncomputable def qssaCompetitiveBaselineCertificate :
    ImplicationCertificate QssaBaselineContext where
  left := qssaRateStatement
  right := theoryStatement .COMP "kin.inh.competitiveRate"
  premises := qssaBaselinePremises
  antecedent := fun p => p.alpha = 1
  consequent := fun p =>
    competitiveRate p.Vmax p.Km p.S p.alpha = qssaRate p.Vmax p.Km p.S
  sound := by
    intro p hprem h
    rcases (qssaBaselinePremises_iff p).mp hprem with ⟨hVmax, hKm, hS⟩
    have hKS : p.Km + p.S ≠ 0 := by linarith
    rw [h]
    unfold competitiveRate mixedRate qssaRate
    field_simp [hKS]

/-- QSSA–NCOMP uninhibited-baseline implication at `alpha = 1`. -/
noncomputable def qssaNoncompetitiveBaselineCertificate :
    ImplicationCertificate QssaBaselineContext where
  left := qssaRateStatement
  right := theoryStatement .NCOMP "kin.inh.noncompetitiveRate"
  premises := qssaBaselinePremises
  antecedent := fun p => p.alpha = 1
  consequent := fun p =>
    noncompetitiveRate p.Vmax p.Km p.S p.alpha = qssaRate p.Vmax p.Km p.S
  sound := by
    intro p hprem h
    rcases (qssaBaselinePremises_iff p).mp hprem with ⟨hVmax, hKm, hS⟩
    have hKS : p.Km + p.S ≠ 0 := by linarith
    rw [h]
    unfold noncompetitiveRate mixedRate qssaRate
    field_simp [hKS]

/-- QSSA–UNCOMP uninhibited-baseline implication at `alpha = 1`. -/
noncomputable def qssaUncompetitiveBaselineCertificate :
    ImplicationCertificate QssaBaselineContext where
  left := qssaRateStatement
  right := theoryStatement .UNCOMP "kin.inh.uncompetitiveRate"
  premises := qssaBaselinePremises
  antecedent := fun p => p.alpha = 1
  consequent := fun p =>
    uncompetitiveRate p.Vmax p.Km p.S p.alpha = qssaRate p.Vmax p.Km p.S
  sound := by
    intro p hprem h
    rcases (qssaBaselinePremises_iff p).mp hprem with ⟨hVmax, hKm, hS⟩
    have hKS : p.Km + p.S ≠ 0 := by linarith
    rw [h]
    unfold uncompetitiveRate mixedRate qssaRate
    field_simp [hKS]

/-- QSSA rate statement has the expected statement ID. -/
theorem qssaRateStatement_statementId :
    qssaRateStatement.statementId = "kin.mm.qssaRate" := rfl

/-- The new QSSA rate statement uses the distinct `kin-pair-v1` artifact
version, not `kin-v1`. -/
theorem qssaRateStatement_artifactVersion :
    qssaRateStatement.artifactVersion = "kin-pair-v1" := rfl

/-- The new QSSA rate statement version is the new pair-census version. -/
theorem qssaRateStatementVersion_eq :
    qssaRateStatementVersion = "kin.mm.qssaRate@kin-pair-v1" := rfl

/-- Pre-existing MIX statement cores remain on `kin-v1`. -/
theorem mixRateStatement_artifactVersion :
    (theoryStatement .MIX "kin.inh.mixedRate").artifactVersion = "kin-v1" := rfl

/-- Pre-existing COMP statement cores remain on `kin-v1`. -/
theorem competitiveRateStatement_artifactVersion :
    (theoryStatement .COMP "kin.inh.competitiveRate").artifactVersion = "kin-v1" := rfl

/-- Pre-existing NCOMP statement cores remain on `kin-v1`. -/
theorem noncompetitiveRateStatement_artifactVersion :
    (theoryStatement .NCOMP "kin.inh.noncompetitiveRate").artifactVersion = "kin-v1" := rfl

/-- Pre-existing UNCOMP statement cores remain on `kin-v1`. -/
theorem uncompetitiveRateStatement_artifactVersion :
    (theoryStatement .UNCOMP "kin.inh.uncompetitiveRate").artifactVersion = "kin-v1" := rfl

/-- QSSA–MIX baseline certificate has implication kind. -/
theorem qssaMixBaselineCertificate_kind :
    certificateKind (.implication qssaMixBaselineCertificate) = .implication := rfl

/-- QSSA–MIX baseline certificate is certified-compatible. -/
theorem qssaMixBaselineCertificate_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.implication qssaMixBaselineCertificate)) = true := rfl

/-- QSSA–MIX baseline certificate carries the three named positive-domain
premises. -/
theorem qssaMixBaselineCertificate_premises :
    premiseIDs qssaMixBaselineCertificate.premises =
      ["pair.qssa.mixedBaseline.VmaxPositive",
        "pair.qssa.mixedBaseline.KmPositive",
        "pair.qssa.mixedBaseline.SPositive"] := rfl

/-- QSSA–MIX statement refs carry first-class QSSA and MIX theory IDs. -/
theorem qssaMixBaselineCertificate_theories :
    qssaMixBaselineCertificate.left.theory = "QSSA" ∧
      qssaMixBaselineCertificate.right.theory = "MIX" :=
  ⟨rfl, rfl⟩

/-- QSSA–COMP baseline certificate has implication kind. -/
theorem qssaCompetitiveBaselineCertificate_kind :
    certificateKind (.implication qssaCompetitiveBaselineCertificate) =
      .implication := rfl

/-- QSSA–COMP baseline certificate is certified-compatible. -/
theorem qssaCompetitiveBaselineCertificate_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.implication qssaCompetitiveBaselineCertificate)) =
      true := rfl

/-- QSSA–COMP baseline certificate carries the three named positive-domain
premises. -/
theorem qssaCompetitiveBaselineCertificate_premises :
    premiseIDs qssaCompetitiveBaselineCertificate.premises =
      ["pair.qssa.baseline.VmaxPositive",
        "pair.qssa.baseline.KmPositive",
        "pair.qssa.baseline.SPositive"] := rfl

/-- QSSA–COMP statement refs carry first-class QSSA and COMP theory IDs. -/
theorem qssaCompetitiveBaselineCertificate_theories :
    qssaCompetitiveBaselineCertificate.left.theory = "QSSA" ∧
      qssaCompetitiveBaselineCertificate.right.theory = "COMP" :=
  ⟨rfl, rfl⟩

/-- QSSA–NCOMP baseline certificate has implication kind. -/
theorem qssaNoncompetitiveBaselineCertificate_kind :
    certificateKind (.implication qssaNoncompetitiveBaselineCertificate) =
      .implication := rfl

/-- QSSA–NCOMP baseline certificate is certified-compatible. -/
theorem qssaNoncompetitiveBaselineCertificate_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.implication qssaNoncompetitiveBaselineCertificate)) =
      true := rfl

/-- QSSA–NCOMP baseline certificate carries the three named positive-domain
premises. -/
theorem qssaNoncompetitiveBaselineCertificate_premises :
    premiseIDs qssaNoncompetitiveBaselineCertificate.premises =
      ["pair.qssa.baseline.VmaxPositive",
        "pair.qssa.baseline.KmPositive",
        "pair.qssa.baseline.SPositive"] := rfl

/-- QSSA–NCOMP statement refs carry first-class QSSA and NCOMP theory IDs. -/
theorem qssaNoncompetitiveBaselineCertificate_theories :
    qssaNoncompetitiveBaselineCertificate.left.theory = "QSSA" ∧
      qssaNoncompetitiveBaselineCertificate.right.theory = "NCOMP" :=
  ⟨rfl, rfl⟩

/-- QSSA–UNCOMP baseline certificate has implication kind. -/
theorem qssaUncompetitiveBaselineCertificate_kind :
    certificateKind (.implication qssaUncompetitiveBaselineCertificate) =
      .implication := rfl

/-- QSSA–UNCOMP baseline certificate is certified-compatible. -/
theorem qssaUncompetitiveBaselineCertificate_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.implication qssaUncompetitiveBaselineCertificate)) =
      true := rfl

/-- QSSA–UNCOMP baseline certificate carries the three named positive-domain
premises. -/
theorem qssaUncompetitiveBaselineCertificate_premises :
    premiseIDs qssaUncompetitiveBaselineCertificate.premises =
      ["pair.qssa.baseline.VmaxPositive",
        "pair.qssa.baseline.KmPositive",
        "pair.qssa.baseline.SPositive"] := rfl

/-- QSSA–UNCOMP statement refs carry first-class QSSA and UNCOMP theory IDs. -/
theorem qssaUncompetitiveBaselineCertificate_theories :
    qssaUncompetitiveBaselineCertificate.left.theory = "QSSA" ∧
      qssaUncompetitiveBaselineCertificate.right.theory = "UNCOMP" :=
  ⟨rfl, rfl⟩

/-- The pure baseline witness satisfies the positive-domain premises. -/
theorem qssaPureBaselineWitness_premises :
    PremisesHold qssaBaselinePremises qssaPureBaselineWitness := by
  rw [qssaBaselinePremises_iff]
  norm_num [qssaPureBaselineWitness]

/-- The mixed baseline witness satisfies the positive-domain premises. -/
theorem qssaMixedBaselineWitness_premises :
    PremisesHold mixedBaselinePremises qssaMixedBaselineWitness := by
  rw [mixedBaselinePremises_iff]
  norm_num [qssaMixedBaselineWitness]

/-- Non-vacuity witness for the QSSA–COMP baseline certificate. -/
theorem qssaCompetitiveBaselineWitness_nonvacuous :
    PremisesHold qssaBaselinePremises qssaPureBaselineWitness ∧
      qssaPureBaselineWitness.alpha = 1 ∧
        competitiveRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S qssaPureBaselineWitness.alpha =
          qssaRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S := by
  refine ⟨qssaPureBaselineWitness_premises, rfl, ?_⟩
  exact qssaCompetitiveBaselineCertificate.sound qssaPureBaselineWitness
    qssaPureBaselineWitness_premises rfl

/-- Non-vacuity witness for the QSSA–NCOMP baseline certificate. -/
theorem qssaNoncompetitiveBaselineWitness_nonvacuous :
    PremisesHold qssaBaselinePremises qssaPureBaselineWitness ∧
      qssaPureBaselineWitness.alpha = 1 ∧
        noncompetitiveRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S qssaPureBaselineWitness.alpha =
          qssaRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S := by
  refine ⟨qssaPureBaselineWitness_premises, rfl, ?_⟩
  exact qssaNoncompetitiveBaselineCertificate.sound qssaPureBaselineWitness
    qssaPureBaselineWitness_premises rfl

/-- Non-vacuity witness for the QSSA–UNCOMP baseline certificate. -/
theorem qssaUncompetitiveBaselineWitness_nonvacuous :
    PremisesHold qssaBaselinePremises qssaPureBaselineWitness ∧
      qssaPureBaselineWitness.alpha = 1 ∧
        uncompetitiveRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S qssaPureBaselineWitness.alpha =
          qssaRate qssaPureBaselineWitness.Vmax qssaPureBaselineWitness.Km
            qssaPureBaselineWitness.S := by
  refine ⟨qssaPureBaselineWitness_premises, rfl, ?_⟩
  exact qssaUncompetitiveBaselineCertificate.sound qssaPureBaselineWitness
    qssaPureBaselineWitness_premises rfl

/-- Non-vacuity witness for the QSSA–MIX baseline certificate. -/
theorem qssaMixBaselineWitness_nonvacuous :
    PremisesHold mixedBaselinePremises qssaMixedBaselineWitness ∧
      (qssaMixedBaselineWitness.alpha = 1 ∧ qssaMixedBaselineWitness.beta = 1) ∧
        mixedRate qssaMixedBaselineWitness.Vmax qssaMixedBaselineWitness.Km
            qssaMixedBaselineWitness.S qssaMixedBaselineWitness.alpha
            qssaMixedBaselineWitness.beta =
          qssaRate qssaMixedBaselineWitness.Vmax qssaMixedBaselineWitness.Km
            qssaMixedBaselineWitness.S := by
  refine ⟨qssaMixedBaselineWitness_premises, ⟨rfl, rfl⟩, ?_⟩
  exact qssaMixBaselineCertificate.sound qssaMixedBaselineWitness
    qssaMixedBaselineWitness_premises ⟨rfl, rfl⟩

/-! ## Definitional specializations -/

/-- Explicit shared real context for the inhibition specializations. Every
parameter used by the two translated terms is a field of this structure. -/
structure InhibitionContext where
  V : ℝ
  K : ℝ
  S : ℝ
  alpha : ℝ

/-- A specialization package with first-class theory IDs and the actual
definitional-identity certificate. -/
structure TheorySpecializationCertificate where
  leftTheory : KineticsTheoryId
  rightTheory : KineticsTheoryId
  certificate : DefinitionalIdentityCertificate InhibitionContext

/-- MIX to COMP: `mixedRate V K S alpha 1` is definitionally
`competitiveRate V K S alpha`. -/
noncomputable def mixCompSpecializationCertificate :
    DefinitionalIdentityCertificate InhibitionContext where
  left := theoryStatement .MIX "kin.inh.mixedRate"
  right := theoryStatement .COMP "kin.inh.competitiveRate"
  leftContext := InhibitionContext
  rightContext := InhibitionContext
  codomain := ℝ
  leftTranslation := id
  rightTranslation := id
  leftTerm := fun p => mixedRate p.V p.K p.S p.alpha 1
  rightTerm := fun p => competitiveRate p.V p.K p.S p.alpha
  premises := []
  same := DefEq.refl

/-- First-class MIX-COMP specialization package. -/
noncomputable def mixCompSpecialization : TheorySpecializationCertificate where
  leftTheory := .MIX
  rightTheory := .COMP
  certificate := mixCompSpecializationCertificate

/-- MIX to NCOMP: `mixedRate V K S alpha alpha` is definitionally
`noncompetitiveRate V K S alpha` at `alpha = beta`. -/
noncomputable def mixNcompSpecializationCertificate :
    DefinitionalIdentityCertificate InhibitionContext where
  left := theoryStatement .MIX "kin.inh.mixedRate"
  right := theoryStatement .NCOMP "kin.inh.noncompetitiveRate"
  leftContext := InhibitionContext
  rightContext := InhibitionContext
  codomain := ℝ
  leftTranslation := id
  rightTranslation := id
  leftTerm := fun p => mixedRate p.V p.K p.S p.alpha p.alpha
  rightTerm := fun p => noncompetitiveRate p.V p.K p.S p.alpha
  premises := []
  same := DefEq.refl

/-- First-class MIX-NCOMP specialization package. -/
noncomputable def mixNcompSpecialization : TheorySpecializationCertificate where
  leftTheory := .MIX
  rightTheory := .NCOMP
  certificate := mixNcompSpecializationCertificate

/-- MIX to UNCOMP: `mixedRate V K S 1 alpha` is definitionally
`uncompetitiveRate V K S alpha` at `alpha = 1`. -/
noncomputable def mixUncompSpecializationCertificate :
    DefinitionalIdentityCertificate InhibitionContext where
  left := theoryStatement .MIX "kin.inh.mixedRate"
  right := theoryStatement .UNCOMP "kin.inh.uncompetitiveRate"
  leftContext := InhibitionContext
  rightContext := InhibitionContext
  codomain := ℝ
  leftTranslation := id
  rightTranslation := id
  leftTerm := fun p => mixedRate p.V p.K p.S 1 p.alpha
  rightTerm := fun p => uncompetitiveRate p.V p.K p.S p.alpha
  premises := []
  same := DefEq.refl

/-- First-class MIX-UNCOMP specialization package. -/
noncomputable def mixUncompSpecialization : TheorySpecializationCertificate where
  leftTheory := .MIX
  rightTheory := .UNCOMP
  certificate := mixUncompSpecializationCertificate

/-! ## Kind, status, theory-ID, and premise pins -/

/-- MIX-COMP has the definitional-identity kind. -/
theorem mixCompSpecialization_kind :
    certificateKind (.definitionalIdentity mixCompSpecializationCertificate) =
      .definitionalIdentity := rfl

/-- MIX-COMP is certified under the definitional-identity status rule. -/
theorem mixCompSpecialization_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.definitionalIdentity mixCompSpecializationCertificate)) =
      true := rfl

/-- MIX-COMP carries first-class MIX and COMP theory IDs. -/
theorem mixCompSpecialization_theories :
    mixCompSpecialization.leftTheory = .MIX ∧
      mixCompSpecialization.rightTheory = .COMP :=
  ⟨rfl, rfl⟩

/-- MIX-COMP has no hidden premises. -/
theorem mixCompSpecialization_premises :
    premiseIDs mixCompSpecializationCertificate.premises = [] := rfl

/-- MIX-NCOMP has the definitional-identity kind. -/
theorem mixNcompSpecialization_kind :
    certificateKind (.definitionalIdentity mixNcompSpecializationCertificate) =
      .definitionalIdentity := rfl

/-- MIX-NCOMP is certified under the definitional-identity status rule. -/
theorem mixNcompSpecialization_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.definitionalIdentity mixNcompSpecializationCertificate)) =
      true := rfl

/-- MIX-NCOMP carries first-class MIX and NCOMP theory IDs. -/
theorem mixNcompSpecialization_theories :
    mixNcompSpecialization.leftTheory = .MIX ∧
      mixNcompSpecialization.rightTheory = .NCOMP :=
  ⟨rfl, rfl⟩

/-- MIX-NCOMP has no hidden premises. -/
theorem mixNcompSpecialization_premises :
    premiseIDs mixNcompSpecializationCertificate.premises = [] := rfl

/-- MIX-UNCOMP has the definitional-identity kind. -/
theorem mixUncompSpecialization_kind :
    certificateKind (.definitionalIdentity mixUncompSpecializationCertificate) =
      .definitionalIdentity := rfl

/-- MIX-UNCOMP is certified under the definitional-identity status rule. -/
theorem mixUncompSpecialization_status :
    AuditStatus.certified.compatibleWith
        (certificateKind (.definitionalIdentity mixUncompSpecializationCertificate)) =
      true := rfl

/-- MIX-UNCOMP carries first-class MIX and UNCOMP theory IDs. -/
theorem mixUncompSpecialization_theories :
    mixUncompSpecialization.leftTheory = .MIX ∧
      mixUncompSpecialization.rightTheory = .UNCOMP :=
  ⟨rfl, rfl⟩

/-- MIX-UNCOMP has no hidden premises. -/
theorem mixUncompSpecialization_premises :
    premiseIDs mixUncompSpecializationCertificate.premises = [] := rfl

/-! ## Single-point tag refutations -/

/-- COMP alpha=3 versus NCOMP alpha=2 at V=2,K=1,S=1. Both rates are 1/2. -/
def compNcompPair : SinglePointPair where
  left := { V := 2, K := 1, S := 1, alpha := 3, tag := .competitive }
  right := { V := 2, K := 1, S := 1, alpha := 2, tag := .noncompetitive }

/-- The COMP-NCOMP pair matches at a single point. -/
theorem compNcompPair_sameRate : sameSinglePointRate compNcompPair := by
  have h := ChemGenealogy.Kinetics.singlePoint_three_models_agree
  unfold sameSinglePointRate SinglePointRecord.rate compNcompPair rateAt
  rw [h.1, h.2.2]

/-- The COMP-NCOMP pair carries distinct mechanism tags. -/
theorem compNcompPair_tagsDiffer : ¬ sameMechanismTag compNcompPair := by
  unfold sameMechanismTag compNcompPair
  decide

/-- Object-level COMP-NCOMP tag-entailment refutation. -/
theorem compNcompPair_refutes :
    sameSinglePointRate compNcompPair ∧ ¬ sameMechanismTag compNcompPair :=
  ⟨compNcompPair_sameRate, compNcompPair_tagsDiffer⟩

/-- Ready refutation certificate for COMP-NCOMP. -/
noncomputable def compNcompSinglePointRefutationCertificate :
    RefutationCertificate SinglePointPair where
  left := theoryStatement .COMP "kin.inh.sameSinglePointRate"
  right := theoryStatement .NCOMP "kin.inh.sameMechanismTag"
  premises := [ChemGenealogy.Kinetics.Audit.singlePointPairPositive]
  antecedent := sameSinglePointRate
  consequent := sameMechanismTag
  witness := compNcompPair
  premise_holds := by
    intro p hp
    have hp_eq : p = ChemGenealogy.Kinetics.Audit.singlePointPairPositive := by
      simpa using hp
    subst p
    norm_num [ChemGenealogy.Kinetics.Audit.singlePointPairPositive, compNcompPair]
  antecedent_holds := compNcompPair_sameRate
  consequent_fails := compNcompPair_tagsDiffer

/-- COMP-NCOMP has the refutation kind. -/
theorem compNcompSinglePointRefutation_kind :
    certificateKind (.refutation compNcompSinglePointRefutationCertificate) =
      .refutation := rfl

/-- COMP-NCOMP is refuted under the refutation status rule. -/
theorem compNcompSinglePointRefutation_status :
    AuditStatus.refuted.compatibleWith
        (certificateKind (.refutation compNcompSinglePointRefutationCertificate)) =
      true := rfl

/-- COMP-NCOMP carries the explicit same-condition positivity premise. -/
theorem compNcompSinglePointRefutation_premises :
    premiseIDs compNcompSinglePointRefutationCertificate.premises =
      ["kin.inh.singlePoint.pairPositive"] := rfl

/-- NCOMP alpha=2 versus UNCOMP alpha=3 at V=2,K=1,S=1. Both rates are 1/2. -/
def ncompUncompPair : SinglePointPair where
  left := { V := 2, K := 1, S := 1, alpha := 2, tag := .noncompetitive }
  right := { V := 2, K := 1, S := 1, alpha := 3, tag := .uncompetitive }

/-- The NCOMP-UNCOMP pair matches at a single point. -/
theorem ncompUncompPair_sameRate : sameSinglePointRate ncompUncompPair := by
  have h := ChemGenealogy.Kinetics.singlePoint_three_models_agree
  unfold sameSinglePointRate SinglePointRecord.rate ncompUncompPair rateAt
  rw [h.2.2, h.2.1]

/-- The NCOMP-UNCOMP pair carries distinct mechanism tags. -/
theorem ncompUncompPair_tagsDiffer : ¬ sameMechanismTag ncompUncompPair := by
  unfold sameMechanismTag ncompUncompPair
  decide

/-- Object-level NCOMP-UNCOMP tag-entailment refutation. -/
theorem ncompUncompPair_refutes :
    sameSinglePointRate ncompUncompPair ∧ ¬ sameMechanismTag ncompUncompPair :=
  ⟨ncompUncompPair_sameRate, ncompUncompPair_tagsDiffer⟩

/-- Ready refutation certificate for NCOMP-UNCOMP. -/
noncomputable def ncompUncompSinglePointRefutationCertificate :
    RefutationCertificate SinglePointPair where
  left := theoryStatement .NCOMP "kin.inh.sameSinglePointRate"
  right := theoryStatement .UNCOMP "kin.inh.sameMechanismTag"
  premises := [ChemGenealogy.Kinetics.Audit.singlePointPairPositive]
  antecedent := sameSinglePointRate
  consequent := sameMechanismTag
  witness := ncompUncompPair
  premise_holds := by
    intro p hp
    have hp_eq : p = ChemGenealogy.Kinetics.Audit.singlePointPairPositive := by
      simpa using hp
    subst p
    norm_num [ChemGenealogy.Kinetics.Audit.singlePointPairPositive, ncompUncompPair]
  antecedent_holds := ncompUncompPair_sameRate
  consequent_fails := ncompUncompPair_tagsDiffer

/-- NCOMP-UNCOMP has the refutation kind. -/
theorem ncompUncompSinglePointRefutation_kind :
    certificateKind (.refutation ncompUncompSinglePointRefutationCertificate) =
      .refutation := rfl

/-- NCOMP-UNCOMP is refuted under the refutation status rule. -/
theorem ncompUncompSinglePointRefutation_status :
    AuditStatus.refuted.compatibleWith
        (certificateKind (.refutation ncompUncompSinglePointRefutationCertificate)) =
      true := rfl

/-- NCOMP-UNCOMP carries the explicit same-condition positivity premise. -/
theorem ncompUncompSinglePointRefutation_premises :
    premiseIDs ncompUncompSinglePointRefutationCertificate.premises =
      ["kin.inh.singlePoint.pairPositive"] := rfl

end PairCertificates
end Kinetics
end ChemGenealogy
