import Jacobson.CertificateGramRankArray
import Jacobson.CertificateRootedFamilyEntry
import Jacobson.CertificateCandidateGramShapes.Part000To008
import Jacobson.CertificateStationarityCandidateGramParts.Data00
import Jacobson.CertificateCandidateGramShapes.Part008To016
import Jacobson.CertificateCandidateGramShapes.Part016To024
import Jacobson.CertificateStationarityCandidateGramParts.Data12
import Jacobson.CertificateCandidateGramShapes.Part024To032
import Jacobson.CertificateCandidateGramShapes.Part032To040
import Jacobson.CertificateCandidateGramShapes.Part040To048
import Jacobson.CertificateCandidateGramShapes.Part048To056
import Jacobson.CertificateCandidateGramShapes.Part056To064
import Jacobson.CertificateCandidateGramShapes.Part064To072
import Jacobson.CertificateCandidateGramShapes.Part072To080
import Jacobson.CertificateCandidateGramShapes.Part080To088
import Jacobson.CertificateCandidateGramShapes.Part088To096
import Jacobson.CertificateCandidateGramShapes.Part096To104
import Jacobson.CertificateCandidateGramShapes.Part104To112
import Jacobson.CertificateCandidateGramShapes.Part112To115

noncomputable section

namespace Jacobson.Certificate.Stationarity.CandidateMixedGram

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup0 : FamilyLookup := FamilyLookup.withEntry shape0 CandidateGramData.entry0

private theorem size0 : CandidateGramData.rows0.all (fun r => r.values.size == 10) = true := by
  decide +kernel

theorem valid0 : lookup0.family.factor.usesRootOnly lookup0.family.scheme.size ∧
    FactorSound lookup0.family.scheme lookup0.family.rootMask lookup0.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup0.family.dimension lookup0.family.values.toList v := by
  refine ⟨sign0.1, sign0.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 10 (entryCoefficients 10 (rankArrayEntry CandidateGramData.rows0)) v
  exact rankArrayEntry_psd 10 _ (rankArrayShape _ 10 size0) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup14 : FamilyLookup := FamilyLookup.withEntry shape14 (fun _ _ => 0)

private theorem size14 : ([] : List RankArray).all (fun r => r.values.size == 4) = true := by
  decide +kernel

theorem valid14 : lookup14.family.factor.usesRootOnly lookup14.family.scheme.size ∧
    FactorSound lookup14.family.scheme lookup14.family.rootMask lookup14.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup14.family.dimension lookup14.family.values.toList v := by
  refine ⟨sign14.1, sign14.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 4 (entryCoefficients 4 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 4 _ (rankArrayShape _ 4 size14) v

def lookup15 : FamilyLookup := FamilyLookup.withEntry shape15 (fun _ _ => 0)

private theorem size15 : ([] : List RankArray).all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid15 : lookup15.family.factor.usesRootOnly lookup15.family.scheme.size ∧
    FactorSound lookup15.family.scheme lookup15.family.rootMask lookup15.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup15.family.dimension lookup15.family.values.toList v := by
  refine ⟨sign15.1, sign15.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size15) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup16 : FamilyLookup := FamilyLookup.withEntry shape16 CandidateGramData.entry16

private theorem size16 : CandidateGramData.rows16.all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid16 : lookup16.family.factor.usesRootOnly lookup16.family.scheme.size ∧
    FactorSound lookup16.family.scheme lookup16.family.rootMask lookup16.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup16.family.dimension lookup16.family.values.toList v := by
  refine ⟨sign16.1, sign16.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry CandidateGramData.rows16)) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size16) v

def lookup17 : FamilyLookup := FamilyLookup.withEntry shape17 CandidateGramData.entry17

private theorem size17 : CandidateGramData.rows17.all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid17 : lookup17.family.factor.usesRootOnly lookup17.family.scheme.size ∧
    FactorSound lookup17.family.scheme lookup17.family.rootMask lookup17.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup17.family.dimension lookup17.family.values.toList v := by
  refine ⟨sign17.1, sign17.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry CandidateGramData.rows17)) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size17) v

def lookup18 : FamilyLookup := FamilyLookup.withEntry shape18 (fun _ _ => 0)

private theorem size18 : ([] : List RankArray).all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid18 : lookup18.family.factor.usesRootOnly lookup18.family.scheme.size ∧
    FactorSound lookup18.family.scheme lookup18.family.rootMask lookup18.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup18.family.dimension lookup18.family.values.toList v := by
  refine ⟨sign18.1, sign18.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size18) v

def lookup19 : FamilyLookup := FamilyLookup.withEntry shape19 (fun _ _ => 0)

private theorem size19 : ([] : List RankArray).all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid19 : lookup19.family.factor.usesRootOnly lookup19.family.scheme.size ∧
    FactorSound lookup19.family.scheme lookup19.family.rootMask lookup19.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup19.family.dimension lookup19.family.values.toList v := by
  refine ⟨sign19.1, sign19.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size19) v

def lookup20 : FamilyLookup := FamilyLookup.withEntry shape20 (fun _ _ => 0)

private theorem size20 : ([] : List RankArray).all (fun r => r.values.size == 20) = true := by
  decide +kernel

theorem valid20 : lookup20.family.factor.usesRootOnly lookup20.family.scheme.size ∧
    FactorSound lookup20.family.scheme lookup20.family.rootMask lookup20.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup20.family.dimension lookup20.family.values.toList v := by
  refine ⟨sign20.1, sign20.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 20 (entryCoefficients 20 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 20 _ (rankArrayShape _ 20 size20) v

def lookup21 : FamilyLookup := FamilyLookup.withEntry shape21 (fun _ _ => 0)

private theorem size21 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid21 : lookup21.family.factor.usesRootOnly lookup21.family.scheme.size ∧
    FactorSound lookup21.family.scheme lookup21.family.rootMask lookup21.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup21.family.dimension lookup21.family.values.toList v := by
  refine ⟨sign21.1, sign21.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size21) v

def lookup22 : FamilyLookup := FamilyLookup.withEntry shape22 (fun _ _ => 0)

private theorem size22 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid22 : lookup22.family.factor.usesRootOnly lookup22.family.scheme.size ∧
    FactorSound lookup22.family.scheme lookup22.family.rootMask lookup22.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup22.family.dimension lookup22.family.values.toList v := by
  refine ⟨sign22.1, sign22.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size22) v

def lookup23 : FamilyLookup := FamilyLookup.withEntry shape23 (fun _ _ => 0)

private theorem size23 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid23 : lookup23.family.factor.usesRootOnly lookup23.family.scheme.size ∧
    FactorSound lookup23.family.scheme lookup23.family.rootMask lookup23.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup23.family.dimension lookup23.family.values.toList v := by
  refine ⟨sign23.1, sign23.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size23) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup24 : FamilyLookup := FamilyLookup.withEntry shape24 (fun _ _ => 0)

private theorem size24 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid24 : lookup24.family.factor.usesRootOnly lookup24.family.scheme.size ∧
    FactorSound lookup24.family.scheme lookup24.family.rootMask lookup24.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup24.family.dimension lookup24.family.values.toList v := by
  refine ⟨sign24.1, sign24.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size24) v

def lookup25 : FamilyLookup := FamilyLookup.withEntry shape25 (fun _ _ => 0)

private theorem size25 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid25 : lookup25.family.factor.usesRootOnly lookup25.family.scheme.size ∧
    FactorSound lookup25.family.scheme lookup25.family.rootMask lookup25.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup25.family.dimension lookup25.family.values.toList v := by
  refine ⟨sign25.1, sign25.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size25) v

def lookup26 : FamilyLookup := FamilyLookup.withEntry shape26 (fun _ _ => 0)

private theorem size26 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid26 : lookup26.family.factor.usesRootOnly lookup26.family.scheme.size ∧
    FactorSound lookup26.family.scheme lookup26.family.rootMask lookup26.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup26.family.dimension lookup26.family.values.toList v := by
  refine ⟨sign26.1, sign26.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size26) v

def lookup27 : FamilyLookup := FamilyLookup.withEntry shape27 (fun _ _ => 0)

private theorem size27 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid27 : lookup27.family.factor.usesRootOnly lookup27.family.scheme.size ∧
    FactorSound lookup27.family.scheme lookup27.family.rootMask lookup27.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup27.family.dimension lookup27.family.values.toList v := by
  refine ⟨sign27.1, sign27.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size27) v

def lookup28 : FamilyLookup := FamilyLookup.withEntry shape28 CandidateGramData.entry28

private theorem size28 : CandidateGramData.rows28.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid28 : lookup28.family.factor.usesRootOnly lookup28.family.scheme.size ∧
    FactorSound lookup28.family.scheme lookup28.family.rootMask lookup28.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup28.family.dimension lookup28.family.values.toList v := by
  refine ⟨sign28.1, sign28.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows28)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size28) v

def lookup29 : FamilyLookup := FamilyLookup.withEntry shape29 (fun _ _ => 0)

private theorem size29 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid29 : lookup29.family.factor.usesRootOnly lookup29.family.scheme.size ∧
    FactorSound lookup29.family.scheme lookup29.family.rootMask lookup29.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup29.family.dimension lookup29.family.values.toList v := by
  refine ⟨sign29.1, sign29.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size29) v

def lookup30 : FamilyLookup := FamilyLookup.withEntry shape30 CandidateGramData.entry30

private theorem size30 : CandidateGramData.rows30.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid30 : lookup30.family.factor.usesRootOnly lookup30.family.scheme.size ∧
    FactorSound lookup30.family.scheme lookup30.family.rootMask lookup30.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup30.family.dimension lookup30.family.values.toList v := by
  refine ⟨sign30.1, sign30.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows30)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size30) v

def lookup31 : FamilyLookup := FamilyLookup.withEntry shape31 (fun _ _ => 0)

private theorem size31 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid31 : lookup31.family.factor.usesRootOnly lookup31.family.scheme.size ∧
    FactorSound lookup31.family.scheme lookup31.family.rootMask lookup31.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup31.family.dimension lookup31.family.values.toList v := by
  refine ⟨sign31.1, sign31.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size31) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup32 : FamilyLookup := FamilyLookup.withEntry shape32 CandidateGramData.entry32

private theorem size32 : CandidateGramData.rows32.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid32 : lookup32.family.factor.usesRootOnly lookup32.family.scheme.size ∧
    FactorSound lookup32.family.scheme lookup32.family.rootMask lookup32.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup32.family.dimension lookup32.family.values.toList v := by
  refine ⟨sign32.1, sign32.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows32)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size32) v

def lookup33 : FamilyLookup := FamilyLookup.withEntry shape33 (fun _ _ => 0)

private theorem size33 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid33 : lookup33.family.factor.usesRootOnly lookup33.family.scheme.size ∧
    FactorSound lookup33.family.scheme lookup33.family.rootMask lookup33.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup33.family.dimension lookup33.family.values.toList v := by
  refine ⟨sign33.1, sign33.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size33) v

def lookup34 : FamilyLookup := FamilyLookup.withEntry shape34 CandidateGramData.entry34

private theorem size34 : CandidateGramData.rows34.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid34 : lookup34.family.factor.usesRootOnly lookup34.family.scheme.size ∧
    FactorSound lookup34.family.scheme lookup34.family.rootMask lookup34.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup34.family.dimension lookup34.family.values.toList v := by
  refine ⟨sign34.1, sign34.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows34)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size34) v

def lookup35 : FamilyLookup := FamilyLookup.withEntry shape35 (fun _ _ => 0)

private theorem size35 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid35 : lookup35.family.factor.usesRootOnly lookup35.family.scheme.size ∧
    FactorSound lookup35.family.scheme lookup35.family.rootMask lookup35.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup35.family.dimension lookup35.family.values.toList v := by
  refine ⟨sign35.1, sign35.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size35) v

def lookup36 : FamilyLookup := FamilyLookup.withEntry shape36 (fun _ _ => 0)

private theorem size36 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid36 : lookup36.family.factor.usesRootOnly lookup36.family.scheme.size ∧
    FactorSound lookup36.family.scheme lookup36.family.rootMask lookup36.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup36.family.dimension lookup36.family.values.toList v := by
  refine ⟨sign36.1, sign36.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size36) v

def lookup37 : FamilyLookup := FamilyLookup.withEntry shape37 (fun _ _ => 0)

private theorem size37 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid37 : lookup37.family.factor.usesRootOnly lookup37.family.scheme.size ∧
    FactorSound lookup37.family.scheme lookup37.family.rootMask lookup37.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup37.family.dimension lookup37.family.values.toList v := by
  refine ⟨sign37.1, sign37.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size37) v

def lookup38 : FamilyLookup := FamilyLookup.withEntry shape38 (fun _ _ => 0)

private theorem size38 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid38 : lookup38.family.factor.usesRootOnly lookup38.family.scheme.size ∧
    FactorSound lookup38.family.scheme lookup38.family.rootMask lookup38.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup38.family.dimension lookup38.family.values.toList v := by
  refine ⟨sign38.1, sign38.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size38) v

def lookup39 : FamilyLookup := FamilyLookup.withEntry shape39 CandidateGramData.entry39

private theorem size39 : CandidateGramData.rows39.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid39 : lookup39.family.factor.usesRootOnly lookup39.family.scheme.size ∧
    FactorSound lookup39.family.scheme lookup39.family.rootMask lookup39.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup39.family.dimension lookup39.family.values.toList v := by
  refine ⟨sign39.1, sign39.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows39)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size39) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup40 : FamilyLookup := FamilyLookup.withEntry shape40 (fun _ _ => 0)

private theorem size40 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid40 : lookup40.family.factor.usesRootOnly lookup40.family.scheme.size ∧
    FactorSound lookup40.family.scheme lookup40.family.rootMask lookup40.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup40.family.dimension lookup40.family.values.toList v := by
  refine ⟨sign40.1, sign40.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size40) v

def lookup41 : FamilyLookup := FamilyLookup.withEntry shape41 (fun _ _ => 0)

private theorem size41 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid41 : lookup41.family.factor.usesRootOnly lookup41.family.scheme.size ∧
    FactorSound lookup41.family.scheme lookup41.family.rootMask lookup41.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup41.family.dimension lookup41.family.values.toList v := by
  refine ⟨sign41.1, sign41.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size41) v

def lookup42 : FamilyLookup := FamilyLookup.withEntry shape42 CandidateGramData.entry42

private theorem size42 : CandidateGramData.rows42.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid42 : lookup42.family.factor.usesRootOnly lookup42.family.scheme.size ∧
    FactorSound lookup42.family.scheme lookup42.family.rootMask lookup42.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup42.family.dimension lookup42.family.values.toList v := by
  refine ⟨sign42.1, sign42.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows42)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size42) v

def lookup43 : FamilyLookup := FamilyLookup.withEntry shape43 (fun _ _ => 0)

private theorem size43 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid43 : lookup43.family.factor.usesRootOnly lookup43.family.scheme.size ∧
    FactorSound lookup43.family.scheme lookup43.family.rootMask lookup43.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup43.family.dimension lookup43.family.values.toList v := by
  refine ⟨sign43.1, sign43.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size43) v

def lookup44 : FamilyLookup := FamilyLookup.withEntry shape44 (fun _ _ => 0)

private theorem size44 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid44 : lookup44.family.factor.usesRootOnly lookup44.family.scheme.size ∧
    FactorSound lookup44.family.scheme lookup44.family.rootMask lookup44.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup44.family.dimension lookup44.family.values.toList v := by
  refine ⟨sign44.1, sign44.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size44) v

def lookup45 : FamilyLookup := FamilyLookup.withEntry shape45 (fun _ _ => 0)

private theorem size45 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid45 : lookup45.family.factor.usesRootOnly lookup45.family.scheme.size ∧
    FactorSound lookup45.family.scheme lookup45.family.rootMask lookup45.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup45.family.dimension lookup45.family.values.toList v := by
  refine ⟨sign45.1, sign45.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size45) v

def lookup46 : FamilyLookup := FamilyLookup.withEntry shape46 (fun _ _ => 0)

private theorem size46 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid46 : lookup46.family.factor.usesRootOnly lookup46.family.scheme.size ∧
    FactorSound lookup46.family.scheme lookup46.family.rootMask lookup46.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup46.family.dimension lookup46.family.values.toList v := by
  refine ⟨sign46.1, sign46.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size46) v

def lookup47 : FamilyLookup := FamilyLookup.withEntry shape47 (fun _ _ => 0)

private theorem size47 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid47 : lookup47.family.factor.usesRootOnly lookup47.family.scheme.size ∧
    FactorSound lookup47.family.scheme lookup47.family.rootMask lookup47.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup47.family.dimension lookup47.family.values.toList v := by
  refine ⟨sign47.1, sign47.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size47) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup48 : FamilyLookup := FamilyLookup.withEntry shape48 (fun _ _ => 0)

private theorem size48 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid48 : lookup48.family.factor.usesRootOnly lookup48.family.scheme.size ∧
    FactorSound lookup48.family.scheme lookup48.family.rootMask lookup48.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup48.family.dimension lookup48.family.values.toList v := by
  refine ⟨sign48.1, sign48.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size48) v

def lookup49 : FamilyLookup := FamilyLookup.withEntry shape49 (fun _ _ => 0)

private theorem size49 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid49 : lookup49.family.factor.usesRootOnly lookup49.family.scheme.size ∧
    FactorSound lookup49.family.scheme lookup49.family.rootMask lookup49.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup49.family.dimension lookup49.family.values.toList v := by
  refine ⟨sign49.1, sign49.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size49) v

def lookup50 : FamilyLookup := FamilyLookup.withEntry shape50 CandidateGramData.entry50

private theorem size50 : CandidateGramData.rows50.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid50 : lookup50.family.factor.usesRootOnly lookup50.family.scheme.size ∧
    FactorSound lookup50.family.scheme lookup50.family.rootMask lookup50.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup50.family.dimension lookup50.family.values.toList v := by
  refine ⟨sign50.1, sign50.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows50)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size50) v

def lookup51 : FamilyLookup := FamilyLookup.withEntry shape51 (fun _ _ => 0)

private theorem size51 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid51 : lookup51.family.factor.usesRootOnly lookup51.family.scheme.size ∧
    FactorSound lookup51.family.scheme lookup51.family.rootMask lookup51.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup51.family.dimension lookup51.family.values.toList v := by
  refine ⟨sign51.1, sign51.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size51) v

def lookup52 : FamilyLookup := FamilyLookup.withEntry shape52 (fun _ _ => 0)

private theorem size52 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid52 : lookup52.family.factor.usesRootOnly lookup52.family.scheme.size ∧
    FactorSound lookup52.family.scheme lookup52.family.rootMask lookup52.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup52.family.dimension lookup52.family.values.toList v := by
  refine ⟨sign52.1, sign52.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size52) v

def lookup53 : FamilyLookup := FamilyLookup.withEntry shape53 (fun _ _ => 0)

private theorem size53 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid53 : lookup53.family.factor.usesRootOnly lookup53.family.scheme.size ∧
    FactorSound lookup53.family.scheme lookup53.family.rootMask lookup53.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup53.family.dimension lookup53.family.values.toList v := by
  refine ⟨sign53.1, sign53.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size53) v

def lookup54 : FamilyLookup := FamilyLookup.withEntry shape54 (fun _ _ => 0)

private theorem size54 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid54 : lookup54.family.factor.usesRootOnly lookup54.family.scheme.size ∧
    FactorSound lookup54.family.scheme lookup54.family.rootMask lookup54.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup54.family.dimension lookup54.family.values.toList v := by
  refine ⟨sign54.1, sign54.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size54) v

def lookup55 : FamilyLookup := FamilyLookup.withEntry shape55 (fun _ _ => 0)

private theorem size55 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid55 : lookup55.family.factor.usesRootOnly lookup55.family.scheme.size ∧
    FactorSound lookup55.family.scheme lookup55.family.rootMask lookup55.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup55.family.dimension lookup55.family.values.toList v := by
  refine ⟨sign55.1, sign55.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size55) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup56 : FamilyLookup := FamilyLookup.withEntry shape56 CandidateGramData.entry56

private theorem size56 : CandidateGramData.rows56.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid56 : lookup56.family.factor.usesRootOnly lookup56.family.scheme.size ∧
    FactorSound lookup56.family.scheme lookup56.family.rootMask lookup56.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup56.family.dimension lookup56.family.values.toList v := by
  refine ⟨sign56.1, sign56.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows56)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size56) v

def lookup57 : FamilyLookup := FamilyLookup.withEntry shape57 (fun _ _ => 0)

private theorem size57 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid57 : lookup57.family.factor.usesRootOnly lookup57.family.scheme.size ∧
    FactorSound lookup57.family.scheme lookup57.family.rootMask lookup57.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup57.family.dimension lookup57.family.values.toList v := by
  refine ⟨sign57.1, sign57.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size57) v

def lookup58 : FamilyLookup := FamilyLookup.withEntry shape58 (fun _ _ => 0)

private theorem size58 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid58 : lookup58.family.factor.usesRootOnly lookup58.family.scheme.size ∧
    FactorSound lookup58.family.scheme lookup58.family.rootMask lookup58.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup58.family.dimension lookup58.family.values.toList v := by
  refine ⟨sign58.1, sign58.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size58) v

def lookup59 : FamilyLookup := FamilyLookup.withEntry shape59 (fun _ _ => 0)

private theorem size59 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid59 : lookup59.family.factor.usesRootOnly lookup59.family.scheme.size ∧
    FactorSound lookup59.family.scheme lookup59.family.rootMask lookup59.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup59.family.dimension lookup59.family.values.toList v := by
  refine ⟨sign59.1, sign59.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size59) v

def lookup60 : FamilyLookup := FamilyLookup.withEntry shape60 (fun _ _ => 0)

private theorem size60 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid60 : lookup60.family.factor.usesRootOnly lookup60.family.scheme.size ∧
    FactorSound lookup60.family.scheme lookup60.family.rootMask lookup60.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup60.family.dimension lookup60.family.values.toList v := by
  refine ⟨sign60.1, sign60.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size60) v

def lookup61 : FamilyLookup := FamilyLookup.withEntry shape61 CandidateGramData.entry61

private theorem size61 : CandidateGramData.rows61.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid61 : lookup61.family.factor.usesRootOnly lookup61.family.scheme.size ∧
    FactorSound lookup61.family.scheme lookup61.family.rootMask lookup61.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup61.family.dimension lookup61.family.values.toList v := by
  refine ⟨sign61.1, sign61.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows61)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size61) v

def lookup62 : FamilyLookup := FamilyLookup.withEntry shape62 (fun _ _ => 0)

private theorem size62 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid62 : lookup62.family.factor.usesRootOnly lookup62.family.scheme.size ∧
    FactorSound lookup62.family.scheme lookup62.family.rootMask lookup62.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup62.family.dimension lookup62.family.values.toList v := by
  refine ⟨sign62.1, sign62.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size62) v

def lookup63 : FamilyLookup := FamilyLookup.withEntry shape63 (fun _ _ => 0)

private theorem size63 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid63 : lookup63.family.factor.usesRootOnly lookup63.family.scheme.size ∧
    FactorSound lookup63.family.scheme lookup63.family.rootMask lookup63.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup63.family.dimension lookup63.family.values.toList v := by
  refine ⟨sign63.1, sign63.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size63) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup64 : FamilyLookup := FamilyLookup.withEntry shape64 (fun _ _ => 0)

private theorem size64 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid64 : lookup64.family.factor.usesRootOnly lookup64.family.scheme.size ∧
    FactorSound lookup64.family.scheme lookup64.family.rootMask lookup64.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup64.family.dimension lookup64.family.values.toList v := by
  refine ⟨sign64.1, sign64.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size64) v

def lookup65 : FamilyLookup := FamilyLookup.withEntry shape65 (fun _ _ => 0)

private theorem size65 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid65 : lookup65.family.factor.usesRootOnly lookup65.family.scheme.size ∧
    FactorSound lookup65.family.scheme lookup65.family.rootMask lookup65.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup65.family.dimension lookup65.family.values.toList v := by
  refine ⟨sign65.1, sign65.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size65) v

def lookup66 : FamilyLookup := FamilyLookup.withEntry shape66 (fun _ _ => 0)

private theorem size66 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid66 : lookup66.family.factor.usesRootOnly lookup66.family.scheme.size ∧
    FactorSound lookup66.family.scheme lookup66.family.rootMask lookup66.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup66.family.dimension lookup66.family.values.toList v := by
  refine ⟨sign66.1, sign66.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size66) v

def lookup67 : FamilyLookup := FamilyLookup.withEntry shape67 (fun _ _ => 0)

private theorem size67 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid67 : lookup67.family.factor.usesRootOnly lookup67.family.scheme.size ∧
    FactorSound lookup67.family.scheme lookup67.family.rootMask lookup67.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup67.family.dimension lookup67.family.values.toList v := by
  refine ⟨sign67.1, sign67.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size67) v

def lookup68 : FamilyLookup := FamilyLookup.withEntry shape68 (fun _ _ => 0)

private theorem size68 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid68 : lookup68.family.factor.usesRootOnly lookup68.family.scheme.size ∧
    FactorSound lookup68.family.scheme lookup68.family.rootMask lookup68.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup68.family.dimension lookup68.family.values.toList v := by
  refine ⟨sign68.1, sign68.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size68) v

def lookup69 : FamilyLookup := FamilyLookup.withEntry shape69 (fun _ _ => 0)

private theorem size69 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid69 : lookup69.family.factor.usesRootOnly lookup69.family.scheme.size ∧
    FactorSound lookup69.family.scheme lookup69.family.rootMask lookup69.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup69.family.dimension lookup69.family.values.toList v := by
  refine ⟨sign69.1, sign69.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size69) v

def lookup70 : FamilyLookup := FamilyLookup.withEntry shape70 CandidateGramData.entry70

private theorem size70 : CandidateGramData.rows70.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid70 : lookup70.family.factor.usesRootOnly lookup70.family.scheme.size ∧
    FactorSound lookup70.family.scheme lookup70.family.rootMask lookup70.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup70.family.dimension lookup70.family.values.toList v := by
  refine ⟨sign70.1, sign70.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows70)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size70) v

def lookup71 : FamilyLookup := FamilyLookup.withEntry shape71 CandidateGramData.entry71

private theorem size71 : CandidateGramData.rows71.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid71 : lookup71.family.factor.usesRootOnly lookup71.family.scheme.size ∧
    FactorSound lookup71.family.scheme lookup71.family.rootMask lookup71.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup71.family.dimension lookup71.family.values.toList v := by
  refine ⟨sign71.1, sign71.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows71)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size71) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup72 : FamilyLookup := FamilyLookup.withEntry shape72 (fun _ _ => 0)

private theorem size72 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid72 : lookup72.family.factor.usesRootOnly lookup72.family.scheme.size ∧
    FactorSound lookup72.family.scheme lookup72.family.rootMask lookup72.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup72.family.dimension lookup72.family.values.toList v := by
  refine ⟨sign72.1, sign72.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size72) v

def lookup73 : FamilyLookup := FamilyLookup.withEntry shape73 (fun _ _ => 0)

private theorem size73 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid73 : lookup73.family.factor.usesRootOnly lookup73.family.scheme.size ∧
    FactorSound lookup73.family.scheme lookup73.family.rootMask lookup73.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup73.family.dimension lookup73.family.values.toList v := by
  refine ⟨sign73.1, sign73.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size73) v

def lookup74 : FamilyLookup := FamilyLookup.withEntry shape74 CandidateGramData.entry74

private theorem size74 : CandidateGramData.rows74.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid74 : lookup74.family.factor.usesRootOnly lookup74.family.scheme.size ∧
    FactorSound lookup74.family.scheme lookup74.family.rootMask lookup74.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup74.family.dimension lookup74.family.values.toList v := by
  refine ⟨sign74.1, sign74.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows74)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size74) v

def lookup75 : FamilyLookup := FamilyLookup.withEntry shape75 CandidateGramData.entry75

private theorem size75 : CandidateGramData.rows75.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid75 : lookup75.family.factor.usesRootOnly lookup75.family.scheme.size ∧
    FactorSound lookup75.family.scheme lookup75.family.rootMask lookup75.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup75.family.dimension lookup75.family.values.toList v := by
  refine ⟨sign75.1, sign75.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows75)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size75) v

def lookup76 : FamilyLookup := FamilyLookup.withEntry shape76 (fun _ _ => 0)

private theorem size76 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid76 : lookup76.family.factor.usesRootOnly lookup76.family.scheme.size ∧
    FactorSound lookup76.family.scheme lookup76.family.rootMask lookup76.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup76.family.dimension lookup76.family.values.toList v := by
  refine ⟨sign76.1, sign76.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size76) v

def lookup77 : FamilyLookup := FamilyLookup.withEntry shape77 (fun _ _ => 0)

private theorem size77 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid77 : lookup77.family.factor.usesRootOnly lookup77.family.scheme.size ∧
    FactorSound lookup77.family.scheme lookup77.family.rootMask lookup77.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup77.family.dimension lookup77.family.values.toList v := by
  refine ⟨sign77.1, sign77.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size77) v

def lookup78 : FamilyLookup := FamilyLookup.withEntry shape78 (fun _ _ => 0)

private theorem size78 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid78 : lookup78.family.factor.usesRootOnly lookup78.family.scheme.size ∧
    FactorSound lookup78.family.scheme lookup78.family.rootMask lookup78.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup78.family.dimension lookup78.family.values.toList v := by
  refine ⟨sign78.1, sign78.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size78) v

def lookup79 : FamilyLookup := FamilyLookup.withEntry shape79 CandidateGramData.entry79

private theorem size79 : CandidateGramData.rows79.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid79 : lookup79.family.factor.usesRootOnly lookup79.family.scheme.size ∧
    FactorSound lookup79.family.scheme lookup79.family.rootMask lookup79.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup79.family.dimension lookup79.family.values.toList v := by
  refine ⟨sign79.1, sign79.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows79)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size79) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup80 : FamilyLookup := FamilyLookup.withEntry shape80 CandidateGramData.entry80

private theorem size80 : CandidateGramData.rows80.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid80 : lookup80.family.factor.usesRootOnly lookup80.family.scheme.size ∧
    FactorSound lookup80.family.scheme lookup80.family.rootMask lookup80.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup80.family.dimension lookup80.family.values.toList v := by
  refine ⟨sign80.1, sign80.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows80)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size80) v

def lookup81 : FamilyLookup := FamilyLookup.withEntry shape81 (fun _ _ => 0)

private theorem size81 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid81 : lookup81.family.factor.usesRootOnly lookup81.family.scheme.size ∧
    FactorSound lookup81.family.scheme lookup81.family.rootMask lookup81.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup81.family.dimension lookup81.family.values.toList v := by
  refine ⟨sign81.1, sign81.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size81) v

def lookup82 : FamilyLookup := FamilyLookup.withEntry shape82 (fun _ _ => 0)

private theorem size82 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid82 : lookup82.family.factor.usesRootOnly lookup82.family.scheme.size ∧
    FactorSound lookup82.family.scheme lookup82.family.rootMask lookup82.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup82.family.dimension lookup82.family.values.toList v := by
  refine ⟨sign82.1, sign82.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size82) v

def lookup83 : FamilyLookup := FamilyLookup.withEntry shape83 (fun _ _ => 0)

private theorem size83 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid83 : lookup83.family.factor.usesRootOnly lookup83.family.scheme.size ∧
    FactorSound lookup83.family.scheme lookup83.family.rootMask lookup83.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup83.family.dimension lookup83.family.values.toList v := by
  refine ⟨sign83.1, sign83.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size83) v

def lookup84 : FamilyLookup := FamilyLookup.withEntry shape84 (fun _ _ => 0)

private theorem size84 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid84 : lookup84.family.factor.usesRootOnly lookup84.family.scheme.size ∧
    FactorSound lookup84.family.scheme lookup84.family.rootMask lookup84.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup84.family.dimension lookup84.family.values.toList v := by
  refine ⟨sign84.1, sign84.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size84) v

def lookup85 : FamilyLookup := FamilyLookup.withEntry shape85 (fun _ _ => 0)

private theorem size85 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid85 : lookup85.family.factor.usesRootOnly lookup85.family.scheme.size ∧
    FactorSound lookup85.family.scheme lookup85.family.rootMask lookup85.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup85.family.dimension lookup85.family.values.toList v := by
  refine ⟨sign85.1, sign85.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size85) v

def lookup86 : FamilyLookup := FamilyLookup.withEntry shape86 (fun _ _ => 0)

private theorem size86 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid86 : lookup86.family.factor.usesRootOnly lookup86.family.scheme.size ∧
    FactorSound lookup86.family.scheme lookup86.family.rootMask lookup86.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup86.family.dimension lookup86.family.values.toList v := by
  refine ⟨sign86.1, sign86.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size86) v

def lookup87 : FamilyLookup := FamilyLookup.withEntry shape87 (fun _ _ => 0)

private theorem size87 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid87 : lookup87.family.factor.usesRootOnly lookup87.family.scheme.size ∧
    FactorSound lookup87.family.scheme lookup87.family.rootMask lookup87.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup87.family.dimension lookup87.family.values.toList v := by
  refine ⟨sign87.1, sign87.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size87) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup88 : FamilyLookup := FamilyLookup.withEntry shape88 (fun _ _ => 0)

private theorem size88 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid88 : lookup88.family.factor.usesRootOnly lookup88.family.scheme.size ∧
    FactorSound lookup88.family.scheme lookup88.family.rootMask lookup88.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup88.family.dimension lookup88.family.values.toList v := by
  refine ⟨sign88.1, sign88.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size88) v

def lookup89 : FamilyLookup := FamilyLookup.withEntry shape89 (fun _ _ => 0)

private theorem size89 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid89 : lookup89.family.factor.usesRootOnly lookup89.family.scheme.size ∧
    FactorSound lookup89.family.scheme lookup89.family.rootMask lookup89.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup89.family.dimension lookup89.family.values.toList v := by
  refine ⟨sign89.1, sign89.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size89) v

def lookup90 : FamilyLookup := FamilyLookup.withEntry shape90 CandidateGramData.entry90

private theorem size90 : CandidateGramData.rows90.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid90 : lookup90.family.factor.usesRootOnly lookup90.family.scheme.size ∧
    FactorSound lookup90.family.scheme lookup90.family.rootMask lookup90.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup90.family.dimension lookup90.family.values.toList v := by
  refine ⟨sign90.1, sign90.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows90)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size90) v

def lookup91 : FamilyLookup := FamilyLookup.withEntry shape91 (fun _ _ => 0)

private theorem size91 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid91 : lookup91.family.factor.usesRootOnly lookup91.family.scheme.size ∧
    FactorSound lookup91.family.scheme lookup91.family.rootMask lookup91.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup91.family.dimension lookup91.family.values.toList v := by
  refine ⟨sign91.1, sign91.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size91) v

def lookup92 : FamilyLookup := FamilyLookup.withEntry shape92 (fun _ _ => 0)

private theorem size92 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid92 : lookup92.family.factor.usesRootOnly lookup92.family.scheme.size ∧
    FactorSound lookup92.family.scheme lookup92.family.rootMask lookup92.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup92.family.dimension lookup92.family.values.toList v := by
  refine ⟨sign92.1, sign92.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size92) v

def lookup93 : FamilyLookup := FamilyLookup.withEntry shape93 (fun _ _ => 0)

private theorem size93 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid93 : lookup93.family.factor.usesRootOnly lookup93.family.scheme.size ∧
    FactorSound lookup93.family.scheme lookup93.family.rootMask lookup93.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup93.family.dimension lookup93.family.values.toList v := by
  refine ⟨sign93.1, sign93.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size93) v

def lookup94 : FamilyLookup := FamilyLookup.withEntry shape94 (fun _ _ => 0)

private theorem size94 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid94 : lookup94.family.factor.usesRootOnly lookup94.family.scheme.size ∧
    FactorSound lookup94.family.scheme lookup94.family.rootMask lookup94.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup94.family.dimension lookup94.family.values.toList v := by
  refine ⟨sign94.1, sign94.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size94) v

def lookup95 : FamilyLookup := FamilyLookup.withEntry shape95 (fun _ _ => 0)

private theorem size95 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid95 : lookup95.family.factor.usesRootOnly lookup95.family.scheme.size ∧
    FactorSound lookup95.family.scheme lookup95.family.rootMask lookup95.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup95.family.dimension lookup95.family.values.toList v := by
  refine ⟨sign95.1, sign95.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size95) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup96 : FamilyLookup := FamilyLookup.withEntry shape96 (fun _ _ => 0)

private theorem size96 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid96 : lookup96.family.factor.usesRootOnly lookup96.family.scheme.size ∧
    FactorSound lookup96.family.scheme lookup96.family.rootMask lookup96.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup96.family.dimension lookup96.family.values.toList v := by
  refine ⟨sign96.1, sign96.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size96) v

def lookup97 : FamilyLookup := FamilyLookup.withEntry shape97 (fun _ _ => 0)

private theorem size97 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid97 : lookup97.family.factor.usesRootOnly lookup97.family.scheme.size ∧
    FactorSound lookup97.family.scheme lookup97.family.rootMask lookup97.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup97.family.dimension lookup97.family.values.toList v := by
  refine ⟨sign97.1, sign97.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size97) v

def lookup98 : FamilyLookup := FamilyLookup.withEntry shape98 (fun _ _ => 0)

private theorem size98 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid98 : lookup98.family.factor.usesRootOnly lookup98.family.scheme.size ∧
    FactorSound lookup98.family.scheme lookup98.family.rootMask lookup98.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup98.family.dimension lookup98.family.values.toList v := by
  refine ⟨sign98.1, sign98.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size98) v

def lookup99 : FamilyLookup := FamilyLookup.withEntry shape99 (fun _ _ => 0)

private theorem size99 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid99 : lookup99.family.factor.usesRootOnly lookup99.family.scheme.size ∧
    FactorSound lookup99.family.scheme lookup99.family.rootMask lookup99.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup99.family.dimension lookup99.family.values.toList v := by
  refine ⟨sign99.1, sign99.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size99) v

def lookup100 : FamilyLookup := FamilyLookup.withEntry shape100 (fun _ _ => 0)

private theorem size100 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid100 : lookup100.family.factor.usesRootOnly lookup100.family.scheme.size ∧
    FactorSound lookup100.family.scheme lookup100.family.rootMask lookup100.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup100.family.dimension lookup100.family.values.toList v := by
  refine ⟨sign100.1, sign100.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size100) v

def lookup101 : FamilyLookup := FamilyLookup.withEntry shape101 (fun _ _ => 0)

private theorem size101 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid101 : lookup101.family.factor.usesRootOnly lookup101.family.scheme.size ∧
    FactorSound lookup101.family.scheme lookup101.family.rootMask lookup101.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup101.family.dimension lookup101.family.values.toList v := by
  refine ⟨sign101.1, sign101.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size101) v

def lookup102 : FamilyLookup := FamilyLookup.withEntry shape102 (fun _ _ => 0)

private theorem size102 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid102 : lookup102.family.factor.usesRootOnly lookup102.family.scheme.size ∧
    FactorSound lookup102.family.scheme lookup102.family.rootMask lookup102.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup102.family.dimension lookup102.family.values.toList v := by
  refine ⟨sign102.1, sign102.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size102) v

def lookup103 : FamilyLookup := FamilyLookup.withEntry shape103 (fun _ _ => 0)

private theorem size103 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid103 : lookup103.family.factor.usesRootOnly lookup103.family.scheme.size ∧
    FactorSound lookup103.family.scheme lookup103.family.rootMask lookup103.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup103.family.dimension lookup103.family.values.toList v := by
  refine ⟨sign103.1, sign103.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size103) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup104 : FamilyLookup := FamilyLookup.withEntry shape104 (fun _ _ => 0)

private theorem size104 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid104 : lookup104.family.factor.usesRootOnly lookup104.family.scheme.size ∧
    FactorSound lookup104.family.scheme lookup104.family.rootMask lookup104.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup104.family.dimension lookup104.family.values.toList v := by
  refine ⟨sign104.1, sign104.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size104) v

def lookup105 : FamilyLookup := FamilyLookup.withEntry shape105 CandidateGramData.entry105

private theorem size105 : CandidateGramData.rows105.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid105 : lookup105.family.factor.usesRootOnly lookup105.family.scheme.size ∧
    FactorSound lookup105.family.scheme lookup105.family.rootMask lookup105.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup105.family.dimension lookup105.family.values.toList v := by
  refine ⟨sign105.1, sign105.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows105)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size105) v

def lookup106 : FamilyLookup := FamilyLookup.withEntry shape106 CandidateGramData.entry106

private theorem size106 : CandidateGramData.rows106.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid106 : lookup106.family.factor.usesRootOnly lookup106.family.scheme.size ∧
    FactorSound lookup106.family.scheme lookup106.family.rootMask lookup106.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup106.family.dimension lookup106.family.values.toList v := by
  refine ⟨sign106.1, sign106.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows106)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size106) v

def lookup107 : FamilyLookup := FamilyLookup.withEntry shape107 CandidateGramData.entry107

private theorem size107 : CandidateGramData.rows107.all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid107 : lookup107.family.factor.usesRootOnly lookup107.family.scheme.size ∧
    FactorSound lookup107.family.scheme lookup107.family.rootMask lookup107.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup107.family.dimension lookup107.family.values.toList v := by
  refine ⟨sign107.1, sign107.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry CandidateGramData.rows107)) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size107) v

def lookup108 : FamilyLookup := FamilyLookup.withEntry shape108 (fun _ _ => 0)

private theorem size108 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid108 : lookup108.family.factor.usesRootOnly lookup108.family.scheme.size ∧
    FactorSound lookup108.family.scheme lookup108.family.rootMask lookup108.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup108.family.dimension lookup108.family.values.toList v := by
  refine ⟨sign108.1, sign108.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size108) v

def lookup109 : FamilyLookup := FamilyLookup.withEntry shape109 (fun _ _ => 0)

private theorem size109 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid109 : lookup109.family.factor.usesRootOnly lookup109.family.scheme.size ∧
    FactorSound lookup109.family.scheme lookup109.family.rootMask lookup109.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup109.family.dimension lookup109.family.values.toList v := by
  refine ⟨sign109.1, sign109.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size109) v

def lookup110 : FamilyLookup := FamilyLookup.withEntry shape110 (fun _ _ => 0)

private theorem size110 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid110 : lookup110.family.factor.usesRootOnly lookup110.family.scheme.size ∧
    FactorSound lookup110.family.scheme lookup110.family.rootMask lookup110.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup110.family.dimension lookup110.family.values.toList v := by
  refine ⟨sign110.1, sign110.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size110) v

def lookup111 : FamilyLookup := FamilyLookup.withEntry shape111 (fun _ _ => 0)

private theorem size111 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid111 : lookup111.family.factor.usesRootOnly lookup111.family.scheme.size ∧
    FactorSound lookup111.family.scheme lookup111.family.rootMask lookup111.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup111.family.dimension lookup111.family.values.toList v := by
  refine ⟨sign111.1, sign111.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size111) v

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Flags CandidateGramShapes

def lookup112 : FamilyLookup := FamilyLookup.withEntry shape112 (fun _ _ => 0)

private theorem size112 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid112 : lookup112.family.factor.usesRootOnly lookup112.family.scheme.size ∧
    FactorSound lookup112.family.scheme lookup112.family.rootMask lookup112.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup112.family.dimension lookup112.family.values.toList v := by
  refine ⟨sign112.1, sign112.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size112) v

def lookup113 : FamilyLookup := FamilyLookup.withEntry shape113 (fun _ _ => 0)

private theorem size113 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid113 : lookup113.family.factor.usesRootOnly lookup113.family.scheme.size ∧
    FactorSound lookup113.family.scheme lookup113.family.rootMask lookup113.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup113.family.dimension lookup113.family.values.toList v := by
  refine ⟨sign113.1, sign113.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size113) v

def lookup114 : FamilyLookup := FamilyLookup.withEntry shape114 (fun _ _ => 0)

private theorem size114 : ([] : List RankArray).all (fun r => r.values.size == 16) = true := by
  decide +kernel

theorem valid114 : lookup114.family.factor.usesRootOnly lookup114.family.scheme.size ∧
    FactorSound lookup114.family.scheme lookup114.family.rootMask lookup114.family.factor ∧
    ∀ v, 0 ≤ matrixValue lookup114.family.dimension lookup114.family.values.toList v := by
  refine ⟨sign114.1, sign114.2, ?_⟩
  intro v
  change 0 ≤ matrixValue 16 (entryCoefficients 16 (rankArrayEntry ([] : List RankArray))) v
  exact rankArrayEntry_psd 16 _ (rankArrayShape _ 16 size114) v

end Jacobson.Certificate.Stationarity.CandidateMixedGram
