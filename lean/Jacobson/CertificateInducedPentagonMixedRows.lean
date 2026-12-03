import Jacobson.CertificateInducedPentagonNumericSound
import Jacobson.CertificateHostCatalogue
import Jacobson.CertificateInducedPentagonRows000To008
import Jacobson.CertificateInducedPentagonRows008To016
import Jacobson.CertificateInducedPentagonRows016To024
import Jacobson.CertificateInducedPentagonRows024To032
import Jacobson.CertificateInducedPentagonRows032To040
import Jacobson.CertificateInducedPentagonRows040To048
import Jacobson.CertificateInducedPentagonNumericRows048To056
import Jacobson.CertificateInducedPentagonNumericRows056To064
import Jacobson.CertificateInducedPentagonNumericRows064To072
import Jacobson.CertificateInducedPentagonNumericRows072To080
import Jacobson.CertificateInducedPentagonNumericRows080To088
import Jacobson.CertificateInducedPentagonNumericRows088To096
import Jacobson.CertificateInducedPentagonNumericRows096To104
import Jacobson.CertificateInducedPentagonNumericRows104To112
import Jacobson.CertificateInducedPentagonNumericRows112To120
import Jacobson.CertificateInducedPentagonNumericRows120To128
import Jacobson.CertificateInducedPentagonNumericRows128To136
import Jacobson.CertificateInducedPentagonNumericRows136To144
import Jacobson.CertificateInducedPentagonNumericRows144To152
import Jacobson.CertificateInducedPentagonNumericRows152To156

namespace Jacobson.Certificate.InducedPentagon

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def mixedCatalogue : Sampling.CompleteHostCatalogue where
  masks := UniversalLower.Catalog.representativeMasks
  nodup := UniversalLower.Catalog.signatures_distinct.of_map _
  covers := UniversalLower.Catalog.masks_cover
  noRepeated := UniversalLower.Catalog.no_repeated_classes

private theorem checkRows_append (C : Certificate) (a b : List Nat) :
    C.checkRows (a ++ b) = (C.checkRows a && C.checkRows b) := by
  simp [Certificate.checkRows]

private theorem translated048To056 : certificate.checkRows [24636, 4728, 1752, 4905, 21041, 17016, 631, 1763] = true :=
  translate_numeric_check _ Numeric.rows048To056_checked

private theorem translated056To064 : certificate.checkRows [4841, 2887, 22216, 4001, 8814, 18152, 20353, 16999] = true :=
  translate_numeric_check _ Numeric.rows056To064_checked

private theorem translated064To072 : certificate.checkRows [16927, 5033, 8847, 5848, 23202, 4909, 1784, 4907] = true :=
  translate_numeric_check _ Numeric.rows064To072_checked

private theorem translated072To080 : certificate.checkRows [26850, 13010, 21106, 21045, 12857, 28711, 2919, 5805] = true :=
  translate_numeric_check _ Numeric.rows072To080_checked

private theorem translated080To088 : certificate.checkRows [639, 8815, 3811, 5097, 21225, 2923, 4857, 2895] = true :=
  translate_numeric_check _ Numeric.rows080To088_checked

private theorem translated088To096 : certificate.checkRows [31394, 17015, 11083, 22232, 6715, 15768, 24113, 20723] = true :=
  translate_numeric_check _ Numeric.rows088To096_checked

private theorem translated096To104 : certificate.checkRows [6717, 18168, 29481, 22321, 6969, 23217, 5869, 3943] = true :=
  translate_numeric_check _ Numeric.rows096To104_checked

private theorem translated104To112 : certificate.checkRows [2927, 22189, 31458, 19303, 32152, 6719, 20731, 20979] = true :=
  translate_numeric_check _ Numeric.rows104To112_checked

private theorem translated112To120 : certificate.checkRows [17023, 13117, 21118, 22134, 6971, 15770, 31289, 6973] = true :=
  translate_numeric_check _ Numeric.rows112To120_checked

private theorem translated120To128 : certificate.checkRows [24117, 23431, 23221, 5871, 22253, 5885, 32153, 29673] = true :=
  translate_numeric_check _ Numeric.rows120To128_checked

private theorem translated128To136 : certificate.checkRows [22142, 24182, 21497, 15165, 7099, 28611, 31545, 22387] = true :=
  translate_numeric_check _ Numeric.rows128To136_checked

private theorem translated136To144 : certificate.checkRows [22390, 30963, 6127, 12263, 22269, 26351, 31219, 24538] = true :=
  translate_numeric_check _ Numeric.rows136To144_checked

private theorem translated144To152 : certificate.checkRows [22007, 16283, 24501, 30447, 4095, 32667, 22519, 30587] = true :=
  translate_numeric_check _ Numeric.rows144To152_checked

private theorem translated152To156 : certificate.checkRows [22527, 30591, 32763, 32767] = true :=
  translate_numeric_check _ Numeric.rows152To156_checked

theorem rows_checked_from_pure : certificate.checkRows mixedCatalogue.masks = true := by
  have allMaskChunks : mixedCatalogue.masks = ([0, 16384, 16388, 96, 608, 28, 20496, 6400] ++
    [16420, 16412, 24588, 10512, 4680, 8290, 624, 60] ++
    [20528, 8266, 24604, 29248, 29192, 4712, 4776, 4649] ++
    [26896, 929, 12295, 9313, 4696, 16993, 21009, 6412] ++
    [24620, 28700, 5832, 1768, 29706, 4653, 1731, 30992] ++
    [13452, 29448, 5304, 126, 9442, 8302, 15426, 28679] ++
    [24636, 4728, 1752, 4905, 21041, 17016, 631, 1763] ++
    [4841, 2887, 22216, 4001, 8814, 18152, 20353, 16999] ++
    [16927, 5033, 8847, 5848, 23202, 4909, 1784, 4907] ++
    [26850, 13010, 21106, 21045, 12857, 28711, 2919, 5805] ++
    [639, 8815, 3811, 5097, 21225, 2923, 4857, 2895] ++
    [31394, 17015, 11083, 22232, 6715, 15768, 24113, 20723] ++
    [6717, 18168, 29481, 22321, 6969, 23217, 5869, 3943] ++
    [2927, 22189, 31458, 19303, 32152, 6719, 20731, 20979] ++
    [17023, 13117, 21118, 22134, 6971, 15770, 31289, 6973] ++
    [24117, 23431, 23221, 5871, 22253, 5885, 32153, 29673] ++
    [22142, 24182, 21497, 15165, 7099, 28611, 31545, 22387] ++
    [22390, 30963, 6127, 12263, 22269, 26351, 31219, 24538] ++
    [22007, 16283, 24501, 30447, 4095, 32667, 22519, 30587] ++
    [22527, 30591, 32763, 32767]) := rfl
  refine (congrArg certificate.checkRows allMaskChunks).trans ?_
  simp only [checkRows_append, rows000To008_checked,
    rows008To016_checked,
    rows016To024_checked,
    rows024To032_checked,
    rows032To040_checked,
    rows040To048_checked,
    translated048To056,
    translated056To064,
    translated064To072,
    translated072To080,
    translated080To088,
    translated088To096,
    translated096To104,
    translated104To112,
    translated112To120,
    translated120To128,
    translated128To136,
    translated136To144,
    translated144To152,
    translated152To156, Bool.and_true]

end Jacobson.Certificate.InducedPentagon
