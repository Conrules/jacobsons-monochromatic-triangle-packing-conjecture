import Jacobson.UniversalVarianceSmallBlocks.Family002.Data
import Jacobson.UniversalVarianceIntegerMixedStates.IndexOrder02

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
private def oneScheme : Scheme := ⟨[0],[1, 2, 5, 6, 9],[3, 4, 7, 8, 14],[1, 2, 5, 6, 9, 0],[3, 4, 7, 8, 14, 0],#[0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 5, 7, 6, 9, 8, 10, 11, 12, 13, 13, 14, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 17, 19, 18, 21, 20, 22, 23, 31, 33, 32, 35, 34, 36, 37, 24, 26, 25, 28, 27, 29, 30, 38, 40, 39, 42, 41, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 50, 52, 51, 54, 53, 55, 56, 57, 58, 58, 59, 59, 60, 61, 62, 63, 63, 64, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 67, 69, 68, 71, 70, 72, 73, 74, 75, 75, 76, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 79, 81, 80, 83, 82, 84, 85, 93, 95, 94, 97, 96, 98, 99, 86, 88, 87, 90, 89, 91, 92, 100, 102, 101, 104, 103, 105, 106, 107, 108, 108, 109, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 112, 114, 113, 116, 115, 117, 118, 119, 120, 120, 121, 121, 122, 123]⟩
def oneFamily : Family := ⟨oneScheme,1,124,[([],1)]⟩
noncomputable def computed (l r : Nat) : Polynomial := oneFamily.orientAt matrixEntry 1 l r

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
