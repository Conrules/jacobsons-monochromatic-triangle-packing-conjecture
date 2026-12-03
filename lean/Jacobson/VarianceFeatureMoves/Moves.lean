import Jacobson.CertificateFlagStateSymmetry
import Jacobson.CertificateUniversalVarianceRootGroups

namespace Jacobson.Certificate.VarianceFeatureMoves

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def move0_0 : AttachmentMove := ⟨#[0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14], [⟨false, 0⟩, ⟨false, 2⟩, ⟨false, 1⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩]⟩
def move0_1 : AttachmentMove := ⟨#[1, 0, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8, 12, 13, 14], [⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 2⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩]⟩
def move0_2 : AttachmentMove := ⟨#[12, 13, 2, 6, 9, 14, 3, 7, 10, 4, 8, 11, 0, 1, 5], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩]⟩
def move2_0 : AttachmentMove := ⟨#[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 12, 13, 10, 11, 14], [⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 2⟩, ⟨false, 4⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩]⟩
def move2_1 : AttachmentMove := ⟨#[0, 3, 4, 1, 2, 7, 8, 5, 6, 14, 10, 12, 11, 13, 9], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩, ⟨false, 4⟩]⟩
def move4_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩

end Jacobson.Certificate.VarianceFeatureMoves
