import Jacobson.CertificateAttachmentMoveKernel
import Jacobson.CertificateLightPentagonStatePreview

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

def move00_0 : AttachmentMove := ⟨#[0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14], [⟨false, 0⟩, ⟨false, 2⟩, ⟨false, 1⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩]⟩
noncomputable abbrev table00_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table00

def move00_1 : AttachmentMove := ⟨#[1, 0, 2, 3, 4, 5, 9, 10, 11, 6, 7, 8, 12, 13, 14], [⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 2⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩]⟩
noncomputable abbrev table00_1 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table00

def move00_2 : AttachmentMove := ⟨#[12, 13, 2, 6, 9, 14, 3, 7, 10, 4, 8, 11, 0, 1, 5], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩]⟩
noncomputable abbrev table00_2 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table00

def move01_0 : AttachmentMove := ⟨#[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 12, 13, 10, 11, 14], [⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 2⟩, ⟨false, 4⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩]⟩
noncomputable abbrev table01_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table01

def move01_1 : AttachmentMove := ⟨#[0, 3, 4, 1, 2, 7, 8, 5, 6, 14, 10, 12, 11, 13, 9], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩, ⟨false, 4⟩]⟩
noncomputable abbrev table01_1 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table01

def move02_0 : AttachmentMove := ⟨#[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 12, 13, 10, 11, 14], [⟨false, 1⟩, ⟨false, 0⟩, ⟨false, 3⟩, ⟨false, 2⟩, ⟨false, 4⟩], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩]⟩
noncomputable abbrev table02_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table02

def move02_1 : AttachmentMove := ⟨#[0, 3, 4, 1, 2, 7, 8, 5, 6, 14, 10, 12, 11, 13, 9], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩, ⟨false, 4⟩]⟩
noncomputable abbrev table02_1 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table02

def move03_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table03_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table03

def move04_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table04_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table04

def move05_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table05_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table05

def move06_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table06_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table06

def move07_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table07_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table07

def move08_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table08_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table08

def move09_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table09_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table09

def move10_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table10_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table10

def move11_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table11_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table11

def move12_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table12_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table12

def move13_0 : AttachmentMove := ⟨#[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 13, 12, 14], [⟨true, 0⟩, ⟨true, 1⟩, ⟨true, 2⟩, ⟨true, 3⟩], [⟨false, 0⟩, ⟨false, 1⟩, ⟨false, 2⟩, ⟨false, 3⟩]⟩
noncomputable abbrev table13_0 : StateTable := Jacobson.Certificate.LightPentagon.NumericalData.Preview.table13


end Jacobson.Certificate.LightPentagon.Attachment
