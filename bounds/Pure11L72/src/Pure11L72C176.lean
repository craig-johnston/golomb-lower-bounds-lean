import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t191211 : CertTree := (.conflictDup 4 6 6 9)
theorem t191211_ok : checkTreeNode 11 72 13 [1,0,11,8,10,7,12,3,2,4] [] [] t191211 = true := by
  decide +kernel
def t191210 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t191210_ok : checkTreeNode 11 72 13 [1,12,11,8,10,7,0,3,2,4] [] [] t191210 = true := by
  decide +kernel
def t191209 : CertTree := (.dual 1 [] [])
theorem t191209_ok : checkTreeNode 11 72 13 [1,0,11,8,10,7,0,3,2,4] [12] [] t191209 = true := by
  decide +kernel
def t191208 : CertTree := (.conflictDup 4 6 6 9)
theorem t191208_ok : checkTreeNode 11 72 13 [1,0,8,11,7,10,12,3,2,4] [] [] t191208 = true := by
  decide +kernel
def t191207 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t191207_ok : checkTreeNode 11 72 13 [1,12,8,11,7,10,0,3,2,4] [] [] t191207 = true := by
  decide +kernel
def t191206 : CertTree := (.dual 1 [] [])
theorem t191206_ok : checkTreeNode 11 72 13 [1,0,8,11,7,10,0,3,2,4] [12] [] t191206 = true := by
  decide +kernel
def t191205 : CertTree := (.conflictDup 2 4 6 9)
theorem t191205_ok : checkTreeNode 11 72 13 [1,0,10,7,11,8,12,3,2,4] [] [] t191205 = true := by
  decide +kernel
def t191204 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t191204_ok : checkTreeNode 11 72 13 [1,12,10,7,11,8,0,3,2,4] [] [] t191204 = true := by
  decide +kernel
def t191203 : CertTree := (.dual 1 [] [])
theorem t191203_ok : checkTreeNode 11 72 13 [1,0,10,7,11,8,0,3,2,4] [12] [] t191203 = true := by
  decide +kernel
def t191202 : CertTree := (.conflictDup 2 4 6 9)
theorem t191202_ok : checkTreeNode 11 72 13 [1,0,7,10,8,11,12,3,2,4] [] [] t191202 = true := by
  decide +kernel
def t191201 : CertTree := (.conflictDup 1 3 4 6)
theorem t191201_ok : checkTreeNode 11 72 13 [1,12,7,10,8,11,0,3,2,4] [] [] t191201 = true := by
  decide +kernel
def t191200 : CertTree := (.dual 1 [] [])
theorem t191200_ok : checkTreeNode 11 72 13 [1,0,7,10,8,11,0,3,2,4] [12] [] t191200 = true := by
  decide +kernel
def t161674 : CertTree := (.conflictDup 3 5 5 7)
theorem t161674_ok : checkTreeNode 11 72 12 [1,0,0,8,10,7,11,3,2,4] [] [] t161674 = true := by
  decide +kernel
def t161673 : CertTree := (.branch false t191209 [(1,t191210),(6,t191211)])
theorem t161673_ok : checkTreeNode 11 72 12 [1,0,11,8,10,7,0,3,2,4] [] [] t161673 = true := by
  dsimp only [t161673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191209_ok,t191210_ok,t191211_ok]
  decide +kernel
def t161672 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t161672_ok : checkTreeNode 11 72 12 [1,11,0,8,10,7,0,3,2,4] [] [] t161672 = true := by
  decide +kernel
def t161671 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t161671_ok : checkTreeNode 11 72 12 [1,0,0,8,10,7,0,3,2,4] [11] [] t161671 = true := by
  decide +kernel
def t161670 : CertTree := (.conflictDup 2 4 5 7)
theorem t161670_ok : checkTreeNode 11 72 12 [1,0,10,8,0,7,11,3,2,4] [] [] t161670 = true := by
  decide +kernel
def t161669 : CertTree := (.conflictDup 2 4 4 6)
theorem t161669_ok : checkTreeNode 11 72 12 [1,0,10,8,11,7,0,3,2,4] [] [] t161669 = true := by
  decide +kernel
def t161668 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t161668_ok : checkTreeNode 11 72 12 [1,11,10,8,0,7,0,3,2,4] [] [] t161668 = true := by
  decide +kernel
def t161667 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t161667_ok : checkTreeNode 11 72 12 [1,0,10,8,0,7,0,3,2,4] [11] [] t161667 = true := by
  decide +kernel
def t161666 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t161666_ok : checkTreeNode 11 72 12 [1,0,8,0,7,10,11,3,2,4] [] [] t161666 = true := by
  decide +kernel
def t161665 : CertTree := (.branch false t191206 [(1,t191207),(6,t191208)])
theorem t161665_ok : checkTreeNode 11 72 12 [1,0,8,11,7,10,0,3,2,4] [] [] t161665 = true := by
  dsimp only [t161665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191206_ok,t191207_ok,t191208_ok]
  decide +kernel
def t161664 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t161664_ok : checkTreeNode 11 72 12 [1,11,8,0,7,10,0,3,2,4] [] [] t161664 = true := by
  decide +kernel
def t161663 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t161663_ok : checkTreeNode 11 72 12 [1,0,8,0,7,10,0,3,2,4] [11] [] t161663 = true := by
  decide +kernel
def t161662 : CertTree := (.dual 4 [(1,p 0xf18c50e1882)] [])
theorem t161662_ok : checkTreeNode 11 72 12 [1,0,8,10,7,0,11,3,2,4] [] [] t161662 = true := by
  decide +kernel
def t161661 : CertTree := (.conflictDup 2 4 4 6)
theorem t161661_ok : checkTreeNode 11 72 12 [1,0,8,10,7,11,0,3,2,4] [] [] t161661 = true := by
  decide +kernel
def t161660 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t161660_ok : checkTreeNode 11 72 12 [1,11,8,10,7,0,0,3,2,4] [] [] t161660 = true := by
  decide +kernel
def t161659 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t161659_ok : checkTreeNode 11 72 12 [1,0,8,10,7,0,0,3,2,4] [11] [] t161659 = true := by
  decide +kernel
def t161658 : CertTree := (.dual 2 [(1,p 0x48a1082)] [])
theorem t161658_ok : checkTreeNode 11 72 12 [1,0,0,7,10,8,11,3,2,4] [] [] t161658 = true := by
  decide +kernel
def t161657 : CertTree := (.conflictDup 2 4 4 6)
theorem t161657_ok : checkTreeNode 11 72 12 [1,0,11,7,10,8,0,3,2,4] [] [] t161657 = true := by
  decide +kernel
def t161656 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t161656_ok : checkTreeNode 11 72 12 [1,11,0,7,10,8,0,3,2,4] [] [] t161656 = true := by
  decide +kernel
def t161655 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t161655_ok : checkTreeNode 11 72 12 [1,0,0,7,10,8,0,3,2,4] [11] [] t161655 = true := by
  decide +kernel
def t161654 : CertTree := (.dual 4 [(1,p 0xd14a40a1082),(1,p 0x14a50a1082)] [])
theorem t161654_ok : checkTreeNode 11 72 12 [1,0,10,7,0,8,11,3,2,4] [] [] t161654 = true := by
  decide +kernel
def t161653 : CertTree := (.branch false t191203 [(1,t191204),(6,t191205)])
theorem t161653_ok : checkTreeNode 11 72 12 [1,0,10,7,11,8,0,3,2,4] [] [] t161653 = true := by
  dsimp only [t161653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191203_ok,t191204_ok,t191205_ok]
  decide +kernel
def t161652 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t161652_ok : checkTreeNode 11 72 12 [1,11,10,7,0,8,0,3,2,4] [] [] t161652 = true := by
  decide +kernel
def t161651 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t161651_ok : checkTreeNode 11 72 12 [1,0,10,7,0,8,0,3,2,4] [11] [] t161651 = true := by
  decide +kernel
def t161650 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t161650_ok : checkTreeNode 11 72 12 [1,0,7,0,8,10,11,3,2,4] [] [] t161650 = true := by
  decide +kernel
def t161649 : CertTree := (.conflictDup 2 4 4 6)
theorem t161649_ok : checkTreeNode 11 72 12 [1,0,7,11,8,10,0,3,2,4] [] [] t161649 = true := by
  decide +kernel
def t161648 : CertTree := (.conflictDup 1 3 4 6)
theorem t161648_ok : checkTreeNode 11 72 12 [1,11,7,0,8,10,0,3,2,4] [] [] t161648 = true := by
  decide +kernel
def t161647 : CertTree := (.dual 2 [(1,p 0x20e70a1082)] [])
theorem t161647_ok : checkTreeNode 11 72 12 [1,0,7,0,8,10,0,3,2,4] [11] [] t161647 = true := by
  decide +kernel
def t161646 : CertTree := (.dual 4 [(1,p 0xf18c50e1882)] [])
theorem t161646_ok : checkTreeNode 11 72 12 [1,0,7,10,8,0,11,3,2,4] [] [] t161646 = true := by
  decide +kernel
def t161645 : CertTree := (.branch false t191200 [(1,t191201),(6,t191202)])
theorem t161645_ok : checkTreeNode 11 72 12 [1,0,7,10,8,11,0,3,2,4] [] [] t161645 = true := by
  dsimp only [t161645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191200_ok,t191201_ok,t191202_ok]
  decide +kernel
def t161644 : CertTree := (.conflictDup 1 3 3 5)
theorem t161644_ok : checkTreeNode 11 72 12 [1,11,7,10,8,0,0,3,2,4] [] [] t161644 = true := by
  decide +kernel
def t161643 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t161643_ok : checkTreeNode 11 72 12 [1,0,7,10,8,0,0,3,2,4] [11] [] t161643 = true := by
  decide +kernel
def t125373 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t125373_ok : checkTreeNode 11 72 11 [1,0,0,8,0,7,10,3,2,4] [] [] t125373 = true := by
  decide +kernel
def t125372 : CertTree := (.branch false t161671 [(1,t161672),(2,t161673),(6,t161674)])
theorem t125372_ok : checkTreeNode 11 72 11 [1,0,0,8,10,7,0,3,2,4] [] [] t125372 = true := by
  dsimp only [t125372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161671_ok,t161672_ok,t161673_ok,t161674_ok]
  decide +kernel
def t125371 : CertTree := (.branch false t161667 [(1,t161668),(4,t161669),(6,t161670)])
theorem t125371_ok : checkTreeNode 11 72 11 [1,0,10,8,0,7,0,3,2,4] [] [] t125371 = true := by
  dsimp only [t125371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161667_ok,t161668_ok,t161669_ok,t161670_ok]
  decide +kernel
def t125370 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t125370_ok : checkTreeNode 11 72 11 [1,10,0,8,0,7,0,3,2,4] [] [] t125370 = true := by
  decide +kernel
def t125369 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t125369_ok : checkTreeNode 11 72 11 [1,0,0,8,0,7,0,3,2,4] [10] [] t125369 = true := by
  decide +kernel
def t125368 : CertTree := (.dual 2 [(1,p 0x1a318a14840a1082)] [])
theorem t125368_ok : checkTreeNode 11 72 11 [1,0,8,0,7,0,10,3,2,4] [] [] t125368 = true := by
  decide +kernel
def t125367 : CertTree := (.branch false t161663 [(1,t161664),(3,t161665),(6,t161666)])
theorem t125367_ok : checkTreeNode 11 72 11 [1,0,8,0,7,10,0,3,2,4] [] [] t125367 = true := by
  dsimp only [t125367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161663_ok,t161664_ok,t161665_ok,t161666_ok]
  decide +kernel
def t125366 : CertTree := (.branch false t161659 [(1,t161660),(5,t161661),(6,t161662)])
theorem t125366_ok : checkTreeNode 11 72 11 [1,0,8,10,7,0,0,3,2,4] [] [] t125366 = true := by
  dsimp only [t125366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161659_ok,t161660_ok,t161661_ok,t161662_ok]
  decide +kernel
def t125365 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t125365_ok : checkTreeNode 11 72 11 [1,10,8,0,7,0,0,3,2,4] [] [] t125365 = true := by
  decide +kernel
def t125364 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t125364_ok : checkTreeNode 11 72 11 [1,0,8,0,7,0,0,3,2,4] [10] [] t125364 = true := by
  decide +kernel
def t125363 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t125363_ok : checkTreeNode 11 72 11 [1,0,0,7,0,8,10,3,2,4] [] [] t125363 = true := by
  decide +kernel
def t125362 : CertTree := (.branch false t161655 [(1,t161656),(2,t161657),(6,t161658)])
theorem t125362_ok : checkTreeNode 11 72 11 [1,0,0,7,10,8,0,3,2,4] [] [] t125362 = true := by
  dsimp only [t125362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161655_ok,t161656_ok,t161657_ok,t161658_ok]
  decide +kernel
def t125361 : CertTree := (.branch false t161651 [(1,t161652),(4,t161653),(6,t161654)])
theorem t125361_ok : checkTreeNode 11 72 11 [1,0,10,7,0,8,0,3,2,4] [] [] t125361 = true := by
  dsimp only [t125361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161651_ok,t161652_ok,t161653_ok,t161654_ok]
  decide +kernel
def t125360 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t125360_ok : checkTreeNode 11 72 11 [1,10,0,7,0,8,0,3,2,4] [] [] t125360 = true := by
  decide +kernel
def t125359 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t125359_ok : checkTreeNode 11 72 11 [1,0,0,7,0,8,0,3,2,4] [10] [] t125359 = true := by
  decide +kernel
def t125358 : CertTree := (.dual 2 [(1,p 0x318c10840a1082)] [])
theorem t125358_ok : checkTreeNode 11 72 11 [1,0,7,0,8,0,10,3,2,4] [] [] t125358 = true := by
  decide +kernel
def t125357 : CertTree := (.branch false t161647 [(1,t161648),(3,t161649),(6,t161650)])
theorem t125357_ok : checkTreeNode 11 72 11 [1,0,7,0,8,10,0,3,2,4] [] [] t125357 = true := by
  dsimp only [t125357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161647_ok,t161648_ok,t161649_ok,t161650_ok]
  decide +kernel
def t125356 : CertTree := (.branch false t161643 [(1,t161644),(5,t161645),(6,t161646)])
theorem t125356_ok : checkTreeNode 11 72 11 [1,0,7,10,8,0,0,3,2,4] [] [] t125356 = true := by
  dsimp only [t125356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161643_ok,t161644_ok,t161645_ok,t161646_ok]
  decide +kernel
def t125355 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t125355_ok : checkTreeNode 11 72 11 [1,10,7,0,8,0,0,3,2,4] [] [] t125355 = true := by
  decide +kernel
def t125354 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t125354_ok : checkTreeNode 11 72 11 [1,0,7,0,8,0,0,3,2,4] [10] [] t125354 = true := by
  decide +kernel
def t86425 : CertTree := (.branch false t125369 [(1,t125370),(2,t125371),(4,t125372),(6,t125373)])
theorem t86425_ok : checkTreeNode 11 72 10 [1,0,0,8,0,7,0,3,2,4] [] [] t86425 = true := by
  dsimp only [t86425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125369_ok,t125370_ok,t125371_ok,t125372_ok,t125373_ok]
  decide +kernel
def t86424 : CertTree := (.branch false t125364 [(1,t125365),(3,t125366),(5,t125367),(6,t125368)])
theorem t86424_ok : checkTreeNode 11 72 10 [1,0,8,0,7,0,0,3,2,4] [] [] t86424 = true := by
  dsimp only [t86424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125364_ok,t125365_ok,t125366_ok,t125367_ok,t125368_ok]
  decide +kernel
def t86423 : CertTree := (.branch false t125359 [(1,t125360),(2,t125361),(4,t125362),(6,t125363)])
theorem t86423_ok : checkTreeNode 11 72 10 [1,0,0,7,0,8,0,3,2,4] [] [] t86423 = true := by
  dsimp only [t86423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125359_ok,t125360_ok,t125361_ok,t125362_ok,t125363_ok]
  decide +kernel
def t86422 : CertTree := (.branch false t125354 [(1,t125355),(3,t125356),(5,t125357),(6,t125358)])
theorem t86422_ok : checkTreeNode 11 72 10 [1,0,7,0,8,0,0,3,2,4] [] [] t86422 = true := by
  dsimp only [t86422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125354_ok,t125355_ok,t125356_ok,t125357_ok,t125358_ok]
  decide +kernel
def t51945 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t51945_ok : checkTreeNode 11 72 9 [1,0,0,0,0,7,8,3,2,4] [] [] t51945 = true := by
  decide +kernel
def t51944 : CertTree := (.dual 2 [(1,p 0x20e71238a1082),(1,p 0x1218c6)] [])
theorem t51944_ok : checkTreeNode 11 72 9 [1,0,0,0,8,7,0,3,2,4] [] [] t51944 = true := by
  decide +kernel
def t51943 : CertTree := (.advance 7 10 t86425)
theorem t51943_ok : checkTreeNode 11 72 9 [1,0,0,8,0,7,0,3,2,4] [] [] t51943 = true := by
  dsimp only [t51943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86425_ok]
  decide +kernel
def t51942 : CertTree := (.dual 8 [(1,p 0x2a41cc34b10830e1882),(2,p 0xe738b10840a1082),(3,p 0x162108)] [])
theorem t51942_ok : checkTreeNode 11 72 9 [1,0,8,0,0,7,0,3,2,4] [] [] t51942 = true := by
  decide +kernel
def t51941 : CertTree := (.conflictDup 0 2 7 10)
theorem t51941_ok : checkTreeNode 11 72 9 [1,8,0,0,0,7,0,3,2,4] [] [] t51941 = true := by
  decide +kernel
def t51940 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t51940_ok : checkTreeNode 11 72 9 [1,0,0,0,0,7,0,3,2,4] [8] [] t51940 = true := by
  decide +kernel
def t51939 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t51939_ok : checkTreeNode 11 72 9 [1,0,0,0,7,0,8,3,2,4] [] [] t51939 = true := by
  decide +kernel
def t51938 : CertTree := (.dual 2 [(1,p 0x20e71238a1082),(1,p 0x1218c6)] [])
theorem t51938_ok : checkTreeNode 11 72 9 [1,0,0,0,7,8,0,3,2,4] [] [] t51938 = true := by
  decide +kernel
def t51937 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t51937_ok : checkTreeNode 11 72 9 [1,0,0,8,7,0,0,3,2,4] [] [] t51937 = true := by
  decide +kernel
def t51936 : CertTree := (.advance 7 10 t86424)
theorem t51936_ok : checkTreeNode 11 72 9 [1,0,8,0,7,0,0,3,2,4] [] [] t51936 = true := by
  dsimp only [t51936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86424_ok]
  decide +kernel
def t51935 : CertTree := (.conflictDup 0 2 7 10)
theorem t51935_ok : checkTreeNode 11 72 9 [1,8,0,0,7,0,0,3,2,4] [] [] t51935 = true := by
  decide +kernel
def t51934 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51934_ok : checkTreeNode 11 72 9 [1,0,0,0,7,0,0,3,2,4] [8] [] t51934 = true := by
  decide +kernel
def t51933 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t51933_ok : checkTreeNode 11 72 9 [1,0,0,7,0,0,8,3,2,4] [] [] t51933 = true := by
  decide +kernel
def t51932 : CertTree := (.advance 7 10 t86423)
theorem t51932_ok : checkTreeNode 11 72 9 [1,0,0,7,0,8,0,3,2,4] [] [] t51932 = true := by
  dsimp only [t51932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86423_ok]
  decide +kernel
def t51931 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t51931_ok : checkTreeNode 11 72 9 [1,0,0,7,8,0,0,3,2,4] [] [] t51931 = true := by
  decide +kernel
def t51930 : CertTree := (.dual 2 [(1,p 0x44d14a50a1082),(1,p 0x1a294a)] [])
theorem t51930_ok : checkTreeNode 11 72 9 [1,0,8,7,0,0,0,3,2,4] [] [] t51930 = true := by
  decide +kernel
def t51929 : CertTree := (.conflictDup 0 2 7 10)
theorem t51929_ok : checkTreeNode 11 72 9 [1,8,0,7,0,0,0,3,2,4] [] [] t51929 = true := by
  decide +kernel
def t51928 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t51928_ok : checkTreeNode 11 72 9 [1,0,0,7,0,0,0,3,2,4] [8] [] t51928 = true := by
  decide +kernel
def t51927 : CertTree := (.dual 10002 [(1429,p 0x133cb14830e1882),(714,p 0xd2cb14830e1882),(714,p 0x34b10840a1082)] [])
theorem t51927_ok : checkTreeNode 11 72 9 [1,0,7,0,0,0,8,3,2,4] [] [] t51927 = true := by
  decide +kernel
def t51926 : CertTree := (.dual 8 [(1,p 0x2a41cc34b10830e1882),(2,p 0xe738b10840a1082),(3,p 0x162108)] [])
theorem t51926_ok : checkTreeNode 11 72 9 [1,0,7,0,0,8,0,3,2,4] [] [] t51926 = true := by
  decide +kernel
def t51925 : CertTree := (.advance 7 10 t86422)
theorem t51925_ok : checkTreeNode 11 72 9 [1,0,7,0,8,0,0,3,2,4] [] [] t51925 = true := by
  dsimp only [t51925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86422_ok]
  decide +kernel
def t51924 : CertTree := (.dual 2 [(1,p 0x44d14a50a1082),(1,p 0x1a294a)] [])
theorem t51924_ok : checkTreeNode 11 72 9 [1,0,7,8,0,0,0,3,2,4] [] [] t51924 = true := by
  decide +kernel
def t51923 : CertTree := (.conflictDup 0 2 7 10)
theorem t51923_ok : checkTreeNode 11 72 9 [1,8,7,0,0,0,0,3,2,4] [] [] t51923 = true := by
  decide +kernel
def t51922 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t51922_ok : checkTreeNode 11 72 9 [1,0,7,0,0,0,0,3,2,4] [8] [] t51922 = true := by
  decide +kernel
def t26679 : CertTree := (.dual 2 [(1,p 0x1a59238a1082),(1,p 0x6962108)] [])
theorem t26679_ok : checkTreeNode 11 72 8 [1,0,0,0,0,0,7,3,2,4] [] [] t26679 = true := by
  decide +kernel
def t26678 : CertTree := (.branch false t51940 [(1,t51941),(2,t51942),(3,t51943),(4,t51944),(6,t51945)])
theorem t26678_ok : checkTreeNode 11 72 8 [1,0,0,0,0,7,0,3,2,4] [] [] t26678 = true := by
  dsimp only [t26678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51940_ok,t51941_ok,t51942_ok,t51943_ok,t51944_ok,t51945_ok]
  decide +kernel
def t26677 : CertTree := (.branch false t51934 [(1,t51935),(2,t51936),(3,t51937),(5,t51938),(6,t51939)])
theorem t26677_ok : checkTreeNode 11 72 8 [1,0,0,0,7,0,0,3,2,4] [] [] t26677 = true := by
  dsimp only [t26677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51934_ok,t51935_ok,t51936_ok,t51937_ok,t51938_ok,t51939_ok]
  decide +kernel
def t26676 : CertTree := (.branch false t51928 [(1,t51929),(2,t51930),(4,t51931),(5,t51932),(6,t51933)])
theorem t26676_ok : checkTreeNode 11 72 8 [1,0,0,7,0,0,0,3,2,4] [] [] t26676 = true := by
  dsimp only [t26676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51928_ok,t51929_ok,t51930_ok,t51931_ok,t51932_ok,t51933_ok]
  decide +kernel
def t26675 : CertTree := (.branch false t51922 [(1,t51923),(3,t51924),(4,t51925),(5,t51926),(6,t51927)])
theorem t26675_ok : checkTreeNode 11 72 8 [1,0,7,0,0,0,0,3,2,4] [] [] t26675 = true := by
  dsimp only [t26675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51922_ok,t51923_ok,t51924_ok,t51925_ok,t51926_ok,t51927_ok]
  decide +kernel
def t26674 : CertTree := (.dual 5 [(1,p 0x4cd2c924318818c2),(1,p 0x79a59218c6),(1,p 0x1e6962108),(1,p 0x63182108)] [])
theorem t26674_ok : checkTreeNode 11 72 8 [1,7,0,0,0,0,0,3,2,4] [] [] t26674 = true := by
  decide +kernel
def t26673 : CertTree := (.dual 30 [(1,p 0xaaa89e6962882),(2,p 0xaa279a5922082),(2,p 0x79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t26673_ok : checkTreeNode 11 72 8 [1,0,0,0,0,0,0,3,2,4] [7] [] t26673 = true := by
  decide +kernel
def t11014 : CertTree := (.branch false t26673 [(1,t26674),(2,t26675),(3,t26676),(4,t26677),(5,t26678),(6,t26679)])
theorem t11014_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,0,3,2,4] [] [] t11014 = true := by
  dsimp only [t11014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26673_ok,t26674_ok,t26675_ok,t26676_ok,t26677_ok,t26678_ok,t26679_ok]
  decide +kernel
def t3523 : CertTree := (.advance 8 10 t11014)
theorem t3523_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,0,3,2,4] [] [] t3523 = true := by
  dsimp only [t3523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11014_ok]
  decide +kernel
def t791 : CertTree := (.dual 30 [(1,p 0x55555544f1883162882),(2,p 0x5555513cd1483122082),(2,p 0x1554f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t791_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,0,0,2] [4] [] t791 = true := by
  decide +kernel
def t783 : CertTree := (.conflictDup 0 2 8 10)
theorem t783_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,0,2,3] [] [] t783 = true := by
  decide +kernel
def t782 : CertTree := (.dual 30 [(1,p 0x2aaaa89e6962882),(2,p 0x2aaa279a5922082),(2,p 0x2a79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t782_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,0,2,3] [4] [] t782 = true := by
  decide +kernel
def t781 : CertTree := (.advance 7 9 t3523)
theorem t781_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,3,2,4] [] [] t781 = true := by
  dsimp only [t781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3523_ok]
  decide +kernel
end Pure11L72
