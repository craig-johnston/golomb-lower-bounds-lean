import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228927 : CertTree := (.conflictDup 3 7 7 10)
theorem t228927_ok : checkTreeNode 11 72 17 [1,5,13,10,4,8,3,16,2,7] [] [] t228927 = true := by
  decide +kernel
def t228926 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228926_ok : checkTreeNode 11 72 17 [1,5,13,10,4,8,3,0,2,7] [16] [] t228926 = true := by
  decide +kernel
def t226624 : CertTree := (.conflictDup 2 4 7 10)
theorem t226624_ok : checkTreeNode 11 72 16 [1,11,8,14,4,6,3,15,2,5] [] [] t226624 = true := by
  decide +kernel
def t226623 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226623_ok : checkTreeNode 11 72 16 [1,11,8,14,4,6,3,0,2,5] [15] [] t226623 = true := by
  decide +kernel
def t226622 : CertTree := (.branch false t228926 [(7,t228927)])
theorem t226622_ok : checkTreeNode 11 72 16 [1,5,13,10,4,8,3,0,2,7] [] [] t226622 = true := by
  dsimp only [t226622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228926_ok,t228927_ok]
  decide +kernel
def t222126 : CertTree := (.conflictDup 1 3 6 9)
theorem t222126_ok : checkTreeNode 11 72 15 [1,11,8,0,4,6,3,14,2,5] [] [] t222126 = true := by
  decide +kernel
def t222125 : CertTree := (.branch false t226623 [(7,t226624)])
theorem t222125_ok : checkTreeNode 11 72 15 [1,11,8,14,4,6,3,0,2,5] [] [] t222125 = true := by
  dsimp only [t222125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226623_ok,t226624_ok]
  decide +kernel
def t222124 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t222124_ok : checkTreeNode 11 72 15 [1,11,8,0,4,6,3,0,2,5] [14] [] t222124 = true := by
  decide +kernel
def t222123 : CertTree := (.advance 4 7 t226622)
theorem t222123_ok : checkTreeNode 11 72 15 [1,5,13,10,4,8,3,0,2,7] [] [] t222123 = true := by
  dsimp only [t222123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226622_ok]
  decide +kernel
def t222122 : CertTree := (.conflictDup 4 7 7 9)
theorem t222122_ok : checkTreeNode 11 72 15 [1,5,0,7,4,9,3,14,2,8] [] [] t222122 = true := by
  decide +kernel
def t222121 : CertTree := (.conflictDup 0 3 3 6)
theorem t222121_ok : checkTreeNode 11 72 15 [1,5,14,7,4,9,3,0,2,8] [] [] t222121 = true := by
  decide +kernel
def t222120 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222120_ok : checkTreeNode 11 72 15 [1,5,0,7,4,9,3,0,2,8] [14] [] t222120 = true := by
  decide +kernel
def t211665 : CertTree := (.branch false t222124 [(3,t222125),(7,t222126)])
theorem t211665_ok : checkTreeNode 11 72 14 [1,11,8,0,4,6,3,0,2,5] [] [] t211665 = true := by
  dsimp only [t211665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222124_ok,t222125_ok,t222126_ok]
  decide +kernel
def t211664 : CertTree := (.conflictDup 3 6 7 10)
theorem t211664_ok : checkTreeNode 11 72 14 [1,5,0,10,4,8,3,13,2,7] [] [] t211664 = true := by
  decide +kernel
def t211663 : CertTree := (.advance 3 5 t222123)
theorem t211663_ok : checkTreeNode 11 72 14 [1,5,13,10,4,8,3,0,2,7] [] [] t211663 = true := by
  dsimp only [t211663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222123_ok]
  decide +kernel
def t211662 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211662_ok : checkTreeNode 11 72 14 [1,5,0,10,4,8,3,0,2,7] [13] [] t211662 = true := by
  decide +kernel
def t211661 : CertTree := (.branch false t222120 [(2,t222121),(7,t222122)])
theorem t211661_ok : checkTreeNode 11 72 14 [1,5,0,7,4,9,3,0,2,8] [] [] t211661 = true := by
  dsimp only [t211661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222120_ok,t222121_ok,t222122_ok]
  decide +kernel
def t191046 : CertTree := (.advance 4 7 t211665)
theorem t191046_ok : checkTreeNode 11 72 13 [1,11,8,0,4,6,3,0,2,5] [] [] t191046 = true := by
  dsimp only [t191046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211665_ok]
  decide +kernel
def t191045 : CertTree := (.conflictDup 4 6 6 9)
theorem t191045_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,3,11,2,5] [] [] t191045 = true := by
  decide +kernel
def t191044 : CertTree := (.conflictDup 2 4 7 10)
theorem t191044_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,3,11,2,5] [] [] t191044 = true := by
  decide +kernel
def t191043 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191043_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,3,11,2,5] [12] [] t191043 = true := by
  decide +kernel
def t191042 : CertTree := (.conflictDup 5 7 7 9)
theorem t191042_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,3,12,2,5] [] [] t191042 = true := by
  decide +kernel
def t191041 : CertTree := (.conflictDup 2 4 4 7)
theorem t191041_ok : checkTreeNode 11 72 13 [1,8,12,6,4,11,3,0,2,5] [] [] t191041 = true := by
  decide +kernel
def t191040 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t191040_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,3,0,2,5] [12] [] t191040 = true := by
  decide +kernel
def t191039 : CertTree := (.conflictDup 1 3 7 10)
theorem t191039_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,3,12,2,5] [] [] t191039 = true := by
  decide +kernel
def t191038 : CertTree := (.conflictDup 1 3 4 7)
theorem t191038_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,3,0,2,5] [] [] t191038 = true := by
  decide +kernel
def t191037 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t191037_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,3,0,2,5] [12] [] t191037 = true := by
  decide +kernel
def t191036 : CertTree := (.conflictDup 3 6 7 10)
theorem t191036_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,3,11,2,8] [] [] t191036 = true := by
  decide +kernel
def t191035 : CertTree := (.conflictDup 2 5 7 10)
theorem t191035_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,3,11,2,8] [] [] t191035 = true := by
  decide +kernel
def t191034 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191034_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,3,11,2,8] [12] [] t191034 = true := by
  decide +kernel
def t191033 : CertTree := (.conflictDup 5 7 7 9)
theorem t191033_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,3,12,2,8] [] [] t191033 = true := by
  decide +kernel
def t191032 : CertTree := (.conflictDup 1 3 4 7)
theorem t191032_ok : checkTreeNode 11 72 13 [1,6,12,5,4,11,3,0,2,8] [] [] t191032 = true := by
  decide +kernel
def t191031 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191031_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,3,0,2,8] [12] [] t191031 = true := by
  decide +kernel
def t191030 : CertTree := (.branch false t211662 [(2,t211663),(7,t211664)])
theorem t191030_ok : checkTreeNode 11 72 13 [1,5,0,10,4,8,3,0,2,7] [] [] t191030 = true := by
  dsimp only [t191030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211662_ok,t211663_ok,t211664_ok]
  decide +kernel
def t191029 : CertTree := (.advance 4 6 t211661)
theorem t191029_ok : checkTreeNode 11 72 13 [1,5,0,7,4,9,3,0,2,8] [] [] t191029 = true := by
  dsimp only [t191029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211661_ok]
  decide +kernel
def t161433 : CertTree := (.conflictDup 4 7 7 9)
theorem t161433_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,3,11,2,5] [] [] t161433 = true := by
  decide +kernel
def t161432 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t161432_ok : checkTreeNode 11 72 12 [1,0,8,11,4,6,3,0,2,5] [] [] t161432 = true := by
  decide +kernel
def t161431 : CertTree := (.advance 0 2 t191046)
theorem t161431_ok : checkTreeNode 11 72 12 [1,11,8,0,4,6,3,0,2,5] [] [] t161431 = true := by
  dsimp only [t161431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191046_ok]
  decide +kernel
def t161430 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t161430_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,3,0,2,5] [11] [] t161430 = true := by
  decide +kernel
def t161429 : CertTree := (.branch false t191043 [(2,t191044),(5,t191045)])
theorem t161429_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,3,11,2,5] [] [] t161429 = true := by
  dsimp only [t161429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191043_ok,t191044_ok,t191045_ok]
  decide +kernel
def t161428 : CertTree := (.branch false t191040 [(2,t191041),(7,t191042)])
theorem t161428_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,3,0,2,5] [] [] t161428 = true := by
  dsimp only [t161428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191040_ok,t191041_ok,t191042_ok]
  decide +kernel
def t161427 : CertTree := (.branch false t191037 [(5,t191038),(7,t191039)])
theorem t161427_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,3,0,2,5] [] [] t161427 = true := by
  dsimp only [t161427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191037_ok,t191038_ok,t191039_ok]
  decide +kernel
def t161426 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t161426_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,3,0,2,5] [11] [] t161426 = true := by
  decide +kernel
def t161425 : CertTree := (.conflictDup 2 5 7 10)
theorem t161425_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,3,11,2,5] [] [] t161425 = true := by
  decide +kernel
def t161424 : CertTree := (.conflictDup 2 4 5 7)
theorem t161424_ok : checkTreeNode 11 72 12 [1,9,6,8,4,11,3,0,2,5] [] [] t161424 = true := by
  decide +kernel
def t161423 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161423_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,3,0,2,5] [11] [] t161423 = true := by
  decide +kernel
def t161422 : CertTree := (.branch false t191034 [(2,t191035),(5,t191036)])
theorem t161422_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,3,11,2,8] [] [] t161422 = true := by
  dsimp only [t161422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191034_ok,t191035_ok,t191036_ok]
  decide +kernel
def t161421 : CertTree := (.branch false t191031 [(2,t191032),(7,t191033)])
theorem t161421_ok : checkTreeNode 11 72 12 [1,6,0,5,4,11,3,0,2,8] [] [] t161421 = true := by
  dsimp only [t161421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191031_ok,t191032_ok,t191033_ok]
  decide +kernel
def t161420 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t161420_ok : checkTreeNode 11 72 12 [1,6,11,5,4,0,3,0,2,8] [] [] t161420 = true := by
  decide +kernel
def t161419 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t161419_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,3,0,2,8] [11] [] t161419 = true := by
  decide +kernel
def t161418 : CertTree := (.advance 4 6 t191030)
theorem t161418_ok : checkTreeNode 11 72 12 [1,5,0,10,4,8,3,0,2,7] [] [] t161418 = true := by
  dsimp only [t161418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191030_ok]
  decide +kernel
def t161417 : CertTree := (.conflictDup 5 7 7 9)
theorem t161417_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,3,11,2,7] [] [] t161417 = true := by
  decide +kernel
def t161416 : CertTree := (.conflictDup 0 3 4 7)
theorem t161416_ok : checkTreeNode 11 72 12 [1,5,11,8,4,10,3,0,2,7] [] [] t161416 = true := by
  decide +kernel
def t161415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161415_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,3,0,2,7] [11] [] t161415 = true := by
  decide +kernel
def t161414 : CertTree := (.conflictDup 1 4 6 10)
theorem t161414_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,3,11,2,7] [] [] t161414 = true := by
  decide +kernel
def t161413 : CertTree := (.conflictDup 2 4 4 7)
theorem t161413_ok : checkTreeNode 11 72 12 [1,5,10,8,4,11,3,0,2,7] [] [] t161413 = true := by
  decide +kernel
def t161412 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161412_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,3,0,2,7] [11] [] t161412 = true := by
  decide +kernel
def t161411 : CertTree := (.advance 5 7 t191029)
theorem t161411_ok : checkTreeNode 11 72 12 [1,5,0,7,4,9,3,0,2,8] [] [] t161411 = true := by
  dsimp only [t161411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191029_ok]
  decide +kernel
def t125072 : CertTree := (.branch false t161430 [(1,t161431),(3,t161432),(7,t161433)])
theorem t125072_ok : checkTreeNode 11 72 11 [1,0,8,0,4,6,3,0,2,5] [] [] t125072 = true := by
  dsimp only [t125072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161430_ok,t161431_ok,t161432_ok,t161433_ok]
  decide +kernel
def t125071 : CertTree := (.branch false t161426 [(2,t161427),(5,t161428),(7,t161429)])
theorem t125071_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,3,0,2,5] [] [] t125071 = true := by
  dsimp only [t125071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161426_ok,t161427_ok,t161428_ok,t161429_ok]
  decide +kernel
def t125070 : CertTree := (.branch false t161423 [(5,t161424),(7,t161425)])
theorem t125070_ok : checkTreeNode 11 72 11 [1,9,6,8,4,0,3,0,2,5] [] [] t125070 = true := by
  dsimp only [t125070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161423_ok,t161424_ok,t161425_ok]
  decide +kernel
def t125069 : CertTree := (.conflictDup 0 3 6 9)
theorem t125069_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,3,10,2,5] [] [] t125069 = true := by
  decide +kernel
def t125068 : CertTree := (.conflictDup 1 3 4 6)
theorem t125068_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,3,0,2,5] [] [] t125068 = true := by
  decide +kernel
def t125067 : CertTree := (.conflictDup 1 3 3 5)
theorem t125067_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,3,0,2,5] [] [] t125067 = true := by
  decide +kernel
def t125066 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t125066_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,3,0,2,5] [10] [] t125066 = true := by
  decide +kernel
def t125065 : CertTree := (.conflictDup 2 4 7 9)
theorem t125065_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,3,10,2,6] [] [] t125065 = true := by
  decide +kernel
def t125064 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125064_ok : checkTreeNode 11 72 11 [1,0,7,5,4,10,3,0,2,6] [] [] t125064 = true := by
  decide +kernel
def t125063 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t125063_ok : checkTreeNode 11 72 11 [1,10,7,5,4,0,3,0,2,6] [] [] t125063 = true := by
  decide +kernel
def t125062 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t125062_ok : checkTreeNode 11 72 11 [1,0,7,5,4,0,3,0,2,6] [10] [] t125062 = true := by
  decide +kernel
def t125061 : CertTree := (.branch false t161419 [(2,t161420),(5,t161421),(7,t161422)])
theorem t125061_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,3,0,2,8] [] [] t125061 = true := by
  dsimp only [t125061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161419_ok,t161420_ok,t161421_ok,t161422_ok]
  decide +kernel
def t125060 : CertTree := (.conflictDup 4 6 7 9)
theorem t125060_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,3,10,2,7] [] [] t125060 = true := by
  decide +kernel
def t125059 : CertTree := (.advance 5 7 t161418)
theorem t125059_ok : checkTreeNode 11 72 11 [1,5,0,10,4,8,3,0,2,7] [] [] t125059 = true := by
  dsimp only [t125059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161418_ok]
  decide +kernel
def t125058 : CertTree := (.conflictDup 1 3 4 7)
theorem t125058_ok : checkTreeNode 11 72 11 [1,5,10,0,4,8,3,0,2,7] [] [] t125058 = true := by
  decide +kernel
def t125057 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t125057_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,3,0,2,7] [10] [] t125057 = true := by
  decide +kernel
def t125056 : CertTree := (.conflictDup 3 5 7 9)
theorem t125056_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,3,10,2,7] [] [] t125056 = true := by
  decide +kernel
def t125055 : CertTree := (.branch false t161415 [(2,t161416),(7,t161417)])
theorem t125055_ok : checkTreeNode 11 72 11 [1,5,0,8,4,10,3,0,2,7] [] [] t125055 = true := by
  dsimp only [t125055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161415_ok,t161416_ok,t161417_ok]
  decide +kernel
def t125054 : CertTree := (.branch false t161412 [(5,t161413),(7,t161414)])
theorem t125054_ok : checkTreeNode 11 72 11 [1,5,10,8,4,0,3,0,2,7] [] [] t125054 = true := by
  dsimp only [t125054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161412_ok,t161413_ok,t161414_ok]
  decide +kernel
def t125053 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t125053_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,3,0,2,7] [10] [] t125053 = true := by
  decide +kernel
def t125052 : CertTree := (.conflictDup 1 3 6 8)
theorem t125052_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,3,10,2,7] [] [] t125052 = true := by
  decide +kernel
def t125051 : CertTree := (.conflictDup 1 3 5 7)
theorem t125051_ok : checkTreeNode 11 72 11 [1,5,8,0,4,10,3,0,2,7] [] [] t125051 = true := by
  decide +kernel
def t125050 : CertTree := (.conflictDup 0 3 3 5)
theorem t125050_ok : checkTreeNode 11 72 11 [1,5,8,10,4,0,3,0,2,7] [] [] t125050 = true := by
  decide +kernel
def t125049 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t125049_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,3,0,2,7] [10] [] t125049 = true := by
  decide +kernel
def t125048 : CertTree := (.advance 3 5 t161411)
theorem t125048_ok : checkTreeNode 11 72 11 [1,5,0,7,4,9,3,0,2,8] [] [] t125048 = true := by
  dsimp only [t125048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161411_ok]
  decide +kernel
def t86172 : CertTree := (.advance 4 6 t125072)
theorem t86172_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,3,0,2,5] [] [] t86172 = true := by
  dsimp only [t86172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125072_ok]
  decide +kernel
def t86171 : CertTree := (.conflictDup 5 7 7 9)
theorem t86171_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,3,9,2,5] [] [] t86171 = true := by
  decide +kernel
def t86170 : CertTree := (.conflictDup 2 4 4 7)
theorem t86170_ok : checkTreeNode 11 72 10 [1,0,9,6,4,8,3,0,2,5] [] [] t86170 = true := by
  decide +kernel
def t86169 : CertTree := (.conflictDup 0 2 3 5)
theorem t86169_ok : checkTreeNode 11 72 10 [1,9,0,6,4,8,3,0,2,5] [] [] t86169 = true := by
  decide +kernel
def t86168 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86168_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,3,0,2,5] [9] [] t86168 = true := by
  decide +kernel
def t86167 : CertTree := (.conflictDup 2 4 6 9)
theorem t86167_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,3,9,2,5] [] [] t86167 = true := by
  decide +kernel
def t86166 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t86166_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,3,0,2,5] [] [] t86166 = true := by
  decide +kernel
def t86165 : CertTree := (.conflictDup 0 2 3 5)
theorem t86165_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,3,0,2,5] [] [] t86165 = true := by
  decide +kernel
def t86164 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86164_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,3,0,2,5] [9] [] t86164 = true := by
  decide +kernel
def t86163 : CertTree := (.advance 3 5 t125071)
theorem t86163_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,3,0,2,5] [] [] t86163 = true := by
  dsimp only [t86163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125071_ok]
  decide +kernel
def t86162 : CertTree := (.conflictDup 5 7 7 9)
theorem t86162_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,3,9,2,5] [] [] t86162 = true := by
  decide +kernel
def t86161 : CertTree := (.conflictDup 2 4 4 7)
theorem t86161_ok : checkTreeNode 11 72 10 [1,0,6,9,4,8,3,0,2,5] [] [] t86161 = true := by
  decide +kernel
def t86160 : CertTree := (.conflictDup 1 3 4 7)
theorem t86160_ok : checkTreeNode 11 72 10 [1,9,6,0,4,8,3,0,2,5] [] [] t86160 = true := by
  decide +kernel
def t86159 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t86159_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,3,0,2,5] [9] [] t86159 = true := by
  decide +kernel
def t86158 : CertTree := (.conflictDup 2 4 6 9)
theorem t86158_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,3,9,2,5] [] [] t86158 = true := by
  decide +kernel
def t86157 : CertTree := (.conflictDup 3 5 5 7)
theorem t86157_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,3,0,2,5] [] [] t86157 = true := by
  decide +kernel
def t86156 : CertTree := (.advance 0 2 t125070)
theorem t86156_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,3,0,2,5] [] [] t86156 = true := by
  dsimp only [t86156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125070_ok]
  decide +kernel
def t86155 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86155_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,3,0,2,5] [9] [] t86155 = true := by
  decide +kernel
def t86154 : CertTree := (.branch false t125066 [(3,t125067),(5,t125068),(7,t125069)])
theorem t86154_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,3,0,2,5] [] [] t86154 = true := by
  dsimp only [t86154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125066_ok,t125067_ok,t125068_ok,t125069_ok]
  decide +kernel
def t86153 : CertTree := (.branch false t125062 [(1,t125063),(5,t125064),(7,t125065)])
theorem t86153_ok : checkTreeNode 11 72 10 [1,0,7,5,4,0,3,0,2,6] [] [] t86153 = true := by
  dsimp only [t86153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125062_ok,t125063_ok,t125064_ok,t125065_ok]
  decide +kernel
def t86152 : CertTree := (.advance 8 10 t125061)
theorem t86152_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,3,0,2,8] [] [] t86152 = true := by
  dsimp only [t86152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125061_ok]
  decide +kernel
def t86151 : CertTree := (.conflictDup 4 6 7 9)
theorem t86151_ok : checkTreeNode 11 72 10 [1,0,5,0,4,7,3,9,2,6] [] [] t86151 = true := by
  decide +kernel
def t86150 : CertTree := (.conflictDup 2 4 4 7)
theorem t86150_ok : checkTreeNode 11 72 10 [1,0,5,9,4,7,3,0,2,6] [] [] t86150 = true := by
  decide +kernel
def t86149 : CertTree := (.conflictDup 0 2 5 7)
theorem t86149_ok : checkTreeNode 11 72 10 [1,9,5,0,4,7,3,0,2,6] [] [] t86149 = true := by
  decide +kernel
def t86148 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t86148_ok : checkTreeNode 11 72 10 [1,0,5,0,4,7,3,0,2,6] [9] [] t86148 = true := by
  decide +kernel
def t86147 : CertTree := (.conflictDup 3 5 7 9)
theorem t86147_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,3,9,2,6] [] [] t86147 = true := by
  decide +kernel
def t86146 : CertTree := (.conflictDup 2 4 5 7)
theorem t86146_ok : checkTreeNode 11 72 10 [1,0,5,7,4,9,3,0,2,6] [] [] t86146 = true := by
  decide +kernel
def t86145 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86145_ok : checkTreeNode 11 72 10 [1,9,5,7,4,0,3,0,2,6] [] [] t86145 = true := by
  decide +kernel
def t86144 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86144_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,3,0,2,6] [9] [] t86144 = true := by
  decide +kernel
def t86143 : CertTree := (.conflictDup 1 3 7 9)
theorem t86143_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,3,9,2,8] [] [] t86143 = true := by
  decide +kernel
def t86142 : CertTree := (.conflictDup 0 3 5 7)
theorem t86142_ok : checkTreeNode 11 72 10 [1,6,5,0,4,9,3,0,2,8] [] [] t86142 = true := by
  decide +kernel
def t86141 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86141_ok : checkTreeNode 11 72 10 [1,6,5,9,4,0,3,0,2,8] [] [] t86141 = true := by
  decide +kernel
def t86140 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t86140_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,3,0,2,8] [9] [] t86140 = true := by
  decide +kernel
def t86139 : CertTree := (.branch false t125057 [(2,t125058),(3,t125059),(7,t125060)])
theorem t86139_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,3,0,2,7] [] [] t86139 = true := by
  dsimp only [t86139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125057_ok,t125058_ok,t125059_ok,t125060_ok]
  decide +kernel
def t86138 : CertTree := (.branch false t125053 [(2,t125054),(5,t125055),(7,t125056)])
theorem t86138_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,3,0,2,7] [] [] t86138 = true := by
  dsimp only [t86138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125053_ok,t125054_ok,t125055_ok,t125056_ok]
  decide +kernel
def t86137 : CertTree := (.branch false t125049 [(3,t125050),(5,t125051),(7,t125052)])
theorem t86137_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,3,0,2,7] [] [] t86137 = true := by
  dsimp only [t86137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125049_ok,t125050_ok,t125051_ok,t125052_ok]
  decide +kernel
def t86136 : CertTree := (.conflictDup 3 5 7 9)
theorem t86136_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,3,9,2,8] [] [] t86136 = true := by
  decide +kernel
def t86135 : CertTree := (.advance 8 10 t125048)
theorem t86135_ok : checkTreeNode 11 72 10 [1,5,0,7,4,9,3,0,2,8] [] [] t86135 = true := by
  dsimp only [t86135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125048_ok]
  decide +kernel
def t86134 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86134_ok : checkTreeNode 11 72 10 [1,5,9,7,4,0,3,0,2,8] [] [] t86134 = true := by
  decide +kernel
def t86133 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t86133_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,3,0,2,8] [9] [] t86133 = true := by
  decide +kernel
def t86132 : CertTree := (.conflictDup 1 3 6 8)
theorem t86132_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,9,2,8] [] [] t86132 = true := by
  decide +kernel
def t86131 : CertTree := (.conflictDup 1 3 5 7)
theorem t86131_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,3,0,2,8] [] [] t86131 = true := by
  decide +kernel
def t86130 : CertTree := (.conflictDup 0 3 3 5)
theorem t86130_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,3,0,2,8] [] [] t86130 = true := by
  decide +kernel
def t86129 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t86129_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,3,0,2,8] [9] [] t86129 = true := by
  decide +kernel
def t51768 : CertTree := (.conflictDup 4 6 7 9)
theorem t51768_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,3,8,2,5] [] [] t51768 = true := by
  decide +kernel
def t51767 : CertTree := (.dual 9998 [(833,p 0x2a520e29061282884107922082),(2500,p 0x38a1082)] [])
theorem t51767_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,3,0,2,5] [] [] t51767 = true := by
  decide +kernel
def t51766 : CertTree := (.advance 5 7 t86172)
theorem t51766_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,3,0,2,5] [] [] t51766 = true := by
  dsimp only [t51766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86172_ok]
  decide +kernel
def t51765 : CertTree := (.conflictDup 0 2 5 7)
theorem t51765_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,3,0,2,5] [] [] t51765 = true := by
  decide +kernel
def t51764 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t51764_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,3,0,2,5] [8] [] t51764 = true := by
  decide +kernel
def t51763 : CertTree := (.conflictDup 3 5 7 9)
theorem t51763_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,3,8,2,5] [] [] t51763 = true := by
  decide +kernel
def t51762 : CertTree := (.branch false t86168 [(1,t86169),(2,t86170),(7,t86171)])
theorem t51762_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,3,0,2,5] [] [] t51762 = true := by
  dsimp only [t51762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86168_ok,t86169_ok,t86170_ok,t86171_ok]
  decide +kernel
def t51761 : CertTree := (.branch false t86164 [(1,t86165),(5,t86166),(7,t86167)])
theorem t51761_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,3,0,2,5] [] [] t51761 = true := by
  dsimp only [t51761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86164_ok,t86165_ok,t86166_ok,t86167_ok]
  decide +kernel
def t51760 : CertTree := (.advance 0 2 t86163)
theorem t51760_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,3,0,2,5] [] [] t51760 = true := by
  dsimp only [t51760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86163_ok]
  decide +kernel
def t51759 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51759_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,3,0,2,5] [8] [] t51759 = true := by
  decide +kernel
def t51758 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t51758_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,3,8,2,5] [] [] t51758 = true := by
  decide +kernel
def t51757 : CertTree := (.branch false t86159 [(1,t86160),(3,t86161),(7,t86162)])
theorem t51757_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,3,0,2,5] [] [] t51757 = true := by
  dsimp only [t51757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86159_ok,t86160_ok,t86161_ok,t86162_ok]
  decide +kernel
def t51756 : CertTree := (.branch false t86155 [(1,t86156),(5,t86157),(7,t86158)])
theorem t51756_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,3,0,2,5] [] [] t51756 = true := by
  dsimp only [t51756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86155_ok,t86156_ok,t86157_ok,t86158_ok]
  decide +kernel
def t51755 : CertTree := (.advance 0 2 t86154)
theorem t51755_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,3,0,2,5] [] [] t51755 = true := by
  dsimp only [t51755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86154_ok]
  decide +kernel
def t51754 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51754_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,3,0,2,5] [8] [] t51754 = true := by
  decide +kernel
def t51753 : CertTree := (.advance 3 5 t86153)
theorem t51753_ok : checkTreeNode 11 72 9 [1,0,7,5,4,0,3,0,2,6] [] [] t51753 = true := by
  dsimp only [t51753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86153_ok]
  decide +kernel
def t51752 : CertTree := (.advance 3 5 t86152)
theorem t51752_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,0,2,8] [] [] t51752 = true := by
  dsimp only [t51752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86152_ok]
  decide +kernel
def t51751 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51751_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,8,2,0] [] [] t51751 = true := by
  decide +kernel
def t51750 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51750_ok : checkTreeNode 11 72 9 [1,6,0,5,4,8,3,0,2,0] [] [] t51750 = true := by
  decide +kernel
def t51749 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51749_ok : checkTreeNode 11 72 9 [1,6,8,5,4,0,3,0,2,0] [] [] t51749 = true := by
  decide +kernel
def t51748 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51748_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,3,0,2,0] [8] [] t51748 = true := by
  decide +kernel
def t51747 : CertTree := (.branch false t86148 [(1,t86149),(3,t86150),(7,t86151)])
theorem t51747_ok : checkTreeNode 11 72 9 [1,0,5,0,4,7,3,0,2,6] [] [] t51747 = true := by
  dsimp only [t51747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86148_ok,t86149_ok,t86150_ok,t86151_ok]
  decide +kernel
def t51746 : CertTree := (.branch false t86144 [(1,t86145),(5,t86146),(7,t86147)])
theorem t51746_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,3,0,2,6] [] [] t51746 = true := by
  dsimp only [t51746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86144_ok,t86145_ok,t86146_ok,t86147_ok]
  decide +kernel
def t51745 : CertTree := (.branch false t86140 [(3,t86141),(5,t86142),(7,t86143)])
theorem t51745_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,0,2,8] [] [] t51745 = true := by
  dsimp only [t51745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86140_ok,t86141_ok,t86142_ok,t86143_ok]
  decide +kernel
def t51744 : CertTree := (.conflictDup 1 3 6 8)
theorem t51744_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,8,2,0] [] [] t51744 = true := by
  decide +kernel
def t51743 : CertTree := (.conflictDup 1 3 5 7)
theorem t51743_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,3,0,2,0] [] [] t51743 = true := by
  decide +kernel
def t51742 : CertTree := (.conflictDup 0 3 3 5)
theorem t51742_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,3,0,2,0] [] [] t51742 = true := by
  decide +kernel
def t51741 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51741_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,3,0,2,0] [8] [] t51741 = true := by
  decide +kernel
def t51740 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t51740_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,8,2,7] [] [] t51740 = true := by
  decide +kernel
def t51739 : CertTree := (.advance 8 10 t86139)
theorem t51739_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,3,0,2,7] [] [] t51739 = true := by
  dsimp only [t51739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86139_ok]
  decide +kernel
def t51738 : CertTree := (.advance 8 10 t86138)
theorem t51738_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,3,0,2,7] [] [] t51738 = true := by
  dsimp only [t51738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86138_ok]
  decide +kernel
def t51737 : CertTree := (.advance 8 10 t86137)
theorem t51737_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,3,0,2,7] [] [] t51737 = true := by
  dsimp only [t51737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86137_ok]
  decide +kernel
def t51736 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51736_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,3,0,2,7] [8] [] t51736 = true := by
  decide +kernel
def t51735 : CertTree := (.conflictDup 5 7 8 10)
theorem t51735_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,0,2,8] [] [] t51735 = true := by
  decide +kernel
def t51734 : CertTree := (.conflictDup 5 7 7 9)
theorem t51734_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,8,2,0] [] [] t51734 = true := by
  decide +kernel
def t51733 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51733_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,3,0,2,0] [] [] t51733 = true := by
  decide +kernel
def t51732 : CertTree := (.conflictDup 0 3 4 7)
theorem t51732_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,3,0,2,0] [] [] t51732 = true := by
  decide +kernel
def t51731 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51731_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,3,0,2,0] [8] [] t51731 = true := by
  decide +kernel
def t51730 : CertTree := (.branch false t86133 [(2,t86134),(5,t86135),(7,t86136)])
theorem t51730_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,0,2,8] [] [] t51730 = true := by
  dsimp only [t51730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86133_ok,t86134_ok,t86135_ok,t86136_ok]
  decide +kernel
def t51729 : CertTree := (.conflictDup 3 5 6 8)
theorem t51729_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,8,2,0] [] [] t51729 = true := by
  decide +kernel
def t51728 : CertTree := (.conflictDup 3 5 5 7)
theorem t51728_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,3,0,2,0] [] [] t51728 = true := by
  decide +kernel
def t51727 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t51727_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,3,0,2,0] [] [] t51727 = true := by
  decide +kernel
def t51726 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51726_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,3,0,2,0] [8] [] t51726 = true := by
  decide +kernel
def t51725 : CertTree := (.branch false t86129 [(3,t86130),(5,t86131),(7,t86132)])
theorem t51725_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,0,2,8] [] [] t51725 = true := by
  dsimp only [t51725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86129_ok,t86130_ok,t86131_ok,t86132_ok]
  decide +kernel
def t51724 : CertTree := (.conflictDup 0 3 6 9)
theorem t51724_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,8,2,0] [] [] t51724 = true := by
  decide +kernel
def t51723 : CertTree := (.conflictDup 1 3 4 6)
theorem t51723_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,3,0,2,0] [] [] t51723 = true := by
  decide +kernel
def t51722 : CertTree := (.conflictDup 1 3 3 5)
theorem t51722_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,3,0,2,0] [] [] t51722 = true := by
  decide +kernel
def t51721 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51721_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,3,0,2,0] [8] [] t51721 = true := by
  decide +kernel
def t26558 : CertTree := (.branch false t51764 [(1,t51765),(2,t51766),(3,t51767),(7,t51768)])
theorem t26558_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,3,0,2,5] [] [] t26558 = true := by
  dsimp only [t26558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51764_ok,t51765_ok,t51766_ok,t51767_ok,t51768_ok]
  decide +kernel
def t26557 : CertTree := (.branch false t51759 [(1,t51760),(2,t51761),(5,t51762),(7,t51763)])
theorem t26557_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,3,0,2,5] [] [] t26557 = true := by
  dsimp only [t26557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51759_ok,t51760_ok,t51761_ok,t51762_ok,t51763_ok]
  decide +kernel
def t26556 : CertTree := (.branch false t51754 [(1,t51755),(3,t51756),(5,t51757),(7,t51758)])
theorem t26556_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,3,0,2,5] [] [] t26556 = true := by
  dsimp only [t26556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51754_ok,t51755_ok,t51756_ok,t51757_ok,t51758_ok]
  decide +kernel
def t26555 : CertTree := (.conflictDup 3 5 7 9)
theorem t26555_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,3,7,2,6] [] [] t26555 = true := by
  decide +kernel
def t26554 : CertTree := (.dual 9998 [(714,p 0x15290714830a4147922082),(1429,p 0x842038a1082),(1428,p 0x38a1082),(715,p 0x18c6)] [])
theorem t26554_ok : checkTreeNode 11 72 8 [1,0,0,5,4,7,3,0,2,6] [] [] t26554 = true := by
  decide +kernel
def t26553 : CertTree := (.advance 8 10 t51753)
theorem t26553_ok : checkTreeNode 11 72 8 [1,0,7,5,4,0,3,0,2,6] [] [] t26553 = true := by
  dsimp only [t26553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51753_ok]
  decide +kernel
def t26552 : CertTree := (.conflictDup 0 2 8 10)
theorem t26552_ok : checkTreeNode 11 72 8 [1,7,0,5,4,0,3,0,2,6] [] [] t26552 = true := by
  decide +kernel
def t26551 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t26551_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,3,0,2,6] [7] [] t26551 = true := by
  decide +kernel
def t26550 : CertTree := (.branch false t51748 [(2,t51749),(5,t51750),(7,t51751),(9,t51752)])
theorem t26550_ok : checkTreeNode 11 72 8 [1,6,0,5,4,0,3,0,2,0] [] [] t26550 = true := by
  dsimp only [t26550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51748_ok,t51749_ok,t51750_ok,t51751_ok,t51752_ok]
  decide +kernel
def t26549 : CertTree := (.dual 20 [(2,p 0x990628b14830e1882),(3,p 0x68c628b14830e1882)] [])
theorem t26549_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,7,2,6] [] [] t26549 = true := by
  decide +kernel
def t26548 : CertTree := (.advance 8 10 t51747)
theorem t26548_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,3,0,2,6] [] [] t26548 = true := by
  dsimp only [t26548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51747_ok]
  decide +kernel
def t26547 : CertTree := (.advance 8 10 t51746)
theorem t26547_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,3,0,2,6] [] [] t26547 = true := by
  dsimp only [t26547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51746_ok]
  decide +kernel
def t26546 : CertTree := (.conflictDup 0 2 8 10)
theorem t26546_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,3,0,2,6] [] [] t26546 = true := by
  decide +kernel
def t26545 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26545_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,3,0,2,6] [7] [] t26545 = true := by
  decide +kernel
def t26544 : CertTree := (.branch false t51741 [(3,t51742),(5,t51743),(7,t51744),(9,t51745)])
theorem t26544_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,3,0,2,0] [] [] t26544 = true := by
  dsimp only [t26544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51741_ok,t51742_ok,t51743_ok,t51744_ok,t51745_ok]
  decide +kernel
def t26543 : CertTree := (.branch false t51736 [(2,t51737),(3,t51738),(5,t51739),(7,t51740)])
theorem t26543_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,0,2,7] [] [] t26543 = true := by
  dsimp only [t26543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51736_ok,t51737_ok,t51738_ok,t51739_ok,t51740_ok]
  decide +kernel
def t26542 : CertTree := (.dual 10000 [(167,p 0x15294914a40a51c992628f2c518828c2),(166,p 0x15294914a40a51c88e628d2c418820c2),(1500,p 0x15294914a40a51c78e628b24318818c2),(1334,p 0x2a529218c61618c6)] [])
theorem t26542_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,7,2,0] [] [] t26542 = true := by
  decide +kernel
def t26541 : CertTree := (.branch false t51731 [(2,t51732),(3,t51733),(7,t51734),(9,t51735)])
theorem t26541_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,3,0,2,0] [] [] t26541 = true := by
  dsimp only [t26541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51731_ok,t51732_ok,t51733_ok,t51734_ok,t51735_ok]
  decide +kernel
def t26540 : CertTree := (.branch false t51726 [(2,t51727),(5,t51728),(7,t51729),(9,t51730)])
theorem t26540_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,3,0,2,0] [] [] t26540 = true := by
  dsimp only [t26540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51726_ok,t51727_ok,t51728_ok,t51729_ok,t51730_ok]
  decide +kernel
def t26539 : CertTree := (.branch false t51721 [(3,t51722),(5,t51723),(7,t51724),(9,t51725)])
theorem t26539_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,3,0,2,0] [] [] t26539 = true := by
  dsimp only [t26539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51721_ok,t51722_ok,t51723_ok,t51724_ok,t51725_ok]
  decide +kernel
def t26538 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t26538_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,3,0,2,0] [7] [] t26538 = true := by
  decide +kernel
def t10968 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t10968_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,6,2,5] [] [] t10968 = true := by
  decide +kernel
def t10967 : CertTree := (.advance 8 10 t26558)
theorem t10967_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,3,0,2,5] [] [] t10967 = true := by
  dsimp only [t10967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26558_ok]
  decide +kernel
def t10966 : CertTree := (.advance 8 10 t26557)
theorem t10966_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,3,0,2,5] [] [] t10966 = true := by
  dsimp only [t10966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26557_ok]
  decide +kernel
def t10965 : CertTree := (.advance 8 10 t26556)
theorem t10965_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,3,0,2,5] [] [] t10965 = true := by
  dsimp only [t10965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26556_ok]
  decide +kernel
def t10964 : CertTree := (.conflictDup 0 2 8 10)
theorem t10964_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,3,0,2,5] [] [] t10964 = true := by
  decide +kernel
def t10963 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t10963_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,0,2,5] [6] [] t10963 = true := by
  decide +kernel
def t10962 : CertTree := (.branch false t26551 [(1,t26552),(2,t26553),(5,t26554),(7,t26555)])
theorem t10962_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,0,2,6] [] [] t10962 = true := by
  dsimp only [t10962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26551_ok,t26552_ok,t26553_ok,t26554_ok,t26555_ok]
  decide +kernel
def t10961 : CertTree := (.conflictDup 3 5 6 8)
theorem t10961_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,6,2,0] [] [] t10961 = true := by
  decide +kernel
def t10960 : CertTree := (.conflictDup 3 5 5 7)
theorem t10960_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,3,0,2,0] [] [] t10960 = true := by
  decide +kernel
def t10959 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10959_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,3,0,2,0] [] [] t10959 = true := by
  decide +kernel
def t10958 : CertTree := (.advance 0 2 t26550)
theorem t10958_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,3,0,2,0] [] [] t10958 = true := by
  dsimp only [t10958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26550_ok]
  decide +kernel
def t10957 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10957_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,3,0,2,0] [6] [] t10957 = true := by
  decide +kernel
def t10956 : CertTree := (.branch false t26545 [(1,t26546),(3,t26547),(5,t26548),(7,t26549)])
theorem t10956_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,0,2,6] [] [] t10956 = true := by
  dsimp only [t10956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26545_ok,t26546_ok,t26547_ok,t26548_ok,t26549_ok]
  decide +kernel
def t10955 : CertTree := (.dual 16 [(1,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c78c628b14830e1882)] [])
theorem t10955_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,6,2,0] [] [] t10955 = true := by
  decide +kernel
def t10954 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10954_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,3,0,2,0] [] [] t10954 = true := by
  decide +kernel
def t10953 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10953_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,3,0,2,0] [] [] t10953 = true := by
  decide +kernel
def t10952 : CertTree := (.advance 0 2 t26544)
theorem t10952_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,3,0,2,0] [] [] t10952 = true := by
  dsimp only [t10952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26544_ok]
  decide +kernel
def t10951 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10951_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,3,0,2,0] [6] [] t10951 = true := by
  decide +kernel
def t10950 : CertTree := (.branch false t26538 [(2,t26539),(3,t26540),(5,t26541),(7,t26542),(9,t26543)])
theorem t10950_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,3,0,2,0] [] [] t10950 = true := by
  dsimp only [t10950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26538_ok,t26539_ok,t26540_ok,t26541_ok,t26542_ok,t26543_ok]
  decide +kernel
def t3504 : CertTree := (.branch false t10963 [(1,t10964),(2,t10965),(3,t10966),(5,t10967),(7,t10968)])
theorem t3504_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,0,2,5] [] [] t3504 = true := by
  dsimp only [t3504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10963_ok,t10964_ok,t10965_ok,t10966_ok,t10967_ok,t10968_ok]
  decide +kernel
def t3503 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3503_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,5,2,0] [] [] t3503 = true := by
  decide +kernel
def t3502 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t3502_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,3,0,2,0] [] [] t3502 = true := by
  decide +kernel
def t3501 : CertTree := (.branch false t10957 [(1,t10958),(2,t10959),(5,t10960),(7,t10961),(9,t10962)])
theorem t3501_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,3,0,2,0] [] [] t3501 = true := by
  dsimp only [t3501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10957_ok,t10958_ok,t10959_ok,t10960_ok,t10961_ok,t10962_ok]
  decide +kernel
def t3500 : CertTree := (.branch false t10951 [(1,t10952),(3,t10953),(5,t10954),(7,t10955),(9,t10956)])
theorem t3500_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,3,0,2,0] [] [] t3500 = true := by
  dsimp only [t3500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10951_ok,t10952_ok,t10953_ok,t10954_ok,t10955_ok,t10956_ok]
  decide +kernel
def t3499 : CertTree := (.advance 0 2 t10950)
theorem t3499_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,3,0,2,0] [] [] t3499 = true := by
  dsimp only [t3499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10950_ok]
  decide +kernel
def t3498 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t3498_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,0,2,0] [5] [] t3498 = true := by
  decide +kernel
def t770 : CertTree := (.branch false t3498 [(1,t3499),(2,t3500),(3,t3501),(5,t3502),(7,t3503),(9,t3504)])
theorem t770_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,3,0,2,0] [] [] t770 = true := by
  dsimp only [t770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3498_ok,t3499_ok,t3500_ok,t3501_ok,t3502_ok,t3503_ok,t3504_ok]
  decide +kernel
end Pure11L72
