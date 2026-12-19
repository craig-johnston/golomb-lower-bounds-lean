import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230425 : CertTree := (.conflictDup 0 4 6 10)
theorem t230425_ok : checkTreeNode 11 72 19 [1,3,18,6,7,8,12,5,9,2] [10] [] t230425 = true := by
  decide +kernel
def t230424 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230424_ok : checkTreeNode 11 72 19 [1,3,0,6,7,8,12,5,9,2] [18,10] [] t230424 = true := by
  decide +kernel
def t230022 : CertTree := (.conflictDup 1 3 6 9)
theorem t230022_ok : checkTreeNode 11 72 18 [1,3,17,6,10,11,8,5,7,2] [15] [] t230022 = true := by
  decide +kernel
def t230021 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230021_ok : checkTreeNode 11 72 18 [1,3,0,6,10,11,8,5,7,2] [17,15] [] t230021 = true := by
  decide +kernel
def t230020 : CertTree := (.branch false t230424 [(2,t230425)])
theorem t230020_ok : checkTreeNode 11 72 18 [1,3,0,6,7,8,12,5,9,2] [10] [] t230020 = true := by
  dsimp only [t230020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230424_ok,t230425_ok]
  decide +kernel
def t229060 : CertTree := (.conflictDup 2 4 6 10)
theorem t229060_ok : checkTreeNode 11 72 17 [1,3,16,6,11,10,8,5,7,2] [15] [] t229060 = true := by
  decide +kernel
def t229059 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229059_ok : checkTreeNode 11 72 17 [1,3,0,6,11,10,8,5,7,2] [16,15] [] t229059 = true := by
  decide +kernel
def t229058 : CertTree := (.branch false t230021 [(2,t230022)])
theorem t229058_ok : checkTreeNode 11 72 17 [1,3,0,6,10,11,8,5,7,2] [15] [] t229058 = true := by
  dsimp only [t229058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230021_ok,t230022_ok]
  decide +kernel
def t229057 : CertTree := (.conflictDup 2 4 6 9)
theorem t229057_ok : checkTreeNode 11 72 17 [1,3,16,6,11,8,10,5,7,2] [13] [] t229057 = true := by
  decide +kernel
def t229056 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229056_ok : checkTreeNode 11 72 17 [1,3,0,6,11,8,10,5,7,2] [16,13] [] t229056 = true := by
  decide +kernel
def t229055 : CertTree := (.advance 6 8 t230020)
theorem t229055_ok : checkTreeNode 11 72 17 [1,3,0,6,7,8,12,5,9,2] [10] [] t229055 = true := by
  dsimp only [t229055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230020_ok]
  decide +kernel
def t229054 : CertTree := (.conflictDup 3 5 6 10)
theorem t229054_ok : checkTreeNode 11 72 17 [1,3,6,16,11,7,8,5,12,2] [] [] t229054 = true := by
  decide +kernel
def t229053 : CertTree := (.dual 1 [] [])
theorem t229053_ok : checkTreeNode 11 72 17 [1,3,6,0,11,7,8,5,12,2] [16] [] t229053 = true := by
  decide +kernel
def t226843 : CertTree := (.conflictDup 2 5 5 10)
theorem t226843_ok : checkTreeNode 11 72 16 [1,3,15,6,11,10,8,5,7,2] [] [] t226843 = true := by
  decide +kernel
def t226842 : CertTree := (.branch false t229059 [(2,t229060)])
theorem t226842_ok : checkTreeNode 11 72 16 [1,3,0,6,11,10,8,5,7,2] [15] [] t226842 = true := by
  dsimp only [t226842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229059_ok,t229060_ok]
  decide +kernel
def t226841 : CertTree := (.conflictDup 2 5 5 9)
theorem t226841_ok : checkTreeNode 11 72 16 [1,3,15,6,10,11,8,5,7,2] [] [] t226841 = true := by
  decide +kernel
def t226840 : CertTree := (.advance 3 5 t229058)
theorem t226840_ok : checkTreeNode 11 72 16 [1,3,0,6,10,11,8,5,7,2] [15] [] t226840 = true := by
  dsimp only [t226840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229058_ok]
  decide +kernel
def t226839 : CertTree := (.branch false t229056 [(2,t229057)])
theorem t226839_ok : checkTreeNode 11 72 16 [1,3,0,6,11,8,10,5,7,2] [13] [] t226839 = true := by
  dsimp only [t226839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229056_ok,t229057_ok]
  decide +kernel
def t226838 : CertTree := (.advance 7 10 t229055)
theorem t226838_ok : checkTreeNode 11 72 16 [1,3,0,6,7,8,12,5,9,2] [10] [] t226838 = true := by
  dsimp only [t226838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229055_ok]
  decide +kernel
def t226837 : CertTree := (.branch false t229053 [(3,t229054)])
theorem t226837_ok : checkTreeNode 11 72 16 [1,3,6,0,11,7,8,5,12,2] [] [] t226837 = true := by
  dsimp only [t226837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229053_ok,t229054_ok]
  decide +kernel
def t222596 : CertTree := (.branch false t226842 [(2,t226843)])
theorem t222596_ok : checkTreeNode 11 72 15 [1,3,0,6,11,10,8,5,7,2] [] [] t222596 = true := by
  dsimp only [t222596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226842_ok,t226843_ok]
  decide +kernel
def t222595 : CertTree := (.branch false t226840 [(2,t226841)])
theorem t222595_ok : checkTreeNode 11 72 15 [1,3,0,6,10,11,8,5,7,2] [] [] t222595 = true := by
  dsimp only [t222595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226840_ok,t226841_ok]
  decide +kernel
def t222594 : CertTree := (.advance 6 8 t226839)
theorem t222594_ok : checkTreeNode 11 72 15 [1,3,0,6,11,8,10,5,7,2] [13] [] t222594 = true := by
  dsimp only [t222594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226839_ok]
  decide +kernel
def t222593 : CertTree := (.advance 4 6 t226838)
theorem t222593_ok : checkTreeNode 11 72 15 [1,3,0,6,7,8,12,5,9,2] [10] [] t222593 = true := by
  dsimp only [t222593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226838_ok]
  decide +kernel
def t222592 : CertTree := (.advance 5 7 t226837)
theorem t222592_ok : checkTreeNode 11 72 15 [1,3,6,0,11,7,8,5,12,2] [] [] t222592 = true := by
  dsimp only [t222592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226837_ok]
  decide +kernel
def t222591 : CertTree := (.conflictDup 2 5 6 9)
theorem t222591_ok : checkTreeNode 11 72 15 [1,3,6,14,8,7,12,5,11,2] [] [] t222591 = true := by
  decide +kernel
def t222590 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t222590_ok : checkTreeNode 11 72 15 [1,3,6,0,8,7,12,5,11,2] [14] [] t222590 = true := by
  decide +kernel
def t222589 : CertTree := (.conflictDup 1 5 6 10)
theorem t222589_ok : checkTreeNode 11 72 15 [1,3,6,14,7,8,12,5,11,2] [] [] t222589 = true := by
  decide +kernel
def t222588 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t222588_ok : checkTreeNode 11 72 15 [1,3,6,0,7,8,12,5,11,2] [14] [] t222588 = true := by
  decide +kernel
def t212683 : CertTree := (.advance 7 10 t222596)
theorem t212683_ok : checkTreeNode 11 72 14 [1,3,0,6,11,10,8,5,7,2] [] [] t212683 = true := by
  dsimp only [t212683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222596_ok]
  decide +kernel
def t212682 : CertTree := (.advance 7 10 t222595)
theorem t212682_ok : checkTreeNode 11 72 14 [1,3,0,6,10,11,8,5,7,2] [] [] t212682 = true := by
  dsimp only [t212682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222595_ok]
  decide +kernel
def t212681 : CertTree := (.conflictDup 1 4 6 9)
theorem t212681_ok : checkTreeNode 11 72 14 [1,3,13,6,11,8,10,5,7,2] [] [] t212681 = true := by
  decide +kernel
def t212680 : CertTree := (.advance 7 10 t222594)
theorem t212680_ok : checkTreeNode 11 72 14 [1,3,0,6,11,8,10,5,7,2] [13] [] t212680 = true := by
  dsimp only [t212680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222594_ok]
  decide +kernel
def t212679 : CertTree := (.conflictDup 4 6 6 8)
theorem t212679_ok : checkTreeNode 11 72 14 [1,3,0,6,10,8,13,5,7,2] [11] [] t212679 = true := by
  decide +kernel
def t212678 : CertTree := (.conflictDup 1 3 3 5)
theorem t212678_ok : checkTreeNode 11 72 14 [1,3,13,6,10,8,0,5,7,2] [11] [] t212678 = true := by
  decide +kernel
def t212677 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212677_ok : checkTreeNode 11 72 14 [1,3,0,6,10,8,0,5,7,2] [13,11] [] t212677 = true := by
  decide +kernel
def t212676 : CertTree := (.advance 7 9 t222593)
theorem t212676_ok : checkTreeNode 11 72 14 [1,3,0,6,7,8,12,5,9,2] [10] [] t212676 = true := by
  dsimp only [t212676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222593_ok]
  decide +kernel
def t212675 : CertTree := (.conflictDup 5 7 8 10)
theorem t212675_ok : checkTreeNode 11 72 14 [1,3,6,0,11,8,7,5,13,2] [] [] t212675 = true := by
  decide +kernel
def t212674 : CertTree := (.conflictDup 2 4 4 6)
theorem t212674_ok : checkTreeNode 11 72 14 [1,3,6,13,11,8,7,5,0,2] [] [] t212674 = true := by
  decide +kernel
def t212673 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t212673_ok : checkTreeNode 11 72 14 [1,3,6,0,11,8,7,5,0,2] [13] [] t212673 = true := by
  decide +kernel
def t212672 : CertTree := (.conflictDup 5 7 7 9)
theorem t212672_ok : checkTreeNode 11 72 14 [1,3,6,0,8,11,7,5,13,2] [] [] t212672 = true := by
  decide +kernel
def t212671 : CertTree := (.conflictDup 0 4 5 8)
theorem t212671_ok : checkTreeNode 11 72 14 [1,3,6,13,8,11,7,5,0,2] [] [] t212671 = true := by
  decide +kernel
def t212670 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t212670_ok : checkTreeNode 11 72 14 [1,3,6,0,8,11,7,5,0,2] [13] [] t212670 = true := by
  decide +kernel
def t212669 : CertTree := (.conflictDup 1 4 7 10)
theorem t212669_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,7,5,13,2] [] [] t212669 = true := by
  decide +kernel
def t212668 : CertTree := (.conflictDup 2 5 5 8)
theorem t212668_ok : checkTreeNode 11 72 14 [1,3,6,11,8,13,7,5,0,2] [] [] t212668 = true := by
  decide +kernel
def t212667 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212667_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,7,5,0,2] [13] [] t212667 = true := by
  decide +kernel
def t212666 : CertTree := (.conflictDup 0 4 7 9)
theorem t212666_ok : checkTreeNode 11 72 14 [1,3,6,8,11,0,7,5,13,2] [] [] t212666 = true := by
  decide +kernel
def t212665 : CertTree := (.conflictDup 2 5 5 8)
theorem t212665_ok : checkTreeNode 11 72 14 [1,3,6,8,11,13,7,5,0,2] [] [] t212665 = true := by
  decide +kernel
def t212664 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t212664_ok : checkTreeNode 11 72 14 [1,3,6,8,11,0,7,5,0,2] [13] [] t212664 = true := by
  decide +kernel
def t212663 : CertTree := (.advance 8 10 t222592)
theorem t212663_ok : checkTreeNode 11 72 14 [1,3,6,0,11,7,8,5,12,2] [] [] t212663 = true := by
  dsimp only [t212663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222592_ok]
  decide +kernel
def t212662 : CertTree := (.branch false t222590 [(3,t222591)])
theorem t212662_ok : checkTreeNode 11 72 14 [1,3,6,0,8,7,12,5,11,2] [] [] t212662 = true := by
  dsimp only [t212662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222590_ok,t222591_ok]
  decide +kernel
def t212661 : CertTree := (.conflictDup 2 4 7 10)
theorem t212661_ok : checkTreeNode 11 72 14 [1,3,6,13,8,7,11,5,12,2] [] [] t212661 = true := by
  decide +kernel
def t212660 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t212660_ok : checkTreeNode 11 72 14 [1,3,6,0,8,7,11,5,12,2] [13] [] t212660 = true := by
  decide +kernel
def t212659 : CertTree := (.branch false t222588 [(3,t222589)])
theorem t212659_ok : checkTreeNode 11 72 14 [1,3,6,0,7,8,12,5,11,2] [] [] t212659 = true := by
  dsimp only [t212659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222588_ok,t222589_ok]
  decide +kernel
def t193067 : CertTree := (.advance 6 8 t212683)
theorem t193067_ok : checkTreeNode 11 72 13 [1,3,0,6,11,10,8,5,7,2] [] [] t193067 = true := by
  dsimp only [t193067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212683_ok]
  decide +kernel
def t193066 : CertTree := (.advance 6 8 t212682)
theorem t193066_ok : checkTreeNode 11 72 13 [1,3,0,6,10,11,8,5,7,2] [] [] t193066 = true := by
  dsimp only [t193066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212682_ok]
  decide +kernel
def t193065 : CertTree := (.branch false t212680 [(2,t212681)])
theorem t193065_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,10,5,7,2] [] [] t193065 = true := by
  dsimp only [t193065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212680_ok,t212681_ok]
  decide +kernel
def t193064 : CertTree := (.branch false t212677 [(2,t212678),(6,t212679)])
theorem t193064_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,0,5,7,2] [11] [] t193064 = true := by
  dsimp only [t193064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212677_ok,t212678_ok,t212679_ok]
  decide +kernel
def t193063 : CertTree := (.advance 3 5 t212676)
theorem t193063_ok : checkTreeNode 11 72 13 [1,3,0,6,7,8,12,5,9,2] [10] [] t193063 = true := by
  dsimp only [t193063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212676_ok]
  decide +kernel
def t193062 : CertTree := (.conflictDup 0 3 7 10)
theorem t193062_ok : checkTreeNode 11 72 13 [1,3,12,6,7,8,0,5,9,2] [10] [] t193062 = true := by
  decide +kernel
def t193061 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193061_ok : checkTreeNode 11 72 13 [1,3,0,6,7,8,0,5,9,2] [12,10] [] t193061 = true := by
  decide +kernel
def t193060 : CertTree := (.conflictDup 4 6 6 8)
theorem t193060_ok : checkTreeNode 11 72 13 [1,3,0,6,7,10,12,5,9,2] [8] [] t193060 = true := by
  decide +kernel
def t193059 : CertTree := (.conflictDup 0 3 7 10)
theorem t193059_ok : checkTreeNode 11 72 13 [1,3,12,6,7,10,0,5,9,2] [8] [] t193059 = true := by
  decide +kernel
def t193058 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193058_ok : checkTreeNode 11 72 13 [1,3,0,6,7,10,0,5,9,2] [12,8] [] t193058 = true := by
  decide +kernel
def t193057 : CertTree := (.branch false t212673 [(3,t212674),(8,t212675)])
theorem t193057_ok : checkTreeNode 11 72 13 [1,3,6,0,11,8,7,5,0,2] [] [] t193057 = true := by
  dsimp only [t193057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212673_ok,t212674_ok,t212675_ok]
  decide +kernel
def t193056 : CertTree := (.branch false t212670 [(3,t212671),(8,t212672)])
theorem t193056_ok : checkTreeNode 11 72 13 [1,3,6,0,8,11,7,5,0,2] [] [] t193056 = true := by
  dsimp only [t193056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212670_ok,t212671_ok,t212672_ok]
  decide +kernel
def t193055 : CertTree := (.branch false t212667 [(5,t212668),(8,t212669)])
theorem t193055_ok : checkTreeNode 11 72 13 [1,3,6,11,8,0,7,5,0,2] [] [] t193055 = true := by
  dsimp only [t193055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212667_ok,t212668_ok,t212669_ok]
  decide +kernel
def t193054 : CertTree := (.branch false t212664 [(5,t212665),(8,t212666)])
theorem t193054_ok : checkTreeNode 11 72 13 [1,3,6,8,11,0,7,5,0,2] [] [] t193054 = true := by
  dsimp only [t193054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212664_ok,t212665_ok,t212666_ok]
  decide +kernel
def t193053 : CertTree := (.advance 6 8 t212663)
theorem t193053_ok : checkTreeNode 11 72 13 [1,3,6,0,11,7,8,5,12,2] [] [] t193053 = true := by
  dsimp only [t193053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212663_ok]
  decide +kernel
def t193052 : CertTree := (.conflictDup 2 4 4 6)
theorem t193052_ok : checkTreeNode 11 72 13 [1,3,6,12,11,7,8,5,0,2] [] [] t193052 = true := by
  decide +kernel
def t193051 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193051_ok : checkTreeNode 11 72 13 [1,3,6,0,11,7,8,5,0,2] [12] [] t193051 = true := by
  decide +kernel
def t193050 : CertTree := (.advance 8 10 t212662)
theorem t193050_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,12,5,11,2] [] [] t193050 = true := by
  dsimp only [t193050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212662_ok]
  decide +kernel
def t193049 : CertTree := (.conflictDup 2 4 7 10)
theorem t193049_ok : checkTreeNode 11 72 13 [1,3,6,12,8,7,0,5,11,2] [] [] t193049 = true := by
  decide +kernel
def t193048 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t193048_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,0,5,11,2] [12] [] t193048 = true := by
  decide +kernel
def t193047 : CertTree := (.branch false t212660 [(3,t212661)])
theorem t193047_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,11,5,12,2] [] [] t193047 = true := by
  dsimp only [t193047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212660_ok,t212661_ok]
  decide +kernel
def t193046 : CertTree := (.conflictDup 2 4 5 7)
theorem t193046_ok : checkTreeNode 11 72 13 [1,3,6,12,8,7,11,5,0,2] [] [] t193046 = true := by
  decide +kernel
def t193045 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193045_ok : checkTreeNode 11 72 13 [1,3,6,0,8,7,11,5,0,2] [12] [] t193045 = true := by
  decide +kernel
def t193044 : CertTree := (.conflictDup 3 5 7 10)
theorem t193044_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,0,5,12,2] [] [] t193044 = true := by
  decide +kernel
def t193043 : CertTree := (.conflictDup 2 4 6 8)
theorem t193043_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,12,5,0,2] [] [] t193043 = true := by
  decide +kernel
def t193042 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193042_ok : checkTreeNode 11 72 13 [1,3,6,11,8,7,0,5,0,2] [12] [] t193042 = true := by
  decide +kernel
def t193041 : CertTree := (.conflictDup 5 7 7 10)
theorem t193041_ok : checkTreeNode 11 72 13 [1,3,6,0,7,11,8,5,12,2] [] [] t193041 = true := by
  decide +kernel
def t193040 : CertTree := (.conflictDup 3 5 5 7)
theorem t193040_ok : checkTreeNode 11 72 13 [1,3,6,12,7,11,8,5,0,2] [] [] t193040 = true := by
  decide +kernel
def t193039 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193039_ok : checkTreeNode 11 72 13 [1,3,6,0,7,11,8,5,0,2] [12] [] t193039 = true := by
  decide +kernel
def t193038 : CertTree := (.conflictDup 2 4 7 9)
theorem t193038_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,8,5,12,2] [] [] t193038 = true := by
  decide +kernel
def t193037 : CertTree := (.conflictDup 1 4 5 7)
theorem t193037_ok : checkTreeNode 11 72 13 [1,3,6,11,7,12,8,5,0,2] [] [] t193037 = true := by
  decide +kernel
def t193036 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t193036_ok : checkTreeNode 11 72 13 [1,3,6,11,7,0,8,5,0,2] [12] [] t193036 = true := by
  decide +kernel
def t193035 : CertTree := (.advance 8 10 t212659)
theorem t193035_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,12,5,11,2] [] [] t193035 = true := by
  dsimp only [t193035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212659_ok]
  decide +kernel
def t193034 : CertTree := (.conflictDup 2 4 7 10)
theorem t193034_ok : checkTreeNode 11 72 13 [1,3,6,12,7,8,0,5,11,2] [] [] t193034 = true := by
  decide +kernel
def t193033 : CertTree := (.dual 8 [(1,p 0x44739858a41842082102),(1,p 0x111ce6122106),(2,p 0x39ce)] [])
theorem t193033_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,0,5,11,2] [12] [] t193033 = true := by
  decide +kernel
def t193032 : CertTree := (.conflictDup 5 7 7 10)
theorem t193032_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,11,5,12,2] [] [] t193032 = true := by
  decide +kernel
def t193031 : CertTree := (.conflictDup 3 5 5 7)
theorem t193031_ok : checkTreeNode 11 72 13 [1,3,6,12,7,8,11,5,0,2] [] [] t193031 = true := by
  decide +kernel
def t193030 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193030_ok : checkTreeNode 11 72 13 [1,3,6,0,7,8,11,5,0,2] [12] [] t193030 = true := by
  decide +kernel
def t193029 : CertTree := (.conflictDup 2 4 7 9)
theorem t193029_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,0,5,12,2] [] [] t193029 = true := by
  decide +kernel
def t193028 : CertTree := (.conflictDup 2 4 6 8)
theorem t193028_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,12,5,0,2] [] [] t193028 = true := by
  decide +kernel
def t193027 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193027_ok : checkTreeNode 11 72 13 [1,3,6,11,7,8,0,5,0,2] [12] [] t193027 = true := by
  decide +kernel
def t193026 : CertTree := (.conflictDup 4 6 7 10)
theorem t193026_ok : checkTreeNode 11 72 13 [1,3,6,7,11,8,0,5,12,2] [] [] t193026 = true := by
  decide +kernel
def t193025 : CertTree := (.conflictDup 0 4 6 8)
theorem t193025_ok : checkTreeNode 11 72 13 [1,3,6,7,11,8,12,5,0,2] [] [] t193025 = true := by
  decide +kernel
def t193024 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t193024_ok : checkTreeNode 11 72 13 [1,3,6,7,11,8,0,5,0,2] [12] [] t193024 = true := by
  decide +kernel
def t164006 : CertTree := (.advance 7 9 t193067)
theorem t164006_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,8,5,7,2] [] [] t164006 = true := by
  dsimp only [t164006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193067_ok]
  decide +kernel
def t164005 : CertTree := (.conflictDup 1 3 7 10)
theorem t164005_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,8,5,7,2] [] [] t164005 = true := by
  decide +kernel
def t164004 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t164004_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,8,5,7,2] [11] [] t164004 = true := by
  decide +kernel
def t164003 : CertTree := (.advance 7 9 t193066)
theorem t164003_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,8,5,7,2] [] [] t164003 = true := by
  dsimp only [t164003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193066_ok]
  decide +kernel
def t164002 : CertTree := (.conflictDup 1 3 7 10)
theorem t164002_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,8,5,7,2] [] [] t164002 = true := by
  decide +kernel
def t164001 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t164001_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,8,5,7,2] [11] [] t164001 = true := by
  decide +kernel
def t164000 : CertTree := (.advance 7 9 t193065)
theorem t164000_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,10,5,7,2] [] [] t164000 = true := by
  dsimp only [t164000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193065_ok]
  decide +kernel
def t163999 : CertTree := (.conflictDup 1 3 7 10)
theorem t163999_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,10,5,7,2] [] [] t163999 = true := by
  decide +kernel
def t163998 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t163998_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,10,5,7,2] [11] [] t163998 = true := by
  decide +kernel
def t163997 : CertTree := (.conflictDup 3 5 6 8)
theorem t163997_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,11,5,7,2] [] [] t163997 = true := by
  decide +kernel
def t163996 : CertTree := (.conflictDup 1 3 7 10)
theorem t163996_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,0,5,7,2] [] [] t163996 = true := by
  decide +kernel
def t163995 : CertTree := (.advance 7 9 t193064)
theorem t163995_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,0,5,7,2] [11] [] t163995 = true := by
  dsimp only [t163995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193064_ok]
  decide +kernel
def t163994 : CertTree := (.conflictDup 4 6 6 9)
theorem t163994_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,7,5,8,2] [] [] t163994 = true := by
  decide +kernel
def t163993 : CertTree := (.conflictDup 0 3 7 10)
theorem t163993_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,7,5,8,2] [] [] t163993 = true := by
  decide +kernel
def t163992 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t163992_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,7,5,8,2] [11] [] t163992 = true := by
  decide +kernel
def t163991 : CertTree := (.conflictDup 3 6 6 10)
theorem t163991_ok : checkTreeNode 11 72 12 [1,3,0,6,11,7,9,5,8,2] [] [] t163991 = true := by
  decide +kernel
def t163990 : CertTree := (.conflictDup 0 3 7 10)
theorem t163990_ok : checkTreeNode 11 72 12 [1,3,11,6,0,7,9,5,8,2] [] [] t163990 = true := by
  decide +kernel
def t163989 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t163989_ok : checkTreeNode 11 72 12 [1,3,0,6,0,7,9,5,8,2] [11] [] t163989 = true := by
  decide +kernel
def t163988 : CertTree := (.branch false t193061 [(2,t193062),(6,t193063)])
theorem t163988_ok : checkTreeNode 11 72 12 [1,3,0,6,7,8,0,5,9,2] [10] [] t163988 = true := by
  dsimp only [t163988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193061_ok,t193062_ok,t193063_ok]
  decide +kernel
def t163987 : CertTree := (.branch false t193058 [(2,t193059),(6,t193060)])
theorem t163987_ok : checkTreeNode 11 72 12 [1,3,0,6,7,10,0,5,9,2] [8] [] t163987 = true := by
  dsimp only [t163987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193058_ok,t193059_ok,t193060_ok]
  decide +kernel
def t163986 : CertTree := (.conflictDup 3 6 6 9)
theorem t163986_ok : checkTreeNode 11 72 12 [1,3,0,6,7,11,9,5,10,2] [8] [] t163986 = true := by
  decide +kernel
def t163985 : CertTree := (.conflictDup 2 4 7 10)
theorem t163985_ok : checkTreeNode 11 72 12 [1,3,11,6,7,0,9,5,10,2] [8] [] t163985 = true := by
  decide +kernel
def t163984 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163984_ok : checkTreeNode 11 72 12 [1,3,0,6,7,0,9,5,10,2] [11,8] [] t163984 = true := by
  decide +kernel
def t163983 : CertTree := (.conflictDup 3 5 8 10)
theorem t163983_ok : checkTreeNode 11 72 12 [1,3,0,6,7,10,9,5,11,2] [8] [] t163983 = true := by
  decide +kernel
def t163982 : CertTree := (.conflictDup 1 3 6 8)
theorem t163982_ok : checkTreeNode 11 72 12 [1,3,11,6,7,10,9,5,0,2] [8] [] t163982 = true := by
  decide +kernel
def t163981 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163981_ok : checkTreeNode 11 72 12 [1,3,0,6,7,10,9,5,0,2] [11,8] [] t163981 = true := by
  decide +kernel
def t163980 : CertTree := (.conflictDup 4 6 6 8)
theorem t163980_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,11,5,10,2] [8] [] t163980 = true := by
  decide +kernel
def t163979 : CertTree := (.conflictDup 2 4 7 10)
theorem t163979_ok : checkTreeNode 11 72 12 [1,3,11,6,7,9,0,5,10,2] [8] [] t163979 = true := by
  decide +kernel
def t163978 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163978_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,0,5,10,2] [11,8] [] t163978 = true := by
  decide +kernel
def t163977 : CertTree := (.conflictDup 3 5 8 10)
theorem t163977_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,10,5,11,2] [8] [] t163977 = true := by
  decide +kernel
def t163976 : CertTree := (.conflictDup 0 3 6 8)
theorem t163976_ok : checkTreeNode 11 72 12 [1,3,11,6,7,9,10,5,0,2] [8] [] t163976 = true := by
  decide +kernel
def t163975 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163975_ok : checkTreeNode 11 72 12 [1,3,0,6,7,9,10,5,0,2] [11,8] [] t163975 = true := by
  decide +kernel
def t163974 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t163974_ok : checkTreeNode 11 72 12 [1,3,6,0,0,8,7,5,11,2] [] [] t163974 = true := by
  decide +kernel
def t163973 : CertTree := (.advance 6 8 t193057)
theorem t163973_ok : checkTreeNode 11 72 12 [1,3,6,0,11,8,7,5,0,2] [] [] t163973 = true := by
  dsimp only [t163973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193057_ok]
  decide +kernel
def t163972 : CertTree := (.conflictDup 1 4 5 8)
theorem t163972_ok : checkTreeNode 11 72 12 [1,3,6,11,0,8,7,5,0,2] [] [] t163972 = true := by
  decide +kernel
def t163971 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t163971_ok : checkTreeNode 11 72 12 [1,3,6,0,0,8,7,5,0,2] [11] [] t163971 = true := by
  decide +kernel
def t163970 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t163970_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,7,5,11,2] [] [] t163970 = true := by
  decide +kernel
def t163969 : CertTree := (.advance 6 8 t193056)
theorem t163969_ok : checkTreeNode 11 72 12 [1,3,6,0,8,11,7,5,0,2] [] [] t163969 = true := by
  dsimp only [t163969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193056_ok]
  decide +kernel
def t163968 : CertTree := (.advance 6 8 t193055)
theorem t163968_ok : checkTreeNode 11 72 12 [1,3,6,11,8,0,7,5,0,2] [] [] t163968 = true := by
  dsimp only [t163968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193055_ok]
  decide +kernel
def t163967 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163967_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,7,5,0,2] [11] [] t163967 = true := by
  decide +kernel
def t163966 : CertTree := (.conflictDup 0 4 7 10)
theorem t163966_ok : checkTreeNode 11 72 12 [1,3,6,8,0,0,7,5,11,2] [] [] t163966 = true := by
  decide +kernel
def t163965 : CertTree := (.conflictDup 0 4 5 7)
theorem t163965_ok : checkTreeNode 11 72 12 [1,3,6,8,0,11,7,5,0,2] [] [] t163965 = true := by
  decide +kernel
def t163964 : CertTree := (.advance 6 8 t193054)
theorem t163964_ok : checkTreeNode 11 72 12 [1,3,6,8,11,0,7,5,0,2] [] [] t163964 = true := by
  dsimp only [t163964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193054_ok]
  decide +kernel
def t163963 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t163963_ok : checkTreeNode 11 72 12 [1,3,6,8,0,0,7,5,0,2] [11] [] t163963 = true := by
  decide +kernel
def t163962 : CertTree := (.conflictDup 6 8 8 10)
theorem t163962_ok : checkTreeNode 11 72 12 [1,3,6,0,0,7,8,5,11,2] [] [] t163962 = true := by
  decide +kernel
def t163961 : CertTree := (.branch false t193051 [(3,t193052),(8,t193053)])
theorem t163961_ok : checkTreeNode 11 72 12 [1,3,6,0,11,7,8,5,0,2] [] [] t163961 = true := by
  dsimp only [t163961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193051_ok,t193052_ok,t193053_ok]
  decide +kernel
def t163960 : CertTree := (.conflictDup 1 4 5 8)
theorem t163960_ok : checkTreeNode 11 72 12 [1,3,6,11,0,7,8,5,0,2] [] [] t163960 = true := by
  decide +kernel
def t163959 : CertTree := (.dual 8 [(1,p 0x2a525029271e68a41842082102),(1,p 0x29291a2108)] [])
theorem t163959_ok : checkTreeNode 11 72 12 [1,3,6,0,0,7,8,5,0,2] [11] [] t163959 = true := by
  decide +kernel
def t163958 : CertTree := (.branch false t193048 [(3,t193049),(6,t193050)])
theorem t163958_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,0,5,11,2] [] [] t163958 = true := by
  dsimp only [t163958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193048_ok,t193049_ok,t193050_ok]
  decide +kernel
def t163957 : CertTree := (.branch false t193045 [(3,t193046),(8,t193047)])
theorem t163957_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,11,5,0,2] [] [] t163957 = true := by
  dsimp only [t163957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193045_ok,t193046_ok,t193047_ok]
  decide +kernel
def t163956 : CertTree := (.branch false t193042 [(6,t193043),(8,t193044)])
theorem t163956_ok : checkTreeNode 11 72 12 [1,3,6,11,8,7,0,5,0,2] [] [] t163956 = true := by
  dsimp only [t163956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193042_ok,t193043_ok,t193044_ok]
  decide +kernel
def t163955 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t163955_ok : checkTreeNode 11 72 12 [1,3,6,0,8,7,0,5,0,2] [11] [] t163955 = true := by
  decide +kernel
def t163954 : CertTree := (.conflictDup 0 4 7 10)
theorem t163954_ok : checkTreeNode 11 72 12 [1,3,6,8,0,7,0,5,11,2] [] [] t163954 = true := by
  decide +kernel
def t163953 : CertTree := (.conflictDup 0 4 5 7)
theorem t163953_ok : checkTreeNode 11 72 12 [1,3,6,8,0,7,11,5,0,2] [] [] t163953 = true := by
  decide +kernel
def t163952 : CertTree := (.conflictDup 0 4 4 6)
theorem t163952_ok : checkTreeNode 11 72 12 [1,3,6,8,11,7,0,5,0,2] [] [] t163952 = true := by
  decide +kernel
def t163951 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t163951_ok : checkTreeNode 11 72 12 [1,3,6,8,0,7,0,5,0,2] [11] [] t163951 = true := by
  decide +kernel
def t163950 : CertTree := (.conflictDup 6 8 8 10)
theorem t163950_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,8,5,11,2] [] [] t163950 = true := by
  decide +kernel
def t163949 : CertTree := (.branch false t193039 [(3,t193040),(8,t193041)])
theorem t163949_ok : checkTreeNode 11 72 12 [1,3,6,0,7,11,8,5,0,2] [] [] t163949 = true := by
  dsimp only [t163949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193039_ok,t193040_ok,t193041_ok]
  decide +kernel
def t163948 : CertTree := (.branch false t193036 [(5,t193037),(8,t193038)])
theorem t163948_ok : checkTreeNode 11 72 12 [1,3,6,11,7,0,8,5,0,2] [] [] t163948 = true := by
  dsimp only [t163948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193036_ok,t193037_ok,t193038_ok]
  decide +kernel
def t163947 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t163947_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,8,5,0,2] [11] [] t163947 = true := by
  decide +kernel
def t163946 : CertTree := (.branch false t193033 [(3,t193034),(6,t193035)])
theorem t163946_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,0,5,11,2] [] [] t163946 = true := by
  dsimp only [t163946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193033_ok,t193034_ok,t193035_ok]
  decide +kernel
def t163945 : CertTree := (.branch false t193030 [(3,t193031),(8,t193032)])
theorem t163945_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,11,5,0,2] [] [] t163945 = true := by
  dsimp only [t163945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193030_ok,t193031_ok,t193032_ok]
  decide +kernel
def t163944 : CertTree := (.branch false t193027 [(6,t193028),(8,t193029)])
theorem t163944_ok : checkTreeNode 11 72 12 [1,3,6,11,7,8,0,5,0,2] [] [] t163944 = true := by
  dsimp only [t163944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193027_ok,t193028_ok,t193029_ok]
  decide +kernel
def t163943 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t163943_ok : checkTreeNode 11 72 12 [1,3,6,0,7,8,0,5,0,2] [11] [] t163943 = true := by
  decide +kernel
def t163942 : CertTree := (.conflictDup 2 4 8 10)
theorem t163942_ok : checkTreeNode 11 72 12 [1,3,6,7,0,8,0,5,11,2] [] [] t163942 = true := by
  decide +kernel
def t163941 : CertTree := (.conflictDup 1 4 6 8)
theorem t163941_ok : checkTreeNode 11 72 12 [1,3,6,7,0,8,11,5,0,2] [] [] t163941 = true := by
  decide +kernel
def t163940 : CertTree := (.branch false t193024 [(6,t193025),(8,t193026)])
theorem t163940_ok : checkTreeNode 11 72 12 [1,3,6,7,11,8,0,5,0,2] [] [] t163940 = true := by
  dsimp only [t163940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193024_ok,t193025_ok,t193026_ok]
  decide +kernel
def t163939 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t163939_ok : checkTreeNode 11 72 12 [1,3,6,7,0,8,0,5,0,2] [11] [] t163939 = true := by
  decide +kernel
def t127473 : CertTree := (.branch false t164004 [(2,t164005),(4,t164006)])
theorem t127473_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,8,5,7,2] [] [] t127473 = true := by
  dsimp only [t127473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164004_ok,t164005_ok,t164006_ok]
  decide +kernel
def t127472 : CertTree := (.branch false t164001 [(2,t164002),(5,t164003)])
theorem t127472_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,8,5,7,2] [] [] t127472 = true := by
  dsimp only [t127472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164001_ok,t164002_ok,t164003_ok]
  decide +kernel
def t127471 : CertTree := (.conflictDup 0 3 7 10)
theorem t127471_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,8,5,7,2] [] [] t127471 = true := by
  decide +kernel
def t127470 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127470_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,5,7,2] [10] [] t127470 = true := by
  decide +kernel
def t127469 : CertTree := (.branch false t163998 [(2,t163999),(4,t164000)])
theorem t127469_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,5,7,2] [] [] t127469 = true := by
  dsimp only [t127469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163998_ok,t163999_ok,t164000_ok]
  decide +kernel
def t127468 : CertTree := (.branch false t163995 [(2,t163996),(6,t163997)])
theorem t127468_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,5,7,2] [] [] t127468 = true := by
  dsimp only [t127468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163995_ok,t163996_ok,t163997_ok]
  decide +kernel
def t127467 : CertTree := (.conflictDup 0 3 7 10)
theorem t127467_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,5,7,2] [] [] t127467 = true := by
  decide +kernel
def t127466 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t127466_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,5,7,2] [10] [] t127466 = true := by
  decide +kernel
def t127465 : CertTree := (.branch false t163992 [(2,t163993),(4,t163994)])
theorem t127465_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,7,5,8,2] [] [] t127465 = true := by
  dsimp only [t127465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163992_ok,t163993_ok,t163994_ok]
  decide +kernel
def t127464 : CertTree := (.conflictDup 3 5 7 10)
theorem t127464_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,7,5,9,2] [] [] t127464 = true := by
  decide +kernel
def t127463 : CertTree := (.conflictDup 2 4 7 10)
theorem t127463_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,7,5,9,2] [] [] t127463 = true := by
  decide +kernel
def t127462 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t127462_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,7,5,9,2] [10] [] t127462 = true := by
  decide +kernel
def t127461 : CertTree := (.conflictDup 6 8 8 10)
theorem t127461_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,7,5,10,2] [] [] t127461 = true := by
  decide +kernel
def t127460 : CertTree := (.conflictDup 2 4 5 7)
theorem t127460_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,7,5,0,2] [] [] t127460 = true := by
  decide +kernel
def t127459 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t127459_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,7,5,0,2] [10] [] t127459 = true := by
  decide +kernel
def t127458 : CertTree := (.branch false t163989 [(2,t163990),(4,t163991)])
theorem t127458_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,9,5,8,2] [] [] t127458 = true := by
  dsimp only [t127458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163989_ok,t163990_ok,t163991_ok]
  decide +kernel
def t127457 : CertTree := (.conflictDup 3 5 7 10)
theorem t127457_ok : checkTreeNode 11 72 11 [1,3,0,6,10,7,8,5,9,2] [] [] t127457 = true := by
  decide +kernel
def t127456 : CertTree := (.conflictDup 2 4 7 10)
theorem t127456_ok : checkTreeNode 11 72 11 [1,3,10,6,0,7,8,5,9,2] [] [] t127456 = true := by
  decide +kernel
def t127455 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t127455_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,8,5,9,2] [10] [] t127455 = true := by
  decide +kernel
def t127454 : CertTree := (.conflictDup 4 6 7 9)
theorem t127454_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,0,5,10,2] [9] [] t127454 = true := by
  decide +kernel
def t127453 : CertTree := (.conflictDup 4 6 6 8)
theorem t127453_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,10,5,0,2] [9] [] t127453 = true := by
  decide +kernel
def t127452 : CertTree := (.conflictDup 0 3 3 5)
theorem t127452_ok : checkTreeNode 11 72 11 [1,3,10,6,8,7,0,5,0,2] [9] [] t127452 = true := by
  decide +kernel
def t127451 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127451_ok : checkTreeNode 11 72 11 [1,3,0,6,8,7,0,5,0,2] [10,9] [] t127451 = true := by
  decide +kernel
def t127450 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t127450_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,10,5,9,2] [8] [] t127450 = true := by
  decide +kernel
def t127449 : CertTree := (.conflictDup 3 5 7 10)
theorem t127449_ok : checkTreeNode 11 72 11 [1,3,0,6,10,7,0,5,9,2] [8] [] t127449 = true := by
  decide +kernel
def t127448 : CertTree := (.conflictDup 2 4 7 10)
theorem t127448_ok : checkTreeNode 11 72 11 [1,3,10,6,0,7,0,5,9,2] [8] [] t127448 = true := by
  decide +kernel
def t127447 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127447_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,0,5,9,2] [10,8] [] t127447 = true := by
  decide +kernel
def t127446 : CertTree := (.conflictDup 3 5 7 9)
theorem t127446_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,0,5,10,2] [8] [] t127446 = true := by
  decide +kernel
def t127445 : CertTree := (.conflictDup 3 5 6 8)
theorem t127445_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,10,5,0,2] [8] [] t127445 = true := by
  decide +kernel
def t127444 : CertTree := (.conflictDup 2 4 4 6)
theorem t127444_ok : checkTreeNode 11 72 11 [1,3,10,6,9,7,0,5,0,2] [8] [] t127444 = true := by
  decide +kernel
def t127443 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127443_ok : checkTreeNode 11 72 11 [1,3,0,6,9,7,0,5,0,2] [10,8] [] t127443 = true := by
  decide +kernel
def t127442 : CertTree := (.conflictDup 4 6 6 8)
theorem t127442_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,10,5,9,2] [] [] t127442 = true := by
  decide +kernel
def t127441 : CertTree := (.conflictDup 2 4 7 10)
theorem t127441_ok : checkTreeNode 11 72 11 [1,3,10,6,7,8,0,5,9,2] [] [] t127441 = true := by
  decide +kernel
def t127440 : CertTree := (.advance 8 10 t163988)
theorem t127440_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,0,5,9,2] [10] [] t127440 = true := by
  dsimp only [t127440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163988_ok]
  decide +kernel
def t127439 : CertTree := (.conflictDup 5 7 7 10)
theorem t127439_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,9,5,10,2] [] [] t127439 = true := by
  decide +kernel
def t127438 : CertTree := (.conflictDup 0 3 6 8)
theorem t127438_ok : checkTreeNode 11 72 11 [1,3,10,6,7,8,9,5,0,2] [] [] t127438 = true := by
  decide +kernel
def t127437 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t127437_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,9,5,0,2] [10] [] t127437 = true := by
  decide +kernel
def t127436 : CertTree := (.conflictDup 4 6 7 9)
theorem t127436_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,0,5,10,2] [9] [] t127436 = true := by
  decide +kernel
def t127435 : CertTree := (.conflictDup 4 6 6 8)
theorem t127435_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,10,5,0,2] [9] [] t127435 = true := by
  decide +kernel
def t127434 : CertTree := (.conflictDup 1 3 3 5)
theorem t127434_ok : checkTreeNode 11 72 11 [1,3,10,6,7,8,0,5,0,2] [9] [] t127434 = true := by
  decide +kernel
def t127433 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127433_ok : checkTreeNode 11 72 11 [1,3,0,6,7,8,0,5,0,2] [10,9] [] t127433 = true := by
  decide +kernel
def t127432 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t127432_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,10,5,9,2] [8] [] t127432 = true := by
  decide +kernel
def t127431 : CertTree := (.advance 8 10 t163987)
theorem t127431_ok : checkTreeNode 11 72 11 [1,3,0,6,7,10,0,5,9,2] [8] [] t127431 = true := by
  dsimp only [t127431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163987_ok]
  decide +kernel
def t127430 : CertTree := (.conflictDup 2 4 7 10)
theorem t127430_ok : checkTreeNode 11 72 11 [1,3,10,6,7,0,0,5,9,2] [8] [] t127430 = true := by
  decide +kernel
def t127429 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127429_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,0,5,9,2] [10,8] [] t127429 = true := by
  decide +kernel
def t127428 : CertTree := (.branch false t163984 [(2,t163985),(5,t163986)])
theorem t127428_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,9,5,10,2] [8] [] t127428 = true := by
  dsimp only [t127428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163984_ok,t163985_ok,t163986_ok]
  decide +kernel
def t127427 : CertTree := (.branch false t163981 [(2,t163982),(8,t163983)])
theorem t127427_ok : checkTreeNode 11 72 11 [1,3,0,6,7,10,9,5,0,2] [8] [] t127427 = true := by
  dsimp only [t127427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163981_ok,t163982_ok,t163983_ok]
  decide +kernel
def t127426 : CertTree := (.conflictDup 0 3 6 8)
theorem t127426_ok : checkTreeNode 11 72 11 [1,3,10,6,7,0,9,5,0,2] [8] [] t127426 = true := by
  decide +kernel
def t127425 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t127425_ok : checkTreeNode 11 72 11 [1,3,0,6,7,0,9,5,0,2] [10,8] [] t127425 = true := by
  decide +kernel
def t127424 : CertTree := (.branch false t163978 [(2,t163979),(6,t163980)])
theorem t127424_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,0,5,10,2] [8] [] t127424 = true := by
  dsimp only [t127424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163978_ok,t163979_ok,t163980_ok]
  decide +kernel
def t127423 : CertTree := (.branch false t163975 [(2,t163976),(8,t163977)])
theorem t127423_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,10,5,0,2] [8] [] t127423 = true := by
  dsimp only [t127423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163975_ok,t163976_ok,t163977_ok]
  decide +kernel
def t127422 : CertTree := (.conflictDup 2 4 4 6)
theorem t127422_ok : checkTreeNode 11 72 11 [1,3,10,6,7,9,0,5,0,2] [8] [] t127422 = true := by
  decide +kernel
def t127421 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127421_ok : checkTreeNode 11 72 11 [1,3,0,6,7,9,0,5,0,2] [10,8] [] t127421 = true := by
  decide +kernel
def t127420 : CertTree := (.conflictDup 4 6 7 10)
theorem t127420_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,5,10,2] [7] [] t127420 = true := by
  decide +kernel
def t127419 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t127419_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,10,5,0,2] [7] [] t127419 = true := by
  decide +kernel
def t127418 : CertTree := (.conflictDup 0 3 3 5)
theorem t127418_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,0,5,0,2] [7] [] t127418 = true := by
  decide +kernel
def t127417 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127417_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,5,0,2] [10,7] [] t127417 = true := by
  decide +kernel
def t127416 : CertTree := (.branch false t163971 [(3,t163972),(4,t163973),(8,t163974)])
theorem t127416_ok : checkTreeNode 11 72 11 [1,3,6,0,0,8,7,5,0,2] [] [] t127416 = true := by
  dsimp only [t127416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163971_ok,t163972_ok,t163973_ok,t163974_ok]
  decide +kernel
def t127415 : CertTree := (.branch false t163967 [(3,t163968),(5,t163969),(8,t163970)])
theorem t127415_ok : checkTreeNode 11 72 11 [1,3,6,0,8,0,7,5,0,2] [] [] t127415 = true := by
  dsimp only [t127415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163967_ok,t163968_ok,t163969_ok,t163970_ok]
  decide +kernel
def t127414 : CertTree := (.branch false t163963 [(4,t163964),(5,t163965),(8,t163966)])
theorem t127414_ok : checkTreeNode 11 72 11 [1,3,6,8,0,0,7,5,0,2] [] [] t127414 = true := by
  dsimp only [t127414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163963_ok,t163964_ok,t163965_ok,t163966_ok]
  decide +kernel
def t127413 : CertTree := (.branch false t163959 [(3,t163960),(4,t163961),(8,t163962)])
theorem t127413_ok : checkTreeNode 11 72 11 [1,3,6,0,0,7,8,5,0,2] [] [] t127413 = true := by
  dsimp only [t127413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163959_ok,t163960_ok,t163961_ok,t163962_ok]
  decide +kernel
def t127412 : CertTree := (.branch false t163955 [(3,t163956),(6,t163957),(8,t163958)])
theorem t127412_ok : checkTreeNode 11 72 11 [1,3,6,0,8,7,0,5,0,2] [] [] t127412 = true := by
  dsimp only [t127412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163955_ok,t163956_ok,t163957_ok,t163958_ok]
  decide +kernel
def t127411 : CertTree := (.branch false t163951 [(4,t163952),(6,t163953),(8,t163954)])
theorem t127411_ok : checkTreeNode 11 72 11 [1,3,6,8,0,7,0,5,0,2] [] [] t127411 = true := by
  dsimp only [t127411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163951_ok,t163952_ok,t163953_ok,t163954_ok]
  decide +kernel
def t127410 : CertTree := (.branch false t163947 [(3,t163948),(5,t163949),(8,t163950)])
theorem t127410_ok : checkTreeNode 11 72 11 [1,3,6,0,7,0,8,5,0,2] [] [] t127410 = true := by
  dsimp only [t127410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163947_ok,t163948_ok,t163949_ok,t163950_ok]
  decide +kernel
def t127409 : CertTree := (.branch false t163943 [(3,t163944),(6,t163945),(8,t163946)])
theorem t127409_ok : checkTreeNode 11 72 11 [1,3,6,0,7,8,0,5,0,2] [] [] t127409 = true := by
  dsimp only [t127409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163943_ok,t163944_ok,t163945_ok,t163946_ok]
  decide +kernel
def t127408 : CertTree := (.branch false t163939 [(4,t163940),(6,t163941),(8,t163942)])
theorem t127408_ok : checkTreeNode 11 72 11 [1,3,6,7,0,8,0,5,0,2] [] [] t127408 = true := by
  dsimp only [t127408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163939_ok,t163940_ok,t163941_ok,t163942_ok]
  decide +kernel
def t88186 : CertTree := (.branch false t127470 [(2,t127471),(4,t127472),(5,t127473)])
theorem t88186_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,5,7,2] [] [] t88186 = true := by
  dsimp only [t88186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127470_ok,t127471_ok,t127472_ok,t127473_ok]
  decide +kernel
def t88185 : CertTree := (.branch false t127466 [(2,t127467),(4,t127468),(6,t127469)])
theorem t88185_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,5,7,2] [] [] t88185 = true := by
  dsimp only [t88185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127466_ok,t127467_ok,t127468_ok,t127469_ok]
  decide +kernel
def t88184 : CertTree := (.advance 8 10 t127465)
theorem t88184_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,7,5,8,2] [] [] t88184 = true := by
  dsimp only [t88184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127465_ok]
  decide +kernel
def t88183 : CertTree := (.conflictDup 3 5 7 10)
theorem t88183_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,7,5,8,2] [] [] t88183 = true := by
  decide +kernel
def t88182 : CertTree := (.conflictDup 2 4 7 10)
theorem t88182_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,7,5,8,2] [] [] t88182 = true := by
  decide +kernel
def t88181 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t88181_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,7,5,8,2] [9] [] t88181 = true := by
  decide +kernel
def t88180 : CertTree := (.branch false t127462 [(2,t127463),(4,t127464)])
theorem t88180_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,7,5,9,2] [] [] t88180 = true := by
  dsimp only [t88180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127462_ok,t127463_ok,t127464_ok]
  decide +kernel
def t88179 : CertTree := (.conflictDup 3 5 5 7)
theorem t88179_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,7,5,0,2] [] [] t88179 = true := by
  decide +kernel
def t88178 : CertTree := (.conflictDup 1 3 6 8)
theorem t88178_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,7,5,0,2] [] [] t88178 = true := by
  decide +kernel
def t88177 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88177_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,7,5,0,2] [9] [] t88177 = true := by
  decide +kernel
def t88176 : CertTree := (.conflictDup 3 5 7 9)
theorem t88176_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,7,5,9,2] [] [] t88176 = true := by
  decide +kernel
def t88175 : CertTree := (.branch false t127459 [(2,t127460),(8,t127461)])
theorem t88175_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,7,5,0,2] [] [] t88175 = true := by
  dsimp only [t88175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127459_ok,t127460_ok,t127461_ok]
  decide +kernel
def t88174 : CertTree := (.conflictDup 1 3 6 8)
theorem t88174_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,7,5,0,2] [] [] t88174 = true := by
  decide +kernel
def t88173 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88173_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,7,5,0,2] [9] [] t88173 = true := by
  decide +kernel
def t88172 : CertTree := (.advance 8 10 t127458)
theorem t88172_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,9,5,8,2] [] [] t88172 = true := by
  dsimp only [t88172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127458_ok]
  decide +kernel
def t88171 : CertTree := (.conflictDup 3 5 7 10)
theorem t88171_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,0,5,8,2] [] [] t88171 = true := by
  decide +kernel
def t88170 : CertTree := (.conflictDup 2 4 7 10)
theorem t88170_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,0,5,8,2] [] [] t88170 = true := by
  decide +kernel
def t88169 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t88169_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,0,5,8,2] [9] [] t88169 = true := by
  decide +kernel
def t88168 : CertTree := (.branch false t127455 [(2,t127456),(4,t127457)])
theorem t88168_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,8,5,9,2] [] [] t88168 = true := by
  dsimp only [t88168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127455_ok,t127456_ok,t127457_ok]
  decide +kernel
def t88167 : CertTree := (.conflictDup 3 5 5 7)
theorem t88167_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,8,5,0,2] [] [] t88167 = true := by
  decide +kernel
def t88166 : CertTree := (.conflictDup 0 3 6 8)
theorem t88166_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,8,5,0,2] [] [] t88166 = true := by
  decide +kernel
def t88165 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88165_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,8,5,0,2] [9] [] t88165 = true := by
  decide +kernel
def t88164 : CertTree := (.conflictDup 3 5 7 9)
theorem t88164_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,0,5,9,2] [] [] t88164 = true := by
  decide +kernel
def t88163 : CertTree := (.conflictDup 3 5 6 8)
theorem t88163_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,9,5,0,2] [] [] t88163 = true := by
  decide +kernel
def t88162 : CertTree := (.conflictDup 2 4 4 6)
theorem t88162_ok : checkTreeNode 11 72 10 [1,3,9,6,8,7,0,5,0,2] [] [] t88162 = true := by
  decide +kernel
def t88161 : CertTree := (.branch false t127451 [(2,t127452),(6,t127453),(8,t127454)])
theorem t88161_ok : checkTreeNode 11 72 10 [1,3,0,6,8,7,0,5,0,2] [9] [] t88161 = true := by
  dsimp only [t88161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127451_ok,t127452_ok,t127453_ok,t127454_ok]
  decide +kernel
def t88160 : CertTree := (.conflictDup 1 3 8 10)
theorem t88160_ok : checkTreeNode 11 72 10 [1,3,8,6,0,7,0,5,9,2] [] [] t88160 = true := by
  decide +kernel
def t88159 : CertTree := (.conflictDup 2 4 6 8)
theorem t88159_ok : checkTreeNode 11 72 10 [1,3,8,6,0,7,9,5,0,2] [] [] t88159 = true := by
  decide +kernel
def t88158 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t88158_ok : checkTreeNode 11 72 10 [1,3,8,6,9,7,0,5,0,2] [] [] t88158 = true := by
  decide +kernel
def t88157 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88157_ok : checkTreeNode 11 72 10 [1,3,8,6,0,7,0,5,0,2] [9] [] t88157 = true := by
  decide +kernel
def t88156 : CertTree := (.branch false t127447 [(2,t127448),(4,t127449),(6,t127450)])
theorem t88156_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,0,5,9,2] [8] [] t88156 = true := by
  dsimp only [t88156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127447_ok,t127448_ok,t127449_ok,t127450_ok]
  decide +kernel
def t88155 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t88155_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,9,5,0,2] [8] [] t88155 = true := by
  decide +kernel
def t88154 : CertTree := (.branch false t127443 [(2,t127444),(6,t127445),(8,t127446)])
theorem t88154_ok : checkTreeNode 11 72 10 [1,3,0,6,9,7,0,5,0,2] [8] [] t88154 = true := by
  dsimp only [t88154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127443_ok,t127444_ok,t127445_ok,t127446_ok]
  decide +kernel
def t88153 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88153_ok : checkTreeNode 11 72 10 [1,3,9,6,0,7,0,5,0,2] [8] [] t88153 = true := by
  decide +kernel
def t88152 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t88152_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,0,5,0,2] [9,8] [] t88152 = true := by
  decide +kernel
def t88151 : CertTree := (.branch false t127440 [(2,t127441),(6,t127442)])
theorem t88151_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,0,5,9,2] [] [] t88151 = true := by
  dsimp only [t88151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127440_ok,t127441_ok,t127442_ok]
  decide +kernel
def t88150 : CertTree := (.branch false t127437 [(2,t127438),(8,t127439)])
theorem t88150_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,9,5,0,2] [] [] t88150 = true := by
  dsimp only [t88150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127437_ok,t127438_ok,t127439_ok]
  decide +kernel
def t88149 : CertTree := (.conflictDup 2 4 4 6)
theorem t88149_ok : checkTreeNode 11 72 10 [1,3,9,6,7,8,0,5,0,2] [] [] t88149 = true := by
  decide +kernel
def t88148 : CertTree := (.branch false t127433 [(2,t127434),(6,t127435),(8,t127436)])
theorem t88148_ok : checkTreeNode 11 72 10 [1,3,0,6,7,8,0,5,0,2] [9] [] t88148 = true := by
  dsimp only [t88148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127433_ok,t127434_ok,t127435_ok,t127436_ok]
  decide +kernel
def t88147 : CertTree := (.branch false t127429 [(2,t127430),(5,t127431),(6,t127432)])
theorem t88147_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,0,5,9,2] [8] [] t88147 = true := by
  dsimp only [t88147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127429_ok,t127430_ok,t127431_ok,t127432_ok]
  decide +kernel
def t88146 : CertTree := (.branch false t127425 [(2,t127426),(5,t127427),(8,t127428)])
theorem t88146_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,9,5,0,2] [8] [] t88146 = true := by
  dsimp only [t88146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127425_ok,t127426_ok,t127427_ok,t127428_ok]
  decide +kernel
def t88145 : CertTree := (.branch false t127421 [(2,t127422),(6,t127423),(8,t127424)])
theorem t88145_ok : checkTreeNode 11 72 10 [1,3,0,6,7,9,0,5,0,2] [8] [] t88145 = true := by
  dsimp only [t88145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127421_ok,t127422_ok,t127423_ok,t127424_ok]
  decide +kernel
def t88144 : CertTree := (.conflictDup 0 3 3 5)
theorem t88144_ok : checkTreeNode 11 72 10 [1,3,9,6,7,0,0,5,0,2] [8] [] t88144 = true := by
  decide +kernel
def t88143 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t88143_ok : checkTreeNode 11 72 10 [1,3,0,6,7,0,0,5,0,2] [9,8] [] t88143 = true := by
  decide +kernel
def t88142 : CertTree := (.conflictDup 0 3 8 10)
theorem t88142_ok : checkTreeNode 11 72 10 [1,3,7,6,0,8,0,5,9,2] [] [] t88142 = true := by
  decide +kernel
def t88141 : CertTree := (.conflictDup 0 4 5 7)
theorem t88141_ok : checkTreeNode 11 72 10 [1,3,7,6,0,8,9,5,0,2] [] [] t88141 = true := by
  decide +kernel
def t88140 : CertTree := (.conflictDup 0 4 4 6)
theorem t88140_ok : checkTreeNode 11 72 10 [1,3,7,6,9,8,0,5,0,2] [] [] t88140 = true := by
  decide +kernel
def t88139 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t88139_ok : checkTreeNode 11 72 10 [1,3,7,6,0,8,0,5,0,2] [9] [] t88139 = true := by
  decide +kernel
def t88138 : CertTree := (.conflictDup 3 5 7 9)
theorem t88138_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,5,9,2] [7] [] t88138 = true := by
  decide +kernel
def t88137 : CertTree := (.conflictDup 3 5 6 8)
theorem t88137_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,9,5,0,2] [7] [] t88137 = true := by
  decide +kernel
def t88136 : CertTree := (.branch false t127417 [(2,t127418),(6,t127419),(8,t127420)])
theorem t88136_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,0,5,0,2] [7] [] t88136 = true := by
  dsimp only [t88136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127417_ok,t127418_ok,t127419_ok,t127420_ok]
  decide +kernel
def t88135 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t88135_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,0,5,0,2] [7] [] t88135 = true := by
  decide +kernel
def t88134 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t88134_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,5,0,2] [9,7] [] t88134 = true := by
  decide +kernel
def t88133 : CertTree := (.advance 0 3 t127416)
theorem t88133_ok : checkTreeNode 11 72 10 [1,3,6,0,0,8,7,5,0,2] [] [] t88133 = true := by
  dsimp only [t88133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127416_ok]
  decide +kernel
def t88132 : CertTree := (.advance 0 3 t127415)
theorem t88132_ok : checkTreeNode 11 72 10 [1,3,6,0,8,0,7,5,0,2] [] [] t88132 = true := by
  dsimp only [t88132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127415_ok]
  decide +kernel
def t88131 : CertTree := (.advance 0 3 t127414)
theorem t88131_ok : checkTreeNode 11 72 10 [1,3,6,8,0,0,7,5,0,2] [] [] t88131 = true := by
  dsimp only [t88131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127414_ok]
  decide +kernel
def t88130 : CertTree := (.advance 0 3 t127413)
theorem t88130_ok : checkTreeNode 11 72 10 [1,3,6,0,0,7,8,5,0,2] [] [] t88130 = true := by
  dsimp only [t88130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127413_ok]
  decide +kernel
def t88129 : CertTree := (.advance 0 3 t127412)
theorem t88129_ok : checkTreeNode 11 72 10 [1,3,6,0,8,7,0,5,0,2] [] [] t88129 = true := by
  dsimp only [t88129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127412_ok]
  decide +kernel
def t88128 : CertTree := (.advance 0 3 t127411)
theorem t88128_ok : checkTreeNode 11 72 10 [1,3,6,8,0,7,0,5,0,2] [] [] t88128 = true := by
  dsimp only [t88128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127411_ok]
  decide +kernel
def t88127 : CertTree := (.advance 0 3 t127410)
theorem t88127_ok : checkTreeNode 11 72 10 [1,3,6,0,7,0,8,5,0,2] [] [] t88127 = true := by
  dsimp only [t88127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127410_ok]
  decide +kernel
def t88126 : CertTree := (.advance 0 3 t127409)
theorem t88126_ok : checkTreeNode 11 72 10 [1,3,6,0,7,8,0,5,0,2] [] [] t88126 = true := by
  dsimp only [t88126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127409_ok]
  decide +kernel
def t88125 : CertTree := (.advance 0 3 t127408)
theorem t88125_ok : checkTreeNode 11 72 10 [1,3,6,7,0,8,0,5,0,2] [] [] t88125 = true := by
  dsimp only [t88125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127408_ok]
  decide +kernel
def t52905 : CertTree := (.advance 8 10 t88186)
theorem t52905_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,5,7,2] [] [] t52905 = true := by
  dsimp only [t52905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88186_ok]
  decide +kernel
def t52904 : CertTree := (.advance 8 10 t88185)
theorem t52904_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,5,7,2] [] [] t52904 = true := by
  dsimp only [t52904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88185_ok]
  decide +kernel
def t52903 : CertTree := (.conflictDup 3 5 7 10)
theorem t52903_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,5,7,2] [] [] t52903 = true := by
  decide +kernel
def t52902 : CertTree := (.conflictDup 2 4 7 10)
theorem t52902_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,5,7,2] [] [] t52902 = true := by
  decide +kernel
def t52901 : CertTree := (.dual 11 [(1,p 0x2a89a31482c418820c2),(1,p 0x2269a294824318818c2),(3,p 0x79a294a)] [])
theorem t52901_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,5,7,2] [8] [] t52901 = true := by
  decide +kernel
def t52900 : CertTree := (.branch false t88181 [(2,t88182),(4,t88183),(5,t88184)])
theorem t52900_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,7,5,8,2] [] [] t52900 = true := by
  dsimp only [t52900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88181_ok,t88182_ok,t88183_ok,t88184_ok]
  decide +kernel
def t52899 : CertTree := (.branch false t88177 [(2,t88178),(4,t88179),(8,t88180)])
theorem t52899_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,7,5,0,2] [] [] t52899 = true := by
  dsimp only [t52899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88177_ok,t88178_ok,t88179_ok,t88180_ok]
  decide +kernel
def t52898 : CertTree := (.branch false t88173 [(2,t88174),(5,t88175),(8,t88176)])
theorem t52898_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,7,5,0,2] [] [] t52898 = true := by
  dsimp only [t52898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88173_ok,t88174_ok,t88175_ok,t88176_ok]
  decide +kernel
def t52897 : CertTree := (.conflictDup 0 3 6 8)
theorem t52897_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,7,5,0,2] [] [] t52897 = true := by
  decide +kernel
def t52896 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52896_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,7,5,0,2] [8] [] t52896 = true := by
  decide +kernel
def t52895 : CertTree := (.branch false t88169 [(2,t88170),(4,t88171),(6,t88172)])
theorem t52895_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,0,5,8,2] [] [] t52895 = true := by
  dsimp only [t52895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88169_ok,t88170_ok,t88171_ok,t88172_ok]
  decide +kernel
def t52894 : CertTree := (.branch false t88165 [(2,t88166),(4,t88167),(8,t88168)])
theorem t52894_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,8,5,0,2] [] [] t52894 = true := by
  dsimp only [t52894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88165_ok,t88166_ok,t88167_ok,t88168_ok]
  decide +kernel
def t52893 : CertTree := (.branch false t88161 [(2,t88162),(6,t88163),(8,t88164)])
theorem t52893_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,0,5,0,2] [] [] t52893 = true := by
  dsimp only [t52893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88161_ok,t88162_ok,t88163_ok,t88164_ok]
  decide +kernel
def t52892 : CertTree := (.branch false t88157 [(4,t88158),(6,t88159),(8,t88160)])
theorem t52892_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,0,5,0,2] [] [] t52892 = true := by
  dsimp only [t52892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88157_ok,t88158_ok,t88159_ok,t88160_ok]
  decide +kernel
def t52891 : CertTree := (.branch false t88152 [(2,t88153),(4,t88154),(6,t88155),(8,t88156)])
theorem t52891_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,0,5,0,2] [8] [] t52891 = true := by
  dsimp only [t52891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88152_ok,t88153_ok,t88154_ok,t88155_ok,t88156_ok]
  decide +kernel
def t52890 : CertTree := (.conflictDup 3 5 7 9)
theorem t52890_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,0,5,8,2] [] [] t52890 = true := by
  decide +kernel
def t52889 : CertTree := (.conflictDup 3 5 6 8)
theorem t52889_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,8,5,0,2] [] [] t52889 = true := by
  decide +kernel
def t52888 : CertTree := (.branch false t88148 [(2,t88149),(6,t88150),(8,t88151)])
theorem t52888_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,0,5,0,2] [] [] t52888 = true := by
  dsimp only [t52888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88148_ok,t88149_ok,t88150_ok,t88151_ok]
  decide +kernel
def t52887 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t52887_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,0,5,0,2] [] [] t52887 = true := by
  decide +kernel
def t52886 : CertTree := (.branch false t88143 [(2,t88144),(5,t88145),(6,t88146),(8,t88147)])
theorem t52886_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,0,5,0,2] [8] [] t52886 = true := by
  dsimp only [t52886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88143_ok,t88144_ok,t88145_ok,t88146_ok,t88147_ok]
  decide +kernel
def t52885 : CertTree := (.conflictDup 1 3 8 10)
theorem t52885_ok : checkTreeNode 11 72 9 [1,3,7,6,0,0,0,5,8,2] [] [] t52885 = true := by
  decide +kernel
def t52884 : CertTree := (.conflictDup 2 4 6 8)
theorem t52884_ok : checkTreeNode 11 72 9 [1,3,7,6,0,0,8,5,0,2] [] [] t52884 = true := by
  decide +kernel
def t52883 : CertTree := (.branch false t88139 [(4,t88140),(6,t88141),(8,t88142)])
theorem t52883_ok : checkTreeNode 11 72 9 [1,3,7,6,0,8,0,5,0,2] [] [] t52883 = true := by
  dsimp only [t52883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88139_ok,t88140_ok,t88141_ok,t88142_ok]
  decide +kernel
def t52882 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t52882_ok : checkTreeNode 11 72 9 [1,3,7,6,8,0,0,5,0,2] [] [] t52882 = true := by
  decide +kernel
def t52881 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t52881_ok : checkTreeNode 11 72 9 [1,3,7,6,0,0,0,5,0,2] [8] [] t52881 = true := by
  decide +kernel
def t52880 : CertTree := (.dual 11 [(1,p 0x2a89a31482c418820c2),(1,p 0x2269a294824318818c2),(3,p 0x79a294a)] [])
theorem t52880_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,5,8,2] [7] [] t52880 = true := by
  decide +kernel
def t52879 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52879_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,5,0,2] [7] [] t52879 = true := by
  decide +kernel
def t52878 : CertTree := (.dual 10002 [(833,p 0xa94941520e61e314824418820c2),(834,p 0xa94941320e61a314824418820c2),(833,p 0x94a4294a)] [])
theorem t52878_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,5,0,2] [7] [] t52878 = true := by
  decide +kernel
def t52877 : CertTree := (.branch false t88134 [(2,t88135),(5,t88136),(6,t88137),(8,t88138)])
theorem t52877_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,5,0,2] [7] [] t52877 = true := by
  dsimp only [t52877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88134_ok,t88135_ok,t88136_ok,t88137_ok,t88138_ok]
  decide +kernel
def t52876 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t52876_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,5,0,2] [7] [] t52876 = true := by
  decide +kernel
def t52875 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t52875_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,5,0,2] [8,7] [] t52875 = true := by
  decide +kernel
def t52874 : CertTree := (.conflictDup 0 3 8 10)
theorem t52874_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,7,5,8,2] [] [] t52874 = true := by
  decide +kernel
def t52873 : CertTree := (.advance 1 3 t88133)
theorem t52873_ok : checkTreeNode 11 72 9 [1,3,6,0,0,8,7,5,0,2] [] [] t52873 = true := by
  dsimp only [t52873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88133_ok]
  decide +kernel
def t52872 : CertTree := (.advance 1 3 t88132)
theorem t52872_ok : checkTreeNode 11 72 9 [1,3,6,0,8,0,7,5,0,2] [] [] t52872 = true := by
  dsimp only [t52872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88132_ok]
  decide +kernel
def t52871 : CertTree := (.advance 1 3 t88131)
theorem t52871_ok : checkTreeNode 11 72 9 [1,3,6,8,0,0,7,5,0,2] [] [] t52871 = true := by
  dsimp only [t52871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88131_ok]
  decide +kernel
def t52870 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t52870_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,7,5,0,2] [8] [] t52870 = true := by
  decide +kernel
def t52869 : CertTree := (.conflictDup 0 3 8 10)
theorem t52869_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,0,5,8,2] [] [] t52869 = true := by
  decide +kernel
def t52868 : CertTree := (.advance 1 3 t88130)
theorem t52868_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,8,5,0,2] [] [] t52868 = true := by
  dsimp only [t52868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88130_ok]
  decide +kernel
def t52867 : CertTree := (.advance 1 3 t88129)
theorem t52867_ok : checkTreeNode 11 72 9 [1,3,6,0,8,7,0,5,0,2] [] [] t52867 = true := by
  dsimp only [t52867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88129_ok]
  decide +kernel
def t52866 : CertTree := (.advance 1 3 t88128)
theorem t52866_ok : checkTreeNode 11 72 9 [1,3,6,8,0,7,0,5,0,2] [] [] t52866 = true := by
  dsimp only [t52866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88128_ok]
  decide +kernel
def t52865 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t52865_ok : checkTreeNode 11 72 9 [1,3,6,0,0,7,0,5,0,2] [8] [] t52865 = true := by
  decide +kernel
def t52864 : CertTree := (.conflictDup 0 3 8 10)
theorem t52864_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,0,5,8,2] [] [] t52864 = true := by
  decide +kernel
def t52863 : CertTree := (.advance 1 3 t88127)
theorem t52863_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,8,5,0,2] [] [] t52863 = true := by
  dsimp only [t52863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88127_ok]
  decide +kernel
def t52862 : CertTree := (.advance 1 3 t88126)
theorem t52862_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,0,5,0,2] [] [] t52862 = true := by
  dsimp only [t52862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88126_ok]
  decide +kernel
def t52861 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t52861_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,0,5,0,2] [] [] t52861 = true := by
  decide +kernel
def t52860 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t52860_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,0,5,0,2] [8] [] t52860 = true := by
  decide +kernel
def t52859 : CertTree := (.conflictDup 0 3 8 10)
theorem t52859_ok : checkTreeNode 11 72 9 [1,3,6,7,0,0,0,5,8,2] [] [] t52859 = true := by
  decide +kernel
def t52858 : CertTree := (.conflictDup 2 4 6 8)
theorem t52858_ok : checkTreeNode 11 72 9 [1,3,6,7,0,0,8,5,0,2] [] [] t52858 = true := by
  decide +kernel
def t52857 : CertTree := (.advance 1 3 t88125)
theorem t52857_ok : checkTreeNode 11 72 9 [1,3,6,7,0,8,0,5,0,2] [] [] t52857 = true := by
  dsimp only [t52857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88125_ok]
  decide +kernel
def t52856 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t52856_ok : checkTreeNode 11 72 9 [1,3,6,7,8,0,0,5,0,2] [] [] t52856 = true := by
  decide +kernel
def t52855 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t52855_ok : checkTreeNode 11 72 9 [1,3,6,7,0,0,0,5,0,2] [8] [] t52855 = true := by
  decide +kernel
def t27036 : CertTree := (.branch false t52901 [(2,t52902),(4,t52903),(5,t52904),(6,t52905)])
theorem t27036_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,5,7,2] [] [] t27036 = true := by
  dsimp only [t27036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52901_ok,t52902_ok,t52903_ok,t52904_ok,t52905_ok]
  decide +kernel
def t27035 : CertTree := (.branch false t52896 [(2,t52897),(4,t52898),(5,t52899),(8,t52900)])
theorem t27035_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,7,5,0,2] [] [] t27035 = true := by
  dsimp only [t27035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52896_ok,t52897_ok,t52898_ok,t52899_ok,t52900_ok]
  decide +kernel
def t27034 : CertTree := (.branch false t52891 [(2,t52892),(4,t52893),(6,t52894),(8,t52895)])
theorem t27034_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,0,5,0,2] [] [] t27034 = true := by
  dsimp only [t27034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52891_ok,t52892_ok,t52893_ok,t52894_ok,t52895_ok]
  decide +kernel
def t27033 : CertTree := (.branch false t52886 [(2,t52887),(5,t52888),(6,t52889),(8,t52890)])
theorem t27033_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,0,5,0,2] [] [] t27033 = true := by
  dsimp only [t27033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52886_ok,t52887_ok,t52888_ok,t52889_ok,t52890_ok]
  decide +kernel
def t27032 : CertTree := (.branch false t52881 [(4,t52882),(5,t52883),(6,t52884),(8,t52885)])
theorem t27032_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,0,5,0,2] [] [] t27032 = true := by
  dsimp only [t27032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52881_ok,t52882_ok,t52883_ok,t52884_ok,t52885_ok]
  decide +kernel
def t27031 : CertTree := (.branch false t52875 [(2,t52876),(4,t52877),(5,t52878),(6,t52879),(8,t52880)])
theorem t27031_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,5,0,2] [7] [] t27031 = true := by
  dsimp only [t27031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52875_ok,t52876_ok,t52877_ok,t52878_ok,t52879_ok,t52880_ok]
  decide +kernel
def t27030 : CertTree := (.conflictDup 1 3 8 10)
theorem t27030_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,0,5,7,2] [] [] t27030 = true := by
  decide +kernel
def t27029 : CertTree := (.branch false t52870 [(3,t52871),(4,t52872),(5,t52873),(8,t52874)])
theorem t27029_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,7,5,0,2] [] [] t27029 = true := by
  dsimp only [t27029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52870_ok,t52871_ok,t52872_ok,t52873_ok,t52874_ok]
  decide +kernel
def t27028 : CertTree := (.branch false t52865 [(3,t52866),(4,t52867),(6,t52868),(8,t52869)])
theorem t27028_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,0,5,0,2] [] [] t27028 = true := by
  dsimp only [t27028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52865_ok,t52866_ok,t52867_ok,t52868_ok,t52869_ok]
  decide +kernel
def t27027 : CertTree := (.branch false t52860 [(3,t52861),(5,t52862),(6,t52863),(8,t52864)])
theorem t27027_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,0,5,0,2] [] [] t27027 = true := by
  dsimp only [t27027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52860_ok,t52861_ok,t52862_ok,t52863_ok,t52864_ok]
  decide +kernel
def t27026 : CertTree := (.branch false t52855 [(4,t52856),(5,t52857),(6,t52858),(8,t52859)])
theorem t27026_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,0,5,0,2] [] [] t27026 = true := by
  dsimp only [t27026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52855_ok,t52856_ok,t52857_ok,t52858_ok,t52859_ok]
  decide +kernel
def t27025 : CertTree := (.dual 10002 [(395,p 0x1529282aaa268a41852082102),(789,p 0x1529282a89a58a41852082102),(132,p 0xa94941144d24420c2104),(263,p 0xa94941134d24420c2104),(132,p 0x1529282269a2108),(1842,p 0x1a294a),(131,p 0x318c)] [])
theorem t27025_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,0,5,0,2] [7] [] t27025 = true := by
  decide +kernel
def t11096 : CertTree := (.branch false t27031 [(2,t27032),(4,t27033),(5,t27034),(6,t27035),(8,t27036)])
theorem t11096_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,5,0,2] [] [] t11096 = true := by
  dsimp only [t11096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27031_ok,t27032_ok,t27033_ok,t27034_ok,t27035_ok,t27036_ok]
  decide +kernel
def t11095 : CertTree := (.branch false t27025 [(3,t27026),(4,t27027),(5,t27028),(6,t27029),(8,t27030)])
theorem t11095_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,5,0,2] [] [] t11095 = true := by
  dsimp only [t11095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27025_ok,t27026_ok,t27027_ok,t27028_ok,t27029_ok,t27030_ok]
  decide +kernel
end Pure11L72
