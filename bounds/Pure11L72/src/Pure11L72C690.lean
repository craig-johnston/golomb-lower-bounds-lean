import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226423 : CertTree := (.conflictDup 2 4 6 10)
theorem t226423_ok : checkTreeNode 11 72 16 [1,3,15,10,7,9,12,2,6,5] [] [] t226423 = true := by
  decide +kernel
def t226422 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226422_ok : checkTreeNode 11 72 16 [1,3,0,10,7,9,12,2,6,5] [15] [] t226422 = true := by
  decide +kernel
def t226421 : CertTree := (.conflictDup 0 5 5 10)
theorem t226421_ok : checkTreeNode 11 72 16 [1,3,15,9,7,10,12,2,6,5] [] [] t226421 = true := by
  decide +kernel
def t226420 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226420_ok : checkTreeNode 11 72 16 [1,3,0,9,7,10,12,2,6,5] [15] [] t226420 = true := by
  decide +kernel
def t226419 : CertTree := (.conflictDup 1 4 6 10)
theorem t226419_ok : checkTreeNode 11 72 16 [1,3,15,7,10,9,12,2,6,5] [] [] t226419 = true := by
  decide +kernel
def t226418 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226418_ok : checkTreeNode 11 72 16 [1,3,0,7,10,9,12,2,6,5] [15] [] t226418 = true := by
  decide +kernel
def t226417 : CertTree := (.conflictDup 1 4 6 10)
theorem t226417_ok : checkTreeNode 11 72 16 [1,3,15,7,9,10,12,2,6,5] [] [] t226417 = true := by
  decide +kernel
def t226416 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226416_ok : checkTreeNode 11 72 16 [1,3,0,7,9,10,12,2,6,5] [15] [] t226416 = true := by
  decide +kernel
def t221688 : CertTree := (.conflictDup 5 8 8 10)
theorem t221688_ok : checkTreeNode 11 72 15 [1,4,6,13,12,8,7,2,14,3] [] [] t221688 = true := by
  decide +kernel
def t221687 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t221687_ok : checkTreeNode 11 72 15 [1,4,6,13,12,8,7,2,0,3] [14] [] t221687 = true := by
  decide +kernel
def t221686 : CertTree := (.conflictDup 5 8 8 10)
theorem t221686_ok : checkTreeNode 11 72 15 [1,4,6,12,13,8,7,2,14,3] [] [] t221686 = true := by
  decide +kernel
def t221685 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t221685_ok : checkTreeNode 11 72 15 [1,4,6,12,13,8,7,2,0,3] [14] [] t221685 = true := by
  decide +kernel
def t221684 : CertTree := (.conflictDup 0 4 6 10)
theorem t221684_ok : checkTreeNode 11 72 15 [1,4,6,14,8,12,7,2,13,3] [] [] t221684 = true := by
  decide +kernel
def t221683 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221683_ok : checkTreeNode 11 72 15 [1,4,6,0,8,12,7,2,13,3] [14] [] t221683 = true := by
  decide +kernel
def t221603 : CertTree := (.conflictDup 0 3 6 8)
theorem t221603_ok : checkTreeNode 11 72 15 [1,3,12,9,10,7,14,2,6,5] [] [] t221603 = true := by
  decide +kernel
def t221602 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221602_ok : checkTreeNode 11 72 15 [1,3,12,9,10,7,0,2,6,5] [14] [] t221602 = true := by
  decide +kernel
def t221601 : CertTree := (.branch false t226422 [(2,t226423)])
theorem t221601_ok : checkTreeNode 11 72 15 [1,3,0,10,7,9,12,2,6,5] [] [] t221601 = true := by
  dsimp only [t221601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226422_ok,t226423_ok]
  decide +kernel
def t221600 : CertTree := (.branch false t226420 [(2,t226421)])
theorem t221600_ok : checkTreeNode 11 72 15 [1,3,0,9,7,10,12,2,6,5] [] [] t221600 = true := by
  dsimp only [t221600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226420_ok,t226421_ok]
  decide +kernel
def t221599 : CertTree := (.branch false t226418 [(2,t226419)])
theorem t221599_ok : checkTreeNode 11 72 15 [1,3,0,7,10,9,12,2,6,5] [] [] t221599 = true := by
  dsimp only [t221599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226418_ok,t226419_ok]
  decide +kernel
def t221598 : CertTree := (.branch false t226416 [(2,t226417)])
theorem t221598_ok : checkTreeNode 11 72 15 [1,3,0,7,9,10,12,2,6,5] [] [] t221598 = true := by
  dsimp only [t221598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226416_ok,t226417_ok]
  decide +kernel
def t210700 : CertTree := (.conflictDup 5 7 7 9)
theorem t210700_ok : checkTreeNode 11 72 14 [1,4,6,0,12,8,7,2,13,3] [] [] t210700 = true := by
  decide +kernel
def t210699 : CertTree := (.branch false t221687 [(8,t221688)])
theorem t210699_ok : checkTreeNode 11 72 14 [1,4,6,13,12,8,7,2,0,3] [] [] t210699 = true := by
  dsimp only [t210699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221687_ok,t221688_ok]
  decide +kernel
def t210698 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210698_ok : checkTreeNode 11 72 14 [1,4,6,0,12,8,7,2,0,3] [13] [] t210698 = true := by
  decide +kernel
def t210697 : CertTree := (.conflictDup 2 4 7 10)
theorem t210697_ok : checkTreeNode 11 72 14 [1,4,6,12,0,8,7,2,13,3] [] [] t210697 = true := by
  decide +kernel
def t210696 : CertTree := (.branch false t221685 [(8,t221686)])
theorem t210696_ok : checkTreeNode 11 72 14 [1,4,6,12,13,8,7,2,0,3] [] [] t210696 = true := by
  dsimp only [t210696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221685_ok,t221686_ok]
  decide +kernel
def t210695 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t210695_ok : checkTreeNode 11 72 14 [1,4,6,12,0,8,7,2,0,3] [13] [] t210695 = true := by
  decide +kernel
def t210694 : CertTree := (.branch false t221683 [(3,t221684)])
theorem t210694_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,7,2,13,3] [] [] t210694 = true := by
  dsimp only [t210694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221683_ok,t221684_ok]
  decide +kernel
def t210693 : CertTree := (.conflictDup 3 5 5 8)
theorem t210693_ok : checkTreeNode 11 72 14 [1,4,6,13,8,12,7,2,0,3] [] [] t210693 = true := by
  decide +kernel
def t210692 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210692_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,7,2,0,3] [13] [] t210692 = true := by
  decide +kernel
def t210691 : CertTree := (.conflictDup 2 4 7 10)
theorem t210691_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,7,2,13,3] [] [] t210691 = true := by
  decide +kernel
def t210690 : CertTree := (.conflictDup 1 4 5 8)
theorem t210690_ok : checkTreeNode 11 72 14 [1,4,6,12,8,13,7,2,0,3] [] [] t210690 = true := by
  decide +kernel
def t210689 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210689_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,7,2,0,3] [13] [] t210689 = true := by
  decide +kernel
def t210558 : CertTree := (.branch false t221602 [(6,t221603)])
theorem t210558_ok : checkTreeNode 11 72 14 [1,3,12,9,10,7,0,2,6,5] [] [] t210558 = true := by
  dsimp only [t210558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221602_ok,t221603_ok]
  decide +kernel
def t210557 : CertTree := (.advance 6 8 t221601)
theorem t210557_ok : checkTreeNode 11 72 14 [1,3,0,10,7,9,12,2,6,5] [] [] t210557 = true := by
  dsimp only [t210557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221601_ok]
  decide +kernel
def t210556 : CertTree := (.advance 6 8 t221600)
theorem t210556_ok : checkTreeNode 11 72 14 [1,3,0,9,7,10,12,2,6,5] [] [] t210556 = true := by
  dsimp only [t210556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221600_ok]
  decide +kernel
def t210555 : CertTree := (.advance 6 8 t221599)
theorem t210555_ok : checkTreeNode 11 72 14 [1,3,0,7,10,9,12,2,6,5] [] [] t210555 = true := by
  dsimp only [t210555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221599_ok]
  decide +kernel
def t210554 : CertTree := (.advance 6 8 t221598)
theorem t210554_ok : checkTreeNode 11 72 14 [1,3,0,7,9,10,12,2,6,5] [] [] t210554 = true := by
  dsimp only [t210554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221598_ok]
  decide +kernel
def t189386 : CertTree := (.conflictDup 5 7 8 10)
theorem t189386_ok : checkTreeNode 11 72 13 [1,4,6,0,0,8,7,2,12,3] [] [] t189386 = true := by
  decide +kernel
def t189385 : CertTree := (.branch false t210698 [(3,t210699),(8,t210700)])
theorem t189385_ok : checkTreeNode 11 72 13 [1,4,6,0,12,8,7,2,0,3] [] [] t189385 = true := by
  dsimp only [t189385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210698_ok,t210699_ok,t210700_ok]
  decide +kernel
def t189384 : CertTree := (.branch false t210695 [(4,t210696),(8,t210697)])
theorem t189384_ok : checkTreeNode 11 72 13 [1,4,6,12,0,8,7,2,0,3] [] [] t189384 = true := by
  dsimp only [t189384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210695_ok,t210696_ok,t210697_ok]
  decide +kernel
def t189383 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t189383_ok : checkTreeNode 11 72 13 [1,4,6,0,0,8,7,2,0,3] [12] [] t189383 = true := by
  decide +kernel
def t189382 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t189382_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,7,2,12,3] [] [] t189382 = true := by
  decide +kernel
def t189381 : CertTree := (.branch false t210692 [(3,t210693),(8,t210694)])
theorem t189381_ok : checkTreeNode 11 72 13 [1,4,6,0,8,12,7,2,0,3] [] [] t189381 = true := by
  dsimp only [t189381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210692_ok,t210693_ok,t210694_ok]
  decide +kernel
def t189380 : CertTree := (.branch false t210689 [(5,t210690),(8,t210691)])
theorem t189380_ok : checkTreeNode 11 72 13 [1,4,6,12,8,0,7,2,0,3] [] [] t189380 = true := by
  dsimp only [t189380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210689_ok,t210690_ok,t210691_ok]
  decide +kernel
def t189379 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t189379_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,7,2,0,3] [12] [] t189379 = true := by
  decide +kernel
def t189098 : CertTree := (.conflictDup 3 5 5 7)
theorem t189098_ok : checkTreeNode 11 72 13 [1,3,0,10,9,7,12,2,6,5] [] [] t189098 = true := by
  decide +kernel
def t189097 : CertTree := (.conflictDup 0 3 4 6)
theorem t189097_ok : checkTreeNode 11 72 13 [1,3,12,10,9,7,0,2,6,5] [] [] t189097 = true := by
  decide +kernel
def t189096 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189096_ok : checkTreeNode 11 72 13 [1,3,0,10,9,7,0,2,6,5] [12] [] t189096 = true := by
  decide +kernel
def t189095 : CertTree := (.conflictDup 3 5 5 7)
theorem t189095_ok : checkTreeNode 11 72 13 [1,3,0,9,10,7,12,2,6,5] [] [] t189095 = true := by
  decide +kernel
def t189094 : CertTree := (.advance 7 10 t210558)
theorem t189094_ok : checkTreeNode 11 72 13 [1,3,12,9,10,7,0,2,6,5] [] [] t189094 = true := by
  dsimp only [t189094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210558_ok]
  decide +kernel
def t189093 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189093_ok : checkTreeNode 11 72 13 [1,3,0,9,10,7,0,2,6,5] [12] [] t189093 = true := by
  decide +kernel
def t189092 : CertTree := (.advance 7 10 t210557)
theorem t189092_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,12,2,6,5] [] [] t189092 = true := by
  dsimp only [t189092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210557_ok]
  decide +kernel
def t189091 : CertTree := (.conflictDup 0 3 4 6)
theorem t189091_ok : checkTreeNode 11 72 13 [1,3,12,10,7,9,0,2,6,5] [] [] t189091 = true := by
  decide +kernel
def t189090 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189090_ok : checkTreeNode 11 72 13 [1,3,0,10,7,9,0,2,6,5] [12] [] t189090 = true := by
  decide +kernel
def t189089 : CertTree := (.advance 7 10 t210556)
theorem t189089_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,12,2,6,5] [] [] t189089 = true := by
  dsimp only [t189089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210556_ok]
  decide +kernel
def t189088 : CertTree := (.conflictDup 0 3 3 5)
theorem t189088_ok : checkTreeNode 11 72 13 [1,3,12,9,7,10,0,2,6,5] [] [] t189088 = true := by
  decide +kernel
def t189087 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189087_ok : checkTreeNode 11 72 13 [1,3,0,9,7,10,0,2,6,5] [12] [] t189087 = true := by
  decide +kernel
def t189086 : CertTree := (.advance 7 10 t210555)
theorem t189086_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,12,2,6,5] [] [] t189086 = true := by
  dsimp only [t189086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210555_ok]
  decide +kernel
def t189085 : CertTree := (.conflictDup 2 4 4 6)
theorem t189085_ok : checkTreeNode 11 72 13 [1,3,12,7,10,9,0,2,6,5] [] [] t189085 = true := by
  decide +kernel
def t189084 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189084_ok : checkTreeNode 11 72 13 [1,3,0,7,10,9,0,2,6,5] [12] [] t189084 = true := by
  decide +kernel
def t189083 : CertTree := (.advance 7 10 t210554)
theorem t189083_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,12,2,6,5] [] [] t189083 = true := by
  dsimp only [t189083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210554_ok]
  decide +kernel
def t189082 : CertTree := (.conflictDup 2 4 4 6)
theorem t189082_ok : checkTreeNode 11 72 13 [1,3,12,7,9,10,0,2,6,5] [] [] t189082 = true := by
  decide +kernel
def t189081 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189081_ok : checkTreeNode 11 72 13 [1,3,0,7,9,10,0,2,6,5] [12] [] t189081 = true := by
  decide +kernel
def t159203 : CertTree := (.branch false t189383 [(3,t189384),(4,t189385),(8,t189386)])
theorem t159203_ok : checkTreeNode 11 72 12 [1,4,6,0,0,8,7,2,0,3] [] [] t159203 = true := by
  dsimp only [t159203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189383_ok,t189384_ok,t189385_ok,t189386_ok]
  decide +kernel
def t159202 : CertTree := (.branch false t189379 [(3,t189380),(5,t189381),(8,t189382)])
theorem t159202_ok : checkTreeNode 11 72 12 [1,4,6,0,8,0,7,2,0,3] [] [] t159202 = true := by
  dsimp only [t159202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189379_ok,t189380_ok,t189381_ok,t189382_ok]
  decide +kernel
def t158882 : CertTree := (.branch false t189096 [(2,t189097),(6,t189098)])
theorem t158882_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,0,2,6,5] [] [] t158882 = true := by
  dsimp only [t158882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189096_ok,t189097_ok,t189098_ok]
  decide +kernel
def t158881 : CertTree := (.branch false t189093 [(2,t189094),(6,t189095)])
theorem t158881_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,0,2,6,5] [] [] t158881 = true := by
  dsimp only [t158881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189093_ok,t189094_ok,t189095_ok]
  decide +kernel
def t158880 : CertTree := (.branch false t189090 [(2,t189091),(6,t189092)])
theorem t158880_ok : checkTreeNode 11 72 12 [1,3,0,10,7,9,0,2,6,5] [] [] t158880 = true := by
  dsimp only [t158880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189090_ok,t189091_ok,t189092_ok]
  decide +kernel
def t158879 : CertTree := (.branch false t189087 [(2,t189088),(6,t189089)])
theorem t158879_ok : checkTreeNode 11 72 12 [1,3,0,9,7,10,0,2,6,5] [] [] t158879 = true := by
  dsimp only [t158879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189087_ok,t189088_ok,t189089_ok]
  decide +kernel
def t158878 : CertTree := (.branch false t189084 [(2,t189085),(6,t189086)])
theorem t158878_ok : checkTreeNode 11 72 12 [1,3,0,7,10,9,0,2,6,5] [] [] t158878 = true := by
  dsimp only [t158878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189084_ok,t189085_ok,t189086_ok]
  decide +kernel
def t158877 : CertTree := (.branch false t189081 [(2,t189082),(6,t189083)])
theorem t158877_ok : checkTreeNode 11 72 12 [1,3,0,7,9,10,0,2,6,5] [] [] t158877 = true := by
  dsimp only [t158877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189081_ok,t189082_ok,t189083_ok]
  decide +kernel
def t158876 : CertTree := (.conflictDup 4 6 8 10)
theorem t158876_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,6,2,11,5] [] [] t158876 = true := by
  decide +kernel
def t158875 : CertTree := (.conflictDup 0 3 5 8)
theorem t158875_ok : checkTreeNode 11 72 12 [1,3,11,10,9,7,6,2,0,5] [] [] t158875 = true := by
  decide +kernel
def t158874 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158874_ok : checkTreeNode 11 72 12 [1,3,0,10,9,7,6,2,0,5] [11] [] t158874 = true := by
  decide +kernel
def t158873 : CertTree := (.conflictDup 5 7 7 9)
theorem t158873_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,6,2,11,5] [] [] t158873 = true := by
  decide +kernel
def t158872 : CertTree := (.conflictDup 0 3 5 8)
theorem t158872_ok : checkTreeNode 11 72 12 [1,3,11,9,10,7,6,2,0,5] [] [] t158872 = true := by
  decide +kernel
def t158871 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158871_ok : checkTreeNode 11 72 12 [1,3,0,9,10,7,6,2,0,5] [11] [] t158871 = true := by
  decide +kernel
def t158870 : CertTree := (.conflictDup 4 6 8 10)
theorem t158870_ok : checkTreeNode 11 72 12 [1,3,10,0,7,9,6,2,11,5] [] [] t158870 = true := by
  decide +kernel
def t158869 : CertTree := (.conflictDup 1 4 4 8)
theorem t158869_ok : checkTreeNode 11 72 12 [1,3,10,11,7,9,6,2,0,5] [] [] t158869 = true := by
  decide +kernel
def t158868 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t158868_ok : checkTreeNode 11 72 12 [1,3,10,0,7,9,6,2,0,5] [11] [] t158868 = true := by
  decide +kernel
def t158867 : CertTree := (.conflictDup 5 7 7 10)
theorem t158867_ok : checkTreeNode 11 72 12 [1,3,0,9,7,11,6,2,10,5] [] [] t158867 = true := by
  decide +kernel
def t158866 : CertTree := (.conflictDup 0 3 8 10)
theorem t158866_ok : checkTreeNode 11 72 12 [1,3,11,9,7,0,6,2,10,5] [] [] t158866 = true := by
  decide +kernel
def t158865 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158865_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,6,2,10,5] [11] [] t158865 = true := by
  decide +kernel
def t158864 : CertTree := (.conflictDup 3 5 8 10)
theorem t158864_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,6,2,11,5] [] [] t158864 = true := by
  decide +kernel
def t158863 : CertTree := (.conflictDup 2 4 5 8)
theorem t158863_ok : checkTreeNode 11 72 12 [1,3,10,9,7,11,6,2,0,5] [] [] t158863 = true := by
  decide +kernel
def t158862 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158862_ok : checkTreeNode 11 72 12 [1,3,10,9,7,0,6,2,0,5] [11] [] t158862 = true := by
  decide +kernel
def t158861 : CertTree := (.conflictDup 5 7 8 10)
theorem t158861_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,6,2,11,5] [] [] t158861 = true := by
  decide +kernel
def t158860 : CertTree := (.conflictDup 3 5 5 8)
theorem t158860_ok : checkTreeNode 11 72 12 [1,3,9,11,7,10,6,2,0,5] [] [] t158860 = true := by
  decide +kernel
def t158859 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t158859_ok : checkTreeNode 11 72 12 [1,3,9,0,7,10,6,2,0,5] [11] [] t158859 = true := by
  decide +kernel
def t158858 : CertTree := (.conflictDup 0 3 7 9)
theorem t158858_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,6,2,11,5] [] [] t158858 = true := by
  decide +kernel
def t158857 : CertTree := (.conflictDup 2 4 5 8)
theorem t158857_ok : checkTreeNode 11 72 12 [1,3,9,10,7,11,6,2,0,5] [] [] t158857 = true := by
  decide +kernel
def t158856 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158856_ok : checkTreeNode 11 72 12 [1,3,9,10,7,0,6,2,0,5] [11] [] t158856 = true := by
  decide +kernel
def t158855 : CertTree := (.conflictDup 5 7 7 10)
theorem t158855_ok : checkTreeNode 11 72 12 [1,3,0,7,9,11,6,2,10,5] [] [] t158855 = true := by
  decide +kernel
def t158854 : CertTree := (.conflictDup 0 3 8 10)
theorem t158854_ok : checkTreeNode 11 72 12 [1,3,11,7,9,0,6,2,10,5] [] [] t158854 = true := by
  decide +kernel
def t158853 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158853_ok : checkTreeNode 11 72 12 [1,3,0,7,9,0,6,2,10,5] [11] [] t158853 = true := by
  decide +kernel
def t158852 : CertTree := (.conflictDup 3 5 8 10)
theorem t158852_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,6,2,11,5] [] [] t158852 = true := by
  decide +kernel
def t158851 : CertTree := (.conflictDup 2 4 5 7)
theorem t158851_ok : checkTreeNode 11 72 12 [1,3,10,7,9,11,6,2,0,5] [] [] t158851 = true := by
  decide +kernel
def t158850 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158850_ok : checkTreeNode 11 72 12 [1,3,10,7,9,0,6,2,0,5] [11] [] t158850 = true := by
  decide +kernel
def t158849 : CertTree := (.conflictDup 2 4 8 10)
theorem t158849_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,6,2,11,5] [] [] t158849 = true := by
  decide +kernel
def t158848 : CertTree := (.conflictDup 1 4 5 8)
theorem t158848_ok : checkTreeNode 11 72 12 [1,3,9,7,10,11,6,2,0,5] [] [] t158848 = true := by
  decide +kernel
def t158847 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158847_ok : checkTreeNode 11 72 12 [1,3,9,7,10,0,6,2,0,5] [11] [] t158847 = true := by
  decide +kernel
def t122749 : CertTree := (.advance 0 3 t159203)
theorem t122749_ok : checkTreeNode 11 72 11 [1,4,6,0,0,8,7,2,0,3] [] [] t122749 = true := by
  dsimp only [t122749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159203_ok]
  decide +kernel
def t122748 : CertTree := (.advance 0 3 t159202)
theorem t122748_ok : checkTreeNode 11 72 11 [1,4,6,0,8,0,7,2,0,3] [] [] t122748 = true := by
  dsimp only [t122748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159202_ok]
  decide +kernel
def t122150 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t122150_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,10,2,6,5] [] [] t122150 = true := by
  decide +kernel
def t122149 : CertTree := (.advance 8 10 t158882)
theorem t122149_ok : checkTreeNode 11 72 11 [1,3,0,10,9,7,0,2,6,5] [] [] t122149 = true := by
  dsimp only [t122149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158882_ok]
  decide +kernel
def t122148 : CertTree := (.conflictDup 1 3 7 10)
theorem t122148_ok : checkTreeNode 11 72 11 [1,3,10,0,9,7,0,2,6,5] [] [] t122148 = true := by
  decide +kernel
def t122147 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t122147_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,0,2,6,5] [10] [] t122147 = true := by
  decide +kernel
def t122146 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t122146_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,10,2,6,5] [] [] t122146 = true := by
  decide +kernel
def t122145 : CertTree := (.advance 8 10 t158881)
theorem t122145_ok : checkTreeNode 11 72 11 [1,3,0,9,10,7,0,2,6,5] [] [] t122145 = true := by
  dsimp only [t122145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158881_ok]
  decide +kernel
def t122144 : CertTree := (.conflictDup 1 3 7 10)
theorem t122144_ok : checkTreeNode 11 72 11 [1,3,10,9,0,7,0,2,6,5] [] [] t122144 = true := by
  decide +kernel
def t122143 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t122143_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,0,2,6,5] [10] [] t122143 = true := by
  decide +kernel
def t122142 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t122142_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,10,2,6,5] [] [] t122142 = true := by
  decide +kernel
def t122141 : CertTree := (.advance 8 10 t158880)
theorem t122141_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,0,2,6,5] [] [] t122141 = true := by
  dsimp only [t122141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158880_ok]
  decide +kernel
def t122140 : CertTree := (.conflictDup 1 3 7 10)
theorem t122140_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,0,2,6,5] [] [] t122140 = true := by
  decide +kernel
def t122139 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t122139_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,0,2,6,5] [10] [] t122139 = true := by
  decide +kernel
def t122138 : CertTree := (.dual 10000 [(3333,p 0x318c1c318818c2),(6667,p 0x318c)] [])
theorem t122138_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,10,2,6,5] [] [] t122138 = true := by
  decide +kernel
def t122137 : CertTree := (.advance 8 10 t158879)
theorem t122137_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,0,2,6,5] [] [] t122137 = true := by
  dsimp only [t122137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158879_ok]
  decide +kernel
def t122136 : CertTree := (.conflictDup 1 3 7 10)
theorem t122136_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,0,2,6,5] [] [] t122136 = true := by
  decide +kernel
def t122135 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t122135_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,0,2,6,5] [10] [] t122135 = true := by
  decide +kernel
def t122134 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t122134_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,10,2,6,5] [] [] t122134 = true := by
  decide +kernel
def t122133 : CertTree := (.advance 8 10 t158878)
theorem t122133_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,0,2,6,5] [] [] t122133 = true := by
  dsimp only [t122133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158878_ok]
  decide +kernel
def t122132 : CertTree := (.conflictDup 1 3 7 10)
theorem t122132_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,0,2,6,5] [] [] t122132 = true := by
  decide +kernel
def t122131 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t122131_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,0,2,6,5] [10] [] t122131 = true := by
  decide +kernel
def t122130 : CertTree := (.dual 4 [(1,p 0x318c24318818c2),(3,p 0x318c)] [])
theorem t122130_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,10,2,6,5] [] [] t122130 = true := by
  decide +kernel
def t122129 : CertTree := (.advance 8 10 t158877)
theorem t122129_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,0,2,6,5] [] [] t122129 = true := by
  dsimp only [t122129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158877_ok]
  decide +kernel
def t122128 : CertTree := (.conflictDup 1 3 7 10)
theorem t122128_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,0,2,6,5] [] [] t122128 = true := by
  decide +kernel
def t122127 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t122127_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,0,2,6,5] [10] [] t122127 = true := by
  decide +kernel
def t122126 : CertTree := (.conflictDup 5 8 8 10)
theorem t122126_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,6,2,10,5] [] [] t122126 = true := by
  decide +kernel
def t122125 : CertTree := (.branch false t158874 [(2,t158875),(8,t158876)])
theorem t122125_ok : checkTreeNode 11 72 11 [1,3,0,10,9,7,6,2,0,5] [] [] t122125 = true := by
  dsimp only [t122125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158874_ok,t158875_ok,t158876_ok]
  decide +kernel
def t122124 : CertTree := (.conflictDup 1 3 5 7)
theorem t122124_ok : checkTreeNode 11 72 11 [1,3,10,0,9,7,6,2,0,5] [] [] t122124 = true := by
  decide +kernel
def t122123 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122123_ok : checkTreeNode 11 72 11 [1,3,0,0,9,7,6,2,0,5] [10] [] t122123 = true := by
  decide +kernel
def t122122 : CertTree := (.conflictDup 5 8 8 10)
theorem t122122_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,6,2,10,5] [] [] t122122 = true := by
  decide +kernel
def t122121 : CertTree := (.branch false t158871 [(2,t158872),(8,t158873)])
theorem t122121_ok : checkTreeNode 11 72 11 [1,3,0,9,10,7,6,2,0,5] [] [] t122121 = true := by
  dsimp only [t122121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158871_ok,t158872_ok,t158873_ok]
  decide +kernel
def t122120 : CertTree := (.conflictDup 1 3 5 7)
theorem t122120_ok : checkTreeNode 11 72 11 [1,3,10,9,0,7,6,2,0,5] [] [] t122120 = true := by
  decide +kernel
def t122119 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122119_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,6,2,0,5] [10] [] t122119 = true := by
  decide +kernel
def t122118 : CertTree := (.conflictDup 5 7 7 10)
theorem t122118_ok : checkTreeNode 11 72 11 [1,3,0,0,7,10,6,2,9,5] [] [] t122118 = true := by
  decide +kernel
def t122117 : CertTree := (.conflictDup 3 5 6 9)
theorem t122117_ok : checkTreeNode 11 72 11 [1,3,0,10,7,0,6,2,9,5] [] [] t122117 = true := by
  decide +kernel
def t122116 : CertTree := (.conflictDup 0 3 8 10)
theorem t122116_ok : checkTreeNode 11 72 11 [1,3,10,0,7,0,6,2,9,5] [] [] t122116 = true := by
  decide +kernel
def t122115 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122115_ok : checkTreeNode 11 72 11 [1,3,0,0,7,0,6,2,9,5] [10] [] t122115 = true := by
  decide +kernel
def t122114 : CertTree := (.conflictDup 5 7 8 10)
theorem t122114_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,6,2,10,5] [] [] t122114 = true := by
  decide +kernel
def t122113 : CertTree := (.conflictDup 3 5 5 8)
theorem t122113_ok : checkTreeNode 11 72 11 [1,3,0,10,7,9,6,2,0,5] [] [] t122113 = true := by
  decide +kernel
def t122112 : CertTree := (.branch false t158868 [(3,t158869),(8,t158870)])
theorem t122112_ok : checkTreeNode 11 72 11 [1,3,10,0,7,9,6,2,0,5] [] [] t122112 = true := by
  dsimp only [t122112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158868_ok,t158869_ok,t158870_ok]
  decide +kernel
def t122111 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122111_ok : checkTreeNode 11 72 11 [1,3,0,0,7,9,6,2,0,5] [10] [] t122111 = true := by
  decide +kernel
def t122110 : CertTree := (.branch false t158865 [(2,t158866),(5,t158867)])
theorem t122110_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,6,2,10,5] [] [] t122110 = true := by
  dsimp only [t122110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158865_ok,t158866_ok,t158867_ok]
  decide +kernel
def t122109 : CertTree := (.conflictDup 3 5 5 7)
theorem t122109_ok : checkTreeNode 11 72 11 [1,3,0,9,7,10,6,2,0,5] [] [] t122109 = true := by
  decide +kernel
def t122108 : CertTree := (.branch false t158862 [(5,t158863),(8,t158864)])
theorem t122108_ok : checkTreeNode 11 72 11 [1,3,10,9,7,0,6,2,0,5] [] [] t122108 = true := by
  dsimp only [t122108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158862_ok,t158863_ok,t158864_ok]
  decide +kernel
def t122107 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122107_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,6,2,0,5] [10] [] t122107 = true := by
  decide +kernel
def t122106 : CertTree := (.conflictDup 1 3 7 9)
theorem t122106_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,6,2,10,5] [] [] t122106 = true := by
  decide +kernel
def t122105 : CertTree := (.branch false t158859 [(3,t158860),(8,t158861)])
theorem t122105_ok : checkTreeNode 11 72 11 [1,3,9,0,7,10,6,2,0,5] [] [] t122105 = true := by
  dsimp only [t122105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158859_ok,t158860_ok,t158861_ok]
  decide +kernel
def t122104 : CertTree := (.branch false t158856 [(5,t158857),(8,t158858)])
theorem t122104_ok : checkTreeNode 11 72 11 [1,3,9,10,7,0,6,2,0,5] [] [] t122104 = true := by
  dsimp only [t122104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158856_ok,t158857_ok,t158858_ok]
  decide +kernel
def t122103 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122103_ok : checkTreeNode 11 72 11 [1,3,9,0,7,0,6,2,0,5] [10] [] t122103 = true := by
  decide +kernel
def t122102 : CertTree := (.conflictDup 5 7 7 10)
theorem t122102_ok : checkTreeNode 11 72 11 [1,3,0,7,0,10,6,2,9,5] [] [] t122102 = true := by
  decide +kernel
def t122101 : CertTree := (.conflictDup 3 5 6 9)
theorem t122101_ok : checkTreeNode 11 72 11 [1,3,0,7,10,0,6,2,9,5] [] [] t122101 = true := by
  decide +kernel
def t122100 : CertTree := (.conflictDup 0 3 8 10)
theorem t122100_ok : checkTreeNode 11 72 11 [1,3,10,7,0,0,6,2,9,5] [] [] t122100 = true := by
  decide +kernel
def t122099 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122099_ok : checkTreeNode 11 72 11 [1,3,0,7,0,0,6,2,9,5] [10] [] t122099 = true := by
  decide +kernel
def t122098 : CertTree := (.conflictDup 5 7 8 10)
theorem t122098_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,6,2,10,5] [] [] t122098 = true := by
  decide +kernel
def t122097 : CertTree := (.conflictDup 3 5 5 8)
theorem t122097_ok : checkTreeNode 11 72 11 [1,3,0,7,10,9,6,2,0,5] [] [] t122097 = true := by
  decide +kernel
def t122096 : CertTree := (.conflictDup 2 4 5 8)
theorem t122096_ok : checkTreeNode 11 72 11 [1,3,10,7,0,9,6,2,0,5] [] [] t122096 = true := by
  decide +kernel
def t122095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122095_ok : checkTreeNode 11 72 11 [1,3,0,7,0,9,6,2,0,5] [10] [] t122095 = true := by
  decide +kernel
def t122094 : CertTree := (.branch false t158853 [(2,t158854),(5,t158855)])
theorem t122094_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,6,2,10,5] [] [] t122094 = true := by
  dsimp only [t122094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158853_ok,t158854_ok,t158855_ok]
  decide +kernel
def t122093 : CertTree := (.conflictDup 3 5 5 7)
theorem t122093_ok : checkTreeNode 11 72 11 [1,3,0,7,9,10,6,2,0,5] [] [] t122093 = true := by
  decide +kernel
def t122092 : CertTree := (.branch false t158850 [(5,t158851),(8,t158852)])
theorem t122092_ok : checkTreeNode 11 72 11 [1,3,10,7,9,0,6,2,0,5] [] [] t122092 = true := by
  dsimp only [t122092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158850_ok,t158851_ok,t158852_ok]
  decide +kernel
def t122091 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122091_ok : checkTreeNode 11 72 11 [1,3,0,7,9,0,6,2,0,5] [10] [] t122091 = true := by
  decide +kernel
def t122090 : CertTree := (.conflictDup 1 3 7 9)
theorem t122090_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,6,2,10,5] [] [] t122090 = true := by
  decide +kernel
def t122089 : CertTree := (.conflictDup 2 4 5 7)
theorem t122089_ok : checkTreeNode 11 72 11 [1,3,9,7,0,10,6,2,0,5] [] [] t122089 = true := by
  decide +kernel
def t122088 : CertTree := (.branch false t158847 [(5,t158848),(8,t158849)])
theorem t122088_ok : checkTreeNode 11 72 11 [1,3,9,7,10,0,6,2,0,5] [] [] t122088 = true := by
  dsimp only [t122088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158847_ok,t158848_ok,t158849_ok]
  decide +kernel
def t122087 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122087_ok : checkTreeNode 11 72 11 [1,3,9,7,0,0,6,2,0,5] [10] [] t122087 = true := by
  decide +kernel
def t84059 : CertTree := (.advance 1 3 t122749)
theorem t84059_ok : checkTreeNode 11 72 10 [1,4,6,0,0,8,7,2,0,3] [] [] t84059 = true := by
  dsimp only [t84059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122749_ok]
  decide +kernel
def t84058 : CertTree := (.advance 1 3 t122748)
theorem t84058_ok : checkTreeNode 11 72 10 [1,4,6,0,8,0,7,2,0,3] [] [] t84058 = true := by
  dsimp only [t84058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122748_ok]
  decide +kernel
def t84057 : CertTree := (.conflictDup 0 3 7 9)
theorem t84057_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,0,2,9,3] [] [] t84057 = true := by
  decide +kernel
def t84056 : CertTree := (.conflictDup 0 3 6 8)
theorem t84056_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,9,2,0,3] [] [] t84056 = true := by
  decide +kernel
def t84055 : CertTree := (.conflictDup 2 4 4 6)
theorem t84055_ok : checkTreeNode 11 72 10 [1,4,6,9,8,7,0,2,0,3] [] [] t84055 = true := by
  decide +kernel
def t84054 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t84054_ok : checkTreeNode 11 72 10 [1,4,6,0,8,7,0,2,0,3] [9] [] t84054 = true := by
  decide +kernel
def t84053 : CertTree := (.conflictDup 2 4 7 10)
theorem t84053_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,0,2,9,3] [] [] t84053 = true := by
  decide +kernel
def t84052 : CertTree := (.conflictDup 0 3 6 8)
theorem t84052_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,9,2,0,3] [] [] t84052 = true := by
  decide +kernel
def t84051 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84051_ok : checkTreeNode 11 72 10 [1,4,6,8,9,7,0,2,0,3] [] [] t84051 = true := by
  decide +kernel
def t84050 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t84050_ok : checkTreeNode 11 72 10 [1,4,6,8,0,7,0,2,0,3] [9] [] t84050 = true := by
  decide +kernel
def t84049 : CertTree := (.conflictDup 0 3 7 9)
theorem t84049_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,0,2,9,3] [] [] t84049 = true := by
  decide +kernel
def t84048 : CertTree := (.conflictDup 0 3 6 8)
theorem t84048_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,9,2,0,3] [] [] t84048 = true := by
  decide +kernel
def t84047 : CertTree := (.conflictDup 2 4 4 6)
theorem t84047_ok : checkTreeNode 11 72 10 [1,4,6,9,7,8,0,2,0,3] [] [] t84047 = true := by
  decide +kernel
def t84046 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t84046_ok : checkTreeNode 11 72 10 [1,4,6,0,7,8,0,2,0,3] [9] [] t84046 = true := by
  decide +kernel
def t83467 : CertTree := (.conflictDup 6 8 8 10)
theorem t83467_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,9,2,6,5] [] [] t83467 = true := by
  decide +kernel
def t83466 : CertTree := (.branch false t122147 [(2,t122148),(3,t122149),(6,t122150)])
theorem t83466_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,0,2,6,5] [] [] t83466 = true := by
  dsimp only [t83466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122147_ok,t122148_ok,t122149_ok,t122150_ok]
  decide +kernel
def t83465 : CertTree := (.branch false t122143 [(2,t122144),(4,t122145),(6,t122146)])
theorem t83465_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,0,2,6,5] [] [] t83465 = true := by
  dsimp only [t83465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122143_ok,t122144_ok,t122145_ok,t122146_ok]
  decide +kernel
def t83464 : CertTree := (.conflictDup 0 3 7 10)
theorem t83464_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,0,2,6,5] [] [] t83464 = true := by
  decide +kernel
def t83463 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83463_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,0,2,6,5] [9] [] t83463 = true := by
  decide +kernel
def t83462 : CertTree := (.conflictDup 6 8 8 10)
theorem t83462_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,9,2,6,5] [] [] t83462 = true := by
  decide +kernel
def t83461 : CertTree := (.branch false t122139 [(2,t122140),(3,t122141),(6,t122142)])
theorem t83461_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,0,2,6,5] [] [] t83461 = true := by
  dsimp only [t83461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122139_ok,t122140_ok,t122141_ok,t122142_ok]
  decide +kernel
def t83460 : CertTree := (.branch false t122135 [(2,t122136),(5,t122137),(6,t122138)])
theorem t83460_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,0,2,6,5] [] [] t83460 = true := by
  dsimp only [t83460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122135_ok,t122136_ok,t122137_ok,t122138_ok]
  decide +kernel
def t83459 : CertTree := (.conflictDup 0 3 7 10)
theorem t83459_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,0,2,6,5] [] [] t83459 = true := by
  decide +kernel
def t83458 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83458_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,0,2,6,5] [9] [] t83458 = true := by
  decide +kernel
def t83457 : CertTree := (.conflictDup 6 8 8 10)
theorem t83457_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,9,2,6,5] [] [] t83457 = true := by
  decide +kernel
def t83456 : CertTree := (.branch false t122131 [(2,t122132),(4,t122133),(6,t122134)])
theorem t83456_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,0,2,6,5] [] [] t83456 = true := by
  dsimp only [t83456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122131_ok,t122132_ok,t122133_ok,t122134_ok]
  decide +kernel
def t83455 : CertTree := (.branch false t122127 [(2,t122128),(5,t122129),(6,t122130)])
theorem t83455_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,0,2,6,5] [] [] t83455 = true := by
  dsimp only [t83455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122127_ok,t122128_ok,t122129_ok,t122130_ok]
  decide +kernel
def t83454 : CertTree := (.conflictDup 0 3 7 10)
theorem t83454_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,0,2,6,5] [] [] t83454 = true := by
  decide +kernel
def t83453 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83453_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,0,2,6,5] [9] [] t83453 = true := by
  decide +kernel
def t83452 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t83452_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,6,2,9,5] [] [] t83452 = true := by
  decide +kernel
def t83451 : CertTree := (.branch false t122123 [(2,t122124),(3,t122125),(8,t122126)])
theorem t83451_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,6,2,0,5] [] [] t83451 = true := by
  dsimp only [t83451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122123_ok,t122124_ok,t122125_ok,t122126_ok]
  decide +kernel
def t83450 : CertTree := (.branch false t122119 [(2,t122120),(4,t122121),(8,t122122)])
theorem t83450_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,6,2,0,5] [] [] t83450 = true := by
  dsimp only [t83450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122119_ok,t122120_ok,t122121_ok,t122122_ok]
  decide +kernel
def t83449 : CertTree := (.conflictDup 0 3 5 7)
theorem t83449_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,6,2,0,5] [] [] t83449 = true := by
  decide +kernel
def t83448 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t83448_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,6,2,0,5] [9] [] t83448 = true := by
  decide +kernel
def t83447 : CertTree := (.branch false t122115 [(2,t122116),(3,t122117),(5,t122118)])
theorem t83447_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,6,2,9,5] [] [] t83447 = true := by
  dsimp only [t83447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122115_ok,t122116_ok,t122117_ok,t122118_ok]
  decide +kernel
def t83446 : CertTree := (.branch false t122111 [(2,t122112),(3,t122113),(8,t122114)])
theorem t83446_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,6,2,0,5] [] [] t83446 = true := by
  dsimp only [t83446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122111_ok,t122112_ok,t122113_ok,t122114_ok]
  decide +kernel
def t83445 : CertTree := (.branch false t122107 [(2,t122108),(5,t122109),(8,t122110)])
theorem t83445_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,6,2,0,5] [] [] t83445 = true := by
  dsimp only [t83445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122107_ok,t122108_ok,t122109_ok,t122110_ok]
  decide +kernel
def t83444 : CertTree := (.branch false t122103 [(3,t122104),(5,t122105),(8,t122106)])
theorem t83444_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,6,2,0,5] [] [] t83444 = true := by
  dsimp only [t83444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122103_ok,t122104_ok,t122105_ok,t122106_ok]
  decide +kernel
def t83443 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83443_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,6,2,0,5] [9] [] t83443 = true := by
  decide +kernel
def t83442 : CertTree := (.branch false t122099 [(2,t122100),(4,t122101),(5,t122102)])
theorem t83442_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,6,2,9,5] [] [] t83442 = true := by
  dsimp only [t83442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122099_ok,t122100_ok,t122101_ok,t122102_ok]
  decide +kernel
def t83441 : CertTree := (.branch false t122095 [(2,t122096),(4,t122097),(8,t122098)])
theorem t83441_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,6,2,0,5] [] [] t83441 = true := by
  dsimp only [t83441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122095_ok,t122096_ok,t122097_ok,t122098_ok]
  decide +kernel
def t83440 : CertTree := (.branch false t122091 [(2,t122092),(5,t122093),(8,t122094)])
theorem t83440_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,6,2,0,5] [] [] t83440 = true := by
  dsimp only [t83440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122091_ok,t122092_ok,t122093_ok,t122094_ok]
  decide +kernel
def t83439 : CertTree := (.branch false t122087 [(4,t122088),(5,t122089),(8,t122090)])
theorem t83439_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,6,2,0,5] [] [] t83439 = true := by
  dsimp only [t83439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122087_ok,t122088_ok,t122089_ok,t122090_ok]
  decide +kernel
def t83438 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83438_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,6,2,0,5] [9] [] t83438 = true := by
  decide +kernel
def t50046 : CertTree := (.conflictDup 0 3 8 10)
theorem t50046_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,7,2,8,3] [] [] t50046 = true := by
  decide +kernel
def t50045 : CertTree := (.advance 6 8 t84059)
theorem t50045_ok : checkTreeNode 11 72 9 [1,4,6,0,0,8,7,2,0,3] [] [] t50045 = true := by
  dsimp only [t50045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84059_ok]
  decide +kernel
def t50044 : CertTree := (.advance 6 8 t84058)
theorem t50044_ok : checkTreeNode 11 72 9 [1,4,6,0,8,0,7,2,0,3] [] [] t50044 = true := by
  dsimp only [t50044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84058_ok]
  decide +kernel
def t50043 : CertTree := (.dual 10002 [(1667,p 0x1529281493913452902946),(3333,p 0x1a294a)] [])
theorem t50043_ok : checkTreeNode 11 72 9 [1,4,6,8,0,0,7,2,0,3] [] [] t50043 = true := by
  decide +kernel
def t50042 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t50042_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,7,2,0,3] [8] [] t50042 = true := by
  decide +kernel
def t50041 : CertTree := (.conflictDup 0 3 8 10)
theorem t50041_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,0,2,8,3] [] [] t50041 = true := by
  decide +kernel
def t50040 : CertTree := (.conflictDup 1 3 6 8)
theorem t50040_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,8,2,0,3] [] [] t50040 = true := by
  decide +kernel
def t50039 : CertTree := (.branch false t84054 [(3,t84055),(6,t84056),(8,t84057)])
theorem t50039_ok : checkTreeNode 11 72 9 [1,4,6,0,8,7,0,2,0,3] [] [] t50039 = true := by
  dsimp only [t50039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84054_ok,t84055_ok,t84056_ok,t84057_ok]
  decide +kernel
def t50038 : CertTree := (.branch false t84050 [(4,t84051),(6,t84052),(8,t84053)])
theorem t50038_ok : checkTreeNode 11 72 9 [1,4,6,8,0,7,0,2,0,3] [] [] t50038 = true := by
  dsimp only [t50038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84050_ok,t84051_ok,t84052_ok,t84053_ok]
  decide +kernel
def t50037 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t50037_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,0,2,0,3] [8] [] t50037 = true := by
  decide +kernel
def t50036 : CertTree := (.conflictDup 0 3 8 10)
theorem t50036_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,0,2,8,3] [] [] t50036 = true := by
  decide +kernel
def t50035 : CertTree := (.conflictDup 1 3 6 8)
theorem t50035_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,8,2,0,3] [] [] t50035 = true := by
  decide +kernel
def t50034 : CertTree := (.branch false t84046 [(3,t84047),(6,t84048),(8,t84049)])
theorem t50034_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,0,2,0,3] [] [] t50034 = true := by
  dsimp only [t50034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84046_ok,t84047_ok,t84048_ok,t84049_ok]
  decide +kernel
def t50033 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50033_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,0,2,0,3] [] [] t50033 = true := by
  decide +kernel
def t50032 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t50032_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,0,2,0,3] [8] [] t50032 = true := by
  decide +kernel
def t49321 : CertTree := (.branch false t83463 [(2,t83464),(3,t83465),(4,t83466),(6,t83467)])
theorem t49321_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,0,2,6,5] [] [] t49321 = true := by
  dsimp only [t49321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83463_ok,t83464_ok,t83465_ok,t83466_ok,t83467_ok]
  decide +kernel
def t49320 : CertTree := (.branch false t83458 [(2,t83459),(3,t83460),(5,t83461),(6,t83462)])
theorem t49320_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,0,2,6,5] [] [] t49320 = true := by
  dsimp only [t49320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83458_ok,t83459_ok,t83460_ok,t83461_ok,t83462_ok]
  decide +kernel
def t49319 : CertTree := (.branch false t83453 [(2,t83454),(4,t83455),(5,t83456),(6,t83457)])
theorem t49319_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,0,2,6,5] [] [] t49319 = true := by
  dsimp only [t49319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83453_ok,t83454_ok,t83455_ok,t83456_ok,t83457_ok]
  decide +kernel
def t49318 : CertTree := (.branch false t83448 [(2,t83449),(3,t83450),(4,t83451),(8,t83452)])
theorem t49318_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,6,2,0,5] [] [] t49318 = true := by
  dsimp only [t49318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83448_ok,t83449_ok,t83450_ok,t83451_ok,t83452_ok]
  decide +kernel
def t49317 : CertTree := (.branch false t83443 [(2,t83444),(3,t83445),(5,t83446),(8,t83447)])
theorem t49317_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,6,2,0,5] [] [] t49317 = true := by
  dsimp only [t49317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83443_ok,t83444_ok,t83445_ok,t83446_ok,t83447_ok]
  decide +kernel
def t49316 : CertTree := (.branch false t83438 [(2,t83439),(4,t83440),(5,t83441),(8,t83442)])
theorem t49316_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,6,2,0,5] [] [] t49316 = true := by
  dsimp only [t49316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83438_ok,t83439_ok,t83440_ok,t83441_ok,t83442_ok]
  decide +kernel
def t25580 : CertTree := (.conflictDup 1 3 8 10)
theorem t25580_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,0,2,7,3] [] [] t25580 = true := by
  decide +kernel
def t25579 : CertTree := (.branch false t50042 [(3,t50043),(4,t50044),(5,t50045),(8,t50046)])
theorem t25579_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,7,2,0,3] [] [] t25579 = true := by
  dsimp only [t25579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50042_ok,t50043_ok,t50044_ok,t50045_ok,t50046_ok]
  decide +kernel
def t25578 : CertTree := (.branch false t50037 [(3,t50038),(4,t50039),(6,t50040),(8,t50041)])
theorem t25578_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,0,2,0,3] [] [] t25578 = true := by
  dsimp only [t25578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50037_ok,t50038_ok,t50039_ok,t50040_ok,t50041_ok]
  decide +kernel
def t25577 : CertTree := (.branch false t50032 [(3,t50033),(5,t50034),(6,t50035),(8,t50036)])
theorem t25577_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,0,2,0,3] [] [] t25577 = true := by
  dsimp only [t25577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50032_ok,t50033_ok,t50034_ok,t50035_ok,t50036_ok]
  decide +kernel
def t25576 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t25576_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,0,2,0,3] [] [] t25576 = true := by
  decide +kernel
def t25575 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t25575_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,0,2,0,3] [7] [] t25575 = true := by
  decide +kernel
def t24991 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t24991_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,7,2,6,5] [] [] t24991 = true := by
  decide +kernel
def t24990 : CertTree := (.advance 7 9 t49321)
theorem t24990_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,0,2,6,5] [] [] t24990 = true := by
  dsimp only [t24990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49321_ok]
  decide +kernel
def t24989 : CertTree := (.advance 7 9 t49320)
theorem t24989_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,0,2,6,5] [] [] t24989 = true := by
  dsimp only [t24989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49320_ok]
  decide +kernel
def t24988 : CertTree := (.advance 7 9 t49319)
theorem t24988_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,0,2,6,5] [] [] t24988 = true := by
  dsimp only [t24988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49319_ok]
  decide +kernel
def t24987 : CertTree := (.conflictDup 0 3 8 10)
theorem t24987_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,0,2,6,5] [] [] t24987 = true := by
  decide +kernel
def t24986 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t24986_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,0,2,6,5] [7] [] t24986 = true := by
  decide +kernel
def t24985 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t24985_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,2,7,5] [] [] t24985 = true := by
  decide +kernel
def t24984 : CertTree := (.advance 6 8 t49318)
theorem t24984_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,6,2,0,5] [] [] t24984 = true := by
  dsimp only [t24984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49318_ok]
  decide +kernel
def t24983 : CertTree := (.advance 6 8 t49317)
theorem t24983_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,6,2,0,5] [] [] t24983 = true := by
  dsimp only [t24983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49317_ok]
  decide +kernel
def t24982 : CertTree := (.advance 6 8 t49316)
theorem t24982_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,6,2,0,5] [] [] t24982 = true := by
  dsimp only [t24982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49316_ok]
  decide +kernel
def t24981 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t24981_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,6,2,0,5] [] [] t24981 = true := by
  decide +kernel
def t24980 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t24980_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,6,2,0,5] [7] [] t24980 = true := by
  decide +kernel
def t10374 : CertTree := (.branch false t25575 [(3,t25576),(4,t25577),(5,t25578),(6,t25579),(8,t25580)])
theorem t10374_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,0,2,0,3] [] [] t10374 = true := by
  dsimp only [t10374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25575_ok,t25576_ok,t25577_ok,t25578_ok,t25579_ok,t25580_ok]
  decide +kernel
def t10373 : CertTree := (.dual 10001 [(1250,p 0x2a52505513cd2c418820c2),(417,p 0x2a52503cf34b1c318818c2),(416,p 0x29291e6962108)] [])
theorem t10373_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,0,2,0,3] [6] [] t10373 = true := by
  decide +kernel
def t10059 : CertTree := (.branch false t24986 [(2,t24987),(3,t24988),(4,t24989),(5,t24990),(6,t24991)])
theorem t10059_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,2,6,5] [] [] t10059 = true := by
  dsimp only [t10059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24986_ok,t24987_ok,t24988_ok,t24989_ok,t24990_ok,t24991_ok]
  decide +kernel
def t10058 : CertTree := (.branch false t24980 [(2,t24981),(3,t24982),(4,t24983),(5,t24984),(8,t24985)])
theorem t10058_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,2,0,5] [] [] t10058 = true := by
  dsimp only [t10058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24980_ok,t24981_ok,t24982_ok,t24983_ok,t24984_ok,t24985_ok]
  decide +kernel
end Pure11L72
