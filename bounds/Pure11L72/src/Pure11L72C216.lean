import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229534 : CertTree := (.conflictDup 1 5 6 10)
theorem t229534_ok : checkTreeNode 11 72 17 [6,1,16,3,5,12,10,4,9,2] [] [] t229534 = true := by
  decide +kernel
def t229533 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229533_ok : checkTreeNode 11 72 17 [6,1,0,3,5,12,10,4,9,2] [16] [] t229533 = true := by
  decide +kernel
def t227823 : CertTree := (.branch false t229533 [(2,t229534)])
theorem t227823_ok : checkTreeNode 11 72 16 [6,1,0,3,5,12,10,4,9,2] [] [] t227823 = true := by
  dsimp only [t227823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229533_ok,t229534_ok]
  decide +kernel
def t227822 : CertTree := (.conflictDup 0 3 6 10)
theorem t227822_ok : checkTreeNode 11 72 16 [5,1,15,3,14,10,8,4,7,2] [] [] t227822 = true := by
  decide +kernel
def t227821 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227821_ok : checkTreeNode 11 72 16 [5,1,0,3,14,10,8,4,7,2] [15] [] t227821 = true := by
  decide +kernel
def t224555 : CertTree := (.advance 7 10 t227823)
theorem t224555_ok : checkTreeNode 11 72 15 [6,1,0,3,5,12,10,4,9,2] [] [] t224555 = true := by
  dsimp only [t224555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227823_ok]
  decide +kernel
def t224554 : CertTree := (.branch false t227821 [(2,t227822)])
theorem t224554_ok : checkTreeNode 11 72 15 [5,1,0,3,14,10,8,4,7,2] [] [] t224554 = true := by
  dsimp only [t224554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227821_ok,t227822_ok]
  decide +kernel
def t224553 : CertTree := (.conflictDup 1 4 5 7)
theorem t224553_ok : checkTreeNode 11 72 15 [5,1,14,3,0,10,8,4,7,2] [] [] t224553 = true := by
  decide +kernel
def t224552 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t224552_ok : checkTreeNode 11 72 15 [5,1,0,3,0,10,8,4,7,2] [14] [] t224552 = true := by
  decide +kernel
def t224551 : CertTree := (.conflictDup 4 6 6 9)
theorem t224551_ok : checkTreeNode 11 72 15 [5,1,0,3,7,14,8,4,9,2] [] [] t224551 = true := by
  decide +kernel
def t224550 : CertTree := (.conflictDup 1 3 7 10)
theorem t224550_ok : checkTreeNode 11 72 15 [5,1,14,3,7,0,8,4,9,2] [] [] t224550 = true := by
  decide +kernel
def t224549 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224549_ok : checkTreeNode 11 72 15 [5,1,0,3,7,0,8,4,9,2] [14] [] t224549 = true := by
  decide +kernel
def t217093 : CertTree := (.conflictDup 4 6 6 10)
theorem t217093_ok : checkTreeNode 11 72 14 [6,1,0,3,8,13,5,4,10,2] [] [] t217093 = true := by
  decide +kernel
def t217092 : CertTree := (.conflictDup 2 4 7 10)
theorem t217092_ok : checkTreeNode 11 72 14 [6,1,13,3,8,0,5,4,10,2] [] [] t217092 = true := by
  decide +kernel
def t217091 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217091_ok : checkTreeNode 11 72 14 [6,1,0,3,8,0,5,4,10,2] [13] [] t217091 = true := by
  decide +kernel
def t217090 : CertTree := (.advance 6 8 t224555)
theorem t217090_ok : checkTreeNode 11 72 14 [6,1,0,3,5,12,10,4,9,2] [] [] t217090 = true := by
  dsimp only [t217090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224555_ok]
  decide +kernel
def t217089 : CertTree := (.branch false t224552 [(2,t224553),(4,t224554)])
theorem t217089_ok : checkTreeNode 11 72 14 [5,1,0,3,0,10,8,4,7,2] [] [] t217089 = true := by
  dsimp only [t217089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224552_ok,t224553_ok,t224554_ok]
  decide +kernel
def t217088 : CertTree := (.conflictDup 3 5 5 7)
theorem t217088_ok : checkTreeNode 11 72 14 [5,1,0,3,13,9,7,4,8,2] [] [] t217088 = true := by
  decide +kernel
def t217087 : CertTree := (.conflictDup 1 3 7 10)
theorem t217087_ok : checkTreeNode 11 72 14 [5,1,13,3,0,9,7,4,8,2] [] [] t217087 = true := by
  decide +kernel
def t217086 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217086_ok : checkTreeNode 11 72 14 [5,1,0,3,0,9,7,4,8,2] [13] [] t217086 = true := by
  decide +kernel
def t217085 : CertTree := (.branch false t224549 [(2,t224550),(5,t224551)])
theorem t217085_ok : checkTreeNode 11 72 14 [5,1,0,3,7,0,8,4,9,2] [] [] t217085 = true := by
  dsimp only [t217085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224549_ok,t224550_ok,t224551_ok]
  decide +kernel
def t202033 : CertTree := (.branch false t217091 [(2,t217092),(5,t217093)])
theorem t202033_ok : checkTreeNode 11 72 13 [6,1,0,3,8,0,5,4,10,2] [] [] t202033 = true := by
  dsimp only [t202033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217091_ok,t217092_ok,t217093_ok]
  decide +kernel
def t202032 : CertTree := (.advance 7 9 t217090)
theorem t202032_ok : checkTreeNode 11 72 13 [6,1,0,3,5,12,10,4,9,2] [] [] t202032 = true := by
  dsimp only [t202032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217090_ok]
  decide +kernel
def t202031 : CertTree := (.conflictDup 2 4 7 10)
theorem t202031_ok : checkTreeNode 11 72 13 [6,1,12,3,5,0,10,4,9,2] [] [] t202031 = true := by
  decide +kernel
def t202030 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202030_ok : checkTreeNode 11 72 13 [6,1,0,3,5,0,10,4,9,2] [12] [] t202030 = true := by
  decide +kernel
def t202029 : CertTree := (.advance 7 10 t217089)
theorem t202029_ok : checkTreeNode 11 72 13 [5,1,0,3,0,10,8,4,7,2] [] [] t202029 = true := by
  dsimp only [t202029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217089_ok]
  decide +kernel
def t202028 : CertTree := (.conflictDup 3 6 6 10)
theorem t202028_ok : checkTreeNode 11 72 13 [5,1,0,3,12,8,10,4,7,2] [] [] t202028 = true := by
  decide +kernel
def t202027 : CertTree := (.conflictDup 1 3 7 10)
theorem t202027_ok : checkTreeNode 11 72 13 [5,1,12,3,0,8,10,4,7,2] [] [] t202027 = true := by
  decide +kernel
def t202026 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202026_ok : checkTreeNode 11 72 13 [5,1,0,3,0,8,10,4,7,2] [12] [] t202026 = true := by
  decide +kernel
def t202025 : CertTree := (.branch false t217086 [(2,t217087),(4,t217088)])
theorem t202025_ok : checkTreeNode 11 72 13 [5,1,0,3,0,9,7,4,8,2] [] [] t202025 = true := by
  dsimp only [t202025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217086_ok,t217087_ok,t217088_ok]
  decide +kernel
def t202024 : CertTree := (.advance 7 9 t217085)
theorem t202024_ok : checkTreeNode 11 72 13 [5,1,0,3,7,0,8,4,9,2] [] [] t202024 = true := by
  dsimp only [t202024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217085_ok]
  decide +kernel
def t175603 : CertTree := (.advance 8 10 t202033)
theorem t175603_ok : checkTreeNode 11 72 12 [6,1,0,3,8,0,5,4,10,2] [] [] t175603 = true := by
  dsimp only [t175603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202033_ok]
  decide +kernel
def t175602 : CertTree := (.branch false t202030 [(2,t202031),(5,t202032)])
theorem t175602_ok : checkTreeNode 11 72 12 [6,1,0,3,5,0,10,4,9,2] [] [] t175602 = true := by
  dsimp only [t175602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202030_ok,t202031_ok,t202032_ok]
  decide +kernel
def t175601 : CertTree := (.conflictDup 4 6 7 10)
theorem t175601_ok : checkTreeNode 11 72 12 [6,1,0,3,5,11,9,4,10,2] [] [] t175601 = true := by
  decide +kernel
def t175600 : CertTree := (.conflictDup 1 3 8 10)
theorem t175600_ok : checkTreeNode 11 72 12 [6,1,11,3,5,0,9,4,10,2] [] [] t175600 = true := by
  decide +kernel
def t175599 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175599_ok : checkTreeNode 11 72 12 [6,1,0,3,5,0,9,4,10,2] [11] [] t175599 = true := by
  decide +kernel
def t175598 : CertTree := (.conflictDup 6 8 8 10)
theorem t175598_ok : checkTreeNode 11 72 12 [6,1,0,3,5,10,9,4,11,2] [] [] t175598 = true := by
  decide +kernel
def t175597 : CertTree := (.conflictDup 2 5 5 7)
theorem t175597_ok : checkTreeNode 11 72 12 [6,1,11,3,5,10,9,4,0,2] [] [] t175597 = true := by
  decide +kernel
def t175596 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175596_ok : checkTreeNode 11 72 12 [6,1,0,3,5,10,9,4,0,2] [11] [] t175596 = true := by
  decide +kernel
def t175595 : CertTree := (.advance 6 8 t202029)
theorem t175595_ok : checkTreeNode 11 72 12 [5,1,0,3,0,10,8,4,7,2] [] [] t175595 = true := by
  dsimp only [t175595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202029_ok]
  decide +kernel
def t175594 : CertTree := (.branch false t202026 [(2,t202027),(4,t202028)])
theorem t175594_ok : checkTreeNode 11 72 12 [5,1,0,3,0,8,10,4,7,2] [] [] t175594 = true := by
  dsimp only [t175594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202026_ok,t202027_ok,t202028_ok]
  decide +kernel
def t175593 : CertTree := (.advance 7 9 t202025)
theorem t175593_ok : checkTreeNode 11 72 12 [5,1,0,3,0,9,7,4,8,2] [] [] t175593 = true := by
  dsimp only [t175593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202025_ok]
  decide +kernel
def t175592 : CertTree := (.conflictDup 3 5 7 10)
theorem t175592_ok : checkTreeNode 11 72 12 [5,1,0,3,11,7,9,4,8,2] [] [] t175592 = true := by
  decide +kernel
def t175591 : CertTree := (.conflictDup 2 4 7 10)
theorem t175591_ok : checkTreeNode 11 72 12 [5,1,11,3,0,7,9,4,8,2] [] [] t175591 = true := by
  decide +kernel
def t175590 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175590_ok : checkTreeNode 11 72 12 [5,1,0,3,0,7,9,4,8,2] [11] [] t175590 = true := by
  decide +kernel
def t175589 : CertTree := (.advance 6 8 t202024)
theorem t175589_ok : checkTreeNode 11 72 12 [5,1,0,3,7,0,8,4,9,2] [] [] t175589 = true := by
  dsimp only [t175589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202024_ok]
  decide +kernel
def t175588 : CertTree := (.conflictDup 5 7 7 10)
theorem t175588_ok : checkTreeNode 11 72 12 [5,1,0,3,7,9,8,4,11,2] [] [] t175588 = true := by
  decide +kernel
def t175587 : CertTree := (.conflictDup 1 3 6 8)
theorem t175587_ok : checkTreeNode 11 72 12 [5,1,11,3,7,9,8,4,0,2] [] [] t175587 = true := by
  decide +kernel
def t175586 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175586_ok : checkTreeNode 11 72 12 [5,1,0,3,7,9,8,4,0,2] [11] [] t175586 = true := by
  decide +kernel
def t175585 : CertTree := (.conflictDup 6 8 8 10)
theorem t175585_ok : checkTreeNode 11 72 12 [5,1,0,3,7,8,9,4,11,2] [] [] t175585 = true := by
  decide +kernel
def t175584 : CertTree := (.conflictDup 2 5 5 8)
theorem t175584_ok : checkTreeNode 11 72 12 [5,1,11,3,7,8,9,4,0,2] [] [] t175584 = true := by
  decide +kernel
def t175583 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175583_ok : checkTreeNode 11 72 12 [5,1,0,3,7,8,9,4,0,2] [11] [] t175583 = true := by
  decide +kernel
def t141050 : CertTree := (.advance 3 5 t175603)
theorem t141050_ok : checkTreeNode 11 72 11 [6,1,0,3,8,0,5,4,10,2] [] [] t141050 = true := by
  dsimp only [t141050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175603_ok]
  decide +kernel
def t141049 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t141049_ok : checkTreeNode 11 72 11 [6,1,0,3,8,10,5,4,0,2] [] [] t141049 = true := by
  decide +kernel
def t141048 : CertTree := (.conflictDup 1 3 3 5)
theorem t141048_ok : checkTreeNode 11 72 11 [6,1,10,3,8,0,5,4,0,2] [] [] t141048 = true := by
  decide +kernel
def t141047 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141047_ok : checkTreeNode 11 72 11 [6,1,0,3,8,0,5,4,0,2] [10] [] t141047 = true := by
  decide +kernel
def t141046 : CertTree := (.advance 8 10 t175602)
theorem t141046_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,10,4,9,2] [] [] t141046 = true := by
  dsimp only [t141046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175602_ok]
  decide +kernel
def t141045 : CertTree := (.conflictDup 4 6 7 10)
theorem t141045_ok : checkTreeNode 11 72 11 [6,1,0,3,5,10,0,4,9,2] [] [] t141045 = true := by
  decide +kernel
def t141044 : CertTree := (.conflictDup 1 3 8 10)
theorem t141044_ok : checkTreeNode 11 72 11 [6,1,10,3,5,0,0,4,9,2] [] [] t141044 = true := by
  decide +kernel
def t141043 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t141043_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,0,4,9,2] [10] [] t141043 = true := by
  decide +kernel
def t141042 : CertTree := (.branch false t175599 [(2,t175600),(5,t175601)])
theorem t141042_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,9,4,10,2] [] [] t141042 = true := by
  dsimp only [t141042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175599_ok,t175600_ok,t175601_ok]
  decide +kernel
def t141041 : CertTree := (.branch false t175596 [(2,t175597),(8,t175598)])
theorem t141041_ok : checkTreeNode 11 72 11 [6,1,0,3,5,10,9,4,0,2] [] [] t141041 = true := by
  dsimp only [t141041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175596_ok,t175597_ok,t175598_ok]
  decide +kernel
def t141040 : CertTree := (.conflictDup 2 4 6 8)
theorem t141040_ok : checkTreeNode 11 72 11 [6,1,10,3,5,0,9,4,0,2] [] [] t141040 = true := by
  decide +kernel
def t141039 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141039_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,9,4,0,2] [10] [] t141039 = true := by
  decide +kernel
def t141038 : CertTree := (.conflictDup 4 6 7 9)
theorem t141038_ok : checkTreeNode 11 72 11 [6,1,0,3,5,9,0,4,10,2] [] [] t141038 = true := by
  decide +kernel
def t141037 : CertTree := (.conflictDup 4 6 6 8)
theorem t141037_ok : checkTreeNode 11 72 11 [6,1,0,3,5,9,10,4,0,2] [] [] t141037 = true := by
  decide +kernel
def t141036 : CertTree := (.conflictDup 1 4 4 6)
theorem t141036_ok : checkTreeNode 11 72 11 [6,1,10,3,5,9,0,4,0,2] [] [] t141036 = true := by
  decide +kernel
def t141035 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141035_ok : checkTreeNode 11 72 11 [6,1,0,3,5,9,0,4,0,2] [10] [] t141035 = true := by
  decide +kernel
def t141034 : CertTree := (.advance 7 9 t175595)
theorem t141034_ok : checkTreeNode 11 72 11 [5,1,0,3,0,10,8,4,7,2] [] [] t141034 = true := by
  dsimp only [t141034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175595_ok]
  decide +kernel
def t141033 : CertTree := (.conflictDup 3 5 7 10)
theorem t141033_ok : checkTreeNode 11 72 11 [5,1,0,3,10,0,8,4,7,2] [] [] t141033 = true := by
  decide +kernel
def t141032 : CertTree := (.conflictDup 2 4 7 10)
theorem t141032_ok : checkTreeNode 11 72 11 [5,1,10,3,0,0,8,4,7,2] [] [] t141032 = true := by
  decide +kernel
def t141031 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141031_ok : checkTreeNode 11 72 11 [5,1,0,3,0,0,8,4,7,2] [10] [] t141031 = true := by
  decide +kernel
def t141030 : CertTree := (.advance 7 9 t175594)
theorem t141030_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,10,4,7,2] [] [] t141030 = true := by
  dsimp only [t141030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175594_ok]
  decide +kernel
def t141029 : CertTree := (.conflictDup 3 5 7 10)
theorem t141029_ok : checkTreeNode 11 72 11 [5,1,0,3,10,8,0,4,7,2] [] [] t141029 = true := by
  decide +kernel
def t141028 : CertTree := (.conflictDup 2 4 7 10)
theorem t141028_ok : checkTreeNode 11 72 11 [5,1,10,3,0,8,0,4,7,2] [] [] t141028 = true := by
  decide +kernel
def t141027 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t141027_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,0,4,7,2] [10] [] t141027 = true := by
  decide +kernel
def t141026 : CertTree := (.advance 6 8 t175593)
theorem t141026_ok : checkTreeNode 11 72 11 [5,1,0,3,0,9,7,4,8,2] [] [] t141026 = true := by
  dsimp only [t141026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175593_ok]
  decide +kernel
def t141025 : CertTree := (.branch false t175590 [(2,t175591),(4,t175592)])
theorem t141025_ok : checkTreeNode 11 72 11 [5,1,0,3,0,7,9,4,8,2] [] [] t141025 = true := by
  dsimp only [t141025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175590_ok,t175591_ok,t175592_ok]
  decide +kernel
def t141024 : CertTree := (.conflictDup 5 7 7 10)
theorem t141024_ok : checkTreeNode 11 72 11 [5,1,0,3,8,7,9,4,10,2] [] [] t141024 = true := by
  decide +kernel
def t141023 : CertTree := (.conflictDup 2 4 6 8)
theorem t141023_ok : checkTreeNode 11 72 11 [5,1,10,3,8,7,9,4,0,2] [] [] t141023 = true := by
  decide +kernel
def t141022 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141022_ok : checkTreeNode 11 72 11 [5,1,0,3,8,7,9,4,0,2] [10] [] t141022 = true := by
  decide +kernel
def t141021 : CertTree := (.advance 8 10 t175589)
theorem t141021_ok : checkTreeNode 11 72 11 [5,1,0,3,7,0,8,4,9,2] [] [] t141021 = true := by
  dsimp only [t141021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175589_ok]
  decide +kernel
def t141020 : CertTree := (.branch false t175586 [(2,t175587),(8,t175588)])
theorem t141020_ok : checkTreeNode 11 72 11 [5,1,0,3,7,9,8,4,0,2] [] [] t141020 = true := by
  dsimp only [t141020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175586_ok,t175587_ok,t175588_ok]
  decide +kernel
def t141019 : CertTree := (.branch false t175583 [(2,t175584),(8,t175585)])
theorem t141019_ok : checkTreeNode 11 72 11 [5,1,0,3,7,8,9,4,0,2] [] [] t141019 = true := by
  dsimp only [t141019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175583_ok,t175584_ok,t175585_ok]
  decide +kernel
def t101725 : CertTree := (.branch false t141047 [(2,t141048),(5,t141049),(8,t141050)])
theorem t101725_ok : checkTreeNode 11 72 10 [6,1,0,3,8,0,5,4,0,2] [] [] t101725 = true := by
  dsimp only [t101725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141047_ok,t141048_ok,t141049_ok,t141050_ok]
  decide +kernel
def t101724 : CertTree := (.conflictDup 5 7 7 10)
theorem t101724_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,9,4,8,2] [] [] t101724 = true := by
  decide +kernel
def t101723 : CertTree := (.conflictDup 4 6 7 10)
theorem t101723_ok : checkTreeNode 11 72 10 [6,1,0,3,9,5,0,4,8,2] [] [] t101723 = true := by
  decide +kernel
def t101722 : CertTree := (.conflictDup 1 3 8 10)
theorem t101722_ok : checkTreeNode 11 72 10 [6,1,9,3,0,5,0,4,8,2] [] [] t101722 = true := by
  decide +kernel
def t101721 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101721_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,0,4,8,2] [9] [] t101721 = true := by
  decide +kernel
def t101720 : CertTree := (.conflictDup 5 7 7 9)
theorem t101720_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,8,4,9,2] [] [] t101720 = true := by
  decide +kernel
def t101719 : CertTree := (.conflictDup 3 5 6 8)
theorem t101719_ok : checkTreeNode 11 72 10 [6,1,0,3,9,5,8,4,0,2] [] [] t101719 = true := by
  decide +kernel
def t101718 : CertTree := (.conflictDup 2 4 6 8)
theorem t101718_ok : checkTreeNode 11 72 10 [6,1,9,3,0,5,8,4,0,2] [] [] t101718 = true := by
  decide +kernel
def t101717 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101717_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,8,4,0,2] [9] [] t101717 = true := by
  decide +kernel
def t101716 : CertTree := (.conflictDup 3 5 8 10)
theorem t101716_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,0,4,9,2] [] [] t101716 = true := by
  decide +kernel
def t101715 : CertTree := (.conflictDup 4 6 6 8)
theorem t101715_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,9,4,0,2] [] [] t101715 = true := by
  decide +kernel
def t101714 : CertTree := (.conflictDup 1 4 4 6)
theorem t101714_ok : checkTreeNode 11 72 10 [6,1,9,3,8,5,0,4,0,2] [] [] t101714 = true := by
  decide +kernel
def t101713 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101713_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,0,4,0,2] [9] [] t101713 = true := by
  decide +kernel
def t101712 : CertTree := (.branch false t141043 [(2,t141044),(5,t141045),(6,t141046)])
theorem t101712_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,0,4,9,2] [] [] t101712 = true := by
  dsimp only [t101712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141043_ok,t141044_ok,t141045_ok,t141046_ok]
  decide +kernel
def t101711 : CertTree := (.branch false t141039 [(2,t141040),(5,t141041),(8,t141042)])
theorem t101711_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,9,4,0,2] [] [] t101711 = true := by
  dsimp only [t101711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141039_ok,t141040_ok,t141041_ok,t141042_ok]
  decide +kernel
def t101710 : CertTree := (.branch false t141035 [(2,t141036),(6,t141037),(8,t141038)])
theorem t101710_ok : checkTreeNode 11 72 10 [6,1,0,3,5,9,0,4,0,2] [] [] t101710 = true := by
  dsimp only [t101710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141035_ok,t141036_ok,t141037_ok,t141038_ok]
  decide +kernel
def t101709 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101709_ok : checkTreeNode 11 72 10 [6,1,9,3,5,0,0,4,0,2] [] [] t101709 = true := by
  decide +kernel
def t101708 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t101708_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,0,4,0,2] [9] [] t101708 = true := by
  decide +kernel
def t101707 : CertTree := (.branch false t141031 [(2,t141032),(4,t141033),(5,t141034)])
theorem t101707_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,8,4,7,2] [] [] t101707 = true := by
  dsimp only [t101707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141031_ok,t141032_ok,t141033_ok,t141034_ok]
  decide +kernel
def t101706 : CertTree := (.branch false t141027 [(2,t141028),(4,t141029),(6,t141030)])
theorem t101706_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,0,4,7,2] [] [] t101706 = true := by
  dsimp only [t101706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141027_ok,t141028_ok,t141029_ok,t141030_ok]
  decide +kernel
def t101705 : CertTree := (.advance 8 10 t141026)
theorem t101705_ok : checkTreeNode 11 72 10 [5,1,0,3,0,9,7,4,8,2] [] [] t101705 = true := by
  dsimp only [t101705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141026_ok]
  decide +kernel
def t101704 : CertTree := (.conflictDup 3 5 7 9)
theorem t101704_ok : checkTreeNode 11 72 10 [5,1,0,3,9,0,7,4,8,2] [] [] t101704 = true := by
  decide +kernel
def t101703 : CertTree := (.conflictDup 1 3 8 10)
theorem t101703_ok : checkTreeNode 11 72 10 [5,1,9,3,0,0,7,4,8,2] [] [] t101703 = true := by
  decide +kernel
def t101702 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101702_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,7,4,8,2] [9] [] t101702 = true := by
  decide +kernel
def t101701 : CertTree := (.conflictDup 6 8 8 10)
theorem t101701_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,7,4,9,2] [] [] t101701 = true := by
  decide +kernel
def t101700 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101700_ok : checkTreeNode 11 72 10 [5,1,0,3,9,8,7,4,0,2] [] [] t101700 = true := by
  decide +kernel
def t101699 : CertTree := (.conflictDup 0 3 5 7)
theorem t101699_ok : checkTreeNode 11 72 10 [5,1,9,3,0,8,7,4,0,2] [] [] t101699 = true := by
  decide +kernel
def t101698 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101698_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,7,4,0,2] [9] [] t101698 = true := by
  decide +kernel
def t101697 : CertTree := (.advance 8 10 t141025)
theorem t101697_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,9,4,8,2] [] [] t101697 = true := by
  dsimp only [t101697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141025_ok]
  decide +kernel
def t101696 : CertTree := (.conflictDup 3 5 7 9)
theorem t101696_ok : checkTreeNode 11 72 10 [5,1,0,3,9,7,0,4,8,2] [] [] t101696 = true := by
  decide +kernel
def t101695 : CertTree := (.conflictDup 1 3 8 10)
theorem t101695_ok : checkTreeNode 11 72 10 [5,1,9,3,0,7,0,4,8,2] [] [] t101695 = true := by
  decide +kernel
def t101694 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101694_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,0,4,8,2] [9] [] t101694 = true := by
  decide +kernel
def t101693 : CertTree := (.conflictDup 5 7 7 10)
theorem t101693_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,8,4,9,2] [] [] t101693 = true := by
  decide +kernel
def t101692 : CertTree := (.conflictDup 3 5 6 8)
theorem t101692_ok : checkTreeNode 11 72 10 [5,1,0,3,9,7,8,4,0,2] [] [] t101692 = true := by
  decide +kernel
def t101691 : CertTree := (.conflictDup 2 4 6 8)
theorem t101691_ok : checkTreeNode 11 72 10 [5,1,9,3,0,7,8,4,0,2] [] [] t101691 = true := by
  decide +kernel
def t101690 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101690_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,8,4,0,2] [9] [] t101690 = true := by
  decide +kernel
def t101689 : CertTree := (.conflictDup 3 5 8 10)
theorem t101689_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,0,4,9,2] [] [] t101689 = true := by
  decide +kernel
def t101688 : CertTree := (.branch false t141022 [(2,t141023),(8,t141024)])
theorem t101688_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,9,4,0,2] [] [] t101688 = true := by
  dsimp only [t101688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141022_ok,t141023_ok,t141024_ok]
  decide +kernel
def t101687 : CertTree := (.conflictDup 0 3 4 6)
theorem t101687_ok : checkTreeNode 11 72 10 [5,1,9,3,8,7,0,4,0,2] [] [] t101687 = true := by
  decide +kernel
def t101686 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101686_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,0,4,0,2] [9] [] t101686 = true := by
  decide +kernel
def t101685 : CertTree := (.advance 3 5 t141021)
theorem t101685_ok : checkTreeNode 11 72 10 [5,1,0,3,7,0,8,4,9,2] [] [] t101685 = true := by
  dsimp only [t101685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141021_ok]
  decide +kernel
def t101684 : CertTree := (.advance 3 5 t141020)
theorem t101684_ok : checkTreeNode 11 72 10 [5,1,0,3,7,9,8,4,0,2] [] [] t101684 = true := by
  dsimp only [t101684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141020_ok]
  decide +kernel
def t101683 : CertTree := (.conflictDup 2 4 6 8)
theorem t101683_ok : checkTreeNode 11 72 10 [5,1,9,3,7,0,8,4,0,2] [] [] t101683 = true := by
  decide +kernel
def t101682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101682_ok : checkTreeNode 11 72 10 [5,1,0,3,7,0,8,4,0,2] [9] [] t101682 = true := by
  decide +kernel
def t101681 : CertTree := (.conflictDup 4 6 7 10)
theorem t101681_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,0,4,9,2] [] [] t101681 = true := by
  decide +kernel
def t101680 : CertTree := (.advance 3 5 t141019)
theorem t101680_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,9,4,0,2] [] [] t101680 = true := by
  dsimp only [t101680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141019_ok]
  decide +kernel
def t101679 : CertTree := (.conflictDup 0 3 4 6)
theorem t101679_ok : checkTreeNode 11 72 10 [5,1,9,3,7,8,0,4,0,2] [] [] t101679 = true := by
  decide +kernel
def t101678 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101678_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,0,4,0,2] [9] [] t101678 = true := by
  decide +kernel
def t62780 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62780_ok : checkTreeNode 11 72 9 [0,1,0,3,0,6,8,4,5,2] [] [] t62780 = true := by
  decide +kernel
def t62779 : CertTree := (.conflictDup 3 5 7 10)
theorem t62779_ok : checkTreeNode 11 72 9 [0,1,0,3,8,6,0,4,5,2] [] [] t62779 = true := by
  decide +kernel
def t62778 : CertTree := (.conflictDup 2 4 7 10)
theorem t62778_ok : checkTreeNode 11 72 9 [0,1,8,3,0,6,0,4,5,2] [] [] t62778 = true := by
  decide +kernel
def t62777 : CertTree := (.conflictDup 0 2 7 9)
theorem t62777_ok : checkTreeNode 11 72 9 [8,1,0,3,0,6,0,4,5,2] [] [] t62777 = true := by
  decide +kernel
def t62776 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t62776_ok : checkTreeNode 11 72 9 [0,1,0,3,0,6,0,4,5,2] [8] [] t62776 = true := by
  decide +kernel
def t62775 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t62775_ok : checkTreeNode 11 72 9 [6,1,0,3,0,0,5,4,8,2] [] [] t62775 = true := by
  decide +kernel
def t62774 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t62774_ok : checkTreeNode 11 72 9 [6,1,0,3,0,8,5,4,0,2] [] [] t62774 = true := by
  decide +kernel
def t62773 : CertTree := (.advance 6 8 t101725)
theorem t62773_ok : checkTreeNode 11 72 9 [6,1,0,3,8,0,5,4,0,2] [] [] t62773 = true := by
  dsimp only [t62773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101725_ok]
  decide +kernel
def t62772 : CertTree := (.conflictDup 1 3 6 8)
theorem t62772_ok : checkTreeNode 11 72 9 [6,1,8,3,0,0,5,4,0,2] [] [] t62772 = true := by
  decide +kernel
def t62771 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62771_ok : checkTreeNode 11 72 9 [6,1,0,3,0,0,5,4,0,2] [8] [] t62771 = true := by
  decide +kernel
def t62770 : CertTree := (.branch false t101721 [(2,t101722),(4,t101723),(6,t101724)])
theorem t62770_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,0,4,8,2] [] [] t62770 = true := by
  dsimp only [t62770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101721_ok,t101722_ok,t101723_ok,t101724_ok]
  decide +kernel
def t62769 : CertTree := (.branch false t101717 [(2,t101718),(4,t101719),(8,t101720)])
theorem t62769_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,8,4,0,2] [] [] t62769 = true := by
  dsimp only [t62769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101717_ok,t101718_ok,t101719_ok,t101720_ok]
  decide +kernel
def t62768 : CertTree := (.branch false t101713 [(2,t101714),(6,t101715),(8,t101716)])
theorem t62768_ok : checkTreeNode 11 72 9 [6,1,0,3,8,5,0,4,0,2] [] [] t62768 = true := by
  dsimp only [t62768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101713_ok,t101714_ok,t101715_ok,t101716_ok]
  decide +kernel
def t62767 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62767_ok : checkTreeNode 11 72 9 [6,1,8,3,0,5,0,4,0,2] [] [] t62767 = true := by
  decide +kernel
def t62766 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t62766_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,0,4,0,2] [8] [] t62766 = true := by
  decide +kernel
def t62765 : CertTree := (.branch false t101708 [(2,t101709),(5,t101710),(6,t101711),(8,t101712)])
theorem t62765_ok : checkTreeNode 11 72 9 [6,1,0,3,5,0,0,4,0,2] [] [] t62765 = true := by
  dsimp only [t62765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101708_ok,t101709_ok,t101710_ok,t101711_ok,t101712_ok]
  decide +kernel
def t62764 : CertTree := (.advance 8 10 t101707)
theorem t62764_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,8,4,7,2] [] [] t62764 = true := by
  dsimp only [t62764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101707_ok]
  decide +kernel
def t62763 : CertTree := (.advance 8 10 t101706)
theorem t62763_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,0,4,7,2] [] [] t62763 = true := by
  dsimp only [t62763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101706_ok]
  decide +kernel
def t62762 : CertTree := (.conflictDup 3 5 7 9)
theorem t62762_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,0,4,7,2] [] [] t62762 = true := by
  decide +kernel
def t62761 : CertTree := (.conflictDup 1 3 8 10)
theorem t62761_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,0,4,7,2] [] [] t62761 = true := by
  decide +kernel
def t62760 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t62760_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,0,4,7,2] [8] [] t62760 = true := by
  decide +kernel
def t62759 : CertTree := (.branch false t101702 [(2,t101703),(4,t101704),(5,t101705)])
theorem t62759_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,7,4,8,2] [] [] t62759 = true := by
  dsimp only [t62759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101702_ok,t101703_ok,t101704_ok,t101705_ok]
  decide +kernel
def t62758 : CertTree := (.branch false t101698 [(2,t101699),(4,t101700),(8,t101701)])
theorem t62758_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,7,4,0,2] [] [] t62758 = true := by
  dsimp only [t62758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101698_ok,t101699_ok,t101700_ok,t101701_ok]
  decide +kernel
def t62757 : CertTree := (.conflictDup 3 5 6 8)
theorem t62757_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,7,4,0,2] [] [] t62757 = true := by
  decide +kernel
def t62756 : CertTree := (.conflictDup 2 4 6 8)
theorem t62756_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,7,4,0,2] [] [] t62756 = true := by
  decide +kernel
def t62755 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62755_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,7,4,0,2] [8] [] t62755 = true := by
  decide +kernel
def t62754 : CertTree := (.branch false t101694 [(2,t101695),(4,t101696),(6,t101697)])
theorem t62754_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,0,4,8,2] [] [] t62754 = true := by
  dsimp only [t62754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101694_ok,t101695_ok,t101696_ok,t101697_ok]
  decide +kernel
def t62753 : CertTree := (.branch false t101690 [(2,t101691),(4,t101692),(8,t101693)])
theorem t62753_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,8,4,0,2] [] [] t62753 = true := by
  dsimp only [t62753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101690_ok,t101691_ok,t101692_ok,t101693_ok]
  decide +kernel
def t62752 : CertTree := (.branch false t101686 [(2,t101687),(6,t101688),(8,t101689)])
theorem t62752_ok : checkTreeNode 11 72 9 [5,1,0,3,8,7,0,4,0,2] [] [] t62752 = true := by
  dsimp only [t62752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101686_ok,t101687_ok,t101688_ok,t101689_ok]
  decide +kernel
def t62751 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62751_ok : checkTreeNode 11 72 9 [5,1,8,3,0,7,0,4,0,2] [] [] t62751 = true := by
  decide +kernel
def t62750 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t62750_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,0,4,0,2] [8] [] t62750 = true := by
  decide +kernel
def t62749 : CertTree := (.conflictDup 3 5 8 10)
theorem t62749_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,0,4,8,2] [] [] t62749 = true := by
  decide +kernel
def t62748 : CertTree := (.branch false t101682 [(2,t101683),(5,t101684),(8,t101685)])
theorem t62748_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,8,4,0,2] [] [] t62748 = true := by
  dsimp only [t62748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101682_ok,t101683_ok,t101684_ok,t101685_ok]
  decide +kernel
def t62747 : CertTree := (.branch false t101678 [(2,t101679),(6,t101680),(8,t101681)])
theorem t62747_ok : checkTreeNode 11 72 9 [5,1,0,3,7,8,0,4,0,2] [] [] t62747 = true := by
  dsimp only [t62747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101678_ok,t101679_ok,t101680_ok,t101681_ok]
  decide +kernel
def t62746 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t62746_ok : checkTreeNode 11 72 9 [5,1,8,3,7,0,0,4,0,2] [] [] t62746 = true := by
  decide +kernel
def t62745 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62745_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,0,4,0,2] [8] [] t62745 = true := by
  decide +kernel
def t32038 : CertTree := (.branch false t62776 [(0,t62777),(2,t62778),(4,t62779),(6,t62780)])
theorem t32038_ok : checkTreeNode 11 72 8 [0,1,0,3,0,6,0,4,5,2] [] [] t32038 = true := by
  dsimp only [t32038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62776_ok,t62777_ok,t62778_ok,t62779_ok,t62780_ok]
  decide +kernel
def t32037 : CertTree := (.branch false t62771 [(2,t62772),(4,t62773),(5,t62774),(8,t62775)])
theorem t32037_ok : checkTreeNode 11 72 8 [6,1,0,3,0,0,5,4,0,2] [] [] t32037 = true := by
  dsimp only [t32037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62771_ok,t62772_ok,t62773_ok,t62774_ok,t62775_ok]
  decide +kernel
def t32036 : CertTree := (.conflictDup 5 7 7 10)
theorem t32036_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,7,4,6,2] [] [] t32036 = true := by
  decide +kernel
def t32035 : CertTree := (.conflictDup 4 6 7 10)
theorem t32035_ok : checkTreeNode 11 72 8 [0,1,0,3,7,5,0,4,6,2] [] [] t32035 = true := by
  decide +kernel
def t32034 : CertTree := (.conflictDup 1 3 8 10)
theorem t32034_ok : checkTreeNode 11 72 8 [0,1,7,3,0,5,0,4,6,2] [] [] t32034 = true := by
  decide +kernel
def t32033 : CertTree := (.conflictDup 0 2 8 10)
theorem t32033_ok : checkTreeNode 11 72 8 [7,1,0,3,0,5,0,4,6,2] [] [] t32033 = true := by
  decide +kernel
def t32032 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32032_ok : checkTreeNode 11 72 8 [0,1,0,3,0,5,0,4,6,2] [7] [] t32032 = true := by
  decide +kernel
def t32031 : CertTree := (.branch false t62766 [(2,t62767),(4,t62768),(6,t62769),(8,t62770)])
theorem t32031_ok : checkTreeNode 11 72 8 [6,1,0,3,0,5,0,4,0,2] [] [] t32031 = true := by
  dsimp only [t32031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62766_ok,t62767_ok,t62768_ok,t62769_ok,t62770_ok]
  decide +kernel
def t32030 : CertTree := (.advance 3 5 t62765)
theorem t32030_ok : checkTreeNode 11 72 8 [6,1,0,3,5,0,0,4,0,2] [] [] t32030 = true := by
  dsimp only [t32030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62765_ok]
  decide +kernel
def t32029 : CertTree := (.branch false t62760 [(2,t62761),(4,t62762),(5,t62763),(6,t62764)])
theorem t32029_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,0,4,7,2] [] [] t32029 = true := by
  dsimp only [t32029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62760_ok,t62761_ok,t62762_ok,t62763_ok,t62764_ok]
  decide +kernel
def t32028 : CertTree := (.branch false t62755 [(2,t62756),(4,t62757),(5,t62758),(8,t62759)])
theorem t32028_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,7,4,0,2] [] [] t32028 = true := by
  dsimp only [t32028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62755_ok,t62756_ok,t62757_ok,t62758_ok,t62759_ok]
  decide +kernel
def t32027 : CertTree := (.branch false t62750 [(2,t62751),(4,t62752),(6,t62753),(8,t62754)])
theorem t32027_ok : checkTreeNode 11 72 8 [5,1,0,3,0,7,0,4,0,2] [] [] t32027 = true := by
  dsimp only [t32027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62750_ok,t62751_ok,t62752_ok,t62753_ok,t62754_ok]
  decide +kernel
def t32026 : CertTree := (.branch false t62745 [(2,t62746),(5,t62747),(6,t62748),(8,t62749)])
theorem t32026_ok : checkTreeNode 11 72 8 [5,1,0,3,7,0,0,4,0,2] [] [] t32026 = true := by
  dsimp only [t32026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62745_ok,t62746_ok,t62747_ok,t62748_ok,t62749_ok]
  decide +kernel
def t32025 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t32025_ok : checkTreeNode 11 72 8 [5,1,7,3,0,0,0,4,0,2] [] [] t32025 = true := by
  decide +kernel
def t32024 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t32024_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,0,4,0,2] [7] [] t32024 = true := by
  decide +kernel
def t13475 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t13475_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,6,4,5,2] [] [] t13475 = true := by
  decide +kernel
def t13474 : CertTree := (.advance 8 10 t32038)
theorem t13474_ok : checkTreeNode 11 72 7 [0,1,0,3,0,6,0,4,5,2] [] [] t13474 = true := by
  dsimp only [t13474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32038_ok]
  decide +kernel
def t13473 : CertTree := (.conflictDup 3 5 7 9)
theorem t13473_ok : checkTreeNode 11 72 7 [0,1,0,3,6,0,0,4,5,2] [] [] t13473 = true := by
  decide +kernel
def t13472 : CertTree := (.conflictDup 1 3 8 10)
theorem t13472_ok : checkTreeNode 11 72 7 [0,1,6,3,0,0,0,4,5,2] [] [] t13472 = true := by
  decide +kernel
def t13471 : CertTree := (.conflictDup 0 2 8 10)
theorem t13471_ok : checkTreeNode 11 72 7 [6,1,0,3,0,0,0,4,5,2] [] [] t13471 = true := by
  decide +kernel
def t13470 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t13470_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,0,4,5,2] [6] [] t13470 = true := by
  decide +kernel
def t13469 : CertTree := (.dual 5 [(1,p 0xf3462904883107),(1,p 0x68a5285)] [])
theorem t13469_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,5,4,6,2] [] [] t13469 = true := by
  decide +kernel
def t13468 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13468_ok : checkTreeNode 11 72 7 [0,1,0,3,0,6,5,4,0,2] [] [] t13468 = true := by
  decide +kernel
def t13467 : CertTree := (.conflictDup 3 5 6 8)
theorem t13467_ok : checkTreeNode 11 72 7 [0,1,0,3,6,0,5,4,0,2] [] [] t13467 = true := by
  decide +kernel
def t13466 : CertTree := (.conflictDup 2 4 6 8)
theorem t13466_ok : checkTreeNode 11 72 7 [0,1,6,3,0,0,5,4,0,2] [] [] t13466 = true := by
  decide +kernel
def t13465 : CertTree := (.advance 0 2 t32037)
theorem t13465_ok : checkTreeNode 11 72 7 [6,1,0,3,0,0,5,4,0,2] [] [] t13465 = true := by
  dsimp only [t13465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32037_ok]
  decide +kernel
def t13464 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13464_ok : checkTreeNode 11 72 7 [0,1,0,3,0,0,5,4,0,2] [6] [] t13464 = true := by
  decide +kernel
def t13463 : CertTree := (.branch false t32032 [(0,t32033),(2,t32034),(4,t32035),(6,t32036)])
theorem t13463_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,4,6,2] [] [] t13463 = true := by
  dsimp only [t13463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32032_ok,t32033_ok,t32034_ok,t32035_ok,t32036_ok]
  decide +kernel
def t13462 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13462_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,6,4,0,2] [] [] t13462 = true := by
  decide +kernel
def t13461 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13461_ok : checkTreeNode 11 72 7 [0,1,0,3,6,5,0,4,0,2] [] [] t13461 = true := by
  decide +kernel
def t13460 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13460_ok : checkTreeNode 11 72 7 [0,1,6,3,0,5,0,4,0,2] [] [] t13460 = true := by
  decide +kernel
def t13459 : CertTree := (.advance 0 2 t32031)
theorem t13459_ok : checkTreeNode 11 72 7 [6,1,0,3,0,5,0,4,0,2] [] [] t13459 = true := by
  dsimp only [t13459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32031_ok]
  decide +kernel
def t13458 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13458_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,4,0,2] [6] [] t13458 = true := by
  decide +kernel
def t13457 : CertTree := (.conflictDup 3 5 8 10)
theorem t13457_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,4,6,2] [] [] t13457 = true := by
  decide +kernel
def t13456 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13456_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,6,4,0,2] [] [] t13456 = true := by
  decide +kernel
def t13455 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13455_ok : checkTreeNode 11 72 7 [0,1,0,3,5,6,0,4,0,2] [] [] t13455 = true := by
  decide +kernel
def t13454 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13454_ok : checkTreeNode 11 72 7 [0,1,6,3,5,0,0,4,0,2] [] [] t13454 = true := by
  decide +kernel
def t13453 : CertTree := (.advance 0 2 t32030)
theorem t13453_ok : checkTreeNode 11 72 7 [6,1,0,3,5,0,0,4,0,2] [] [] t13453 = true := by
  dsimp only [t13453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32030_ok]
  decide +kernel
def t13452 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13452_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,4,0,2] [6] [] t13452 = true := by
  decide +kernel
def t13451 : CertTree := (.branch false t32024 [(2,t32025),(4,t32026),(5,t32027),(6,t32028),(8,t32029)])
theorem t13451_ok : checkTreeNode 11 72 7 [5,1,0,3,0,0,0,4,0,2] [] [] t13451 = true := by
  dsimp only [t13451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32024_ok,t32025_ok,t32026_ok,t32027_ok,t32028_ok,t32029_ok]
  decide +kernel
def t4360 : CertTree := (.branch false t13470 [(0,t13471),(2,t13472),(4,t13473),(5,t13474),(6,t13475)])
theorem t4360_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,4,5,2] [] [] t4360 = true := by
  dsimp only [t4360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13470_ok,t13471_ok,t13472_ok,t13473_ok,t13474_ok,t13475_ok]
  decide +kernel
def t4359 : CertTree := (.branch false t13464 [(0,t13465),(2,t13466),(4,t13467),(5,t13468),(8,t13469)])
theorem t4359_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,5,4,0,2] [] [] t4359 = true := by
  dsimp only [t4359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13464_ok,t13465_ok,t13466_ok,t13467_ok,t13468_ok,t13469_ok]
  decide +kernel
def t4358 : CertTree := (.branch false t13458 [(0,t13459),(2,t13460),(4,t13461),(6,t13462),(8,t13463)])
theorem t4358_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,0,4,0,2] [] [] t4358 = true := by
  dsimp only [t4358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13458_ok,t13459_ok,t13460_ok,t13461_ok,t13462_ok,t13463_ok]
  decide +kernel
def t4357 : CertTree := (.branch false t13452 [(0,t13453),(2,t13454),(5,t13455),(6,t13456),(8,t13457)])
theorem t4357_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,0,4,0,2] [] [] t4357 = true := by
  dsimp only [t4357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13452_ok,t13453_ok,t13454_ok,t13455_ok,t13456_ok,t13457_ok]
  decide +kernel
def t4356 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4356_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,0,4,0,2] [] [] t4356 = true := by
  decide +kernel
def t4355 : CertTree := (.advance 0 2 t13451)
theorem t4355_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,0,4,0,2] [] [] t4355 = true := by
  dsimp only [t4355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13451_ok]
  decide +kernel
def t4354 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4354_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,4,0,2] [5] [] t4354 = true := by
  decide +kernel
def t1094 : CertTree := (.branch false t4354 [(0,t4355),(2,t4356),(4,t4357),(5,t4358),(6,t4359),(8,t4360)])
theorem t1094_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,4,0,2] [] [] t1094 = true := by
  dsimp only [t1094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4354_ok,t4355_ok,t4356_ok,t4357_ok,t4358_ok,t4359_ok,t4360_ok]
  decide +kernel
end Pure11L72
