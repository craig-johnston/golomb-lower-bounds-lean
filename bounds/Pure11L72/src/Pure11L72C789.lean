import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230147 : CertTree := (.conflictDup 2 5 7 10)
theorem t230147_ok : checkTreeNode 11 72 18 [1,10,9,7,6,8,4,17,3,2] [15] [] t230147 = true := by
  decide +kernel
def t230146 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230146_ok : checkTreeNode 11 72 18 [1,10,9,7,6,8,4,0,3,2] [17,15] [] t230146 = true := by
  decide +kernel
def t229381 : CertTree := (.branch false t230146 [(7,t230147)])
theorem t229381_ok : checkTreeNode 11 72 17 [1,10,9,7,6,8,4,0,3,2] [15] [] t229381 = true := by
  dsimp only [t229381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230146_ok,t230147_ok]
  decide +kernel
def t227461 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227461_ok : checkTreeNode 11 72 16 [1,9,0,8,6,7,4,15,3,2] [12] [] t227461 = true := by
  decide +kernel
def t227460 : CertTree := (.conflictDup 0 3 3 7)
theorem t227460_ok : checkTreeNode 11 72 16 [1,9,15,8,6,7,4,0,3,2] [12] [] t227460 = true := by
  decide +kernel
def t227459 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227459_ok : checkTreeNode 11 72 16 [1,9,0,8,6,7,4,0,3,2] [15,12] [] t227459 = true := by
  decide +kernel
def t227458 : CertTree := (.conflictDup 1 3 7 10)
theorem t227458_ok : checkTreeNode 11 72 16 [1,8,12,10,6,7,4,15,3,2] [14] [] t227458 = true := by
  decide +kernel
def t227457 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227457_ok : checkTreeNode 11 72 16 [1,8,12,10,6,7,4,0,3,2] [15,14] [] t227457 = true := by
  decide +kernel
def t227456 : CertTree := (.conflictDup 3 5 7 10)
theorem t227456_ok : checkTreeNode 11 72 16 [1,8,10,14,6,7,4,15,3,2] [12] [] t227456 = true := by
  decide +kernel
def t227455 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227455_ok : checkTreeNode 11 72 16 [1,8,10,14,6,7,4,0,3,2] [15,12] [] t227455 = true := by
  decide +kernel
def t227454 : CertTree := (.conflictDup 0 3 7 10)
theorem t227454_ok : checkTreeNode 11 72 16 [1,10,9,7,6,8,4,15,3,2] [] [] t227454 = true := by
  decide +kernel
def t227453 : CertTree := (.advance 2 4 t229381)
theorem t227453_ok : checkTreeNode 11 72 16 [1,10,9,7,6,8,4,0,3,2] [15] [] t227453 = true := by
  dsimp only [t227453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229381_ok]
  decide +kernel
def t227452 : CertTree := (.conflictDup 4 7 7 9)
theorem t227452_ok : checkTreeNode 11 72 16 [1,9,0,7,6,8,4,15,3,2] [11] [] t227452 = true := by
  decide +kernel
def t227451 : CertTree := (.conflictDup 0 3 3 7)
theorem t227451_ok : checkTreeNode 11 72 16 [1,9,15,7,6,8,4,0,3,2] [11] [] t227451 = true := by
  decide +kernel
def t227450 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227450_ok : checkTreeNode 11 72 16 [1,9,0,7,6,8,4,0,3,2] [15,11] [] t227450 = true := by
  decide +kernel
def t227449 : CertTree := (.conflictDup 2 4 7 10)
theorem t227449_ok : checkTreeNode 11 72 16 [1,9,7,13,6,8,4,15,3,2] [11] [] t227449 = true := by
  decide +kernel
def t227448 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227448_ok : checkTreeNode 11 72 16 [1,9,7,13,6,8,4,0,3,2] [15,11] [] t227448 = true := by
  decide +kernel
def t223851 : CertTree := (.branch false t227459 [(2,t227460),(7,t227461)])
theorem t223851_ok : checkTreeNode 11 72 15 [1,9,0,8,6,7,4,0,3,2] [12] [] t223851 = true := by
  dsimp only [t223851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227459_ok,t227460_ok,t227461_ok]
  decide +kernel
def t223850 : CertTree := (.conflictDup 4 7 7 9)
theorem t223850_ok : checkTreeNode 11 72 15 [1,8,12,10,6,7,4,14,3,2] [] [] t223850 = true := by
  decide +kernel
def t223849 : CertTree := (.branch false t227457 [(7,t227458)])
theorem t223849_ok : checkTreeNode 11 72 15 [1,8,12,10,6,7,4,0,3,2] [14] [] t223849 = true := by
  dsimp only [t223849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227457_ok,t227458_ok]
  decide +kernel
def t223848 : CertTree := (.conflictDup 4 7 7 9)
theorem t223848_ok : checkTreeNode 11 72 15 [1,8,0,10,6,7,4,14,3,2] [12] [] t223848 = true := by
  decide +kernel
def t223847 : CertTree := (.conflictDup 0 3 3 6)
theorem t223847_ok : checkTreeNode 11 72 15 [1,8,14,10,6,7,4,0,3,2] [12] [] t223847 = true := by
  decide +kernel
def t223846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223846_ok : checkTreeNode 11 72 15 [1,8,0,10,6,7,4,0,3,2] [14,12] [] t223846 = true := by
  decide +kernel
def t223845 : CertTree := (.conflictDup 0 3 7 10)
theorem t223845_ok : checkTreeNode 11 72 15 [1,8,10,0,6,7,4,14,3,2] [12] [] t223845 = true := by
  decide +kernel
def t223844 : CertTree := (.branch false t227455 [(7,t227456)])
theorem t223844_ok : checkTreeNode 11 72 15 [1,8,10,14,6,7,4,0,3,2] [12] [] t223844 = true := by
  dsimp only [t223844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227455_ok,t227456_ok]
  decide +kernel
def t223843 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223843_ok : checkTreeNode 11 72 15 [1,8,10,0,6,7,4,0,3,2] [14,12] [] t223843 = true := by
  decide +kernel
def t223842 : CertTree := (.branch false t227453 [(7,t227454)])
theorem t223842_ok : checkTreeNode 11 72 15 [1,10,9,7,6,8,4,0,3,2] [] [] t223842 = true := by
  dsimp only [t223842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227453_ok,t227454_ok]
  decide +kernel
def t223841 : CertTree := (.branch false t227450 [(2,t227451),(7,t227452)])
theorem t223841_ok : checkTreeNode 11 72 15 [1,9,0,7,6,8,4,0,3,2] [11] [] t223841 = true := by
  dsimp only [t223841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227450_ok,t227451_ok,t227452_ok]
  decide +kernel
def t223840 : CertTree := (.branch false t227448 [(7,t227449)])
theorem t223840_ok : checkTreeNode 11 72 15 [1,9,7,13,6,8,4,0,3,2] [11] [] t223840 = true := by
  dsimp only [t223840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227448_ok,t227449_ok]
  decide +kernel
def t215289 : CertTree := (.advance 3 5 t223851)
theorem t215289_ok : checkTreeNode 11 72 14 [1,9,0,8,6,7,4,0,3,2] [12] [] t215289 = true := by
  dsimp only [t215289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223851_ok]
  decide +kernel
def t215288 : CertTree := (.branch false t223849 [(7,t223850)])
theorem t215288_ok : checkTreeNode 11 72 14 [1,8,12,10,6,7,4,0,3,2] [] [] t215288 = true := by
  dsimp only [t215288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223849_ok,t223850_ok]
  decide +kernel
def t215287 : CertTree := (.branch false t223846 [(2,t223847),(7,t223848)])
theorem t215287_ok : checkTreeNode 11 72 14 [1,8,0,10,6,7,4,0,3,2] [12] [] t215287 = true := by
  dsimp only [t215287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223846_ok,t223847_ok,t223848_ok]
  decide +kernel
def t215286 : CertTree := (.branch false t223843 [(3,t223844),(7,t223845)])
theorem t215286_ok : checkTreeNode 11 72 14 [1,8,10,0,6,7,4,0,3,2] [12] [] t215286 = true := by
  dsimp only [t215286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223843_ok,t223844_ok,t223845_ok]
  decide +kernel
def t215285 : CertTree := (.advance 4 6 t223842)
theorem t215285_ok : checkTreeNode 11 72 14 [1,10,9,7,6,8,4,0,3,2] [] [] t215285 = true := by
  dsimp only [t215285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223842_ok]
  decide +kernel
def t215284 : CertTree := (.advance 4 6 t223841)
theorem t215284_ok : checkTreeNode 11 72 14 [1,9,0,7,6,8,4,0,3,2] [11] [] t215284 = true := by
  dsimp only [t215284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223841_ok]
  decide +kernel
def t215283 : CertTree := (.conflictDup 4 7 7 10)
theorem t215283_ok : checkTreeNode 11 72 14 [1,9,7,0,6,8,4,13,3,2] [11] [] t215283 = true := by
  decide +kernel
def t215282 : CertTree := (.advance 4 6 t223840)
theorem t215282_ok : checkTreeNode 11 72 14 [1,9,7,13,6,8,4,0,3,2] [11] [] t215282 = true := by
  dsimp only [t215282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223840_ok]
  decide +kernel
def t215281 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215281_ok : checkTreeNode 11 72 14 [1,9,7,0,6,8,4,0,3,2] [13,11] [] t215281 = true := by
  decide +kernel
def t215280 : CertTree := (.conflictDup 3 5 7 9)
theorem t215280_ok : checkTreeNode 11 72 14 [1,7,12,10,6,11,4,13,3,2] [9] [] t215280 = true := by
  decide +kernel
def t215279 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215279_ok : checkTreeNode 11 72 14 [1,7,12,10,6,11,4,0,3,2] [13,9] [] t215279 = true := by
  decide +kernel
def t197665 : CertTree := (.conflictDup 4 7 7 10)
theorem t197665_ok : checkTreeNode 11 72 13 [1,9,0,8,6,7,4,12,3,2] [] [] t197665 = true := by
  decide +kernel
def t197664 : CertTree := (.conflictDup 1 3 3 6)
theorem t197664_ok : checkTreeNode 11 72 13 [1,9,12,8,6,7,4,0,3,2] [] [] t197664 = true := by
  decide +kernel
def t197663 : CertTree := (.advance 4 6 t215289)
theorem t197663_ok : checkTreeNode 11 72 13 [1,9,0,8,6,7,4,0,3,2] [12] [] t197663 = true := by
  dsimp only [t197663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215289_ok]
  decide +kernel
def t197662 : CertTree := (.conflictDup 4 7 7 10)
theorem t197662_ok : checkTreeNode 11 72 13 [1,8,0,10,6,7,4,12,3,2] [] [] t197662 = true := by
  decide +kernel
def t197661 : CertTree := (.advance 4 6 t215288)
theorem t197661_ok : checkTreeNode 11 72 13 [1,8,12,10,6,7,4,0,3,2] [] [] t197661 = true := by
  dsimp only [t197661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215288_ok]
  decide +kernel
def t197660 : CertTree := (.advance 4 6 t215287)
theorem t197660_ok : checkTreeNode 11 72 13 [1,8,0,10,6,7,4,0,3,2] [12] [] t197660 = true := by
  dsimp only [t197660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215287_ok]
  decide +kernel
def t197659 : CertTree := (.conflictDup 4 7 7 10)
theorem t197659_ok : checkTreeNode 11 72 13 [1,8,10,0,6,7,4,12,3,2] [] [] t197659 = true := by
  decide +kernel
def t197658 : CertTree := (.conflictDup 1 3 3 5)
theorem t197658_ok : checkTreeNode 11 72 13 [1,8,10,12,6,7,4,0,3,2] [] [] t197658 = true := by
  decide +kernel
def t197657 : CertTree := (.advance 4 6 t215286)
theorem t197657_ok : checkTreeNode 11 72 13 [1,8,10,0,6,7,4,0,3,2] [12] [] t197657 = true := by
  dsimp only [t197657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215286_ok]
  decide +kernel
def t197656 : CertTree := (.advance 3 5 t215285)
theorem t197656_ok : checkTreeNode 11 72 13 [1,10,9,7,6,8,4,0,3,2] [] [] t197656 = true := by
  dsimp only [t197656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215285_ok]
  decide +kernel
def t197655 : CertTree := (.advance 3 5 t215284)
theorem t197655_ok : checkTreeNode 11 72 13 [1,9,0,7,6,8,4,0,3,2] [11] [] t197655 = true := by
  dsimp only [t197655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215284_ok]
  decide +kernel
def t197654 : CertTree := (.conflictDup 4 6 6 8)
theorem t197654_ok : checkTreeNode 11 72 13 [1,8,0,7,6,10,4,12,3,2] [11] [] t197654 = true := by
  decide +kernel
def t197653 : CertTree := (.conflictDup 1 3 4 7)
theorem t197653_ok : checkTreeNode 11 72 13 [1,8,12,7,6,10,4,0,3,2] [11] [] t197653 = true := by
  decide +kernel
def t197652 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197652_ok : checkTreeNode 11 72 13 [1,8,0,7,6,10,4,0,3,2] [12,11] [] t197652 = true := by
  decide +kernel
def t197651 : CertTree := (.conflictDup 2 4 7 10)
theorem t197651_ok : checkTreeNode 11 72 13 [1,8,10,7,6,0,4,12,3,2] [11] [] t197651 = true := by
  decide +kernel
def t197650 : CertTree := (.conflictDup 1 3 4 6)
theorem t197650_ok : checkTreeNode 11 72 13 [1,8,10,7,6,12,4,0,3,2] [11] [] t197650 = true := by
  decide +kernel
def t197649 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197649_ok : checkTreeNode 11 72 13 [1,8,10,7,6,0,4,0,3,2] [12,11] [] t197649 = true := by
  decide +kernel
def t197648 : CertTree := (.conflictDup 4 6 7 10)
theorem t197648_ok : checkTreeNode 11 72 13 [1,8,0,7,6,11,4,12,3,2] [10] [] t197648 = true := by
  decide +kernel
def t197647 : CertTree := (.conflictDup 0 3 4 7)
theorem t197647_ok : checkTreeNode 11 72 13 [1,8,12,7,6,11,4,0,3,2] [10] [] t197647 = true := by
  decide +kernel
def t197646 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197646_ok : checkTreeNode 11 72 13 [1,8,0,7,6,11,4,0,3,2] [12,10] [] t197646 = true := by
  decide +kernel
def t197645 : CertTree := (.conflictDup 1 3 6 9)
theorem t197645_ok : checkTreeNode 11 72 13 [1,8,11,7,6,0,4,12,3,2] [10] [] t197645 = true := by
  decide +kernel
def t197644 : CertTree := (.conflictDup 2 4 4 6)
theorem t197644_ok : checkTreeNode 11 72 13 [1,8,11,7,6,12,4,0,3,2] [10] [] t197644 = true := by
  decide +kernel
def t197643 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197643_ok : checkTreeNode 11 72 13 [1,8,11,7,6,0,4,0,3,2] [12,10] [] t197643 = true := by
  decide +kernel
def t197642 : CertTree := (.branch false t215281 [(3,t215282),(7,t215283)])
theorem t197642_ok : checkTreeNode 11 72 13 [1,9,7,0,6,8,4,0,3,2] [11] [] t197642 = true := by
  dsimp only [t197642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215281_ok,t215282_ok,t215283_ok]
  decide +kernel
def t197641 : CertTree := (.conflictDup 3 5 7 10)
theorem t197641_ok : checkTreeNode 11 72 13 [1,8,7,11,6,0,4,12,3,2] [10] [] t197641 = true := by
  decide +kernel
def t197640 : CertTree := (.conflictDup 0 3 5 7)
theorem t197640_ok : checkTreeNode 11 72 13 [1,8,7,11,6,12,4,0,3,2] [10] [] t197640 = true := by
  decide +kernel
def t197639 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197639_ok : checkTreeNode 11 72 13 [1,8,7,11,6,0,4,0,3,2] [12,10] [] t197639 = true := by
  decide +kernel
def t197638 : CertTree := (.conflictDup 1 3 7 10)
theorem t197638_ok : checkTreeNode 11 72 13 [1,10,7,0,6,9,4,12,3,2] [8] [] t197638 = true := by
  decide +kernel
def t197637 : CertTree := (.conflictDup 2 4 4 7)
theorem t197637_ok : checkTreeNode 11 72 13 [1,10,7,12,6,9,4,0,3,2] [8] [] t197637 = true := by
  decide +kernel
def t197636 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197636_ok : checkTreeNode 11 72 13 [1,10,7,0,6,9,4,0,3,2] [12,8] [] t197636 = true := by
  decide +kernel
def t197635 : CertTree := (.conflictDup 4 6 7 9)
theorem t197635_ok : checkTreeNode 11 72 13 [1,7,0,10,6,9,4,12,3,2] [11] [] t197635 = true := by
  decide +kernel
def t197634 : CertTree := (.conflictDup 1 3 4 7)
theorem t197634_ok : checkTreeNode 11 72 13 [1,7,12,10,6,9,4,0,3,2] [11] [] t197634 = true := by
  decide +kernel
def t197633 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197633_ok : checkTreeNode 11 72 13 [1,7,0,10,6,9,4,0,3,2] [12,11] [] t197633 = true := by
  decide +kernel
def t197632 : CertTree := (.conflictDup 1 3 7 10)
theorem t197632_ok : checkTreeNode 11 72 13 [1,7,10,0,6,9,4,12,3,2] [11] [] t197632 = true := by
  decide +kernel
def t197631 : CertTree := (.conflictDup 0 3 3 5)
theorem t197631_ok : checkTreeNode 11 72 13 [1,7,10,12,6,9,4,0,3,2] [11] [] t197631 = true := by
  decide +kernel
def t197630 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197630_ok : checkTreeNode 11 72 13 [1,7,10,0,6,9,4,0,3,2] [12,11] [] t197630 = true := by
  decide +kernel
def t197629 : CertTree := (.conflictDup 3 5 7 10)
theorem t197629_ok : checkTreeNode 11 72 13 [1,7,0,11,6,9,4,12,3,2] [10] [] t197629 = true := by
  decide +kernel
def t197628 : CertTree := (.conflictDup 1 3 4 7)
theorem t197628_ok : checkTreeNode 11 72 13 [1,7,12,11,6,9,4,0,3,2] [10] [] t197628 = true := by
  decide +kernel
def t197627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197627_ok : checkTreeNode 11 72 13 [1,7,0,11,6,9,4,0,3,2] [12,10] [] t197627 = true := by
  decide +kernel
def t197626 : CertTree := (.conflictDup 3 5 7 9)
theorem t197626_ok : checkTreeNode 11 72 13 [1,7,0,9,6,10,4,12,3,2] [11] [] t197626 = true := by
  decide +kernel
def t197625 : CertTree := (.conflictDup 0 3 4 7)
theorem t197625_ok : checkTreeNode 11 72 13 [1,7,12,9,6,10,4,0,3,2] [11] [] t197625 = true := by
  decide +kernel
def t197624 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197624_ok : checkTreeNode 11 72 13 [1,7,0,9,6,10,4,0,3,2] [12,11] [] t197624 = true := by
  decide +kernel
def t197623 : CertTree := (.conflictDup 1 3 7 10)
theorem t197623_ok : checkTreeNode 11 72 13 [1,7,10,9,6,0,4,12,3,2] [11] [] t197623 = true := by
  decide +kernel
def t197622 : CertTree := (.conflictDup 0 3 4 6)
theorem t197622_ok : checkTreeNode 11 72 13 [1,7,10,9,6,12,4,0,3,2] [11] [] t197622 = true := by
  decide +kernel
def t197621 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197621_ok : checkTreeNode 11 72 13 [1,7,10,9,6,0,4,0,3,2] [12,11] [] t197621 = true := by
  decide +kernel
def t197620 : CertTree := (.conflictDup 3 5 7 9)
theorem t197620_ok : checkTreeNode 11 72 13 [1,7,11,9,6,0,4,12,3,2] [10] [] t197620 = true := by
  decide +kernel
def t197619 : CertTree := (.conflictDup 1 3 4 6)
theorem t197619_ok : checkTreeNode 11 72 13 [1,7,11,9,6,12,4,0,3,2] [10] [] t197619 = true := by
  decide +kernel
def t197618 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197618_ok : checkTreeNode 11 72 13 [1,7,11,9,6,0,4,0,3,2] [12,10] [] t197618 = true := by
  decide +kernel
def t197617 : CertTree := (.conflictDup 3 5 7 10)
theorem t197617_ok : checkTreeNode 11 72 13 [1,7,0,11,6,10,4,12,3,2] [9] [] t197617 = true := by
  decide +kernel
def t197616 : CertTree := (.conflictDup 0 3 4 7)
theorem t197616_ok : checkTreeNode 11 72 13 [1,7,12,11,6,10,4,0,3,2] [9] [] t197616 = true := by
  decide +kernel
def t197615 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197615_ok : checkTreeNode 11 72 13 [1,7,0,11,6,10,4,0,3,2] [12,9] [] t197615 = true := by
  decide +kernel
def t197614 : CertTree := (.conflictDup 4 6 7 10)
theorem t197614_ok : checkTreeNode 11 72 13 [1,7,0,10,6,11,4,12,3,2] [9] [] t197614 = true := by
  decide +kernel
def t197613 : CertTree := (.branch false t215279 [(7,t215280)])
theorem t197613_ok : checkTreeNode 11 72 13 [1,7,12,10,6,11,4,0,3,2] [9] [] t197613 = true := by
  dsimp only [t197613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215279_ok,t215280_ok]
  decide +kernel
def t197612 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197612_ok : checkTreeNode 11 72 13 [1,7,0,10,6,11,4,0,3,2] [12,9] [] t197612 = true := by
  decide +kernel
def t197611 : CertTree := (.conflictDup 2 4 6 10)
theorem t197611_ok : checkTreeNode 11 72 13 [1,7,11,10,6,0,4,12,3,2] [9] [] t197611 = true := by
  decide +kernel
def t197610 : CertTree := (.conflictDup 3 5 5 7)
theorem t197610_ok : checkTreeNode 11 72 13 [1,7,11,10,6,12,4,0,3,2] [9] [] t197610 = true := by
  decide +kernel
def t197609 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197609_ok : checkTreeNode 11 72 13 [1,7,11,10,6,0,4,0,3,2] [12,9] [] t197609 = true := by
  decide +kernel
def t169443 : CertTree := (.branch false t197663 [(2,t197664),(7,t197665)])
theorem t169443_ok : checkTreeNode 11 72 12 [1,9,0,8,6,7,4,0,3,2] [] [] t169443 = true := by
  dsimp only [t169443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197663_ok,t197664_ok,t197665_ok]
  decide +kernel
def t169442 : CertTree := (.branch false t197660 [(2,t197661),(7,t197662)])
theorem t169442_ok : checkTreeNode 11 72 12 [1,8,0,10,6,7,4,0,3,2] [] [] t169442 = true := by
  dsimp only [t169442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197660_ok,t197661_ok,t197662_ok]
  decide +kernel
def t169441 : CertTree := (.branch false t197657 [(3,t197658),(7,t197659)])
theorem t169441_ok : checkTreeNode 11 72 12 [1,8,10,0,6,7,4,0,3,2] [] [] t169441 = true := by
  dsimp only [t169441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197657_ok,t197658_ok,t197659_ok]
  decide +kernel
def t169440 : CertTree := (.advance 5 7 t197656)
theorem t169440_ok : checkTreeNode 11 72 12 [1,10,9,7,6,8,4,0,3,2] [] [] t169440 = true := by
  dsimp only [t169440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197656_ok]
  decide +kernel
def t169439 : CertTree := (.conflictDup 4 6 7 9)
theorem t169439_ok : checkTreeNode 11 72 12 [1,9,0,7,6,8,4,11,3,2] [] [] t169439 = true := by
  decide +kernel
def t169438 : CertTree := (.conflictDup 2 4 4 7)
theorem t169438_ok : checkTreeNode 11 72 12 [1,9,11,7,6,8,4,0,3,2] [] [] t169438 = true := by
  decide +kernel
def t169437 : CertTree := (.advance 5 7 t197655)
theorem t169437_ok : checkTreeNode 11 72 12 [1,9,0,7,6,8,4,0,3,2] [11] [] t169437 = true := by
  dsimp only [t169437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197655_ok]
  decide +kernel
def t169436 : CertTree := (.conflictDup 0 3 6 9)
theorem t169436_ok : checkTreeNode 11 72 12 [1,9,8,7,6,0,4,11,3,2] [] [] t169436 = true := by
  decide +kernel
def t169435 : CertTree := (.conflictDup 2 4 5 7)
theorem t169435_ok : checkTreeNode 11 72 12 [1,9,8,7,6,11,4,0,3,2] [] [] t169435 = true := by
  decide +kernel
def t169434 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t169434_ok : checkTreeNode 11 72 12 [1,9,8,7,6,0,4,0,3,2] [11] [] t169434 = true := by
  decide +kernel
def t169433 : CertTree := (.conflictDup 4 6 7 10)
theorem t169433_ok : checkTreeNode 11 72 12 [1,8,0,7,6,10,4,11,3,2] [] [] t169433 = true := by
  decide +kernel
def t169432 : CertTree := (.conflictDup 0 3 4 7)
theorem t169432_ok : checkTreeNode 11 72 12 [1,8,11,7,6,10,4,0,3,2] [] [] t169432 = true := by
  decide +kernel
def t169431 : CertTree := (.branch false t197652 [(2,t197653),(7,t197654)])
theorem t169431_ok : checkTreeNode 11 72 12 [1,8,0,7,6,10,4,0,3,2] [11] [] t169431 = true := by
  dsimp only [t169431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197652_ok,t197653_ok,t197654_ok]
  decide +kernel
def t169430 : CertTree := (.conflictDup 1 3 6 9)
theorem t169430_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,4,11,3,2] [] [] t169430 = true := by
  decide +kernel
def t169429 : CertTree := (.conflictDup 2 4 4 6)
theorem t169429_ok : checkTreeNode 11 72 12 [1,8,10,7,6,11,4,0,3,2] [] [] t169429 = true := by
  decide +kernel
def t169428 : CertTree := (.branch false t197649 [(5,t197650),(7,t197651)])
theorem t169428_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,4,0,3,2] [11] [] t169428 = true := by
  dsimp only [t169428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197649_ok,t197650_ok,t197651_ok]
  decide +kernel
def t169427 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t169427_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,4,11,3,2] [10] [] t169427 = true := by
  decide +kernel
def t169426 : CertTree := (.branch false t197646 [(2,t197647),(7,t197648)])
theorem t169426_ok : checkTreeNode 11 72 12 [1,8,0,7,6,11,4,0,3,2] [10] [] t169426 = true := by
  dsimp only [t169426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197646_ok,t197647_ok,t197648_ok]
  decide +kernel
def t169425 : CertTree := (.branch false t197643 [(5,t197644),(7,t197645)])
theorem t169425_ok : checkTreeNode 11 72 12 [1,8,11,7,6,0,4,0,3,2] [10] [] t169425 = true := by
  dsimp only [t169425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197643_ok,t197644_ok,t197645_ok]
  decide +kernel
def t169424 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169424_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,4,0,3,2] [11,10] [] t169424 = true := by
  decide +kernel
def t169423 : CertTree := (.conflictDup 1 3 7 10)
theorem t169423_ok : checkTreeNode 11 72 12 [1,9,7,0,6,8,4,11,3,2] [] [] t169423 = true := by
  decide +kernel
def t169422 : CertTree := (.conflictDup 2 4 4 7)
theorem t169422_ok : checkTreeNode 11 72 12 [1,9,7,11,6,8,4,0,3,2] [] [] t169422 = true := by
  decide +kernel
def t169421 : CertTree := (.advance 5 7 t197642)
theorem t169421_ok : checkTreeNode 11 72 12 [1,9,7,0,6,8,4,0,3,2] [11] [] t169421 = true := by
  dsimp only [t169421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197642_ok]
  decide +kernel
def t169420 : CertTree := (.conflictDup 1 3 7 10)
theorem t169420_ok : checkTreeNode 11 72 12 [1,9,7,8,6,0,4,11,3,2] [] [] t169420 = true := by
  decide +kernel
def t169419 : CertTree := (.conflictDup 2 4 5 7)
theorem t169419_ok : checkTreeNode 11 72 12 [1,9,7,8,6,11,4,0,3,2] [] [] t169419 = true := by
  decide +kernel
def t169418 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t169418_ok : checkTreeNode 11 72 12 [1,9,7,8,6,0,4,0,3,2] [11] [] t169418 = true := by
  decide +kernel
def t169417 : CertTree := (.conflictDup 0 3 7 10)
theorem t169417_ok : checkTreeNode 11 72 12 [1,8,7,0,6,0,4,11,3,2] [10] [] t169417 = true := by
  decide +kernel
def t169416 : CertTree := (.conflictDup 1 3 5 7)
theorem t169416_ok : checkTreeNode 11 72 12 [1,8,7,0,6,11,4,0,3,2] [10] [] t169416 = true := by
  decide +kernel
def t169415 : CertTree := (.branch false t197639 [(5,t197640),(7,t197641)])
theorem t169415_ok : checkTreeNode 11 72 12 [1,8,7,11,6,0,4,0,3,2] [10] [] t169415 = true := by
  dsimp only [t169415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197639_ok,t197640_ok,t197641_ok]
  decide +kernel
def t169414 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169414_ok : checkTreeNode 11 72 12 [1,8,7,0,6,0,4,0,3,2] [11,10] [] t169414 = true := by
  decide +kernel
def t169413 : CertTree := (.branch false t197636 [(3,t197637),(7,t197638)])
theorem t169413_ok : checkTreeNode 11 72 12 [1,10,7,0,6,9,4,0,3,2] [8] [] t169413 = true := by
  dsimp only [t169413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197636_ok,t197637_ok,t197638_ok]
  decide +kernel
def t169412 : CertTree := (.conflictDup 3 5 7 10)
theorem t169412_ok : checkTreeNode 11 72 12 [1,7,0,10,6,9,4,11,3,2] [] [] t169412 = true := by
  decide +kernel
def t169411 : CertTree := (.conflictDup 0 3 4 7)
theorem t169411_ok : checkTreeNode 11 72 12 [1,7,11,10,6,9,4,0,3,2] [] [] t169411 = true := by
  decide +kernel
def t169410 : CertTree := (.branch false t197633 [(2,t197634),(7,t197635)])
theorem t169410_ok : checkTreeNode 11 72 12 [1,7,0,10,6,9,4,0,3,2] [11] [] t169410 = true := by
  dsimp only [t169410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197633_ok,t197634_ok,t197635_ok]
  decide +kernel
def t169409 : CertTree := (.conflictDup 0 3 6 9)
theorem t169409_ok : checkTreeNode 11 72 12 [1,7,10,0,6,9,4,11,3,2] [] [] t169409 = true := by
  decide +kernel
def t169408 : CertTree := (.conflictDup 1 3 3 5)
theorem t169408_ok : checkTreeNode 11 72 12 [1,7,10,11,6,9,4,0,3,2] [] [] t169408 = true := by
  decide +kernel
def t169407 : CertTree := (.branch false t197630 [(3,t197631),(7,t197632)])
theorem t169407_ok : checkTreeNode 11 72 12 [1,7,10,0,6,9,4,0,3,2] [11] [] t169407 = true := by
  dsimp only [t169407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197630_ok,t197631_ok,t197632_ok]
  decide +kernel
def t169406 : CertTree := (.conflictDup 4 6 6 8)
theorem t169406_ok : checkTreeNode 11 72 12 [1,7,0,0,6,9,4,11,3,2] [10] [] t169406 = true := by
  decide +kernel
def t169405 : CertTree := (.branch false t197627 [(2,t197628),(7,t197629)])
theorem t169405_ok : checkTreeNode 11 72 12 [1,7,0,11,6,9,4,0,3,2] [10] [] t169405 = true := by
  dsimp only [t169405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197627_ok,t197628_ok,t197629_ok]
  decide +kernel
def t169404 : CertTree := (.conflictDup 0 3 4 7)
theorem t169404_ok : checkTreeNode 11 72 12 [1,7,11,0,6,9,4,0,3,2] [10] [] t169404 = true := by
  decide +kernel
def t169403 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t169403_ok : checkTreeNode 11 72 12 [1,7,0,0,6,9,4,0,3,2] [11,10] [] t169403 = true := by
  decide +kernel
def t169402 : CertTree := (.conflictDup 4 6 7 10)
theorem t169402_ok : checkTreeNode 11 72 12 [1,7,0,9,6,10,4,11,3,2] [] [] t169402 = true := by
  decide +kernel
def t169401 : CertTree := (.conflictDup 2 4 4 7)
theorem t169401_ok : checkTreeNode 11 72 12 [1,7,11,9,6,10,4,0,3,2] [] [] t169401 = true := by
  decide +kernel
def t169400 : CertTree := (.branch false t197624 [(2,t197625),(7,t197626)])
theorem t169400_ok : checkTreeNode 11 72 12 [1,7,0,9,6,10,4,0,3,2] [11] [] t169400 = true := by
  dsimp only [t169400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197624_ok,t197625_ok,t197626_ok]
  decide +kernel
def t169399 : CertTree := (.conflictDup 0 3 6 9)
theorem t169399_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,4,11,3,2] [] [] t169399 = true := by
  decide +kernel
def t169398 : CertTree := (.conflictDup 3 5 5 7)
theorem t169398_ok : checkTreeNode 11 72 12 [1,7,10,9,6,11,4,0,3,2] [] [] t169398 = true := by
  decide +kernel
def t169397 : CertTree := (.branch false t197621 [(5,t197622),(7,t197623)])
theorem t169397_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,4,0,3,2] [11] [] t169397 = true := by
  dsimp only [t169397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197621_ok,t197622_ok,t197623_ok]
  decide +kernel
def t169396 : CertTree := (.conflictDup 3 5 6 8)
theorem t169396_ok : checkTreeNode 11 72 12 [1,7,0,9,6,0,4,11,3,2] [10] [] t169396 = true := by
  decide +kernel
def t169395 : CertTree := (.conflictDup 3 5 5 7)
theorem t169395_ok : checkTreeNode 11 72 12 [1,7,0,9,6,11,4,0,3,2] [10] [] t169395 = true := by
  decide +kernel
def t169394 : CertTree := (.branch false t197618 [(5,t197619),(7,t197620)])
theorem t169394_ok : checkTreeNode 11 72 12 [1,7,11,9,6,0,4,0,3,2] [10] [] t169394 = true := by
  dsimp only [t169394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197618_ok,t197619_ok,t197620_ok]
  decide +kernel
def t169393 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169393_ok : checkTreeNode 11 72 12 [1,7,0,9,6,0,4,0,3,2] [11,10] [] t169393 = true := by
  decide +kernel
def t169392 : CertTree := (.conflictDup 1 3 7 10)
theorem t169392_ok : checkTreeNode 11 72 12 [1,7,9,0,6,0,4,11,3,2] [10] [] t169392 = true := by
  decide +kernel
def t169391 : CertTree := (.conflictDup 0 3 4 6)
theorem t169391_ok : checkTreeNode 11 72 12 [1,7,9,0,6,11,4,0,3,2] [10] [] t169391 = true := by
  decide +kernel
def t169390 : CertTree := (.conflictDup 0 3 3 5)
theorem t169390_ok : checkTreeNode 11 72 12 [1,7,9,11,6,0,4,0,3,2] [10] [] t169390 = true := by
  decide +kernel
def t169389 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169389_ok : checkTreeNode 11 72 12 [1,7,9,0,6,0,4,0,3,2] [11,10] [] t169389 = true := by
  decide +kernel
def t169388 : CertTree := (.conflictDup 4 6 7 10)
theorem t169388_ok : checkTreeNode 11 72 12 [1,7,0,0,6,10,4,11,3,2] [9] [] t169388 = true := by
  decide +kernel
def t169387 : CertTree := (.branch false t197615 [(2,t197616),(7,t197617)])
theorem t169387_ok : checkTreeNode 11 72 12 [1,7,0,11,6,10,4,0,3,2] [9] [] t169387 = true := by
  dsimp only [t169387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197615_ok,t197616_ok,t197617_ok]
  decide +kernel
def t169386 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t169386_ok : checkTreeNode 11 72 12 [1,7,11,0,6,10,4,0,3,2] [9] [] t169386 = true := by
  decide +kernel
def t169385 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t169385_ok : checkTreeNode 11 72 12 [1,7,0,0,6,10,4,0,3,2] [11,9] [] t169385 = true := by
  decide +kernel
def t169384 : CertTree := (.conflictDup 3 5 7 10)
theorem t169384_ok : checkTreeNode 11 72 12 [1,7,0,10,6,0,4,11,3,2] [9] [] t169384 = true := by
  decide +kernel
def t169383 : CertTree := (.branch false t197612 [(2,t197613),(7,t197614)])
theorem t169383_ok : checkTreeNode 11 72 12 [1,7,0,10,6,11,4,0,3,2] [9] [] t169383 = true := by
  dsimp only [t169383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197612_ok,t197613_ok,t197614_ok]
  decide +kernel
def t169382 : CertTree := (.branch false t197609 [(5,t197610),(7,t197611)])
theorem t169382_ok : checkTreeNode 11 72 12 [1,7,11,10,6,0,4,0,3,2] [9] [] t169382 = true := by
  dsimp only [t169382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197609_ok,t197610_ok,t197611_ok]
  decide +kernel
def t169381 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169381_ok : checkTreeNode 11 72 12 [1,7,0,10,6,0,4,0,3,2] [11,9] [] t169381 = true := by
  decide +kernel
def t169380 : CertTree := (.conflictDup 0 3 6 9)
theorem t169380_ok : checkTreeNode 11 72 12 [1,7,10,0,6,0,4,11,3,2] [9] [] t169380 = true := by
  decide +kernel
def t169379 : CertTree := (.conflictDup 1 3 4 6)
theorem t169379_ok : checkTreeNode 11 72 12 [1,7,10,0,6,11,4,0,3,2] [9] [] t169379 = true := by
  decide +kernel
def t169378 : CertTree := (.conflictDup 1 3 3 5)
theorem t169378_ok : checkTreeNode 11 72 12 [1,7,10,11,6,0,4,0,3,2] [9] [] t169378 = true := by
  decide +kernel
def t169377 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169377_ok : checkTreeNode 11 72 12 [1,7,10,0,6,0,4,0,3,2] [11,9] [] t169377 = true := by
  decide +kernel
def t132683 : CertTree := (.advance 5 7 t169443)
theorem t132683_ok : checkTreeNode 11 72 11 [1,9,0,8,6,7,4,0,3,2] [] [] t132683 = true := by
  dsimp only [t132683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169443_ok]
  decide +kernel
def t132682 : CertTree := (.conflictDup 4 6 7 9)
theorem t132682_ok : checkTreeNode 11 72 11 [1,8,0,0,6,7,4,10,3,2] [] [] t132682 = true := by
  decide +kernel
def t132681 : CertTree := (.advance 5 7 t169442)
theorem t132681_ok : checkTreeNode 11 72 11 [1,8,0,10,6,7,4,0,3,2] [] [] t132681 = true := by
  dsimp only [t132681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169442_ok]
  decide +kernel
def t132680 : CertTree := (.advance 5 7 t169441)
theorem t132680_ok : checkTreeNode 11 72 11 [1,8,10,0,6,7,4,0,3,2] [] [] t132680 = true := by
  dsimp only [t132680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169441_ok]
  decide +kernel
def t132679 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6)] [])
theorem t132679_ok : checkTreeNode 11 72 11 [1,8,0,0,6,7,4,0,3,2] [10] [] t132679 = true := by
  decide +kernel
def t132678 : CertTree := (.conflictDup 3 5 7 9)
theorem t132678_ok : checkTreeNode 11 72 11 [1,0,9,7,6,8,4,10,3,2] [] [] t132678 = true := by
  decide +kernel
def t132677 : CertTree := (.advance 0 2 t169440)
theorem t132677_ok : checkTreeNode 11 72 11 [1,10,9,7,6,8,4,0,3,2] [] [] t132677 = true := by
  dsimp only [t132677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169440_ok]
  decide +kernel
def t132676 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132676_ok : checkTreeNode 11 72 11 [1,0,9,7,6,8,4,0,3,2] [10] [] t132676 = true := by
  decide +kernel
def t132675 : CertTree := (.branch false t169437 [(2,t169438),(7,t169439)])
theorem t132675_ok : checkTreeNode 11 72 11 [1,9,0,7,6,8,4,0,3,2] [] [] t132675 = true := by
  dsimp only [t132675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169437_ok,t169438_ok,t169439_ok]
  decide +kernel
def t132674 : CertTree := (.branch false t169434 [(5,t169435),(7,t169436)])
theorem t132674_ok : checkTreeNode 11 72 11 [1,9,8,7,6,0,4,0,3,2] [] [] t132674 = true := by
  dsimp only [t132674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169434_ok,t169435_ok,t169436_ok]
  decide +kernel
def t132673 : CertTree := (.conflictDup 3 5 7 9)
theorem t132673_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,4,10,3,2] [] [] t132673 = true := by
  decide +kernel
def t132672 : CertTree := (.branch false t169431 [(2,t169432),(7,t169433)])
theorem t132672_ok : checkTreeNode 11 72 11 [1,8,0,7,6,10,4,0,3,2] [] [] t132672 = true := by
  dsimp only [t132672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169431_ok,t169432_ok,t169433_ok]
  decide +kernel
def t132671 : CertTree := (.branch false t169428 [(5,t169429),(7,t169430)])
theorem t132671_ok : checkTreeNode 11 72 11 [1,8,10,7,6,0,4,0,3,2] [] [] t132671 = true := by
  dsimp only [t132671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169428_ok,t169429_ok,t169430_ok]
  decide +kernel
def t132670 : CertTree := (.branch false t169424 [(2,t169425),(5,t169426),(7,t169427)])
theorem t132670_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,4,0,3,2] [10] [] t132670 = true := by
  dsimp only [t132670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169424_ok,t169425_ok,t169426_ok,t169427_ok]
  decide +kernel
def t132669 : CertTree := (.conflictDup 3 5 7 10)
theorem t132669_ok : checkTreeNode 11 72 11 [1,0,7,9,6,8,4,10,3,2] [] [] t132669 = true := by
  decide +kernel
def t132668 : CertTree := (.conflictDup 0 3 4 7)
theorem t132668_ok : checkTreeNode 11 72 11 [1,10,7,9,6,8,4,0,3,2] [] [] t132668 = true := by
  decide +kernel
def t132667 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t132667_ok : checkTreeNode 11 72 11 [1,0,7,9,6,8,4,0,3,2] [10] [] t132667 = true := by
  decide +kernel
def t132666 : CertTree := (.branch false t169421 [(3,t169422),(7,t169423)])
theorem t132666_ok : checkTreeNode 11 72 11 [1,9,7,0,6,8,4,0,3,2] [] [] t132666 = true := by
  dsimp only [t132666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169421_ok,t169422_ok,t169423_ok]
  decide +kernel
def t132665 : CertTree := (.conflictDup 4 6 6 8)
theorem t132665_ok : checkTreeNode 11 72 11 [1,0,7,0,6,8,4,10,3,2] [9] [] t132665 = true := by
  decide +kernel
def t132664 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t132664_ok : checkTreeNode 11 72 11 [1,0,7,10,6,8,4,0,3,2] [9] [] t132664 = true := by
  decide +kernel
def t132663 : CertTree := (.conflictDup 0 3 4 7)
theorem t132663_ok : checkTreeNode 11 72 11 [1,10,7,0,6,8,4,0,3,2] [9] [] t132663 = true := by
  decide +kernel
def t132662 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132662_ok : checkTreeNode 11 72 11 [1,0,7,0,6,8,4,0,3,2] [10,9] [] t132662 = true := by
  decide +kernel
def t132661 : CertTree := (.branch false t169418 [(5,t169419),(7,t169420)])
theorem t132661_ok : checkTreeNode 11 72 11 [1,9,7,8,6,0,4,0,3,2] [] [] t132661 = true := by
  dsimp only [t132661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169418_ok,t169419_ok,t169420_ok]
  decide +kernel
def t132660 : CertTree := (.conflictDup 1 3 7 10)
theorem t132660_ok : checkTreeNode 11 72 11 [1,8,7,0,6,0,4,10,3,2] [] [] t132660 = true := by
  decide +kernel
def t132659 : CertTree := (.conflictDup 0 3 4 6)
theorem t132659_ok : checkTreeNode 11 72 11 [1,8,7,0,6,10,4,0,3,2] [] [] t132659 = true := by
  decide +kernel
def t132658 : CertTree := (.conflictDup 0 3 3 5)
theorem t132658_ok : checkTreeNode 11 72 11 [1,8,7,10,6,0,4,0,3,2] [] [] t132658 = true := by
  decide +kernel
def t132657 : CertTree := (.branch false t169414 [(3,t169415),(5,t169416),(7,t169417)])
theorem t132657_ok : checkTreeNode 11 72 11 [1,8,7,0,6,0,4,0,3,2] [10] [] t132657 = true := by
  dsimp only [t132657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169414_ok,t169415_ok,t169416_ok,t169417_ok]
  decide +kernel
def t132656 : CertTree := (.conflictDup 4 6 7 10)
theorem t132656_ok : checkTreeNode 11 72 11 [1,0,7,0,6,9,4,10,3,2] [8] [] t132656 = true := by
  decide +kernel
def t132655 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t132655_ok : checkTreeNode 11 72 11 [1,0,7,10,6,9,4,0,3,2] [8] [] t132655 = true := by
  decide +kernel
def t132654 : CertTree := (.advance 0 2 t169413)
theorem t132654_ok : checkTreeNode 11 72 11 [1,10,7,0,6,9,4,0,3,2] [8] [] t132654 = true := by
  dsimp only [t132654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169413_ok]
  decide +kernel
def t132653 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132653_ok : checkTreeNode 11 72 11 [1,0,7,0,6,9,4,0,3,2] [10,8] [] t132653 = true := by
  decide +kernel
def t132652 : CertTree := (.conflictDup 5 7 7 10)
theorem t132652_ok : checkTreeNode 11 72 11 [1,7,0,0,6,10,4,9,3,2] [] [] t132652 = true := by
  decide +kernel
def t132651 : CertTree := (.conflictDup 3 5 6 9)
theorem t132651_ok : checkTreeNode 11 72 11 [1,7,0,10,6,0,4,9,3,2] [] [] t132651 = true := by
  decide +kernel
def t132650 : CertTree := (.conflictDup 0 3 6 10)
theorem t132650_ok : checkTreeNode 11 72 11 [1,7,10,0,6,0,4,9,3,2] [] [] t132650 = true := by
  decide +kernel
def t132649 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132649_ok : checkTreeNode 11 72 11 [1,7,0,0,6,0,4,9,3,2] [10] [] t132649 = true := by
  decide +kernel
def t132648 : CertTree := (.conflictDup 4 6 7 10)
theorem t132648_ok : checkTreeNode 11 72 11 [1,7,0,0,6,9,4,10,3,2] [] [] t132648 = true := by
  decide +kernel
def t132647 : CertTree := (.branch false t169410 [(2,t169411),(7,t169412)])
theorem t132647_ok : checkTreeNode 11 72 11 [1,7,0,10,6,9,4,0,3,2] [] [] t132647 = true := by
  dsimp only [t132647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169410_ok,t169411_ok,t169412_ok]
  decide +kernel
def t132646 : CertTree := (.branch false t169407 [(3,t169408),(7,t169409)])
theorem t132646_ok : checkTreeNode 11 72 11 [1,7,10,0,6,9,4,0,3,2] [] [] t132646 = true := by
  dsimp only [t132646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169407_ok,t169408_ok,t169409_ok]
  decide +kernel
def t132645 : CertTree := (.branch false t169403 [(2,t169404),(3,t169405),(7,t169406)])
theorem t132645_ok : checkTreeNode 11 72 11 [1,7,0,0,6,9,4,0,3,2] [10] [] t132645 = true := by
  dsimp only [t132645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169403_ok,t169404_ok,t169405_ok,t169406_ok]
  decide +kernel
def t132644 : CertTree := (.conflictDup 3 5 7 10)
theorem t132644_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,4,10,3,2] [] [] t132644 = true := by
  decide +kernel
def t132643 : CertTree := (.branch false t169400 [(2,t169401),(7,t169402)])
theorem t132643_ok : checkTreeNode 11 72 11 [1,7,0,9,6,10,4,0,3,2] [] [] t132643 = true := by
  dsimp only [t132643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169400_ok,t169401_ok,t169402_ok]
  decide +kernel
def t132642 : CertTree := (.branch false t169397 [(5,t169398),(7,t169399)])
theorem t132642_ok : checkTreeNode 11 72 11 [1,7,10,9,6,0,4,0,3,2] [] [] t132642 = true := by
  dsimp only [t132642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169397_ok,t169398_ok,t169399_ok]
  decide +kernel
def t132641 : CertTree := (.branch false t169393 [(2,t169394),(5,t169395),(7,t169396)])
theorem t132641_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,4,0,3,2] [10] [] t132641 = true := by
  dsimp only [t132641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169393_ok,t169394_ok,t169395_ok,t169396_ok]
  decide +kernel
def t132640 : CertTree := (.conflictDup 0 3 6 9)
theorem t132640_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,4,10,3,2] [] [] t132640 = true := by
  decide +kernel
def t132639 : CertTree := (.conflictDup 1 3 4 6)
theorem t132639_ok : checkTreeNode 11 72 11 [1,7,9,0,6,10,4,0,3,2] [] [] t132639 = true := by
  decide +kernel
def t132638 : CertTree := (.conflictDup 1 3 3 5)
theorem t132638_ok : checkTreeNode 11 72 11 [1,7,9,10,6,0,4,0,3,2] [] [] t132638 = true := by
  decide +kernel
def t132637 : CertTree := (.branch false t169389 [(3,t169390),(5,t169391),(7,t169392)])
theorem t132637_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,4,0,3,2] [10] [] t132637 = true := by
  dsimp only [t132637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169389_ok,t169390_ok,t169391_ok,t169392_ok]
  decide +kernel
def t132636 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t132636_ok : checkTreeNode 11 72 11 [1,7,0,0,6,0,4,10,3,2] [9] [] t132636 = true := by
  decide +kernel
def t132635 : CertTree := (.branch false t169385 [(2,t169386),(3,t169387),(7,t169388)])
theorem t132635_ok : checkTreeNode 11 72 11 [1,7,0,0,6,10,4,0,3,2] [9] [] t132635 = true := by
  dsimp only [t132635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169385_ok,t169386_ok,t169387_ok,t169388_ok]
  decide +kernel
def t132634 : CertTree := (.branch false t169381 [(2,t169382),(5,t169383),(7,t169384)])
theorem t132634_ok : checkTreeNode 11 72 11 [1,7,0,10,6,0,4,0,3,2] [9] [] t132634 = true := by
  dsimp only [t132634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169381_ok,t169382_ok,t169383_ok,t169384_ok]
  decide +kernel
def t132633 : CertTree := (.branch false t169377 [(3,t169378),(5,t169379),(7,t169380)])
theorem t132633_ok : checkTreeNode 11 72 11 [1,7,10,0,6,0,4,0,3,2] [9] [] t132633 = true := by
  dsimp only [t132633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169377_ok,t169378_ok,t169379_ok,t169380_ok]
  decide +kernel
def t132632 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132632_ok : checkTreeNode 11 72 11 [1,7,0,0,6,0,4,0,3,2] [10,9] [] t132632 = true := by
  decide +kernel
def t92922 : CertTree := (.conflictDup 3 5 7 10)
theorem t92922_ok : checkTreeNode 11 72 10 [1,0,0,8,6,7,4,9,3,2] [] [] t92922 = true := by
  decide +kernel
def t92921 : CertTree := (.conflictDup 2 4 4 7)
theorem t92921_ok : checkTreeNode 11 72 10 [1,0,9,8,6,7,4,0,3,2] [] [] t92921 = true := by
  decide +kernel
def t92920 : CertTree := (.advance 0 2 t132683)
theorem t92920_ok : checkTreeNode 11 72 10 [1,9,0,8,6,7,4,0,3,2] [] [] t92920 = true := by
  dsimp only [t92920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132683_ok]
  decide +kernel
def t92919 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t92919_ok : checkTreeNode 11 72 10 [1,0,0,8,6,7,4,0,3,2] [9] [] t92919 = true := by
  decide +kernel
def t92918 : CertTree := (.conflictDup 4 6 6 8)
theorem t92918_ok : checkTreeNode 11 72 10 [1,0,8,0,6,7,4,9,3,2] [] [] t92918 = true := by
  decide +kernel
def t92917 : CertTree := (.conflictDup 2 4 4 7)
theorem t92917_ok : checkTreeNode 11 72 10 [1,0,8,9,6,7,4,0,3,2] [] [] t92917 = true := by
  decide +kernel
def t92916 : CertTree := (.conflictDup 1 3 4 7)
theorem t92916_ok : checkTreeNode 11 72 10 [1,9,8,0,6,7,4,0,3,2] [] [] t92916 = true := by
  decide +kernel
def t92915 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t92915_ok : checkTreeNode 11 72 10 [1,0,8,0,6,7,4,0,3,2] [9] [] t92915 = true := by
  decide +kernel
def t92914 : CertTree := (.branch false t132679 [(2,t132680),(3,t132681),(7,t132682)])
theorem t92914_ok : checkTreeNode 11 72 10 [1,8,0,0,6,7,4,0,3,2] [] [] t92914 = true := by
  dsimp only [t92914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132679_ok,t132680_ok,t132681_ok,t132682_ok]
  decide +kernel
def t92913 : CertTree := (.conflictDup 4 6 7 10)
theorem t92913_ok : checkTreeNode 11 72 10 [1,0,0,7,6,8,4,9,3,2] [] [] t92913 = true := by
  decide +kernel
def t92912 : CertTree := (.branch false t132676 [(1,t132677),(7,t132678)])
theorem t92912_ok : checkTreeNode 11 72 10 [1,0,9,7,6,8,4,0,3,2] [] [] t92912 = true := by
  dsimp only [t92912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132676_ok,t132677_ok,t132678_ok]
  decide +kernel
def t92911 : CertTree := (.advance 0 2 t132675)
theorem t92911_ok : checkTreeNode 11 72 10 [1,9,0,7,6,8,4,0,3,2] [] [] t92911 = true := by
  dsimp only [t92911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132675_ok]
  decide +kernel
def t92910 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t92910_ok : checkTreeNode 11 72 10 [1,0,0,7,6,8,4,0,3,2] [9] [] t92910 = true := by
  decide +kernel
def t92909 : CertTree := (.conflictDup 3 5 6 8)
theorem t92909_ok : checkTreeNode 11 72 10 [1,0,8,7,6,0,4,9,3,2] [] [] t92909 = true := by
  decide +kernel
def t92908 : CertTree := (.conflictDup 3 5 5 7)
theorem t92908_ok : checkTreeNode 11 72 10 [1,0,8,7,6,9,4,0,3,2] [] [] t92908 = true := by
  decide +kernel
def t92907 : CertTree := (.advance 0 2 t132674)
theorem t92907_ok : checkTreeNode 11 72 10 [1,9,8,7,6,0,4,0,3,2] [] [] t92907 = true := by
  dsimp only [t92907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132674_ok]
  decide +kernel
def t92906 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92906_ok : checkTreeNode 11 72 10 [1,0,8,7,6,0,4,0,3,2] [9] [] t92906 = true := by
  decide +kernel
def t92905 : CertTree := (.branch false t132670 [(2,t132671),(5,t132672),(7,t132673)])
theorem t92905_ok : checkTreeNode 11 72 10 [1,8,0,7,6,0,4,0,3,2] [] [] t92905 = true := by
  dsimp only [t92905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132670_ok,t132671_ok,t132672_ok,t132673_ok]
  decide +kernel
def t92904 : CertTree := (.conflictDup 5 7 7 10)
theorem t92904_ok : checkTreeNode 11 72 10 [1,0,7,0,6,9,4,8,3,2] [] [] t92904 = true := by
  decide +kernel
def t92903 : CertTree := (.conflictDup 3 5 6 9)
theorem t92903_ok : checkTreeNode 11 72 10 [1,0,7,9,6,0,4,8,3,2] [] [] t92903 = true := by
  decide +kernel
def t92902 : CertTree := (.conflictDup 0 3 6 10)
theorem t92902_ok : checkTreeNode 11 72 10 [1,9,7,0,6,0,4,8,3,2] [] [] t92902 = true := by
  decide +kernel
def t92901 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92901_ok : checkTreeNode 11 72 10 [1,0,7,0,6,0,4,8,3,2] [9] [] t92901 = true := by
  decide +kernel
def t92900 : CertTree := (.conflictDup 4 6 7 10)
theorem t92900_ok : checkTreeNode 11 72 10 [1,0,7,0,6,8,4,9,3,2] [] [] t92900 = true := by
  decide +kernel
def t92899 : CertTree := (.branch false t132667 [(1,t132668),(7,t132669)])
theorem t92899_ok : checkTreeNode 11 72 10 [1,0,7,9,6,8,4,0,3,2] [] [] t92899 = true := by
  dsimp only [t92899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132667_ok,t132668_ok,t132669_ok]
  decide +kernel
def t92898 : CertTree := (.advance 0 2 t132666)
theorem t92898_ok : checkTreeNode 11 72 10 [1,9,7,0,6,8,4,0,3,2] [] [] t92898 = true := by
  dsimp only [t92898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132666_ok]
  decide +kernel
def t92897 : CertTree := (.branch false t132662 [(1,t132663),(3,t132664),(7,t132665)])
theorem t92897_ok : checkTreeNode 11 72 10 [1,0,7,0,6,8,4,0,3,2] [9] [] t92897 = true := by
  dsimp only [t92897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132662_ok,t132663_ok,t132664_ok,t132665_ok]
  decide +kernel
def t92896 : CertTree := (.conflictDup 3 5 7 10)
theorem t92896_ok : checkTreeNode 11 72 10 [1,0,7,8,6,0,4,9,3,2] [] [] t92896 = true := by
  decide +kernel
def t92895 : CertTree := (.conflictDup 2 4 4 6)
theorem t92895_ok : checkTreeNode 11 72 10 [1,0,7,8,6,9,4,0,3,2] [] [] t92895 = true := by
  decide +kernel
def t92894 : CertTree := (.advance 0 2 t132661)
theorem t92894_ok : checkTreeNode 11 72 10 [1,9,7,8,6,0,4,0,3,2] [] [] t92894 = true := by
  dsimp only [t92894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132661_ok]
  decide +kernel
def t92893 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92893_ok : checkTreeNode 11 72 10 [1,0,7,8,6,0,4,0,3,2] [9] [] t92893 = true := by
  decide +kernel
def t92892 : CertTree := (.branch false t132657 [(3,t132658),(5,t132659),(7,t132660)])
theorem t92892_ok : checkTreeNode 11 72 10 [1,8,7,0,6,0,4,0,3,2] [] [] t92892 = true := by
  dsimp only [t92892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132657_ok,t132658_ok,t132659_ok,t132660_ok]
  decide +kernel
def t92891 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92891_ok : checkTreeNode 11 72 10 [1,0,7,0,6,0,4,9,3,2] [8] [] t92891 = true := by
  decide +kernel
def t92890 : CertTree := (.branch false t132653 [(1,t132654),(3,t132655),(7,t132656)])
theorem t92890_ok : checkTreeNode 11 72 10 [1,0,7,0,6,9,4,0,3,2] [8] [] t92890 = true := by
  dsimp only [t92890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132653_ok,t132654_ok,t132655_ok,t132656_ok]
  decide +kernel
def t92889 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92889_ok : checkTreeNode 11 72 10 [1,0,7,9,6,0,4,0,3,2] [8] [] t92889 = true := by
  decide +kernel
def t92888 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc5162906),(3333,p 0x63182108)] [])
theorem t92888_ok : checkTreeNode 11 72 10 [1,9,7,0,6,0,4,0,3,2] [8] [] t92888 = true := by
  decide +kernel
def t92887 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92887_ok : checkTreeNode 11 72 10 [1,0,7,0,6,0,4,0,3,2] [9,8] [] t92887 = true := by
  decide +kernel
def t92886 : CertTree := (.branch false t132649 [(2,t132650),(3,t132651),(5,t132652)])
theorem t92886_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,4,9,3,2] [] [] t92886 = true := by
  dsimp only [t92886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132649_ok,t132650_ok,t132651_ok,t132652_ok]
  decide +kernel
def t92885 : CertTree := (.branch false t132645 [(2,t132646),(3,t132647),(7,t132648)])
theorem t92885_ok : checkTreeNode 11 72 10 [1,7,0,0,6,9,4,0,3,2] [] [] t92885 = true := by
  dsimp only [t92885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132645_ok,t132646_ok,t132647_ok,t132648_ok]
  decide +kernel
def t92884 : CertTree := (.branch false t132641 [(2,t132642),(5,t132643),(7,t132644)])
theorem t92884_ok : checkTreeNode 11 72 10 [1,7,0,9,6,0,4,0,3,2] [] [] t92884 = true := by
  dsimp only [t92884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132641_ok,t132642_ok,t132643_ok,t132644_ok]
  decide +kernel
def t92883 : CertTree := (.branch false t132637 [(3,t132638),(5,t132639),(7,t132640)])
theorem t92883_ok : checkTreeNode 11 72 10 [1,7,9,0,6,0,4,0,3,2] [] [] t92883 = true := by
  dsimp only [t92883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132637_ok,t132638_ok,t132639_ok,t132640_ok]
  decide +kernel
def t92882 : CertTree := (.branch false t132632 [(2,t132633),(3,t132634),(5,t132635),(7,t132636)])
theorem t92882_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,4,0,3,2] [9] [] t92882 = true := by
  dsimp only [t92882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132632_ok,t132633_ok,t132634_ok,t132635_ok,t132636_ok]
  decide +kernel
def t56164 : CertTree := (.conflictDup 4 6 7 10)
theorem t56164_ok : checkTreeNode 11 72 9 [1,0,0,0,6,7,4,8,3,2] [] [] t56164 = true := by
  decide +kernel
def t56163 : CertTree := (.branch false t92919 [(1,t92920),(2,t92921),(7,t92922)])
theorem t56163_ok : checkTreeNode 11 72 9 [1,0,0,8,6,7,4,0,3,2] [] [] t56163 = true := by
  dsimp only [t56163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92919_ok,t92920_ok,t92921_ok,t92922_ok]
  decide +kernel
def t56162 : CertTree := (.branch false t92915 [(1,t92916),(3,t92917),(7,t92918)])
theorem t56162_ok : checkTreeNode 11 72 9 [1,0,8,0,6,7,4,0,3,2] [] [] t56162 = true := by
  dsimp only [t56162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92915_ok,t92916_ok,t92917_ok,t92918_ok]
  decide +kernel
def t56161 : CertTree := (.advance 0 2 t92914)
theorem t56161_ok : checkTreeNode 11 72 9 [1,8,0,0,6,7,4,0,3,2] [] [] t56161 = true := by
  dsimp only [t56161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92914_ok]
  decide +kernel
def t56160 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t56160_ok : checkTreeNode 11 72 9 [1,0,0,0,6,7,4,0,3,2] [8] [] t56160 = true := by
  decide +kernel
def t56159 : CertTree := (.conflictDup 3 5 7 10)
theorem t56159_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,4,8,3,2] [] [] t56159 = true := by
  decide +kernel
def t56158 : CertTree := (.branch false t92910 [(1,t92911),(2,t92912),(7,t92913)])
theorem t56158_ok : checkTreeNode 11 72 9 [1,0,0,7,6,8,4,0,3,2] [] [] t56158 = true := by
  dsimp only [t56158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92910_ok,t92911_ok,t92912_ok,t92913_ok]
  decide +kernel
def t56157 : CertTree := (.branch false t92906 [(1,t92907),(5,t92908),(7,t92909)])
theorem t56157_ok : checkTreeNode 11 72 9 [1,0,8,7,6,0,4,0,3,2] [] [] t56157 = true := by
  dsimp only [t56157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92906_ok,t92907_ok,t92908_ok,t92909_ok]
  decide +kernel
def t56156 : CertTree := (.advance 0 2 t92905)
theorem t56156_ok : checkTreeNode 11 72 9 [1,8,0,7,6,0,4,0,3,2] [] [] t56156 = true := by
  dsimp only [t56156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92905_ok]
  decide +kernel
def t56155 : CertTree := (.dual 7 [(1,p 0x54a41c88e62873105922082)] [])
theorem t56155_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,4,0,3,2] [8] [] t56155 = true := by
  decide +kernel
def t56154 : CertTree := (.branch false t92901 [(1,t92902),(3,t92903),(5,t92904)])
theorem t56154_ok : checkTreeNode 11 72 9 [1,0,7,0,6,0,4,8,3,2] [] [] t56154 = true := by
  dsimp only [t56154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92901_ok,t92902_ok,t92903_ok,t92904_ok]
  decide +kernel
def t56153 : CertTree := (.branch false t92897 [(1,t92898),(3,t92899),(7,t92900)])
theorem t56153_ok : checkTreeNode 11 72 9 [1,0,7,0,6,8,4,0,3,2] [] [] t56153 = true := by
  dsimp only [t56153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92897_ok,t92898_ok,t92899_ok,t92900_ok]
  decide +kernel
def t56152 : CertTree := (.branch false t92893 [(1,t92894),(5,t92895),(7,t92896)])
theorem t56152_ok : checkTreeNode 11 72 9 [1,0,7,8,6,0,4,0,3,2] [] [] t56152 = true := by
  dsimp only [t56152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92893_ok,t92894_ok,t92895_ok,t92896_ok]
  decide +kernel
def t56151 : CertTree := (.advance 0 2 t92892)
theorem t56151_ok : checkTreeNode 11 72 9 [1,8,7,0,6,0,4,0,3,2] [] [] t56151 = true := by
  dsimp only [t56151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92892_ok]
  decide +kernel
def t56150 : CertTree := (.branch false t92887 [(1,t92888),(3,t92889),(5,t92890),(7,t92891)])
theorem t56150_ok : checkTreeNode 11 72 9 [1,0,7,0,6,0,4,0,3,2] [8] [] t56150 = true := by
  dsimp only [t56150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92887_ok,t92888_ok,t92889_ok,t92890_ok,t92891_ok]
  decide +kernel
def t56149 : CertTree := (.branch false t92882 [(2,t92883),(3,t92884),(5,t92885),(7,t92886)])
theorem t56149_ok : checkTreeNode 11 72 9 [1,7,0,0,6,0,4,0,3,2] [] [] t56149 = true := by
  dsimp only [t56149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92882_ok,t92883_ok,t92884_ok,t92885_ok,t92886_ok]
  decide +kernel
def t28957 : CertTree := (.dual 10000 [(1667,p 0xf18c51648e1882),(1666,p 0xf18c51648a1082)] [])
theorem t28957_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,4,7,3,2] [] [] t28957 = true := by
  decide +kernel
def t28956 : CertTree := (.branch false t56160 [(1,t56161),(2,t56162),(3,t56163),(7,t56164)])
theorem t28956_ok : checkTreeNode 11 72 8 [1,0,0,0,6,7,4,0,3,2] [] [] t28956 = true := by
  dsimp only [t28956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56160_ok,t56161_ok,t56162_ok,t56163_ok,t56164_ok]
  decide +kernel
def t28955 : CertTree := (.branch false t56155 [(1,t56156),(2,t56157),(5,t56158),(7,t56159)])
theorem t28955_ok : checkTreeNode 11 72 8 [1,0,0,7,6,0,4,0,3,2] [] [] t28955 = true := by
  dsimp only [t28955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56155_ok,t56156_ok,t56157_ok,t56158_ok,t56159_ok]
  decide +kernel
def t28954 : CertTree := (.branch false t56150 [(1,t56151),(3,t56152),(5,t56153),(7,t56154)])
theorem t28954_ok : checkTreeNode 11 72 8 [1,0,7,0,6,0,4,0,3,2] [] [] t28954 = true := by
  dsimp only [t28954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56150_ok,t56151_ok,t56152_ok,t56153_ok,t56154_ok]
  decide +kernel
def t28953 : CertTree := (.advance 0 2 t56149)
theorem t28953_ok : checkTreeNode 11 72 8 [1,7,0,0,6,0,4,0,3,2] [] [] t28953 = true := by
  dsimp only [t28953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56149_ok]
  decide +kernel
def t28952 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc51a58e1882),(1666,p 0x18c61238a1082)] [])
theorem t28952_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,4,0,3,2] [7] [] t28952 = true := by
  decide +kernel
def t12078 : CertTree := (.branch false t28952 [(1,t28953),(2,t28954),(3,t28955),(5,t28956),(7,t28957)])
theorem t12078_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,4,0,3,2] [] [] t12078 = true := by
  dsimp only [t12078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28952_ok,t28953_ok,t28954_ok,t28955_ok,t28956_ok,t28957_ok]
  decide +kernel
end Pure11L72
