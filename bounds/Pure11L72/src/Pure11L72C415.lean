import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230361 : CertTree := (.conflictDup 0 3 5 9)
theorem t230361_ok : checkTreeNode 11 72 19 [1,7,18,2,12,5,11,4,6,3] [] [] t230361 = true := by
  decide +kernel
def t230360 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t230360_ok : checkTreeNode 11 72 19 [1,7,0,2,12,5,11,4,6,3] [18] [] t230360 = true := by
  decide +kernel
def t229884 : CertTree := (.branch false t230360 [(2,t230361)])
theorem t229884_ok : checkTreeNode 11 72 18 [1,7,0,2,12,5,11,4,6,3] [] [] t229884 = true := by
  dsimp only [t229884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230360_ok,t230361_ok]
  decide +kernel
def t228589 : CertTree := (.conflictDup 1 3 6 10)
theorem t228589_ok : checkTreeNode 11 72 17 [1,6,16,2,13,11,10,4,5,3] [] [] t228589 = true := by
  decide +kernel
def t228588 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228588_ok : checkTreeNode 11 72 17 [1,6,0,2,13,11,10,4,5,3] [16] [] t228588 = true := by
  decide +kernel
def t228587 : CertTree := (.advance 4 6 t229884)
theorem t228587_ok : checkTreeNode 11 72 17 [1,7,0,2,12,5,11,4,6,3] [] [] t228587 = true := by
  dsimp only [t228587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229884_ok]
  decide +kernel
def t226039 : CertTree := (.branch false t228588 [(2,t228589)])
theorem t226039_ok : checkTreeNode 11 72 16 [1,6,0,2,13,11,10,4,5,3] [] [] t226039 = true := by
  dsimp only [t226039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228588_ok,t228589_ok]
  decide +kernel
def t226038 : CertTree := (.advance 5 7 t228587)
theorem t226038_ok : checkTreeNode 11 72 16 [1,7,0,2,12,5,11,4,6,3] [] [] t226038 = true := by
  dsimp only [t226038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228587_ok]
  decide +kernel
def t220741 : CertTree := (.advance 3 5 t226039)
theorem t220741_ok : checkTreeNode 11 72 15 [1,6,0,2,13,11,10,4,5,3] [] [] t220741 = true := by
  dsimp only [t220741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226039_ok]
  decide +kernel
def t220740 : CertTree := (.conflictDup 3 6 6 9)
theorem t220740_ok : checkTreeNode 11 72 15 [1,6,0,2,11,10,14,4,5,3] [] [] t220740 = true := by
  decide +kernel
def t220739 : CertTree := (.conflictDup 0 3 4 6)
theorem t220739_ok : checkTreeNode 11 72 15 [1,6,14,2,11,10,0,4,5,3] [] [] t220739 = true := by
  decide +kernel
def t220738 : CertTree := (.dual 1 [] [])
theorem t220738_ok : checkTreeNode 11 72 15 [1,6,0,2,11,10,0,4,5,3] [14] [] t220738 = true := by
  decide +kernel
def t220737 : CertTree := (.advance 6 8 t226038)
theorem t220737_ok : checkTreeNode 11 72 15 [1,7,0,2,12,5,11,4,6,3] [] [] t220737 = true := by
  dsimp only [t220737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226038_ok]
  decide +kernel
def t208679 : CertTree := (.advance 6 8 t220741)
theorem t208679_ok : checkTreeNode 11 72 14 [1,6,0,2,13,11,10,4,5,3] [] [] t208679 = true := by
  dsimp only [t208679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220741_ok]
  decide +kernel
def t208678 : CertTree := (.conflictDup 0 4 6 10)
theorem t208678_ok : checkTreeNode 11 72 14 [1,6,13,2,0,11,10,4,5,3] [] [] t208678 = true := by
  decide +kernel
def t208677 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t208677_ok : checkTreeNode 11 72 14 [1,6,0,2,0,11,10,4,5,3] [13] [] t208677 = true := by
  decide +kernel
def t208676 : CertTree := (.conflictDup 4 6 6 10)
theorem t208676_ok : checkTreeNode 11 72 14 [1,6,0,2,13,10,11,4,5,3] [] [] t208676 = true := by
  decide +kernel
def t208675 : CertTree := (.conflictDup 0 3 6 9)
theorem t208675_ok : checkTreeNode 11 72 14 [1,6,13,2,0,10,11,4,5,3] [] [] t208675 = true := by
  decide +kernel
def t208674 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t208674_ok : checkTreeNode 11 72 14 [1,6,0,2,0,10,11,4,5,3] [13] [] t208674 = true := by
  decide +kernel
def t208673 : CertTree := (.branch false t220738 [(2,t220739),(6,t220740)])
theorem t208673_ok : checkTreeNode 11 72 14 [1,6,0,2,11,10,0,4,5,3] [] [] t208673 = true := by
  dsimp only [t208673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220738_ok,t220739_ok,t220740_ok]
  decide +kernel
def t208672 : CertTree := (.conflictDup 0 4 7 10)
theorem t208672_ok : checkTreeNode 11 72 14 [1,7,10,2,0,6,5,4,13,3] [] [] t208672 = true := by
  decide +kernel
def t208671 : CertTree := (.conflictDup 3 5 5 8)
theorem t208671_ok : checkTreeNode 11 72 14 [1,7,10,2,13,6,5,4,0,3] [] [] t208671 = true := by
  decide +kernel
def t208670 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t208670_ok : checkTreeNode 11 72 14 [1,7,10,2,0,6,5,4,0,3] [13] [] t208670 = true := by
  decide +kernel
def t208669 : CertTree := (.advance 3 5 t220737)
theorem t208669_ok : checkTreeNode 11 72 14 [1,7,0,2,12,5,11,4,6,3] [] [] t208669 = true := by
  dsimp only [t208669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220737_ok]
  decide +kernel
def t185804 : CertTree := (.branch false t208677 [(2,t208678),(4,t208679)])
theorem t185804_ok : checkTreeNode 11 72 13 [1,6,0,2,0,11,10,4,5,3] [] [] t185804 = true := by
  dsimp only [t185804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208677_ok,t208678_ok,t208679_ok]
  decide +kernel
def t185803 : CertTree := (.branch false t208674 [(2,t208675),(4,t208676)])
theorem t185803_ok : checkTreeNode 11 72 13 [1,6,0,2,0,10,11,4,5,3] [] [] t185803 = true := by
  dsimp only [t185803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208674_ok,t208675_ok,t208676_ok]
  decide +kernel
def t185802 : CertTree := (.advance 3 5 t208673)
theorem t185802_ok : checkTreeNode 11 72 13 [1,6,0,2,11,10,0,4,5,3] [] [] t185802 = true := by
  dsimp only [t185802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208673_ok]
  decide +kernel
def t185801 : CertTree := (.branch false t208670 [(4,t208671),(8,t208672)])
theorem t185801_ok : checkTreeNode 11 72 13 [1,7,10,2,0,6,5,4,0,3] [] [] t185801 = true := by
  dsimp only [t185801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208670_ok,t208671_ok,t208672_ok]
  decide +kernel
def t185800 : CertTree := (.conflictDup 4 6 6 9)
theorem t185800_ok : checkTreeNode 11 72 13 [1,6,0,2,8,12,5,4,11,3] [] [] t185800 = true := by
  decide +kernel
def t185799 : CertTree := (.conflictDup 2 4 8 10)
theorem t185799_ok : checkTreeNode 11 72 13 [1,6,12,2,8,0,5,4,11,3] [] [] t185799 = true := by
  decide +kernel
def t185798 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185798_ok : checkTreeNode 11 72 13 [1,6,0,2,8,0,5,4,11,3] [12] [] t185798 = true := by
  decide +kernel
def t185797 : CertTree := (.conflictDup 4 6 7 10)
theorem t185797_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,5,4,12,3] [] [] t185797 = true := by
  decide +kernel
def t185796 : CertTree := (.conflictDup 1 4 5 8)
theorem t185796_ok : checkTreeNode 11 72 13 [1,6,12,2,8,11,5,4,0,3] [] [] t185796 = true := by
  decide +kernel
def t185795 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185795_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,5,4,0,3] [12] [] t185795 = true := by
  decide +kernel
def t185794 : CertTree := (.advance 7 10 t208669)
theorem t185794_ok : checkTreeNode 11 72 13 [1,7,0,2,12,5,11,4,6,3] [] [] t185794 = true := by
  dsimp only [t185794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208669_ok]
  decide +kernel
def t185793 : CertTree := (.conflictDup 1 4 6 9)
theorem t185793_ok : checkTreeNode 11 72 13 [1,7,12,2,0,5,11,4,6,3] [] [] t185793 = true := by
  decide +kernel
def t185792 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185792_ok : checkTreeNode 11 72 13 [1,7,0,2,0,5,11,4,6,3] [12] [] t185792 = true := by
  decide +kernel
def t154267 : CertTree := (.advance 7 10 t185804)
theorem t154267_ok : checkTreeNode 11 72 12 [1,6,0,2,0,11,10,4,5,3] [] [] t154267 = true := by
  dsimp only [t154267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185804_ok]
  decide +kernel
def t154266 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t154266_ok : checkTreeNode 11 72 12 [1,6,0,2,11,0,10,4,5,3] [] [] t154266 = true := by
  decide +kernel
def t154265 : CertTree := (.conflictDup 1 4 6 9)
theorem t154265_ok : checkTreeNode 11 72 12 [1,6,11,2,0,0,10,4,5,3] [] [] t154265 = true := by
  decide +kernel
def t154264 : CertTree := (.dual 2 [(1,p 0x2c529020c6)] [])
theorem t154264_ok : checkTreeNode 11 72 12 [1,6,0,2,0,0,10,4,5,3] [11] [] t154264 = true := by
  decide +kernel
def t154263 : CertTree := (.advance 7 10 t185803)
theorem t154263_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,11,4,5,3] [] [] t154263 = true := by
  dsimp only [t154263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185803_ok]
  decide +kernel
def t154262 : CertTree := (.advance 7 10 t185802)
theorem t154262_ok : checkTreeNode 11 72 12 [1,6,0,2,11,10,0,4,5,3] [] [] t154262 = true := by
  dsimp only [t154262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185802_ok]
  decide +kernel
def t154261 : CertTree := (.dual 2 [(1,p 0x20e7162948)] [])
theorem t154261_ok : checkTreeNode 11 72 12 [1,6,11,2,0,10,0,4,5,3] [] [] t154261 = true := by
  decide +kernel
def t154260 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t154260_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,0,4,5,3] [11] [] t154260 = true := by
  decide +kernel
def t154259 : CertTree := (.advance 2 4 t185801)
theorem t154259_ok : checkTreeNode 11 72 12 [1,7,10,2,0,6,5,4,0,3] [] [] t154259 = true := by
  dsimp only [t154259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185801_ok]
  decide +kernel
def t154258 : CertTree := (.branch false t185798 [(2,t185799),(5,t185800)])
theorem t154258_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,5,4,11,3] [] [] t154258 = true := by
  dsimp only [t154258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185798_ok,t185799_ok,t185800_ok]
  decide +kernel
def t154257 : CertTree := (.branch false t185795 [(2,t185796),(8,t185797)])
theorem t154257_ok : checkTreeNode 11 72 12 [1,6,0,2,8,11,5,4,0,3] [] [] t154257 = true := by
  dsimp only [t154257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185795_ok,t185796_ok,t185797_ok]
  decide +kernel
def t154256 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t154256_ok : checkTreeNode 11 72 12 [1,6,11,2,8,0,5,4,0,3] [] [] t154256 = true := by
  decide +kernel
def t154255 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t154255_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,5,4,0,3] [11] [] t154255 = true := by
  decide +kernel
def t154254 : CertTree := (.conflictDup 1 3 8 10)
theorem t154254_ok : checkTreeNode 11 72 12 [1,6,8,2,0,0,5,4,11,3] [] [] t154254 = true := by
  decide +kernel
def t154253 : CertTree := (.conflictDup 1 4 5 7)
theorem t154253_ok : checkTreeNode 11 72 12 [1,6,8,2,0,11,5,4,0,3] [] [] t154253 = true := by
  decide +kernel
def t154252 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t154252_ok : checkTreeNode 11 72 12 [1,6,8,2,11,0,5,4,0,3] [] [] t154252 = true := by
  decide +kernel
def t154251 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t154251_ok : checkTreeNode 11 72 12 [1,6,8,2,0,0,5,4,0,3] [11] [] t154251 = true := by
  decide +kernel
def t154250 : CertTree := (.branch false t185792 [(2,t185793),(4,t185794)])
theorem t154250_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,11,4,6,3] [] [] t154250 = true := by
  dsimp only [t154250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185792_ok,t185793_ok,t185794_ok]
  decide +kernel
def t154249 : CertTree := (.conflictDup 3 5 7 10)
theorem t154249_ok : checkTreeNode 11 72 12 [1,7,0,2,11,5,0,4,6,3] [] [] t154249 = true := by
  decide +kernel
def t154248 : CertTree := (.conflictDup 2 4 7 10)
theorem t154248_ok : checkTreeNode 11 72 12 [1,7,11,2,0,5,0,4,6,3] [] [] t154248 = true := by
  decide +kernel
def t154247 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t154247_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,0,4,6,3] [11] [] t154247 = true := by
  decide +kernel
def t116577 : CertTree := (.branch false t154264 [(2,t154265),(4,t154266),(5,t154267)])
theorem t116577_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,10,4,5,3] [] [] t116577 = true := by
  dsimp only [t116577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154264_ok,t154265_ok,t154266_ok,t154267_ok]
  decide +kernel
def t116576 : CertTree := (.branch false t154260 [(2,t154261),(4,t154262),(6,t154263)])
theorem t116576_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,0,4,5,3] [] [] t116576 = true := by
  dsimp only [t116576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154260_ok,t154261_ok,t154262_ok,t154263_ok]
  decide +kernel
def t116575 : CertTree := (.conflictDup 3 5 7 10)
theorem t116575_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,0,4,5,3] [] [] t116575 = true := by
  decide +kernel
def t116574 : CertTree := (.conflictDup 2 4 7 10)
theorem t116574_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,0,4,5,3] [] [] t116574 = true := by
  decide +kernel
def t116573 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t116573_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,0,4,5,3] [10] [] t116573 = true := by
  decide +kernel
def t116572 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t116572_ok : checkTreeNode 11 72 11 [1,7,0,2,0,6,5,4,10,3] [] [] t116572 = true := by
  decide +kernel
def t116571 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t116571_ok : checkTreeNode 11 72 11 [1,7,0,2,10,6,5,4,0,3] [] [] t116571 = true := by
  decide +kernel
def t116570 : CertTree := (.advance 5 7 t154259)
theorem t116570_ok : checkTreeNode 11 72 11 [1,7,10,2,0,6,5,4,0,3] [] [] t116570 = true := by
  dsimp only [t116570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154259_ok]
  decide +kernel
def t116569 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t116569_ok : checkTreeNode 11 72 11 [1,7,0,2,0,6,5,4,0,3] [10] [] t116569 = true := by
  decide +kernel
def t116568 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t116568_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,5,4,10,3] [] [] t116568 = true := by
  decide +kernel
def t116567 : CertTree := (.conflictDup 3 5 5 7)
theorem t116567_ok : checkTreeNode 11 72 11 [1,0,6,2,10,7,5,4,0,3] [] [] t116567 = true := by
  decide +kernel
def t116566 : CertTree := (.conflictDup 1 3 5 8)
theorem t116566_ok : checkTreeNode 11 72 11 [1,10,6,2,0,7,5,4,0,3] [] [] t116566 = true := by
  decide +kernel
def t116565 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t116565_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,5,4,0,3] [10] [] t116565 = true := by
  decide +kernel
def t116564 : CertTree := (.conflictDup 5 7 7 10)
theorem t116564_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,5,4,8,3] [] [] t116564 = true := by
  decide +kernel
def t116563 : CertTree := (.conflictDup 3 5 7 9)
theorem t116563_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,5,4,8,3] [] [] t116563 = true := by
  decide +kernel
def t116562 : CertTree := (.conflictDup 2 4 7 9)
theorem t116562_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,5,4,8,3] [] [] t116562 = true := by
  decide +kernel
def t116561 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116561_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,5,4,8,3] [10] [] t116561 = true := by
  decide +kernel
def t116560 : CertTree := (.conflictDup 5 7 8 10)
theorem t116560_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,5,4,10,3] [] [] t116560 = true := by
  decide +kernel
def t116559 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t116559_ok : checkTreeNode 11 72 11 [1,6,0,2,10,8,5,4,0,3] [] [] t116559 = true := by
  decide +kernel
def t116558 : CertTree := (.conflictDup 0 3 5 8)
theorem t116558_ok : checkTreeNode 11 72 11 [1,6,10,2,0,8,5,4,0,3] [] [] t116558 = true := by
  decide +kernel
def t116557 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t116557_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,5,4,0,3] [10] [] t116557 = true := by
  decide +kernel
def t116556 : CertTree := (.branch false t154255 [(2,t154256),(5,t154257),(8,t154258)])
theorem t116556_ok : checkTreeNode 11 72 11 [1,6,0,2,8,0,5,4,0,3] [] [] t116556 = true := by
  dsimp only [t116556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154255_ok,t154256_ok,t154257_ok,t154258_ok]
  decide +kernel
def t116555 : CertTree := (.branch false t154251 [(4,t154252),(5,t154253),(8,t154254)])
theorem t116555_ok : checkTreeNode 11 72 11 [1,6,8,2,0,0,5,4,0,3] [] [] t116555 = true := by
  dsimp only [t116555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154251_ok,t154252_ok,t154253_ok,t154254_ok]
  decide +kernel
def t116554 : CertTree := (.branch false t154247 [(2,t154248),(4,t154249),(6,t154250)])
theorem t116554_ok : checkTreeNode 11 72 11 [1,7,0,2,0,5,0,4,6,3] [] [] t116554 = true := by
  dsimp only [t116554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154247_ok,t154248_ok,t154249_ok,t154250_ok]
  decide +kernel
def t116553 : CertTree := (.conflictDup 4 6 7 10)
theorem t116553_ok : checkTreeNode 11 72 11 [1,6,0,2,10,5,9,4,8,3] [] [] t116553 = true := by
  decide +kernel
def t116552 : CertTree := (.conflictDup 2 4 7 9)
theorem t116552_ok : checkTreeNode 11 72 11 [1,6,10,2,0,5,9,4,8,3] [] [] t116552 = true := by
  decide +kernel
def t116551 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t116551_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,9,4,8,3] [10] [] t116551 = true := by
  decide +kernel
def t78091 : CertTree := (.branch false t116573 [(2,t116574),(4,t116575),(5,t116576),(6,t116577)])
theorem t78091_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,0,4,5,3] [] [] t78091 = true := by
  dsimp only [t78091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116573_ok,t116574_ok,t116575_ok,t116576_ok,t116577_ok]
  decide +kernel
def t78090 : CertTree := (.branch false t116569 [(2,t116570),(4,t116571),(8,t116572)])
theorem t78090_ok : checkTreeNode 11 72 10 [1,7,0,2,0,6,5,4,0,3] [] [] t78090 = true := by
  dsimp only [t78090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116569_ok,t116570_ok,t116571_ok,t116572_ok]
  decide +kernel
def t78089 : CertTree := (.branch false t116565 [(1,t116566),(4,t116567),(8,t116568)])
theorem t78089_ok : checkTreeNode 11 72 10 [1,0,6,2,0,7,5,4,0,3] [] [] t78089 = true := by
  dsimp only [t78089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116565_ok,t116566_ok,t116567_ok,t116568_ok]
  decide +kernel
def t78088 : CertTree := (.branch false t116561 [(2,t116562),(4,t116563),(5,t116564)])
theorem t78088_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,5,4,8,3] [] [] t78088 = true := by
  dsimp only [t78088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116561_ok,t116562_ok,t116563_ok,t116564_ok]
  decide +kernel
def t78087 : CertTree := (.branch false t116557 [(2,t116558),(4,t116559),(8,t116560)])
theorem t78087_ok : checkTreeNode 11 72 10 [1,6,0,2,0,8,5,4,0,3] [] [] t78087 = true := by
  dsimp only [t78087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116557_ok,t116558_ok,t116559_ok,t116560_ok]
  decide +kernel
def t78086 : CertTree := (.advance 3 5 t116556)
theorem t78086_ok : checkTreeNode 11 72 10 [1,6,0,2,8,0,5,4,0,3] [] [] t78086 = true := by
  dsimp only [t78086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116556_ok]
  decide +kernel
def t78085 : CertTree := (.advance 2 4 t116555)
theorem t78085_ok : checkTreeNode 11 72 10 [1,6,8,2,0,0,5,4,0,3] [] [] t78085 = true := by
  dsimp only [t78085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116555_ok]
  decide +kernel
def t78084 : CertTree := (.advance 7 9 t116554)
theorem t78084_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,0,4,6,3] [] [] t78084 = true := by
  dsimp only [t78084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116554_ok]
  decide +kernel
def t78083 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t78083_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,6,4,9,3] [] [] t78083 = true := by
  decide +kernel
def t78082 : CertTree := (.conflictDup 3 5 5 7)
theorem t78082_ok : checkTreeNode 11 72 10 [1,7,0,2,9,5,6,4,0,3] [] [] t78082 = true := by
  decide +kernel
def t78081 : CertTree := (.conflictDup 2 4 5 7)
theorem t78081_ok : checkTreeNode 11 72 10 [1,7,9,2,0,5,6,4,0,3] [] [] t78081 = true := by
  decide +kernel
def t78080 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t78080_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,6,4,0,3] [9] [] t78080 = true := by
  decide +kernel
def t78079 : CertTree := (.conflictDup 5 7 7 10)
theorem t78079_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,9,4,7,3] [] [] t78079 = true := by
  decide +kernel
def t78078 : CertTree := (.conflictDup 4 6 7 10)
theorem t78078_ok : checkTreeNode 11 72 10 [1,0,6,2,9,5,0,4,7,3] [] [] t78078 = true := by
  decide +kernel
def t78077 : CertTree := (.conflictDup 0 2 8 10)
theorem t78077_ok : checkTreeNode 11 72 10 [1,9,6,2,0,5,0,4,7,3] [] [] t78077 = true := by
  decide +kernel
def t78076 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t78076_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,4,7,3] [9] [] t78076 = true := by
  decide +kernel
def t78075 : CertTree := (.conflictDup 5 7 8 10)
theorem t78075_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,7,4,9,3] [] [] t78075 = true := by
  decide +kernel
def t78074 : CertTree := (.conflictDup 3 5 6 8)
theorem t78074_ok : checkTreeNode 11 72 10 [1,0,6,2,9,5,7,4,0,3] [] [] t78074 = true := by
  decide +kernel
def t78073 : CertTree := (.conflictDup 0 3 5 8)
theorem t78073_ok : checkTreeNode 11 72 10 [1,9,6,2,0,5,7,4,0,3] [] [] t78073 = true := by
  decide +kernel
def t78072 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t78072_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,7,4,0,3] [9] [] t78072 = true := by
  decide +kernel
def t78071 : CertTree := (.branch false t116551 [(2,t116552),(4,t116553)])
theorem t78071_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,9,4,8,3] [] [] t78071 = true := by
  dsimp only [t78071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116551_ok,t116552_ok,t116553_ok]
  decide +kernel
def t78070 : CertTree := (.conflictDup 3 5 8 10)
theorem t78070_ok : checkTreeNode 11 72 10 [1,6,0,2,9,5,0,4,8,3] [] [] t78070 = true := by
  decide +kernel
def t78069 : CertTree := (.conflictDup 2 4 8 10)
theorem t78069_ok : checkTreeNode 11 72 10 [1,6,9,2,0,5,0,4,8,3] [] [] t78069 = true := by
  decide +kernel
def t78068 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t78068_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,0,4,8,3] [9] [] t78068 = true := by
  decide +kernel
def t78067 : CertTree := (.conflictDup 6 8 8 10)
theorem t78067_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,8,4,9,3] [] [] t78067 = true := by
  decide +kernel
def t78066 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t78066_ok : checkTreeNode 11 72 10 [1,6,0,2,9,5,8,4,0,3] [] [] t78066 = true := by
  decide +kernel
def t78065 : CertTree := (.conflictDup 1 4 5 8)
theorem t78065_ok : checkTreeNode 11 72 10 [1,6,9,2,0,5,8,4,0,3] [] [] t78065 = true := by
  decide +kernel
def t78064 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t78064_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,8,4,0,3] [9] [] t78064 = true := by
  decide +kernel
def t78063 : CertTree := (.conflictDup 4 6 7 9)
theorem t78063_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,0,4,9,3] [] [] t78063 = true := by
  decide +kernel
def t78062 : CertTree := (.conflictDup 4 6 6 8)
theorem t78062_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,9,4,0,3] [] [] t78062 = true := by
  decide +kernel
def t78061 : CertTree := (.conflictDup 1 3 3 6)
theorem t78061_ok : checkTreeNode 11 72 10 [1,6,9,2,8,5,0,4,0,3] [] [] t78061 = true := by
  decide +kernel
def t78060 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t78060_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,0,4,0,3] [9] [] t78060 = true := by
  decide +kernel
def t44769 : CertTree := (.advance 7 9 t78091)
theorem t44769_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,0,4,5,3] [] [] t44769 = true := by
  dsimp only [t44769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78091_ok]
  decide +kernel
def t44768 : CertTree := (.advance 6 8 t78090)
theorem t44768_ok : checkTreeNode 11 72 9 [1,7,0,2,0,6,5,4,0,3] [] [] t44768 = true := by
  dsimp only [t44768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78090_ok]
  decide +kernel
def t44767 : CertTree := (.advance 6 8 t78089)
theorem t44767_ok : checkTreeNode 11 72 9 [1,0,6,2,0,7,5,4,0,3] [] [] t44767 = true := by
  dsimp only [t44767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78089_ok]
  decide +kernel
def t44766 : CertTree := (.advance 6 8 t78088)
theorem t44766_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,5,4,8,3] [] [] t44766 = true := by
  dsimp only [t44766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78088_ok]
  decide +kernel
def t44765 : CertTree := (.advance 6 8 t78087)
theorem t44765_ok : checkTreeNode 11 72 9 [1,6,0,2,0,8,5,4,0,3] [] [] t44765 = true := by
  dsimp only [t44765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78087_ok]
  decide +kernel
def t44764 : CertTree := (.advance 6 8 t78086)
theorem t44764_ok : checkTreeNode 11 72 9 [1,6,0,2,8,0,5,4,0,3] [] [] t44764 = true := by
  dsimp only [t44764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78086_ok]
  decide +kernel
def t44763 : CertTree := (.advance 6 8 t78085)
theorem t44763_ok : checkTreeNode 11 72 9 [1,6,8,2,0,0,5,4,0,3] [] [] t44763 = true := by
  dsimp only [t44763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78085_ok]
  decide +kernel
def t44762 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44762_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,5,4,0,3] [8] [] t44762 = true := by
  decide +kernel
def t44761 : CertTree := (.advance 8 10 t78084)
theorem t44761_ok : checkTreeNode 11 72 9 [1,7,0,2,0,5,0,4,6,3] [] [] t44761 = true := by
  dsimp only [t44761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78084_ok]
  decide +kernel
def t44760 : CertTree := (.conflictDup 5 7 8 10)
theorem t44760_ok : checkTreeNode 11 72 9 [1,0,7,2,0,5,6,4,8,3] [] [] t44760 = true := by
  decide +kernel
def t44759 : CertTree := (.conflictDup 3 5 6 8)
theorem t44759_ok : checkTreeNode 11 72 9 [1,0,7,2,8,5,6,4,0,3] [] [] t44759 = true := by
  decide +kernel
def t44758 : CertTree := (.conflictDup 1 3 5 8)
theorem t44758_ok : checkTreeNode 11 72 9 [1,8,7,2,0,5,6,4,0,3] [] [] t44758 = true := by
  decide +kernel
def t44757 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44757_ok : checkTreeNode 11 72 9 [1,0,7,2,0,5,6,4,0,3] [8] [] t44757 = true := by
  decide +kernel
def t44756 : CertTree := (.branch false t78080 [(2,t78081),(4,t78082),(8,t78083)])
theorem t44756_ok : checkTreeNode 11 72 9 [1,7,0,2,0,5,6,4,0,3] [] [] t44756 = true := by
  dsimp only [t44756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78080_ok,t78081_ok,t78082_ok,t78083_ok]
  decide +kernel
def t44755 : CertTree := (.branch false t78076 [(1,t78077),(4,t78078),(6,t78079)])
theorem t44755_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,0,4,7,3] [] [] t44755 = true := by
  dsimp only [t44755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78076_ok,t78077_ok,t78078_ok,t78079_ok]
  decide +kernel
def t44754 : CertTree := (.branch false t78072 [(1,t78073),(4,t78074),(8,t78075)])
theorem t44754_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,7,4,0,3] [] [] t44754 = true := by
  dsimp only [t44754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78072_ok,t78073_ok,t78074_ok,t78075_ok]
  decide +kernel
def t44753 : CertTree := (.branch false t78068 [(2,t78069),(4,t78070),(6,t78071)])
theorem t44753_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,0,4,8,3] [] [] t44753 = true := by
  dsimp only [t44753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78068_ok,t78069_ok,t78070_ok,t78071_ok]
  decide +kernel
def t44752 : CertTree := (.branch false t78064 [(2,t78065),(4,t78066),(8,t78067)])
theorem t44752_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,8,4,0,3] [] [] t44752 = true := by
  dsimp only [t44752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78064_ok,t78065_ok,t78066_ok,t78067_ok]
  decide +kernel
def t44751 : CertTree := (.branch false t78060 [(2,t78061),(6,t78062),(8,t78063)])
theorem t44751_ok : checkTreeNode 11 72 9 [1,6,0,2,8,5,0,4,0,3] [] [] t44751 = true := by
  dsimp only [t44751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78060_ok,t78061_ok,t78062_ok,t78063_ok]
  decide +kernel
def t44750 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44750_ok : checkTreeNode 11 72 9 [1,6,8,2,0,5,0,4,0,3] [] [] t44750 = true := by
  decide +kernel
def t44749 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44749_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,0,4,0,3] [8] [] t44749 = true := by
  decide +kernel
def t21989 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21989_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,7,4,5,3] [] [] t21989 = true := by
  decide +kernel
def t21988 : CertTree := (.conflictDup 3 5 7 9)
theorem t21988_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,0,4,5,3] [] [] t21988 = true := by
  decide +kernel
def t21987 : CertTree := (.conflictDup 2 4 7 9)
theorem t21987_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,0,4,5,3] [] [] t21987 = true := by
  decide +kernel
def t21986 : CertTree := (.conflictDup 0 2 8 10)
theorem t21986_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,0,4,5,3] [] [] t21986 = true := by
  decide +kernel
def t21985 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t21985_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,4,5,3] [7] [] t21985 = true := by
  decide +kernel
def t21984 : CertTree := (.advance 8 10 t44769)
theorem t21984_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,0,4,5,3] [] [] t21984 = true := by
  dsimp only [t21984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44769_ok]
  decide +kernel
def t21983 : CertTree := (.conflictDup 5 7 7 9)
theorem t21983_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,5,4,7,3] [] [] t21983 = true := by
  decide +kernel
def t21982 : CertTree := (.conflictDup 3 5 6 8)
theorem t21982_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,5,4,0,3] [] [] t21982 = true := by
  decide +kernel
def t21981 : CertTree := (.conflictDup 2 4 6 8)
theorem t21981_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,5,4,0,3] [] [] t21981 = true := by
  decide +kernel
def t21980 : CertTree := (.advance 0 2 t44768)
theorem t21980_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,5,4,0,3] [] [] t21980 = true := by
  dsimp only [t21980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44768_ok]
  decide +kernel
def t21979 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21979_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,5,4,0,3] [7] [] t21979 = true := by
  decide +kernel
def t21978 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t21978_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,5,4,7,3] [] [] t21978 = true := by
  decide +kernel
def t21977 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t21977_ok : checkTreeNode 11 72 8 [1,0,0,2,6,7,5,4,0,3] [] [] t21977 = true := by
  decide +kernel
def t21976 : CertTree := (.conflictDup 2 4 6 8)
theorem t21976_ok : checkTreeNode 11 72 8 [1,0,7,2,6,0,5,4,0,3] [] [] t21976 = true := by
  decide +kernel
def t21975 : CertTree := (.conflictDup 0 2 3 5)
theorem t21975_ok : checkTreeNode 11 72 8 [1,7,0,2,6,0,5,4,0,3] [] [] t21975 = true := by
  decide +kernel
def t21974 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t21974_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,5,4,0,3] [7] [] t21974 = true := by
  decide +kernel
def t21973 : CertTree := (.dual 10002 [(714,p 0x99e314814a3122082),(715,p 0x89a314814a3122082),(714,p 0x796294814a30a1082)] [])
theorem t21973_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,5,4,7,3] [] [] t21973 = true := by
  decide +kernel
def t21972 : CertTree := (.advance 2 4 t44767)
theorem t21972_ok : checkTreeNode 11 72 8 [1,0,6,2,0,7,5,4,0,3] [] [] t21972 = true := by
  dsimp only [t21972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44767_ok]
  decide +kernel
def t21971 : CertTree := (.conflictDup 3 5 6 8)
theorem t21971_ok : checkTreeNode 11 72 8 [1,0,6,2,7,0,5,4,0,3] [] [] t21971 = true := by
  decide +kernel
def t21970 : CertTree := (.conflictDup 0 2 2 4)
theorem t21970_ok : checkTreeNode 11 72 8 [1,7,6,2,0,0,5,4,0,3] [] [] t21970 = true := by
  decide +kernel
def t21969 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21969_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,5,4,0,3] [7] [] t21969 = true := by
  decide +kernel
def t21968 : CertTree := (.branch false t44762 [(2,t44763),(4,t44764),(5,t44765),(8,t44766)])
theorem t21968_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,5,4,0,3] [] [] t21968 = true := by
  dsimp only [t21968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44762_ok,t44763_ok,t44764_ok,t44765_ok,t44766_ok]
  decide +kernel
def t21967 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21967_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,7,4,6,3] [] [] t21967 = true := by
  decide +kernel
def t21966 : CertTree := (.conflictDup 3 5 8 10)
theorem t21966_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,0,4,6,3] [] [] t21966 = true := by
  decide +kernel
def t21965 : CertTree := (.conflictDup 2 4 8 10)
theorem t21965_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,0,4,6,3] [] [] t21965 = true := by
  decide +kernel
def t21964 : CertTree := (.advance 0 2 t44761)
theorem t21964_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,0,4,6,3] [] [] t21964 = true := by
  dsimp only [t21964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44761_ok]
  decide +kernel
def t21963 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t21963_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,4,6,3] [7] [] t21963 = true := by
  decide +kernel
def t21962 : CertTree := (.conflictDup 6 8 8 10)
theorem t21962_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,4,7,3] [] [] t21962 = true := by
  decide +kernel
def t21961 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t21961_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,6,4,0,3] [] [] t21961 = true := by
  decide +kernel
def t21960 : CertTree := (.branch false t44757 [(1,t44758),(4,t44759),(8,t44760)])
theorem t21960_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,6,4,0,3] [] [] t21960 = true := by
  dsimp only [t21960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44757_ok,t44758_ok,t44759_ok,t44760_ok]
  decide +kernel
def t21959 : CertTree := (.advance 0 2 t44756)
theorem t21959_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,6,4,0,3] [] [] t21959 = true := by
  dsimp only [t21959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44756_ok]
  decide +kernel
def t21958 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21958_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,4,0,3] [7] [] t21958 = true := by
  decide +kernel
def t21957 : CertTree := (.conflictDup 4 6 7 9)
theorem t21957_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,4,7,3] [] [] t21957 = true := by
  decide +kernel
def t21956 : CertTree := (.conflictDup 4 6 6 8)
theorem t21956_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,7,4,0,3] [] [] t21956 = true := by
  decide +kernel
def t21955 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21955_ok : checkTreeNode 11 72 8 [1,0,7,2,6,5,0,4,0,3] [] [] t21955 = true := by
  decide +kernel
def t21954 : CertTree := (.conflictDup 0 2 3 5)
theorem t21954_ok : checkTreeNode 11 72 8 [1,7,0,2,6,5,0,4,0,3] [] [] t21954 = true := by
  decide +kernel
def t21953 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t21953_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,4,0,3] [7] [] t21953 = true := by
  decide +kernel
def t21952 : CertTree := (.advance 2 4 t44755)
theorem t21952_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,4,7,3] [] [] t21952 = true := by
  dsimp only [t21952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44755_ok]
  decide +kernel
def t21951 : CertTree := (.advance 2 4 t44754)
theorem t21951_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,7,4,0,3] [] [] t21951 = true := by
  dsimp only [t21951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44754_ok]
  decide +kernel
def t21950 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t21950_ok : checkTreeNode 11 72 8 [1,0,6,2,7,5,0,4,0,3] [] [] t21950 = true := by
  decide +kernel
def t21949 : CertTree := (.conflictDup 0 2 2 4)
theorem t21949_ok : checkTreeNode 11 72 8 [1,7,6,2,0,5,0,4,0,3] [] [] t21949 = true := by
  decide +kernel
def t21948 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t21948_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,4,0,3] [7] [] t21948 = true := by
  decide +kernel
def t21947 : CertTree := (.branch false t44749 [(2,t44750),(4,t44751),(6,t44752),(8,t44753)])
theorem t21947_ok : checkTreeNode 11 72 8 [1,6,0,2,0,5,0,4,0,3] [] [] t21947 = true := by
  dsimp only [t21947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44749_ok,t44750_ok,t44751_ok,t44752_ok,t44753_ok]
  decide +kernel
def t8338 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8338_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,4,5,3] [] [] t8338 = true := by
  decide +kernel
def t8337 : CertTree := (.branch false t21985 [(1,t21986),(2,t21987),(4,t21988),(6,t21989)])
theorem t8337_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,4,5,3] [] [] t8337 = true := by
  dsimp only [t8337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21985_ok,t21986_ok,t21987_ok,t21988_ok,t21989_ok]
  decide +kernel
def t8336 : CertTree := (.conflictDup 3 5 8 10)
theorem t8336_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,4,5,3] [] [] t8336 = true := by
  decide +kernel
def t8335 : CertTree := (.conflictDup 2 4 8 10)
theorem t8335_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,4,5,3] [] [] t8335 = true := by
  decide +kernel
def t8334 : CertTree := (.advance 0 2 t21984)
theorem t8334_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,4,5,3] [] [] t8334 = true := by
  dsimp only [t8334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21984_ok]
  decide +kernel
def t8333 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8333_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,4,5,3] [6] [] t8333 = true := by
  decide +kernel
def t8332 : CertTree := (.conflictDup 6 8 8 10)
theorem t8332_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,4,6,3] [] [] t8332 = true := by
  decide +kernel
def t8331 : CertTree := (.branch false t21979 [(1,t21980),(2,t21981),(4,t21982),(8,t21983)])
theorem t8331_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,5,4,0,3] [] [] t8331 = true := by
  dsimp only [t8331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21979_ok,t21980_ok,t21981_ok,t21982_ok,t21983_ok]
  decide +kernel
def t8330 : CertTree := (.branch false t21974 [(1,t21975),(2,t21976),(5,t21977),(8,t21978)])
theorem t8330_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,5,4,0,3] [] [] t8330 = true := by
  dsimp only [t8330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21974_ok,t21975_ok,t21976_ok,t21977_ok,t21978_ok]
  decide +kernel
def t8329 : CertTree := (.branch false t21969 [(1,t21970),(4,t21971),(5,t21972),(8,t21973)])
theorem t8329_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,5,4,0,3] [] [] t8329 = true := by
  dsimp only [t8329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21969_ok,t21970_ok,t21971_ok,t21972_ok,t21973_ok]
  decide +kernel
def t8328 : CertTree := (.advance 0 2 t21968)
theorem t8328_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,5,4,0,3] [] [] t8328 = true := by
  dsimp only [t8328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21968_ok]
  decide +kernel
def t8327 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8327_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,4,0,3] [6] [] t8327 = true := by
  decide +kernel
def t8326 : CertTree := (.branch false t21963 [(1,t21964),(2,t21965),(4,t21966),(6,t21967)])
theorem t8326_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,4,6,3] [] [] t8326 = true := by
  dsimp only [t8326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21963_ok,t21964_ok,t21965_ok,t21966_ok,t21967_ok]
  decide +kernel
def t8325 : CertTree := (.branch false t21958 [(1,t21959),(2,t21960),(4,t21961),(8,t21962)])
theorem t8325_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,4,0,3] [] [] t8325 = true := by
  dsimp only [t8325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21958_ok,t21959_ok,t21960_ok,t21961_ok,t21962_ok]
  decide +kernel
def t8324 : CertTree := (.branch false t21953 [(1,t21954),(2,t21955),(6,t21956),(8,t21957)])
theorem t8324_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,4,0,3] [] [] t8324 = true := by
  dsimp only [t8324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21953_ok,t21954_ok,t21955_ok,t21956_ok,t21957_ok]
  decide +kernel
def t8323 : CertTree := (.branch false t21948 [(1,t21949),(4,t21950),(6,t21951),(8,t21952)])
theorem t8323_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,4,0,3] [] [] t8323 = true := by
  dsimp only [t8323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21948_ok,t21949_ok,t21950_ok,t21951_ok,t21952_ok]
  decide +kernel
def t8322 : CertTree := (.advance 0 2 t21947)
theorem t8322_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,4,0,3] [] [] t8322 = true := by
  dsimp only [t8322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21947_ok]
  decide +kernel
def t8321 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t8321_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,4,0,3] [6] [] t8321 = true := by
  decide +kernel
def t2462 : CertTree := (.dual 10001 [(833,p 0x155513c62905922082),(834,p 0x1544f3c629048e1882),(833,p 0x44f34529438a1082)] [])
theorem t2462_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,0,4,3] [5] [] t2462 = true := by
  decide +kernel
def t2461 : CertTree := (.branch false t8333 [(1,t8334),(2,t8335),(4,t8336),(5,t8337),(6,t8338)])
theorem t2461_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,4,5,3] [] [] t2461 = true := by
  dsimp only [t2461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8333_ok,t8334_ok,t8335_ok,t8336_ok,t8337_ok,t8338_ok]
  decide +kernel
def t2460 : CertTree := (.branch false t8327 [(1,t8328),(2,t8329),(4,t8330),(5,t8331),(8,t8332)])
theorem t2460_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,4,0,3] [] [] t2460 = true := by
  dsimp only [t2460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8327_ok,t8328_ok,t8329_ok,t8330_ok,t8331_ok,t8332_ok]
  decide +kernel
def t2459 : CertTree := (.branch false t8321 [(1,t8322),(2,t8323),(4,t8324),(6,t8325),(8,t8326)])
theorem t2459_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,4,0,3] [] [] t2459 = true := by
  dsimp only [t2459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8321_ok,t8322_ok,t8323_ok,t8324_ok,t8325_ok,t8326_ok]
  decide +kernel
end Pure11L72
