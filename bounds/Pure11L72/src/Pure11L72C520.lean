import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230119 : CertTree := (.conflictDup 3 5 7 10)
theorem t230119_ok : checkTreeNode 11 72 18 [1,8,5,11,12,7,3,17,4,2] [15] [] t230119 = true := by
  decide +kernel
def t230118 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230118_ok : checkTreeNode 11 72 18 [1,8,5,11,12,7,3,0,4,2] [17,15] [] t230118 = true := by
  decide +kernel
def t229294 : CertTree := (.conflictDup 1 4 6 10)
theorem t229294_ok : checkTreeNode 11 72 17 [1,8,5,12,11,7,3,16,4,2] [15] [] t229294 = true := by
  decide +kernel
def t229293 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229293_ok : checkTreeNode 11 72 17 [1,8,5,12,11,7,3,0,4,2] [16,15] [] t229293 = true := by
  decide +kernel
def t229292 : CertTree := (.branch false t230118 [(7,t230119)])
theorem t229292_ok : checkTreeNode 11 72 17 [1,8,5,11,12,7,3,0,4,2] [15] [] t229292 = true := by
  dsimp only [t229292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230118_ok,t230119_ok]
  decide +kernel
def t227275 : CertTree := (.conflictDup 4 7 7 10)
theorem t227275_ok : checkTreeNode 11 72 16 [1,8,5,12,11,7,3,15,4,2] [] [] t227275 = true := by
  decide +kernel
def t227274 : CertTree := (.branch false t229293 [(7,t229294)])
theorem t227274_ok : checkTreeNode 11 72 16 [1,8,5,12,11,7,3,0,4,2] [15] [] t227274 = true := by
  dsimp only [t227274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229293_ok,t229294_ok]
  decide +kernel
def t227273 : CertTree := (.conflictDup 4 6 7 9)
theorem t227273_ok : checkTreeNode 11 72 16 [1,8,5,11,12,7,3,15,4,2] [] [] t227273 = true := by
  decide +kernel
def t227272 : CertTree := (.advance 2 4 t229292)
theorem t227272_ok : checkTreeNode 11 72 16 [1,8,5,11,12,7,3,0,4,2] [15] [] t227272 = true := by
  dsimp only [t227272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229292_ok]
  decide +kernel
def t223450 : CertTree := (.branch false t227274 [(7,t227275)])
theorem t223450_ok : checkTreeNode 11 72 15 [1,8,5,12,11,7,3,0,4,2] [] [] t223450 = true := by
  dsimp only [t223450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227274_ok,t227275_ok]
  decide +kernel
def t223449 : CertTree := (.branch false t227272 [(7,t227273)])
theorem t223449_ok : checkTreeNode 11 72 15 [1,8,5,11,12,7,3,0,4,2] [] [] t223449 = true := by
  dsimp only [t223449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227272_ok,t227273_ok]
  decide +kernel
def t223448 : CertTree := (.conflictDup 0 3 8 10)
theorem t223448_ok : checkTreeNode 11 72 15 [1,9,6,11,13,5,3,4,14,2] [] [] t223448 = true := by
  decide +kernel
def t223447 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223447_ok : checkTreeNode 11 72 15 [1,9,6,11,13,5,3,4,0,2] [14] [] t223447 = true := by
  decide +kernel
def t214473 : CertTree := (.conflictDup 0 3 7 9)
theorem t214473_ok : checkTreeNode 11 72 14 [1,11,5,0,8,7,3,13,4,2] [9] [] t214473 = true := by
  decide +kernel
def t214472 : CertTree := (.conflictDup 2 4 4 7)
theorem t214472_ok : checkTreeNode 11 72 14 [1,11,5,13,8,7,3,0,4,2] [9] [] t214472 = true := by
  decide +kernel
def t214471 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t214471_ok : checkTreeNode 11 72 14 [1,11,5,0,8,7,3,0,4,2] [13,9] [] t214471 = true := by
  decide +kernel
def t214470 : CertTree := (.advance 0 3 t223450)
theorem t214470_ok : checkTreeNode 11 72 14 [1,8,5,12,11,7,3,0,4,2] [] [] t214470 = true := by
  dsimp only [t214470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223450_ok]
  decide +kernel
def t214469 : CertTree := (.advance 0 3 t223449)
theorem t214469_ok : checkTreeNode 11 72 14 [1,8,5,11,12,7,3,0,4,2] [] [] t214469 = true := by
  dsimp only [t214469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223449_ok]
  decide +kernel
def t214468 : CertTree := (.conflictDup 0 4 6 10)
theorem t214468_ok : checkTreeNode 11 72 14 [1,9,5,7,0,8,3,13,4,2] [] [] t214468 = true := by
  decide +kernel
def t214467 : CertTree := (.conflictDup 1 4 4 6)
theorem t214467_ok : checkTreeNode 11 72 14 [1,9,5,7,13,8,3,0,4,2] [] [] t214467 = true := by
  decide +kernel
def t214466 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t214466_ok : checkTreeNode 11 72 14 [1,9,5,7,0,8,3,0,4,2] [13] [] t214466 = true := by
  decide +kernel
def t214465 : CertTree := (.conflictDup 1 3 8 10)
theorem t214465_ok : checkTreeNode 11 72 14 [1,9,6,11,0,5,3,4,13,2] [] [] t214465 = true := by
  decide +kernel
def t214464 : CertTree := (.branch false t223447 [(8,t223448)])
theorem t214464_ok : checkTreeNode 11 72 14 [1,9,6,11,13,5,3,4,0,2] [] [] t214464 = true := by
  dsimp only [t214464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223447_ok,t223448_ok]
  decide +kernel
def t214463 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214463_ok : checkTreeNode 11 72 14 [1,9,6,11,0,5,3,4,0,2] [13] [] t214463 = true := by
  decide +kernel
def t214462 : CertTree := (.conflictDup 5 7 7 10)
theorem t214462_ok : checkTreeNode 11 72 14 [1,8,0,6,5,13,3,4,10,2] [] [] t214462 = true := by
  decide +kernel
def t214461 : CertTree := (.conflictDup 2 4 6 10)
theorem t214461_ok : checkTreeNode 11 72 14 [1,8,13,6,5,0,3,4,10,2] [] [] t214461 = true := by
  decide +kernel
def t214460 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214460_ok : checkTreeNode 11 72 14 [1,8,0,6,5,0,3,4,10,2] [13] [] t214460 = true := by
  decide +kernel
def t196258 : CertTree := (.branch false t214471 [(3,t214472),(7,t214473)])
theorem t196258_ok : checkTreeNode 11 72 13 [1,11,5,0,8,7,3,0,4,2] [9] [] t196258 = true := by
  dsimp only [t196258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214471_ok,t214472_ok,t214473_ok]
  decide +kernel
def t196257 : CertTree := (.conflictDup 4 6 7 10)
theorem t196257_ok : checkTreeNode 11 72 13 [1,8,5,0,11,7,3,12,4,2] [] [] t196257 = true := by
  decide +kernel
def t196256 : CertTree := (.advance 1 3 t214470)
theorem t196256_ok : checkTreeNode 11 72 13 [1,8,5,12,11,7,3,0,4,2] [] [] t196256 = true := by
  dsimp only [t196256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214470_ok]
  decide +kernel
def t196255 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t196255_ok : checkTreeNode 11 72 13 [1,8,5,0,11,7,3,0,4,2] [12] [] t196255 = true := by
  decide +kernel
def t196254 : CertTree := (.conflictDup 2 4 7 9)
theorem t196254_ok : checkTreeNode 11 72 13 [1,8,5,11,0,7,3,12,4,2] [] [] t196254 = true := by
  decide +kernel
def t196253 : CertTree := (.advance 1 3 t214469)
theorem t196253_ok : checkTreeNode 11 72 13 [1,8,5,11,12,7,3,0,4,2] [] [] t196253 = true := by
  dsimp only [t196253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214469_ok]
  decide +kernel
def t196252 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t196252_ok : checkTreeNode 11 72 13 [1,8,5,11,0,7,3,0,4,2] [12] [] t196252 = true := by
  decide +kernel
def t196251 : CertTree := (.branch false t214466 [(4,t214467),(7,t214468)])
theorem t196251_ok : checkTreeNode 11 72 13 [1,9,5,7,0,8,3,0,4,2] [] [] t196251 = true := by
  dsimp only [t196251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214466_ok,t214467_ok,t214468_ok]
  decide +kernel
def t196250 : CertTree := (.branch false t214463 [(4,t214464),(8,t214465)])
theorem t196250_ok : checkTreeNode 11 72 13 [1,9,6,11,0,5,3,4,0,2] [] [] t196250 = true := by
  dsimp only [t196250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214463_ok,t214464_ok,t214465_ok]
  decide +kernel
def t196249 : CertTree := (.conflictDup 2 4 8 10)
theorem t196249_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,3,4,12,2] [] [] t196249 = true := by
  decide +kernel
def t196248 : CertTree := (.conflictDup 2 5 5 8)
theorem t196248_ok : checkTreeNode 11 72 13 [1,9,8,6,5,12,3,4,0,2] [] [] t196248 = true := by
  decide +kernel
def t196247 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196247_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,3,4,0,2] [12] [] t196247 = true := by
  decide +kernel
def t196246 : CertTree := (.branch false t214460 [(2,t214461),(5,t214462)])
theorem t196246_ok : checkTreeNode 11 72 13 [1,8,0,6,5,0,3,4,10,2] [] [] t196246 = true := by
  dsimp only [t196246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214460_ok,t214461_ok,t214462_ok]
  decide +kernel
def t196245 : CertTree := (.conflictDup 1 3 7 10)
theorem t196245_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,3,4,12,2] [] [] t196245 = true := by
  decide +kernel
def t196244 : CertTree := (.conflictDup 0 3 5 8)
theorem t196244_ok : checkTreeNode 11 72 13 [1,8,10,6,5,12,3,4,0,2] [] [] t196244 = true := by
  decide +kernel
def t196243 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196243_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,3,4,0,2] [12] [] t196243 = true := by
  decide +kernel
def t167677 : CertTree := (.conflictDup 3 5 7 10)
theorem t167677_ok : checkTreeNode 11 72 12 [1,0,5,9,8,7,3,11,4,2] [] [] t167677 = true := by
  decide +kernel
def t167676 : CertTree := (.conflictDup 0 3 3 5)
theorem t167676_ok : checkTreeNode 11 72 12 [1,11,5,9,8,7,3,0,4,2] [] [] t167676 = true := by
  decide +kernel
def t167675 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167675_ok : checkTreeNode 11 72 12 [1,0,5,9,8,7,3,0,4,2] [11] [] t167675 = true := by
  decide +kernel
def t167674 : CertTree := (.conflictDup 4 6 7 9)
theorem t167674_ok : checkTreeNode 11 72 12 [1,0,5,0,8,7,3,11,4,2] [9] [] t167674 = true := by
  decide +kernel
def t167673 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t167673_ok : checkTreeNode 11 72 12 [1,0,5,11,8,7,3,0,4,2] [9] [] t167673 = true := by
  decide +kernel
def t167672 : CertTree := (.advance 0 2 t196258)
theorem t167672_ok : checkTreeNode 11 72 12 [1,11,5,0,8,7,3,0,4,2] [9] [] t167672 = true := by
  dsimp only [t167672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196258_ok]
  decide +kernel
def t167671 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t167671_ok : checkTreeNode 11 72 12 [1,0,5,0,8,7,3,0,4,2] [11,9] [] t167671 = true := by
  decide +kernel
def t167670 : CertTree := (.conflictDup 3 5 7 10)
theorem t167670_ok : checkTreeNode 11 72 12 [1,0,5,8,9,7,3,11,4,2] [] [] t167670 = true := by
  decide +kernel
def t167669 : CertTree := (.conflictDup 1 3 4 6)
theorem t167669_ok : checkTreeNode 11 72 12 [1,11,5,8,9,7,3,0,4,2] [] [] t167669 = true := by
  decide +kernel
def t167668 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167668_ok : checkTreeNode 11 72 12 [1,0,5,8,9,7,3,0,4,2] [11] [] t167668 = true := by
  decide +kernel
def t167667 : CertTree := (.conflictDup 0 3 6 8)
theorem t167667_ok : checkTreeNode 11 72 12 [1,8,5,0,0,7,3,11,4,2] [] [] t167667 = true := by
  decide +kernel
def t167666 : CertTree := (.branch false t196255 [(3,t196256),(7,t196257)])
theorem t167666_ok : checkTreeNode 11 72 12 [1,8,5,0,11,7,3,0,4,2] [] [] t167666 = true := by
  dsimp only [t167666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196255_ok,t196256_ok,t196257_ok]
  decide +kernel
def t167665 : CertTree := (.branch false t196252 [(4,t196253),(7,t196254)])
theorem t167665_ok : checkTreeNode 11 72 12 [1,8,5,11,0,7,3,0,4,2] [] [] t167665 = true := by
  dsimp only [t167665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196252_ok,t196253_ok,t196254_ok]
  decide +kernel
def t167664 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t167664_ok : checkTreeNode 11 72 12 [1,8,5,0,0,7,3,0,4,2] [11] [] t167664 = true := by
  decide +kernel
def t167663 : CertTree := (.conflictDup 3 5 7 10)
theorem t167663_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,3,11,4,2] [] [] t167663 = true := by
  decide +kernel
def t167662 : CertTree := (.conflictDup 0 3 5 7)
theorem t167662_ok : checkTreeNode 11 72 12 [1,8,5,10,7,11,3,0,4,2] [] [] t167662 = true := by
  decide +kernel
def t167661 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t167661_ok : checkTreeNode 11 72 12 [1,8,5,10,7,0,3,0,4,2] [11] [] t167661 = true := by
  decide +kernel
def t167660 : CertTree := (.conflictDup 0 3 6 8)
theorem t167660_ok : checkTreeNode 11 72 12 [1,8,5,0,7,0,3,11,4,2] [10] [] t167660 = true := by
  decide +kernel
def t167659 : CertTree := (.conflictDup 0 3 5 7)
theorem t167659_ok : checkTreeNode 11 72 12 [1,8,5,0,7,11,3,0,4,2] [10] [] t167659 = true := by
  decide +kernel
def t167658 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t167658_ok : checkTreeNode 11 72 12 [1,8,5,11,7,0,3,0,4,2] [10] [] t167658 = true := by
  decide +kernel
def t167657 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167657_ok : checkTreeNode 11 72 12 [1,8,5,0,7,0,3,0,4,2] [11,10] [] t167657 = true := by
  decide +kernel
def t167656 : CertTree := (.advance 2 4 t196251)
theorem t167656_ok : checkTreeNode 11 72 12 [1,9,5,7,0,8,3,0,4,2] [] [] t167656 = true := by
  dsimp only [t167656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196251_ok]
  decide +kernel
def t167655 : CertTree := (.conflictDup 3 5 7 10)
theorem t167655_ok : checkTreeNode 11 72 12 [1,8,5,7,10,0,3,11,4,2] [] [] t167655 = true := by
  decide +kernel
def t167654 : CertTree := (.conflictDup 0 3 5 7)
theorem t167654_ok : checkTreeNode 11 72 12 [1,8,5,7,10,11,3,0,4,2] [] [] t167654 = true := by
  decide +kernel
def t167653 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167653_ok : checkTreeNode 11 72 12 [1,8,5,7,10,0,3,0,4,2] [11] [] t167653 = true := by
  decide +kernel
def t167652 : CertTree := (.conflictDup 2 4 7 9)
theorem t167652_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,3,11,4,2] [] [] t167652 = true := by
  decide +kernel
def t167651 : CertTree := (.conflictDup 0 4 4 7)
theorem t167651_ok : checkTreeNode 11 72 12 [1,7,5,10,9,11,3,0,4,2] [] [] t167651 = true := by
  decide +kernel
def t167650 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t167650_ok : checkTreeNode 11 72 12 [1,7,5,10,9,0,3,0,4,2] [11] [] t167650 = true := by
  decide +kernel
def t167649 : CertTree := (.conflictDup 2 4 6 8)
theorem t167649_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,3,11,4,2] [] [] t167649 = true := by
  decide +kernel
def t167648 : CertTree := (.conflictDup 2 4 5 7)
theorem t167648_ok : checkTreeNode 11 72 12 [1,7,5,9,10,11,3,0,4,2] [] [] t167648 = true := by
  decide +kernel
def t167647 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t167647_ok : checkTreeNode 11 72 12 [1,7,5,9,10,0,3,0,4,2] [11] [] t167647 = true := by
  decide +kernel
def t167646 : CertTree := (.conflictDup 1 3 7 9)
theorem t167646_ok : checkTreeNode 11 72 12 [1,9,6,0,0,5,3,4,11,2] [] [] t167646 = true := by
  decide +kernel
def t167645 : CertTree := (.conflictDup 0 3 4 6)
theorem t167645_ok : checkTreeNode 11 72 12 [1,9,6,0,11,5,3,4,0,2] [] [] t167645 = true := by
  decide +kernel
def t167644 : CertTree := (.advance 5 8 t196250)
theorem t167644_ok : checkTreeNode 11 72 12 [1,9,6,11,0,5,3,4,0,2] [] [] t167644 = true := by
  dsimp only [t167644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196250_ok]
  decide +kernel
def t167643 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t167643_ok : checkTreeNode 11 72 12 [1,9,6,0,0,5,3,4,0,2] [11] [] t167643 = true := by
  decide +kernel
def t167642 : CertTree := (.branch false t196247 [(5,t196248),(8,t196249)])
theorem t167642_ok : checkTreeNode 11 72 12 [1,9,8,6,5,0,3,4,0,2] [] [] t167642 = true := by
  dsimp only [t167642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196247_ok,t196248_ok,t196249_ok]
  decide +kernel
def t167641 : CertTree := (.advance 8 10 t196246)
theorem t167641_ok : checkTreeNode 11 72 12 [1,8,0,6,5,0,3,4,10,2] [] [] t167641 = true := by
  dsimp only [t167641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196246_ok]
  decide +kernel
def t167640 : CertTree := (.branch false t196243 [(5,t196244),(8,t196245)])
theorem t167640_ok : checkTreeNode 11 72 12 [1,8,10,6,5,0,3,4,0,2] [] [] t167640 = true := by
  dsimp only [t167640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196243_ok,t196244_ok,t196245_ok]
  decide +kernel
def t167639 : CertTree := (.conflictDup 3 5 8 10)
theorem t167639_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,3,4,11,2] [] [] t167639 = true := by
  decide +kernel
def t167638 : CertTree := (.conflictDup 2 4 5 7)
theorem t167638_ok : checkTreeNode 11 72 12 [1,9,6,8,5,11,3,4,0,2] [] [] t167638 = true := by
  decide +kernel
def t167637 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167637_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,3,4,0,2] [11] [] t167637 = true := by
  decide +kernel
def t131114 : CertTree := (.branch false t167675 [(1,t167676),(7,t167677)])
theorem t131114_ok : checkTreeNode 11 72 11 [1,0,5,9,8,7,3,0,4,2] [] [] t131114 = true := by
  dsimp only [t131114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167675_ok,t167676_ok,t167677_ok]
  decide +kernel
def t131113 : CertTree := (.branch false t167671 [(1,t167672),(3,t167673),(7,t167674)])
theorem t131113_ok : checkTreeNode 11 72 11 [1,0,5,0,8,7,3,0,4,2] [9] [] t131113 = true := by
  dsimp only [t131113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167671_ok,t167672_ok,t167673_ok,t167674_ok]
  decide +kernel
def t131112 : CertTree := (.branch false t167668 [(1,t167669),(7,t167670)])
theorem t131112_ok : checkTreeNode 11 72 11 [1,0,5,8,9,7,3,0,4,2] [] [] t131112 = true := by
  dsimp only [t131112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167668_ok,t167669_ok,t167670_ok]
  decide +kernel
def t131111 : CertTree := (.branch false t167664 [(3,t167665),(4,t167666),(7,t167667)])
theorem t131111_ok : checkTreeNode 11 72 11 [1,8,5,0,0,7,3,0,4,2] [] [] t131111 = true := by
  dsimp only [t131111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167664_ok,t167665_ok,t167666_ok,t167667_ok]
  decide +kernel
def t131110 : CertTree := (.conflictDup 3 5 7 10)
theorem t131110_ok : checkTreeNode 11 72 11 [1,0,5,9,7,8,3,10,4,2] [] [] t131110 = true := by
  decide +kernel
def t131109 : CertTree := (.conflictDup 0 2 5 7)
theorem t131109_ok : checkTreeNode 11 72 11 [1,10,5,9,7,8,3,0,4,2] [] [] t131109 = true := by
  decide +kernel
def t131108 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131108_ok : checkTreeNode 11 72 11 [1,0,5,9,7,8,3,0,4,2] [10] [] t131108 = true := by
  decide +kernel
def t131107 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t131107_ok : checkTreeNode 11 72 11 [1,0,5,0,7,8,3,10,4,2] [9] [] t131107 = true := by
  decide +kernel
def t131106 : CertTree := (.conflictDup 2 4 4 6)
theorem t131106_ok : checkTreeNode 11 72 11 [1,0,5,10,7,8,3,0,4,2] [9] [] t131106 = true := by
  decide +kernel
def t131105 : CertTree := (.conflictDup 0 2 5 7)
theorem t131105_ok : checkTreeNode 11 72 11 [1,10,5,0,7,8,3,0,4,2] [9] [] t131105 = true := by
  decide +kernel
def t131104 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131104_ok : checkTreeNode 11 72 11 [1,0,5,0,7,8,3,0,4,2] [10,9] [] t131104 = true := by
  decide +kernel
def t131103 : CertTree := (.conflictDup 4 6 7 10)
theorem t131103_ok : checkTreeNode 11 72 11 [1,0,5,8,7,9,3,10,4,2] [] [] t131103 = true := by
  decide +kernel
def t131102 : CertTree := (.conflictDup 0 3 4 6)
theorem t131102_ok : checkTreeNode 11 72 11 [1,10,5,8,7,9,3,0,4,2] [] [] t131102 = true := by
  decide +kernel
def t131101 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131101_ok : checkTreeNode 11 72 11 [1,0,5,8,7,9,3,0,4,2] [10] [] t131101 = true := by
  decide +kernel
def t131100 : CertTree := (.conflictDup 0 3 7 9)
theorem t131100_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,3,10,4,2] [] [] t131100 = true := by
  decide +kernel
def t131099 : CertTree := (.conflictDup 1 3 5 7)
theorem t131099_ok : checkTreeNode 11 72 11 [1,8,5,0,7,10,3,0,4,2] [] [] t131099 = true := by
  decide +kernel
def t131098 : CertTree := (.branch false t167661 [(5,t167662),(7,t167663)])
theorem t131098_ok : checkTreeNode 11 72 11 [1,8,5,10,7,0,3,0,4,2] [] [] t131098 = true := by
  dsimp only [t131098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167661_ok,t167662_ok,t167663_ok]
  decide +kernel
def t131097 : CertTree := (.branch false t167657 [(3,t167658),(5,t167659),(7,t167660)])
theorem t131097_ok : checkTreeNode 11 72 11 [1,8,5,0,7,0,3,0,4,2] [10] [] t131097 = true := by
  dsimp only [t131097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167657_ok,t167658_ok,t167659_ok,t167660_ok]
  decide +kernel
def t131096 : CertTree := (.conflictDup 4 6 7 10)
theorem t131096_ok : checkTreeNode 11 72 11 [1,0,5,0,7,9,3,10,4,2] [8] [] t131096 = true := by
  decide +kernel
def t131095 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131095_ok : checkTreeNode 11 72 11 [1,0,5,10,7,9,3,0,4,2] [8] [] t131095 = true := by
  decide +kernel
def t131094 : CertTree := (.conflictDup 0 3 4 6)
theorem t131094_ok : checkTreeNode 11 72 11 [1,10,5,0,7,9,3,0,4,2] [8] [] t131094 = true := by
  decide +kernel
def t131093 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131093_ok : checkTreeNode 11 72 11 [1,0,5,0,7,9,3,0,4,2] [10,8] [] t131093 = true := by
  decide +kernel
def t131092 : CertTree := (.conflictDup 3 5 7 10)
theorem t131092_ok : checkTreeNode 11 72 11 [1,0,5,7,9,8,3,10,4,2] [] [] t131092 = true := by
  decide +kernel
def t131091 : CertTree := (.conflictDup 0 2 5 7)
theorem t131091_ok : checkTreeNode 11 72 11 [1,10,5,7,9,8,3,0,4,2] [] [] t131091 = true := by
  decide +kernel
def t131090 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131090_ok : checkTreeNode 11 72 11 [1,0,5,7,9,8,3,0,4,2] [10] [] t131090 = true := by
  decide +kernel
def t131089 : CertTree := (.advance 5 7 t167656)
theorem t131089_ok : checkTreeNode 11 72 11 [1,9,5,7,0,8,3,0,4,2] [] [] t131089 = true := by
  dsimp only [t131089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167656_ok]
  decide +kernel
def t131088 : CertTree := (.conflictDup 0 3 7 9)
theorem t131088_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,3,10,4,2] [] [] t131088 = true := by
  decide +kernel
def t131087 : CertTree := (.conflictDup 1 3 5 7)
theorem t131087_ok : checkTreeNode 11 72 11 [1,8,5,7,0,10,3,0,4,2] [] [] t131087 = true := by
  decide +kernel
def t131086 : CertTree := (.branch false t167653 [(5,t167654),(7,t167655)])
theorem t131086_ok : checkTreeNode 11 72 11 [1,8,5,7,10,0,3,0,4,2] [] [] t131086 = true := by
  dsimp only [t131086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167653_ok,t167654_ok,t167655_ok]
  decide +kernel
def t131085 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t131085_ok : checkTreeNode 11 72 11 [1,8,5,7,0,0,3,0,4,2] [10] [] t131085 = true := by
  decide +kernel
def t131084 : CertTree := (.conflictDup 0 3 6 8)
theorem t131084_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,3,10,4,2] [] [] t131084 = true := by
  decide +kernel
def t131083 : CertTree := (.conflictDup 0 3 5 7)
theorem t131083_ok : checkTreeNode 11 72 11 [1,7,5,0,9,10,3,0,4,2] [] [] t131083 = true := by
  decide +kernel
def t131082 : CertTree := (.branch false t167650 [(5,t167651),(7,t167652)])
theorem t131082_ok : checkTreeNode 11 72 11 [1,7,5,10,9,0,3,0,4,2] [] [] t131082 = true := by
  dsimp only [t131082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167650_ok,t167651_ok,t167652_ok]
  decide +kernel
def t131081 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t131081_ok : checkTreeNode 11 72 11 [1,7,5,0,9,0,3,0,4,2] [10] [] t131081 = true := by
  decide +kernel
def t131080 : CertTree := (.conflictDup 2 4 7 9)
theorem t131080_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,3,10,4,2] [] [] t131080 = true := by
  decide +kernel
def t131079 : CertTree := (.conflictDup 0 3 5 7)
theorem t131079_ok : checkTreeNode 11 72 11 [1,7,5,9,0,10,3,0,4,2] [] [] t131079 = true := by
  decide +kernel
def t131078 : CertTree := (.branch false t167647 [(5,t167648),(7,t167649)])
theorem t131078_ok : checkTreeNode 11 72 11 [1,7,5,9,10,0,3,0,4,2] [] [] t131078 = true := by
  dsimp only [t131078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167647_ok,t167648_ok,t167649_ok]
  decide +kernel
def t131077 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t131077_ok : checkTreeNode 11 72 11 [1,7,5,9,0,0,3,0,4,2] [10] [] t131077 = true := by
  decide +kernel
def t131076 : CertTree := (.branch false t167643 [(3,t167644),(4,t167645),(8,t167646)])
theorem t131076_ok : checkTreeNode 11 72 11 [1,9,6,0,0,5,3,4,0,2] [] [] t131076 = true := by
  dsimp only [t131076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167643_ok,t167644_ok,t167645_ok,t167646_ok]
  decide +kernel
def t131075 : CertTree := (.advance 3 5 t167642)
theorem t131075_ok : checkTreeNode 11 72 11 [1,9,8,6,5,0,3,4,0,2] [] [] t131075 = true := by
  dsimp only [t131075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167642_ok]
  decide +kernel
def t131074 : CertTree := (.advance 3 5 t167641)
theorem t131074_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,3,4,10,2] [] [] t131074 = true := by
  dsimp only [t131074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167641_ok]
  decide +kernel
def t131073 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t131073_ok : checkTreeNode 11 72 11 [1,8,0,6,5,10,3,4,0,2] [] [] t131073 = true := by
  decide +kernel
def t131072 : CertTree := (.advance 3 5 t167640)
theorem t131072_ok : checkTreeNode 11 72 11 [1,8,10,6,5,0,3,4,0,2] [] [] t131072 = true := by
  dsimp only [t131072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167640_ok]
  decide +kernel
def t131071 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t131071_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,3,4,0,2] [10] [] t131071 = true := by
  decide +kernel
def t131070 : CertTree := (.branch false t167637 [(5,t167638),(8,t167639)])
theorem t131070_ok : checkTreeNode 11 72 11 [1,9,6,8,5,0,3,4,0,2] [] [] t131070 = true := by
  dsimp only [t131070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167637_ok,t167638_ok,t167639_ok]
  decide +kernel
def t131069 : CertTree := (.conflictDup 1 3 7 9)
theorem t131069_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,3,4,10,2] [] [] t131069 = true := by
  decide +kernel
def t131068 : CertTree := (.conflictDup 0 3 4 6)
theorem t131068_ok : checkTreeNode 11 72 11 [1,8,6,0,5,10,3,4,0,2] [] [] t131068 = true := by
  decide +kernel
def t131067 : CertTree := (.conflictDup 0 3 3 5)
theorem t131067_ok : checkTreeNode 11 72 11 [1,8,6,10,5,0,3,4,0,2] [] [] t131067 = true := by
  decide +kernel
def t131066 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131066_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,3,4,0,2] [10] [] t131066 = true := by
  decide +kernel
def t91406 : CertTree := (.conflictDup 4 6 7 10)
theorem t91406_ok : checkTreeNode 11 72 10 [1,0,5,0,8,7,3,9,4,2] [] [] t91406 = true := by
  decide +kernel
def t91405 : CertTree := (.advance 5 7 t131114)
theorem t91405_ok : checkTreeNode 11 72 10 [1,0,5,9,8,7,3,0,4,2] [] [] t91405 = true := by
  dsimp only [t91405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131114_ok]
  decide +kernel
def t91404 : CertTree := (.conflictDup 0 2 5 7)
theorem t91404_ok : checkTreeNode 11 72 10 [1,9,5,0,8,7,3,0,4,2] [] [] t91404 = true := by
  decide +kernel
def t91403 : CertTree := (.advance 5 7 t131113)
theorem t91403_ok : checkTreeNode 11 72 10 [1,0,5,0,8,7,3,0,4,2] [9] [] t91403 = true := by
  dsimp only [t91403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131113_ok]
  decide +kernel
def t91402 : CertTree := (.conflictDup 2 4 7 9)
theorem t91402_ok : checkTreeNode 11 72 10 [1,0,5,8,0,7,3,9,4,2] [] [] t91402 = true := by
  decide +kernel
def t91401 : CertTree := (.advance 5 7 t131112)
theorem t91401_ok : checkTreeNode 11 72 10 [1,0,5,8,9,7,3,0,4,2] [] [] t91401 = true := by
  dsimp only [t91401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131112_ok]
  decide +kernel
def t91400 : CertTree := (.conflictDup 0 2 5 7)
theorem t91400_ok : checkTreeNode 11 72 10 [1,9,5,8,0,7,3,0,4,2] [] [] t91400 = true := by
  decide +kernel
def t91399 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t91399_ok : checkTreeNode 11 72 10 [1,0,5,8,0,7,3,0,4,2] [9] [] t91399 = true := by
  decide +kernel
def t91398 : CertTree := (.advance 5 7 t131111)
theorem t91398_ok : checkTreeNode 11 72 10 [1,8,5,0,0,7,3,0,4,2] [] [] t91398 = true := by
  dsimp only [t91398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131111_ok]
  decide +kernel
def t91397 : CertTree := (.conflictDup 5 7 7 9)
theorem t91397_ok : checkTreeNode 11 72 10 [1,0,5,0,7,9,3,8,4,2] [] [] t91397 = true := by
  decide +kernel
def t91396 : CertTree := (.conflictDup 2 4 7 10)
theorem t91396_ok : checkTreeNode 11 72 10 [1,0,5,9,7,0,3,8,4,2] [] [] t91396 = true := by
  decide +kernel
def t91395 : CertTree := (.conflictDup 1 3 7 10)
theorem t91395_ok : checkTreeNode 11 72 10 [1,9,5,0,7,0,3,8,4,2] [] [] t91395 = true := by
  decide +kernel
def t91394 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91394_ok : checkTreeNode 11 72 10 [1,0,5,0,7,0,3,8,4,2] [9] [] t91394 = true := by
  decide +kernel
def t91393 : CertTree := (.conflictDup 4 6 7 10)
theorem t91393_ok : checkTreeNode 11 72 10 [1,0,5,0,7,8,3,9,4,2] [] [] t91393 = true := by
  decide +kernel
def t91392 : CertTree := (.branch false t131108 [(1,t131109),(7,t131110)])
theorem t91392_ok : checkTreeNode 11 72 10 [1,0,5,9,7,8,3,0,4,2] [] [] t91392 = true := by
  dsimp only [t91392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131108_ok,t131109_ok,t131110_ok]
  decide +kernel
def t91391 : CertTree := (.conflictDup 0 3 4 6)
theorem t91391_ok : checkTreeNode 11 72 10 [1,9,5,0,7,8,3,0,4,2] [] [] t91391 = true := by
  decide +kernel
def t91390 : CertTree := (.branch false t131104 [(1,t131105),(3,t131106),(7,t131107)])
theorem t91390_ok : checkTreeNode 11 72 10 [1,0,5,0,7,8,3,0,4,2] [9] [] t91390 = true := by
  dsimp only [t91390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131104_ok,t131105_ok,t131106_ok,t131107_ok]
  decide +kernel
def t91389 : CertTree := (.conflictDup 3 5 7 10)
theorem t91389_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,3,9,4,2] [] [] t91389 = true := by
  decide +kernel
def t91388 : CertTree := (.branch false t131101 [(1,t131102),(7,t131103)])
theorem t91388_ok : checkTreeNode 11 72 10 [1,0,5,8,7,9,3,0,4,2] [] [] t91388 = true := by
  dsimp only [t91388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131101_ok,t131102_ok,t131103_ok]
  decide +kernel
def t91387 : CertTree := (.conflictDup 0 3 3 5)
theorem t91387_ok : checkTreeNode 11 72 10 [1,9,5,8,7,0,3,0,4,2] [] [] t91387 = true := by
  decide +kernel
def t91386 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t91386_ok : checkTreeNode 11 72 10 [1,0,5,8,7,0,3,0,4,2] [9] [] t91386 = true := by
  decide +kernel
def t91385 : CertTree := (.branch false t131097 [(3,t131098),(5,t131099),(7,t131100)])
theorem t91385_ok : checkTreeNode 11 72 10 [1,8,5,0,7,0,3,0,4,2] [] [] t91385 = true := by
  dsimp only [t91385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131097_ok,t131098_ok,t131099_ok,t131100_ok]
  decide +kernel
def t91384 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91384_ok : checkTreeNode 11 72 10 [1,0,5,0,7,0,3,9,4,2] [8] [] t91384 = true := by
  decide +kernel
def t91383 : CertTree := (.branch false t131093 [(1,t131094),(3,t131095),(7,t131096)])
theorem t91383_ok : checkTreeNode 11 72 10 [1,0,5,0,7,9,3,0,4,2] [8] [] t91383 = true := by
  dsimp only [t91383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131093_ok,t131094_ok,t131095_ok,t131096_ok]
  decide +kernel
def t91382 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91382_ok : checkTreeNode 11 72 10 [1,0,5,9,7,0,3,0,4,2] [8] [] t91382 = true := by
  decide +kernel
def t91381 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c731458a41842082102),(3333,p 0x318c)] [])
theorem t91381_ok : checkTreeNode 11 72 10 [1,9,5,0,7,0,3,0,4,2] [8] [] t91381 = true := by
  decide +kernel
def t91380 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91380_ok : checkTreeNode 11 72 10 [1,0,5,0,7,0,3,0,4,2] [9,8] [] t91380 = true := by
  decide +kernel
def t91379 : CertTree := (.conflictDup 2 4 6 8)
theorem t91379_ok : checkTreeNode 11 72 10 [1,0,5,7,0,8,3,9,4,2] [] [] t91379 = true := by
  decide +kernel
def t91378 : CertTree := (.branch false t131090 [(1,t131091),(7,t131092)])
theorem t91378_ok : checkTreeNode 11 72 10 [1,0,5,7,9,8,3,0,4,2] [] [] t91378 = true := by
  dsimp only [t91378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131090_ok,t131091_ok,t131092_ok]
  decide +kernel
def t91377 : CertTree := (.advance 0 2 t131089)
theorem t91377_ok : checkTreeNode 11 72 10 [1,9,5,7,0,8,3,0,4,2] [] [] t91377 = true := by
  dsimp only [t91377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131089_ok]
  decide +kernel
def t91376 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t91376_ok : checkTreeNode 11 72 10 [1,0,5,7,0,8,3,0,4,2] [9] [] t91376 = true := by
  decide +kernel
def t91375 : CertTree := (.conflictDup 3 5 7 10)
theorem t91375_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,3,9,4,2] [] [] t91375 = true := by
  decide +kernel
def t91374 : CertTree := (.conflictDup 2 4 5 7)
theorem t91374_ok : checkTreeNode 11 72 10 [1,0,5,7,8,9,3,0,4,2] [] [] t91374 = true := by
  decide +kernel
def t91373 : CertTree := (.conflictDup 0 3 3 5)
theorem t91373_ok : checkTreeNode 11 72 10 [1,9,5,7,8,0,3,0,4,2] [] [] t91373 = true := by
  decide +kernel
def t91372 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91372_ok : checkTreeNode 11 72 10 [1,0,5,7,8,0,3,0,4,2] [9] [] t91372 = true := by
  decide +kernel
def t91371 : CertTree := (.branch false t131085 [(4,t131086),(5,t131087),(7,t131088)])
theorem t91371_ok : checkTreeNode 11 72 10 [1,8,5,7,0,0,3,0,4,2] [] [] t91371 = true := by
  dsimp only [t91371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131085_ok,t131086_ok,t131087_ok,t131088_ok]
  decide +kernel
def t91370 : CertTree := (.conflictDup 0 3 7 9)
theorem t91370_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,3,9,4,2] [] [] t91370 = true := by
  decide +kernel
def t91369 : CertTree := (.conflictDup 1 3 5 7)
theorem t91369_ok : checkTreeNode 11 72 10 [1,7,5,0,0,9,3,0,4,2] [] [] t91369 = true := by
  decide +kernel
def t91368 : CertTree := (.branch false t131081 [(3,t131082),(5,t131083),(7,t131084)])
theorem t91368_ok : checkTreeNode 11 72 10 [1,7,5,0,9,0,3,0,4,2] [] [] t91368 = true := by
  dsimp only [t91368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131081_ok,t131082_ok,t131083_ok,t131084_ok]
  decide +kernel
def t91367 : CertTree := (.branch false t131077 [(4,t131078),(5,t131079),(7,t131080)])
theorem t91367_ok : checkTreeNode 11 72 10 [1,7,5,9,0,0,3,0,4,2] [] [] t91367 = true := by
  dsimp only [t91367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131077_ok,t131078_ok,t131079_ok,t131080_ok]
  decide +kernel
def t91366 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e58841842082102),(2857,p 0x6962108)] [])
theorem t91366_ok : checkTreeNode 11 72 10 [1,7,5,0,0,0,3,0,4,2] [9] [] t91366 = true := by
  decide +kernel
def t91365 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t91365_ok : checkTreeNode 11 72 10 [1,0,6,0,0,5,3,4,9,2] [] [] t91365 = true := by
  decide +kernel
def t91364 : CertTree := (.dual 8 [(1,p 0x2a5250292714930f1483122082)] [])
theorem t91364_ok : checkTreeNode 11 72 10 [1,0,6,0,9,5,3,4,0,2] [] [] t91364 = true := by
  decide +kernel
def t91363 : CertTree := (.dual 8 [(1,p 0x54a4a0524e292622394814a3122082)] [])
theorem t91363_ok : checkTreeNode 11 72 10 [1,0,6,9,0,5,3,4,0,2] [] [] t91363 = true := by
  decide +kernel
def t91362 : CertTree := (.advance 0 2 t131076)
theorem t91362_ok : checkTreeNode 11 72 10 [1,9,6,0,0,5,3,4,0,2] [] [] t91362 = true := by
  dsimp only [t91362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131076_ok]
  decide +kernel
def t91361 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t91361_ok : checkTreeNode 11 72 10 [1,0,6,0,0,5,3,4,0,2] [9] [] t91361 = true := by
  decide +kernel
def t91360 : CertTree := (.conflictDup 3 5 8 10)
theorem t91360_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,3,4,9,2] [] [] t91360 = true := by
  decide +kernel
def t91359 : CertTree := (.conflictDup 2 4 4 6)
theorem t91359_ok : checkTreeNode 11 72 10 [1,0,8,6,5,9,3,4,0,2] [] [] t91359 = true := by
  decide +kernel
def t91358 : CertTree := (.advance 0 2 t131075)
theorem t91358_ok : checkTreeNode 11 72 10 [1,9,8,6,5,0,3,4,0,2] [] [] t91358 = true := by
  dsimp only [t91358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131075_ok]
  decide +kernel
def t91357 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91357_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,3,4,0,2] [9] [] t91357 = true := by
  decide +kernel
def t91356 : CertTree := (.branch false t131071 [(2,t131072),(5,t131073),(8,t131074)])
theorem t91356_ok : checkTreeNode 11 72 10 [1,8,0,6,5,0,3,4,0,2] [] [] t91356 = true := by
  dsimp only [t91356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131071_ok,t131072_ok,t131073_ok,t131074_ok]
  decide +kernel
def t91355 : CertTree := (.conflictDup 5 7 8 10)
theorem t91355_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,3,4,9,2] [] [] t91355 = true := by
  decide +kernel
def t91354 : CertTree := (.conflictDup 2 4 5 8)
theorem t91354_ok : checkTreeNode 11 72 10 [1,0,6,9,5,8,3,4,0,2] [] [] t91354 = true := by
  decide +kernel
def t91353 : CertTree := (.conflictDup 1 3 5 8)
theorem t91353_ok : checkTreeNode 11 72 10 [1,9,6,0,5,8,3,4,0,2] [] [] t91353 = true := by
  decide +kernel
def t91352 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91352_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,3,4,0,2] [9] [] t91352 = true := by
  decide +kernel
def t91351 : CertTree := (.conflictDup 3 5 7 9)
theorem t91351_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,3,4,9,2] [] [] t91351 = true := by
  decide +kernel
def t91350 : CertTree := (.conflictDup 2 4 4 6)
theorem t91350_ok : checkTreeNode 11 72 10 [1,0,6,8,5,9,3,4,0,2] [] [] t91350 = true := by
  decide +kernel
def t91349 : CertTree := (.advance 0 2 t131070)
theorem t91349_ok : checkTreeNode 11 72 10 [1,9,6,8,5,0,3,4,0,2] [] [] t91349 = true := by
  dsimp only [t91349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131070_ok]
  decide +kernel
def t91348 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91348_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,3,4,0,2] [9] [] t91348 = true := by
  decide +kernel
def t91347 : CertTree := (.branch false t131066 [(3,t131067),(5,t131068),(8,t131069)])
theorem t91347_ok : checkTreeNode 11 72 10 [1,8,6,0,5,0,3,4,0,2] [] [] t91347 = true := by
  dsimp only [t91347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131066_ok,t131067_ok,t131068_ok,t131069_ok]
  decide +kernel
def t55199 : CertTree := (.dual 10000 [(1250,p 0x3cd1483122082),(208,p 0x3c910830e1882),(417,p 0x34910830e1882)] [])
theorem t55199_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,3,8,4,2] [] [] t55199 = true := by
  decide +kernel
def t55198 : CertTree := (.branch false t91403 [(1,t91404),(3,t91405),(7,t91406)])
theorem t55198_ok : checkTreeNode 11 72 9 [1,0,5,0,8,7,3,0,4,2] [] [] t55198 = true := by
  dsimp only [t55198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91403_ok,t91404_ok,t91405_ok,t91406_ok]
  decide +kernel
def t55197 : CertTree := (.branch false t91399 [(1,t91400),(4,t91401),(7,t91402)])
theorem t55197_ok : checkTreeNode 11 72 9 [1,0,5,8,0,7,3,0,4,2] [] [] t55197 = true := by
  dsimp only [t55197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91399_ok,t91400_ok,t91401_ok,t91402_ok]
  decide +kernel
def t55196 : CertTree := (.advance 0 2 t91398)
theorem t55196_ok : checkTreeNode 11 72 9 [1,8,5,0,0,7,3,0,4,2] [] [] t55196 = true := by
  dsimp only [t55196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91398_ok]
  decide +kernel
def t55195 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t55195_ok : checkTreeNode 11 72 9 [1,0,5,0,0,7,3,0,4,2] [8] [] t55195 = true := by
  decide +kernel
def t55194 : CertTree := (.branch false t91394 [(1,t91395),(3,t91396),(5,t91397)])
theorem t55194_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,3,8,4,2] [] [] t55194 = true := by
  dsimp only [t55194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91394_ok,t91395_ok,t91396_ok,t91397_ok]
  decide +kernel
def t55193 : CertTree := (.branch false t91390 [(1,t91391),(3,t91392),(7,t91393)])
theorem t55193_ok : checkTreeNode 11 72 9 [1,0,5,0,7,8,3,0,4,2] [] [] t55193 = true := by
  dsimp only [t55193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91390_ok,t91391_ok,t91392_ok,t91393_ok]
  decide +kernel
def t55192 : CertTree := (.branch false t91386 [(1,t91387),(5,t91388),(7,t91389)])
theorem t55192_ok : checkTreeNode 11 72 9 [1,0,5,8,7,0,3,0,4,2] [] [] t55192 = true := by
  dsimp only [t55192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91386_ok,t91387_ok,t91388_ok,t91389_ok]
  decide +kernel
def t55191 : CertTree := (.advance 0 2 t91385)
theorem t55191_ok : checkTreeNode 11 72 9 [1,8,5,0,7,0,3,0,4,2] [] [] t55191 = true := by
  dsimp only [t55191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91385_ok]
  decide +kernel
def t55190 : CertTree := (.branch false t91380 [(1,t91381),(3,t91382),(5,t91383),(7,t91384)])
theorem t55190_ok : checkTreeNode 11 72 9 [1,0,5,0,7,0,3,0,4,2] [8] [] t55190 = true := by
  dsimp only [t55190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91380_ok,t91381_ok,t91382_ok,t91383_ok,t91384_ok]
  decide +kernel
def t55189 : CertTree := (.conflictDup 2 4 7 9)
theorem t55189_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,3,8,4,2] [] [] t55189 = true := by
  decide +kernel
def t55188 : CertTree := (.branch false t91376 [(1,t91377),(4,t91378),(7,t91379)])
theorem t55188_ok : checkTreeNode 11 72 9 [1,0,5,7,0,8,3,0,4,2] [] [] t55188 = true := by
  dsimp only [t55188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91376_ok,t91377_ok,t91378_ok,t91379_ok]
  decide +kernel
def t55187 : CertTree := (.branch false t91372 [(1,t91373),(5,t91374),(7,t91375)])
theorem t55187_ok : checkTreeNode 11 72 9 [1,0,5,7,8,0,3,0,4,2] [] [] t55187 = true := by
  dsimp only [t55187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91372_ok,t91373_ok,t91374_ok,t91375_ok]
  decide +kernel
def t55186 : CertTree := (.advance 0 2 t91371)
theorem t55186_ok : checkTreeNode 11 72 9 [1,8,5,7,0,0,3,0,4,2] [] [] t55186 = true := by
  dsimp only [t55186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91371_ok]
  decide +kernel
def t55185 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t55185_ok : checkTreeNode 11 72 9 [1,0,5,7,0,0,3,0,4,2] [8] [] t55185 = true := by
  decide +kernel
def t55184 : CertTree := (.branch false t91366 [(3,t91367),(4,t91368),(5,t91369),(7,t91370)])
theorem t55184_ok : checkTreeNode 11 72 9 [1,7,5,0,0,0,3,0,4,2] [] [] t55184 = true := by
  dsimp only [t55184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91366_ok,t91367_ok,t91368_ok,t91369_ok,t91370_ok]
  decide +kernel
def t55183 : CertTree := (.branch false t91361 [(1,t91362),(3,t91363),(4,t91364),(8,t91365)])
theorem t55183_ok : checkTreeNode 11 72 9 [1,0,6,0,0,5,3,4,0,2] [] [] t55183 = true := by
  dsimp only [t55183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91361_ok,t91362_ok,t91363_ok,t91364_ok,t91365_ok]
  decide +kernel
def t55182 : CertTree := (.dual 4 [(1,p 0x3c631448a1082),(1,p 0x631848a1082)] [])
theorem t55182_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,3,4,8,2] [] [] t55182 = true := by
  decide +kernel
def t55181 : CertTree := (.conflictDup 3 5 5 7)
theorem t55181_ok : checkTreeNode 11 72 9 [1,0,0,6,5,8,3,4,0,2] [] [] t55181 = true := by
  decide +kernel
def t55180 : CertTree := (.branch false t91357 [(1,t91358),(5,t91359),(8,t91360)])
theorem t55180_ok : checkTreeNode 11 72 9 [1,0,8,6,5,0,3,4,0,2] [] [] t55180 = true := by
  dsimp only [t55180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91357_ok,t91358_ok,t91359_ok,t91360_ok]
  decide +kernel
def t55179 : CertTree := (.advance 0 2 t91356)
theorem t55179_ok : checkTreeNode 11 72 9 [1,8,0,6,5,0,3,4,0,2] [] [] t55179 = true := by
  dsimp only [t55179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91356_ok]
  decide +kernel
def t55178 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t55178_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,3,4,0,2] [8] [] t55178 = true := by
  decide +kernel
def t55177 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t55177_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,3,4,8,2] [] [] t55177 = true := by
  decide +kernel
def t55176 : CertTree := (.branch false t91352 [(1,t91353),(3,t91354),(8,t91355)])
theorem t55176_ok : checkTreeNode 11 72 9 [1,0,6,0,5,8,3,4,0,2] [] [] t55176 = true := by
  dsimp only [t55176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91352_ok,t91353_ok,t91354_ok,t91355_ok]
  decide +kernel
def t55175 : CertTree := (.branch false t91348 [(1,t91349),(5,t91350),(8,t91351)])
theorem t55175_ok : checkTreeNode 11 72 9 [1,0,6,8,5,0,3,4,0,2] [] [] t55175 = true := by
  dsimp only [t55175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91348_ok,t91349_ok,t91350_ok,t91351_ok]
  decide +kernel
def t55174 : CertTree := (.advance 0 2 t91347)
theorem t55174_ok : checkTreeNode 11 72 9 [1,8,6,0,5,0,3,4,0,2] [] [] t55174 = true := by
  dsimp only [t55174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91347_ok]
  decide +kernel
def t55173 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t55173_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,3,4,0,2] [8] [] t55173 = true := by
  decide +kernel
def t28463 : CertTree := (.dual 8 [(1,p 0x1334b14830e1882),(1,p 0xf34b14830e1882)] [])
theorem t28463_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,3,7,4,2] [] [] t28463 = true := by
  decide +kernel
def t28462 : CertTree := (.branch false t55195 [(1,t55196),(3,t55197),(4,t55198),(7,t55199)])
theorem t28462_ok : checkTreeNode 11 72 8 [1,0,5,0,0,7,3,0,4,2] [] [] t28462 = true := by
  dsimp only [t28462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55195_ok,t55196_ok,t55197_ok,t55198_ok,t55199_ok]
  decide +kernel
def t28461 : CertTree := (.branch false t55190 [(1,t55191),(3,t55192),(5,t55193),(7,t55194)])
theorem t28461_ok : checkTreeNode 11 72 8 [1,0,5,0,7,0,3,0,4,2] [] [] t28461 = true := by
  dsimp only [t28461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55190_ok,t55191_ok,t55192_ok,t55193_ok,t55194_ok]
  decide +kernel
def t28460 : CertTree := (.branch false t55185 [(1,t55186),(4,t55187),(5,t55188),(7,t55189)])
theorem t28460_ok : checkTreeNode 11 72 8 [1,0,5,7,0,0,3,0,4,2] [] [] t28460 = true := by
  dsimp only [t28460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55185_ok,t55186_ok,t55187_ok,t55188_ok,t55189_ok]
  decide +kernel
def t28459 : CertTree := (.advance 0 2 t55184)
theorem t28459_ok : checkTreeNode 11 72 8 [1,7,5,0,0,0,3,0,4,2] [] [] t28459 = true := by
  dsimp only [t28459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55184_ok]
  decide +kernel
def t28458 : CertTree := (.dual 10003 [(1429,p 0xa9483913cd1483122082),(714,p 0xf14a50a1082)] [])
theorem t28458_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,3,0,4,2] [7] [] t28458 = true := by
  decide +kernel
def t28457 : CertTree := (.advance 5 7 t55183)
theorem t28457_ok : checkTreeNode 11 72 8 [1,0,6,0,0,5,3,4,0,2] [] [] t28457 = true := by
  dsimp only [t28457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55183_ok]
  decide +kernel
def t28456 : CertTree := (.branch false t55178 [(1,t55179),(2,t55180),(5,t55181),(8,t55182)])
theorem t28456_ok : checkTreeNode 11 72 8 [1,0,0,6,5,0,3,4,0,2] [] [] t28456 = true := by
  dsimp only [t28456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55178_ok,t55179_ok,t55180_ok,t55181_ok,t55182_ok]
  decide +kernel
def t28455 : CertTree := (.branch false t55173 [(1,t55174),(3,t55175),(5,t55176),(8,t55177)])
theorem t28455_ok : checkTreeNode 11 72 8 [1,0,6,0,5,0,3,4,0,2] [] [] t28455 = true := by
  dsimp only [t28455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55173_ok,t55174_ok,t55175_ok,t55176_ok,t55177_ok]
  decide +kernel
def t11882 : CertTree := (.branch false t28458 [(1,t28459),(3,t28460),(4,t28461),(5,t28462),(7,t28463)])
theorem t11882_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,3,0,4,2] [] [] t11882 = true := by
  dsimp only [t11882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28458_ok,t28459_ok,t28460_ok,t28461_ok,t28462_ok,t28463_ok]
  decide +kernel
def t11881 : CertTree := (.conflictDup 5 7 8 10)
theorem t11881_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,3,4,6,2] [] [] t11881 = true := by
  decide +kernel
def t11880 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11880_ok : checkTreeNode 11 72 7 [1,0,0,0,6,5,3,4,0,2] [] [] t11880 = true := by
  decide +kernel
def t11879 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11879_ok : checkTreeNode 11 72 7 [1,0,0,6,0,5,3,4,0,2] [] [] t11879 = true := by
  decide +kernel
def t11878 : CertTree := (.advance 6 8 t28457)
theorem t11878_ok : checkTreeNode 11 72 7 [1,0,6,0,0,5,3,4,0,2] [] [] t11878 = true := by
  dsimp only [t11878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28457_ok]
  decide +kernel
def t11877 : CertTree := (.conflictDup 0 2 6 8)
theorem t11877_ok : checkTreeNode 11 72 7 [1,6,0,0,0,5,3,4,0,2] [] [] t11877 = true := by
  decide +kernel
def t11876 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t11876_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,3,4,0,2] [6] [] t11876 = true := by
  decide +kernel
def t11875 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t11875_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,3,4,6,2] [] [] t11875 = true := by
  decide +kernel
def t11874 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11874_ok : checkTreeNode 11 72 7 [1,0,0,0,5,6,3,4,0,2] [] [] t11874 = true := by
  decide +kernel
def t11873 : CertTree := (.advance 6 8 t28456)
theorem t11873_ok : checkTreeNode 11 72 7 [1,0,0,6,5,0,3,4,0,2] [] [] t11873 = true := by
  dsimp only [t11873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28456_ok]
  decide +kernel
def t11872 : CertTree := (.advance 6 8 t28455)
theorem t11872_ok : checkTreeNode 11 72 7 [1,0,6,0,5,0,3,4,0,2] [] [] t11872 = true := by
  dsimp only [t11872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28455_ok]
  decide +kernel
def t11871 : CertTree := (.conflictDup 0 2 6 8)
theorem t11871_ok : checkTreeNode 11 72 7 [1,6,0,0,5,0,3,4,0,2] [] [] t11871 = true := by
  decide +kernel
def t11870 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t11870_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,3,4,0,2] [6] [] t11870 = true := by
  decide +kernel
def t3748 : CertTree := (.advance 8 10 t11882)
theorem t3748_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,3,0,4,2] [] [] t3748 = true := by
  dsimp only [t3748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11882_ok]
  decide +kernel
def t3747 : CertTree := (.conflictDup 0 2 8 10)
theorem t3747_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,3,0,4,2] [] [] t3747 = true := by
  decide +kernel
def t3746 : CertTree := (.dual 10002 [(1364,p 0x1529072279a5922082),(454,p 0x21081e69238a1082),(455,p 0xd14a50a1082)] [])
theorem t3746_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,0,4,2] [5] [] t3746 = true := by
  decide +kernel
def t3745 : CertTree := (.conflictDup 6 8 8 10)
theorem t3745_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,4,5,2] [] [] t3745 = true := by
  decide +kernel
def t3744 : CertTree := (.branch false t11876 [(1,t11877),(2,t11878),(3,t11879),(4,t11880),(8,t11881)])
theorem t3744_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,3,4,0,2] [] [] t3744 = true := by
  dsimp only [t3744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11876_ok,t11877_ok,t11878_ok,t11879_ok,t11880_ok,t11881_ok]
  decide +kernel
def t3743 : CertTree := (.branch false t11870 [(1,t11871),(2,t11872),(3,t11873),(5,t11874),(8,t11875)])
theorem t3743_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,3,4,0,2] [] [] t3743 = true := by
  dsimp only [t3743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11870_ok,t11871_ok,t11872_ok,t11873_ok,t11874_ok,t11875_ok]
  decide +kernel
end Pure11L72
