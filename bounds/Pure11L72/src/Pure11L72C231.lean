import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227893 : CertTree := (.conflictDup 1 4 6 9)
theorem t227893_ok : checkTreeNode 11 72 16 [5,1,15,4,14,7,9,3,8,2] [] [] t227893 = true := by
  decide +kernel
def t227892 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227892_ok : checkTreeNode 11 72 16 [5,1,0,4,14,7,9,3,8,2] [15] [] t227892 = true := by
  decide +kernel
def t224705 : CertTree := (.conflictDup 3 6 6 9)
theorem t224705_ok : checkTreeNode 11 72 15 [6,1,0,4,5,14,12,3,8,2] [] [] t224705 = true := by
  decide +kernel
def t224704 : CertTree := (.conflictDup 0 4 6 10)
theorem t224704_ok : checkTreeNode 11 72 15 [6,1,14,4,5,0,12,3,8,2] [] [] t224704 = true := by
  decide +kernel
def t224703 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224703_ok : checkTreeNode 11 72 15 [6,1,0,4,5,0,12,3,8,2] [14] [] t224703 = true := by
  decide +kernel
def t224702 : CertTree := (.conflictDup 4 6 6 8)
theorem t224702_ok : checkTreeNode 11 72 15 [6,1,0,4,5,12,14,3,8,2] [] [] t224702 = true := by
  decide +kernel
def t224701 : CertTree := (.conflictDup 0 3 3 6)
theorem t224701_ok : checkTreeNode 11 72 15 [6,1,14,4,5,12,0,3,8,2] [] [] t224701 = true := by
  decide +kernel
def t224700 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t224700_ok : checkTreeNode 11 72 15 [6,1,0,4,5,12,0,3,8,2] [14] [] t224700 = true := by
  decide +kernel
def t224699 : CertTree := (.conflictDup 3 6 6 10)
theorem t224699_ok : checkTreeNode 11 72 15 [6,1,0,4,5,14,8,3,10,2] [] [] t224699 = true := by
  decide +kernel
def t224698 : CertTree := (.conflictDup 1 3 7 10)
theorem t224698_ok : checkTreeNode 11 72 15 [6,1,14,4,5,0,8,3,10,2] [] [] t224698 = true := by
  decide +kernel
def t224697 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t224697_ok : checkTreeNode 11 72 15 [6,1,0,4,5,0,8,3,10,2] [14] [] t224697 = true := by
  decide +kernel
def t224696 : CertTree := (.branch false t227892 [(2,t227893)])
theorem t224696_ok : checkTreeNode 11 72 15 [5,1,0,4,14,7,9,3,8,2] [] [] t224696 = true := by
  dsimp only [t224696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227892_ok,t227893_ok]
  decide +kernel
def t224695 : CertTree := (.conflictDup 0 3 6 9)
theorem t224695_ok : checkTreeNode 11 72 15 [5,1,14,4,0,7,9,3,8,2] [] [] t224695 = true := by
  decide +kernel
def t224694 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t224694_ok : checkTreeNode 11 72 15 [5,1,0,4,0,7,9,3,8,2] [14] [] t224694 = true := by
  decide +kernel
def t217480 : CertTree := (.branch false t224703 [(2,t224704),(5,t224705)])
theorem t217480_ok : checkTreeNode 11 72 14 [6,1,0,4,5,0,12,3,8,2] [] [] t217480 = true := by
  dsimp only [t217480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224703_ok,t224704_ok,t224705_ok]
  decide +kernel
def t217479 : CertTree := (.branch false t224700 [(2,t224701),(6,t224702)])
theorem t217479_ok : checkTreeNode 11 72 14 [6,1,0,4,5,12,0,3,8,2] [] [] t217479 = true := by
  dsimp only [t217479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224700_ok,t224701_ok,t224702_ok]
  decide +kernel
def t217478 : CertTree := (.branch false t224697 [(2,t224698),(5,t224699)])
theorem t217478_ok : checkTreeNode 11 72 14 [6,1,0,4,5,0,8,3,10,2] [] [] t217478 = true := by
  dsimp only [t217478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224697_ok,t224698_ok,t224699_ok]
  decide +kernel
def t217477 : CertTree := (.conflictDup 4 6 6 9)
theorem t217477_ok : checkTreeNode 11 72 14 [5,1,0,4,13,8,11,3,7,2] [] [] t217477 = true := by
  decide +kernel
def t217476 : CertTree := (.conflictDup 0 4 6 10)
theorem t217476_ok : checkTreeNode 11 72 14 [5,1,13,4,0,8,11,3,7,2] [] [] t217476 = true := by
  decide +kernel
def t217475 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217475_ok : checkTreeNode 11 72 14 [5,1,0,4,0,8,11,3,7,2] [13] [] t217475 = true := by
  decide +kernel
def t217474 : CertTree := (.conflictDup 3 6 6 9)
theorem t217474_ok : checkTreeNode 11 72 14 [5,1,0,4,11,8,13,3,7,2] [] [] t217474 = true := by
  decide +kernel
def t217473 : CertTree := (.conflictDup 0 3 4 6)
theorem t217473_ok : checkTreeNode 11 72 14 [5,1,13,4,11,8,0,3,7,2] [] [] t217473 = true := by
  decide +kernel
def t217472 : CertTree := (.dual 10004 [(78,p 0xa94730939449c834618828c2),(310,p 0x54939839ca2c418820c2),(620,p 0x2a49cc2c418820c2),(310,p 0x2a41cc2c418820c2),(232,p 0x739c20c6)] [])
theorem t217472_ok : checkTreeNode 11 72 14 [5,1,0,4,11,8,0,3,7,2] [13] [] t217472 = true := by
  decide +kernel
def t217471 : CertTree := (.conflictDup 4 6 6 10)
theorem t217471_ok : checkTreeNode 11 72 14 [5,1,0,4,13,8,7,3,9,2] [] [] t217471 = true := by
  decide +kernel
def t217470 : CertTree := (.conflictDup 1 3 7 10)
theorem t217470_ok : checkTreeNode 11 72 14 [5,1,13,4,0,8,7,3,9,2] [] [] t217470 = true := by
  decide +kernel
def t217469 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217469_ok : checkTreeNode 11 72 14 [5,1,0,4,0,8,7,3,9,2] [13] [] t217469 = true := by
  decide +kernel
def t217468 : CertTree := (.branch false t224694 [(2,t224695),(4,t224696)])
theorem t217468_ok : checkTreeNode 11 72 14 [5,1,0,4,0,7,9,3,8,2] [] [] t217468 = true := by
  dsimp only [t217468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224694_ok,t224695_ok,t224696_ok]
  decide +kernel
def t202792 : CertTree := (.advance 7 10 t217480)
theorem t202792_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,12,3,8,2] [] [] t202792 = true := by
  dsimp only [t202792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217480_ok]
  decide +kernel
def t202791 : CertTree := (.advance 7 10 t217479)
theorem t202791_ok : checkTreeNode 11 72 13 [6,1,0,4,5,12,0,3,8,2] [] [] t202791 = true := by
  dsimp only [t202791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217479_ok]
  decide +kernel
def t202790 : CertTree := (.conflictDup 1 3 7 10)
theorem t202790_ok : checkTreeNode 11 72 13 [6,1,12,4,5,0,0,3,8,2] [] [] t202790 = true := by
  decide +kernel
def t202789 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t202789_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,0,3,8,2] [12] [] t202789 = true := by
  decide +kernel
def t202788 : CertTree := (.advance 7 9 t217478)
theorem t202788_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,8,3,10,2] [] [] t202788 = true := by
  dsimp only [t202788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217478_ok]
  decide +kernel
def t202787 : CertTree := (.branch false t217475 [(2,t217476),(4,t217477)])
theorem t202787_ok : checkTreeNode 11 72 13 [5,1,0,4,0,8,11,3,7,2] [] [] t202787 = true := by
  dsimp only [t202787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217475_ok,t217476_ok,t217477_ok]
  decide +kernel
def t202786 : CertTree := (.branch false t217472 [(2,t217473),(6,t217474)])
theorem t202786_ok : checkTreeNode 11 72 13 [5,1,0,4,11,8,0,3,7,2] [] [] t202786 = true := by
  dsimp only [t202786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217472_ok,t217473_ok,t217474_ok]
  decide +kernel
def t202785 : CertTree := (.branch false t217469 [(2,t217470),(4,t217471)])
theorem t202785_ok : checkTreeNode 11 72 13 [5,1,0,4,0,8,7,3,9,2] [] [] t202785 = true := by
  dsimp only [t202785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217469_ok,t217470_ok,t217471_ok]
  decide +kernel
def t202784 : CertTree := (.advance 7 10 t217468)
theorem t202784_ok : checkTreeNode 11 72 13 [5,1,0,4,0,7,9,3,8,2] [] [] t202784 = true := by
  dsimp only [t202784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217468_ok]
  decide +kernel
def t176554 : CertTree := (.branch false t202789 [(2,t202790),(5,t202791),(6,t202792)])
theorem t176554_ok : checkTreeNode 11 72 12 [6,1,0,4,5,0,0,3,8,2] [] [] t176554 = true := by
  dsimp only [t176554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202789_ok,t202790_ok,t202791_ok,t202792_ok]
  decide +kernel
def t176553 : CertTree := (.advance 8 10 t202788)
theorem t176553_ok : checkTreeNode 11 72 12 [6,1,0,4,5,0,8,3,10,2] [] [] t176553 = true := by
  dsimp only [t176553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202788_ok]
  decide +kernel
def t176552 : CertTree := (.advance 7 10 t202787)
theorem t176552_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,11,3,7,2] [] [] t176552 = true := by
  dsimp only [t176552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202787_ok]
  decide +kernel
def t176551 : CertTree := (.advance 7 10 t202786)
theorem t176551_ok : checkTreeNode 11 72 12 [5,1,0,4,11,8,0,3,7,2] [] [] t176551 = true := by
  dsimp only [t176551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202786_ok]
  decide +kernel
def t176550 : CertTree := (.conflictDup 1 3 7 10)
theorem t176550_ok : checkTreeNode 11 72 12 [5,1,11,4,0,8,0,3,7,2] [] [] t176550 = true := by
  decide +kernel
def t176549 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t176549_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,0,3,7,2] [11] [] t176549 = true := by
  decide +kernel
def t176548 : CertTree := (.advance 7 9 t202785)
theorem t176548_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,7,3,9,2] [] [] t176548 = true := by
  dsimp only [t176548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202785_ok]
  decide +kernel
def t176547 : CertTree := (.advance 6 8 t202784)
theorem t176547_ok : checkTreeNode 11 72 12 [5,1,0,4,0,7,9,3,8,2] [] [] t176547 = true := by
  dsimp only [t176547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202784_ok]
  decide +kernel
def t142139 : CertTree := (.conflictDup 3 5 7 9)
theorem t142139_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,5,3,10,2] [] [] t142139 = true := by
  decide +kernel
def t142138 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t142138_ok : checkTreeNode 11 72 11 [6,1,0,4,9,10,5,3,0,2] [] [] t142138 = true := by
  decide +kernel
def t142137 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t142137_ok : checkTreeNode 11 72 11 [6,1,10,4,9,0,5,3,0,2] [] [] t142137 = true := by
  decide +kernel
def t142136 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142136_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,5,3,0,2] [10] [] t142136 = true := by
  decide +kernel
def t142135 : CertTree := (.conflictDup 3 6 7 10)
theorem t142135_ok : checkTreeNode 11 72 11 [7,1,0,4,5,6,0,3,10,2] [] [] t142135 = true := by
  decide +kernel
def t142134 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142134_ok : checkTreeNode 11 72 11 [7,1,0,4,5,6,10,3,0,2] [] [] t142134 = true := by
  decide +kernel
def t142133 : CertTree := (.conflictDup 1 3 4 6)
theorem t142133_ok : checkTreeNode 11 72 11 [7,1,10,4,5,6,0,3,0,2] [] [] t142133 = true := by
  decide +kernel
def t142132 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142132_ok : checkTreeNode 11 72 11 [7,1,0,4,5,6,0,3,0,2] [10] [] t142132 = true := by
  decide +kernel
def t142131 : CertTree := (.advance 7 9 t176554)
theorem t142131_ok : checkTreeNode 11 72 11 [6,1,0,4,5,0,0,3,8,2] [] [] t142131 = true := by
  dsimp only [t142131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176554_ok]
  decide +kernel
def t142130 : CertTree := (.advance 6 8 t176553)
theorem t142130_ok : checkTreeNode 11 72 11 [6,1,0,4,5,0,8,3,10,2] [] [] t142130 = true := by
  dsimp only [t142130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176553_ok]
  decide +kernel
def t142129 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t142129_ok : checkTreeNode 11 72 11 [6,1,0,4,5,10,8,3,0,2] [] [] t142129 = true := by
  decide +kernel
def t142128 : CertTree := (.conflictDup 1 3 6 8)
theorem t142128_ok : checkTreeNode 11 72 11 [6,1,10,4,5,0,8,3,0,2] [] [] t142128 = true := by
  decide +kernel
def t142127 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142127_ok : checkTreeNode 11 72 11 [6,1,0,4,5,0,8,3,0,2] [10] [] t142127 = true := by
  decide +kernel
def t142126 : CertTree := (.conflictDup 4 6 7 9)
theorem t142126_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,0,3,10,2] [] [] t142126 = true := by
  decide +kernel
def t142125 : CertTree := (.conflictDup 4 6 6 8)
theorem t142125_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,10,3,0,2] [] [] t142125 = true := by
  decide +kernel
def t142124 : CertTree := (.conflictDup 0 3 3 6)
theorem t142124_ok : checkTreeNode 11 72 11 [6,1,10,4,5,8,0,3,0,2] [] [] t142124 = true := by
  decide +kernel
def t142123 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t142123_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,0,3,0,2] [10] [] t142123 = true := by
  decide +kernel
def t142122 : CertTree := (.branch false t176549 [(2,t176550),(4,t176551),(6,t176552)])
theorem t142122_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,0,3,7,2] [] [] t142122 = true := by
  dsimp only [t142122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176549_ok,t176550_ok,t176551_ok,t176552_ok]
  decide +kernel
def t142121 : CertTree := (.advance 8 10 t176548)
theorem t142121_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,7,3,9,2] [] [] t142121 = true := by
  dsimp only [t142121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176548_ok]
  decide +kernel
def t142120 : CertTree := (.advance 7 9 t176547)
theorem t142120_ok : checkTreeNode 11 72 11 [5,1,0,4,0,7,9,3,8,2] [] [] t142120 = true := by
  dsimp only [t142120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176547_ok]
  decide +kernel
def t142119 : CertTree := (.conflictDup 6 8 8 10)
theorem t142119_ok : checkTreeNode 11 72 11 [5,1,0,4,7,8,9,3,10,2] [] [] t142119 = true := by
  decide +kernel
def t142118 : CertTree := (.conflictDup 0 4 5 8)
theorem t142118_ok : checkTreeNode 11 72 11 [5,1,10,4,7,8,9,3,0,2] [] [] t142118 = true := by
  decide +kernel
def t142117 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t142117_ok : checkTreeNode 11 72 11 [5,1,0,4,7,8,9,3,0,2] [10] [] t142117 = true := by
  decide +kernel
def t102704 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t102704_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,5,3,9,2] [] [] t102704 = true := by
  decide +kernel
def t102703 : CertTree := (.dual 10000 [(833,p 0x54a4a0524e29262241482c518820c2),(556,p 0x2a525029271a294824418820c2)] [])
theorem t102703_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,5,3,0,2] [] [] t102703 = true := by
  decide +kernel
def t102702 : CertTree := (.branch false t142136 [(2,t142137),(5,t142138),(8,t142139)])
theorem t102702_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,5,3,0,2] [] [] t102702 = true := by
  dsimp only [t102702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142136_ok,t142137_ok,t142138_ok,t142139_ok]
  decide +kernel
def t102701 : CertTree := (.dual 10002 [(833,p 0x2a525029272288c520528c2944),(834,p 0xa94940a49c89e2948)] [])
theorem t102701_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,5,3,0,2] [] [] t102701 = true := by
  decide +kernel
def t102700 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t102700_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,5,3,0,2] [9] [] t102700 = true := by
  decide +kernel
def t102699 : CertTree := (.conflictDup 4 6 8 10)
theorem t102699_ok : checkTreeNode 11 72 10 [7,1,0,4,6,5,0,3,9,2] [] [] t102699 = true := by
  decide +kernel
def t102698 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t102698_ok : checkTreeNode 11 72 10 [7,1,0,4,6,5,9,3,0,2] [] [] t102698 = true := by
  decide +kernel
def t102697 : CertTree := (.conflictDup 1 3 3 5)
theorem t102697_ok : checkTreeNode 11 72 10 [7,1,9,4,6,5,0,3,0,2] [] [] t102697 = true := by
  decide +kernel
def t102696 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102696_ok : checkTreeNode 11 72 10 [7,1,0,4,6,5,0,3,0,2] [9] [] t102696 = true := by
  decide +kernel
def t102695 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t102695_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,9,3,8,2] [] [] t102695 = true := by
  decide +kernel
def t102694 : CertTree := (.conflictDup 3 5 7 10)
theorem t102694_ok : checkTreeNode 11 72 10 [6,1,0,4,9,5,0,3,8,2] [] [] t102694 = true := by
  decide +kernel
def t102693 : CertTree := (.conflictDup 1 3 8 10)
theorem t102693_ok : checkTreeNode 11 72 10 [6,1,9,4,0,5,0,3,8,2] [] [] t102693 = true := by
  decide +kernel
def t102692 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102692_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,0,3,8,2] [9] [] t102692 = true := by
  decide +kernel
def t102691 : CertTree := (.conflictDup 6 8 8 10)
theorem t102691_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,8,3,9,2] [] [] t102691 = true := by
  decide +kernel
def t102690 : CertTree := (.conflictDup 3 5 5 7)
theorem t102690_ok : checkTreeNode 11 72 10 [6,1,0,4,9,5,8,3,0,2] [] [] t102690 = true := by
  decide +kernel
def t102689 : CertTree := (.conflictDup 0 3 5 8)
theorem t102689_ok : checkTreeNode 11 72 10 [6,1,9,4,0,5,8,3,0,2] [] [] t102689 = true := by
  decide +kernel
def t102688 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102688_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,8,3,0,2] [9] [] t102688 = true := by
  decide +kernel
def t102687 : CertTree := (.conflictDup 3 5 7 9)
theorem t102687_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,0,3,9,2] [] [] t102687 = true := by
  decide +kernel
def t102686 : CertTree := (.conflictDup 3 5 6 8)
theorem t102686_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,9,3,0,2] [] [] t102686 = true := by
  decide +kernel
def t102685 : CertTree := (.conflictDup 2 4 4 6)
theorem t102685_ok : checkTreeNode 11 72 10 [6,1,9,4,8,5,0,3,0,2] [] [] t102685 = true := by
  decide +kernel
def t102684 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102684_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,0,3,0,2] [9] [] t102684 = true := by
  decide +kernel
def t102683 : CertTree := (.branch false t142132 [(2,t142133),(6,t142134),(8,t142135)])
theorem t102683_ok : checkTreeNode 11 72 10 [7,1,0,4,5,6,0,3,0,2] [] [] t102683 = true := by
  dsimp only [t102683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142132_ok,t142133_ok,t142134_ok,t142135_ok]
  decide +kernel
def t102682 : CertTree := (.advance 8 10 t142131)
theorem t102682_ok : checkTreeNode 11 72 10 [6,1,0,4,5,0,0,3,8,2] [] [] t102682 = true := by
  dsimp only [t102682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142131_ok]
  decide +kernel
def t102681 : CertTree := (.branch false t142127 [(2,t142128),(5,t142129),(8,t142130)])
theorem t102681_ok : checkTreeNode 11 72 10 [6,1,0,4,5,0,8,3,0,2] [] [] t102681 = true := by
  dsimp only [t102681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142127_ok,t142128_ok,t142129_ok,t142130_ok]
  decide +kernel
def t102680 : CertTree := (.branch false t142123 [(2,t142124),(6,t142125),(8,t142126)])
theorem t102680_ok : checkTreeNode 11 72 10 [6,1,0,4,5,8,0,3,0,2] [] [] t102680 = true := by
  dsimp only [t102680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142123_ok,t142124_ok,t142125_ok,t142126_ok]
  decide +kernel
def t102679 : CertTree := (.advance 7 9 t142122)
theorem t102679_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,0,3,7,2] [] [] t102679 = true := by
  dsimp only [t102679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142122_ok]
  decide +kernel
def t102678 : CertTree := (.advance 6 8 t142121)
theorem t102678_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,7,3,9,2] [] [] t102678 = true := by
  dsimp only [t102678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142121_ok]
  decide +kernel
def t102677 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102677_ok : checkTreeNode 11 72 10 [5,1,0,4,9,8,7,3,0,2] [] [] t102677 = true := by
  decide +kernel
def t102676 : CertTree := (.conflictDup 1 3 6 8)
theorem t102676_ok : checkTreeNode 11 72 10 [5,1,9,4,0,8,7,3,0,2] [] [] t102676 = true := by
  decide +kernel
def t102675 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102675_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,7,3,0,2] [9] [] t102675 = true := by
  decide +kernel
def t102674 : CertTree := (.conflictDup 3 5 7 9)
theorem t102674_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,7,3,9,2] [] [] t102674 = true := by
  decide +kernel
def t102673 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102673_ok : checkTreeNode 11 72 10 [5,1,0,4,8,9,7,3,0,2] [] [] t102673 = true := by
  decide +kernel
def t102672 : CertTree := (.conflictDup 1 3 6 8)
theorem t102672_ok : checkTreeNode 11 72 10 [5,1,9,4,8,0,7,3,0,2] [] [] t102672 = true := by
  decide +kernel
def t102671 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t102671_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,7,3,0,2] [9] [] t102671 = true := by
  decide +kernel
def t102670 : CertTree := (.advance 8 10 t142120)
theorem t102670_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,9,3,8,2] [] [] t102670 = true := by
  dsimp only [t102670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142120_ok]
  decide +kernel
def t102669 : CertTree := (.conflictDup 3 5 7 10)
theorem t102669_ok : checkTreeNode 11 72 10 [5,1,0,4,9,7,0,3,8,2] [] [] t102669 = true := by
  decide +kernel
def t102668 : CertTree := (.conflictDup 1 3 8 10)
theorem t102668_ok : checkTreeNode 11 72 10 [5,1,9,4,0,7,0,3,8,2] [] [] t102668 = true := by
  decide +kernel
def t102667 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102667_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,0,3,8,2] [9] [] t102667 = true := by
  decide +kernel
def t102666 : CertTree := (.conflictDup 6 8 8 10)
theorem t102666_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,8,3,9,2] [] [] t102666 = true := by
  decide +kernel
def t102665 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t102665_ok : checkTreeNode 11 72 10 [5,1,0,4,9,7,8,3,0,2] [] [] t102665 = true := by
  decide +kernel
def t102664 : CertTree := (.conflictDup 0 3 5 7)
theorem t102664_ok : checkTreeNode 11 72 10 [5,1,9,4,0,7,8,3,0,2] [] [] t102664 = true := by
  decide +kernel
def t102663 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102663_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,8,3,0,2] [9] [] t102663 = true := by
  decide +kernel
def t102662 : CertTree := (.conflictDup 3 5 7 9)
theorem t102662_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,0,3,9,2] [] [] t102662 = true := by
  decide +kernel
def t102661 : CertTree := (.conflictDup 3 5 6 8)
theorem t102661_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,9,3,0,2] [] [] t102661 = true := by
  decide +kernel
def t102660 : CertTree := (.conflictDup 0 3 4 6)
theorem t102660_ok : checkTreeNode 11 72 10 [5,1,9,4,8,7,0,3,0,2] [] [] t102660 = true := by
  decide +kernel
def t102659 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102659_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,0,3,0,2] [9] [] t102659 = true := by
  decide +kernel
def t102658 : CertTree := (.conflictDup 3 5 8 10)
theorem t102658_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,0,3,9,2] [] [] t102658 = true := by
  decide +kernel
def t102657 : CertTree := (.branch false t142117 [(2,t142118),(8,t142119)])
theorem t102657_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,9,3,0,2] [] [] t102657 = true := by
  dsimp only [t102657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142117_ok,t142118_ok,t142119_ok]
  decide +kernel
def t102656 : CertTree := (.conflictDup 0 3 4 6)
theorem t102656_ok : checkTreeNode 11 72 10 [5,1,9,4,7,8,0,3,0,2] [] [] t102656 = true := by
  decide +kernel
def t102655 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102655_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,0,3,0,2] [9] [] t102655 = true := by
  decide +kernel
def t63521 : CertTree := (.branch false t102700 [(2,t102701),(4,t102702),(5,t102703),(8,t102704)])
theorem t63521_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,5,3,0,2] [] [] t63521 = true := by
  dsimp only [t63521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102700_ok,t102701_ok,t102702_ok,t102703_ok,t102704_ok]
  decide +kernel
def t63520 : CertTree := (.branch false t102696 [(2,t102697),(6,t102698),(8,t102699)])
theorem t63520_ok : checkTreeNode 11 72 9 [7,1,0,4,6,5,0,3,0,2] [] [] t63520 = true := by
  dsimp only [t63520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102696_ok,t102697_ok,t102698_ok,t102699_ok]
  decide +kernel
def t63519 : CertTree := (.branch false t102692 [(2,t102693),(4,t102694),(6,t102695)])
theorem t63519_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,0,3,8,2] [] [] t63519 = true := by
  dsimp only [t63519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102692_ok,t102693_ok,t102694_ok,t102695_ok]
  decide +kernel
def t63518 : CertTree := (.branch false t102688 [(2,t102689),(4,t102690),(8,t102691)])
theorem t63518_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,8,3,0,2] [] [] t63518 = true := by
  dsimp only [t63518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102688_ok,t102689_ok,t102690_ok,t102691_ok]
  decide +kernel
def t63517 : CertTree := (.branch false t102684 [(2,t102685),(6,t102686),(8,t102687)])
theorem t63517_ok : checkTreeNode 11 72 9 [6,1,0,4,8,5,0,3,0,2] [] [] t63517 = true := by
  dsimp only [t63517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102684_ok,t102685_ok,t102686_ok,t102687_ok]
  decide +kernel
def t63516 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63516_ok : checkTreeNode 11 72 9 [6,1,8,4,0,5,0,3,0,2] [] [] t63516 = true := by
  decide +kernel
def t63515 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63515_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,0,3,0,2] [8] [] t63515 = true := by
  decide +kernel
def t63514 : CertTree := (.advance 3 5 t102683)
theorem t63514_ok : checkTreeNode 11 72 9 [7,1,0,4,5,6,0,3,0,2] [] [] t63514 = true := by
  dsimp only [t63514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102683_ok]
  decide +kernel
def t63513 : CertTree := (.advance 3 5 t102682)
theorem t63513_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,0,3,8,2] [] [] t63513 = true := by
  dsimp only [t63513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102682_ok]
  decide +kernel
def t63512 : CertTree := (.advance 3 5 t102681)
theorem t63512_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,8,3,0,2] [] [] t63512 = true := by
  dsimp only [t63512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102681_ok]
  decide +kernel
def t63511 : CertTree := (.advance 3 5 t102680)
theorem t63511_ok : checkTreeNode 11 72 9 [6,1,0,4,5,8,0,3,0,2] [] [] t63511 = true := by
  dsimp only [t63511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102680_ok]
  decide +kernel
def t63510 : CertTree := (.conflictDup 1 3 3 5)
theorem t63510_ok : checkTreeNode 11 72 9 [6,1,8,4,5,0,0,3,0,2] [] [] t63510 = true := by
  decide +kernel
def t63509 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63509_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,0,3,0,2] [8] [] t63509 = true := by
  decide +kernel
def t63508 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t63508_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,8,3,7,2] [] [] t63508 = true := by
  decide +kernel
def t63507 : CertTree := (.advance 8 10 t102679)
theorem t63507_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,0,3,7,2] [] [] t63507 = true := by
  dsimp only [t63507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102679_ok]
  decide +kernel
def t63506 : CertTree := (.conflictDup 3 5 7 10)
theorem t63506_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,0,3,7,2] [] [] t63506 = true := by
  decide +kernel
def t63505 : CertTree := (.conflictDup 1 3 8 10)
theorem t63505_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,0,3,7,2] [] [] t63505 = true := by
  decide +kernel
def t63504 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t63504_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,0,3,7,2] [8] [] t63504 = true := by
  decide +kernel
def t63503 : CertTree := (.conflictDup 6 8 8 10)
theorem t63503_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,7,3,8,2] [] [] t63503 = true := by
  decide +kernel
def t63502 : CertTree := (.branch false t102675 [(2,t102676),(4,t102677),(8,t102678)])
theorem t63502_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,7,3,0,2] [] [] t63502 = true := by
  dsimp only [t63502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102675_ok,t102676_ok,t102677_ok,t102678_ok]
  decide +kernel
def t63501 : CertTree := (.branch false t102671 [(2,t102672),(5,t102673),(8,t102674)])
theorem t63501_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,7,3,0,2] [] [] t63501 = true := by
  dsimp only [t63501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102671_ok,t102672_ok,t102673_ok,t102674_ok]
  decide +kernel
def t63500 : CertTree := (.dual 10000 [(833,p 0x2a525029272278a520528c2944),(834,p 0x29291e314a),(1666,p 0x29291a294a),(1667,p 0x1a294a)] [])
theorem t63500_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,7,3,0,2] [] [] t63500 = true := by
  decide +kernel
def t63499 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63499_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,7,3,0,2] [8] [] t63499 = true := by
  decide +kernel
def t63498 : CertTree := (.branch false t102667 [(2,t102668),(4,t102669),(6,t102670)])
theorem t63498_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,0,3,8,2] [] [] t63498 = true := by
  dsimp only [t63498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102667_ok,t102668_ok,t102669_ok,t102670_ok]
  decide +kernel
def t63497 : CertTree := (.branch false t102663 [(2,t102664),(4,t102665),(8,t102666)])
theorem t63497_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,8,3,0,2] [] [] t63497 = true := by
  dsimp only [t63497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102663_ok,t102664_ok,t102665_ok,t102666_ok]
  decide +kernel
def t63496 : CertTree := (.branch false t102659 [(2,t102660),(6,t102661),(8,t102662)])
theorem t63496_ok : checkTreeNode 11 72 9 [5,1,0,4,8,7,0,3,0,2] [] [] t63496 = true := by
  dsimp only [t63496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102659_ok,t102660_ok,t102661_ok,t102662_ok]
  decide +kernel
def t63495 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63495_ok : checkTreeNode 11 72 9 [5,1,8,4,0,7,0,3,0,2] [] [] t63495 = true := by
  decide +kernel
def t63494 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t63494_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,0,3,0,2] [8] [] t63494 = true := by
  decide +kernel
def t63493 : CertTree := (.conflictDup 3 5 7 9)
theorem t63493_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,0,3,8,2] [] [] t63493 = true := by
  decide +kernel
def t63492 : CertTree := (.conflictDup 3 5 6 8)
theorem t63492_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,8,3,0,2] [] [] t63492 = true := by
  decide +kernel
def t63491 : CertTree := (.branch false t102655 [(2,t102656),(6,t102657),(8,t102658)])
theorem t63491_ok : checkTreeNode 11 72 9 [5,1,0,4,7,8,0,3,0,2] [] [] t63491 = true := by
  dsimp only [t63491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102655_ok,t102656_ok,t102657_ok,t102658_ok]
  decide +kernel
def t63490 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t63490_ok : checkTreeNode 11 72 9 [5,1,8,4,7,0,0,3,0,2] [] [] t63490 = true := by
  decide +kernel
def t63489 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t63489_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,0,3,0,2] [8] [] t63489 = true := by
  decide +kernel
def t32404 : CertTree := (.advance 6 8 t63521)
theorem t32404_ok : checkTreeNode 11 72 8 [6,1,0,4,0,0,5,3,0,2] [] [] t32404 = true := by
  dsimp only [t32404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63521_ok]
  decide +kernel
def t32403 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t32403_ok : checkTreeNode 11 72 8 [0,1,0,4,0,5,7,3,6,2] [] [] t32403 = true := by
  decide +kernel
def t32402 : CertTree := (.conflictDup 3 5 7 10)
theorem t32402_ok : checkTreeNode 11 72 8 [0,1,0,4,7,5,0,3,6,2] [] [] t32402 = true := by
  decide +kernel
def t32401 : CertTree := (.conflictDup 1 3 8 10)
theorem t32401_ok : checkTreeNode 11 72 8 [0,1,7,4,0,5,0,3,6,2] [] [] t32401 = true := by
  decide +kernel
def t32400 : CertTree := (.conflictDup 0 2 8 10)
theorem t32400_ok : checkTreeNode 11 72 8 [7,1,0,4,0,5,0,3,6,2] [] [] t32400 = true := by
  decide +kernel
def t32399 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32399_ok : checkTreeNode 11 72 8 [0,1,0,4,0,5,0,3,6,2] [7] [] t32399 = true := by
  decide +kernel
def t32398 : CertTree := (.conflictDup 3 5 7 9)
theorem t32398_ok : checkTreeNode 11 72 8 [0,1,0,4,6,5,0,3,7,2] [] [] t32398 = true := by
  decide +kernel
def t32397 : CertTree := (.conflictDup 3 5 6 8)
theorem t32397_ok : checkTreeNode 11 72 8 [0,1,0,4,6,5,7,3,0,2] [] [] t32397 = true := by
  decide +kernel
def t32396 : CertTree := (.conflictDup 2 4 4 6)
theorem t32396_ok : checkTreeNode 11 72 8 [0,1,7,4,6,5,0,3,0,2] [] [] t32396 = true := by
  decide +kernel
def t32395 : CertTree := (.advance 0 2 t63520)
theorem t32395_ok : checkTreeNode 11 72 8 [7,1,0,4,6,5,0,3,0,2] [] [] t32395 = true := by
  dsimp only [t32395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63520_ok]
  decide +kernel
def t32394 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32394_ok : checkTreeNode 11 72 8 [0,1,0,4,6,5,0,3,0,2] [7] [] t32394 = true := by
  decide +kernel
def t32393 : CertTree := (.branch false t63515 [(2,t63516),(4,t63517),(6,t63518),(8,t63519)])
theorem t32393_ok : checkTreeNode 11 72 8 [6,1,0,4,0,5,0,3,0,2] [] [] t32393 = true := by
  dsimp only [t32393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63515_ok,t63516_ok,t63517_ok,t63518_ok,t63519_ok]
  decide +kernel
def t32392 : CertTree := (.conflictDup 3 5 8 10)
theorem t32392_ok : checkTreeNode 11 72 8 [0,1,0,4,5,6,0,3,7,2] [] [] t32392 = true := by
  decide +kernel
def t32391 : CertTree := (.dual 30 [(1,p 0x15292814938a49868a310b),(2,p 0xa94940a49c5883109),(2,p 0x54a4a03863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t32391_ok : checkTreeNode 11 72 8 [0,1,0,4,5,6,7,3,0,2] [] [] t32391 = true := by
  decide +kernel
def t32390 : CertTree := (.conflictDup 2 4 4 6)
theorem t32390_ok : checkTreeNode 11 72 8 [0,1,7,4,5,6,0,3,0,2] [] [] t32390 = true := by
  decide +kernel
def t32389 : CertTree := (.advance 0 2 t63514)
theorem t32389_ok : checkTreeNode 11 72 8 [7,1,0,4,5,6,0,3,0,2] [] [] t32389 = true := by
  dsimp only [t32389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63514_ok]
  decide +kernel
def t32388 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t32388_ok : checkTreeNode 11 72 8 [0,1,0,4,5,6,0,3,0,2] [7] [] t32388 = true := by
  decide +kernel
def t32387 : CertTree := (.branch false t63509 [(2,t63510),(5,t63511),(6,t63512),(8,t63513)])
theorem t32387_ok : checkTreeNode 11 72 8 [6,1,0,4,5,0,0,3,0,2] [] [] t32387 = true := by
  dsimp only [t32387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63509_ok,t63510_ok,t63511_ok,t63512_ok,t63513_ok]
  decide +kernel
def t32386 : CertTree := (.branch false t63504 [(2,t63505),(4,t63506),(5,t63507),(6,t63508)])
theorem t32386_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,0,3,7,2] [] [] t32386 = true := by
  dsimp only [t32386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63504_ok,t63505_ok,t63506_ok,t63507_ok,t63508_ok]
  decide +kernel
def t32385 : CertTree := (.branch false t63499 [(2,t63500),(4,t63501),(5,t63502),(8,t63503)])
theorem t32385_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,7,3,0,2] [] [] t32385 = true := by
  dsimp only [t32385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63499_ok,t63500_ok,t63501_ok,t63502_ok,t63503_ok]
  decide +kernel
def t32384 : CertTree := (.branch false t63494 [(2,t63495),(4,t63496),(6,t63497),(8,t63498)])
theorem t32384_ok : checkTreeNode 11 72 8 [5,1,0,4,0,7,0,3,0,2] [] [] t32384 = true := by
  dsimp only [t32384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63494_ok,t63495_ok,t63496_ok,t63497_ok,t63498_ok]
  decide +kernel
def t32383 : CertTree := (.branch false t63489 [(2,t63490),(5,t63491),(6,t63492),(8,t63493)])
theorem t32383_ok : checkTreeNode 11 72 8 [5,1,0,4,7,0,0,3,0,2] [] [] t32383 = true := by
  dsimp only [t32383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63489_ok,t63490_ok,t63491_ok,t63492_ok,t63493_ok]
  decide +kernel
def t32382 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t32382_ok : checkTreeNode 11 72 8 [5,1,7,4,0,0,0,3,0,2] [] [] t32382 = true := by
  decide +kernel
def t32381 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t32381_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,0,3,0,2] [7] [] t32381 = true := by
  decide +kernel
def t13730 : CertTree := (.conflictDup 6 8 8 10)
theorem t13730_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,5,3,6,2] [] [] t13730 = true := by
  decide +kernel
def t13729 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13729_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,5,3,0,2] [] [] t13729 = true := by
  decide +kernel
def t13728 : CertTree := (.dual 9999 [(435,p 0xa94940a49ca90628831058a310b),(869,p 0xa94940a49c88e62863105883109),(1305,p 0x129485)] [])
theorem t13728_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,5,3,0,2] [] [] t13728 = true := by
  decide +kernel
def t13727 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a30a510b),(2,p 0x54a4a0524e44f18a40a5189),(2,p 0x1529281e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13727_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,5,3,0,2] [] [] t13727 = true := by
  decide +kernel
def t13726 : CertTree := (.advance 0 2 t32404)
theorem t13726_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,5,3,0,2] [] [] t13726 = true := by
  dsimp only [t13726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32404_ok]
  decide +kernel
def t13725 : CertTree := (.dual 30 [(1,p 0x15292814939544729068a310b),(2,p 0x1529281493913c62905883109),(2,p 0xa94940f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t13725_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,5,3,0,2] [6] [] t13725 = true := by
  decide +kernel
def t13724 : CertTree := (.branch false t32399 [(0,t32400),(2,t32401),(4,t32402),(6,t32403)])
theorem t13724_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,0,3,6,2] [] [] t13724 = true := by
  dsimp only [t13724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32399_ok,t32400_ok,t32401_ok,t32402_ok,t32403_ok]
  decide +kernel
def t13723 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13723_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,6,3,0,2] [] [] t13723 = true := by
  decide +kernel
def t13722 : CertTree := (.branch false t32394 [(0,t32395),(2,t32396),(6,t32397),(8,t32398)])
theorem t13722_ok : checkTreeNode 11 72 7 [0,1,0,4,6,5,0,3,0,2] [] [] t13722 = true := by
  dsimp only [t13722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32394_ok,t32395_ok,t32396_ok,t32397_ok,t32398_ok]
  decide +kernel
def t13721 : CertTree := (.dual 8 [(2,p 0x2a525044839868a5207),(1,p 0xa5285)] [])
theorem t13721_ok : checkTreeNode 11 72 7 [0,1,6,4,0,5,0,3,0,2] [] [] t13721 = true := by
  decide +kernel
def t13720 : CertTree := (.advance 0 2 t32393)
theorem t13720_ok : checkTreeNode 11 72 7 [6,1,0,4,0,5,0,3,0,2] [] [] t13720 = true := by
  dsimp only [t13720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32393_ok]
  decide +kernel
def t13719 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13719_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,0,3,0,2] [6] [] t13719 = true := by
  decide +kernel
def t13718 : CertTree := (.conflictDup 3 5 7 9)
theorem t13718_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,0,3,6,2] [] [] t13718 = true := by
  decide +kernel
def t13717 : CertTree := (.conflictDup 3 5 6 8)
theorem t13717_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,6,3,0,2] [] [] t13717 = true := by
  decide +kernel
def t13716 : CertTree := (.branch false t32388 [(0,t32389),(2,t32390),(6,t32391),(8,t32392)])
theorem t13716_ok : checkTreeNode 11 72 7 [0,1,0,4,5,6,0,3,0,2] [] [] t13716 = true := by
  dsimp only [t13716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32388_ok,t32389_ok,t32390_ok,t32391_ok,t32392_ok]
  decide +kernel
def t13715 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13715_ok : checkTreeNode 11 72 7 [0,1,6,4,5,0,0,3,0,2] [] [] t13715 = true := by
  decide +kernel
def t13714 : CertTree := (.advance 0 2 t32387)
theorem t13714_ok : checkTreeNode 11 72 7 [6,1,0,4,5,0,0,3,0,2] [] [] t13714 = true := by
  dsimp only [t13714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32387_ok]
  decide +kernel
def t13713 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13713_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,0,3,0,2] [6] [] t13713 = true := by
  decide +kernel
def t13712 : CertTree := (.branch false t32381 [(2,t32382),(4,t32383),(5,t32384),(6,t32385),(8,t32386)])
theorem t13712_ok : checkTreeNode 11 72 7 [5,1,0,4,0,0,0,3,0,2] [] [] t13712 = true := by
  dsimp only [t13712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32381_ok,t32382_ok,t32383_ok,t32384_ok,t32385_ok,t32386_ok]
  decide +kernel
def t4487 : CertTree := (.dual 10002 [(714,p 0x5513462904883109),(715,p 0x5513462904883105),(1428,p 0x3cd2c52903863105),(1429,p 0x68a5285)] [])
theorem t4487_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,0,3,5,2] [] [] t4487 = true := by
  decide +kernel
def t4486 : CertTree := (.branch false t13725 [(0,t13726),(2,t13727),(4,t13728),(5,t13729),(8,t13730)])
theorem t4486_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,5,3,0,2] [] [] t4486 = true := by
  dsimp only [t4486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13725_ok,t13726_ok,t13727_ok,t13728_ok,t13729_ok,t13730_ok]
  decide +kernel
def t4485 : CertTree := (.branch false t13719 [(0,t13720),(2,t13721),(4,t13722),(6,t13723),(8,t13724)])
theorem t4485_ok : checkTreeNode 11 72 6 [0,1,0,4,0,5,0,3,0,2] [] [] t4485 = true := by
  dsimp only [t4485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13719_ok,t13720_ok,t13721_ok,t13722_ok,t13723_ok,t13724_ok]
  decide +kernel
def t4484 : CertTree := (.branch false t13713 [(0,t13714),(2,t13715),(5,t13716),(6,t13717),(8,t13718)])
theorem t4484_ok : checkTreeNode 11 72 6 [0,1,0,4,5,0,0,3,0,2] [] [] t4484 = true := by
  dsimp only [t4484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13713_ok,t13714_ok,t13715_ok,t13716_ok,t13717_ok,t13718_ok]
  decide +kernel
def t4483 : CertTree := (.dual 9999 [(833,p 0x1529282a99e314818a30a5109),(417,p 0xa94941344d18a40c5189),(208,p 0xa9494113cd14a40a5189),(209,p 0xa4a478c6303),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t4483_ok : checkTreeNode 11 72 6 [0,1,5,4,0,0,0,3,0,2] [] [] t4483 = true := by
  decide +kernel
def t4482 : CertTree := (.advance 0 2 t13712)
theorem t4482_ok : checkTreeNode 11 72 6 [5,1,0,4,0,0,0,3,0,2] [] [] t4482 = true := by
  dsimp only [t4482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13712_ok]
  decide +kernel
def t4481 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4481_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,0,3,0,2] [5] [] t4481 = true := by
  decide +kernel
def t1123 : CertTree := (.branch false t4481 [(0,t4482),(2,t4483),(4,t4484),(5,t4485),(6,t4486),(8,t4487)])
theorem t1123_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,0,3,0,2] [] [] t1123 = true := by
  dsimp only [t1123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4481_ok,t4482_ok,t4483_ok,t4484_ok,t4485_ok,t4486_ok,t4487_ok]
  decide +kernel
end Pure11L72
