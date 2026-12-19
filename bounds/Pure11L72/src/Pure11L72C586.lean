import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230264 : CertTree := (.conflictDup 2 5 7 10)
theorem t230264_ok : checkTreeNode 11 72 18 [2,10,15,1,8,5,6,17,4,3] [] [] t230264 = true := by
  decide +kernel
def t230263 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230263_ok : checkTreeNode 11 72 18 [2,10,15,1,8,5,6,0,4,3] [17] [] t230263 = true := by
  decide +kernel
def t230262 : CertTree := (.conflictDup 4 7 7 10)
theorem t230262_ok : checkTreeNode 11 72 18 [2,6,12,1,10,5,9,17,4,3] [] [] t230262 = true := by
  decide +kernel
def t230261 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230261_ok : checkTreeNode 11 72 18 [2,6,12,1,10,5,9,0,4,3] [17] [] t230261 = true := by
  decide +kernel
def t230260 : CertTree := (.conflictDup 0 4 7 9)
theorem t230260_ok : checkTreeNode 11 72 18 [2,6,12,1,9,5,11,17,4,3] [] [] t230260 = true := by
  decide +kernel
def t230259 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230259_ok : checkTreeNode 11 72 18 [2,6,12,1,9,5,11,0,4,3] [17] [] t230259 = true := by
  decide +kernel
def t229662 : CertTree := (.branch false t230263 [(7,t230264)])
theorem t229662_ok : checkTreeNode 11 72 17 [2,10,15,1,8,5,6,0,4,3] [] [] t229662 = true := by
  dsimp only [t229662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230263_ok,t230264_ok]
  decide +kernel
def t229661 : CertTree := (.branch false t230261 [(7,t230262)])
theorem t229661_ok : checkTreeNode 11 72 17 [2,6,12,1,10,5,9,0,4,3] [] [] t229661 = true := by
  dsimp only [t229661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230261_ok,t230262_ok]
  decide +kernel
def t229660 : CertTree := (.branch false t230259 [(7,t230260)])
theorem t229660_ok : checkTreeNode 11 72 17 [2,6,12,1,9,5,11,0,4,3] [] [] t229660 = true := by
  dsimp only [t229660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230259_ok,t230260_ok]
  decide +kernel
def t229659 : CertTree := (.conflictDup 1 4 6 10)
theorem t229659_ok : checkTreeNode 11 72 17 [2,10,16,1,5,8,9,11,4,3] [] [] t229659 = true := by
  decide +kernel
def t229658 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229658_ok : checkTreeNode 11 72 17 [2,10,0,1,5,8,9,11,4,3] [16] [] t229658 = true := by
  decide +kernel
def t228137 : CertTree := (.conflictDup 2 4 7 10)
theorem t228137_ok : checkTreeNode 11 72 16 [2,6,15,1,10,12,5,9,4,3] [] [] t228137 = true := by
  decide +kernel
def t228136 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228136_ok : checkTreeNode 11 72 16 [2,6,0,1,10,12,5,9,4,3] [15] [] t228136 = true := by
  decide +kernel
def t228135 : CertTree := (.conflictDup 3 6 7 10)
theorem t228135_ok : checkTreeNode 11 72 16 [2,6,10,1,12,9,5,15,4,3] [] [] t228135 = true := by
  decide +kernel
def t228134 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228134_ok : checkTreeNode 11 72 16 [2,6,10,1,12,9,5,0,4,3] [15] [] t228134 = true := by
  decide +kernel
def t228133 : CertTree := (.conflictDup 4 7 7 9)
theorem t228133_ok : checkTreeNode 11 72 16 [2,10,0,1,8,5,6,15,4,3] [] [] t228133 = true := by
  decide +kernel
def t228132 : CertTree := (.advance 2 4 t229662)
theorem t228132_ok : checkTreeNode 11 72 16 [2,10,15,1,8,5,6,0,4,3] [] [] t228132 = true := by
  dsimp only [t228132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229662_ok]
  decide +kernel
def t228131 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t228131_ok : checkTreeNode 11 72 16 [2,10,0,1,8,5,6,0,4,3] [15] [] t228131 = true := by
  decide +kernel
def t228130 : CertTree := (.advance 3 6 t229661)
theorem t228130_ok : checkTreeNode 11 72 16 [2,6,12,1,10,5,9,0,4,3] [] [] t228130 = true := by
  dsimp only [t228130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229661_ok]
  decide +kernel
def t228129 : CertTree := (.advance 5 7 t229660)
theorem t228129_ok : checkTreeNode 11 72 16 [2,6,12,1,9,5,11,0,4,3] [] [] t228129 = true := by
  dsimp only [t228129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229660_ok]
  decide +kernel
def t228128 : CertTree := (.branch false t229658 [(2,t229659)])
theorem t228128_ok : checkTreeNode 11 72 16 [2,10,0,1,5,8,9,11,4,3] [] [] t228128 = true := by
  dsimp only [t228128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229658_ok,t229659_ok]
  decide +kernel
def t228127 : CertTree := (.conflictDup 2 4 7 9)
theorem t228127_ok : checkTreeNode 11 72 16 [2,9,15,1,5,8,10,12,4,3] [] [] t228127 = true := by
  decide +kernel
def t228126 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228126_ok : checkTreeNode 11 72 16 [2,9,0,1,5,8,10,12,4,3] [15] [] t228126 = true := by
  decide +kernel
def t225126 : CertTree := (.branch false t228136 [(2,t228137)])
theorem t225126_ok : checkTreeNode 11 72 15 [2,6,0,1,10,12,5,9,4,3] [] [] t225126 = true := by
  dsimp only [t225126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228136_ok,t228137_ok]
  decide +kernel
def t225125 : CertTree := (.branch false t228134 [(7,t228135)])
theorem t225125_ok : checkTreeNode 11 72 15 [2,6,10,1,12,9,5,0,4,3] [] [] t225125 = true := by
  dsimp only [t225125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228134_ok,t228135_ok]
  decide +kernel
def t225124 : CertTree := (.conflictDup 2 5 6 8)
theorem t225124_ok : checkTreeNode 11 72 15 [2,0,8,1,11,5,14,6,4,3] [] [] t225124 = true := by
  decide +kernel
def t225123 : CertTree := (.conflictDup 0 2 4 6)
theorem t225123_ok : checkTreeNode 11 72 15 [2,14,8,1,11,5,0,6,4,3] [] [] t225123 = true := by
  decide +kernel
def t225122 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t225122_ok : checkTreeNode 11 72 15 [2,0,8,1,11,5,0,6,4,3] [14] [] t225122 = true := by
  decide +kernel
def t225121 : CertTree := (.branch false t228131 [(2,t228132),(7,t228133)])
theorem t225121_ok : checkTreeNode 11 72 15 [2,10,0,1,8,5,6,0,4,3] [] [] t225121 = true := by
  dsimp only [t225121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228131_ok,t228132_ok,t228133_ok]
  decide +kernel
def t225120 : CertTree := (.advance 4 6 t228130)
theorem t225120_ok : checkTreeNode 11 72 15 [2,6,12,1,10,5,9,0,4,3] [] [] t225120 = true := by
  dsimp only [t225120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228130_ok]
  decide +kernel
def t225119 : CertTree := (.advance 3 6 t228129)
theorem t225119_ok : checkTreeNode 11 72 15 [2,6,12,1,9,5,11,0,4,3] [] [] t225119 = true := by
  dsimp only [t225119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228129_ok]
  decide +kernel
def t225118 : CertTree := (.conflictDup 1 3 6 10)
theorem t225118_ok : checkTreeNode 11 72 15 [2,14,10,1,5,13,9,8,4,3] [] [] t225118 = true := by
  decide +kernel
def t225117 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t225117_ok : checkTreeNode 11 72 15 [2,0,10,1,5,13,9,8,4,3] [14] [] t225117 = true := by
  decide +kernel
def t225116 : CertTree := (.advance 7 9 t228128)
theorem t225116_ok : checkTreeNode 11 72 15 [2,10,0,1,5,8,9,11,4,3] [] [] t225116 = true := by
  dsimp only [t225116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228128_ok]
  decide +kernel
def t225115 : CertTree := (.branch false t228126 [(2,t228127)])
theorem t225115_ok : checkTreeNode 11 72 15 [2,9,0,1,5,8,10,12,4,3] [] [] t225115 = true := by
  dsimp only [t225115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228126_ok,t228127_ok]
  decide +kernel
def t225114 : CertTree := (.conflictDup 0 3 6 9)
theorem t225114_ok : checkTreeNode 11 72 15 [2,8,14,1,5,12,11,9,4,3] [] [] t225114 = true := by
  decide +kernel
def t225113 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225113_ok : checkTreeNode 11 72 15 [2,8,0,1,5,12,11,9,4,3] [14] [] t225113 = true := by
  decide +kernel
def t218588 : CertTree := (.conflictDup 3 7 7 10)
theorem t218588_ok : checkTreeNode 11 72 14 [2,10,0,1,8,6,5,13,4,3] [] [] t218588 = true := by
  decide +kernel
def t218587 : CertTree := (.conflictDup 2 4 4 6)
theorem t218587_ok : checkTreeNode 11 72 14 [2,10,13,1,8,6,5,0,4,3] [] [] t218587 = true := by
  decide +kernel
def t218586 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218586_ok : checkTreeNode 11 72 14 [2,10,0,1,8,6,5,0,4,3] [13] [] t218586 = true := by
  decide +kernel
def t218585 : CertTree := (.conflictDup 0 3 7 10)
theorem t218585_ok : checkTreeNode 11 72 14 [2,10,8,1,0,6,5,13,4,3] [] [] t218585 = true := by
  decide +kernel
def t218584 : CertTree := (.conflictDup 1 4 4 6)
theorem t218584_ok : checkTreeNode 11 72 14 [2,10,8,1,13,6,5,0,4,3] [] [] t218584 = true := by
  decide +kernel
def t218583 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218583_ok : checkTreeNode 11 72 14 [2,10,8,1,0,6,5,0,4,3] [13] [] t218583 = true := by
  decide +kernel
def t218582 : CertTree := (.advance 6 8 t225126)
theorem t218582_ok : checkTreeNode 11 72 14 [2,6,0,1,10,12,5,9,4,3] [] [] t218582 = true := by
  dsimp only [t218582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225126_ok]
  decide +kernel
def t218581 : CertTree := (.advance 5 7 t225125)
theorem t218581_ok : checkTreeNode 11 72 14 [2,6,10,1,12,9,5,0,4,3] [] [] t218581 = true := by
  dsimp only [t218581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225125_ok]
  decide +kernel
def t218580 : CertTree := (.conflictDup 2 5 6 10)
theorem t218580_ok : checkTreeNode 11 72 14 [2,6,13,1,9,12,5,11,4,3] [] [] t218580 = true := by
  decide +kernel
def t218579 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218579_ok : checkTreeNode 11 72 14 [2,6,0,1,9,12,5,11,4,3] [13] [] t218579 = true := by
  decide +kernel
def t218578 : CertTree := (.conflictDup 0 4 7 10)
theorem t218578_ok : checkTreeNode 11 72 14 [2,6,11,1,9,0,5,13,4,3] [] [] t218578 = true := by
  decide +kernel
def t218577 : CertTree := (.conflictDup 1 4 5 7)
theorem t218577_ok : checkTreeNode 11 72 14 [2,6,11,1,9,13,5,0,4,3] [] [] t218577 = true := by
  decide +kernel
def t218576 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218576_ok : checkTreeNode 11 72 14 [2,6,11,1,9,0,5,0,4,3] [13] [] t218576 = true := by
  decide +kernel
def t218575 : CertTree := (.conflictDup 0 3 7 9)
theorem t218575_ok : checkTreeNode 11 72 14 [2,6,9,1,11,0,5,13,4,3] [] [] t218575 = true := by
  decide +kernel
def t218574 : CertTree := (.conflictDup 0 4 5 7)
theorem t218574_ok : checkTreeNode 11 72 14 [2,6,9,1,11,13,5,0,4,3] [] [] t218574 = true := by
  decide +kernel
def t218573 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218573_ok : checkTreeNode 11 72 14 [2,6,9,1,11,0,5,0,4,3] [13] [] t218573 = true := by
  decide +kernel
def t218572 : CertTree := (.branch false t225122 [(1,t225123),(6,t225124)])
theorem t218572_ok : checkTreeNode 11 72 14 [2,0,8,1,11,5,0,6,4,3] [] [] t218572 = true := by
  dsimp only [t218572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225122_ok,t225123_ok,t225124_ok]
  decide +kernel
def t218571 : CertTree := (.advance 3 6 t225121)
theorem t218571_ok : checkTreeNode 11 72 14 [2,10,0,1,8,5,6,0,4,3] [] [] t218571 = true := by
  dsimp only [t218571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225121_ok]
  decide +kernel
def t218570 : CertTree := (.conflictDup 0 3 7 10)
theorem t218570_ok : checkTreeNode 11 72 14 [2,10,8,1,0,5,6,13,4,3] [] [] t218570 = true := by
  decide +kernel
def t218569 : CertTree := (.conflictDup 1 3 4 6)
theorem t218569_ok : checkTreeNode 11 72 14 [2,10,8,1,13,5,6,0,4,3] [] [] t218569 = true := by
  decide +kernel
def t218568 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218568_ok : checkTreeNode 11 72 14 [2,10,8,1,0,5,6,0,4,3] [13] [] t218568 = true := by
  decide +kernel
def t218567 : CertTree := (.advance 5 7 t225120)
theorem t218567_ok : checkTreeNode 11 72 14 [2,6,12,1,10,5,9,0,4,3] [] [] t218567 = true := by
  dsimp only [t218567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225120_ok]
  decide +kernel
def t218566 : CertTree := (.advance 4 6 t225119)
theorem t218566_ok : checkTreeNode 11 72 14 [2,6,12,1,9,5,11,0,4,3] [] [] t218566 = true := by
  dsimp only [t218566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225119_ok]
  decide +kernel
def t218565 : CertTree := (.branch false t225117 [(1,t225118)])
theorem t218565_ok : checkTreeNode 11 72 14 [2,0,10,1,5,13,9,8,4,3] [] [] t218565 = true := by
  dsimp only [t218565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225117_ok,t225118_ok]
  decide +kernel
def t218564 : CertTree := (.conflictDup 0 2 7 10)
theorem t218564_ok : checkTreeNode 11 72 14 [2,13,10,1,5,0,9,8,4,3] [] [] t218564 = true := by
  decide +kernel
def t218563 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t218563_ok : checkTreeNode 11 72 14 [2,0,10,1,5,0,9,8,4,3] [13] [] t218563 = true := by
  decide +kernel
def t218562 : CertTree := (.conflictDup 4 6 6 8)
theorem t218562_ok : checkTreeNode 11 72 14 [2,9,0,1,5,13,10,8,4,3] [] [] t218562 = true := by
  decide +kernel
def t218561 : CertTree := (.conflictDup 0 4 6 10)
theorem t218561_ok : checkTreeNode 11 72 14 [2,9,13,1,5,0,10,8,4,3] [] [] t218561 = true := by
  decide +kernel
def t218560 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218560_ok : checkTreeNode 11 72 14 [2,9,0,1,5,0,10,8,4,3] [13] [] t218560 = true := by
  decide +kernel
def t218559 : CertTree := (.advance 3 6 t225116)
theorem t218559_ok : checkTreeNode 11 72 14 [2,10,0,1,5,8,9,11,4,3] [] [] t218559 = true := by
  dsimp only [t218559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225116_ok]
  decide +kernel
def t218558 : CertTree := (.advance 3 6 t225115)
theorem t218558_ok : checkTreeNode 11 72 14 [2,9,0,1,5,8,10,12,4,3] [] [] t218558 = true := by
  dsimp only [t218558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225115_ok]
  decide +kernel
def t218557 : CertTree := (.branch false t225113 [(2,t225114)])
theorem t218557_ok : checkTreeNode 11 72 14 [2,8,0,1,5,12,11,9,4,3] [] [] t218557 = true := by
  dsimp only [t218557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225113_ok,t225114_ok]
  decide +kernel
def t218556 : CertTree := (.conflictDup 2 5 7 10)
theorem t218556_ok : checkTreeNode 11 72 14 [2,8,13,1,5,9,11,12,4,3] [] [] t218556 = true := by
  decide +kernel
def t218555 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t218555_ok : checkTreeNode 11 72 14 [2,8,0,1,5,9,11,12,4,3] [13] [] t218555 = true := by
  decide +kernel
def t204490 : CertTree := (.branch false t218586 [(2,t218587),(7,t218588)])
theorem t204490_ok : checkTreeNode 11 72 13 [2,10,0,1,8,6,5,0,4,3] [] [] t204490 = true := by
  dsimp only [t204490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218586_ok,t218587_ok,t218588_ok]
  decide +kernel
def t204489 : CertTree := (.branch false t218583 [(4,t218584),(7,t218585)])
theorem t204489_ok : checkTreeNode 11 72 13 [2,10,8,1,0,6,5,0,4,3] [] [] t204489 = true := by
  dsimp only [t204489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218583_ok,t218584_ok,t218585_ok]
  decide +kernel
def t204488 : CertTree := (.advance 7 9 t218582)
theorem t204488_ok : checkTreeNode 11 72 13 [2,6,0,1,10,12,5,9,4,3] [] [] t204488 = true := by
  dsimp only [t204488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218582_ok]
  decide +kernel
def t204487 : CertTree := (.conflictDup 2 4 7 9)
theorem t204487_ok : checkTreeNode 11 72 13 [2,6,12,1,10,0,5,9,4,3] [] [] t204487 = true := by
  decide +kernel
def t204486 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t204486_ok : checkTreeNode 11 72 13 [2,6,0,1,10,0,5,9,4,3] [12] [] t204486 = true := by
  decide +kernel
def t204485 : CertTree := (.conflictDup 4 6 7 10)
theorem t204485_ok : checkTreeNode 11 72 13 [2,6,0,1,10,9,5,12,4,3] [] [] t204485 = true := by
  decide +kernel
def t204484 : CertTree := (.conflictDup 1 4 4 6)
theorem t204484_ok : checkTreeNode 11 72 13 [2,6,12,1,10,9,5,0,4,3] [] [] t204484 = true := by
  decide +kernel
def t204483 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t204483_ok : checkTreeNode 11 72 13 [2,6,0,1,10,9,5,0,4,3] [12] [] t204483 = true := by
  decide +kernel
def t204482 : CertTree := (.conflictDup 0 4 7 10)
theorem t204482_ok : checkTreeNode 11 72 13 [2,6,10,1,0,9,5,12,4,3] [] [] t204482 = true := by
  decide +kernel
def t204481 : CertTree := (.advance 3 5 t218581)
theorem t204481_ok : checkTreeNode 11 72 13 [2,6,10,1,12,9,5,0,4,3] [] [] t204481 = true := by
  dsimp only [t204481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218581_ok]
  decide +kernel
def t204480 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204480_ok : checkTreeNode 11 72 13 [2,6,10,1,0,9,5,0,4,3] [12] [] t204480 = true := by
  decide +kernel
def t204479 : CertTree := (.branch false t218579 [(2,t218580)])
theorem t204479_ok : checkTreeNode 11 72 13 [2,6,0,1,9,12,5,11,4,3] [] [] t204479 = true := by
  dsimp only [t204479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218579_ok,t218580_ok]
  decide +kernel
def t204478 : CertTree := (.conflictDup 1 3 7 10)
theorem t204478_ok : checkTreeNode 11 72 13 [2,6,12,1,9,0,5,11,4,3] [] [] t204478 = true := by
  decide +kernel
def t204477 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t204477_ok : checkTreeNode 11 72 13 [2,6,0,1,9,0,5,11,4,3] [12] [] t204477 = true := by
  decide +kernel
def t204476 : CertTree := (.conflictDup 5 7 7 9)
theorem t204476_ok : checkTreeNode 11 72 13 [2,6,0,1,9,11,5,12,4,3] [] [] t204476 = true := by
  decide +kernel
def t204475 : CertTree := (.conflictDup 0 3 4 6)
theorem t204475_ok : checkTreeNode 11 72 13 [2,6,12,1,9,11,5,0,4,3] [] [] t204475 = true := by
  decide +kernel
def t204474 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t204474_ok : checkTreeNode 11 72 13 [2,6,0,1,9,11,5,0,4,3] [12] [] t204474 = true := by
  decide +kernel
def t204473 : CertTree := (.branch false t218576 [(5,t218577),(7,t218578)])
theorem t204473_ok : checkTreeNode 11 72 13 [2,6,11,1,9,0,5,0,4,3] [] [] t204473 = true := by
  dsimp only [t204473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218576_ok,t218577_ok,t218578_ok]
  decide +kernel
def t204472 : CertTree := (.branch false t218573 [(5,t218574),(7,t218575)])
theorem t204472_ok : checkTreeNode 11 72 13 [2,6,9,1,11,0,5,0,4,3] [] [] t204472 = true := by
  dsimp only [t204472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218573_ok,t218574_ok,t218575_ok]
  decide +kernel
def t204471 : CertTree := (.advance 7 10 t218572)
theorem t204471_ok : checkTreeNode 11 72 13 [2,0,8,1,11,5,0,6,4,3] [] [] t204471 = true := by
  dsimp only [t204471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218572_ok]
  decide +kernel
def t204470 : CertTree := (.advance 4 6 t218571)
theorem t204470_ok : checkTreeNode 11 72 13 [2,10,0,1,8,5,6,0,4,3] [] [] t204470 = true := by
  dsimp only [t204470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218571_ok]
  decide +kernel
def t204469 : CertTree := (.branch false t218568 [(4,t218569),(7,t218570)])
theorem t204469_ok : checkTreeNode 11 72 13 [2,10,8,1,0,5,6,0,4,3] [] [] t204469 = true := by
  dsimp only [t204469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218568_ok,t218569_ok,t218570_ok]
  decide +kernel
def t204468 : CertTree := (.conflictDup 3 6 7 9)
theorem t204468_ok : checkTreeNode 11 72 13 [2,6,0,1,10,5,9,12,4,3] [] [] t204468 = true := by
  decide +kernel
def t204467 : CertTree := (.advance 2 4 t218567)
theorem t204467_ok : checkTreeNode 11 72 13 [2,6,12,1,10,5,9,0,4,3] [] [] t204467 = true := by
  dsimp only [t204467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218567_ok]
  decide +kernel
def t204466 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t204466_ok : checkTreeNode 11 72 13 [2,6,0,1,10,5,9,0,4,3] [12] [] t204466 = true := by
  decide +kernel
def t204465 : CertTree := (.conflictDup 0 4 7 10)
theorem t204465_ok : checkTreeNode 11 72 13 [2,6,10,1,0,5,9,12,4,3] [] [] t204465 = true := by
  decide +kernel
def t204464 : CertTree := (.conflictDup 1 4 4 6)
theorem t204464_ok : checkTreeNode 11 72 13 [2,6,10,1,12,5,9,0,4,3] [] [] t204464 = true := by
  decide +kernel
def t204463 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204463_ok : checkTreeNode 11 72 13 [2,6,10,1,0,5,9,0,4,3] [12] [] t204463 = true := by
  decide +kernel
def t204462 : CertTree := (.conflictDup 5 7 7 9)
theorem t204462_ok : checkTreeNode 11 72 13 [2,6,0,1,9,5,11,12,4,3] [] [] t204462 = true := by
  decide +kernel
def t204461 : CertTree := (.advance 2 4 t218566)
theorem t204461_ok : checkTreeNode 11 72 13 [2,6,12,1,9,5,11,0,4,3] [] [] t204461 = true := by
  dsimp only [t204461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218566_ok]
  decide +kernel
def t204460 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t204460_ok : checkTreeNode 11 72 13 [2,6,0,1,9,5,11,0,4,3] [12] [] t204460 = true := by
  decide +kernel
def t204459 : CertTree := (.branch false t218563 [(1,t218564),(5,t218565)])
theorem t204459_ok : checkTreeNode 11 72 13 [2,0,10,1,5,0,9,8,4,3] [] [] t204459 = true := by
  dsimp only [t204459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218563_ok,t218564_ok,t218565_ok]
  decide +kernel
def t204458 : CertTree := (.branch false t218560 [(2,t218561),(5,t218562)])
theorem t204458_ok : checkTreeNode 11 72 13 [2,9,0,1,5,0,10,8,4,3] [] [] t204458 = true := by
  dsimp only [t204458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218560_ok,t218561_ok,t218562_ok]
  decide +kernel
def t204457 : CertTree := (.conflictDup 5 7 7 10)
theorem t204457_ok : checkTreeNode 11 72 13 [2,0,9,1,5,11,8,12,4,3] [] [] t204457 = true := by
  decide +kernel
def t204456 : CertTree := (.conflictDup 0 4 4 7)
theorem t204456_ok : checkTreeNode 11 72 13 [2,12,9,1,5,11,8,0,4,3] [] [] t204456 = true := by
  decide +kernel
def t204455 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t204455_ok : checkTreeNode 11 72 13 [2,0,9,1,5,11,8,0,4,3] [12] [] t204455 = true := by
  decide +kernel
def t204454 : CertTree := (.conflictDup 4 6 7 10)
theorem t204454_ok : checkTreeNode 11 72 13 [2,9,0,1,5,12,8,10,4,3] [] [] t204454 = true := by
  decide +kernel
def t204453 : CertTree := (.conflictDup 1 4 6 9)
theorem t204453_ok : checkTreeNode 11 72 13 [2,9,12,1,5,0,8,10,4,3] [] [] t204453 = true := by
  decide +kernel
def t204452 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204452_ok : checkTreeNode 11 72 13 [2,9,0,1,5,0,8,10,4,3] [12] [] t204452 = true := by
  decide +kernel
def t204451 : CertTree := (.conflictDup 3 6 7 9)
theorem t204451_ok : checkTreeNode 11 72 13 [2,9,0,1,5,10,8,12,4,3] [] [] t204451 = true := by
  decide +kernel
def t204450 : CertTree := (.conflictDup 2 5 5 7)
theorem t204450_ok : checkTreeNode 11 72 13 [2,9,12,1,5,10,8,0,4,3] [] [] t204450 = true := by
  decide +kernel
def t204449 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204449_ok : checkTreeNode 11 72 13 [2,9,0,1,5,10,8,0,4,3] [12] [] t204449 = true := by
  decide +kernel
def t204448 : CertTree := (.advance 4 6 t218559)
theorem t204448_ok : checkTreeNode 11 72 13 [2,10,0,1,5,8,9,11,4,3] [] [] t204448 = true := by
  dsimp only [t204448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218559_ok]
  decide +kernel
def t204447 : CertTree := (.advance 4 6 t218558)
theorem t204447_ok : checkTreeNode 11 72 13 [2,9,0,1,5,8,10,12,4,3] [] [] t204447 = true := by
  dsimp only [t204447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218558_ok]
  decide +kernel
def t204446 : CertTree := (.conflictDup 2 5 5 7)
theorem t204446_ok : checkTreeNode 11 72 13 [2,9,12,1,5,8,10,0,4,3] [] [] t204446 = true := by
  decide +kernel
def t204445 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204445_ok : checkTreeNode 11 72 13 [2,9,0,1,5,8,10,0,4,3] [12] [] t204445 = true := by
  decide +kernel
def t204444 : CertTree := (.advance 7 9 t218557)
theorem t204444_ok : checkTreeNode 11 72 13 [2,8,0,1,5,12,11,9,4,3] [] [] t204444 = true := by
  dsimp only [t204444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218557_ok]
  decide +kernel
def t204443 : CertTree := (.conflictDup 2 4 7 9)
theorem t204443_ok : checkTreeNode 11 72 13 [2,8,12,1,5,0,11,9,4,3] [] [] t204443 = true := by
  decide +kernel
def t204442 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204442_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,11,9,4,3] [12] [] t204442 = true := by
  decide +kernel
def t204441 : CertTree := (.conflictDup 3 6 7 10)
theorem t204441_ok : checkTreeNode 11 72 13 [2,8,0,1,5,12,9,11,4,3] [] [] t204441 = true := by
  decide +kernel
def t204440 : CertTree := (.conflictDup 2 5 7 10)
theorem t204440_ok : checkTreeNode 11 72 13 [2,8,12,1,5,0,9,11,4,3] [] [] t204440 = true := by
  decide +kernel
def t204439 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204439_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,9,11,4,3] [12] [] t204439 = true := by
  decide +kernel
def t204438 : CertTree := (.conflictDup 4 6 7 9)
theorem t204438_ok : checkTreeNode 11 72 13 [2,8,0,1,5,11,9,12,4,3] [] [] t204438 = true := by
  decide +kernel
def t204437 : CertTree := (.conflictDup 1 3 5 7)
theorem t204437_ok : checkTreeNode 11 72 13 [2,8,12,1,5,11,9,0,4,3] [] [] t204437 = true := by
  decide +kernel
def t204436 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204436_ok : checkTreeNode 11 72 13 [2,8,0,1,5,11,9,0,4,3] [12] [] t204436 = true := by
  decide +kernel
def t204435 : CertTree := (.branch false t218555 [(2,t218556)])
theorem t204435_ok : checkTreeNode 11 72 13 [2,8,0,1,5,9,11,12,4,3] [] [] t204435 = true := by
  dsimp only [t204435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218555_ok,t218556_ok]
  decide +kernel
def t204434 : CertTree := (.conflictDup 1 3 5 7)
theorem t204434_ok : checkTreeNode 11 72 13 [2,8,12,1,5,9,11,0,4,3] [] [] t204434 = true := by
  decide +kernel
def t204433 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204433_ok : checkTreeNode 11 72 13 [2,8,0,1,5,9,11,0,4,3] [12] [] t204433 = true := by
  decide +kernel
def t179084 : CertTree := (.advance 0 2 t204490)
theorem t179084_ok : checkTreeNode 11 72 12 [2,10,0,1,8,6,5,0,4,3] [] [] t179084 = true := by
  dsimp only [t179084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204490_ok]
  decide +kernel
def t179083 : CertTree := (.advance 0 2 t204489)
theorem t179083_ok : checkTreeNode 11 72 12 [2,10,8,1,0,6,5,0,4,3] [] [] t179083 = true := by
  dsimp only [t179083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204489_ok]
  decide +kernel
def t179082 : CertTree := (.conflictDup 4 6 6 10)
theorem t179082_ok : checkTreeNode 11 72 12 [2,6,0,1,11,10,5,9,4,3] [] [] t179082 = true := by
  decide +kernel
def t179081 : CertTree := (.conflictDup 1 4 6 9)
theorem t179081_ok : checkTreeNode 11 72 12 [2,6,11,1,0,10,5,9,4,3] [] [] t179081 = true := by
  decide +kernel
def t179080 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179080_ok : checkTreeNode 11 72 12 [2,6,0,1,0,10,5,9,4,3] [11] [] t179080 = true := by
  decide +kernel
def t179079 : CertTree := (.branch false t204486 [(2,t204487),(5,t204488)])
theorem t179079_ok : checkTreeNode 11 72 12 [2,6,0,1,10,0,5,9,4,3] [] [] t179079 = true := by
  dsimp only [t179079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204486_ok,t204487_ok,t204488_ok]
  decide +kernel
def t179078 : CertTree := (.branch false t204483 [(2,t204484),(7,t204485)])
theorem t179078_ok : checkTreeNode 11 72 12 [2,6,0,1,10,9,5,0,4,3] [] [] t179078 = true := by
  dsimp only [t179078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204483_ok,t204484_ok,t204485_ok]
  decide +kernel
def t179077 : CertTree := (.branch false t204480 [(4,t204481),(7,t204482)])
theorem t179077_ok : checkTreeNode 11 72 12 [2,6,10,1,0,9,5,0,4,3] [] [] t179077 = true := by
  dsimp only [t179077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204480_ok,t204481_ok,t204482_ok]
  decide +kernel
def t179076 : CertTree := (.branch false t204477 [(2,t204478),(5,t204479)])
theorem t179076_ok : checkTreeNode 11 72 12 [2,6,0,1,9,0,5,11,4,3] [] [] t179076 = true := by
  dsimp only [t179076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204477_ok,t204478_ok,t204479_ok]
  decide +kernel
def t179075 : CertTree := (.branch false t204474 [(2,t204475),(7,t204476)])
theorem t179075_ok : checkTreeNode 11 72 12 [2,6,0,1,9,11,5,0,4,3] [] [] t179075 = true := by
  dsimp only [t179075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204474_ok,t204475_ok,t204476_ok]
  decide +kernel
def t179074 : CertTree := (.advance 2 4 t204473)
theorem t179074_ok : checkTreeNode 11 72 12 [2,6,11,1,9,0,5,0,4,3] [] [] t179074 = true := by
  dsimp only [t179074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204473_ok]
  decide +kernel
def t179073 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t179073_ok : checkTreeNode 11 72 12 [2,6,0,1,9,0,5,0,4,3] [11] [] t179073 = true := by
  decide +kernel
def t179072 : CertTree := (.conflictDup 0 4 7 10)
theorem t179072_ok : checkTreeNode 11 72 12 [2,6,9,1,0,0,5,11,4,3] [] [] t179072 = true := by
  decide +kernel
def t179071 : CertTree := (.conflictDup 1 4 5 7)
theorem t179071_ok : checkTreeNode 11 72 12 [2,6,9,1,0,11,5,0,4,3] [] [] t179071 = true := by
  decide +kernel
def t179070 : CertTree := (.advance 3 5 t204472)
theorem t179070_ok : checkTreeNode 11 72 12 [2,6,9,1,11,0,5,0,4,3] [] [] t179070 = true := by
  dsimp only [t179070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204472_ok]
  decide +kernel
def t179069 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t179069_ok : checkTreeNode 11 72 12 [2,6,9,1,0,0,5,0,4,3] [11] [] t179069 = true := by
  decide +kernel
def t179068 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t179068_ok : checkTreeNode 11 72 12 [2,0,8,1,0,5,11,6,4,3] [] [] t179068 = true := by
  decide +kernel
def t179067 : CertTree := (.advance 3 5 t204471)
theorem t179067_ok : checkTreeNode 11 72 12 [2,0,8,1,11,5,0,6,4,3] [] [] t179067 = true := by
  dsimp only [t179067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204471_ok]
  decide +kernel
def t179066 : CertTree := (.conflictDup 0 2 7 10)
theorem t179066_ok : checkTreeNode 11 72 12 [2,11,8,1,0,5,0,6,4,3] [] [] t179066 = true := by
  decide +kernel
def t179065 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t179065_ok : checkTreeNode 11 72 12 [2,0,8,1,0,5,0,6,4,3] [11] [] t179065 = true := by
  decide +kernel
def t179064 : CertTree := (.advance 0 2 t204470)
theorem t179064_ok : checkTreeNode 11 72 12 [2,10,0,1,8,5,6,0,4,3] [] [] t179064 = true := by
  dsimp only [t179064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204470_ok]
  decide +kernel
def t179063 : CertTree := (.advance 0 2 t204469)
theorem t179063_ok : checkTreeNode 11 72 12 [2,10,8,1,0,5,6,0,4,3] [] [] t179063 = true := by
  dsimp only [t179063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204469_ok]
  decide +kernel
def t179062 : CertTree := (.conflictDup 4 6 7 10)
theorem t179062_ok : checkTreeNode 11 72 12 [2,6,0,1,11,5,10,9,4,3] [] [] t179062 = true := by
  decide +kernel
def t179061 : CertTree := (.conflictDup 0 3 6 8)
theorem t179061_ok : checkTreeNode 11 72 12 [2,6,11,1,0,5,10,9,4,3] [] [] t179061 = true := by
  decide +kernel
def t179060 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179060_ok : checkTreeNode 11 72 12 [2,6,0,1,0,5,10,9,4,3] [11] [] t179060 = true := by
  decide +kernel
def t179059 : CertTree := (.branch false t204466 [(2,t204467),(7,t204468)])
theorem t179059_ok : checkTreeNode 11 72 12 [2,6,0,1,10,5,9,0,4,3] [] [] t179059 = true := by
  dsimp only [t179059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204466_ok,t204467_ok,t204468_ok]
  decide +kernel
def t179058 : CertTree := (.branch false t204463 [(4,t204464),(7,t204465)])
theorem t179058_ok : checkTreeNode 11 72 12 [2,6,10,1,0,5,9,0,4,3] [] [] t179058 = true := by
  dsimp only [t179058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204463_ok,t204464_ok,t204465_ok]
  decide +kernel
def t179057 : CertTree := (.conflictDup 3 6 7 9)
theorem t179057_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,0,11,4,3] [] [] t179057 = true := by
  decide +kernel
def t179056 : CertTree := (.branch false t204460 [(2,t204461),(7,t204462)])
theorem t179056_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,11,0,4,3] [] [] t179056 = true := by
  dsimp only [t179056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204460_ok,t204461_ok,t204462_ok]
  decide +kernel
def t179055 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t179055_ok : checkTreeNode 11 72 12 [2,6,11,1,9,5,0,0,4,3] [] [] t179055 = true := by
  decide +kernel
def t179054 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t179054_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,0,0,4,3] [11] [] t179054 = true := by
  decide +kernel
def t179053 : CertTree := (.conflictDup 0 4 7 10)
theorem t179053_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,0,11,4,3] [] [] t179053 = true := by
  decide +kernel
def t179052 : CertTree := (.conflictDup 1 4 5 7)
theorem t179052_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,11,0,4,3] [] [] t179052 = true := by
  decide +kernel
def t179051 : CertTree := (.conflictDup 1 4 4 6)
theorem t179051_ok : checkTreeNode 11 72 12 [2,6,9,1,11,5,0,0,4,3] [] [] t179051 = true := by
  decide +kernel
def t179050 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t179050_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,0,0,4,3] [11] [] t179050 = true := by
  decide +kernel
def t179049 : CertTree := (.advance 7 9 t204459)
theorem t179049_ok : checkTreeNode 11 72 12 [2,0,10,1,5,0,9,8,4,3] [] [] t179049 = true := by
  dsimp only [t179049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204459_ok]
  decide +kernel
def t179048 : CertTree := (.advance 7 9 t204458)
theorem t179048_ok : checkTreeNode 11 72 12 [2,9,0,1,5,0,10,8,4,3] [] [] t179048 = true := by
  dsimp only [t179048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204458_ok]
  decide +kernel
def t179047 : CertTree := (.conflictDup 4 6 7 10)
theorem t179047_ok : checkTreeNode 11 72 12 [2,10,0,1,5,11,8,9,4,3] [] [] t179047 = true := by
  decide +kernel
def t179046 : CertTree := (.conflictDup 0 4 6 10)
theorem t179046_ok : checkTreeNode 11 72 12 [2,10,11,1,5,0,8,9,4,3] [] [] t179046 = true := by
  decide +kernel
def t179045 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t179045_ok : checkTreeNode 11 72 12 [2,10,0,1,5,0,8,9,4,3] [11] [] t179045 = true := by
  decide +kernel
def t179044 : CertTree := (.conflictDup 3 6 7 9)
theorem t179044_ok : checkTreeNode 11 72 12 [2,10,0,1,5,9,8,11,4,3] [] [] t179044 = true := by
  decide +kernel
def t179043 : CertTree := (.conflictDup 2 5 5 7)
theorem t179043_ok : checkTreeNode 11 72 12 [2,10,11,1,5,9,8,0,4,3] [] [] t179043 = true := by
  decide +kernel
def t179042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179042_ok : checkTreeNode 11 72 12 [2,10,0,1,5,9,8,0,4,3] [11] [] t179042 = true := by
  decide +kernel
def t179041 : CertTree := (.conflictDup 2 5 7 9)
theorem t179041_ok : checkTreeNode 11 72 12 [2,0,9,1,5,0,8,11,4,3] [] [] t179041 = true := by
  decide +kernel
def t179040 : CertTree := (.branch false t204455 [(1,t204456),(7,t204457)])
theorem t179040_ok : checkTreeNode 11 72 12 [2,0,9,1,5,11,8,0,4,3] [] [] t179040 = true := by
  dsimp only [t179040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204455_ok,t204456_ok,t204457_ok]
  decide +kernel
def t179039 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t179039_ok : checkTreeNode 11 72 12 [2,11,9,1,5,0,8,0,4,3] [] [] t179039 = true := by
  decide +kernel
def t179038 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179038_ok : checkTreeNode 11 72 12 [2,0,9,1,5,0,8,0,4,3] [11] [] t179038 = true := by
  decide +kernel
def t179037 : CertTree := (.branch false t204452 [(2,t204453),(5,t204454)])
theorem t179037_ok : checkTreeNode 11 72 12 [2,9,0,1,5,0,8,10,4,3] [] [] t179037 = true := by
  dsimp only [t179037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204452_ok,t204453_ok,t204454_ok]
  decide +kernel
def t179036 : CertTree := (.branch false t204449 [(2,t204450),(7,t204451)])
theorem t179036_ok : checkTreeNode 11 72 12 [2,9,0,1,5,10,8,0,4,3] [] [] t179036 = true := by
  dsimp only [t179036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204449_ok,t204450_ok,t204451_ok]
  decide +kernel
def t179035 : CertTree := (.advance 0 2 t204448)
theorem t179035_ok : checkTreeNode 11 72 12 [2,10,0,1,5,8,9,11,4,3] [] [] t179035 = true := by
  dsimp only [t179035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204448_ok]
  decide +kernel
def t179034 : CertTree := (.conflictDup 2 5 5 7)
theorem t179034_ok : checkTreeNode 11 72 12 [2,10,11,1,5,8,9,0,4,3] [] [] t179034 = true := by
  decide +kernel
def t179033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179033_ok : checkTreeNode 11 72 12 [2,10,0,1,5,8,9,0,4,3] [11] [] t179033 = true := by
  decide +kernel
def t179032 : CertTree := (.branch false t204445 [(2,t204446),(7,t204447)])
theorem t179032_ok : checkTreeNode 11 72 12 [2,9,0,1,5,8,10,0,4,3] [] [] t179032 = true := by
  dsimp only [t179032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204445_ok,t204446_ok,t204447_ok]
  decide +kernel
def t179031 : CertTree := (.branch false t204442 [(2,t204443),(5,t204444)])
theorem t179031_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,11,9,4,3] [] [] t179031 = true := by
  dsimp only [t179031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204442_ok,t204443_ok,t204444_ok]
  decide +kernel
def t179030 : CertTree := (.conflictDup 4 6 7 10)
theorem t179030_ok : checkTreeNode 11 72 12 [2,8,0,1,5,11,0,9,4,3] [] [] t179030 = true := by
  decide +kernel
def t179029 : CertTree := (.dual 16 [(1,p 0x153c63143188),(1,p 0x113c63143188),(8,p 0x1e318c)] [])
theorem t179029_ok : checkTreeNode 11 72 12 [2,8,11,1,5,0,0,9,4,3] [] [] t179029 = true := by
  decide +kernel
def t179028 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t179028_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,0,9,4,3] [11] [] t179028 = true := by
  decide +kernel
def t179027 : CertTree := (.branch false t204439 [(2,t204440),(5,t204441)])
theorem t179027_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,9,11,4,3] [] [] t179027 = true := by
  dsimp only [t179027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204439_ok,t204440_ok,t204441_ok]
  decide +kernel
def t179026 : CertTree := (.branch false t204436 [(2,t204437),(7,t204438)])
theorem t179026_ok : checkTreeNode 11 72 12 [2,8,0,1,5,11,9,0,4,3] [] [] t179026 = true := by
  dsimp only [t179026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204436_ok,t204437_ok,t204438_ok]
  decide +kernel
def t179025 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t179025_ok : checkTreeNode 11 72 12 [2,8,11,1,5,0,9,0,4,3] [] [] t179025 = true := by
  decide +kernel
def t179024 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t179024_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,9,0,4,3] [11] [] t179024 = true := by
  decide +kernel
def t179023 : CertTree := (.conflictDup 3 6 7 9)
theorem t179023_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,0,11,4,3] [] [] t179023 = true := by
  decide +kernel
def t179022 : CertTree := (.branch false t204433 [(2,t204434),(7,t204435)])
theorem t179022_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,11,0,4,3] [] [] t179022 = true := by
  dsimp only [t179022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204433_ok,t204434_ok,t204435_ok]
  decide +kernel
def t179021 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t179021_ok : checkTreeNode 11 72 12 [2,8,11,1,5,9,0,0,4,3] [] [] t179021 = true := by
  decide +kernel
def t179020 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t179020_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,0,0,4,3] [11] [] t179020 = true := by
  decide +kernel
def t145274 : CertTree := (.conflictDup 4 6 7 9)
theorem t145274_ok : checkTreeNode 11 72 11 [2,0,0,1,8,6,5,10,4,3] [] [] t145274 = true := by
  decide +kernel
def t145273 : CertTree := (.conflictDup 2 4 5 7)
theorem t145273_ok : checkTreeNode 11 72 11 [2,0,10,1,8,6,5,0,4,3] [] [] t145273 = true := by
  decide +kernel
def t145272 : CertTree := (.advance 5 7 t179084)
theorem t145272_ok : checkTreeNode 11 72 11 [2,10,0,1,8,6,5,0,4,3] [] [] t145272 = true := by
  dsimp only [t145272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179084_ok]
  decide +kernel
def t145271 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145271_ok : checkTreeNode 11 72 11 [2,0,0,1,8,6,5,0,4,3] [10] [] t145271 = true := by
  decide +kernel
def t145270 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t145270_ok : checkTreeNode 11 72 11 [2,0,8,1,0,6,5,10,4,3] [] [] t145270 = true := by
  decide +kernel
def t145269 : CertTree := (.conflictDup 3 5 5 7)
theorem t145269_ok : checkTreeNode 11 72 11 [2,0,8,1,10,6,5,0,4,3] [] [] t145269 = true := by
  decide +kernel
def t145268 : CertTree := (.advance 5 7 t179083)
theorem t145268_ok : checkTreeNode 11 72 11 [2,10,8,1,0,6,5,0,4,3] [] [] t145268 = true := by
  dsimp only [t145268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179083_ok]
  decide +kernel
def t145267 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145267_ok : checkTreeNode 11 72 11 [2,0,8,1,0,6,5,0,4,3] [10] [] t145267 = true := by
  decide +kernel
def t145266 : CertTree := (.branch false t179080 [(2,t179081),(4,t179082)])
theorem t145266_ok : checkTreeNode 11 72 11 [2,6,0,1,0,10,5,9,4,3] [] [] t145266 = true := by
  dsimp only [t145266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179080_ok,t179081_ok,t179082_ok]
  decide +kernel
def t145265 : CertTree := (.advance 3 5 t179079)
theorem t145265_ok : checkTreeNode 11 72 11 [2,6,0,1,10,0,5,9,4,3] [] [] t145265 = true := by
  dsimp only [t145265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179079_ok]
  decide +kernel
def t145264 : CertTree := (.conflictDup 1 3 7 10)
theorem t145264_ok : checkTreeNode 11 72 11 [2,6,10,1,0,0,5,9,4,3] [] [] t145264 = true := by
  decide +kernel
def t145263 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t145263_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,5,9,4,3] [10] [] t145263 = true := by
  decide +kernel
def t145262 : CertTree := (.conflictDup 5 7 7 9)
theorem t145262_ok : checkTreeNode 11 72 11 [2,6,0,1,0,9,5,10,4,3] [] [] t145262 = true := by
  decide +kernel
def t145261 : CertTree := (.advance 3 5 t179078)
theorem t145261_ok : checkTreeNode 11 72 11 [2,6,0,1,10,9,5,0,4,3] [] [] t145261 = true := by
  dsimp only [t145261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179078_ok]
  decide +kernel
def t145260 : CertTree := (.advance 2 4 t179077)
theorem t145260_ok : checkTreeNode 11 72 11 [2,6,10,1,0,9,5,0,4,3] [] [] t145260 = true := by
  dsimp only [t145260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179077_ok]
  decide +kernel
def t145259 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t145259_ok : checkTreeNode 11 72 11 [2,6,0,1,0,9,5,0,4,3] [10] [] t145259 = true := by
  decide +kernel
def t145258 : CertTree := (.branch false t179073 [(2,t179074),(5,t179075),(7,t179076)])
theorem t145258_ok : checkTreeNode 11 72 11 [2,6,0,1,9,0,5,0,4,3] [] [] t145258 = true := by
  dsimp only [t145258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179073_ok,t179074_ok,t179075_ok,t179076_ok]
  decide +kernel
def t145257 : CertTree := (.branch false t179069 [(4,t179070),(5,t179071),(7,t179072)])
theorem t145257_ok : checkTreeNode 11 72 11 [2,6,9,1,0,0,5,0,4,3] [] [] t145257 = true := by
  dsimp only [t145257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179069_ok,t179070_ok,t179071_ok,t179072_ok]
  decide +kernel
def t145256 : CertTree := (.branch false t179065 [(1,t179066),(4,t179067),(6,t179068)])
theorem t145256_ok : checkTreeNode 11 72 11 [2,0,8,1,0,5,0,6,4,3] [] [] t145256 = true := by
  dsimp only [t145256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179065_ok,t179066_ok,t179067_ok,t179068_ok]
  decide +kernel
def t145255 : CertTree := (.conflictDup 3 6 7 9)
theorem t145255_ok : checkTreeNode 11 72 11 [2,0,0,1,8,5,6,10,4,3] [] [] t145255 = true := by
  decide +kernel
def t145254 : CertTree := (.conflictDup 2 4 5 7)
theorem t145254_ok : checkTreeNode 11 72 11 [2,0,10,1,8,5,6,0,4,3] [] [] t145254 = true := by
  decide +kernel
def t145253 : CertTree := (.advance 5 7 t179064)
theorem t145253_ok : checkTreeNode 11 72 11 [2,10,0,1,8,5,6,0,4,3] [] [] t145253 = true := by
  dsimp only [t145253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179064_ok]
  decide +kernel
def t145252 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145252_ok : checkTreeNode 11 72 11 [2,0,0,1,8,5,6,0,4,3] [10] [] t145252 = true := by
  decide +kernel
def t145251 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t145251_ok : checkTreeNode 11 72 11 [2,0,8,1,0,5,6,10,4,3] [] [] t145251 = true := by
  decide +kernel
def t145250 : CertTree := (.conflictDup 3 5 5 7)
theorem t145250_ok : checkTreeNode 11 72 11 [2,0,8,1,10,5,6,0,4,3] [] [] t145250 = true := by
  decide +kernel
def t145249 : CertTree := (.advance 5 7 t179063)
theorem t145249_ok : checkTreeNode 11 72 11 [2,10,8,1,0,5,6,0,4,3] [] [] t145249 = true := by
  dsimp only [t145249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179063_ok]
  decide +kernel
def t145248 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145248_ok : checkTreeNode 11 72 11 [2,0,8,1,0,5,6,0,4,3] [10] [] t145248 = true := by
  decide +kernel
def t145247 : CertTree := (.branch false t179060 [(2,t179061),(4,t179062)])
theorem t145247_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,10,9,4,3] [] [] t145247 = true := by
  dsimp only [t145247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179060_ok,t179061_ok,t179062_ok]
  decide +kernel
def t145246 : CertTree := (.conflictDup 3 6 7 10)
theorem t145246_ok : checkTreeNode 11 72 11 [2,6,0,1,10,5,0,9,4,3] [] [] t145246 = true := by
  decide +kernel
def t145245 : CertTree := (.conflictDup 1 3 7 10)
theorem t145245_ok : checkTreeNode 11 72 11 [2,6,10,1,0,5,0,9,4,3] [] [] t145245 = true := by
  decide +kernel
def t145244 : CertTree := (.dual 16 [(2,p 0x1520e61e31482c418820c2),(1,p 0x1e39cc34629020c6)] [])
theorem t145244_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,0,9,4,3] [10] [] t145244 = true := by
  decide +kernel
def t145243 : CertTree := (.conflictDup 5 7 7 9)
theorem t145243_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,9,10,4,3] [] [] t145243 = true := by
  decide +kernel
def t145242 : CertTree := (.advance 3 5 t179059)
theorem t145242_ok : checkTreeNode 11 72 11 [2,6,0,1,10,5,9,0,4,3] [] [] t145242 = true := by
  dsimp only [t145242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179059_ok]
  decide +kernel
def t145241 : CertTree := (.advance 2 4 t179058)
theorem t145241_ok : checkTreeNode 11 72 11 [2,6,10,1,0,5,9,0,4,3] [] [] t145241 = true := by
  dsimp only [t145241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179058_ok]
  decide +kernel
def t145240 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t145240_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,9,0,4,3] [10] [] t145240 = true := by
  decide +kernel
def t145239 : CertTree := (.branch false t179054 [(2,t179055),(6,t179056),(7,t179057)])
theorem t145239_ok : checkTreeNode 11 72 11 [2,6,0,1,9,5,0,0,4,3] [] [] t145239 = true := by
  dsimp only [t145239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179054_ok,t179055_ok,t179056_ok,t179057_ok]
  decide +kernel
def t145238 : CertTree := (.branch false t179050 [(4,t179051),(6,t179052),(7,t179053)])
theorem t145238_ok : checkTreeNode 11 72 11 [2,6,9,1,0,5,0,0,4,3] [] [] t145238 = true := by
  dsimp only [t145238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179050_ok,t179051_ok,t179052_ok,t179053_ok]
  decide +kernel
def t145237 : CertTree := (.conflictDup 4 6 7 10)
theorem t145237_ok : checkTreeNode 11 72 11 [2,0,0,1,5,10,9,8,4,3] [] [] t145237 = true := by
  decide +kernel
def t145236 : CertTree := (.advance 2 4 t179049)
theorem t145236_ok : checkTreeNode 11 72 11 [2,0,10,1,5,0,9,8,4,3] [] [] t145236 = true := by
  dsimp only [t145236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179049_ok]
  decide +kernel
def t145235 : CertTree := (.conflictDup 0 2 7 9)
theorem t145235_ok : checkTreeNode 11 72 11 [2,10,0,1,5,0,9,8,4,3] [] [] t145235 = true := by
  decide +kernel
def t145234 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t145234_ok : checkTreeNode 11 72 11 [2,0,0,1,5,0,9,8,4,3] [10] [] t145234 = true := by
  decide +kernel
def t145233 : CertTree := (.advance 0 2 t179048)
theorem t145233_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,10,8,4,3] [] [] t145233 = true := by
  dsimp only [t145233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179048_ok]
  decide +kernel
def t145232 : CertTree := (.conflictDup 4 6 7 10)
theorem t145232_ok : checkTreeNode 11 72 11 [2,9,0,1,5,10,0,8,4,3] [] [] t145232 = true := by
  decide +kernel
def t145231 : CertTree := (.conflictDup 0 2 2 4)
theorem t145231_ok : checkTreeNode 11 72 11 [2,9,10,1,5,0,0,8,4,3] [] [] t145231 = true := by
  decide +kernel
def t145230 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t145230_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,0,8,4,3] [10] [] t145230 = true := by
  decide +kernel
def t145229 : CertTree := (.conflictDup 3 6 7 10)
theorem t145229_ok : checkTreeNode 11 72 11 [2,0,0,1,5,10,8,9,4,3] [] [] t145229 = true := by
  decide +kernel
def t145228 : CertTree := (.conflictDup 2 5 7 10)
theorem t145228_ok : checkTreeNode 11 72 11 [2,0,10,1,5,0,8,9,4,3] [] [] t145228 = true := by
  decide +kernel
def t145227 : CertTree := (.branch false t179045 [(2,t179046),(5,t179047)])
theorem t145227_ok : checkTreeNode 11 72 11 [2,10,0,1,5,0,8,9,4,3] [] [] t145227 = true := by
  dsimp only [t145227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179045_ok,t179046_ok,t179047_ok]
  decide +kernel
def t145226 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t145226_ok : checkTreeNode 11 72 11 [2,0,0,1,5,0,8,9,4,3] [10] [] t145226 = true := by
  decide +kernel
def t145225 : CertTree := (.conflictDup 5 7 7 10)
theorem t145225_ok : checkTreeNode 11 72 11 [2,0,0,1,5,9,8,10,4,3] [] [] t145225 = true := by
  decide +kernel
def t145224 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t145224_ok : checkTreeNode 11 72 11 [2,0,10,1,5,9,8,0,4,3] [] [] t145224 = true := by
  decide +kernel
def t145223 : CertTree := (.branch false t179042 [(2,t179043),(7,t179044)])
theorem t145223_ok : checkTreeNode 11 72 11 [2,10,0,1,5,9,8,0,4,3] [] [] t145223 = true := by
  dsimp only [t145223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179042_ok,t179043_ok,t179044_ok]
  decide +kernel
def t145222 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145222_ok : checkTreeNode 11 72 11 [2,0,0,1,5,9,8,0,4,3] [10] [] t145222 = true := by
  decide +kernel
def t145221 : CertTree := (.branch false t179038 [(1,t179039),(5,t179040),(7,t179041)])
theorem t145221_ok : checkTreeNode 11 72 11 [2,0,9,1,5,0,8,0,4,3] [] [] t145221 = true := by
  dsimp only [t145221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179038_ok,t179039_ok,t179040_ok,t179041_ok]
  decide +kernel
def t145220 : CertTree := (.advance 0 2 t179037)
theorem t145220_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,8,10,4,3] [] [] t145220 = true := by
  dsimp only [t145220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179037_ok]
  decide +kernel
def t145219 : CertTree := (.advance 0 2 t179036)
theorem t145219_ok : checkTreeNode 11 72 11 [2,9,0,1,5,10,8,0,4,3] [] [] t145219 = true := by
  dsimp only [t145219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179036_ok]
  decide +kernel
def t145218 : CertTree := (.conflictDup 0 2 2 4)
theorem t145218_ok : checkTreeNode 11 72 11 [2,9,10,1,5,0,8,0,4,3] [] [] t145218 = true := by
  decide +kernel
def t145217 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145217_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,8,0,4,3] [10] [] t145217 = true := by
  decide +kernel
def t145216 : CertTree := (.conflictDup 5 7 7 10)
theorem t145216_ok : checkTreeNode 11 72 11 [2,0,0,1,5,8,9,10,4,3] [] [] t145216 = true := by
  decide +kernel
def t145215 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t145215_ok : checkTreeNode 11 72 11 [2,0,10,1,5,8,9,0,4,3] [] [] t145215 = true := by
  decide +kernel
def t145214 : CertTree := (.branch false t179033 [(2,t179034),(7,t179035)])
theorem t145214_ok : checkTreeNode 11 72 11 [2,10,0,1,5,8,9,0,4,3] [] [] t145214 = true := by
  dsimp only [t145214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179033_ok,t179034_ok,t179035_ok]
  decide +kernel
def t145213 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145213_ok : checkTreeNode 11 72 11 [2,0,0,1,5,8,9,0,4,3] [10] [] t145213 = true := by
  decide +kernel
def t145212 : CertTree := (.conflictDup 3 6 7 9)
theorem t145212_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,0,10,4,3] [] [] t145212 = true := by
  decide +kernel
def t145211 : CertTree := (.advance 0 2 t179032)
theorem t145211_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,10,0,4,3] [] [] t145211 = true := by
  dsimp only [t145211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179032_ok]
  decide +kernel
def t145210 : CertTree := (.conflictDup 0 2 2 4)
theorem t145210_ok : checkTreeNode 11 72 11 [2,9,10,1,5,8,0,0,4,3] [] [] t145210 = true := by
  decide +kernel
def t145209 : CertTree := (.dual 5 [(1,p 0x1544739839ca24418818c2),(1,p 0x2239ce)] [])
theorem t145209_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,0,0,4,3] [10] [] t145209 = true := by
  decide +kernel
def t145208 : CertTree := (.conflictDup 2 5 7 9)
theorem t145208_ok : checkTreeNode 11 72 11 [2,0,8,1,5,0,0,10,4,3] [] [] t145208 = true := by
  decide +kernel
def t145207 : CertTree := (.dual 8 [(1,p 0x2a520e3c7314398818c3162882),(1,p 0x8420318c)] [])
theorem t145207_ok : checkTreeNode 11 72 11 [2,0,8,1,5,0,10,0,4,3] [] [] t145207 = true := by
  decide +kernel
def t145206 : CertTree := (.dual 10000 [(1111,p 0x1554739839ca1ce4162882),(556,p 0x151ce70a1082),(1666,p 0x2239ce)] [])
theorem t145206_ok : checkTreeNode 11 72 11 [2,0,8,1,5,10,0,0,4,3] [] [] t145206 = true := by
  decide +kernel
def t145205 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t145205_ok : checkTreeNode 11 72 11 [2,10,8,1,5,0,0,0,4,3] [] [] t145205 = true := by
  decide +kernel
def t145204 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t145204_ok : checkTreeNode 11 72 11 [2,0,8,1,5,0,0,0,4,3] [10] [] t145204 = true := by
  decide +kernel
def t145203 : CertTree := (.branch false t179028 [(2,t179029),(5,t179030),(6,t179031)])
theorem t145203_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,0,9,4,3] [] [] t145203 = true := by
  dsimp only [t145203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179028_ok,t179029_ok,t179030_ok,t179031_ok]
  decide +kernel
def t145202 : CertTree := (.branch false t179024 [(2,t179025),(5,t179026),(7,t179027)])
theorem t145202_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,9,0,4,3] [] [] t145202 = true := by
  dsimp only [t145202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179024_ok,t179025_ok,t179026_ok,t179027_ok]
  decide +kernel
def t145201 : CertTree := (.branch false t179020 [(2,t179021),(6,t179022),(7,t179023)])
theorem t145201_ok : checkTreeNode 11 72 11 [2,8,0,1,5,9,0,0,4,3] [] [] t145201 = true := by
  dsimp only [t145201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179020_ok,t179021_ok,t179022_ok,t179023_ok]
  decide +kernel
def t105985 : CertTree := (.branch false t145271 [(1,t145272),(2,t145273),(7,t145274)])
theorem t105985_ok : checkTreeNode 11 72 10 [2,0,0,1,8,6,5,0,4,3] [] [] t105985 = true := by
  dsimp only [t105985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145271_ok,t145272_ok,t145273_ok,t145274_ok]
  decide +kernel
def t105984 : CertTree := (.branch false t145267 [(1,t145268),(4,t145269),(7,t145270)])
theorem t105984_ok : checkTreeNode 11 72 10 [2,0,8,1,0,6,5,0,4,3] [] [] t105984 = true := by
  dsimp only [t105984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145267_ok,t145268_ok,t145269_ok,t145270_ok]
  decide +kernel
def t105983 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105983_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,5,9,4,3] [] [] t105983 = true := by
  decide +kernel
def t105982 : CertTree := (.conflictDup 0 2 3 5)
theorem t105982_ok : checkTreeNode 11 72 10 [2,8,0,1,9,6,5,0,4,3] [] [] t105982 = true := by
  decide +kernel
def t105981 : CertTree := (.conflictDup 0 2 2 4)
theorem t105981_ok : checkTreeNode 11 72 10 [2,8,9,1,0,6,5,0,4,3] [] [] t105981 = true := by
  decide +kernel
def t105980 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t105980_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,5,0,4,3] [9] [] t105980 = true := by
  decide +kernel
def t105979 : CertTree := (.branch false t145263 [(2,t145264),(4,t145265),(5,t145266)])
theorem t105979_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,5,9,4,3] [] [] t105979 = true := by
  dsimp only [t105979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145263_ok,t145264_ok,t145265_ok,t145266_ok]
  decide +kernel
def t105978 : CertTree := (.branch false t145259 [(2,t145260),(4,t145261),(7,t145262)])
theorem t105978_ok : checkTreeNode 11 72 10 [2,6,0,1,0,9,5,0,4,3] [] [] t105978 = true := by
  dsimp only [t105978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145259_ok,t145260_ok,t145261_ok,t145262_ok]
  decide +kernel
def t105977 : CertTree := (.advance 3 5 t145258)
theorem t105977_ok : checkTreeNode 11 72 10 [2,6,0,1,9,0,5,0,4,3] [] [] t105977 = true := by
  dsimp only [t105977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145258_ok]
  decide +kernel
def t105976 : CertTree := (.advance 2 4 t145257)
theorem t105976_ok : checkTreeNode 11 72 10 [2,6,9,1,0,0,5,0,4,3] [] [] t105976 = true := by
  dsimp only [t105976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145257_ok]
  decide +kernel
def t105975 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t105975_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,5,0,4,3] [9] [] t105975 = true := by
  decide +kernel
def t105974 : CertTree := (.advance 7 9 t145256)
theorem t105974_ok : checkTreeNode 11 72 10 [2,0,8,1,0,5,0,6,4,3] [] [] t105974 = true := by
  dsimp only [t105974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145256_ok]
  decide +kernel
def t105973 : CertTree := (.branch false t145252 [(1,t145253),(2,t145254),(7,t145255)])
theorem t105973_ok : checkTreeNode 11 72 10 [2,0,0,1,8,5,6,0,4,3] [] [] t105973 = true := by
  dsimp only [t105973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145252_ok,t145253_ok,t145254_ok,t145255_ok]
  decide +kernel
def t105972 : CertTree := (.branch false t145248 [(1,t145249),(4,t145250),(7,t145251)])
theorem t105972_ok : checkTreeNode 11 72 10 [2,0,8,1,0,5,6,0,4,3] [] [] t105972 = true := by
  dsimp only [t105972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145248_ok,t145249_ok,t145250_ok,t145251_ok]
  decide +kernel
def t105971 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105971_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,6,9,4,3] [] [] t105971 = true := by
  decide +kernel
def t105970 : CertTree := (.conflictDup 0 2 3 5)
theorem t105970_ok : checkTreeNode 11 72 10 [2,8,0,1,9,5,6,0,4,3] [] [] t105970 = true := by
  decide +kernel
def t105969 : CertTree := (.conflictDup 0 2 2 4)
theorem t105969_ok : checkTreeNode 11 72 10 [2,8,9,1,0,5,6,0,4,3] [] [] t105969 = true := by
  decide +kernel
def t105968 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t105968_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,6,0,4,3] [9] [] t105968 = true := by
  decide +kernel
def t105967 : CertTree := (.branch false t145244 [(2,t145245),(4,t145246),(6,t145247)])
theorem t105967_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,9,4,3] [] [] t105967 = true := by
  dsimp only [t105967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145244_ok,t145245_ok,t145246_ok,t145247_ok]
  decide +kernel
def t105966 : CertTree := (.branch false t145240 [(2,t145241),(4,t145242),(7,t145243)])
theorem t105966_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,9,0,4,3] [] [] t105966 = true := by
  dsimp only [t105966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145240_ok,t145241_ok,t145242_ok,t145243_ok]
  decide +kernel
def t105965 : CertTree := (.advance 3 5 t145239)
theorem t105965_ok : checkTreeNode 11 72 10 [2,6,0,1,9,5,0,0,4,3] [] [] t105965 = true := by
  dsimp only [t105965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145239_ok]
  decide +kernel
def t105964 : CertTree := (.advance 2 4 t145238)
theorem t105964_ok : checkTreeNode 11 72 10 [2,6,9,1,0,5,0,0,4,3] [] [] t105964 = true := by
  dsimp only [t105964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145238_ok]
  decide +kernel
def t105963 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t105963_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,0,4,3] [9] [] t105963 = true := by
  decide +kernel
def t105962 : CertTree := (.branch false t145234 [(1,t145235),(2,t145236),(5,t145237)])
theorem t105962_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,9,8,4,3] [] [] t105962 = true := by
  dsimp only [t105962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145234_ok,t145235_ok,t145236_ok,t145237_ok]
  decide +kernel
def t105961 : CertTree := (.conflictDup 3 6 7 10)
theorem t105961_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,0,8,4,3] [] [] t105961 = true := by
  decide +kernel
def t105960 : CertTree := (.conflictDup 2 5 7 10)
theorem t105960_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,0,8,4,3] [] [] t105960 = true := by
  decide +kernel
def t105959 : CertTree := (.branch false t145230 [(2,t145231),(5,t145232),(6,t145233)])
theorem t105959_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,0,8,4,3] [] [] t105959 = true := by
  dsimp only [t105959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145230_ok,t145231_ok,t145232_ok,t145233_ok]
  decide +kernel
def t105958 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t105958_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,0,8,4,3] [9] [] t105958 = true := by
  decide +kernel
def t105957 : CertTree := (.branch false t145226 [(1,t145227),(2,t145228),(5,t145229)])
theorem t105957_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,8,9,4,3] [] [] t105957 = true := by
  dsimp only [t105957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145226_ok,t145227_ok,t145228_ok,t145229_ok]
  decide +kernel
def t105956 : CertTree := (.branch false t145222 [(1,t145223),(2,t145224),(7,t145225)])
theorem t105956_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,8,0,4,3] [] [] t105956 = true := by
  dsimp only [t105956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145222_ok,t145223_ok,t145224_ok,t145225_ok]
  decide +kernel
def t105955 : CertTree := (.advance 2 4 t145221)
theorem t105955_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,8,0,4,3] [] [] t105955 = true := by
  dsimp only [t105955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145221_ok]
  decide +kernel
def t105954 : CertTree := (.branch false t145217 [(2,t145218),(5,t145219),(7,t145220)])
theorem t105954_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,8,0,4,3] [] [] t105954 = true := by
  dsimp only [t105954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145217_ok,t145218_ok,t145219_ok,t145220_ok]
  decide +kernel
def t105953 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t105953_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,8,0,4,3] [9] [] t105953 = true := by
  decide +kernel
def t105952 : CertTree := (.conflictDup 4 6 7 9)
theorem t105952_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,0,9,4,3] [] [] t105952 = true := by
  decide +kernel
def t105951 : CertTree := (.branch false t145213 [(1,t145214),(2,t145215),(7,t145216)])
theorem t105951_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,9,0,4,3] [] [] t105951 = true := by
  dsimp only [t105951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145213_ok,t145214_ok,t145215_ok,t145216_ok]
  decide +kernel
def t105950 : CertTree := (.dual 2 [(1,p 0x131ce70a1082),(1,p 0x39ce)] [])
theorem t105950_ok : checkTreeNode 11 72 10 [2,0,9,1,5,8,0,0,4,3] [] [] t105950 = true := by
  decide +kernel
def t105949 : CertTree := (.branch false t145209 [(2,t145210),(6,t145211),(7,t145212)])
theorem t105949_ok : checkTreeNode 11 72 10 [2,9,0,1,5,8,0,0,4,3] [] [] t105949 = true := by
  dsimp only [t105949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145209_ok,t145210_ok,t145211_ok,t145212_ok]
  decide +kernel
def t105948 : CertTree := (.dual 8 [(1,p 0x2aa9073073945922082),(1,p 0x44739c38a1082)] [])
theorem t105948_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,0,0,4,3] [9] [] t105948 = true := by
  decide +kernel
def t105947 : CertTree := (.branch false t145204 [(1,t145205),(5,t145206),(6,t145207),(7,t145208)])
theorem t105947_ok : checkTreeNode 11 72 10 [2,0,8,1,5,0,0,0,4,3] [] [] t105947 = true := by
  dsimp only [t105947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145204_ok,t145205_ok,t145206_ok,t145207_ok,t145208_ok]
  decide +kernel
def t105946 : CertTree := (.advance 0 2 t145203)
theorem t105946_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,0,9,4,3] [] [] t105946 = true := by
  dsimp only [t105946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145203_ok]
  decide +kernel
def t105945 : CertTree := (.advance 0 2 t145202)
theorem t105945_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,9,0,4,3] [] [] t105945 = true := by
  dsimp only [t105945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145202_ok]
  decide +kernel
def t105944 : CertTree := (.advance 0 2 t145201)
theorem t105944_ok : checkTreeNode 11 72 10 [2,8,0,1,5,9,0,0,4,3] [] [] t105944 = true := by
  dsimp only [t105944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145201_ok]
  decide +kernel
def t105943 : CertTree := (.conflictDup 0 2 2 4)
theorem t105943_ok : checkTreeNode 11 72 10 [2,8,9,1,5,0,0,0,4,3] [] [] t105943 = true := by
  decide +kernel
def t105942 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t105942_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,0,0,4,3] [9] [] t105942 = true := by
  decide +kernel
def t66827 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t66827_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,5,8,4,3] [] [] t66827 = true := by
  decide +kernel
def t66826 : CertTree := (.advance 3 5 t105985)
theorem t66826_ok : checkTreeNode 11 72 9 [2,0,0,1,8,6,5,0,4,3] [] [] t66826 = true := by
  dsimp only [t66826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105985_ok]
  decide +kernel
def t66825 : CertTree := (.advance 2 4 t105984)
theorem t66825_ok : checkTreeNode 11 72 9 [2,0,8,1,0,6,5,0,4,3] [] [] t66825 = true := by
  dsimp only [t66825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105984_ok]
  decide +kernel
def t66824 : CertTree := (.branch false t105980 [(2,t105981),(4,t105982),(7,t105983)])
theorem t66824_ok : checkTreeNode 11 72 9 [2,8,0,1,0,6,5,0,4,3] [] [] t66824 = true := by
  dsimp only [t66824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105980_ok,t105981_ok,t105982_ok,t105983_ok]
  decide +kernel
def t66823 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t66823_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,5,0,4,3] [8] [] t66823 = true := by
  decide +kernel
def t66822 : CertTree := (.branch false t105975 [(2,t105976),(4,t105977),(5,t105978),(7,t105979)])
theorem t66822_ok : checkTreeNode 11 72 9 [2,6,0,1,0,0,5,0,4,3] [] [] t66822 = true := by
  dsimp only [t66822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105975_ok,t105976_ok,t105977_ok,t105978_ok,t105979_ok]
  decide +kernel
def t66821 : CertTree := (.conflictDup 5 7 7 10)
theorem t66821_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,8,6,4,3] [] [] t66821 = true := by
  decide +kernel
def t66820 : CertTree := (.conflictDup 4 6 7 10)
theorem t66820_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,0,6,4,3] [] [] t66820 = true := by
  decide +kernel
def t66819 : CertTree := (.advance 2 4 t105974)
theorem t66819_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,0,6,4,3] [] [] t66819 = true := by
  dsimp only [t66819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105974_ok]
  decide +kernel
def t66818 : CertTree := (.conflictDup 0 2 7 9)
theorem t66818_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,0,6,4,3] [] [] t66818 = true := by
  decide +kernel
def t66817 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t66817_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,0,6,4,3] [8] [] t66817 = true := by
  decide +kernel
def t66816 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t66816_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,6,8,4,3] [] [] t66816 = true := by
  decide +kernel
def t66815 : CertTree := (.advance 3 5 t105973)
theorem t66815_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,6,0,4,3] [] [] t66815 = true := by
  dsimp only [t66815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105973_ok]
  decide +kernel
def t66814 : CertTree := (.advance 2 4 t105972)
theorem t66814_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,6,0,4,3] [] [] t66814 = true := by
  dsimp only [t66814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105972_ok]
  decide +kernel
def t66813 : CertTree := (.branch false t105968 [(2,t105969),(4,t105970),(7,t105971)])
theorem t66813_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,6,0,4,3] [] [] t66813 = true := by
  dsimp only [t66813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105968_ok,t105969_ok,t105970_ok,t105971_ok]
  decide +kernel
def t66812 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t66812_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,6,0,4,3] [8] [] t66812 = true := by
  decide +kernel
def t66811 : CertTree := (.branch false t105963 [(2,t105964),(4,t105965),(6,t105966),(7,t105967)])
theorem t66811_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,0,0,4,3] [] [] t66811 = true := by
  dsimp only [t66811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105963_ok,t105964_ok,t105965_ok,t105966_ok,t105967_ok]
  decide +kernel
def t66810 : CertTree := (.branch false t105958 [(1,t105959),(2,t105960),(5,t105961),(6,t105962)])
theorem t66810_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,8,4,3] [] [] t66810 = true := by
  dsimp only [t66810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105958_ok,t105959_ok,t105960_ok,t105961_ok,t105962_ok]
  decide +kernel
def t66809 : CertTree := (.branch false t105953 [(1,t105954),(2,t105955),(5,t105956),(7,t105957)])
theorem t66809_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,8,0,4,3] [] [] t66809 = true := by
  dsimp only [t66809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105953_ok,t105954_ok,t105955_ok,t105956_ok,t105957_ok]
  decide +kernel
def t66808 : CertTree := (.branch false t105948 [(1,t105949),(2,t105950),(6,t105951),(7,t105952)])
theorem t66808_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,0,0,4,3] [] [] t66808 = true := by
  dsimp only [t66808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105948_ok,t105949_ok,t105950_ok,t105951_ok,t105952_ok]
  decide +kernel
def t66807 : CertTree := (.advance 2 4 t105947)
theorem t66807_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,0,0,4,3] [] [] t66807 = true := by
  dsimp only [t66807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105947_ok]
  decide +kernel
def t66806 : CertTree := (.branch false t105942 [(2,t105943),(5,t105944),(6,t105945),(7,t105946)])
theorem t66806_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,0,0,4,3] [] [] t66806 = true := by
  dsimp only [t66806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105942_ok,t105943_ok,t105944_ok,t105945_ok,t105946_ok]
  decide +kernel
def t66805 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t66805_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,0,4,3] [8] [] t66805 = true := by
  decide +kernel
def t35437 : CertTree := (.branch false t66823 [(1,t66824),(2,t66825),(4,t66826),(7,t66827)])
theorem t35437_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,5,0,4,3] [] [] t35437 = true := by
  dsimp only [t35437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66823_ok,t66824_ok,t66825_ok,t66826_ok,t66827_ok]
  decide +kernel
def t35436 : CertTree := (.advance 0 2 t66822)
theorem t35436_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,5,0,4,3] [] [] t35436 = true := by
  dsimp only [t35436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66822_ok]
  decide +kernel
def t35435 : CertTree := (.branch false t66817 [(1,t66818),(2,t66819),(4,t66820),(6,t66821)])
theorem t35435_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,6,4,3] [] [] t35435 = true := by
  dsimp only [t35435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66817_ok,t66818_ok,t66819_ok,t66820_ok,t66821_ok]
  decide +kernel
def t35434 : CertTree := (.branch false t66812 [(1,t66813),(2,t66814),(4,t66815),(7,t66816)])
theorem t35434_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,6,0,4,3] [] [] t35434 = true := by
  dsimp only [t35434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66812_ok,t66813_ok,t66814_ok,t66815_ok,t66816_ok]
  decide +kernel
def t35433 : CertTree := (.advance 0 2 t66811)
theorem t35433_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,0,4,3] [] [] t35433 = true := by
  dsimp only [t35433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66811_ok]
  decide +kernel
def t35432 : CertTree := (.branch false t66805 [(1,t66806),(2,t66807),(5,t66808),(6,t66809),(7,t66810)])
theorem t35432_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,0,4,3] [] [] t35432 = true := by
  dsimp only [t35432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66805_ok,t66806_ok,t66807_ok,t66808_ok,t66809_ok,t66810_ok]
  decide +kernel
def t15941 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t15941_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,6,4,3] [] [] t15941 = true := by
  decide +kernel
def t15940 : CertTree := (.advance 8 10 t35437)
theorem t15940_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,5,0,4,3] [] [] t15940 = true := by
  dsimp only [t15940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35437_ok]
  decide +kernel
def t15939 : CertTree := (.conflictDup 3 5 8 10)
theorem t15939_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,5,0,4,3] [] [] t15939 = true := by
  decide +kernel
def t15938 : CertTree := (.conflictDup 2 4 8 10)
theorem t15938_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,5,0,4,3] [] [] t15938 = true := by
  decide +kernel
def t15937 : CertTree := (.advance 8 10 t35436)
theorem t15937_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,5,0,4,3] [] [] t15937 = true := by
  dsimp only [t15937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35436_ok]
  decide +kernel
def t15936 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t15936_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,0,4,3] [6] [] t15936 = true := by
  decide +kernel
def t15935 : CertTree := (.advance 8 10 t35435)
theorem t15935_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,6,4,3] [] [] t15935 = true := by
  dsimp only [t15935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35435_ok]
  decide +kernel
def t15934 : CertTree := (.advance 8 10 t35434)
theorem t15934_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,0,4,3] [] [] t15934 = true := by
  dsimp only [t15934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35434_ok]
  decide +kernel
def t15933 : CertTree := (.conflictDup 3 5 8 10)
theorem t15933_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,0,4,3] [] [] t15933 = true := by
  decide +kernel
def t15932 : CertTree := (.conflictDup 2 4 8 10)
theorem t15932_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,0,4,3] [] [] t15932 = true := by
  decide +kernel
def t15931 : CertTree := (.advance 8 10 t35433)
theorem t15931_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,0,4,3] [] [] t15931 = true := by
  dsimp only [t15931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35433_ok]
  decide +kernel
def t15930 : CertTree := (.dual 20 [(1,p 0xaaa51cc4472906962882),(1,p 0xaaa41cc3c62905922082),(1,p 0xa9e39cc34529038e1882)] [])
theorem t15930_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,0,4,3] [6] [] t15930 = true := by
  decide +kernel
def t15929 : CertTree := (.advance 8 10 t35432)
theorem t15929_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,0,0,4,3] [] [] t15929 = true := by
  dsimp only [t15929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35432_ok]
  decide +kernel
def t5482 : CertTree := (.branch false t15936 [(1,t15937),(2,t15938),(4,t15939),(5,t15940),(7,t15941)])
theorem t5482_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,0,4,3] [] [] t5482 = true := by
  dsimp only [t5482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15936_ok,t15937_ok,t15938_ok,t15939_ok,t15940_ok,t15941_ok]
  decide +kernel
def t5481 : CertTree := (.branch false t15930 [(1,t15931),(2,t15932),(4,t15933),(6,t15934),(7,t15935)])
theorem t5481_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,0,4,3] [] [] t5481 = true := by
  dsimp only [t5481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15930_ok,t15931_ok,t15932_ok,t15933_ok,t15934_ok,t15935_ok]
  decide +kernel
def t5480 : CertTree := (.advance 3 5 t15929)
theorem t5480_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,0,4,3] [] [] t5480 = true := by
  dsimp only [t5480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15929_ok]
  decide +kernel
end Pure11L72
