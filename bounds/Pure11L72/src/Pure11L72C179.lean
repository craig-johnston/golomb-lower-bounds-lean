import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229325 : CertTree := (.conflictDup 1 5 5 9)
theorem t229325_ok : checkTreeNode 11 72 17 [1,8,14,6,5,16,4,3,10,2] [] [] t229325 = true := by
  decide +kernel
def t229324 : CertTree := (.dual 8 [(1,p 0x4483143988)] [])
theorem t229324_ok : checkTreeNode 11 72 17 [1,8,14,6,5,0,4,3,10,2] [16] [] t229324 = true := by
  decide +kernel
def t229323 : CertTree := (.conflictDup 2 4 5 8)
theorem t229323_ok : checkTreeNode 11 72 17 [1,8,16,5,6,14,4,3,10,2] [] [] t229323 = true := by
  decide +kernel
def t229322 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229322_ok : checkTreeNode 11 72 17 [1,8,0,5,6,14,4,3,10,2] [16] [] t229322 = true := by
  decide +kernel
def t227315 : CertTree := (.branch false t229324 [(5,t229325)])
theorem t227315_ok : checkTreeNode 11 72 16 [1,8,14,6,5,0,4,3,10,2] [] [] t227315 = true := by
  dsimp only [t227315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229324_ok,t229325_ok]
  decide +kernel
def t227314 : CertTree := (.branch false t229322 [(2,t229323)])
theorem t227314_ok : checkTreeNode 11 72 16 [1,8,0,5,6,14,4,3,10,2] [] [] t227314 = true := by
  dsimp only [t227314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229322_ok,t229323_ok]
  decide +kernel
def t223587 : CertTree := (.conflictDup 4 6 6 10)
theorem t223587_ok : checkTreeNode 11 72 15 [1,8,0,6,5,14,4,3,10,2] [] [] t223587 = true := by
  decide +kernel
def t223586 : CertTree := (.advance 7 10 t227315)
theorem t223586_ok : checkTreeNode 11 72 15 [1,8,14,6,5,0,4,3,10,2] [] [] t223586 = true := by
  dsimp only [t223586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227315_ok]
  decide +kernel
def t223585 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t223585_ok : checkTreeNode 11 72 15 [1,8,0,6,5,0,4,3,10,2] [14] [] t223585 = true := by
  decide +kernel
def t223584 : CertTree := (.advance 7 10 t227314)
theorem t223584_ok : checkTreeNode 11 72 15 [1,8,0,5,6,14,4,3,10,2] [] [] t223584 = true := by
  dsimp only [t223584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227314_ok]
  decide +kernel
def t223583 : CertTree := (.conflictDup 2 4 6 10)
theorem t223583_ok : checkTreeNode 11 72 15 [1,8,14,5,6,0,4,3,10,2] [] [] t223583 = true := by
  decide +kernel
def t223582 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t223582_ok : checkTreeNode 11 72 15 [1,8,0,5,6,0,4,3,10,2] [14] [] t223582 = true := by
  decide +kernel
def t214711 : CertTree := (.branch false t223585 [(2,t223586),(5,t223587)])
theorem t214711_ok : checkTreeNode 11 72 14 [1,8,0,6,5,0,4,3,10,2] [] [] t214711 = true := by
  dsimp only [t214711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223585_ok,t223586_ok,t223587_ok]
  decide +kernel
def t214710 : CertTree := (.branch false t223582 [(2,t223583),(5,t223584)])
theorem t214710_ok : checkTreeNode 11 72 14 [1,8,0,5,6,0,4,3,10,2] [] [] t214710 = true := by
  dsimp only [t214710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223582_ok,t223583_ok,t223584_ok]
  decide +kernel
def t196559 : CertTree := (.conflictDup 2 4 8 10)
theorem t196559_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,4,3,12,2] [] [] t196559 = true := by
  decide +kernel
def t196558 : CertTree := (.conflictDup 2 5 5 8)
theorem t196558_ok : checkTreeNode 11 72 13 [1,9,8,6,5,12,4,3,0,2] [] [] t196558 = true := by
  decide +kernel
def t196557 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196557_ok : checkTreeNode 11 72 13 [1,9,8,6,5,0,4,3,0,2] [12] [] t196557 = true := by
  decide +kernel
def t196556 : CertTree := (.advance 7 9 t214711)
theorem t196556_ok : checkTreeNode 11 72 13 [1,8,0,6,5,0,4,3,10,2] [] [] t196556 = true := by
  dsimp only [t196556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214711_ok]
  decide +kernel
def t196555 : CertTree := (.conflictDup 2 5 6 10)
theorem t196555_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,4,3,12,2] [] [] t196555 = true := by
  decide +kernel
def t196554 : CertTree := (.conflictDup 0 3 5 8)
theorem t196554_ok : checkTreeNode 11 72 13 [1,8,10,6,5,12,4,3,0,2] [] [] t196554 = true := by
  decide +kernel
def t196553 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196553_ok : checkTreeNode 11 72 13 [1,8,10,6,5,0,4,3,0,2] [12] [] t196553 = true := by
  decide +kernel
def t196552 : CertTree := (.conflictDup 1 3 6 9)
theorem t196552_ok : checkTreeNode 11 72 13 [1,8,11,5,0,6,4,3,12,2] [] [] t196552 = true := by
  decide +kernel
def t196551 : CertTree := (.conflictDup 0 4 4 8)
theorem t196551_ok : checkTreeNode 11 72 13 [1,8,11,5,12,6,4,3,0,2] [] [] t196551 = true := by
  decide +kernel
def t196550 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t196550_ok : checkTreeNode 11 72 13 [1,8,11,5,0,6,4,3,0,2] [12] [] t196550 = true := by
  decide +kernel
def t196549 : CertTree := (.conflictDup 1 3 7 10)
theorem t196549_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,4,3,12,2] [] [] t196549 = true := by
  decide +kernel
def t196548 : CertTree := (.conflictDup 2 5 5 8)
theorem t196548_ok : checkTreeNode 11 72 13 [1,9,8,5,6,12,4,3,0,2] [] [] t196548 = true := by
  decide +kernel
def t196547 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196547_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,4,3,0,2] [12] [] t196547 = true := by
  decide +kernel
def t196546 : CertTree := (.advance 7 9 t214710)
theorem t196546_ok : checkTreeNode 11 72 13 [1,8,0,5,6,0,4,3,10,2] [] [] t196546 = true := by
  dsimp only [t196546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214710_ok]
  decide +kernel
def t196545 : CertTree := (.conflictDup 2 4 7 9)
theorem t196545_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,4,3,12,2] [] [] t196545 = true := by
  decide +kernel
def t196544 : CertTree := (.conflictDup 0 3 5 8)
theorem t196544_ok : checkTreeNode 11 72 13 [1,8,10,5,6,12,4,3,0,2] [] [] t196544 = true := by
  decide +kernel
def t196543 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196543_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,4,3,0,2] [12] [] t196543 = true := by
  decide +kernel
def t196542 : CertTree := (.conflictDup 0 3 8 10)
theorem t196542_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,4,3,12,2] [] [] t196542 = true := by
  decide +kernel
def t196541 : CertTree := (.conflictDup 1 4 5 8)
theorem t196541_ok : checkTreeNode 11 72 13 [1,8,5,6,10,12,4,3,0,2] [] [] t196541 = true := by
  decide +kernel
def t196540 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196540_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,4,3,0,2] [12] [] t196540 = true := by
  decide +kernel
def t196539 : CertTree := (.conflictDup 0 3 8 10)
theorem t196539_ok : checkTreeNode 11 72 13 [1,5,8,9,10,11,4,3,12,2] [] [] t196539 = true := by
  decide +kernel
def t196538 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t196538_ok : checkTreeNode 11 72 13 [1,5,8,9,10,11,4,3,0,2] [12] [] t196538 = true := by
  decide +kernel
def t168149 : CertTree := (.branch false t196557 [(5,t196558),(8,t196559)])
theorem t168149_ok : checkTreeNode 11 72 12 [1,9,8,6,5,0,4,3,0,2] [] [] t168149 = true := by
  dsimp only [t168149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196557_ok,t196558_ok,t196559_ok]
  decide +kernel
def t168148 : CertTree := (.advance 8 10 t196556)
theorem t168148_ok : checkTreeNode 11 72 12 [1,8,0,6,5,0,4,3,10,2] [] [] t168148 = true := by
  dsimp only [t168148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196556_ok]
  decide +kernel
def t168147 : CertTree := (.branch false t196553 [(5,t196554),(8,t196555)])
theorem t168147_ok : checkTreeNode 11 72 12 [1,8,10,6,5,0,4,3,0,2] [] [] t168147 = true := by
  dsimp only [t168147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196553_ok,t196554_ok,t196555_ok]
  decide +kernel
def t168146 : CertTree := (.conflictDup 3 5 8 10)
theorem t168146_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,4,3,11,2] [] [] t168146 = true := by
  decide +kernel
def t168145 : CertTree := (.conflictDup 1 3 5 7)
theorem t168145_ok : checkTreeNode 11 72 12 [1,9,6,8,5,11,4,3,0,2] [] [] t168145 = true := by
  decide +kernel
def t168144 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168144_ok : checkTreeNode 11 72 12 [1,9,6,8,5,0,4,3,0,2] [11] [] t168144 = true := by
  decide +kernel
def t168143 : CertTree := (.conflictDup 5 8 8 10)
theorem t168143_ok : checkTreeNode 11 72 12 [1,8,0,5,0,6,4,3,11,2] [] [] t168143 = true := by
  decide +kernel
def t168142 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c2c418820c2),(1,p 0x54a4a0524e2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t168142_ok : checkTreeNode 11 72 12 [1,8,0,5,11,6,4,3,0,2] [] [] t168142 = true := by
  decide +kernel
def t168141 : CertTree := (.branch false t196550 [(4,t196551),(8,t196552)])
theorem t168141_ok : checkTreeNode 11 72 12 [1,8,11,5,0,6,4,3,0,2] [] [] t168141 = true := by
  dsimp only [t168141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196550_ok,t196551_ok,t196552_ok]
  decide +kernel
def t168140 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t168140_ok : checkTreeNode 11 72 12 [1,8,0,5,0,6,4,3,0,2] [11] [] t168140 = true := by
  decide +kernel
def t168139 : CertTree := (.branch false t196547 [(5,t196548),(8,t196549)])
theorem t168139_ok : checkTreeNode 11 72 12 [1,9,8,5,6,0,4,3,0,2] [] [] t168139 = true := by
  dsimp only [t168139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196547_ok,t196548_ok,t196549_ok]
  decide +kernel
def t168138 : CertTree := (.advance 8 10 t196546)
theorem t168138_ok : checkTreeNode 11 72 12 [1,8,0,5,6,0,4,3,10,2] [] [] t168138 = true := by
  dsimp only [t168138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196546_ok]
  decide +kernel
def t168137 : CertTree := (.branch false t196543 [(5,t196544),(8,t196545)])
theorem t168137_ok : checkTreeNode 11 72 12 [1,8,10,5,6,0,4,3,0,2] [] [] t168137 = true := by
  dsimp only [t168137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196543_ok,t196544_ok,t196545_ok]
  decide +kernel
def t168136 : CertTree := (.conflictDup 1 3 8 10)
theorem t168136_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,4,3,11,2] [] [] t168136 = true := by
  decide +kernel
def t168135 : CertTree := (.conflictDup 2 4 5 7)
theorem t168135_ok : checkTreeNode 11 72 12 [1,8,5,10,6,11,4,3,0,2] [] [] t168135 = true := by
  decide +kernel
def t168134 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168134_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,4,3,0,2] [11] [] t168134 = true := by
  decide +kernel
def t168133 : CertTree := (.branch false t196540 [(5,t196541),(8,t196542)])
theorem t168133_ok : checkTreeNode 11 72 12 [1,8,5,6,10,0,4,3,0,2] [] [] t168133 = true := by
  dsimp only [t168133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196540_ok,t196541_ok,t196542_ok]
  decide +kernel
def t168132 : CertTree := (.dual 9999 [(3333,p 0x1c318818c2)] [])
theorem t168132_ok : checkTreeNode 11 72 12 [1,5,0,10,9,8,4,3,11,2] [] [] t168132 = true := by
  decide +kernel
def t168131 : CertTree := (.conflictDup 2 4 4 7)
theorem t168131_ok : checkTreeNode 11 72 12 [1,5,11,10,9,8,4,3,0,2] [] [] t168131 = true := by
  decide +kernel
def t168130 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168130_ok : checkTreeNode 11 72 12 [1,5,0,10,9,8,4,3,0,2] [11] [] t168130 = true := by
  decide +kernel
def t168129 : CertTree := (.conflictDup 4 6 6 9)
theorem t168129_ok : checkTreeNode 11 72 12 [1,5,0,9,10,8,4,3,11,2] [] [] t168129 = true := by
  decide +kernel
def t168128 : CertTree := (.conflictDup 1 4 4 8)
theorem t168128_ok : checkTreeNode 11 72 12 [1,5,11,9,10,8,4,3,0,2] [] [] t168128 = true := by
  decide +kernel
def t168127 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168127_ok : checkTreeNode 11 72 12 [1,5,0,9,10,8,4,3,0,2] [11] [] t168127 = true := by
  decide +kernel
def t168126 : CertTree := (.conflictDup 5 7 8 10)
theorem t168126_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,4,3,11,2] [] [] t168126 = true := by
  decide +kernel
def t168125 : CertTree := (.conflictDup 1 3 5 8)
theorem t168125_ok : checkTreeNode 11 72 12 [1,5,11,10,8,9,4,3,0,2] [] [] t168125 = true := by
  decide +kernel
def t168124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168124_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,4,3,0,2] [11] [] t168124 = true := by
  decide +kernel
def t168123 : CertTree := (.conflictDup 0 3 7 10)
theorem t168123_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,4,3,11,2] [] [] t168123 = true := by
  decide +kernel
def t168122 : CertTree := (.conflictDup 1 3 5 7)
theorem t168122_ok : checkTreeNode 11 72 12 [1,5,10,9,8,11,4,3,0,2] [] [] t168122 = true := by
  decide +kernel
def t168121 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168121_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,4,3,0,2] [11] [] t168121 = true := by
  decide +kernel
def t168120 : CertTree := (.conflictDup 1 3 7 9)
theorem t168120_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,4,3,11,2] [] [] t168120 = true := by
  decide +kernel
def t168119 : CertTree := (.conflictDup 3 5 5 8)
theorem t168119_ok : checkTreeNode 11 72 12 [1,5,9,10,8,11,4,3,0,2] [] [] t168119 = true := by
  decide +kernel
def t168118 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168118_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,4,3,0,2] [11] [] t168118 = true := by
  decide +kernel
def t168117 : CertTree := (.conflictDup 5 7 8 10)
theorem t168117_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,4,3,11,2] [] [] t168117 = true := by
  decide +kernel
def t168116 : CertTree := (.conflictDup 1 3 5 8)
theorem t168116_ok : checkTreeNode 11 72 12 [1,5,11,8,10,9,4,3,0,2] [] [] t168116 = true := by
  decide +kernel
def t168115 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t168115_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,4,3,0,2] [11] [] t168115 = true := by
  decide +kernel
def t168114 : CertTree := (.conflictDup 0 3 7 10)
theorem t168114_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,4,3,11,2] [] [] t168114 = true := by
  decide +kernel
def t168113 : CertTree := (.conflictDup 2 4 5 8)
theorem t168113_ok : checkTreeNode 11 72 12 [1,5,10,8,9,11,4,3,0,2] [] [] t168113 = true := by
  decide +kernel
def t168112 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168112_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,4,3,0,2] [11] [] t168112 = true := by
  decide +kernel
def t168111 : CertTree := (.conflictDup 1 3 7 9)
theorem t168111_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,4,3,11,2] [] [] t168111 = true := by
  decide +kernel
def t168110 : CertTree := (.conflictDup 3 5 5 8)
theorem t168110_ok : checkTreeNode 11 72 12 [1,5,9,8,10,11,4,3,0,2] [] [] t168110 = true := by
  decide +kernel
def t168109 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168109_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,4,3,0,2] [11] [] t168109 = true := by
  decide +kernel
def t168108 : CertTree := (.conflictDup 1 3 8 10)
theorem t168108_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,4,3,11,2] [] [] t168108 = true := by
  decide +kernel
def t168107 : CertTree := (.conflictDup 2 4 5 8)
theorem t168107_ok : checkTreeNode 11 72 12 [1,5,8,10,9,11,4,3,0,2] [] [] t168107 = true := by
  decide +kernel
def t168106 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168106_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,4,3,0,2] [11] [] t168106 = true := by
  decide +kernel
def t168105 : CertTree := (.conflictDup 1 3 8 10)
theorem t168105_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,4,3,11,2] [] [] t168105 = true := by
  decide +kernel
def t168104 : CertTree := (.branch false t196538 [(8,t196539)])
theorem t168104_ok : checkTreeNode 11 72 12 [1,5,8,9,10,11,4,3,0,2] [] [] t168104 = true := by
  dsimp only [t168104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196538_ok,t196539_ok]
  decide +kernel
def t168103 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t168103_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,4,3,0,2] [11] [] t168103 = true := by
  decide +kernel
def t131630 : CertTree := (.advance 3 5 t168149)
theorem t131630_ok : checkTreeNode 11 72 11 [1,9,8,6,5,0,4,3,0,2] [] [] t131630 = true := by
  dsimp only [t131630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168149_ok]
  decide +kernel
def t131629 : CertTree := (.advance 3 5 t168148)
theorem t131629_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,4,3,10,2] [] [] t131629 = true := by
  dsimp only [t131629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168148_ok]
  decide +kernel
def t131628 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t131628_ok : checkTreeNode 11 72 11 [1,8,0,6,5,10,4,3,0,2] [] [] t131628 = true := by
  decide +kernel
def t131627 : CertTree := (.advance 3 5 t168147)
theorem t131627_ok : checkTreeNode 11 72 11 [1,8,10,6,5,0,4,3,0,2] [] [] t131627 = true := by
  dsimp only [t131627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168147_ok]
  decide +kernel
def t131626 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t131626_ok : checkTreeNode 11 72 11 [1,8,0,6,5,0,4,3,0,2] [10] [] t131626 = true := by
  decide +kernel
def t131625 : CertTree := (.branch false t168144 [(5,t168145),(8,t168146)])
theorem t131625_ok : checkTreeNode 11 72 11 [1,9,6,8,5,0,4,3,0,2] [] [] t131625 = true := by
  dsimp only [t131625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168144_ok,t168145_ok,t168146_ok]
  decide +kernel
def t131624 : CertTree := (.conflictDup 0 3 7 10)
theorem t131624_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,4,3,10,2] [] [] t131624 = true := by
  decide +kernel
def t131623 : CertTree := (.conflictDup 1 3 5 7)
theorem t131623_ok : checkTreeNode 11 72 11 [1,8,6,0,5,10,4,3,0,2] [] [] t131623 = true := by
  decide +kernel
def t131622 : CertTree := (.conflictDup 0 3 3 5)
theorem t131622_ok : checkTreeNode 11 72 11 [1,8,6,10,5,0,4,3,0,2] [] [] t131622 = true := by
  decide +kernel
def t131621 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131621_ok : checkTreeNode 11 72 11 [1,8,6,0,5,0,4,3,0,2] [10] [] t131621 = true := by
  decide +kernel
def t131620 : CertTree := (.branch false t168140 [(2,t168141),(4,t168142),(8,t168143)])
theorem t131620_ok : checkTreeNode 11 72 11 [1,8,0,5,0,6,4,3,0,2] [] [] t131620 = true := by
  dsimp only [t131620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168140_ok,t168141_ok,t168142_ok,t168143_ok]
  decide +kernel
def t131619 : CertTree := (.advance 3 5 t168139)
theorem t131619_ok : checkTreeNode 11 72 11 [1,9,8,5,6,0,4,3,0,2] [] [] t131619 = true := by
  dsimp only [t131619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168139_ok]
  decide +kernel
def t131618 : CertTree := (.advance 3 5 t168138)
theorem t131618_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,4,3,10,2] [] [] t131618 = true := by
  dsimp only [t131618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168138_ok]
  decide +kernel
def t131617 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t131617_ok : checkTreeNode 11 72 11 [1,8,0,5,6,10,4,3,0,2] [] [] t131617 = true := by
  decide +kernel
def t131616 : CertTree := (.advance 3 5 t168137)
theorem t131616_ok : checkTreeNode 11 72 11 [1,8,10,5,6,0,4,3,0,2] [] [] t131616 = true := by
  dsimp only [t131616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168137_ok]
  decide +kernel
def t131615 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t131615_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,4,3,0,2] [10] [] t131615 = true := by
  decide +kernel
def t131614 : CertTree := (.conflictDup 0 3 7 10)
theorem t131614_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,4,3,10,2] [] [] t131614 = true := by
  decide +kernel
def t131613 : CertTree := (.conflictDup 1 3 5 7)
theorem t131613_ok : checkTreeNode 11 72 11 [1,8,6,5,0,10,4,3,0,2] [] [] t131613 = true := by
  decide +kernel
def t131612 : CertTree := (.conflictDup 0 3 3 5)
theorem t131612_ok : checkTreeNode 11 72 11 [1,8,6,5,10,0,4,3,0,2] [] [] t131612 = true := by
  decide +kernel
def t131611 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131611_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,4,3,0,2] [10] [] t131611 = true := by
  decide +kernel
def t131610 : CertTree := (.conflictDup 1 3 7 9)
theorem t131610_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,4,3,10,2] [] [] t131610 = true := by
  decide +kernel
def t131609 : CertTree := (.conflictDup 0 3 5 7)
theorem t131609_ok : checkTreeNode 11 72 11 [1,8,5,0,6,10,4,3,0,2] [] [] t131609 = true := by
  decide +kernel
def t131608 : CertTree := (.branch false t168134 [(5,t168135),(8,t168136)])
theorem t131608_ok : checkTreeNode 11 72 11 [1,8,5,10,6,0,4,3,0,2] [] [] t131608 = true := by
  dsimp only [t131608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168134_ok,t168135_ok,t168136_ok]
  decide +kernel
def t131607 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131607_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,4,3,0,2] [10] [] t131607 = true := by
  decide +kernel
def t131606 : CertTree := (.conflictDup 1 3 7 9)
theorem t131606_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,4,3,10,2] [] [] t131606 = true := by
  decide +kernel
def t131605 : CertTree := (.conflictDup 0 3 5 7)
theorem t131605_ok : checkTreeNode 11 72 11 [1,8,5,6,0,10,4,3,0,2] [] [] t131605 = true := by
  decide +kernel
def t131604 : CertTree := (.advance 2 4 t168133)
theorem t131604_ok : checkTreeNode 11 72 11 [1,8,5,6,10,0,4,3,0,2] [] [] t131604 = true := by
  dsimp only [t131604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168133_ok]
  decide +kernel
def t131603 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131603_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,4,3,0,2] [10] [] t131603 = true := by
  decide +kernel
def t131602 : CertTree := (.conflictDup 5 7 8 10)
theorem t131602_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,4,3,10,2] [] [] t131602 = true := by
  decide +kernel
def t131601 : CertTree := (.branch false t168130 [(2,t168131),(8,t168132)])
theorem t131601_ok : checkTreeNode 11 72 11 [1,5,0,10,9,8,4,3,0,2] [] [] t131601 = true := by
  dsimp only [t131601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168130_ok,t168131_ok,t168132_ok]
  decide +kernel
def t131600 : CertTree := (.conflictDup 1 3 5 8)
theorem t131600_ok : checkTreeNode 11 72 11 [1,5,10,0,9,8,4,3,0,2] [] [] t131600 = true := by
  decide +kernel
def t131599 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131599_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,4,3,0,2] [10] [] t131599 = true := by
  decide +kernel
def t131598 : CertTree := (.conflictDup 5 7 8 10)
theorem t131598_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,4,3,10,2] [] [] t131598 = true := by
  decide +kernel
def t131597 : CertTree := (.branch false t168127 [(2,t168128),(8,t168129)])
theorem t131597_ok : checkTreeNode 11 72 11 [1,5,0,9,10,8,4,3,0,2] [] [] t131597 = true := by
  dsimp only [t131597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168127_ok,t168128_ok,t168129_ok]
  decide +kernel
def t131596 : CertTree := (.conflictDup 1 3 5 8)
theorem t131596_ok : checkTreeNode 11 72 11 [1,5,10,9,0,8,4,3,0,2] [] [] t131596 = true := by
  decide +kernel
def t131595 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131595_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,4,3,0,2] [10] [] t131595 = true := by
  decide +kernel
def t131594 : CertTree := (.conflictDup 5 7 7 10)
theorem t131594_ok : checkTreeNode 11 72 11 [1,5,0,0,8,10,4,3,9,2] [] [] t131594 = true := by
  decide +kernel
def t131593 : CertTree := (.conflictDup 3 5 6 10)
theorem t131593_ok : checkTreeNode 11 72 11 [1,5,0,10,8,0,4,3,9,2] [] [] t131593 = true := by
  decide +kernel
def t131592 : CertTree := (.conflictDup 0 3 6 9)
theorem t131592_ok : checkTreeNode 11 72 11 [1,5,10,0,8,0,4,3,9,2] [] [] t131592 = true := by
  decide +kernel
def t131591 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t131591_ok : checkTreeNode 11 72 11 [1,5,0,0,8,0,4,3,9,2] [10] [] t131591 = true := by
  decide +kernel
def t131590 : CertTree := (.conflictDup 5 7 7 9)
theorem t131590_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,4,3,10,2] [] [] t131590 = true := by
  decide +kernel
def t131589 : CertTree := (.branch false t168124 [(2,t168125),(8,t168126)])
theorem t131589_ok : checkTreeNode 11 72 11 [1,5,0,10,8,9,4,3,0,2] [] [] t131589 = true := by
  dsimp only [t131589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168124_ok,t168125_ok,t168126_ok]
  decide +kernel
def t131588 : CertTree := (.conflictDup 0 3 5 8)
theorem t131588_ok : checkTreeNode 11 72 11 [1,5,10,0,8,9,4,3,0,2] [] [] t131588 = true := by
  decide +kernel
def t131587 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131587_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,4,3,0,2] [10] [] t131587 = true := by
  decide +kernel
def t131586 : CertTree := (.conflictDup 3 5 6 9)
theorem t131586_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,4,3,10,2] [] [] t131586 = true := by
  decide +kernel
def t131585 : CertTree := (.conflictDup 3 5 5 8)
theorem t131585_ok : checkTreeNode 11 72 11 [1,5,0,9,8,10,4,3,0,2] [] [] t131585 = true := by
  decide +kernel
def t131584 : CertTree := (.branch false t168121 [(5,t168122),(8,t168123)])
theorem t131584_ok : checkTreeNode 11 72 11 [1,5,10,9,8,0,4,3,0,2] [] [] t131584 = true := by
  dsimp only [t131584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168121_ok,t168122_ok,t168123_ok]
  decide +kernel
def t131583 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131583_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,4,3,0,2] [10] [] t131583 = true := by
  decide +kernel
def t131582 : CertTree := (.conflictDup 0 3 7 10)
theorem t131582_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,4,3,10,2] [] [] t131582 = true := by
  decide +kernel
def t131581 : CertTree := (.conflictDup 1 3 5 7)
theorem t131581_ok : checkTreeNode 11 72 11 [1,5,9,0,8,10,4,3,0,2] [] [] t131581 = true := by
  decide +kernel
def t131580 : CertTree := (.branch false t168118 [(5,t168119),(8,t168120)])
theorem t131580_ok : checkTreeNode 11 72 11 [1,5,9,10,8,0,4,3,0,2] [] [] t131580 = true := by
  dsimp only [t131580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168118_ok,t168119_ok,t168120_ok]
  decide +kernel
def t131579 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131579_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,4,3,0,2] [10] [] t131579 = true := by
  decide +kernel
def t131578 : CertTree := (.conflictDup 5 7 7 10)
theorem t131578_ok : checkTreeNode 11 72 11 [1,5,0,8,0,10,4,3,9,2] [] [] t131578 = true := by
  decide +kernel
def t131577 : CertTree := (.conflictDup 3 5 6 10)
theorem t131577_ok : checkTreeNode 11 72 11 [1,5,0,8,10,0,4,3,9,2] [] [] t131577 = true := by
  decide +kernel
def t131576 : CertTree := (.conflictDup 2 4 6 10)
theorem t131576_ok : checkTreeNode 11 72 11 [1,5,10,8,0,0,4,3,9,2] [] [] t131576 = true := by
  decide +kernel
def t131575 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t131575_ok : checkTreeNode 11 72 11 [1,5,0,8,0,0,4,3,9,2] [10] [] t131575 = true := by
  decide +kernel
def t131574 : CertTree := (.conflictDup 5 7 7 9)
theorem t131574_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,4,3,10,2] [] [] t131574 = true := by
  decide +kernel
def t131573 : CertTree := (.branch false t168115 [(2,t168116),(8,t168117)])
theorem t131573_ok : checkTreeNode 11 72 11 [1,5,0,8,10,9,4,3,0,2] [] [] t131573 = true := by
  dsimp only [t131573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168115_ok,t168116_ok,t168117_ok]
  decide +kernel
def t131572 : CertTree := (.conflictDup 0 3 5 8)
theorem t131572_ok : checkTreeNode 11 72 11 [1,5,10,8,0,9,4,3,0,2] [] [] t131572 = true := by
  decide +kernel
def t131571 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131571_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,4,3,0,2] [10] [] t131571 = true := by
  decide +kernel
def t131570 : CertTree := (.conflictDup 3 5 6 9)
theorem t131570_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,4,3,10,2] [] [] t131570 = true := by
  decide +kernel
def t131569 : CertTree := (.conflictDup 3 5 5 8)
theorem t131569_ok : checkTreeNode 11 72 11 [1,5,0,8,9,10,4,3,0,2] [] [] t131569 = true := by
  decide +kernel
def t131568 : CertTree := (.branch false t168112 [(5,t168113),(8,t168114)])
theorem t131568_ok : checkTreeNode 11 72 11 [1,5,10,8,9,0,4,3,0,2] [] [] t131568 = true := by
  dsimp only [t131568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168112_ok,t168113_ok,t168114_ok]
  decide +kernel
def t131567 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131567_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,4,3,0,2] [10] [] t131567 = true := by
  decide +kernel
def t131566 : CertTree := (.conflictDup 0 3 7 10)
theorem t131566_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,4,3,10,2] [] [] t131566 = true := by
  decide +kernel
def t131565 : CertTree := (.conflictDup 2 4 5 8)
theorem t131565_ok : checkTreeNode 11 72 11 [1,5,9,8,0,10,4,3,0,2] [] [] t131565 = true := by
  decide +kernel
def t131564 : CertTree := (.branch false t168109 [(5,t168110),(8,t168111)])
theorem t131564_ok : checkTreeNode 11 72 11 [1,5,9,8,10,0,4,3,0,2] [] [] t131564 = true := by
  dsimp only [t131564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168109_ok,t168110_ok,t168111_ok]
  decide +kernel
def t131563 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131563_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,4,3,0,2] [10] [] t131563 = true := by
  decide +kernel
def t131562 : CertTree := (.conflictDup 1 3 7 9)
theorem t131562_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,4,3,10,2] [] [] t131562 = true := by
  decide +kernel
def t131561 : CertTree := (.conflictDup 0 3 5 7)
theorem t131561_ok : checkTreeNode 11 72 11 [1,5,8,0,9,10,4,3,0,2] [] [] t131561 = true := by
  decide +kernel
def t131560 : CertTree := (.branch false t168106 [(5,t168107),(8,t168108)])
theorem t131560_ok : checkTreeNode 11 72 11 [1,5,8,10,9,0,4,3,0,2] [] [] t131560 = true := by
  dsimp only [t131560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168106_ok,t168107_ok,t168108_ok]
  decide +kernel
def t131559 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131559_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,4,3,0,2] [10] [] t131559 = true := by
  decide +kernel
def t131558 : CertTree := (.conflictDup 1 3 7 9)
theorem t131558_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,4,3,10,2] [] [] t131558 = true := by
  decide +kernel
def t131557 : CertTree := (.conflictDup 2 4 5 8)
theorem t131557_ok : checkTreeNode 11 72 11 [1,5,8,9,0,10,4,3,0,2] [] [] t131557 = true := by
  decide +kernel
def t131556 : CertTree := (.branch false t168103 [(5,t168104),(8,t168105)])
theorem t131556_ok : checkTreeNode 11 72 11 [1,5,8,9,10,0,4,3,0,2] [] [] t131556 = true := by
  dsimp only [t131556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168103_ok,t168104_ok,t168105_ok]
  decide +kernel
def t131555 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131555_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,4,3,0,2] [10] [] t131555 = true := by
  decide +kernel
def t92021 : CertTree := (.conflictDup 3 5 8 10)
theorem t92021_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,4,3,9,2] [] [] t92021 = true := by
  decide +kernel
def t92020 : CertTree := (.conflictDup 2 4 4 6)
theorem t92020_ok : checkTreeNode 11 72 10 [1,0,8,6,5,9,4,3,0,2] [] [] t92020 = true := by
  decide +kernel
def t92019 : CertTree := (.advance 0 2 t131630)
theorem t92019_ok : checkTreeNode 11 72 10 [1,9,8,6,5,0,4,3,0,2] [] [] t92019 = true := by
  dsimp only [t92019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131630_ok]
  decide +kernel
def t92018 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t92018_ok : checkTreeNode 11 72 10 [1,0,8,6,5,0,4,3,0,2] [9] [] t92018 = true := by
  decide +kernel
def t92017 : CertTree := (.branch false t131626 [(2,t131627),(5,t131628),(8,t131629)])
theorem t92017_ok : checkTreeNode 11 72 10 [1,8,0,6,5,0,4,3,0,2] [] [] t92017 = true := by
  dsimp only [t92017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131626_ok,t131627_ok,t131628_ok,t131629_ok]
  decide +kernel
def t92016 : CertTree := (.conflictDup 5 7 7 9)
theorem t92016_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,4,3,9,2] [] [] t92016 = true := by
  decide +kernel
def t92015 : CertTree := (.conflictDup 2 4 5 8)
theorem t92015_ok : checkTreeNode 11 72 10 [1,0,6,9,5,8,4,3,0,2] [] [] t92015 = true := by
  decide +kernel
def t92014 : CertTree := (.conflictDup 1 3 5 8)
theorem t92014_ok : checkTreeNode 11 72 10 [1,9,6,0,5,8,4,3,0,2] [] [] t92014 = true := by
  decide +kernel
def t92013 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t92013_ok : checkTreeNode 11 72 10 [1,0,6,0,5,8,4,3,0,2] [9] [] t92013 = true := by
  decide +kernel
def t92012 : CertTree := (.conflictDup 2 4 7 10)
theorem t92012_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,4,3,9,2] [] [] t92012 = true := by
  decide +kernel
def t92011 : CertTree := (.conflictDup 3 5 5 7)
theorem t92011_ok : checkTreeNode 11 72 10 [1,0,6,8,5,9,4,3,0,2] [] [] t92011 = true := by
  decide +kernel
def t92010 : CertTree := (.advance 0 2 t131625)
theorem t92010_ok : checkTreeNode 11 72 10 [1,9,6,8,5,0,4,3,0,2] [] [] t92010 = true := by
  dsimp only [t92010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131625_ok]
  decide +kernel
def t92009 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t92009_ok : checkTreeNode 11 72 10 [1,0,6,8,5,0,4,3,0,2] [9] [] t92009 = true := by
  decide +kernel
def t92008 : CertTree := (.branch false t131621 [(3,t131622),(5,t131623),(8,t131624)])
theorem t92008_ok : checkTreeNode 11 72 10 [1,8,6,0,5,0,4,3,0,2] [] [] t92008 = true := by
  dsimp only [t92008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131621_ok,t131622_ok,t131623_ok,t131624_ok]
  decide +kernel
def t92007 : CertTree := (.advance 5 7 t131620)
theorem t92007_ok : checkTreeNode 11 72 10 [1,8,0,5,0,6,4,3,0,2] [] [] t92007 = true := by
  dsimp only [t92007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131620_ok]
  decide +kernel
def t92006 : CertTree := (.conflictDup 3 5 8 10)
theorem t92006_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,4,3,9,2] [] [] t92006 = true := by
  decide +kernel
def t92005 : CertTree := (.conflictDup 2 4 5 7)
theorem t92005_ok : checkTreeNode 11 72 10 [1,0,8,5,6,9,4,3,0,2] [] [] t92005 = true := by
  decide +kernel
def t92004 : CertTree := (.advance 0 2 t131619)
theorem t92004_ok : checkTreeNode 11 72 10 [1,9,8,5,6,0,4,3,0,2] [] [] t92004 = true := by
  dsimp only [t92004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131619_ok]
  decide +kernel
def t92003 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t92003_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,4,3,0,2] [9] [] t92003 = true := by
  decide +kernel
def t92002 : CertTree := (.branch false t131615 [(2,t131616),(5,t131617),(8,t131618)])
theorem t92002_ok : checkTreeNode 11 72 10 [1,8,0,5,6,0,4,3,0,2] [] [] t92002 = true := by
  dsimp only [t92002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131615_ok,t131616_ok,t131617_ok,t131618_ok]
  decide +kernel
def t92001 : CertTree := (.conflictDup 2 4 8 10)
theorem t92001_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,4,3,9,2] [] [] t92001 = true := by
  decide +kernel
def t92000 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t92000_ok : checkTreeNode 11 72 10 [1,0,6,5,9,8,4,3,0,2] [] [] t92000 = true := by
  decide +kernel
def t91999 : CertTree := (.conflictDup 1 3 5 8)
theorem t91999_ok : checkTreeNode 11 72 10 [1,9,6,5,0,8,4,3,0,2] [] [] t91999 = true := by
  decide +kernel
def t91998 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t91998_ok : checkTreeNode 11 72 10 [1,0,6,5,0,8,4,3,0,2] [9] [] t91998 = true := by
  decide +kernel
def t91997 : CertTree := (.conflictDup 2 4 8 10)
theorem t91997_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,4,3,9,2] [] [] t91997 = true := by
  decide +kernel
def t91996 : CertTree := (.conflictDup 3 5 5 7)
theorem t91996_ok : checkTreeNode 11 72 10 [1,0,6,5,8,9,4,3,0,2] [] [] t91996 = true := by
  decide +kernel
def t91995 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e4483143188),(556,p 0x2a5250292722318a)] [])
theorem t91995_ok : checkTreeNode 11 72 10 [1,9,6,5,8,0,4,3,0,2] [] [] t91995 = true := by
  decide +kernel
def t91994 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91994_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,4,3,0,2] [9] [] t91994 = true := by
  decide +kernel
def t91993 : CertTree := (.branch false t131611 [(4,t131612),(5,t131613),(8,t131614)])
theorem t91993_ok : checkTreeNode 11 72 10 [1,8,6,5,0,0,4,3,0,2] [] [] t91993 = true := by
  dsimp only [t91993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131611_ok,t131612_ok,t131613_ok,t131614_ok]
  decide +kernel
def t91992 : CertTree := (.conflictDup 4 6 7 10)
theorem t91992_ok : checkTreeNode 11 72 10 [1,0,5,0,8,6,4,3,9,2] [] [] t91992 = true := by
  decide +kernel
def t91991 : CertTree := (.conflictDup 2 4 4 6)
theorem t91991_ok : checkTreeNode 11 72 10 [1,0,5,9,8,6,4,3,0,2] [] [] t91991 = true := by
  decide +kernel
def t91990 : CertTree := (.conflictDup 0 2 5 7)
theorem t91990_ok : checkTreeNode 11 72 10 [1,9,5,0,8,6,4,3,0,2] [] [] t91990 = true := by
  decide +kernel
def t91989 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91989_ok : checkTreeNode 11 72 10 [1,0,5,0,8,6,4,3,0,2] [9] [] t91989 = true := by
  decide +kernel
def t91988 : CertTree := (.conflictDup 4 6 7 10)
theorem t91988_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,4,3,9,2] [] [] t91988 = true := by
  decide +kernel
def t91987 : CertTree := (.conflictDup 3 5 5 8)
theorem t91987_ok : checkTreeNode 11 72 10 [1,0,5,9,6,8,4,3,0,2] [] [] t91987 = true := by
  decide +kernel
def t91986 : CertTree := (.conflictDup 0 3 5 8)
theorem t91986_ok : checkTreeNode 11 72 10 [1,9,5,0,6,8,4,3,0,2] [] [] t91986 = true := by
  decide +kernel
def t91985 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91985_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,4,3,0,2] [9] [] t91985 = true := by
  decide +kernel
def t91984 : CertTree := (.conflictDup 3 5 7 10)
theorem t91984_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,4,3,9,2] [] [] t91984 = true := by
  decide +kernel
def t91983 : CertTree := (.conflictDup 2 4 5 7)
theorem t91983_ok : checkTreeNode 11 72 10 [1,0,5,8,6,9,4,3,0,2] [] [] t91983 = true := by
  decide +kernel
def t91982 : CertTree := (.conflictDup 1 3 3 5)
theorem t91982_ok : checkTreeNode 11 72 10 [1,9,5,8,6,0,4,3,0,2] [] [] t91982 = true := by
  decide +kernel
def t91981 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91981_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,4,3,0,2] [9] [] t91981 = true := by
  decide +kernel
def t91980 : CertTree := (.branch false t131607 [(3,t131608),(5,t131609),(8,t131610)])
theorem t91980_ok : checkTreeNode 11 72 10 [1,8,5,0,6,0,4,3,0,2] [] [] t91980 = true := by
  dsimp only [t91980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131607_ok,t131608_ok,t131609_ok,t131610_ok]
  decide +kernel
def t91979 : CertTree := (.conflictDup 2 4 8 10)
theorem t91979_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,4,3,9,2] [] [] t91979 = true := by
  decide +kernel
def t91978 : CertTree := (.conflictDup 3 5 5 8)
theorem t91978_ok : checkTreeNode 11 72 10 [1,0,5,6,9,8,4,3,0,2] [] [] t91978 = true := by
  decide +kernel
def t91977 : CertTree := (.conflictDup 0 3 5 8)
theorem t91977_ok : checkTreeNode 11 72 10 [1,9,5,6,0,8,4,3,0,2] [] [] t91977 = true := by
  decide +kernel
def t91976 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t91976_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,4,3,0,2] [9] [] t91976 = true := by
  decide +kernel
def t91975 : CertTree := (.conflictDup 2 4 8 10)
theorem t91975_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,4,3,9,2] [] [] t91975 = true := by
  decide +kernel
def t91974 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91974_ok : checkTreeNode 11 72 10 [1,0,5,6,8,9,4,3,0,2] [] [] t91974 = true := by
  decide +kernel
def t91973 : CertTree := (.conflictDup 1 3 3 5)
theorem t91973_ok : checkTreeNode 11 72 10 [1,9,5,6,8,0,4,3,0,2] [] [] t91973 = true := by
  decide +kernel
def t91972 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91972_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,4,3,0,2] [9] [] t91972 = true := by
  decide +kernel
def t91971 : CertTree := (.branch false t131603 [(4,t131604),(5,t131605),(8,t131606)])
theorem t91971_ok : checkTreeNode 11 72 10 [1,8,5,6,0,0,4,3,0,2] [] [] t91971 = true := by
  dsimp only [t91971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131603_ok,t131604_ok,t131605_ok,t131606_ok]
  decide +kernel
def t91970 : CertTree := (.conflictDup 5 7 7 9)
theorem t91970_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,4,3,9,2] [] [] t91970 = true := by
  decide +kernel
def t91969 : CertTree := (.branch false t131599 [(2,t131600),(3,t131601),(8,t131602)])
theorem t91969_ok : checkTreeNode 11 72 10 [1,5,0,0,9,8,4,3,0,2] [] [] t91969 = true := by
  dsimp only [t91969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131599_ok,t131600_ok,t131601_ok,t131602_ok]
  decide +kernel
def t91968 : CertTree := (.branch false t131595 [(2,t131596),(4,t131597),(8,t131598)])
theorem t91968_ok : checkTreeNode 11 72 10 [1,5,0,9,0,8,4,3,0,2] [] [] t91968 = true := by
  dsimp only [t91968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131595_ok,t131596_ok,t131597_ok,t131598_ok]
  decide +kernel
def t91967 : CertTree := (.conflictDup 0 3 5 8)
theorem t91967_ok : checkTreeNode 11 72 10 [1,5,9,0,0,8,4,3,0,2] [] [] t91967 = true := by
  decide +kernel
def t91966 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t91966_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,4,3,0,2] [9] [] t91966 = true := by
  decide +kernel
def t91965 : CertTree := (.branch false t131591 [(2,t131592),(3,t131593),(5,t131594)])
theorem t91965_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,4,3,9,2] [] [] t91965 = true := by
  dsimp only [t91965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131591_ok,t131592_ok,t131593_ok,t131594_ok]
  decide +kernel
def t91964 : CertTree := (.branch false t131587 [(2,t131588),(3,t131589),(8,t131590)])
theorem t91964_ok : checkTreeNode 11 72 10 [1,5,0,0,8,9,4,3,0,2] [] [] t91964 = true := by
  dsimp only [t91964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131587_ok,t131588_ok,t131589_ok,t131590_ok]
  decide +kernel
def t91963 : CertTree := (.branch false t131583 [(2,t131584),(5,t131585),(8,t131586)])
theorem t91963_ok : checkTreeNode 11 72 10 [1,5,0,9,8,0,4,3,0,2] [] [] t91963 = true := by
  dsimp only [t91963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131583_ok,t131584_ok,t131585_ok,t131586_ok]
  decide +kernel
def t91962 : CertTree := (.branch false t131579 [(3,t131580),(5,t131581),(8,t131582)])
theorem t91962_ok : checkTreeNode 11 72 10 [1,5,9,0,8,0,4,3,0,2] [] [] t91962 = true := by
  dsimp only [t91962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131579_ok,t131580_ok,t131581_ok,t131582_ok]
  decide +kernel
def t91961 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t91961_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,4,3,0,2] [9] [] t91961 = true := by
  decide +kernel
def t91960 : CertTree := (.branch false t131575 [(2,t131576),(4,t131577),(5,t131578)])
theorem t91960_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,4,3,9,2] [] [] t91960 = true := by
  dsimp only [t91960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131575_ok,t131576_ok,t131577_ok,t131578_ok]
  decide +kernel
def t91959 : CertTree := (.branch false t131571 [(2,t131572),(4,t131573),(8,t131574)])
theorem t91959_ok : checkTreeNode 11 72 10 [1,5,0,8,0,9,4,3,0,2] [] [] t91959 = true := by
  dsimp only [t91959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131571_ok,t131572_ok,t131573_ok,t131574_ok]
  decide +kernel
def t91958 : CertTree := (.branch false t131567 [(2,t131568),(5,t131569),(8,t131570)])
theorem t91958_ok : checkTreeNode 11 72 10 [1,5,0,8,9,0,4,3,0,2] [] [] t91958 = true := by
  dsimp only [t91958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131567_ok,t131568_ok,t131569_ok,t131570_ok]
  decide +kernel
def t91957 : CertTree := (.branch false t131563 [(4,t131564),(5,t131565),(8,t131566)])
theorem t91957_ok : checkTreeNode 11 72 10 [1,5,9,8,0,0,4,3,0,2] [] [] t91957 = true := by
  dsimp only [t91957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131563_ok,t131564_ok,t131565_ok,t131566_ok]
  decide +kernel
def t91956 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t91956_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,4,3,0,2] [9] [] t91956 = true := by
  decide +kernel
def t91955 : CertTree := (.conflictDup 0 3 7 10)
theorem t91955_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,4,3,9,2] [] [] t91955 = true := by
  decide +kernel
def t91954 : CertTree := (.conflictDup 1 3 5 7)
theorem t91954_ok : checkTreeNode 11 72 10 [1,5,8,0,0,9,4,3,0,2] [] [] t91954 = true := by
  decide +kernel
def t91953 : CertTree := (.branch false t131559 [(3,t131560),(5,t131561),(8,t131562)])
theorem t91953_ok : checkTreeNode 11 72 10 [1,5,8,0,9,0,4,3,0,2] [] [] t91953 = true := by
  dsimp only [t91953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131559_ok,t131560_ok,t131561_ok,t131562_ok]
  decide +kernel
def t91952 : CertTree := (.branch false t131555 [(4,t131556),(5,t131557),(8,t131558)])
theorem t91952_ok : checkTreeNode 11 72 10 [1,5,8,9,0,0,4,3,0,2] [] [] t91952 = true := by
  dsimp only [t91952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131555_ok,t131556_ok,t131557_ok,t131558_ok]
  decide +kernel
def t91951 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t91951_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,4,3,0,2] [9] [] t91951 = true := by
  decide +kernel
def t55703 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t55703_ok : checkTreeNode 11 72 9 [1,0,6,0,0,5,4,3,8,2] [] [] t55703 = true := by
  decide +kernel
def t55702 : CertTree := (.dual 16 [(1,p 0x2a525029271493111883122082),(2,p 0xa94940b10830e1882),(1,p 0xa1082)] [])
theorem t55702_ok : checkTreeNode 11 72 9 [1,0,6,0,8,5,4,3,0,2] [] [] t55702 = true := by
  decide +kernel
def t55701 : CertTree := (.dual 8 [(1,p 0x54a4a0524e292622394814a3122082),(1,p 0xa1082)] [])
theorem t55701_ok : checkTreeNode 11 72 9 [1,0,6,8,0,5,4,3,0,2] [] [] t55701 = true := by
  decide +kernel
def t55700 : CertTree := (.conflictDup 0 2 5 7)
theorem t55700_ok : checkTreeNode 11 72 9 [1,8,6,0,0,5,4,3,0,2] [] [] t55700 = true := by
  decide +kernel
def t55699 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t55699_ok : checkTreeNode 11 72 9 [1,0,6,0,0,5,4,3,0,2] [8] [] t55699 = true := by
  decide +kernel
def t55698 : CertTree := (.conflictDup 3 5 7 9)
theorem t55698_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,4,3,8,2] [] [] t55698 = true := by
  decide +kernel
def t55697 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t55697_ok : checkTreeNode 11 72 9 [1,0,0,6,5,8,4,3,0,2] [] [] t55697 = true := by
  decide +kernel
def t55696 : CertTree := (.branch false t92018 [(1,t92019),(5,t92020),(8,t92021)])
theorem t55696_ok : checkTreeNode 11 72 9 [1,0,8,6,5,0,4,3,0,2] [] [] t55696 = true := by
  dsimp only [t55696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92018_ok,t92019_ok,t92020_ok,t92021_ok]
  decide +kernel
def t55695 : CertTree := (.advance 0 2 t92017)
theorem t55695_ok : checkTreeNode 11 72 9 [1,8,0,6,5,0,4,3,0,2] [] [] t55695 = true := by
  dsimp only [t55695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92017_ok]
  decide +kernel
def t55694 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t55694_ok : checkTreeNode 11 72 9 [1,0,0,6,5,0,4,3,0,2] [8] [] t55694 = true := by
  decide +kernel
def t55693 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t55693_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,4,3,8,2] [] [] t55693 = true := by
  decide +kernel
def t55692 : CertTree := (.branch false t92013 [(1,t92014),(3,t92015),(8,t92016)])
theorem t55692_ok : checkTreeNode 11 72 9 [1,0,6,0,5,8,4,3,0,2] [] [] t55692 = true := by
  dsimp only [t55692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92013_ok,t92014_ok,t92015_ok,t92016_ok]
  decide +kernel
def t55691 : CertTree := (.branch false t92009 [(1,t92010),(5,t92011),(8,t92012)])
theorem t55691_ok : checkTreeNode 11 72 9 [1,0,6,8,5,0,4,3,0,2] [] [] t55691 = true := by
  dsimp only [t55691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92009_ok,t92010_ok,t92011_ok,t92012_ok]
  decide +kernel
def t55690 : CertTree := (.advance 0 2 t92008)
theorem t55690_ok : checkTreeNode 11 72 9 [1,8,6,0,5,0,4,3,0,2] [] [] t55690 = true := by
  dsimp only [t55690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92008_ok]
  decide +kernel
def t55689 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t55689_ok : checkTreeNode 11 72 9 [1,0,6,0,5,0,4,3,0,2] [8] [] t55689 = true := by
  decide +kernel
def t55688 : CertTree := (.conflictDup 5 7 8 10)
theorem t55688_ok : checkTreeNode 11 72 9 [1,0,0,5,0,6,4,3,8,2] [] [] t55688 = true := by
  decide +kernel
def t55687 : CertTree := (.conflictDup 3 5 5 8)
theorem t55687_ok : checkTreeNode 11 72 9 [1,0,0,5,8,6,4,3,0,2] [] [] t55687 = true := by
  decide +kernel
def t55686 : CertTree := (.conflictDup 2 4 5 8)
theorem t55686_ok : checkTreeNode 11 72 9 [1,0,8,5,0,6,4,3,0,2] [] [] t55686 = true := by
  decide +kernel
def t55685 : CertTree := (.advance 0 2 t92007)
theorem t55685_ok : checkTreeNode 11 72 9 [1,8,0,5,0,6,4,3,0,2] [] [] t55685 = true := by
  dsimp only [t55685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92007_ok]
  decide +kernel
def t55684 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t55684_ok : checkTreeNode 11 72 9 [1,0,0,5,0,6,4,3,0,2] [8] [] t55684 = true := by
  decide +kernel
def t55683 : CertTree := (.conflictDup 3 5 7 9)
theorem t55683_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,4,3,8,2] [] [] t55683 = true := by
  decide +kernel
def t55682 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t55682_ok : checkTreeNode 11 72 9 [1,0,0,5,6,8,4,3,0,2] [] [] t55682 = true := by
  decide +kernel
def t55681 : CertTree := (.branch false t92003 [(1,t92004),(5,t92005),(8,t92006)])
theorem t55681_ok : checkTreeNode 11 72 9 [1,0,8,5,6,0,4,3,0,2] [] [] t55681 = true := by
  dsimp only [t55681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92003_ok,t92004_ok,t92005_ok,t92006_ok]
  decide +kernel
def t55680 : CertTree := (.advance 0 2 t92002)
theorem t55680_ok : checkTreeNode 11 72 9 [1,8,0,5,6,0,4,3,0,2] [] [] t55680 = true := by
  dsimp only [t55680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92002_ok]
  decide +kernel
def t55679 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t55679_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,4,3,0,2] [8] [] t55679 = true := by
  decide +kernel
def t55678 : CertTree := (.conflictDup 2 4 7 9)
theorem t55678_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,4,3,8,2] [] [] t55678 = true := by
  decide +kernel
def t55677 : CertTree := (.branch false t91998 [(1,t91999),(4,t92000),(8,t92001)])
theorem t55677_ok : checkTreeNode 11 72 9 [1,0,6,5,0,8,4,3,0,2] [] [] t55677 = true := by
  dsimp only [t55677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91998_ok,t91999_ok,t92000_ok,t92001_ok]
  decide +kernel
def t55676 : CertTree := (.branch false t91994 [(1,t91995),(5,t91996),(8,t91997)])
theorem t55676_ok : checkTreeNode 11 72 9 [1,0,6,5,8,0,4,3,0,2] [] [] t55676 = true := by
  dsimp only [t55676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91994_ok,t91995_ok,t91996_ok,t91997_ok]
  decide +kernel
def t55675 : CertTree := (.advance 0 2 t91993)
theorem t55675_ok : checkTreeNode 11 72 9 [1,8,6,5,0,0,4,3,0,2] [] [] t55675 = true := by
  dsimp only [t55675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91993_ok]
  decide +kernel
def t55674 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t55674_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,4,3,0,2] [8] [] t55674 = true := by
  decide +kernel
def t55673 : CertTree := (.conflictDup 5 7 8 10)
theorem t55673_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,4,3,8,2] [] [] t55673 = true := by
  decide +kernel
def t55672 : CertTree := (.branch false t91989 [(1,t91990),(3,t91991),(8,t91992)])
theorem t55672_ok : checkTreeNode 11 72 9 [1,0,5,0,8,6,4,3,0,2] [] [] t55672 = true := by
  dsimp only [t55672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91989_ok,t91990_ok,t91991_ok,t91992_ok]
  decide +kernel
def t55671 : CertTree := (.conflictDup 2 4 5 8)
theorem t55671_ok : checkTreeNode 11 72 9 [1,0,5,8,0,6,4,3,0,2] [] [] t55671 = true := by
  decide +kernel
def t55670 : CertTree := (.conflictDup 1 3 5 8)
theorem t55670_ok : checkTreeNode 11 72 9 [1,8,5,0,0,6,4,3,0,2] [] [] t55670 = true := by
  decide +kernel
def t55669 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t55669_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,4,3,0,2] [8] [] t55669 = true := by
  decide +kernel
def t55668 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t55668_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,4,3,8,2] [] [] t55668 = true := by
  decide +kernel
def t55667 : CertTree := (.branch false t91985 [(1,t91986),(3,t91987),(8,t91988)])
theorem t55667_ok : checkTreeNode 11 72 9 [1,0,5,0,6,8,4,3,0,2] [] [] t55667 = true := by
  dsimp only [t55667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91985_ok,t91986_ok,t91987_ok,t91988_ok]
  decide +kernel
def t55666 : CertTree := (.branch false t91981 [(1,t91982),(5,t91983),(8,t91984)])
theorem t55666_ok : checkTreeNode 11 72 9 [1,0,5,8,6,0,4,3,0,2] [] [] t55666 = true := by
  dsimp only [t55666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91981_ok,t91982_ok,t91983_ok,t91984_ok]
  decide +kernel
def t55665 : CertTree := (.advance 0 2 t91980)
theorem t55665_ok : checkTreeNode 11 72 9 [1,8,5,0,6,0,4,3,0,2] [] [] t55665 = true := by
  dsimp only [t55665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91980_ok]
  decide +kernel
def t55664 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t55664_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,4,3,0,2] [8] [] t55664 = true := by
  decide +kernel
def t55663 : CertTree := (.conflictDup 2 4 7 9)
theorem t55663_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,4,3,8,2] [] [] t55663 = true := by
  decide +kernel
def t55662 : CertTree := (.branch false t91976 [(1,t91977),(4,t91978),(8,t91979)])
theorem t55662_ok : checkTreeNode 11 72 9 [1,0,5,6,0,8,4,3,0,2] [] [] t55662 = true := by
  dsimp only [t55662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91976_ok,t91977_ok,t91978_ok,t91979_ok]
  decide +kernel
def t55661 : CertTree := (.branch false t91972 [(1,t91973),(5,t91974),(8,t91975)])
theorem t55661_ok : checkTreeNode 11 72 9 [1,0,5,6,8,0,4,3,0,2] [] [] t55661 = true := by
  dsimp only [t55661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91972_ok,t91973_ok,t91974_ok,t91975_ok]
  decide +kernel
def t55660 : CertTree := (.advance 0 2 t91971)
theorem t55660_ok : checkTreeNode 11 72 9 [1,8,5,6,0,0,4,3,0,2] [] [] t55660 = true := by
  dsimp only [t55660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91971_ok]
  decide +kernel
def t55659 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t55659_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,4,3,0,2] [8] [] t55659 = true := by
  decide +kernel
def t55658 : CertTree := (.dual 3 [(1,p 0x112cb1c318818c2)] [])
theorem t55658_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,4,3,8,2] [] [] t55658 = true := by
  decide +kernel
def t55657 : CertTree := (.branch false t91966 [(2,t91967),(3,t91968),(4,t91969),(8,t91970)])
theorem t55657_ok : checkTreeNode 11 72 9 [1,5,0,0,0,8,4,3,0,2] [] [] t55657 = true := by
  dsimp only [t55657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91966_ok,t91967_ok,t91968_ok,t91969_ok,t91970_ok]
  decide +kernel
def t55656 : CertTree := (.branch false t91961 [(2,t91962),(3,t91963),(5,t91964),(8,t91965)])
theorem t55656_ok : checkTreeNode 11 72 9 [1,5,0,0,8,0,4,3,0,2] [] [] t55656 = true := by
  dsimp only [t55656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91961_ok,t91962_ok,t91963_ok,t91964_ok,t91965_ok]
  decide +kernel
def t55655 : CertTree := (.branch false t91956 [(2,t91957),(4,t91958),(5,t91959),(8,t91960)])
theorem t55655_ok : checkTreeNode 11 72 9 [1,5,0,8,0,0,4,3,0,2] [] [] t55655 = true := by
  dsimp only [t55655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91956_ok,t91957_ok,t91958_ok,t91959_ok,t91960_ok]
  decide +kernel
def t55654 : CertTree := (.branch false t91951 [(3,t91952),(4,t91953),(5,t91954),(8,t91955)])
theorem t55654_ok : checkTreeNode 11 72 9 [1,5,8,0,0,0,4,3,0,2] [] [] t55654 = true := by
  dsimp only [t55654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91951_ok,t91952_ok,t91953_ok,t91954_ok,t91955_ok]
  decide +kernel
def t55653 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t55653_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,4,3,0,2] [8] [] t55653 = true := by
  decide +kernel
def t28790 : CertTree := (.branch false t55699 [(1,t55700),(3,t55701),(4,t55702),(8,t55703)])
theorem t28790_ok : checkTreeNode 11 72 8 [1,0,6,0,0,5,4,3,0,2] [] [] t28790 = true := by
  dsimp only [t28790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55699_ok,t55700_ok,t55701_ok,t55702_ok,t55703_ok]
  decide +kernel
def t28789 : CertTree := (.branch false t55694 [(1,t55695),(2,t55696),(5,t55697),(8,t55698)])
theorem t28789_ok : checkTreeNode 11 72 8 [1,0,0,6,5,0,4,3,0,2] [] [] t28789 = true := by
  dsimp only [t28789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55694_ok,t55695_ok,t55696_ok,t55697_ok,t55698_ok]
  decide +kernel
def t28788 : CertTree := (.branch false t55689 [(1,t55690),(3,t55691),(5,t55692),(8,t55693)])
theorem t28788_ok : checkTreeNode 11 72 8 [1,0,6,0,5,0,4,3,0,2] [] [] t28788 = true := by
  dsimp only [t28788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55689_ok,t55690_ok,t55691_ok,t55692_ok,t55693_ok]
  decide +kernel
def t28787 : CertTree := (.branch false t55684 [(1,t55685),(2,t55686),(4,t55687),(8,t55688)])
theorem t28787_ok : checkTreeNode 11 72 8 [1,0,0,5,0,6,4,3,0,2] [] [] t28787 = true := by
  dsimp only [t28787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55684_ok,t55685_ok,t55686_ok,t55687_ok,t55688_ok]
  decide +kernel
def t28786 : CertTree := (.branch false t55679 [(1,t55680),(2,t55681),(5,t55682),(8,t55683)])
theorem t28786_ok : checkTreeNode 11 72 8 [1,0,0,5,6,0,4,3,0,2] [] [] t28786 = true := by
  dsimp only [t28786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55679_ok,t55680_ok,t55681_ok,t55682_ok,t55683_ok]
  decide +kernel
def t28785 : CertTree := (.branch false t55674 [(1,t55675),(4,t55676),(5,t55677),(8,t55678)])
theorem t28785_ok : checkTreeNode 11 72 8 [1,0,6,5,0,0,4,3,0,2] [] [] t28785 = true := by
  dsimp only [t28785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55674_ok,t55675_ok,t55676_ok,t55677_ok,t55678_ok]
  decide +kernel
def t28784 : CertTree := (.branch false t55669 [(1,t55670),(3,t55671),(4,t55672),(8,t55673)])
theorem t28784_ok : checkTreeNode 11 72 8 [1,0,5,0,0,6,4,3,0,2] [] [] t28784 = true := by
  dsimp only [t28784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55669_ok,t55670_ok,t55671_ok,t55672_ok,t55673_ok]
  decide +kernel
def t28783 : CertTree := (.branch false t55664 [(1,t55665),(3,t55666),(5,t55667),(8,t55668)])
theorem t28783_ok : checkTreeNode 11 72 8 [1,0,5,0,6,0,4,3,0,2] [] [] t28783 = true := by
  dsimp only [t28783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55664_ok,t55665_ok,t55666_ok,t55667_ok,t55668_ok]
  decide +kernel
def t28782 : CertTree := (.branch false t55659 [(1,t55660),(4,t55661),(5,t55662),(8,t55663)])
theorem t28782_ok : checkTreeNode 11 72 8 [1,0,5,6,0,0,4,3,0,2] [] [] t28782 = true := by
  dsimp only [t28782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55659_ok,t55660_ok,t55661_ok,t55662_ok,t55663_ok]
  decide +kernel
def t28781 : CertTree := (.branch false t55653 [(2,t55654),(3,t55655),(4,t55656),(5,t55657),(8,t55658)])
theorem t28781_ok : checkTreeNode 11 72 8 [1,5,0,0,0,0,4,3,0,2] [] [] t28781 = true := by
  dsimp only [t28781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55653_ok,t55654_ok,t55655_ok,t55656_ok,t55657_ok,t55658_ok]
  decide +kernel
def t12041 : CertTree := (.conflictDup 5 7 7 9)
theorem t12041_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,4,3,6,2] [] [] t12041 = true := by
  decide +kernel
def t12040 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t12040_ok : checkTreeNode 11 72 7 [1,0,0,0,6,5,4,3,0,2] [] [] t12040 = true := by
  decide +kernel
def t12039 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t12039_ok : checkTreeNode 11 72 7 [1,0,0,6,0,5,4,3,0,2] [] [] t12039 = true := by
  decide +kernel
def t12038 : CertTree := (.advance 6 8 t28790)
theorem t12038_ok : checkTreeNode 11 72 7 [1,0,6,0,0,5,4,3,0,2] [] [] t12038 = true := by
  dsimp only [t12038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28790_ok]
  decide +kernel
def t12037 : CertTree := (.conflictDup 0 2 6 8)
theorem t12037_ok : checkTreeNode 11 72 7 [1,6,0,0,0,5,4,3,0,2] [] [] t12037 = true := by
  decide +kernel
def t12036 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t12036_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,4,3,0,2] [6] [] t12036 = true := by
  decide +kernel
def t12035 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t12035_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,4,3,6,2] [] [] t12035 = true := by
  decide +kernel
def t12034 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t12034_ok : checkTreeNode 11 72 7 [1,0,0,0,5,6,4,3,0,2] [] [] t12034 = true := by
  decide +kernel
def t12033 : CertTree := (.advance 6 8 t28789)
theorem t12033_ok : checkTreeNode 11 72 7 [1,0,0,6,5,0,4,3,0,2] [] [] t12033 = true := by
  dsimp only [t12033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28789_ok]
  decide +kernel
def t12032 : CertTree := (.advance 6 8 t28788)
theorem t12032_ok : checkTreeNode 11 72 7 [1,0,6,0,5,0,4,3,0,2] [] [] t12032 = true := by
  dsimp only [t12032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28788_ok]
  decide +kernel
def t12031 : CertTree := (.conflictDup 0 2 6 8)
theorem t12031_ok : checkTreeNode 11 72 7 [1,6,0,0,5,0,4,3,0,2] [] [] t12031 = true := by
  decide +kernel
def t12030 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t12030_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,4,3,0,2] [6] [] t12030 = true := by
  decide +kernel
def t12029 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t12029_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,4,3,6,2] [] [] t12029 = true := by
  decide +kernel
def t12028 : CertTree := (.advance 6 8 t28787)
theorem t12028_ok : checkTreeNode 11 72 7 [1,0,0,5,0,6,4,3,0,2] [] [] t12028 = true := by
  dsimp only [t12028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28787_ok]
  decide +kernel
def t12027 : CertTree := (.advance 6 8 t28786)
theorem t12027_ok : checkTreeNode 11 72 7 [1,0,0,5,6,0,4,3,0,2] [] [] t12027 = true := by
  dsimp only [t12027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28786_ok]
  decide +kernel
def t12026 : CertTree := (.advance 6 8 t28785)
theorem t12026_ok : checkTreeNode 11 72 7 [1,0,6,5,0,0,4,3,0,2] [] [] t12026 = true := by
  dsimp only [t12026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28785_ok]
  decide +kernel
def t12025 : CertTree := (.conflictDup 0 2 6 8)
theorem t12025_ok : checkTreeNode 11 72 7 [1,6,0,5,0,0,4,3,0,2] [] [] t12025 = true := by
  decide +kernel
def t12024 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t12024_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,4,3,0,2] [6] [] t12024 = true := by
  decide +kernel
def t12023 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t12023_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,4,3,6,2] [] [] t12023 = true := by
  decide +kernel
def t12022 : CertTree := (.advance 6 8 t28784)
theorem t12022_ok : checkTreeNode 11 72 7 [1,0,5,0,0,6,4,3,0,2] [] [] t12022 = true := by
  dsimp only [t12022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28784_ok]
  decide +kernel
def t12021 : CertTree := (.advance 6 8 t28783)
theorem t12021_ok : checkTreeNode 11 72 7 [1,0,5,0,6,0,4,3,0,2] [] [] t12021 = true := by
  dsimp only [t12021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28783_ok]
  decide +kernel
def t12020 : CertTree := (.advance 6 8 t28782)
theorem t12020_ok : checkTreeNode 11 72 7 [1,0,5,6,0,0,4,3,0,2] [] [] t12020 = true := by
  dsimp only [t12020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28782_ok]
  decide +kernel
def t12019 : CertTree := (.conflictDup 0 2 6 8)
theorem t12019_ok : checkTreeNode 11 72 7 [1,6,5,0,0,0,4,3,0,2] [] [] t12019 = true := by
  decide +kernel
def t12018 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t12018_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,4,3,0,2] [6] [] t12018 = true := by
  decide +kernel
def t12017 : CertTree := (.advance 6 8 t28781)
theorem t12017_ok : checkTreeNode 11 72 7 [1,5,0,0,0,0,4,3,0,2] [] [] t12017 = true := by
  dsimp only [t12017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28781_ok]
  decide +kernel
def t3788 : CertTree := (.conflictDup 6 8 8 10)
theorem t3788_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,4,3,5,2] [] [] t3788 = true := by
  decide +kernel
def t3787 : CertTree := (.branch false t12036 [(1,t12037),(2,t12038),(3,t12039),(4,t12040),(8,t12041)])
theorem t3787_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,4,3,0,2] [] [] t3787 = true := by
  dsimp only [t3787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12036_ok,t12037_ok,t12038_ok,t12039_ok,t12040_ok,t12041_ok]
  decide +kernel
def t3786 : CertTree := (.branch false t12030 [(1,t12031),(2,t12032),(3,t12033),(5,t12034),(8,t12035)])
theorem t3786_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,4,3,0,2] [] [] t3786 = true := by
  dsimp only [t3786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12030_ok,t12031_ok,t12032_ok,t12033_ok,t12034_ok,t12035_ok]
  decide +kernel
def t3785 : CertTree := (.branch false t12024 [(1,t12025),(2,t12026),(4,t12027),(5,t12028),(8,t12029)])
theorem t3785_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,4,3,0,2] [] [] t3785 = true := by
  dsimp only [t3785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12024_ok,t12025_ok,t12026_ok,t12027_ok,t12028_ok,t12029_ok]
  decide +kernel
def t3784 : CertTree := (.branch false t12018 [(1,t12019),(3,t12020),(4,t12021),(5,t12022),(8,t12023)])
theorem t3784_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,4,3,0,2] [] [] t3784 = true := by
  dsimp only [t3784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12018_ok,t12019_ok,t12020_ok,t12021_ok,t12022_ok,t12023_ok]
  decide +kernel
def t3783 : CertTree := (.advance 0 2 t12017)
theorem t3783_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,4,3,0,2] [] [] t3783 = true := by
  dsimp only [t3783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12017_ok]
  decide +kernel
def t3782 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t3782_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,4,3,0,2] [5] [] t3782 = true := by
  decide +kernel
def t857 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44729068a310b),(2,p 0xaaaaaa41cc3c62905883109),(2,p 0xaaaa9e39cc3452903863107),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t857_ok : checkTreeNode 11 72 5 [0,1,0,2,0,3,0,0,0,0] [4] [] t857 = true := by
  decide +kernel
def t848 : CertTree := (.dual 8 [(1,p 0xaaaaa279a58a41842082102),(1,p 0x2aaa289e6922106),(2,p 0x2a9a279a294a),(1,p 0x5294)] [])
theorem t848_ok : checkTreeNode 11 72 5 [2,1,4,0,0,0,0,0,0,0] [] [] t848 = true := by
  decide +kernel
def t847 : CertTree := (.dual 30 [(1,p 0x1555555544f34518828c2),(2,p 0x155555513cd2c418820c2),(2,p 0x155553cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t847_ok : checkTreeNode 11 72 5 [2,1,0,0,0,0,0,0,0,0] [4] [] t847 = true := by
  decide +kernel
def t840 : CertTree := (.conflictDup 0 2 8 10)
theorem t840_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,0,3,2] [] [] t840 = true := by
  decide +kernel
def t839 : CertTree := (.dual 10001 [(833,p 0x2aaa279a5922082),(834,p 0x2a89e79a48e1882),(833,p 0x2279a59238a1082)] [])
theorem t839_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,0,3,2] [4] [] t839 = true := by
  decide +kernel
def t837 : CertTree := (.branch false t3782 [(1,t3783),(2,t3784),(3,t3785),(4,t3786),(5,t3787),(8,t3788)])
theorem t837_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,3,0,2] [] [] t837 = true := by
  dsimp only [t837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3782_ok,t3783_ok,t3784_ok,t3785_ok,t3786_ok,t3787_ok,t3788_ok]
  decide +kernel
end Pure11L72
