import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225832 : CertTree := (.conflictDup 4 6 7 9)
theorem t225832_ok : checkTreeNode 11 72 16 [1,2,9,7,14,6,4,15,5,8] [] [] t225832 = true := by
  decide +kernel
def t225831 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225831_ok : checkTreeNode 11 72 16 [1,2,9,7,14,6,4,0,5,8] [15] [] t225831 = true := by
  decide +kernel
def t220348 : CertTree := (.conflictDup 0 4 7 9)
theorem t220348_ok : checkTreeNode 11 72 15 [1,2,9,7,0,6,4,14,5,8] [] [] t220348 = true := by
  decide +kernel
def t220347 : CertTree := (.branch false t225831 [(7,t225832)])
theorem t220347_ok : checkTreeNode 11 72 15 [1,2,9,7,14,6,4,0,5,8] [] [] t220347 = true := by
  dsimp only [t220347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225831_ok,t225832_ok]
  decide +kernel
def t220346 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t220346_ok : checkTreeNode 11 72 15 [1,2,9,7,0,6,4,0,5,8] [14] [] t220346 = true := by
  decide +kernel
def t207736 : CertTree := (.conflictDup 3 5 5 7)
theorem t207736_ok : checkTreeNode 11 72 14 [1,2,0,9,8,13,4,6,5,7] [] [] t207736 = true := by
  decide +kernel
def t207735 : CertTree := (.conflictDup 2 4 6 10)
theorem t207735_ok : checkTreeNode 11 72 14 [1,2,13,9,8,0,4,6,5,7] [] [] t207735 = true := by
  decide +kernel
def t207734 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207734_ok : checkTreeNode 11 72 14 [1,2,0,9,8,0,4,6,5,7] [13] [] t207734 = true := by
  decide +kernel
def t207733 : CertTree := (.conflictDup 4 6 6 10)
theorem t207733_ok : checkTreeNode 11 72 14 [1,2,0,8,9,13,4,6,5,7] [] [] t207733 = true := by
  decide +kernel
def t207732 : CertTree := (.conflictDup 1 3 6 9)
theorem t207732_ok : checkTreeNode 11 72 14 [1,2,13,8,9,0,4,6,5,7] [] [] t207732 = true := by
  decide +kernel
def t207731 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207731_ok : checkTreeNode 11 72 14 [1,2,0,8,9,0,4,6,5,7] [13] [] t207731 = true := by
  decide +kernel
def t207730 : CertTree := (.branch false t220346 [(4,t220347),(7,t220348)])
theorem t207730_ok : checkTreeNode 11 72 14 [1,2,9,7,0,6,4,0,5,8] [] [] t207730 = true := by
  dsimp only [t207730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220346_ok,t220347_ok,t220348_ok]
  decide +kernel
def t183557 : CertTree := (.branch false t207734 [(2,t207735),(5,t207736)])
theorem t183557_ok : checkTreeNode 11 72 13 [1,2,0,9,8,0,4,6,5,7] [] [] t183557 = true := by
  dsimp only [t183557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207734_ok,t207735_ok,t207736_ok]
  decide +kernel
def t183556 : CertTree := (.branch false t207731 [(2,t207732),(5,t207733)])
theorem t183556_ok : checkTreeNode 11 72 13 [1,2,0,8,9,0,4,6,5,7] [] [] t183556 = true := by
  dsimp only [t183556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207731_ok,t207732_ok,t207733_ok]
  decide +kernel
def t183555 : CertTree := (.conflictDup 4 6 7 10)
theorem t183555_ok : checkTreeNode 11 72 13 [1,2,0,9,7,12,4,6,5,8] [] [] t183555 = true := by
  decide +kernel
def t183554 : CertTree := (.conflictDup 1 4 6 10)
theorem t183554_ok : checkTreeNode 11 72 13 [1,2,12,9,7,0,4,6,5,8] [] [] t183554 = true := by
  decide +kernel
def t183553 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183553_ok : checkTreeNode 11 72 13 [1,2,0,9,7,0,4,6,5,8] [12] [] t183553 = true := by
  decide +kernel
def t183552 : CertTree := (.conflictDup 3 5 5 7)
theorem t183552_ok : checkTreeNode 11 72 13 [1,2,0,7,9,12,4,6,5,8] [] [] t183552 = true := by
  decide +kernel
def t183551 : CertTree := (.conflictDup 2 4 7 10)
theorem t183551_ok : checkTreeNode 11 72 13 [1,2,12,7,9,0,4,6,5,8] [] [] t183551 = true := by
  decide +kernel
def t183550 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183550_ok : checkTreeNode 11 72 13 [1,2,0,7,9,0,4,6,5,8] [12] [] t183550 = true := by
  decide +kernel
def t183549 : CertTree := (.advance 8 10 t207730)
theorem t183549_ok : checkTreeNode 11 72 13 [1,2,9,7,0,6,4,0,5,8] [] [] t183549 = true := by
  dsimp only [t183549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207730_ok]
  decide +kernel
def t183548 : CertTree := (.conflictDup 5 7 7 9)
theorem t183548_ok : checkTreeNode 11 72 13 [1,2,7,0,6,12,4,11,5,8] [] [] t183548 = true := by
  decide +kernel
def t183547 : CertTree := (.conflictDup 0 5 6 10)
theorem t183547_ok : checkTreeNode 11 72 13 [1,2,7,12,6,0,4,11,5,8] [] [] t183547 = true := by
  decide +kernel
def t183546 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183546_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,4,11,5,8] [12] [] t183546 = true := by
  decide +kernel
def t183545 : CertTree := (.conflictDup 4 6 7 9)
theorem t183545_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,4,12,5,8] [] [] t183545 = true := by
  decide +kernel
def t183544 : CertTree := (.conflictDup 1 4 4 7)
theorem t183544_ok : checkTreeNode 11 72 13 [1,2,7,12,6,11,4,0,5,8] [] [] t183544 = true := by
  decide +kernel
def t183543 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183543_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,4,0,5,8] [12] [] t183543 = true := by
  decide +kernel
def t183542 : CertTree := (.conflictDup 3 5 7 9)
theorem t183542_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,4,12,5,8] [] [] t183542 = true := by
  decide +kernel
def t183541 : CertTree := (.conflictDup 2 4 4 6)
theorem t183541_ok : checkTreeNode 11 72 13 [1,2,7,11,6,12,4,0,5,8] [] [] t183541 = true := by
  decide +kernel
def t183540 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183540_ok : checkTreeNode 11 72 13 [1,2,7,11,6,0,4,0,5,8] [12] [] t183540 = true := by
  decide +kernel
def t151168 : CertTree := (.advance 8 10 t183557)
theorem t151168_ok : checkTreeNode 11 72 12 [1,2,0,9,8,0,4,6,5,7] [] [] t151168 = true := by
  dsimp only [t151168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183557_ok]
  decide +kernel
def t151167 : CertTree := (.advance 8 10 t183556)
theorem t151167_ok : checkTreeNode 11 72 12 [1,2,0,8,9,0,4,6,5,7] [] [] t151167 = true := by
  dsimp only [t151167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183556_ok]
  decide +kernel
def t151166 : CertTree := (.branch false t183553 [(2,t183554),(5,t183555)])
theorem t151166_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,4,6,5,8] [] [] t151166 = true := by
  dsimp only [t151166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183553_ok,t183554_ok,t183555_ok]
  decide +kernel
def t151165 : CertTree := (.branch false t183550 [(2,t183551),(5,t183552)])
theorem t151165_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,4,6,5,8] [] [] t151165 = true := by
  dsimp only [t151165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183550_ok,t183551_ok,t183552_ok]
  decide +kernel
def t151164 : CertTree := (.conflictDup 3 6 7 10)
theorem t151164_ok : checkTreeNode 11 72 12 [1,2,0,9,8,6,4,11,5,7] [] [] t151164 = true := by
  decide +kernel
def t151163 : CertTree := (.conflictDup 0 3 4 6)
theorem t151163_ok : checkTreeNode 11 72 12 [1,2,11,9,8,6,4,0,5,7] [] [] t151163 = true := by
  decide +kernel
def t151162 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151162_ok : checkTreeNode 11 72 12 [1,2,0,9,8,6,4,0,5,7] [11] [] t151162 = true := by
  decide +kernel
def t151161 : CertTree := (.conflictDup 3 6 7 10)
theorem t151161_ok : checkTreeNode 11 72 12 [1,2,0,8,9,6,4,11,5,7] [] [] t151161 = true := by
  decide +kernel
def t151160 : CertTree := (.conflictDup 2 4 4 7)
theorem t151160_ok : checkTreeNode 11 72 12 [1,2,11,8,9,6,4,0,5,7] [] [] t151160 = true := by
  decide +kernel
def t151159 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151159_ok : checkTreeNode 11 72 12 [1,2,0,8,9,6,4,0,5,7] [11] [] t151159 = true := by
  decide +kernel
def t151158 : CertTree := (.conflictDup 3 7 7 10)
theorem t151158_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,4,11,5,9] [] [] t151158 = true := by
  decide +kernel
def t151157 : CertTree := (.conflictDup 0 3 8 10)
theorem t151157_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,4,0,5,9] [] [] t151157 = true := by
  decide +kernel
def t151156 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151156_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,4,0,5,9] [11] [] t151156 = true := by
  decide +kernel
def t151155 : CertTree := (.conflictDup 3 5 7 9)
theorem t151155_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,11,5,8] [] [] t151155 = true := by
  decide +kernel
def t151154 : CertTree := (.conflictDup 1 3 8 10)
theorem t151154_ok : checkTreeNode 11 72 12 [1,2,11,7,9,6,4,0,5,8] [] [] t151154 = true := by
  decide +kernel
def t151153 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t151153_ok : checkTreeNode 11 72 12 [1,2,0,7,9,6,4,0,5,8] [11] [] t151153 = true := by
  decide +kernel
def t151152 : CertTree := (.advance 0 3 t183549)
theorem t151152_ok : checkTreeNode 11 72 12 [1,2,9,7,0,6,4,0,5,8] [] [] t151152 = true := by
  dsimp only [t151152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183549_ok]
  decide +kernel
def t151151 : CertTree := (.branch false t183546 [(3,t183547),(5,t183548)])
theorem t151151_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,11,5,8] [] [] t151151 = true := by
  dsimp only [t151151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183546_ok,t183547_ok,t183548_ok]
  decide +kernel
def t151150 : CertTree := (.branch false t183543 [(3,t183544),(7,t183545)])
theorem t151150_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,4,0,5,8] [] [] t151150 = true := by
  dsimp only [t151150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183543_ok,t183544_ok,t183545_ok]
  decide +kernel
def t151149 : CertTree := (.branch false t183540 [(5,t183541),(7,t183542)])
theorem t151149_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,4,0,5,8] [] [] t151149 = true := by
  dsimp only [t151149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183540_ok,t183541_ok,t183542_ok]
  decide +kernel
def t151148 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t151148_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,4,0,5,8] [11] [] t151148 = true := by
  decide +kernel
def t112591 : CertTree := (.advance 7 9 t151168)
theorem t112591_ok : checkTreeNode 11 72 11 [1,2,0,9,8,0,4,6,5,7] [] [] t112591 = true := by
  dsimp only [t112591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151168_ok]
  decide +kernel
def t112590 : CertTree := (.advance 7 9 t151167)
theorem t112590_ok : checkTreeNode 11 72 11 [1,2,0,8,9,0,4,6,5,7] [] [] t112590 = true := by
  dsimp only [t112590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151167_ok]
  decide +kernel
def t112589 : CertTree := (.advance 7 9 t151166)
theorem t112589_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,4,6,5,8] [] [] t112589 = true := by
  dsimp only [t112589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151166_ok]
  decide +kernel
def t112588 : CertTree := (.advance 7 9 t151165)
theorem t112588_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,4,6,5,8] [] [] t112588 = true := by
  dsimp only [t112588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151165_ok]
  decide +kernel
def t112587 : CertTree := (.branch false t151162 [(2,t151163),(7,t151164)])
theorem t112587_ok : checkTreeNode 11 72 11 [1,2,0,9,8,6,4,0,5,7] [] [] t112587 = true := by
  dsimp only [t112587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151162_ok,t151163_ok,t151164_ok]
  decide +kernel
def t112586 : CertTree := (.branch false t151159 [(2,t151160),(7,t151161)])
theorem t112586_ok : checkTreeNode 11 72 11 [1,2,0,8,9,6,4,0,5,7] [] [] t112586 = true := by
  dsimp only [t112586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151159_ok,t151160_ok,t151161_ok]
  decide +kernel
def t112585 : CertTree := (.branch false t151156 [(2,t151157),(7,t151158)])
theorem t112585_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,4,0,5,9] [] [] t112585 = true := by
  dsimp only [t112585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151156_ok,t151157_ok,t151158_ok]
  decide +kernel
def t112584 : CertTree := (.branch false t151153 [(2,t151154),(7,t151155)])
theorem t112584_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,4,0,5,8] [] [] t112584 = true := by
  dsimp only [t112584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151153_ok,t151154_ok,t151155_ok]
  decide +kernel
def t112583 : CertTree := (.advance 1 3 t151152)
theorem t112583_ok : checkTreeNode 11 72 11 [1,2,9,7,0,6,4,0,5,8] [] [] t112583 = true := by
  dsimp only [t112583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151152_ok]
  decide +kernel
def t112582 : CertTree := (.conflictDup 4 6 7 9)
theorem t112582_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,10,5,7] [] [] t112582 = true := by
  decide +kernel
def t112581 : CertTree := (.conflictDup 1 3 8 10)
theorem t112581_ok : checkTreeNode 11 72 11 [1,2,10,8,6,9,4,0,5,7] [] [] t112581 = true := by
  decide +kernel
def t112580 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112580_ok : checkTreeNode 11 72 11 [1,2,0,8,6,9,4,0,5,7] [10] [] t112580 = true := by
  decide +kernel
def t112579 : CertTree := (.conflictDup 4 7 7 10)
theorem t112579_ok : checkTreeNode 11 72 11 [1,2,0,9,6,10,4,7,5,8] [] [] t112579 = true := by
  decide +kernel
def t112578 : CertTree := (.conflictDup 0 3 8 10)
theorem t112578_ok : checkTreeNode 11 72 11 [1,2,10,9,6,0,4,7,5,8] [] [] t112578 = true := by
  decide +kernel
def t112577 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112577_ok : checkTreeNode 11 72 11 [1,2,0,9,6,0,4,7,5,8] [10] [] t112577 = true := by
  decide +kernel
def t112576 : CertTree := (.branch false t151148 [(3,t151149),(5,t151150),(7,t151151)])
theorem t112576_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,4,0,5,8] [] [] t112576 = true := by
  dsimp only [t112576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151148_ok,t151149_ok,t151150_ok,t151151_ok]
  decide +kernel
def t112575 : CertTree := (.conflictDup 3 5 6 8)
theorem t112575_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,10,5,7] [] [] t112575 = true := by
  decide +kernel
def t112574 : CertTree := (.conflictDup 1 3 8 10)
theorem t112574_ok : checkTreeNode 11 72 11 [1,2,10,6,8,9,4,0,5,7] [] [] t112574 = true := by
  decide +kernel
def t112573 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112573_ok : checkTreeNode 11 72 11 [1,2,0,6,8,9,4,0,5,7] [10] [] t112573 = true := by
  decide +kernel
def t112572 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t112572_ok : checkTreeNode 11 72 11 [1,2,0,6,9,10,4,7,5,8] [] [] t112572 = true := by
  decide +kernel
def t112571 : CertTree := (.conflictDup 0 3 8 10)
theorem t112571_ok : checkTreeNode 11 72 11 [1,2,10,6,9,0,4,7,5,8] [] [] t112571 = true := by
  decide +kernel
def t112570 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112570_ok : checkTreeNode 11 72 11 [1,2,0,6,9,0,4,7,5,8] [10] [] t112570 = true := by
  decide +kernel
def t112569 : CertTree := (.conflictDup 3 5 7 9)
theorem t112569_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,10,5,8] [] [] t112569 = true := by
  decide +kernel
def t112568 : CertTree := (.conflictDup 0 3 8 10)
theorem t112568_ok : checkTreeNode 11 72 11 [1,2,10,6,9,7,4,0,5,8] [] [] t112568 = true := by
  decide +kernel
def t112567 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112567_ok : checkTreeNode 11 72 11 [1,2,0,6,9,7,4,0,5,8] [10] [] t112567 = true := by
  decide +kernel
def t112566 : CertTree := (.conflictDup 6 8 8 10)
theorem t112566_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,4,10,5,9] [] [] t112566 = true := by
  decide +kernel
def t112565 : CertTree := (.conflictDup 1 3 5 7)
theorem t112565_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,4,0,5,9] [] [] t112565 = true := by
  decide +kernel
def t112564 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t112564_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,4,0,5,9] [10] [] t112564 = true := by
  decide +kernel
def t73288 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73288_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,4,6,5,7] [] [] t73288 = true := by
  decide +kernel
def t73287 : CertTree := (.advance 6 8 t112591)
theorem t73287_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,4,6,5,7] [] [] t73287 = true := by
  dsimp only [t73287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112591_ok]
  decide +kernel
def t73286 : CertTree := (.conflictDup 0 3 8 10)
theorem t73286_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,4,6,5,7] [] [] t73286 = true := by
  decide +kernel
def t73285 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73285_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,4,6,5,7] [9] [] t73285 = true := by
  decide +kernel
def t73284 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t73284_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,4,6,5,7] [] [] t73284 = true := by
  decide +kernel
def t73283 : CertTree := (.advance 6 8 t112590)
theorem t73283_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,4,6,5,7] [] [] t73283 = true := by
  dsimp only [t73283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112590_ok]
  decide +kernel
def t73282 : CertTree := (.conflictDup 0 3 8 10)
theorem t73282_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,4,6,5,7] [] [] t73282 = true := by
  decide +kernel
def t73281 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73281_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,4,6,5,7] [9] [] t73281 = true := by
  decide +kernel
def t73280 : CertTree := (.conflictDup 5 7 8 10)
theorem t73280_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,4,6,5,8] [] [] t73280 = true := by
  decide +kernel
def t73279 : CertTree := (.advance 6 8 t112589)
theorem t73279_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,4,6,5,8] [] [] t73279 = true := by
  dsimp only [t73279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112589_ok]
  decide +kernel
def t73278 : CertTree := (.conflictDup 1 3 7 9)
theorem t73278_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,4,6,5,8] [] [] t73278 = true := by
  decide +kernel
def t73277 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73277_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,6,5,8] [9] [] t73277 = true := by
  decide +kernel
def t73276 : CertTree := (.conflictDup 5 7 8 10)
theorem t73276_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,4,6,5,8] [] [] t73276 = true := by
  decide +kernel
def t73275 : CertTree := (.advance 6 8 t112588)
theorem t73275_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,4,6,5,8] [] [] t73275 = true := by
  dsimp only [t73275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112588_ok]
  decide +kernel
def t73274 : CertTree := (.conflictDup 0 4 7 10)
theorem t73274_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,4,6,5,8] [] [] t73274 = true := by
  decide +kernel
def t73273 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73273_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,4,6,5,8] [9] [] t73273 = true := by
  decide +kernel
def t73272 : CertTree := (.conflictDup 4 6 7 9)
theorem t73272_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,9,5,7] [] [] t73272 = true := by
  decide +kernel
def t73271 : CertTree := (.advance 5 7 t112587)
theorem t73271_ok : checkTreeNode 11 72 10 [1,2,0,9,8,6,4,0,5,7] [] [] t73271 = true := by
  dsimp only [t73271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112587_ok]
  decide +kernel
def t73270 : CertTree := (.conflictDup 0 3 8 10)
theorem t73270_ok : checkTreeNode 11 72 10 [1,2,9,0,8,6,4,0,5,7] [] [] t73270 = true := by
  decide +kernel
def t73269 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t73269_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,4,0,5,7] [9] [] t73269 = true := by
  decide +kernel
def t73268 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t73268_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,9,5,7] [] [] t73268 = true := by
  decide +kernel
def t73267 : CertTree := (.advance 5 7 t112586)
theorem t73267_ok : checkTreeNode 11 72 10 [1,2,0,8,9,6,4,0,5,7] [] [] t73267 = true := by
  dsimp only [t73267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112586_ok]
  decide +kernel
def t73266 : CertTree := (.conflictDup 0 3 8 10)
theorem t73266_ok : checkTreeNode 11 72 10 [1,2,9,8,0,6,4,0,5,7] [] [] t73266 = true := by
  decide +kernel
def t73265 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73265_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,4,0,5,7] [9] [] t73265 = true := by
  decide +kernel
def t73264 : CertTree := (.advance 5 7 t112585)
theorem t73264_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,0,5,9] [] [] t73264 = true := by
  dsimp only [t73264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112585_ok]
  decide +kernel
def t73263 : CertTree := (.conflictDup 4 6 6 8)
theorem t73263_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,9,5,0] [] [] t73263 = true := by
  decide +kernel
def t73262 : CertTree := (.conflictDup 2 4 4 7)
theorem t73262_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,4,0,5,0] [] [] t73262 = true := by
  decide +kernel
def t73261 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73261_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,4,0,5,0] [9] [] t73261 = true := by
  decide +kernel
def t73260 : CertTree := (.conflictDup 6 8 8 10)
theorem t73260_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,9,5,8] [] [] t73260 = true := by
  decide +kernel
def t73259 : CertTree := (.advance 5 7 t112584)
theorem t73259_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,4,0,5,8] [] [] t73259 = true := by
  dsimp only [t73259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112584_ok]
  decide +kernel
def t73258 : CertTree := (.advance 5 7 t112583)
theorem t73258_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,4,0,5,8] [] [] t73258 = true := by
  dsimp only [t73258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112583_ok]
  decide +kernel
def t73257 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73257_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,4,0,5,8] [9] [] t73257 = true := by
  decide +kernel
def t73256 : CertTree := (.conflictDup 4 6 8 10)
theorem t73256_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,0,5,9] [] [] t73256 = true := by
  decide +kernel
def t73255 : CertTree := (.conflictDup 4 6 7 9)
theorem t73255_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,9,5,0] [] [] t73255 = true := by
  decide +kernel
def t73254 : CertTree := (.conflictDup 1 4 4 7)
theorem t73254_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,4,0,5,0] [] [] t73254 = true := by
  decide +kernel
def t73253 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73253_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,4,0,5,0] [9] [] t73253 = true := by
  decide +kernel
def t73252 : CertTree := (.conflictDup 3 5 7 9)
theorem t73252_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,9,5,7] [] [] t73252 = true := by
  decide +kernel
def t73251 : CertTree := (.branch false t112580 [(2,t112581),(7,t112582)])
theorem t73251_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,4,0,5,7] [] [] t73251 = true := by
  dsimp only [t73251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112580_ok,t112581_ok,t112582_ok]
  decide +kernel
def t73250 : CertTree := (.conflictDup 0 3 8 10)
theorem t73250_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,4,0,5,7] [] [] t73250 = true := by
  decide +kernel
def t73249 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73249_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,0,5,7] [9] [] t73249 = true := by
  decide +kernel
def t73248 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t73248_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,4,9,5,7] [] [] t73248 = true := by
  decide +kernel
def t73247 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t73247_ok : checkTreeNode 11 72 10 [1,2,8,0,6,9,4,0,5,7] [] [] t73247 = true := by
  decide +kernel
def t73246 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t73246_ok : checkTreeNode 11 72 10 [1,2,8,9,6,0,4,0,5,7] [] [] t73246 = true := by
  decide +kernel
def t73245 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t73245_ok : checkTreeNode 11 72 10 [1,2,8,0,6,0,4,0,5,7] [9] [] t73245 = true := by
  decide +kernel
def t73244 : CertTree := (.conflictDup 5 7 8 10)
theorem t73244_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,4,7,5,8] [] [] t73244 = true := by
  decide +kernel
def t73243 : CertTree := (.branch false t112577 [(2,t112578),(5,t112579)])
theorem t73243_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,4,7,5,8] [] [] t73243 = true := by
  dsimp only [t73243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112577_ok,t112578_ok,t112579_ok]
  decide +kernel
def t73242 : CertTree := (.conflictDup 0 3 7 9)
theorem t73242_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,4,7,5,8] [] [] t73242 = true := by
  decide +kernel
def t73241 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73241_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,4,7,5,8] [9] [] t73241 = true := by
  decide +kernel
def t73240 : CertTree := (.conflictDup 3 5 8 10)
theorem t73240_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,7,5,9] [] [] t73240 = true := by
  decide +kernel
def t73239 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73239_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,4,7,5,0] [] [] t73239 = true := by
  decide +kernel
def t73238 : CertTree := (.conflictDup 0 3 7 9)
theorem t73238_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,4,7,5,0] [] [] t73238 = true := by
  decide +kernel
def t73237 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t73237_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,7,5,0] [9] [] t73237 = true := by
  decide +kernel
def t73236 : CertTree := (.conflictDup 3 5 8 10)
theorem t73236_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,0,5,9] [] [] t73236 = true := by
  decide +kernel
def t73235 : CertTree := (.conflictDup 3 5 7 9)
theorem t73235_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,9,5,0] [] [] t73235 = true := by
  decide +kernel
def t73234 : CertTree := (.conflictDup 1 3 5 7)
theorem t73234_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,4,0,5,0] [] [] t73234 = true := by
  decide +kernel
def t73233 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73233_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,4,0,5,0] [9] [] t73233 = true := by
  decide +kernel
def t73232 : CertTree := (.conflictDup 4 6 8 10)
theorem t73232_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,0,5,9] [] [] t73232 = true := by
  decide +kernel
def t73231 : CertTree := (.conflictDup 4 6 7 9)
theorem t73231_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,9,5,0] [] [] t73231 = true := by
  decide +kernel
def t73230 : CertTree := (.conflictDup 0 3 5 7)
theorem t73230_ok : checkTreeNode 11 72 10 [1,2,9,7,6,8,4,0,5,0] [] [] t73230 = true := by
  decide +kernel
def t73229 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73229_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,4,0,5,0] [9] [] t73229 = true := by
  decide +kernel
def t73228 : CertTree := (.advance 0 3 t112576)
theorem t73228_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,4,0,5,8] [] [] t73228 = true := by
  dsimp only [t73228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112576_ok]
  decide +kernel
def t73227 : CertTree := (.conflictDup 3 5 7 9)
theorem t73227_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,9,5,7] [] [] t73227 = true := by
  decide +kernel
def t73226 : CertTree := (.branch false t112573 [(2,t112574),(7,t112575)])
theorem t73226_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,4,0,5,7] [] [] t73226 = true := by
  dsimp only [t73226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112573_ok,t112574_ok,t112575_ok]
  decide +kernel
def t73225 : CertTree := (.conflictDup 0 3 8 10)
theorem t73225_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,4,0,5,7] [] [] t73225 = true := by
  decide +kernel
def t73224 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t73224_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,0,5,7] [9] [] t73224 = true := by
  decide +kernel
def t73223 : CertTree := (.conflictDup 5 7 8 10)
theorem t73223_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,4,7,5,8] [] [] t73223 = true := by
  decide +kernel
def t73222 : CertTree := (.branch false t112570 [(2,t112571),(5,t112572)])
theorem t73222_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,4,7,5,8] [] [] t73222 = true := by
  dsimp only [t73222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112570_ok,t112571_ok,t112572_ok]
  decide +kernel
def t73221 : CertTree := (.conflictDup 0 3 7 9)
theorem t73221_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,4,7,5,8] [] [] t73221 = true := by
  decide +kernel
def t73220 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73220_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,4,7,5,8] [9] [] t73220 = true := by
  decide +kernel
def t73219 : CertTree := (.conflictDup 3 5 8 10)
theorem t73219_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,7,5,9] [] [] t73219 = true := by
  decide +kernel
def t73218 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73218_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,4,7,5,0] [] [] t73218 = true := by
  decide +kernel
def t73217 : CertTree := (.conflictDup 0 3 7 9)
theorem t73217_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,4,7,5,0] [] [] t73217 = true := by
  decide +kernel
def t73216 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t73216_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,7,5,0] [9] [] t73216 = true := by
  decide +kernel
def t73215 : CertTree := (.conflictDup 6 8 8 10)
theorem t73215_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,9,5,8] [] [] t73215 = true := by
  decide +kernel
def t73214 : CertTree := (.branch false t112567 [(2,t112568),(7,t112569)])
theorem t73214_ok : checkTreeNode 11 72 10 [1,2,0,6,9,7,4,0,5,8] [] [] t73214 = true := by
  dsimp only [t73214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112567_ok,t112568_ok,t112569_ok]
  decide +kernel
def t73213 : CertTree := (.conflictDup 1 3 5 7)
theorem t73213_ok : checkTreeNode 11 72 10 [1,2,9,6,0,7,4,0,5,8] [] [] t73213 = true := by
  decide +kernel
def t73212 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t73212_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,4,0,5,8] [9] [] t73212 = true := by
  decide +kernel
def t73211 : CertTree := (.conflictDup 3 5 8 10)
theorem t73211_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,0,5,9] [] [] t73211 = true := by
  decide +kernel
def t73210 : CertTree := (.conflictDup 3 5 7 9)
theorem t73210_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,9,5,0] [] [] t73210 = true := by
  decide +kernel
def t73209 : CertTree := (.conflictDup 1 3 5 7)
theorem t73209_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,4,0,5,0] [] [] t73209 = true := by
  decide +kernel
def t73208 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73208_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,4,0,5,0] [9] [] t73208 = true := by
  decide +kernel
def t73207 : CertTree := (.branch false t112564 [(2,t112565),(7,t112566)])
theorem t73207_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,0,5,9] [] [] t73207 = true := by
  dsimp only [t73207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112564_ok,t112565_ok,t112566_ok]
  decide +kernel
def t73206 : CertTree := (.conflictDup 3 5 6 8)
theorem t73206_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,9,5,0] [] [] t73206 = true := by
  decide +kernel
def t73205 : CertTree := (.conflictDup 0 3 5 7)
theorem t73205_ok : checkTreeNode 11 72 10 [1,2,9,6,7,8,4,0,5,0] [] [] t73205 = true := by
  decide +kernel
def t73204 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73204_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,4,0,5,0] [9] [] t73204 = true := by
  decide +kernel
def t40958 : CertTree := (.conflictDup 5 7 8 10)
theorem t40958_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,4,6,5,7] [] [] t40958 = true := by
  decide +kernel
def t40957 : CertTree := (.branch false t73285 [(2,t73286),(3,t73287),(5,t73288)])
theorem t40957_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,4,6,5,7] [] [] t40957 = true := by
  dsimp only [t40957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73285_ok,t73286_ok,t73287_ok,t73288_ok]
  decide +kernel
def t40956 : CertTree := (.branch false t73281 [(2,t73282),(4,t73283),(5,t73284)])
theorem t40956_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,4,6,5,7] [] [] t40956 = true := by
  dsimp only [t40956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73281_ok,t73282_ok,t73283_ok,t73284_ok]
  decide +kernel
def t40955 : CertTree := (.conflictDup 0 3 7 9)
theorem t40955_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,4,6,5,7] [] [] t40955 = true := by
  decide +kernel
def t40954 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40954_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,4,6,5,7] [8] [] t40954 = true := by
  decide +kernel
def t40953 : CertTree := (.branch false t73277 [(2,t73278),(3,t73279),(5,t73280)])
theorem t40953_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,6,5,8] [] [] t40953 = true := by
  dsimp only [t40953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73277_ok,t73278_ok,t73279_ok,t73280_ok]
  decide +kernel
def t40952 : CertTree := (.conflictDup 4 6 6 9)
theorem t40952_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,6,5,0] [] [] t40952 = true := by
  decide +kernel
def t40951 : CertTree := (.conflictDup 3 5 6 9)
theorem t40951_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,6,5,0] [] [] t40951 = true := by
  decide +kernel
def t40950 : CertTree := (.conflictDup 0 3 7 9)
theorem t40950_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,6,5,0] [] [] t40950 = true := by
  decide +kernel
def t40949 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40949_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,6,5,0] [8] [] t40949 = true := by
  decide +kernel
def t40948 : CertTree := (.branch false t73273 [(2,t73274),(4,t73275),(5,t73276)])
theorem t40948_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,6,5,8] [] [] t40948 = true := by
  dsimp only [t40948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73273_ok,t73274_ok,t73275_ok,t73276_ok]
  decide +kernel
def t40947 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40947_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,4,6,5,0] [] [] t40947 = true := by
  decide +kernel
def t40946 : CertTree := (.conflictDup 3 5 6 9)
theorem t40946_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,4,6,5,0] [] [] t40946 = true := by
  decide +kernel
def t40945 : CertTree := (.conflictDup 0 3 7 9)
theorem t40945_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,4,6,5,0] [] [] t40945 = true := by
  decide +kernel
def t40944 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t40944_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,6,5,0] [8] [] t40944 = true := by
  decide +kernel
def t40943 : CertTree := (.conflictDup 6 8 8 10)
theorem t40943_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,8,5,7] [] [] t40943 = true := by
  decide +kernel
def t40942 : CertTree := (.branch false t73269 [(2,t73270),(3,t73271),(7,t73272)])
theorem t40942_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,4,0,5,7] [] [] t40942 = true := by
  dsimp only [t40942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73269_ok,t73270_ok,t73271_ok,t73272_ok]
  decide +kernel
def t40941 : CertTree := (.branch false t73265 [(2,t73266),(4,t73267),(7,t73268)])
theorem t40941_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,4,0,5,7] [] [] t40941 = true := by
  dsimp only [t40941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73265_ok,t73266_ok,t73267_ok,t73268_ok]
  decide +kernel
def t40940 : CertTree := (.conflictDup 1 3 5 7)
theorem t40940_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,4,0,5,7] [] [] t40940 = true := by
  decide +kernel
def t40939 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t40939_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,4,0,5,7] [8] [] t40939 = true := by
  decide +kernel
def t40938 : CertTree := (.conflictDup 4 6 8 10)
theorem t40938_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,0,5,8] [] [] t40938 = true := by
  decide +kernel
def t40937 : CertTree := (.conflictDup 4 6 7 9)
theorem t40937_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,8,5,0] [] [] t40937 = true := by
  decide +kernel
def t40936 : CertTree := (.branch false t73261 [(2,t73262),(7,t73263),(9,t73264)])
theorem t40936_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,4,0,5,0] [] [] t40936 = true := by
  dsimp only [t40936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73261_ok,t73262_ok,t73263_ok,t73264_ok]
  decide +kernel
def t40935 : CertTree := (.conflictDup 1 3 5 7)
theorem t40935_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,4,0,5,0] [] [] t40935 = true := by
  decide +kernel
def t40934 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40934_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,4,0,5,0] [8] [] t40934 = true := by
  decide +kernel
def t40933 : CertTree := (.branch false t73257 [(2,t73258),(4,t73259),(7,t73260)])
theorem t40933_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,0,5,8] [] [] t40933 = true := by
  dsimp only [t40933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73257_ok,t73258_ok,t73259_ok,t73260_ok]
  decide +kernel
def t40932 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40932_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,8,5,0] [] [] t40932 = true := by
  decide +kernel
def t40931 : CertTree := (.branch false t73253 [(2,t73254),(7,t73255),(9,t73256)])
theorem t40931_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,4,0,5,0] [] [] t40931 = true := by
  dsimp only [t40931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73253_ok,t73254_ok,t73255_ok,t73256_ok]
  decide +kernel
def t40930 : CertTree := (.conflictDup 1 3 5 7)
theorem t40930_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,4,0,5,0] [] [] t40930 = true := by
  decide +kernel
def t40929 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40929_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,4,0,5,0] [8] [] t40929 = true := by
  decide +kernel
def t40928 : CertTree := (.conflictDup 6 8 8 10)
theorem t40928_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,8,5,7] [] [] t40928 = true := by
  decide +kernel
def t40927 : CertTree := (.conflictDup 5 7 8 10)
theorem t40927_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,0,5,7] [] [] t40927 = true := by
  decide +kernel
def t40926 : CertTree := (.branch false t73249 [(2,t73250),(5,t73251),(7,t73252)])
theorem t40926_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,0,5,7] [] [] t40926 = true := by
  dsimp only [t40926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73249_ok,t73250_ok,t73251_ok,t73252_ok]
  decide +kernel
def t40925 : CertTree := (.branch false t73245 [(3,t73246),(5,t73247),(7,t73248)])
theorem t40925_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,0,5,7] [] [] t40925 = true := by
  dsimp only [t40925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73245_ok,t73246_ok,t73247_ok,t73248_ok]
  decide +kernel
def t40924 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40924_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,0,5,7] [8] [] t40924 = true := by
  decide +kernel
def t40923 : CertTree := (.branch false t73241 [(2,t73242),(3,t73243),(5,t73244)])
theorem t40923_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,7,5,8] [] [] t40923 = true := by
  dsimp only [t40923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73241_ok,t73242_ok,t73243_ok,t73244_ok]
  decide +kernel
def t40922 : CertTree := (.conflictDup 5 7 7 9)
theorem t40922_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,7,5,0] [] [] t40922 = true := by
  decide +kernel
def t40921 : CertTree := (.branch false t73237 [(2,t73238),(5,t73239),(9,t73240)])
theorem t40921_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,7,5,0] [] [] t40921 = true := by
  dsimp only [t40921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73237_ok,t73238_ok,t73239_ok,t73240_ok]
  decide +kernel
def t40920 : CertTree := (.conflictDup 0 3 6 8)
theorem t40920_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,7,5,0] [] [] t40920 = true := by
  decide +kernel
def t40919 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40919_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,7,5,0] [8] [] t40919 = true := by
  decide +kernel
def t40918 : CertTree := (.conflictDup 4 6 8 10)
theorem t40918_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,0,5,8] [] [] t40918 = true := by
  decide +kernel
def t40917 : CertTree := (.conflictDup 4 6 7 9)
theorem t40917_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,8,5,0] [] [] t40917 = true := by
  decide +kernel
def t40916 : CertTree := (.branch false t73233 [(2,t73234),(7,t73235),(9,t73236)])
theorem t40916_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,4,0,5,0] [] [] t40916 = true := by
  dsimp only [t40916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73233_ok,t73234_ok,t73235_ok,t73236_ok]
  decide +kernel
def t40915 : CertTree := (.conflictDup 0 3 5 7)
theorem t40915_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,4,0,5,0] [] [] t40915 = true := by
  decide +kernel
def t40914 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40914_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,4,0,5,0] [8] [] t40914 = true := by
  decide +kernel
def t40913 : CertTree := (.conflictDup 3 5 8 10)
theorem t40913_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,0,5,8] [] [] t40913 = true := by
  decide +kernel
def t40912 : CertTree := (.conflictDup 3 5 7 9)
theorem t40912_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,8,5,0] [] [] t40912 = true := by
  decide +kernel
def t40911 : CertTree := (.branch false t73229 [(2,t73230),(7,t73231),(9,t73232)])
theorem t40911_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,4,0,5,0] [] [] t40911 = true := by
  dsimp only [t40911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73229_ok,t73230_ok,t73231_ok,t73232_ok]
  decide +kernel
def t40910 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40910_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,4,0,5,0] [] [] t40910 = true := by
  decide +kernel
def t40909 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40909_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,4,0,5,0] [8] [] t40909 = true := by
  decide +kernel
def t40908 : CertTree := (.advance 1 3 t73228)
theorem t40908_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,0,5,8] [] [] t40908 = true := by
  dsimp only [t40908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73228_ok]
  decide +kernel
def t40907 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t40907_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,8,5,0] [] [] t40907 = true := by
  decide +kernel
def t40906 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t40906_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,4,0,5,0] [] [] t40906 = true := by
  decide +kernel
def t40905 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40905_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,4,0,5,0] [] [] t40905 = true := by
  decide +kernel
def t40904 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40904_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,4,0,5,0] [8] [] t40904 = true := by
  decide +kernel
def t40903 : CertTree := (.conflictDup 6 8 8 10)
theorem t40903_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,8,5,7] [] [] t40903 = true := by
  decide +kernel
def t40902 : CertTree := (.conflictDup 5 7 8 10)
theorem t40902_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,0,5,7] [] [] t40902 = true := by
  decide +kernel
def t40901 : CertTree := (.branch false t73224 [(2,t73225),(5,t73226),(7,t73227)])
theorem t40901_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,0,5,7] [] [] t40901 = true := by
  dsimp only [t40901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73224_ok,t73225_ok,t73226_ok,t73227_ok]
  decide +kernel
def t40900 : CertTree := (.dual 3 [(1,p 0x4c841c79a2948)] [])
theorem t40900_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,0,5,7] [] [] t40900 = true := by
  decide +kernel
def t40899 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t40899_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,0,5,7] [8] [] t40899 = true := by
  decide +kernel
def t40898 : CertTree := (.branch false t73220 [(2,t73221),(4,t73222),(5,t73223)])
theorem t40898_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,7,5,8] [] [] t40898 = true := by
  dsimp only [t40898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73220_ok,t73221_ok,t73222_ok,t73223_ok]
  decide +kernel
def t40897 : CertTree := (.conflictDup 5 7 7 9)
theorem t40897_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,7,5,0] [] [] t40897 = true := by
  decide +kernel
def t40896 : CertTree := (.branch false t73216 [(2,t73217),(5,t73218),(9,t73219)])
theorem t40896_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,7,5,0] [] [] t40896 = true := by
  dsimp only [t40896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73216_ok,t73217_ok,t73218_ok,t73219_ok]
  decide +kernel
def t40895 : CertTree := (.conflictDup 1 4 6 9)
theorem t40895_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,7,5,0] [] [] t40895 = true := by
  decide +kernel
def t40894 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t40894_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,7,5,0] [8] [] t40894 = true := by
  decide +kernel
def t40893 : CertTree := (.branch false t73212 [(2,t73213),(4,t73214),(7,t73215)])
theorem t40893_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,0,5,8] [] [] t40893 = true := by
  dsimp only [t40893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73212_ok,t73213_ok,t73214_ok,t73215_ok]
  decide +kernel
def t40892 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40892_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,8,5,0] [] [] t40892 = true := by
  decide +kernel
def t40891 : CertTree := (.branch false t73208 [(2,t73209),(7,t73210),(9,t73211)])
theorem t40891_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,4,0,5,0] [] [] t40891 = true := by
  dsimp only [t40891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73208_ok,t73209_ok,t73210_ok,t73211_ok]
  decide +kernel
def t40890 : CertTree := (.conflictDup 0 3 5 7)
theorem t40890_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,4,0,5,0] [] [] t40890 = true := by
  decide +kernel
def t40889 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t40889_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,4,0,5,0] [8] [] t40889 = true := by
  decide +kernel
def t40888 : CertTree := (.conflictDup 3 5 8 10)
theorem t40888_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,0,5,8] [] [] t40888 = true := by
  decide +kernel
def t40887 : CertTree := (.conflictDup 3 5 7 9)
theorem t40887_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,8,5,0] [] [] t40887 = true := by
  decide +kernel
def t40886 : CertTree := (.branch false t73204 [(2,t73205),(7,t73206),(9,t73207)])
theorem t40886_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,4,0,5,0] [] [] t40886 = true := by
  dsimp only [t40886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73204_ok,t73205_ok,t73206_ok,t73207_ok]
  decide +kernel
def t40885 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40885_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,4,0,5,0] [] [] t40885 = true := by
  decide +kernel
def t40884 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40884_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,4,0,5,0] [8] [] t40884 = true := by
  decide +kernel
def t19649 : CertTree := (.branch false t40954 [(2,t40955),(3,t40956),(4,t40957),(5,t40958)])
theorem t19649_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,6,5,7] [] [] t19649 = true := by
  dsimp only [t19649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40954_ok,t40955_ok,t40956_ok,t40957_ok,t40958_ok]
  decide +kernel
def t19648 : CertTree := (.conflictDup 5 7 7 9)
theorem t19648_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,6,5,0] [] [] t19648 = true := by
  decide +kernel
def t19647 : CertTree := (.branch false t40949 [(2,t40950),(3,t40951),(5,t40952),(9,t40953)])
theorem t19647_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,6,5,0] [] [] t19647 = true := by
  dsimp only [t19647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40949_ok,t40950_ok,t40951_ok,t40952_ok,t40953_ok]
  decide +kernel
def t19646 : CertTree := (.branch false t40944 [(2,t40945),(4,t40946),(5,t40947),(9,t40948)])
theorem t19646_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,6,5,0] [] [] t19646 = true := by
  dsimp only [t19646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40944_ok,t40945_ok,t40946_ok,t40947_ok,t40948_ok]
  decide +kernel
def t19645 : CertTree := (.conflictDup 0 3 6 8)
theorem t19645_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,6,5,0] [] [] t19645 = true := by
  decide +kernel
def t19644 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t19644_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,6,5,0] [7] [] t19644 = true := by
  decide +kernel
def t19643 : CertTree := (.branch false t40939 [(2,t40940),(3,t40941),(4,t40942),(7,t40943)])
theorem t19643_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,0,5,7] [] [] t19643 = true := by
  dsimp only [t19643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40939_ok,t40940_ok,t40941_ok,t40942_ok,t40943_ok]
  decide +kernel
def t19642 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19642_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,7,5,0] [] [] t19642 = true := by
  decide +kernel
def t19641 : CertTree := (.branch false t40934 [(2,t40935),(3,t40936),(7,t40937),(9,t40938)])
theorem t19641_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,4,0,5,0] [] [] t19641 = true := by
  dsimp only [t19641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40934_ok,t40935_ok,t40936_ok,t40937_ok,t40938_ok]
  decide +kernel
def t19640 : CertTree := (.branch false t40929 [(2,t40930),(4,t40931),(7,t40932),(9,t40933)])
theorem t19640_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,4,0,5,0] [] [] t19640 = true := by
  dsimp only [t19640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40929_ok,t40930_ok,t40931_ok,t40932_ok,t40933_ok]
  decide +kernel
def t19639 : CertTree := (.conflictDup 0 3 5 7)
theorem t19639_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,4,0,5,0] [] [] t19639 = true := by
  decide +kernel
def t19638 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19638_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,4,0,5,0] [7] [] t19638 = true := by
  decide +kernel
def t19637 : CertTree := (.branch false t40924 [(2,t40925),(3,t40926),(5,t40927),(7,t40928)])
theorem t19637_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,0,5,7] [] [] t19637 = true := by
  dsimp only [t19637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40924_ok,t40925_ok,t40926_ok,t40927_ok,t40928_ok]
  decide +kernel
def t19636 : CertTree := (.branch false t40919 [(2,t40920),(3,t40921),(5,t40922),(9,t40923)])
theorem t19636_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,7,5,0] [] [] t19636 = true := by
  dsimp only [t19636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40919_ok,t40920_ok,t40921_ok,t40922_ok,t40923_ok]
  decide +kernel
def t19635 : CertTree := (.branch false t40914 [(2,t40915),(3,t40916),(7,t40917),(9,t40918)])
theorem t19635_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,4,0,5,0] [] [] t19635 = true := by
  dsimp only [t19635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40914_ok,t40915_ok,t40916_ok,t40917_ok,t40918_ok]
  decide +kernel
def t19634 : CertTree := (.branch false t40909 [(2,t40910),(5,t40911),(7,t40912),(9,t40913)])
theorem t19634_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,4,0,5,0] [] [] t19634 = true := by
  dsimp only [t19634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40909_ok,t40910_ok,t40911_ok,t40912_ok,t40913_ok]
  decide +kernel
def t19633 : CertTree := (.branch false t40904 [(3,t40905),(5,t40906),(7,t40907),(9,t40908)])
theorem t19633_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,4,0,5,0] [] [] t19633 = true := by
  dsimp only [t19633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40904_ok,t40905_ok,t40906_ok,t40907_ok,t40908_ok]
  decide +kernel
def t19632 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19632_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,0,5,0] [7] [] t19632 = true := by
  decide +kernel
def t19631 : CertTree := (.branch false t40899 [(2,t40900),(4,t40901),(5,t40902),(7,t40903)])
theorem t19631_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,0,5,7] [] [] t19631 = true := by
  dsimp only [t19631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40899_ok,t40900_ok,t40901_ok,t40902_ok,t40903_ok]
  decide +kernel
def t19630 : CertTree := (.branch false t40894 [(2,t40895),(4,t40896),(5,t40897),(9,t40898)])
theorem t19630_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,7,5,0] [] [] t19630 = true := by
  dsimp only [t19630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40894_ok,t40895_ok,t40896_ok,t40897_ok,t40898_ok]
  decide +kernel
def t19629 : CertTree := (.branch false t40889 [(2,t40890),(4,t40891),(7,t40892),(9,t40893)])
theorem t19629_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,4,0,5,0] [] [] t19629 = true := by
  dsimp only [t19629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40889_ok,t40890_ok,t40891_ok,t40892_ok,t40893_ok]
  decide +kernel
def t19628 : CertTree := (.branch false t40884 [(2,t40885),(5,t40886),(7,t40887),(9,t40888)])
theorem t19628_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,4,0,5,0] [] [] t19628 = true := by
  dsimp only [t19628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40884_ok,t40885_ok,t40886_ok,t40887_ok,t40888_ok]
  decide +kernel
def t19627 : CertTree := (.dual 8 [(1,p 0x54a524a90838f3452902946),(1,p 0xa94a49121071e314a),(2,p 0x529421081a294a),(1,p 0x5294)] [])
theorem t19627_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,4,0,5,0] [] [] t19627 = true := by
  decide +kernel
def t19626 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19626_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,0,5,0] [7] [] t19626 = true := by
  decide +kernel
def t7078 : CertTree := (.branch false t19644 [(2,t19645),(3,t19646),(4,t19647),(5,t19648),(9,t19649)])
theorem t7078_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,6,5,0] [] [] t7078 = true := by
  dsimp only [t7078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19644_ok,t19645_ok,t19646_ok,t19647_ok,t19648_ok,t19649_ok]
  decide +kernel
def t7077 : CertTree := (.branch false t19638 [(2,t19639),(3,t19640),(4,t19641),(7,t19642),(9,t19643)])
theorem t7077_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,4,0,5,0] [] [] t7077 = true := by
  dsimp only [t7077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19638_ok,t19639_ok,t19640_ok,t19641_ok,t19642_ok,t19643_ok]
  decide +kernel
def t7076 : CertTree := (.branch false t19632 [(2,t19633),(3,t19634),(5,t19635),(7,t19636),(9,t19637)])
theorem t7076_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,4,0,5,0] [] [] t7076 = true := by
  dsimp only [t7076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19632_ok,t19633_ok,t19634_ok,t19635_ok,t19636_ok,t19637_ok]
  decide +kernel
def t7075 : CertTree := (.branch false t19626 [(2,t19627),(4,t19628),(5,t19629),(7,t19630),(9,t19631)])
theorem t7075_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,4,0,5,0] [] [] t7075 = true := by
  dsimp only [t7075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19626_ok,t19627_ok,t19628_ok,t19629_ok,t19630_ok,t19631_ok]
  decide +kernel
end Pure11L72
