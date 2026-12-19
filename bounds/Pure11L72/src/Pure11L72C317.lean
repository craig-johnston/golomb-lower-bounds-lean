import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219125 : CertTree := (.conflictDup 4 6 7 9)
theorem t219125_ok : checkTreeNode 11 72 14 [5,7,0,1,9,8,3,13,4,2] [] [] t219125 = true := by
  decide +kernel
def t219124 : CertTree := (.conflictDup 1 3 4 7)
theorem t219124_ok : checkTreeNode 11 72 14 [5,7,13,1,9,8,3,0,4,2] [] [] t219124 = true := by
  decide +kernel
def t219123 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219123_ok : checkTreeNode 11 72 14 [5,7,0,1,9,8,3,0,4,2] [13] [] t219123 = true := by
  decide +kernel
def t219122 : CertTree := (.conflictDup 1 4 7 9)
theorem t219122_ok : checkTreeNode 11 72 14 [5,7,9,1,0,8,3,13,4,2] [] [] t219122 = true := by
  decide +kernel
def t219121 : CertTree := (.conflictDup 0 3 4 6)
theorem t219121_ok : checkTreeNode 11 72 14 [5,7,9,1,13,8,3,0,4,2] [] [] t219121 = true := by
  decide +kernel
def t219120 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219120_ok : checkTreeNode 11 72 14 [5,7,9,1,0,8,3,0,4,2] [13] [] t219120 = true := by
  decide +kernel
def t219119 : CertTree := (.conflictDup 0 4 7 10)
theorem t219119_ok : checkTreeNode 11 72 14 [6,4,11,1,0,5,3,13,7,2] [] [] t219119 = true := by
  decide +kernel
def t219118 : CertTree := (.conflictDup 0 3 4 7)
theorem t219118_ok : checkTreeNode 11 72 14 [6,4,11,1,13,5,3,0,7,2] [] [] t219118 = true := by
  decide +kernel
def t219117 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219117_ok : checkTreeNode 11 72 14 [6,4,11,1,0,5,3,0,7,2] [13] [] t219117 = true := by
  decide +kernel
def t219116 : CertTree := (.conflictDup 4 7 7 10)
theorem t219116_ok : checkTreeNode 11 72 14 [5,4,0,1,11,7,3,13,6,2] [] [] t219116 = true := by
  decide +kernel
def t219115 : CertTree := (.conflictDup 1 4 4 6)
theorem t219115_ok : checkTreeNode 11 72 14 [5,4,13,1,11,7,3,0,6,2] [] [] t219115 = true := by
  decide +kernel
def t219114 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219114_ok : checkTreeNode 11 72 14 [5,4,0,1,11,7,3,0,6,2] [13] [] t219114 = true := by
  decide +kernel
def t219113 : CertTree := (.conflictDup 0 4 7 10)
theorem t219113_ok : checkTreeNode 11 72 14 [5,4,11,1,0,7,3,13,6,2] [] [] t219113 = true := by
  decide +kernel
def t219112 : CertTree := (.conflictDup 0 3 4 6)
theorem t219112_ok : checkTreeNode 11 72 14 [5,4,11,1,13,7,3,0,6,2] [] [] t219112 = true := by
  decide +kernel
def t219111 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219111_ok : checkTreeNode 11 72 14 [5,4,11,1,0,7,3,0,6,2] [13] [] t219111 = true := by
  decide +kernel
def t205544 : CertTree := (.branch false t219123 [(2,t219124),(7,t219125)])
theorem t205544_ok : checkTreeNode 11 72 13 [5,7,0,1,9,8,3,0,4,2] [] [] t205544 = true := by
  dsimp only [t205544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219123_ok,t219124_ok,t219125_ok]
  decide +kernel
def t205543 : CertTree := (.branch false t219120 [(4,t219121),(7,t219122)])
theorem t205543_ok : checkTreeNode 11 72 13 [5,7,9,1,0,8,3,0,4,2] [] [] t205543 = true := by
  dsimp only [t205543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219120_ok,t219121_ok,t219122_ok]
  decide +kernel
def t205542 : CertTree := (.conflictDup 3 6 6 10)
theorem t205542_ok : checkTreeNode 11 72 13 [6,4,0,1,8,12,3,11,5,2] [] [] t205542 = true := by
  decide +kernel
def t205541 : CertTree := (.conflictDup 1 3 7 9)
theorem t205541_ok : checkTreeNode 11 72 13 [6,4,12,1,8,0,3,11,5,2] [] [] t205541 = true := by
  decide +kernel
def t205540 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205540_ok : checkTreeNode 11 72 13 [6,4,0,1,8,0,3,11,5,2] [12] [] t205540 = true := by
  decide +kernel
def t205539 : CertTree := (.conflictDup 4 6 7 10)
theorem t205539_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,3,12,5,2] [] [] t205539 = true := by
  decide +kernel
def t205538 : CertTree := (.conflictDup 0 3 4 7)
theorem t205538_ok : checkTreeNode 11 72 13 [6,4,12,1,8,11,3,0,5,2] [] [] t205538 = true := by
  decide +kernel
def t205537 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205537_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,3,0,5,2] [12] [] t205537 = true := by
  decide +kernel
def t205536 : CertTree := (.branch false t219117 [(4,t219118),(7,t219119)])
theorem t205536_ok : checkTreeNode 11 72 13 [6,4,11,1,0,5,3,0,7,2] [] [] t205536 = true := by
  dsimp only [t205536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219117_ok,t219118_ok,t219119_ok]
  decide +kernel
def t205535 : CertTree := (.branch false t219114 [(2,t219115),(7,t219116)])
theorem t205535_ok : checkTreeNode 11 72 13 [5,4,0,1,11,7,3,0,6,2] [] [] t205535 = true := by
  dsimp only [t205535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219114_ok,t219115_ok,t219116_ok]
  decide +kernel
def t205534 : CertTree := (.branch false t219111 [(4,t219112),(7,t219113)])
theorem t205534_ok : checkTreeNode 11 72 13 [5,4,11,1,0,7,3,0,6,2] [] [] t205534 = true := by
  dsimp only [t205534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219111_ok,t219112_ok,t219113_ok]
  decide +kernel
def t205533 : CertTree := (.conflictDup 4 7 7 10)
theorem t205533_ok : checkTreeNode 11 72 13 [5,4,0,1,6,12,3,11,8,2] [] [] t205533 = true := by
  decide +kernel
def t205532 : CertTree := (.conflictDup 0 3 7 10)
theorem t205532_ok : checkTreeNode 11 72 13 [5,4,12,1,6,0,3,11,8,2] [] [] t205532 = true := by
  decide +kernel
def t205531 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205531_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,3,11,8,2] [12] [] t205531 = true := by
  decide +kernel
def t205530 : CertTree := (.conflictDup 4 7 7 9)
theorem t205530_ok : checkTreeNode 11 72 13 [5,4,0,1,6,11,3,12,8,2] [] [] t205530 = true := by
  decide +kernel
def t205529 : CertTree := (.conflictDup 1 4 4 6)
theorem t205529_ok : checkTreeNode 11 72 13 [5,4,12,1,6,11,3,0,8,2] [] [] t205529 = true := by
  decide +kernel
def t205528 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205528_ok : checkTreeNode 11 72 13 [5,4,0,1,6,11,3,0,8,2] [12] [] t205528 = true := by
  decide +kernel
def t180567 : CertTree := (.conflictDup 4 6 7 10)
theorem t180567_ok : checkTreeNode 11 72 12 [5,9,0,1,7,10,3,11,4,2] [] [] t180567 = true := by
  decide +kernel
def t180566 : CertTree := (.conflictDup 1 3 4 7)
theorem t180566_ok : checkTreeNode 11 72 12 [5,9,11,1,7,10,3,0,4,2] [] [] t180566 = true := by
  decide +kernel
def t180565 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180565_ok : checkTreeNode 11 72 12 [5,9,0,1,7,10,3,0,4,2] [11] [] t180565 = true := by
  decide +kernel
def t180564 : CertTree := (.conflictDup 1 3 7 10)
theorem t180564_ok : checkTreeNode 11 72 12 [5,10,7,1,0,9,3,11,4,2] [] [] t180564 = true := by
  decide +kernel
def t180563 : CertTree := (.conflictDup 3 5 5 7)
theorem t180563_ok : checkTreeNode 11 72 12 [5,10,7,1,11,9,3,0,4,2] [] [] t180563 = true := by
  decide +kernel
def t180562 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180562_ok : checkTreeNode 11 72 12 [5,10,7,1,0,9,3,0,4,2] [11] [] t180562 = true := by
  decide +kernel
def t180561 : CertTree := (.conflictDup 1 4 7 10)
theorem t180561_ok : checkTreeNode 11 72 12 [5,9,7,1,0,10,3,11,4,2] [] [] t180561 = true := by
  decide +kernel
def t180560 : CertTree := (.conflictDup 0 3 4 6)
theorem t180560_ok : checkTreeNode 11 72 12 [5,9,7,1,11,10,3,0,4,2] [] [] t180560 = true := by
  decide +kernel
def t180559 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180559_ok : checkTreeNode 11 72 12 [5,9,7,1,0,10,3,0,4,2] [11] [] t180559 = true := by
  decide +kernel
def t180558 : CertTree := (.advance 0 2 t205544)
theorem t180558_ok : checkTreeNode 11 72 12 [5,7,0,1,9,8,3,0,4,2] [] [] t180558 = true := by
  dsimp only [t180558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205544_ok]
  decide +kernel
def t180557 : CertTree := (.advance 0 2 t205543)
theorem t180557_ok : checkTreeNode 11 72 12 [5,7,9,1,0,8,3,0,4,2] [] [] t180557 = true := by
  dsimp only [t180557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205543_ok]
  decide +kernel
def t180556 : CertTree := (.conflictDup 5 7 7 9)
theorem t180556_ok : checkTreeNode 11 72 12 [5,7,0,1,8,11,3,10,4,2] [] [] t180556 = true := by
  decide +kernel
def t180555 : CertTree := (.conflictDup 1 4 6 10)
theorem t180555_ok : checkTreeNode 11 72 12 [5,7,11,1,8,0,3,10,4,2] [] [] t180555 = true := by
  decide +kernel
def t180554 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180554_ok : checkTreeNode 11 72 12 [5,7,0,1,8,0,3,10,4,2] [11] [] t180554 = true := by
  decide +kernel
def t180553 : CertTree := (.conflictDup 4 6 6 9)
theorem t180553_ok : checkTreeNode 11 72 12 [5,7,0,1,8,10,3,11,4,2] [] [] t180553 = true := by
  decide +kernel
def t180552 : CertTree := (.conflictDup 1 3 4 6)
theorem t180552_ok : checkTreeNode 11 72 12 [5,7,11,1,8,10,3,0,4,2] [] [] t180552 = true := by
  decide +kernel
def t180551 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180551_ok : checkTreeNode 11 72 12 [5,7,0,1,8,10,3,0,4,2] [11] [] t180551 = true := by
  decide +kernel
def t180550 : CertTree := (.conflictDup 1 3 7 9)
theorem t180550_ok : checkTreeNode 11 72 12 [5,7,8,1,0,10,3,11,4,2] [] [] t180550 = true := by
  decide +kernel
def t180549 : CertTree := (.conflictDup 0 4 4 6)
theorem t180549_ok : checkTreeNode 11 72 12 [5,7,8,1,11,10,3,0,4,2] [] [] t180549 = true := by
  decide +kernel
def t180548 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180548_ok : checkTreeNode 11 72 12 [5,7,8,1,0,10,3,0,4,2] [11] [] t180548 = true := by
  decide +kernel
def t180547 : CertTree := (.branch false t205540 [(2,t205541),(5,t205542)])
theorem t180547_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,3,11,5,2] [] [] t180547 = true := by
  dsimp only [t180547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205540_ok,t205541_ok,t205542_ok]
  decide +kernel
def t180546 : CertTree := (.branch false t205537 [(2,t205538),(7,t205539)])
theorem t180546_ok : checkTreeNode 11 72 12 [6,4,0,1,8,11,3,0,5,2] [] [] t180546 = true := by
  dsimp only [t180546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205537_ok,t205538_ok,t205539_ok]
  decide +kernel
def t180545 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180545_ok : checkTreeNode 11 72 12 [6,4,11,1,8,0,3,0,5,2] [] [] t180545 = true := by
  decide +kernel
def t180544 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180544_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,3,0,5,2] [11] [] t180544 = true := by
  decide +kernel
def t180543 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180543_ok : checkTreeNode 11 72 12 [6,4,0,1,0,5,3,11,7,2] [] [] t180543 = true := by
  decide +kernel
def t180542 : CertTree := (.dual 9997 [(141,p 0x15290714830a41452083c718838c2),(422,p 0x15290714830a41452083c718830c2),(141,p 0x15290714830841442083c718830c2)] [])
theorem t180542_ok : checkTreeNode 11 72 12 [6,4,0,1,11,5,3,0,7,2] [] [] t180542 = true := by
  decide +kernel
def t180541 : CertTree := (.advance 2 4 t205536)
theorem t180541_ok : checkTreeNode 11 72 12 [6,4,11,1,0,5,3,0,7,2] [] [] t180541 = true := by
  dsimp only [t180541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205536_ok]
  decide +kernel
def t180540 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180540_ok : checkTreeNode 11 72 12 [6,4,0,1,0,5,3,0,7,2] [11] [] t180540 = true := by
  decide +kernel
def t180539 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t180539_ok : checkTreeNode 11 72 12 [5,4,0,1,0,7,3,11,6,2] [] [] t180539 = true := by
  decide +kernel
def t180538 : CertTree := (.advance 3 5 t205535)
theorem t180538_ok : checkTreeNode 11 72 12 [5,4,0,1,11,7,3,0,6,2] [] [] t180538 = true := by
  dsimp only [t180538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205535_ok]
  decide +kernel
def t180537 : CertTree := (.advance 2 4 t205534)
theorem t180537_ok : checkTreeNode 11 72 12 [5,4,11,1,0,7,3,0,6,2] [] [] t180537 = true := by
  dsimp only [t180537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205534_ok]
  decide +kernel
def t180536 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180536_ok : checkTreeNode 11 72 12 [5,4,0,1,0,7,3,0,6,2] [11] [] t180536 = true := by
  decide +kernel
def t180535 : CertTree := (.branch false t205531 [(2,t205532),(5,t205533)])
theorem t180535_ok : checkTreeNode 11 72 12 [5,4,0,1,6,0,3,11,8,2] [] [] t180535 = true := by
  dsimp only [t180535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205531_ok,t205532_ok,t205533_ok]
  decide +kernel
def t180534 : CertTree := (.branch false t205528 [(2,t205529),(7,t205530)])
theorem t180534_ok : checkTreeNode 11 72 12 [5,4,0,1,6,11,3,0,8,2] [] [] t180534 = true := by
  dsimp only [t180534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205528_ok,t205529_ok,t205530_ok]
  decide +kernel
def t180533 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180533_ok : checkTreeNode 11 72 12 [5,4,11,1,6,0,3,0,8,2] [] [] t180533 = true := by
  decide +kernel
def t180532 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180532_ok : checkTreeNode 11 72 12 [5,4,0,1,6,0,3,0,8,2] [11] [] t180532 = true := by
  decide +kernel
def t146898 : CertTree := (.conflictDup 0 2 7 9)
theorem t146898_ok : checkTreeNode 11 72 11 [5,9,0,1,7,0,3,10,4,2] [] [] t146898 = true := by
  decide +kernel
def t146897 : CertTree := (.branch false t180565 [(2,t180566),(7,t180567)])
theorem t146897_ok : checkTreeNode 11 72 11 [5,9,0,1,7,10,3,0,4,2] [] [] t146897 = true := by
  dsimp only [t146897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180565_ok,t180566_ok,t180567_ok]
  decide +kernel
def t146896 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t146896_ok : checkTreeNode 11 72 11 [5,9,10,1,7,0,3,0,4,2] [] [] t146896 = true := by
  decide +kernel
def t146895 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146895_ok : checkTreeNode 11 72 11 [5,9,0,1,7,0,3,0,4,2] [10] [] t146895 = true := by
  decide +kernel
def t146894 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t146894_ok : checkTreeNode 11 72 11 [5,0,7,1,0,9,3,10,4,2] [] [] t146894 = true := by
  decide +kernel
def t146893 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146893_ok : checkTreeNode 11 72 11 [5,0,7,1,10,9,3,0,4,2] [] [] t146893 = true := by
  decide +kernel
def t146892 : CertTree := (.branch false t180562 [(4,t180563),(7,t180564)])
theorem t146892_ok : checkTreeNode 11 72 11 [5,10,7,1,0,9,3,0,4,2] [] [] t146892 = true := by
  dsimp only [t146892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180562_ok,t180563_ok,t180564_ok]
  decide +kernel
def t146891 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146891_ok : checkTreeNode 11 72 11 [5,0,7,1,0,9,3,0,4,2] [10] [] t146891 = true := by
  decide +kernel
def t146890 : CertTree := (.conflictDup 1 3 7 10)
theorem t146890_ok : checkTreeNode 11 72 11 [5,9,7,1,0,0,3,10,4,2] [] [] t146890 = true := by
  decide +kernel
def t146889 : CertTree := (.branch false t180559 [(4,t180560),(7,t180561)])
theorem t146889_ok : checkTreeNode 11 72 11 [5,9,7,1,0,10,3,0,4,2] [] [] t146889 = true := by
  dsimp only [t146889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180559_ok,t180560_ok,t180561_ok]
  decide +kernel
def t146888 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t146888_ok : checkTreeNode 11 72 11 [5,9,7,1,10,0,3,0,4,2] [] [] t146888 = true := by
  decide +kernel
def t146887 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146887_ok : checkTreeNode 11 72 11 [5,9,7,1,0,0,3,0,4,2] [10] [] t146887 = true := by
  decide +kernel
def t146886 : CertTree := (.advance 5 7 t180558)
theorem t146886_ok : checkTreeNode 11 72 11 [5,7,0,1,9,8,3,0,4,2] [] [] t146886 = true := by
  dsimp only [t146886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180558_ok]
  decide +kernel
def t146885 : CertTree := (.advance 5 7 t180557)
theorem t146885_ok : checkTreeNode 11 72 11 [5,7,9,1,0,8,3,0,4,2] [] [] t146885 = true := by
  dsimp only [t146885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180557_ok]
  decide +kernel
def t146884 : CertTree := (.branch false t180554 [(2,t180555),(5,t180556)])
theorem t146884_ok : checkTreeNode 11 72 11 [5,7,0,1,8,0,3,10,4,2] [] [] t146884 = true := by
  dsimp only [t146884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180554_ok,t180555_ok,t180556_ok]
  decide +kernel
def t146883 : CertTree := (.branch false t180551 [(2,t180552),(7,t180553)])
theorem t146883_ok : checkTreeNode 11 72 11 [5,7,0,1,8,10,3,0,4,2] [] [] t146883 = true := by
  dsimp only [t146883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180551_ok,t180552_ok,t180553_ok]
  decide +kernel
def t146882 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t146882_ok : checkTreeNode 11 72 11 [5,7,10,1,8,0,3,0,4,2] [] [] t146882 = true := by
  decide +kernel
def t146881 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146881_ok : checkTreeNode 11 72 11 [5,7,0,1,8,0,3,0,4,2] [10] [] t146881 = true := by
  decide +kernel
def t146880 : CertTree := (.conflictDup 1 4 7 10)
theorem t146880_ok : checkTreeNode 11 72 11 [5,7,8,1,0,0,3,10,4,2] [] [] t146880 = true := by
  decide +kernel
def t146879 : CertTree := (.branch false t180548 [(4,t180549),(7,t180550)])
theorem t146879_ok : checkTreeNode 11 72 11 [5,7,8,1,0,10,3,0,4,2] [] [] t146879 = true := by
  dsimp only [t146879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180548_ok,t180549_ok,t180550_ok]
  decide +kernel
def t146878 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t146878_ok : checkTreeNode 11 72 11 [5,7,8,1,10,0,3,0,4,2] [] [] t146878 = true := by
  decide +kernel
def t146877 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t146877_ok : checkTreeNode 11 72 11 [5,7,8,1,0,0,3,0,4,2] [10] [] t146877 = true := by
  decide +kernel
def t146876 : CertTree := (.branch false t180544 [(2,t180545),(5,t180546),(7,t180547)])
theorem t146876_ok : checkTreeNode 11 72 11 [6,4,0,1,8,0,3,0,5,2] [] [] t146876 = true := by
  dsimp only [t146876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180544_ok,t180545_ok,t180546_ok,t180547_ok]
  decide +kernel
def t146875 : CertTree := (.branch false t180540 [(2,t180541),(4,t180542),(7,t180543)])
theorem t146875_ok : checkTreeNode 11 72 11 [6,4,0,1,0,5,3,0,7,2] [] [] t146875 = true := by
  dsimp only [t146875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180540_ok,t180541_ok,t180542_ok,t180543_ok]
  decide +kernel
def t146874 : CertTree := (.branch false t180536 [(2,t180537),(4,t180538),(7,t180539)])
theorem t146874_ok : checkTreeNode 11 72 11 [5,4,0,1,0,7,3,0,6,2] [] [] t146874 = true := by
  dsimp only [t146874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180536_ok,t180537_ok,t180538_ok,t180539_ok]
  decide +kernel
def t146873 : CertTree := (.branch false t180532 [(2,t180533),(5,t180534),(7,t180535)])
theorem t146873_ok : checkTreeNode 11 72 11 [5,4,0,1,6,0,3,0,8,2] [] [] t146873 = true := by
  dsimp only [t146873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180532_ok,t180533_ok,t180534_ok,t180535_ok]
  decide +kernel
def t107676 : CertTree := (.conflictDup 0 2 7 9)
theorem t107676_ok : checkTreeNode 11 72 10 [5,8,0,1,0,7,3,9,4,2] [] [] t107676 = true := by
  decide +kernel
def t107675 : CertTree := (.conflictDup 3 5 5 7)
theorem t107675_ok : checkTreeNode 11 72 10 [5,8,0,1,9,7,3,0,4,2] [] [] t107675 = true := by
  decide +kernel
def t107674 : CertTree := (.conflictDup 2 4 5 7)
theorem t107674_ok : checkTreeNode 11 72 10 [5,8,9,1,0,7,3,0,4,2] [] [] t107674 = true := by
  decide +kernel
def t107673 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107673_ok : checkTreeNode 11 72 10 [5,8,0,1,0,7,3,0,4,2] [9] [] t107673 = true := by
  decide +kernel
def t107672 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t107672_ok : checkTreeNode 11 72 10 [5,0,0,1,7,0,3,9,4,2] [] [] t107672 = true := by
  decide +kernel
def t107671 : CertTree := (.dual 33 [(2,p 0x2a520e29061282894107962882),(1,p 0xa9483884187962882)] [])
theorem t107671_ok : checkTreeNode 11 72 10 [5,0,0,1,7,9,3,0,4,2] [] [] t107671 = true := by
  decide +kernel
def t107670 : CertTree := (.dual 6 [(1,p 0x1529071e398a1cc4122082)] [])
theorem t107670_ok : checkTreeNode 11 72 10 [5,0,9,1,7,0,3,0,4,2] [] [] t107670 = true := by
  decide +kernel
def t107669 : CertTree := (.branch false t146895 [(2,t146896),(5,t146897),(7,t146898)])
theorem t107669_ok : checkTreeNode 11 72 10 [5,9,0,1,7,0,3,0,4,2] [] [] t107669 = true := by
  dsimp only [t107669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146895_ok,t146896_ok,t146897_ok,t146898_ok]
  decide +kernel
def t107668 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107668_ok : checkTreeNode 11 72 10 [5,0,0,1,7,0,3,0,4,2] [9] [] t107668 = true := by
  decide +kernel
def t107667 : CertTree := (.dual 10004 [(556,p 0xa9e394818a3122082),(1111,p 0x79a314814a3122082)] [])
theorem t107667_ok : checkTreeNode 11 72 10 [5,0,7,1,0,0,3,9,4,2] [] [] t107667 = true := by
  decide +kernel
def t107666 : CertTree := (.branch false t146891 [(1,t146892),(4,t146893),(7,t146894)])
theorem t107666_ok : checkTreeNode 11 72 10 [5,0,7,1,0,9,3,0,4,2] [] [] t107666 = true := by
  dsimp only [t107666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146891_ok,t146892_ok,t146893_ok,t146894_ok]
  decide +kernel
def t107665 : CertTree := (.dual 20 [(1,p 0x2a520e4c7314398818c3162082),(1,p 0x2a520e3c7314398818c3162082),(1,p 0x1529071e318a18c4122082)] [])
theorem t107665_ok : checkTreeNode 11 72 10 [5,0,7,1,9,0,3,0,4,2] [] [] t107665 = true := by
  decide +kernel
def t107664 : CertTree := (.branch false t146887 [(4,t146888),(5,t146889),(7,t146890)])
theorem t107664_ok : checkTreeNode 11 72 10 [5,9,7,1,0,0,3,0,4,2] [] [] t107664 = true := by
  dsimp only [t107664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146887_ok,t146888_ok,t146889_ok,t146890_ok]
  decide +kernel
def t107663 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107663_ok : checkTreeNode 11 72 10 [5,0,7,1,0,0,3,0,4,2] [9] [] t107663 = true := by
  decide +kernel
def t107662 : CertTree := (.conflictDup 0 2 6 8)
theorem t107662_ok : checkTreeNode 11 72 10 [5,7,0,1,0,8,3,9,4,2] [] [] t107662 = true := by
  decide +kernel
def t107661 : CertTree := (.advance 3 5 t146886)
theorem t107661_ok : checkTreeNode 11 72 10 [5,7,0,1,9,8,3,0,4,2] [] [] t107661 = true := by
  dsimp only [t107661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146886_ok]
  decide +kernel
def t107660 : CertTree := (.advance 2 4 t146885)
theorem t107660_ok : checkTreeNode 11 72 10 [5,7,9,1,0,8,3,0,4,2] [] [] t107660 = true := by
  dsimp only [t107660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146885_ok]
  decide +kernel
def t107659 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107659_ok : checkTreeNode 11 72 10 [5,7,0,1,0,8,3,0,4,2] [9] [] t107659 = true := by
  decide +kernel
def t107658 : CertTree := (.branch false t146881 [(2,t146882),(5,t146883),(7,t146884)])
theorem t107658_ok : checkTreeNode 11 72 10 [5,7,0,1,8,0,3,0,4,2] [] [] t107658 = true := by
  dsimp only [t107658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146881_ok,t146882_ok,t146883_ok,t146884_ok]
  decide +kernel
def t107657 : CertTree := (.branch false t146877 [(4,t146878),(5,t146879),(7,t146880)])
theorem t107657_ok : checkTreeNode 11 72 10 [5,7,8,1,0,0,3,0,4,2] [] [] t107657 = true := by
  dsimp only [t107657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146877_ok,t146878_ok,t146879_ok,t146880_ok]
  decide +kernel
def t107656 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107656_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,3,9,5,2] [] [] t107656 = true := by
  decide +kernel
def t107655 : CertTree := (.conflictDup 0 2 3 5)
theorem t107655_ok : checkTreeNode 11 72 10 [6,4,0,1,9,8,3,0,5,2] [] [] t107655 = true := by
  decide +kernel
def t107654 : CertTree := (.conflictDup 0 2 2 4)
theorem t107654_ok : checkTreeNode 11 72 10 [6,4,9,1,0,8,3,0,5,2] [] [] t107654 = true := by
  decide +kernel
def t107653 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107653_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,3,0,5,2] [9] [] t107653 = true := by
  decide +kernel
def t107652 : CertTree := (.advance 0 2 t146876)
theorem t107652_ok : checkTreeNode 11 72 10 [6,4,0,1,8,0,3,0,5,2] [] [] t107652 = true := by
  dsimp only [t107652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146876_ok]
  decide +kernel
def t107651 : CertTree := (.advance 0 2 t146875)
theorem t107651_ok : checkTreeNode 11 72 10 [6,4,0,1,0,5,3,0,7,2] [] [] t107651 = true := by
  dsimp only [t107651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146875_ok]
  decide +kernel
def t107650 : CertTree := (.advance 5 7 t146874)
theorem t107650_ok : checkTreeNode 11 72 10 [5,4,0,1,0,7,3,0,6,2] [] [] t107650 = true := by
  dsimp only [t107650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146874_ok]
  decide +kernel
def t107649 : CertTree := (.advance 8 10 t146873)
theorem t107649_ok : checkTreeNode 11 72 10 [5,4,0,1,6,0,3,0,8,2] [] [] t107649 = true := by
  dsimp only [t107649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146873_ok]
  decide +kernel
def t68276 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68276_ok : checkTreeNode 11 72 9 [5,0,0,1,0,7,3,8,4,2] [] [] t68276 = true := by
  decide +kernel
def t68275 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t68275_ok : checkTreeNode 11 72 9 [5,0,0,1,8,7,3,0,4,2] [] [] t68275 = true := by
  decide +kernel
def t68274 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39481ca3122082),(3,p 0x1084)] [])
theorem t68274_ok : checkTreeNode 11 72 9 [5,0,8,1,0,7,3,0,4,2] [] [] t68274 = true := by
  decide +kernel
def t68273 : CertTree := (.branch false t107673 [(2,t107674),(4,t107675),(7,t107676)])
theorem t68273_ok : checkTreeNode 11 72 9 [5,8,0,1,0,7,3,0,4,2] [] [] t68273 = true := by
  dsimp only [t68273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107673_ok,t107674_ok,t107675_ok,t107676_ok]
  decide +kernel
def t68272 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t68272_ok : checkTreeNode 11 72 9 [5,0,0,1,0,7,3,0,4,2] [8] [] t68272 = true := by
  decide +kernel
def t68271 : CertTree := (.branch false t107668 [(1,t107669),(2,t107670),(5,t107671),(7,t107672)])
theorem t68271_ok : checkTreeNode 11 72 9 [5,0,0,1,7,0,3,0,4,2] [] [] t68271 = true := by
  dsimp only [t68271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107668_ok,t107669_ok,t107670_ok,t107671_ok,t107672_ok]
  decide +kernel
def t68270 : CertTree := (.branch false t107663 [(1,t107664),(4,t107665),(5,t107666),(7,t107667)])
theorem t68270_ok : checkTreeNode 11 72 9 [5,0,7,1,0,0,3,0,4,2] [] [] t68270 = true := by
  dsimp only [t68270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107663_ok,t107664_ok,t107665_ok,t107666_ok,t107667_ok]
  decide +kernel
def t68269 : CertTree := (.conflictDup 0 2 7 9)
theorem t68269_ok : checkTreeNode 11 72 9 [5,7,0,1,0,0,3,8,4,2] [] [] t68269 = true := by
  decide +kernel
def t68268 : CertTree := (.branch false t107659 [(2,t107660),(4,t107661),(7,t107662)])
theorem t68268_ok : checkTreeNode 11 72 9 [5,7,0,1,0,8,3,0,4,2] [] [] t68268 = true := by
  dsimp only [t68268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107659_ok,t107660_ok,t107661_ok,t107662_ok]
  decide +kernel
def t68267 : CertTree := (.advance 3 5 t107658)
theorem t68267_ok : checkTreeNode 11 72 9 [5,7,0,1,8,0,3,0,4,2] [] [] t68267 = true := by
  dsimp only [t68267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107658_ok]
  decide +kernel
def t68266 : CertTree := (.advance 2 4 t107657)
theorem t68266_ok : checkTreeNode 11 72 9 [5,7,8,1,0,0,3,0,4,2] [] [] t68266 = true := by
  dsimp only [t68266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107657_ok]
  decide +kernel
def t68265 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68265_ok : checkTreeNode 11 72 9 [5,7,0,1,0,0,3,0,4,2] [8] [] t68265 = true := by
  decide +kernel
def t68264 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t68264_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,3,8,5,2] [] [] t68264 = true := by
  decide +kernel
def t68263 : CertTree := (.branch false t107653 [(2,t107654),(4,t107655),(7,t107656)])
theorem t68263_ok : checkTreeNode 11 72 9 [6,4,0,1,0,8,3,0,5,2] [] [] t68263 = true := by
  dsimp only [t68263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107653_ok,t107654_ok,t107655_ok,t107656_ok]
  decide +kernel
def t68262 : CertTree := (.advance 3 5 t107652)
theorem t68262_ok : checkTreeNode 11 72 9 [6,4,0,1,8,0,3,0,5,2] [] [] t68262 = true := by
  dsimp only [t68262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107652_ok]
  decide +kernel
def t68261 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t68261_ok : checkTreeNode 11 72 9 [6,4,8,1,0,0,3,0,5,2] [] [] t68261 = true := by
  decide +kernel
def t68260 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68260_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,3,0,5,2] [8] [] t68260 = true := by
  decide +kernel
def t68259 : CertTree := (.advance 8 10 t107651)
theorem t68259_ok : checkTreeNode 11 72 9 [6,4,0,1,0,5,3,0,7,2] [] [] t68259 = true := by
  dsimp only [t68259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107651_ok]
  decide +kernel
def t68258 : CertTree := (.advance 0 2 t107650)
theorem t68258_ok : checkTreeNode 11 72 9 [5,4,0,1,0,7,3,0,6,2] [] [] t68258 = true := by
  dsimp only [t68258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107650_ok]
  decide +kernel
def t68257 : CertTree := (.advance 0 2 t107649)
theorem t68257_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,3,0,8,2] [] [] t68257 = true := by
  dsimp only [t68257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107649_ok]
  decide +kernel
def t68256 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68256_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,3,8,0,2] [] [] t68256 = true := by
  decide +kernel
def t68255 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t68255_ok : checkTreeNode 11 72 9 [5,4,0,1,6,8,3,0,0,2] [] [] t68255 = true := by
  decide +kernel
def t68254 : CertTree := (.conflictDup 0 2 2 4)
theorem t68254_ok : checkTreeNode 11 72 9 [5,4,8,1,6,0,3,0,0,2] [] [] t68254 = true := by
  decide +kernel
def t68253 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t68253_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,3,0,0,2] [8] [] t68253 = true := by
  decide +kernel
def t36677 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36677_ok : checkTreeNode 11 72 8 [5,0,0,1,0,0,3,7,4,2] [] [] t36677 = true := by
  decide +kernel
def t36676 : CertTree := (.branch false t68272 [(1,t68273),(2,t68274),(4,t68275),(7,t68276)])
theorem t36676_ok : checkTreeNode 11 72 8 [5,0,0,1,0,7,3,0,4,2] [] [] t36676 = true := by
  dsimp only [t36676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68272_ok,t68273_ok,t68274_ok,t68275_ok,t68276_ok]
  decide +kernel
def t36675 : CertTree := (.advance 3 5 t68271)
theorem t36675_ok : checkTreeNode 11 72 8 [5,0,0,1,7,0,3,0,4,2] [] [] t36675 = true := by
  dsimp only [t36675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68271_ok]
  decide +kernel
def t36674 : CertTree := (.advance 2 4 t68270)
theorem t36674_ok : checkTreeNode 11 72 8 [5,0,7,1,0,0,3,0,4,2] [] [] t36674 = true := by
  dsimp only [t36674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68270_ok]
  decide +kernel
def t36673 : CertTree := (.branch false t68265 [(2,t68266),(4,t68267),(5,t68268),(7,t68269)])
theorem t36673_ok : checkTreeNode 11 72 8 [5,7,0,1,0,0,3,0,4,2] [] [] t36673 = true := by
  dsimp only [t36673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68265_ok,t68266_ok,t68267_ok,t68268_ok,t68269_ok]
  decide +kernel
def t36672 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36672_ok : checkTreeNode 11 72 8 [5,0,0,1,0,0,3,0,4,2] [7] [] t36672 = true := by
  decide +kernel
def t36671 : CertTree := (.branch false t68260 [(2,t68261),(4,t68262),(5,t68263),(7,t68264)])
theorem t36671_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,3,0,5,2] [] [] t36671 = true := by
  dsimp only [t36671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68260_ok,t68261_ok,t68262_ok,t68263_ok,t68264_ok]
  decide +kernel
def t36670 : CertTree := (.advance 5 7 t68259)
theorem t36670_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,3,0,7,2] [] [] t36670 = true := by
  dsimp only [t36670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68259_ok]
  decide +kernel
def t36669 : CertTree := (.conflictDup 0 2 6 8)
theorem t36669_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,3,7,0,2] [] [] t36669 = true := by
  decide +kernel
def t36668 : CertTree := (.conflictDup 3 5 5 7)
theorem t36668_ok : checkTreeNode 11 72 8 [6,4,0,1,7,5,3,0,0,2] [] [] t36668 = true := by
  decide +kernel
def t36667 : CertTree := (.conflictDup 2 4 5 7)
theorem t36667_ok : checkTreeNode 11 72 8 [6,4,7,1,0,5,3,0,0,2] [] [] t36667 = true := by
  decide +kernel
def t36666 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36666_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,3,0,0,2] [7] [] t36666 = true := by
  decide +kernel
def t36665 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t36665_ok : checkTreeNode 11 72 8 [5,4,0,1,0,0,3,7,6,2] [] [] t36665 = true := by
  decide +kernel
def t36664 : CertTree := (.advance 8 10 t68258)
theorem t36664_ok : checkTreeNode 11 72 8 [5,4,0,1,0,7,3,0,6,2] [] [] t36664 = true := by
  dsimp only [t36664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68258_ok]
  decide +kernel
def t36663 : CertTree := (.conflictDup 3 5 8 10)
theorem t36663_ok : checkTreeNode 11 72 8 [5,4,0,1,7,0,3,0,6,2] [] [] t36663 = true := by
  decide +kernel
def t36662 : CertTree := (.conflictDup 2 4 8 10)
theorem t36662_ok : checkTreeNode 11 72 8 [5,4,7,1,0,0,3,0,6,2] [] [] t36662 = true := by
  decide +kernel
def t36661 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t36661_ok : checkTreeNode 11 72 8 [5,4,0,1,0,0,3,0,6,2] [7] [] t36661 = true := by
  decide +kernel
def t36660 : CertTree := (.branch false t68253 [(2,t68254),(5,t68255),(7,t68256),(8,t68257)])
theorem t36660_ok : checkTreeNode 11 72 8 [5,4,0,1,6,0,3,0,0,2] [] [] t36660 = true := by
  dsimp only [t36660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68253_ok,t68254_ok,t68255_ok,t68256_ok,t68257_ok]
  decide +kernel
def t17067 : CertTree := (.branch false t36672 [(1,t36673),(2,t36674),(4,t36675),(5,t36676),(7,t36677)])
theorem t17067_ok : checkTreeNode 11 72 7 [5,0,0,1,0,0,3,0,4,2] [] [] t17067 = true := by
  dsimp only [t17067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36672_ok,t36673_ok,t36674_ok,t36675_ok,t36676_ok,t36677_ok]
  decide +kernel
def t17066 : CertTree := (.dual 10001 [(667,p 0x133462905883109),(666,p 0xf3462904883105),(1334,p 0x34b14a4083185),(1333,p 0x68a5285),(667,p 0xc6303)] [])
theorem t17066_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,3,6,5,2] [] [] t17066 = true := by
  decide +kernel
def t17065 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729068a3109),(5556,p 0x3)] [])
theorem t17065_ok : checkTreeNode 11 72 7 [0,4,0,1,0,6,3,0,5,2] [] [] t17065 = true := by
  decide +kernel
def t17064 : CertTree := (.conflictDup 3 5 8 10)
theorem t17064_ok : checkTreeNode 11 72 7 [0,4,0,1,6,0,3,0,5,2] [] [] t17064 = true := by
  decide +kernel
def t17063 : CertTree := (.conflictDup 2 4 8 10)
theorem t17063_ok : checkTreeNode 11 72 7 [0,4,6,1,0,0,3,0,5,2] [] [] t17063 = true := by
  decide +kernel
def t17062 : CertTree := (.advance 8 10 t36671)
theorem t17062_ok : checkTreeNode 11 72 7 [6,4,0,1,0,0,3,0,5,2] [] [] t17062 = true := by
  dsimp only [t17062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36671_ok]
  decide +kernel
def t17061 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t17061_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,3,0,5,2] [6] [] t17061 = true := by
  decide +kernel
def t17060 : CertTree := (.conflictDup 5 7 8 10)
theorem t17060_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,3,0,6,2] [] [] t17060 = true := by
  decide +kernel
def t17059 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t17059_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,3,6,0,2] [] [] t17059 = true := by
  decide +kernel
def t17058 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t17058_ok : checkTreeNode 11 72 7 [0,4,0,1,6,5,3,0,0,2] [] [] t17058 = true := by
  decide +kernel
def t17057 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a30a510b),(2,p 0x555290710830f18a40a5189),(2,p 0x54a42068a5207),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t17057_ok : checkTreeNode 11 72 7 [0,4,6,1,0,5,3,0,0,2] [] [] t17057 = true := by
  decide +kernel
def t17056 : CertTree := (.branch false t36666 [(2,t36667),(4,t36668),(7,t36669),(8,t36670)])
theorem t17056_ok : checkTreeNode 11 72 7 [6,4,0,1,0,5,3,0,0,2] [] [] t17056 = true := by
  dsimp only [t17056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36666_ok,t36667_ok,t36668_ok,t36669_ok,t36670_ok]
  decide +kernel
def t17055 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t17055_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,3,0,0,2] [6] [] t17055 = true := by
  decide +kernel
def t17054 : CertTree := (.branch false t36661 [(2,t36662),(4,t36663),(5,t36664),(7,t36665)])
theorem t17054_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,3,0,6,2] [] [] t17054 = true := by
  dsimp only [t17054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36661_ok,t36662_ok,t36663_ok,t36664_ok,t36665_ok]
  decide +kernel
def t17053 : CertTree := (.conflictDup 0 2 6 8)
theorem t17053_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,3,6,0,2] [] [] t17053 = true := by
  decide +kernel
def t17052 : CertTree := (.conflictDup 0 2 5 7)
theorem t17052_ok : checkTreeNode 11 72 7 [5,4,0,1,0,6,3,0,0,2] [] [] t17052 = true := by
  decide +kernel
def t17051 : CertTree := (.advance 3 5 t36660)
theorem t17051_ok : checkTreeNode 11 72 7 [5,4,0,1,6,0,3,0,0,2] [] [] t17051 = true := by
  dsimp only [t17051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36660_ok]
  decide +kernel
def t17050 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t17050_ok : checkTreeNode 11 72 7 [5,4,6,1,0,0,3,0,0,2] [] [] t17050 = true := by
  decide +kernel
def t17049 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t17049_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,3,0,0,2] [6] [] t17049 = true := by
  decide +kernel
def t6036 : CertTree := (.dual 30 [(1,p 0x2a88e520d2cb),(2,p 0x2278c520b249),(2,p 0x1e68a52071c7),(1,p 0x1a294a145),(9,p 0x3)] [])
theorem t6036_ok : checkTreeNode 11 72 6 [0,0,0,1,0,0,3,5,4,2] [] [] t6036 = true := by
  decide +kernel
def t6035 : CertTree := (.dual 9999 [(667,p 0xa94838941878e520b2c9),(666,p 0xa94838841878e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t6035_ok : checkTreeNode 11 72 6 [0,0,0,1,0,5,3,0,4,2] [] [] t6035 = true := by
  decide +kernel
def t6034 : CertTree := (.conflictDup 3 5 8 10)
theorem t6034_ok : checkTreeNode 11 72 6 [0,0,0,1,5,0,3,0,4,2] [] [] t6034 = true := by
  decide +kernel
def t6033 : CertTree := (.conflictDup 2 4 8 10)
theorem t6033_ok : checkTreeNode 11 72 6 [0,0,5,1,0,0,3,0,4,2] [] [] t6033 = true := by
  decide +kernel
def t6032 : CertTree := (.dual 9999 [(667,p 0xa9483933c729058a3109),(666,p 0xa9483913c72905883109),(4667,p 0x3)] [])
theorem t6032_ok : checkTreeNode 11 72 6 [0,5,0,1,0,0,3,0,4,2] [] [] t6032 = true := by
  decide +kernel
def t6031 : CertTree := (.advance 8 10 t17067)
theorem t6031_ok : checkTreeNode 11 72 6 [5,0,0,1,0,0,3,0,4,2] [] [] t6031 = true := by
  dsimp only [t6031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17067_ok]
  decide +kernel
def t6030 : CertTree := (.dual 30 [(1,p 0x1529072a88e520d2cb),(2,p 0x1529072278c520b249),(2,p 0x29081e68a52071c7),(1,p 0x1a294a145),(9,p 0x3)] [])
theorem t6030_ok : checkTreeNode 11 72 6 [0,0,0,1,0,0,3,0,4,2] [5] [] t6030 = true := by
  decide +kernel
def t6029 : CertTree := (.branch false t17061 [(0,t17062),(2,t17063),(4,t17064),(5,t17065),(7,t17066)])
theorem t6029_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,3,0,5,2] [] [] t6029 = true := by
  dsimp only [t6029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17061_ok,t17062_ok,t17063_ok,t17064_ok,t17065_ok,t17066_ok]
  decide +kernel
def t6028 : CertTree := (.dual 100 [(2,p 0x15292814939544829058a3109),(9,p 0x1529281493933c729058a3109),(3,p 0x15292814938f2c52904883105),(1,p 0x5494a058a5205)] [])
theorem t6028_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,3,5,0,2] [] [] t6028 = true := by
  decide +kernel
def t6027 : CertTree := (.branch false t17055 [(0,t17056),(2,t17057),(4,t17058),(7,t17059),(8,t17060)])
theorem t6027_ok : checkTreeNode 11 72 6 [0,4,0,1,0,5,3,0,0,2] [] [] t6027 = true := by
  dsimp only [t6027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17055_ok,t17056_ok,t17057_ok,t17058_ok,t17059_ok,t17060_ok]
  decide +kernel
def t6026 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6026_ok : checkTreeNode 11 72 6 [0,4,0,1,5,0,3,0,0,2] [] [] t6026 = true := by
  decide +kernel
def t6025 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e394814a30a5109),(666,p 0xaaa520e44f1ca40a5189),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t6025_ok : checkTreeNode 11 72 6 [0,4,5,1,0,0,3,0,0,2] [] [] t6025 = true := by
  decide +kernel
def t6024 : CertTree := (.branch false t17049 [(2,t17050),(4,t17051),(5,t17052),(7,t17053),(8,t17054)])
theorem t6024_ok : checkTreeNode 11 72 6 [5,4,0,1,0,0,3,0,0,2] [] [] t6024 = true := by
  dsimp only [t6024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17049_ok,t17050_ok,t17051_ok,t17052_ok,t17053_ok,t17054_ok]
  decide +kernel
def t6023 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t6023_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,3,0,0,2] [5] [] t6023 = true := by
  decide +kernel
def t1667 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa88e520d2cb),(2,p 0x54a4a0aa278c520b249),(2,p 0x54a4a079e68a52071c7),(1,p 0xa4a479a294a145),(9,p 0x3)] [])
theorem t1667_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,3,0,2] [4] [] t1667 = true := by
  decide +kernel
def t1666 : CertTree := (.branch false t6030 [(0,t6031),(1,t6032),(2,t6033),(4,t6034),(5,t6035),(7,t6036)])
theorem t1666_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,0,4,2] [] [] t1666 = true := by
  dsimp only [t1666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6030_ok,t6031_ok,t6032_ok,t6033_ok,t6034_ok,t6035_ok,t6036_ok]
  decide +kernel
def t1665 : CertTree := (.dual 20 [(1,p 0x2a525029272a890520b2c9),(1,p 0x2a525029272278e520b2c9),(1,p 0x2a525029271e58a5209245),(2,p 0x143)] [])
theorem t1665_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,4,0,2] [] [] t1665 = true := by
  decide +kernel
def t1664 : CertTree := (.dual 9999 [(370,p 0x2aa94838a41878e520f349),(741,p 0x2aa94838a41878e520d249),(1111,p 0x4a52143),(1482,p 0x143)] [])
theorem t1664_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,3,0,0,2] [] [] t1664 = true := by
  decide +kernel
def t1663 : CertTree := (.dual 50 [(2,p 0x2aa94839524c512620d34b),(1,p 0x2aa9483911cc50e620d2cb),(2,p 0x2aa94838f1cc50e620b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t1663_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,3,0,0,2] [] [] t1663 = true := by
  decide +kernel
def t1662 : CertTree := (.dual 9999 [(833,p 0x2aa9483933c629031462c9),(417,p 0x2aa9283913462903146249),(208,p 0x2aa90838f3452902946249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t1662_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,3,0,0,2] [] [] t1662 = true := by
  decide +kernel
def t1661 : CertTree := (.branch false t6023 [(0,t6024),(2,t6025),(4,t6026),(5,t6027),(7,t6028),(8,t6029)])
theorem t1661_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,3,0,0,2] [] [] t1661 = true := by
  dsimp only [t1661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6023_ok,t6024_ok,t6025_ok,t6026_ok,t6027_ok,t6028_ok,t6029_ok]
  decide +kernel
end Pure11L72
