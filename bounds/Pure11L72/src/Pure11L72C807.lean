import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229412 : CertTree := (.conflictDup 1 3 7 10)
theorem t229412_ok : checkTreeNode 11 72 17 [2,1,16,9,5,8,12,7,4,6] [15] [] t229412 = true := by
  decide +kernel
def t229411 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229411_ok : checkTreeNode 11 72 17 [2,1,0,9,5,8,12,7,4,6] [16,15] [] t229411 = true := by
  decide +kernel
def t229410 : CertTree := (.conflictDup 1 3 7 10)
theorem t229410_ok : checkTreeNode 11 72 17 [2,1,16,8,5,9,12,7,4,6] [15] [] t229410 = true := by
  decide +kernel
def t229409 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229409_ok : checkTreeNode 11 72 17 [2,1,0,8,5,9,12,7,4,6] [16,15] [] t229409 = true := by
  decide +kernel
def t227517 : CertTree := (.conflictDup 2 5 6 10)
theorem t227517_ok : checkTreeNode 11 72 16 [2,1,15,9,5,8,12,7,4,6] [] [] t227517 = true := by
  decide +kernel
def t227516 : CertTree := (.branch false t229411 [(2,t229412)])
theorem t227516_ok : checkTreeNode 11 72 16 [2,1,0,9,5,8,12,7,4,6] [15] [] t227516 = true := by
  dsimp only [t227516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229411_ok,t229412_ok]
  decide +kernel
def t227515 : CertTree := (.conflictDup 1 5 6 10)
theorem t227515_ok : checkTreeNode 11 72 16 [2,1,15,8,5,9,12,7,4,6] [] [] t227515 = true := by
  decide +kernel
def t227514 : CertTree := (.branch false t229409 [(2,t229410)])
theorem t227514_ok : checkTreeNode 11 72 16 [2,1,0,8,5,9,12,7,4,6] [15] [] t227514 = true := by
  dsimp only [t227514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229409_ok,t229410_ok]
  decide +kernel
def t223944 : CertTree := (.branch false t227516 [(2,t227517)])
theorem t223944_ok : checkTreeNode 11 72 15 [2,1,0,9,5,8,12,7,4,6] [] [] t223944 = true := by
  dsimp only [t223944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227516_ok,t227517_ok]
  decide +kernel
def t223943 : CertTree := (.branch false t227514 [(2,t227515)])
theorem t223943_ok : checkTreeNode 11 72 15 [2,1,0,8,5,9,12,7,4,6] [] [] t223943 = true := by
  dsimp only [t223943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227514_ok,t227515_ok]
  decide +kernel
def t223942 : CertTree := (.conflictDup 0 3 6 8)
theorem t223942_ok : checkTreeNode 11 72 15 [2,1,14,11,5,7,8,9,4,6] [] [] t223942 = true := by
  decide +kernel
def t223941 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223941_ok : checkTreeNode 11 72 15 [2,1,0,11,5,7,8,9,4,6] [14] [] t223941 = true := by
  decide +kernel
def t215505 : CertTree := (.advance 3 5 t223944)
theorem t215505_ok : checkTreeNode 11 72 14 [2,1,0,9,5,8,12,7,4,6] [] [] t215505 = true := by
  dsimp only [t215505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223944_ok]
  decide +kernel
def t215504 : CertTree := (.advance 4 6 t223943)
theorem t215504_ok : checkTreeNode 11 72 14 [2,1,0,8,5,9,12,7,4,6] [] [] t215504 = true := by
  dsimp only [t215504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223943_ok]
  decide +kernel
def t215503 : CertTree := (.branch false t223941 [(2,t223942)])
theorem t215503_ok : checkTreeNode 11 72 14 [2,1,0,11,5,7,8,9,4,6] [] [] t215503 = true := by
  dsimp only [t215503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223941_ok,t223942_ok]
  decide +kernel
def t198251 : CertTree := (.conflictDup 4 6 7 10)
theorem t198251_ok : checkTreeNode 11 72 13 [2,1,0,9,5,12,8,7,4,6] [] [] t198251 = true := by
  decide +kernel
def t198250 : CertTree := (.conflictDup 0 3 6 8)
theorem t198250_ok : checkTreeNode 11 72 13 [2,1,12,9,5,0,8,7,4,6] [] [] t198250 = true := by
  decide +kernel
def t198249 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198249_ok : checkTreeNode 11 72 13 [2,1,0,9,5,0,8,7,4,6] [12] [] t198249 = true := by
  decide +kernel
def t198248 : CertTree := (.advance 4 6 t215505)
theorem t198248_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,12,7,4,6] [] [] t198248 = true := by
  dsimp only [t198248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215505_ok]
  decide +kernel
def t198247 : CertTree := (.conflictDup 1 3 4 6)
theorem t198247_ok : checkTreeNode 11 72 13 [2,1,12,9,5,8,0,7,4,6] [] [] t198247 = true := by
  decide +kernel
def t198246 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t198246_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,0,7,4,6] [12] [] t198246 = true := by
  decide +kernel
def t198245 : CertTree := (.conflictDup 4 6 7 10)
theorem t198245_ok : checkTreeNode 11 72 13 [2,1,0,8,5,12,9,7,4,6] [] [] t198245 = true := by
  decide +kernel
def t198244 : CertTree := (.conflictDup 1 5 6 10)
theorem t198244_ok : checkTreeNode 11 72 13 [2,1,12,8,5,0,9,7,4,6] [] [] t198244 = true := by
  decide +kernel
def t198243 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198243_ok : checkTreeNode 11 72 13 [2,1,0,8,5,0,9,7,4,6] [12] [] t198243 = true := by
  decide +kernel
def t198242 : CertTree := (.advance 3 5 t215504)
theorem t198242_ok : checkTreeNode 11 72 13 [2,1,0,8,5,9,12,7,4,6] [] [] t198242 = true := by
  dsimp only [t198242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215504_ok]
  decide +kernel
def t198241 : CertTree := (.conflictDup 1 3 3 5)
theorem t198241_ok : checkTreeNode 11 72 13 [2,1,12,8,5,9,0,7,4,6] [] [] t198241 = true := by
  decide +kernel
def t198240 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t198240_ok : checkTreeNode 11 72 13 [2,1,0,8,5,9,0,7,4,6] [12] [] t198240 = true := by
  decide +kernel
def t198239 : CertTree := (.advance 7 9 t215503)
theorem t198239_ok : checkTreeNode 11 72 13 [2,1,0,11,5,7,8,9,4,6] [] [] t198239 = true := by
  dsimp only [t198239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215503_ok]
  decide +kernel
def t198238 : CertTree := (.conflictDup 3 6 6 9)
theorem t198238_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,12,6,4,7] [] [] t198238 = true := by
  decide +kernel
def t198237 : CertTree := (.conflictDup 1 3 4 6)
theorem t198237_ok : checkTreeNode 11 72 13 [2,1,12,9,5,8,0,6,4,7] [] [] t198237 = true := by
  decide +kernel
def t198236 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198236_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,0,6,4,7] [12] [] t198236 = true := by
  decide +kernel
def t198235 : CertTree := (.conflictDup 4 6 7 10)
theorem t198235_ok : checkTreeNode 11 72 13 [2,1,0,8,5,12,9,6,4,7] [] [] t198235 = true := by
  decide +kernel
def t198234 : CertTree := (.conflictDup 1 5 6 10)
theorem t198234_ok : checkTreeNode 11 72 13 [2,1,12,8,5,0,9,6,4,7] [] [] t198234 = true := by
  decide +kernel
def t198233 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198233_ok : checkTreeNode 11 72 13 [2,1,0,8,5,0,9,6,4,7] [12] [] t198233 = true := by
  decide +kernel
def t198232 : CertTree := (.conflictDup 3 6 6 9)
theorem t198232_ok : checkTreeNode 11 72 13 [2,1,0,8,5,9,12,6,4,7] [] [] t198232 = true := by
  decide +kernel
def t198231 : CertTree := (.conflictDup 1 3 3 5)
theorem t198231_ok : checkTreeNode 11 72 13 [2,1,12,8,5,9,0,6,4,7] [] [] t198231 = true := by
  decide +kernel
def t198230 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198230_ok : checkTreeNode 11 72 13 [2,1,0,8,5,9,0,6,4,7] [12] [] t198230 = true := by
  decide +kernel
def t170555 : CertTree := (.branch false t198249 [(2,t198250),(5,t198251)])
theorem t170555_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,8,7,4,6] [] [] t170555 = true := by
  dsimp only [t170555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198249_ok,t198250_ok,t198251_ok]
  decide +kernel
def t170554 : CertTree := (.branch false t198246 [(2,t198247),(6,t198248)])
theorem t170554_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,0,7,4,6] [] [] t170554 = true := by
  dsimp only [t170554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198246_ok,t198247_ok,t198248_ok]
  decide +kernel
def t170553 : CertTree := (.branch false t198243 [(2,t198244),(5,t198245)])
theorem t170553_ok : checkTreeNode 11 72 12 [2,1,0,8,5,0,9,7,4,6] [] [] t170553 = true := by
  dsimp only [t170553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198243_ok,t198244_ok,t198245_ok]
  decide +kernel
def t170552 : CertTree := (.branch false t198240 [(2,t198241),(6,t198242)])
theorem t170552_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,0,7,4,6] [] [] t170552 = true := by
  dsimp only [t170552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198240_ok,t198241_ok,t198242_ok]
  decide +kernel
def t170551 : CertTree := (.conflictDup 3 6 6 10)
theorem t170551_ok : checkTreeNode 11 72 12 [2,1,0,11,5,9,7,8,4,6] [] [] t170551 = true := by
  decide +kernel
def t170550 : CertTree := (.conflictDup 1 3 7 9)
theorem t170550_ok : checkTreeNode 11 72 12 [2,1,11,0,5,9,7,8,4,6] [] [] t170550 = true := by
  decide +kernel
def t170549 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170549_ok : checkTreeNode 11 72 12 [2,1,0,0,5,9,7,8,4,6] [11] [] t170549 = true := by
  decide +kernel
def t170548 : CertTree := (.conflictDup 5 7 7 10)
theorem t170548_ok : checkTreeNode 11 72 12 [2,1,0,9,5,11,7,8,4,6] [] [] t170548 = true := by
  decide +kernel
def t170547 : CertTree := (.conflictDup 1 3 7 9)
theorem t170547_ok : checkTreeNode 11 72 12 [2,1,11,9,5,0,7,8,4,6] [] [] t170547 = true := by
  decide +kernel
def t170546 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170546_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,7,8,4,6] [11] [] t170546 = true := by
  decide +kernel
def t170545 : CertTree := (.conflictDup 5 7 7 9)
theorem t170545_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,7,11,4,6] [] [] t170545 = true := by
  decide +kernel
def t170544 : CertTree := (.conflictDup 2 4 4 7)
theorem t170544_ok : checkTreeNode 11 72 12 [2,1,11,9,5,8,7,0,4,6] [] [] t170544 = true := by
  decide +kernel
def t170543 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170543_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,7,0,4,6] [11] [] t170543 = true := by
  decide +kernel
def t170542 : CertTree := (.conflictDup 4 7 7 10)
theorem t170542_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,7,11,4,6] [] [] t170542 = true := by
  decide +kernel
def t170541 : CertTree := (.conflictDup 0 3 4 6)
theorem t170541_ok : checkTreeNode 11 72 12 [2,1,11,8,5,9,7,0,4,6] [] [] t170541 = true := by
  decide +kernel
def t170540 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t170540_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,7,0,4,6] [11] [] t170540 = true := by
  decide +kernel
def t170539 : CertTree := (.advance 4 6 t198239)
theorem t170539_ok : checkTreeNode 11 72 12 [2,1,0,11,5,7,8,9,4,6] [] [] t170539 = true := by
  dsimp only [t170539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198239_ok]
  decide +kernel
def t170538 : CertTree := (.conflictDup 1 3 4 6)
theorem t170538_ok : checkTreeNode 11 72 12 [2,1,11,0,5,7,8,9,4,6] [] [] t170538 = true := by
  decide +kernel
def t170537 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170537_ok : checkTreeNode 11 72 12 [2,1,0,0,5,7,8,9,4,6] [11] [] t170537 = true := by
  decide +kernel
def t170536 : CertTree := (.conflictDup 3 6 7 10)
theorem t170536_ok : checkTreeNode 11 72 12 [2,1,0,9,5,7,8,11,4,6] [] [] t170536 = true := by
  decide +kernel
def t170535 : CertTree := (.conflictDup 2 4 4 7)
theorem t170535_ok : checkTreeNode 11 72 12 [2,1,11,9,5,7,8,0,4,6] [] [] t170535 = true := by
  decide +kernel
def t170534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170534_ok : checkTreeNode 11 72 12 [2,1,0,9,5,7,8,0,4,6] [11] [] t170534 = true := by
  decide +kernel
def t170533 : CertTree := (.conflictDup 4 7 7 10)
theorem t170533_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,9,11,4,6] [] [] t170533 = true := by
  decide +kernel
def t170532 : CertTree := (.conflictDup 1 3 4 6)
theorem t170532_ok : checkTreeNode 11 72 12 [2,1,11,8,5,7,9,0,4,6] [] [] t170532 = true := by
  decide +kernel
def t170531 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170531_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,9,0,4,6] [11] [] t170531 = true := by
  decide +kernel
def t170530 : CertTree := (.conflictDup 5 7 7 10)
theorem t170530_ok : checkTreeNode 11 72 12 [2,1,0,7,5,11,8,9,4,6] [] [] t170530 = true := by
  decide +kernel
def t170529 : CertTree := (.conflictDup 1 4 7 10)
theorem t170529_ok : checkTreeNode 11 72 12 [2,1,11,7,5,0,8,9,4,6] [] [] t170529 = true := by
  decide +kernel
def t170528 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170528_ok : checkTreeNode 11 72 12 [2,1,0,7,5,0,8,9,4,6] [11] [] t170528 = true := by
  decide +kernel
def t170527 : CertTree := (.conflictDup 3 6 7 10)
theorem t170527_ok : checkTreeNode 11 72 12 [2,1,0,7,5,9,8,11,4,6] [] [] t170527 = true := by
  decide +kernel
def t170526 : CertTree := (.conflictDup 0 3 4 6)
theorem t170526_ok : checkTreeNode 11 72 12 [2,1,11,7,5,9,8,0,4,6] [] [] t170526 = true := by
  decide +kernel
def t170525 : CertTree := (.dual 10003 [(1429,p 0x2a520e2c418820c2),(1428,p 0x4210)] [])
theorem t170525_ok : checkTreeNode 11 72 12 [2,1,0,7,5,9,8,0,4,6] [11] [] t170525 = true := by
  decide +kernel
def t170524 : CertTree := (.conflictDup 3 6 6 8)
theorem t170524_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,9,11,4,6] [] [] t170524 = true := by
  decide +kernel
def t170523 : CertTree := (.conflictDup 1 3 3 5)
theorem t170523_ok : checkTreeNode 11 72 12 [2,1,11,7,5,8,9,0,4,6] [] [] t170523 = true := by
  decide +kernel
def t170522 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170522_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,9,0,4,6] [11] [] t170522 = true := by
  decide +kernel
def t170521 : CertTree := (.branch false t198236 [(2,t198237),(6,t198238)])
theorem t170521_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,0,6,4,7] [] [] t170521 = true := by
  dsimp only [t170521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198236_ok,t198237_ok,t198238_ok]
  decide +kernel
def t170520 : CertTree := (.branch false t198233 [(2,t198234),(5,t198235)])
theorem t170520_ok : checkTreeNode 11 72 12 [2,1,0,8,5,0,9,6,4,7] [] [] t170520 = true := by
  dsimp only [t170520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198233_ok,t198234_ok,t198235_ok]
  decide +kernel
def t170519 : CertTree := (.branch false t198230 [(2,t198231),(6,t198232)])
theorem t170519_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,0,6,4,7] [] [] t170519 = true := by
  dsimp only [t170519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198230_ok,t198231_ok,t198232_ok]
  decide +kernel
def t170518 : CertTree := (.conflictDup 5 7 7 10)
theorem t170518_ok : checkTreeNode 11 72 12 [2,1,0,9,5,11,7,6,4,8] [] [] t170518 = true := by
  decide +kernel
def t170517 : CertTree := (.conflictDup 1 3 8 10)
theorem t170517_ok : checkTreeNode 11 72 12 [2,1,11,9,5,0,7,6,4,8] [] [] t170517 = true := by
  decide +kernel
def t170516 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170516_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,7,6,4,8] [11] [] t170516 = true := by
  decide +kernel
def t170515 : CertTree := (.conflictDup 5 7 7 10)
theorem t170515_ok : checkTreeNode 11 72 12 [2,1,0,7,5,11,8,6,4,9] [] [] t170515 = true := by
  decide +kernel
def t170514 : CertTree := (.conflictDup 1 4 7 10)
theorem t170514_ok : checkTreeNode 11 72 12 [2,1,11,7,5,0,8,6,4,9] [] [] t170514 = true := by
  decide +kernel
def t170513 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170513_ok : checkTreeNode 11 72 12 [2,1,0,7,5,0,8,6,4,9] [11] [] t170513 = true := by
  decide +kernel
def t134583 : CertTree := (.conflictDup 4 6 7 10)
theorem t134583_ok : checkTreeNode 11 72 11 [2,1,0,6,10,9,5,8,4,7] [] [] t134583 = true := by
  decide +kernel
def t134582 : CertTree := (.conflictDup 1 3 8 10)
theorem t134582_ok : checkTreeNode 11 72 11 [2,1,10,6,0,9,5,8,4,7] [] [] t134582 = true := by
  decide +kernel
def t134581 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134581_ok : checkTreeNode 11 72 11 [2,1,0,6,0,9,5,8,4,7] [10] [] t134581 = true := by
  decide +kernel
def t134580 : CertTree := (.conflictDup 4 6 7 10)
theorem t134580_ok : checkTreeNode 11 72 11 [2,1,0,6,9,10,5,8,4,7] [] [] t134580 = true := by
  decide +kernel
def t134579 : CertTree := (.conflictDup 1 3 8 10)
theorem t134579_ok : checkTreeNode 11 72 11 [2,1,10,6,9,0,5,8,4,7] [] [] t134579 = true := by
  decide +kernel
def t134578 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134578_ok : checkTreeNode 11 72 11 [2,1,0,6,9,0,5,8,4,7] [10] [] t134578 = true := by
  decide +kernel
def t134577 : CertTree := (.conflictDup 3 5 6 8)
theorem t134577_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,10,4,7] [] [] t134577 = true := by
  decide +kernel
def t134576 : CertTree := (.conflictDup 1 3 8 10)
theorem t134576_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,5,0,4,7] [] [] t134576 = true := by
  decide +kernel
def t134575 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134575_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,5,0,4,7] [10] [] t134575 = true := by
  decide +kernel
def t134574 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t134574_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,5,7,4,9] [] [] t134574 = true := by
  decide +kernel
def t134573 : CertTree := (.conflictDup 0 3 8 10)
theorem t134573_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,5,7,4,9] [] [] t134573 = true := by
  decide +kernel
def t134572 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134572_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,5,7,4,9] [10] [] t134572 = true := by
  decide +kernel
def t134571 : CertTree := (.conflictDup 3 5 7 9)
theorem t134571_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,5,10,4,9] [] [] t134571 = true := by
  decide +kernel
def t134570 : CertTree := (.conflictDup 0 3 8 10)
theorem t134570_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,5,0,4,9] [] [] t134570 = true := by
  decide +kernel
def t134569 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134569_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,5,0,4,9] [10] [] t134569 = true := by
  decide +kernel
def t134568 : CertTree := (.conflictDup 3 6 7 10)
theorem t134568_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,5,10,4,8] [] [] t134568 = true := by
  decide +kernel
def t134567 : CertTree := (.conflictDup 2 4 4 6)
theorem t134567_ok : checkTreeNode 11 72 11 [2,1,10,6,7,9,5,0,4,8] [] [] t134567 = true := by
  decide +kernel
def t134566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134566_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,5,0,4,8] [10] [] t134566 = true := by
  decide +kernel
def t134525 : CertTree := (.advance 7 9 t170555)
theorem t134525_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,8,7,4,6] [] [] t134525 = true := by
  dsimp only [t134525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170555_ok]
  decide +kernel
def t134524 : CertTree := (.advance 7 9 t170554)
theorem t134524_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,0,7,4,6] [] [] t134524 = true := by
  dsimp only [t134524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170554_ok]
  decide +kernel
def t134523 : CertTree := (.advance 7 9 t170553)
theorem t134523_ok : checkTreeNode 11 72 11 [2,1,0,8,5,0,9,7,4,6] [] [] t134523 = true := by
  dsimp only [t134523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170553_ok]
  decide +kernel
def t134522 : CertTree := (.advance 7 9 t170552)
theorem t134522_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,0,7,4,6] [] [] t134522 = true := by
  dsimp only [t134522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170552_ok]
  decide +kernel
def t134521 : CertTree := (.branch false t170549 [(2,t170550),(3,t170551)])
theorem t134521_ok : checkTreeNode 11 72 11 [2,1,0,0,5,9,7,8,4,6] [] [] t134521 = true := by
  dsimp only [t134521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170549_ok,t170550_ok,t170551_ok]
  decide +kernel
def t134520 : CertTree := (.branch false t170546 [(2,t170547),(5,t170548)])
theorem t134520_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,7,8,4,6] [] [] t134520 = true := by
  dsimp only [t134520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170546_ok,t170547_ok,t170548_ok]
  decide +kernel
def t134519 : CertTree := (.branch false t170543 [(2,t170544),(7,t170545)])
theorem t134519_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,7,0,4,6] [] [] t134519 = true := by
  dsimp only [t134519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170543_ok,t170544_ok,t170545_ok]
  decide +kernel
def t134518 : CertTree := (.branch false t170540 [(2,t170541),(7,t170542)])
theorem t134518_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,7,0,4,6] [] [] t134518 = true := by
  dsimp only [t134518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170540_ok,t170541_ok,t170542_ok]
  decide +kernel
def t134517 : CertTree := (.branch false t170537 [(2,t170538),(3,t170539)])
theorem t134517_ok : checkTreeNode 11 72 11 [2,1,0,0,5,7,8,9,4,6] [] [] t134517 = true := by
  dsimp only [t134517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170537_ok,t170538_ok,t170539_ok]
  decide +kernel
def t134516 : CertTree := (.branch false t170534 [(2,t170535),(7,t170536)])
theorem t134516_ok : checkTreeNode 11 72 11 [2,1,0,9,5,7,8,0,4,6] [] [] t134516 = true := by
  dsimp only [t134516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170534_ok,t170535_ok,t170536_ok]
  decide +kernel
def t134515 : CertTree := (.branch false t170531 [(2,t170532),(7,t170533)])
theorem t134515_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,9,0,4,6] [] [] t134515 = true := by
  dsimp only [t134515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170531_ok,t170532_ok,t170533_ok]
  decide +kernel
def t134514 : CertTree := (.branch false t170528 [(2,t170529),(5,t170530)])
theorem t134514_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,8,9,4,6] [] [] t134514 = true := by
  dsimp only [t134514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170528_ok,t170529_ok,t170530_ok]
  decide +kernel
def t134513 : CertTree := (.branch false t170525 [(2,t170526),(7,t170527)])
theorem t134513_ok : checkTreeNode 11 72 11 [2,1,0,7,5,9,8,0,4,6] [] [] t134513 = true := by
  dsimp only [t134513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170525_ok,t170526_ok,t170527_ok]
  decide +kernel
def t134512 : CertTree := (.branch false t170522 [(2,t170523),(7,t170524)])
theorem t134512_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,9,0,4,6] [] [] t134512 = true := by
  dsimp only [t134512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170522_ok,t170523_ok,t170524_ok]
  decide +kernel
def t134511 : CertTree := (.advance 8 10 t170521)
theorem t134511_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,0,6,4,7] [] [] t134511 = true := by
  dsimp only [t134511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170521_ok]
  decide +kernel
def t134510 : CertTree := (.advance 8 10 t170520)
theorem t134510_ok : checkTreeNode 11 72 11 [2,1,0,8,5,0,9,6,4,7] [] [] t134510 = true := by
  dsimp only [t134510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170520_ok]
  decide +kernel
def t134509 : CertTree := (.advance 8 10 t170519)
theorem t134509_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,0,6,4,7] [] [] t134509 = true := by
  dsimp only [t134509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170519_ok]
  decide +kernel
def t134508 : CertTree := (.branch false t170516 [(2,t170517),(5,t170518)])
theorem t134508_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,7,6,4,8] [] [] t134508 = true := by
  dsimp only [t134508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170516_ok,t170517_ok,t170518_ok]
  decide +kernel
def t134507 : CertTree := (.branch false t170513 [(2,t170514),(5,t170515)])
theorem t134507_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,8,6,4,9] [] [] t134507 = true := by
  dsimp only [t134507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170513_ok,t170514_ok,t170515_ok]
  decide +kernel
def t95677 : CertTree := (.branch false t134581 [(2,t134582),(4,t134583)])
theorem t95677_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,5,8,4,7] [] [] t95677 = true := by
  dsimp only [t95677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134581_ok,t134582_ok,t134583_ok]
  decide +kernel
def t95676 : CertTree := (.branch false t134578 [(2,t134579),(5,t134580)])
theorem t95676_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,5,8,4,7] [] [] t95676 = true := by
  dsimp only [t95676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134578_ok,t134579_ok,t134580_ok]
  decide +kernel
def t95675 : CertTree := (.conflictDup 0 3 7 9)
theorem t95675_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,5,8,4,7] [] [] t95675 = true := by
  decide +kernel
def t95674 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95674_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,5,8,4,7] [9] [] t95674 = true := by
  decide +kernel
def t95673 : CertTree := (.conflictDup 5 7 7 9)
theorem t95673_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,9,4,7] [] [] t95673 = true := by
  decide +kernel
def t95672 : CertTree := (.branch false t134575 [(2,t134576),(7,t134577)])
theorem t95672_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,5,0,4,7] [] [] t95672 = true := by
  dsimp only [t95672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134575_ok,t134576_ok,t134577_ok]
  decide +kernel
def t95671 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t95671_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,5,0,4,7] [] [] t95671 = true := by
  decide +kernel
def t95670 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95670_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,5,0,4,7] [9] [] t95670 = true := by
  decide +kernel
def t95669 : CertTree := (.conflictDup 3 5 6 8)
theorem t95669_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,9,4,7] [] [] t95669 = true := by
  decide +kernel
def t95668 : CertTree := (.conflictDup 3 5 5 7)
theorem t95668_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,5,0,4,7] [] [] t95668 = true := by
  decide +kernel
def t95667 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t95667_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,5,0,4,7] [] [] t95667 = true := by
  decide +kernel
def t95666 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95666_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,0,4,7] [9] [] t95666 = true := by
  decide +kernel
def t95665 : CertTree := (.branch false t134572 [(2,t134573),(5,t134574)])
theorem t95665_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,7,4,9] [] [] t95665 = true := by
  dsimp only [t95665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134572_ok,t134573_ok,t134574_ok]
  decide +kernel
def t95664 : CertTree := (.conflictDup 3 5 5 7)
theorem t95664_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,5,7,4,0] [] [] t95664 = true := by
  decide +kernel
def t95663 : CertTree := (.conflictDup 1 4 6 9)
theorem t95663_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,5,7,4,0] [] [] t95663 = true := by
  decide +kernel
def t95662 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95662_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,5,7,4,0] [9] [] t95662 = true := by
  decide +kernel
def t95661 : CertTree := (.branch false t134569 [(2,t134570),(7,t134571)])
theorem t95661_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,0,4,9] [] [] t95661 = true := by
  dsimp only [t95661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134569_ok,t134570_ok,t134571_ok]
  decide +kernel
def t95660 : CertTree := (.conflictDup 3 5 6 8)
theorem t95660_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,9,4,0] [] [] t95660 = true := by
  decide +kernel
def t95659 : CertTree := (.conflictDup 0 3 5 7)
theorem t95659_ok : checkTreeNode 11 72 10 [2,1,9,6,8,7,5,0,4,0] [] [] t95659 = true := by
  decide +kernel
def t95658 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95658_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,5,0,4,0] [9] [] t95658 = true := by
  decide +kernel
def t95657 : CertTree := (.conflictDup 3 5 7 9)
theorem t95657_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,5,9,4,8] [] [] t95657 = true := by
  decide +kernel
def t95656 : CertTree := (.branch false t134566 [(2,t134567),(7,t134568)])
theorem t95656_ok : checkTreeNode 11 72 10 [2,1,0,6,7,9,5,0,4,8] [] [] t95656 = true := by
  dsimp only [t95656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134566_ok,t134567_ok,t134568_ok]
  decide +kernel
def t95655 : CertTree := (.conflictDup 0 3 8 10)
theorem t95655_ok : checkTreeNode 11 72 10 [2,1,9,6,7,0,5,0,4,8] [] [] t95655 = true := by
  decide +kernel
def t95654 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95654_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,5,0,4,8] [9] [] t95654 = true := by
  decide +kernel
def t95549 : CertTree := (.conflictDup 5 7 7 10)
theorem t95549_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,7,4,6] [] [] t95549 = true := by
  decide +kernel
def t95548 : CertTree := (.advance 8 10 t134525)
theorem t95548_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,7,4,6] [] [] t95548 = true := by
  dsimp only [t95548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134525_ok]
  decide +kernel
def t95547 : CertTree := (.conflictDup 1 3 8 10)
theorem t95547_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,7,4,6] [] [] t95547 = true := by
  decide +kernel
def t95546 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95546_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,7,4,6] [9] [] t95546 = true := by
  decide +kernel
def t95545 : CertTree := (.conflictDup 5 7 7 10)
theorem t95545_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,9,7,4,6] [] [] t95545 = true := by
  decide +kernel
def t95544 : CertTree := (.advance 8 10 t134524)
theorem t95544_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,0,7,4,6] [] [] t95544 = true := by
  dsimp only [t95544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134524_ok]
  decide +kernel
def t95543 : CertTree := (.conflictDup 1 3 8 10)
theorem t95543_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,0,7,4,6] [] [] t95543 = true := by
  decide +kernel
def t95542 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95542_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,0,7,4,6] [9] [] t95542 = true := by
  decide +kernel
def t95541 : CertTree := (.advance 8 10 t134523)
theorem t95541_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,9,7,4,6] [] [] t95541 = true := by
  dsimp only [t95541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134523_ok]
  decide +kernel
def t95540 : CertTree := (.advance 8 10 t134522)
theorem t95540_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,0,7,4,6] [] [] t95540 = true := by
  dsimp only [t95540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134522_ok]
  decide +kernel
def t95539 : CertTree := (.conflictDup 1 3 8 10)
theorem t95539_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,0,7,4,6] [] [] t95539 = true := by
  decide +kernel
def t95538 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95538_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,0,7,4,6] [9] [] t95538 = true := by
  decide +kernel
def t95537 : CertTree := (.advance 8 10 t134521)
theorem t95537_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,8,4,6] [] [] t95537 = true := by
  dsimp only [t95537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134521_ok]
  decide +kernel
def t95536 : CertTree := (.advance 8 10 t134520)
theorem t95536_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,8,4,6] [] [] t95536 = true := by
  dsimp only [t95536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134520_ok]
  decide +kernel
def t95535 : CertTree := (.conflictDup 1 3 8 10)
theorem t95535_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,8,4,6] [] [] t95535 = true := by
  decide +kernel
def t95534 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95534_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,8,4,6] [9] [] t95534 = true := by
  decide +kernel
def t95533 : CertTree := (.conflictDup 4 6 7 9)
theorem t95533_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,9,4,6] [] [] t95533 = true := by
  decide +kernel
def t95532 : CertTree := (.advance 8 10 t134519)
theorem t95532_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,7,0,4,6] [] [] t95532 = true := by
  dsimp only [t95532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134519_ok]
  decide +kernel
def t95531 : CertTree := (.conflictDup 1 3 8 10)
theorem t95531_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,7,0,4,6] [] [] t95531 = true := by
  decide +kernel
def t95530 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95530_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,0,4,6] [9] [] t95530 = true := by
  decide +kernel
def t95529 : CertTree := (.conflictDup 3 5 7 9)
theorem t95529_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,9,4,6] [] [] t95529 = true := by
  decide +kernel
def t95528 : CertTree := (.advance 8 10 t134518)
theorem t95528_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,7,0,4,6] [] [] t95528 = true := by
  dsimp only [t95528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134518_ok]
  decide +kernel
def t95527 : CertTree := (.conflictDup 1 3 8 10)
theorem t95527_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,7,0,4,6] [] [] t95527 = true := by
  decide +kernel
def t95526 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95526_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,0,4,6] [9] [] t95526 = true := by
  decide +kernel
def t95525 : CertTree := (.advance 8 10 t134517)
theorem t95525_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,9,4,6] [] [] t95525 = true := by
  dsimp only [t95525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134517_ok]
  decide +kernel
def t95524 : CertTree := (.advance 8 10 t134516)
theorem t95524_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,8,0,4,6] [] [] t95524 = true := by
  dsimp only [t95524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134516_ok]
  decide +kernel
def t95523 : CertTree := (.conflictDup 1 3 8 10)
theorem t95523_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,8,0,4,6] [] [] t95523 = true := by
  decide +kernel
def t95522 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95522_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,0,4,6] [9] [] t95522 = true := by
  decide +kernel
def t95521 : CertTree := (.conflictDup 3 5 7 9)
theorem t95521_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,9,4,6] [] [] t95521 = true := by
  decide +kernel
def t95520 : CertTree := (.advance 8 10 t134515)
theorem t95520_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,0,4,6] [] [] t95520 = true := by
  dsimp only [t95520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134515_ok]
  decide +kernel
def t95519 : CertTree := (.conflictDup 1 3 8 10)
theorem t95519_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,0,4,6] [] [] t95519 = true := by
  decide +kernel
def t95518 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95518_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,0,4,6] [9] [] t95518 = true := by
  decide +kernel
def t95517 : CertTree := (.advance 8 10 t134514)
theorem t95517_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,9,4,6] [] [] t95517 = true := by
  dsimp only [t95517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134514_ok]
  decide +kernel
def t95516 : CertTree := (.advance 8 10 t134513)
theorem t95516_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,8,0,4,6] [] [] t95516 = true := by
  dsimp only [t95516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134513_ok]
  decide +kernel
def t95515 : CertTree := (.conflictDup 1 3 8 10)
theorem t95515_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,8,0,4,6] [] [] t95515 = true := by
  decide +kernel
def t95514 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95514_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,0,4,6] [9] [] t95514 = true := by
  decide +kernel
def t95513 : CertTree := (.conflictDup 4 6 7 9)
theorem t95513_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,9,4,6] [] [] t95513 = true := by
  decide +kernel
def t95512 : CertTree := (.advance 8 10 t134512)
theorem t95512_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,0,4,6] [] [] t95512 = true := by
  dsimp only [t95512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134512_ok]
  decide +kernel
def t95511 : CertTree := (.conflictDup 1 3 8 10)
theorem t95511_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,0,4,6] [] [] t95511 = true := by
  decide +kernel
def t95510 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t95510_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,0,4,6] [9] [] t95510 = true := by
  decide +kernel
def t95509 : CertTree := (.conflictDup 5 7 7 10)
theorem t95509_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,6,4,7] [] [] t95509 = true := by
  decide +kernel
def t95508 : CertTree := (.conflictDup 3 5 6 8)
theorem t95508_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,6,4,7] [] [] t95508 = true := by
  decide +kernel
def t95507 : CertTree := (.conflictDup 1 3 7 9)
theorem t95507_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,6,4,7] [] [] t95507 = true := by
  decide +kernel
def t95506 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95506_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,6,4,7] [9] [] t95506 = true := by
  decide +kernel
def t95505 : CertTree := (.conflictDup 5 7 7 10)
theorem t95505_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,9,6,4,7] [] [] t95505 = true := by
  decide +kernel
def t95504 : CertTree := (.advance 7 9 t134511)
theorem t95504_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,0,6,4,7] [] [] t95504 = true := by
  dsimp only [t95504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134511_ok]
  decide +kernel
def t95503 : CertTree := (.conflictDup 1 3 7 9)
theorem t95503_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,0,6,4,7] [] [] t95503 = true := by
  decide +kernel
def t95502 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95502_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,0,6,4,7] [9] [] t95502 = true := by
  decide +kernel
def t95501 : CertTree := (.advance 7 9 t134510)
theorem t95501_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,9,6,4,7] [] [] t95501 = true := by
  dsimp only [t95501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134510_ok]
  decide +kernel
def t95500 : CertTree := (.advance 7 9 t134509)
theorem t95500_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,0,6,4,7] [] [] t95500 = true := by
  dsimp only [t95500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134509_ok]
  decide +kernel
def t95499 : CertTree := (.conflictDup 2 4 7 10)
theorem t95499_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,0,6,4,7] [] [] t95499 = true := by
  decide +kernel
def t95498 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95498_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,0,6,4,7] [9] [] t95498 = true := by
  decide +kernel
def t95497 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95497_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,6,4,8] [] [] t95497 = true := by
  decide +kernel
def t95496 : CertTree := (.advance 7 9 t134508)
theorem t95496_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,6,4,8] [] [] t95496 = true := by
  dsimp only [t95496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134508_ok]
  decide +kernel
def t95495 : CertTree := (.conflictDup 0 3 8 10)
theorem t95495_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,6,4,8] [] [] t95495 = true := by
  decide +kernel
def t95494 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95494_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,6,4,8] [9] [] t95494 = true := by
  decide +kernel
def t95493 : CertTree := (.conflictDup 3 5 8 10)
theorem t95493_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,6,4,9] [] [] t95493 = true := by
  decide +kernel
def t95492 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95492_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,6,4,0] [] [] t95492 = true := by
  decide +kernel
def t95491 : CertTree := (.conflictDup 1 3 7 9)
theorem t95491_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,6,4,0] [] [] t95491 = true := by
  decide +kernel
def t95490 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95490_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,6,4,0] [9] [] t95490 = true := by
  decide +kernel
def t95489 : CertTree := (.advance 7 9 t134507)
theorem t95489_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,6,4,9] [] [] t95489 = true := by
  dsimp only [t95489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134507_ok]
  decide +kernel
def t95488 : CertTree := (.conflictDup 4 6 6 8)
theorem t95488_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,8,6,4,0] [] [] t95488 = true := by
  decide +kernel
def t95487 : CertTree := (.conflictDup 1 3 7 9)
theorem t95487_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,8,6,4,0] [] [] t95487 = true := by
  decide +kernel
def t95486 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95486_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,6,4,0] [9] [] t95486 = true := by
  decide +kernel
def t95485 : CertTree := (.conflictDup 4 6 8 10)
theorem t95485_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,6,4,9] [] [] t95485 = true := by
  decide +kernel
def t95484 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95484_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,6,4,0] [] [] t95484 = true := by
  decide +kernel
def t95483 : CertTree := (.conflictDup 1 3 7 9)
theorem t95483_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,6,4,0] [] [] t95483 = true := by
  decide +kernel
def t95482 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t95482_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,6,4,0] [9] [] t95482 = true := by
  decide +kernel
def t58360 : CertTree := (.branch false t95674 [(2,t95675),(4,t95676),(5,t95677)])
theorem t58360_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,8,4,7] [] [] t58360 = true := by
  dsimp only [t58360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95674_ok,t95675_ok,t95676_ok,t95677_ok]
  decide +kernel
def t58359 : CertTree := (.branch false t95670 [(2,t95671),(4,t95672),(7,t95673)])
theorem t58359_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,5,0,4,7] [] [] t58359 = true := by
  dsimp only [t58359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95670_ok,t95671_ok,t95672_ok,t95673_ok]
  decide +kernel
def t58358 : CertTree := (.branch false t95666 [(2,t95667),(5,t95668),(7,t95669)])
theorem t58358_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,5,0,4,7] [] [] t58358 = true := by
  dsimp only [t58358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95666_ok,t95667_ok,t95668_ok,t95669_ok]
  decide +kernel
def t58357 : CertTree := (.conflictDup 0 3 8 10)
theorem t58357_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,5,0,4,7] [] [] t58357 = true := by
  decide +kernel
def t58356 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58356_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,0,4,7] [8] [] t58356 = true := by
  decide +kernel
def t58355 : CertTree := (.conflictDup 6 8 8 10)
theorem t58355_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,7,4,8] [] [] t58355 = true := by
  decide +kernel
def t58354 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58354_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,5,7,4,0] [] [] t58354 = true := by
  decide +kernel
def t58353 : CertTree := (.branch false t95662 [(2,t95663),(5,t95664),(9,t95665)])
theorem t58353_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,5,7,4,0] [] [] t58353 = true := by
  dsimp only [t58353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95662_ok,t95663_ok,t95664_ok,t95665_ok]
  decide +kernel
def t58352 : CertTree := (.conflictDup 0 3 7 9)
theorem t58352_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,5,7,4,0] [] [] t58352 = true := by
  decide +kernel
def t58351 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t58351_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,7,4,0] [8] [] t58351 = true := by
  decide +kernel
def t58350 : CertTree := (.conflictDup 5 7 8 10)
theorem t58350_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,0,4,8] [] [] t58350 = true := by
  decide +kernel
def t58349 : CertTree := (.conflictDup 5 7 7 9)
theorem t58349_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,8,4,0] [] [] t58349 = true := by
  decide +kernel
def t58348 : CertTree := (.branch false t95658 [(2,t95659),(7,t95660),(9,t95661)])
theorem t58348_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,5,0,4,0] [] [] t58348 = true := by
  dsimp only [t58348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95658_ok,t95659_ok,t95660_ok,t95661_ok]
  decide +kernel
def t58347 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t58347_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,5,0,4,0] [] [] t58347 = true := by
  decide +kernel
def t58346 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58346_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,5,0,4,0] [8] [] t58346 = true := by
  decide +kernel
def t58345 : CertTree := (.branch false t95654 [(2,t95655),(5,t95656),(7,t95657)])
theorem t58345_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,0,4,8] [] [] t58345 = true := by
  dsimp only [t58345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95654_ok,t95655_ok,t95656_ok,t95657_ok]
  decide +kernel
def t58344 : CertTree := (.conflictDup 3 5 6 8)
theorem t58344_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,8,4,0] [] [] t58344 = true := by
  decide +kernel
def t58343 : CertTree := (.conflictDup 3 5 5 7)
theorem t58343_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,5,0,4,0] [] [] t58343 = true := by
  decide +kernel
def t58342 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58342_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,5,0,4,0] [] [] t58342 = true := by
  decide +kernel
def t58341 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58341_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,5,0,4,0] [8] [] t58341 = true := by
  decide +kernel
def t58265 : CertTree := (.branch false t95546 [(2,t95547),(3,t95548),(5,t95549)])
theorem t58265_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,7,4,6] [] [] t58265 = true := by
  dsimp only [t58265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95546_ok,t95547_ok,t95548_ok,t95549_ok]
  decide +kernel
def t58264 : CertTree := (.branch false t95542 [(2,t95543),(3,t95544),(6,t95545)])
theorem t58264_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,7,4,6] [] [] t58264 = true := by
  dsimp only [t58264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95542_ok,t95543_ok,t95544_ok,t95545_ok]
  decide +kernel
def t58263 : CertTree := (.branch false t95538 [(2,t95539),(5,t95540),(6,t95541)])
theorem t58263_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,7,4,6] [] [] t58263 = true := by
  dsimp only [t58263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95538_ok,t95539_ok,t95540_ok,t95541_ok]
  decide +kernel
def t58262 : CertTree := (.conflictDup 0 3 7 9)
theorem t58262_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,7,4,6] [] [] t58262 = true := by
  decide +kernel
def t58261 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58261_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,7,4,6] [8] [] t58261 = true := by
  decide +kernel
def t58260 : CertTree := (.branch false t95534 [(2,t95535),(3,t95536),(5,t95537)])
theorem t58260_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,8,4,6] [] [] t58260 = true := by
  dsimp only [t58260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95534_ok,t95535_ok,t95536_ok,t95537_ok]
  decide +kernel
def t58259 : CertTree := (.branch false t95530 [(2,t95531),(3,t95532),(7,t95533)])
theorem t58259_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,0,4,6] [] [] t58259 = true := by
  dsimp only [t58259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95530_ok,t95531_ok,t95532_ok,t95533_ok]
  decide +kernel
def t58258 : CertTree := (.branch false t95526 [(2,t95527),(5,t95528),(7,t95529)])
theorem t58258_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,0,4,6] [] [] t58258 = true := by
  dsimp only [t58258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95526_ok,t95527_ok,t95528_ok,t95529_ok]
  decide +kernel
def t58257 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t58257_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,0,4,6] [] [] t58257 = true := by
  decide +kernel
def t58256 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58256_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,0,4,6] [8] [] t58256 = true := by
  decide +kernel
def t58255 : CertTree := (.conflictDup 4 6 7 9)
theorem t58255_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,8,4,6] [] [] t58255 = true := by
  decide +kernel
def t58254 : CertTree := (.branch false t95522 [(2,t95523),(3,t95524),(7,t95525)])
theorem t58254_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,0,4,6] [] [] t58254 = true := by
  dsimp only [t58254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95522_ok,t95523_ok,t95524_ok,t95525_ok]
  decide +kernel
def t58253 : CertTree := (.branch false t95518 [(2,t95519),(6,t95520),(7,t95521)])
theorem t58253_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,0,4,6] [] [] t58253 = true := by
  dsimp only [t58253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95518_ok,t95519_ok,t95520_ok,t95521_ok]
  decide +kernel
def t58252 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t58252_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,0,4,6] [] [] t58252 = true := by
  decide +kernel
def t58251 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58251_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,0,4,6] [8] [] t58251 = true := by
  decide +kernel
def t58250 : CertTree := (.conflictDup 3 5 7 9)
theorem t58250_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,8,4,6] [] [] t58250 = true := by
  decide +kernel
def t58249 : CertTree := (.branch false t95514 [(2,t95515),(5,t95516),(7,t95517)])
theorem t58249_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,0,4,6] [] [] t58249 = true := by
  dsimp only [t58249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95514_ok,t95515_ok,t95516_ok,t95517_ok]
  decide +kernel
def t58248 : CertTree := (.branch false t95510 [(2,t95511),(6,t95512),(7,t95513)])
theorem t58248_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,0,4,6] [] [] t58248 = true := by
  dsimp only [t58248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95510_ok,t95511_ok,t95512_ok,t95513_ok]
  decide +kernel
def t58247 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t58247_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,0,4,6] [] [] t58247 = true := by
  decide +kernel
def t58246 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t58246_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,0,4,6] [8] [] t58246 = true := by
  decide +kernel
def t58245 : CertTree := (.branch false t95506 [(2,t95507),(3,t95508),(5,t95509)])
theorem t58245_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,6,4,7] [] [] t58245 = true := by
  dsimp only [t58245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95506_ok,t95507_ok,t95508_ok,t95509_ok]
  decide +kernel
def t58244 : CertTree := (.branch false t95502 [(2,t95503),(3,t95504),(6,t95505)])
theorem t58244_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,6,4,7] [] [] t58244 = true := by
  dsimp only [t58244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95502_ok,t95503_ok,t95504_ok,t95505_ok]
  decide +kernel
def t58243 : CertTree := (.branch false t95498 [(2,t95499),(5,t95500),(6,t95501)])
theorem t58243_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,6,4,7] [] [] t58243 = true := by
  dsimp only [t58243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95498_ok,t95499_ok,t95500_ok,t95501_ok]
  decide +kernel
def t58242 : CertTree := (.conflictDup 0 3 8 10)
theorem t58242_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,6,4,7] [] [] t58242 = true := by
  decide +kernel
def t58241 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58241_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,6,4,7] [8] [] t58241 = true := by
  decide +kernel
def t58240 : CertTree := (.branch false t95494 [(2,t95495),(3,t95496),(5,t95497)])
theorem t58240_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,6,4,8] [] [] t58240 = true := by
  dsimp only [t58240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95494_ok,t95495_ok,t95496_ok,t95497_ok]
  decide +kernel
def t58239 : CertTree := (.conflictDup 4 6 6 8)
theorem t58239_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,6,4,0] [] [] t58239 = true := by
  decide +kernel
def t58238 : CertTree := (.conflictDup 3 5 6 8)
theorem t58238_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,6,4,0] [] [] t58238 = true := by
  decide +kernel
def t58237 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t58237_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,6,4,0] [] [] t58237 = true := by
  decide +kernel
def t58236 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t58236_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,6,4,0] [8] [] t58236 = true := by
  decide +kernel
def t58235 : CertTree := (.conflictDup 4 6 8 10)
theorem t58235_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,6,4,8] [] [] t58235 = true := by
  decide +kernel
def t58234 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58234_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,6,4,0] [] [] t58234 = true := by
  decide +kernel
def t58233 : CertTree := (.branch false t95490 [(2,t95491),(6,t95492),(9,t95493)])
theorem t58233_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,6,4,0] [] [] t58233 = true := by
  dsimp only [t58233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95490_ok,t95491_ok,t95492_ok,t95493_ok]
  decide +kernel
def t58232 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58232_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,6,4,0] [] [] t58232 = true := by
  decide +kernel
def t58231 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58231_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,6,4,0] [8] [] t58231 = true := by
  decide +kernel
def t58230 : CertTree := (.conflictDup 3 5 8 10)
theorem t58230_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,6,4,8] [] [] t58230 = true := by
  decide +kernel
def t58229 : CertTree := (.branch false t95486 [(2,t95487),(5,t95488),(9,t95489)])
theorem t58229_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,6,4,0] [] [] t58229 = true := by
  dsimp only [t58229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95486_ok,t95487_ok,t95488_ok,t95489_ok]
  decide +kernel
def t58228 : CertTree := (.branch false t95482 [(2,t95483),(6,t95484),(9,t95485)])
theorem t58228_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,6,4,0] [] [] t58228 = true := by
  dsimp only [t58228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95482_ok,t95483_ok,t95484_ok,t95485_ok]
  decide +kernel
def t58227 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58227_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,6,4,0] [] [] t58227 = true := by
  decide +kernel
def t58226 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58226_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,6,4,0] [8] [] t58226 = true := by
  decide +kernel
def t29837 : CertTree := (.branch false t58356 [(2,t58357),(4,t58358),(5,t58359),(7,t58360)])
theorem t29837_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,0,4,7] [] [] t29837 = true := by
  dsimp only [t29837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58356_ok,t58357_ok,t58358_ok,t58359_ok,t58360_ok]
  decide +kernel
def t29836 : CertTree := (.branch false t58351 [(2,t58352),(4,t58353),(5,t58354),(9,t58355)])
theorem t29836_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,7,4,0] [] [] t29836 = true := by
  dsimp only [t29836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58351_ok,t58352_ok,t58353_ok,t58354_ok,t58355_ok]
  decide +kernel
def t29835 : CertTree := (.branch false t58346 [(2,t58347),(4,t58348),(7,t58349),(9,t58350)])
theorem t29835_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,5,0,4,0] [] [] t29835 = true := by
  dsimp only [t29835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58346_ok,t58347_ok,t58348_ok,t58349_ok,t58350_ok]
  decide +kernel
def t29834 : CertTree := (.branch false t58341 [(2,t58342),(5,t58343),(7,t58344),(9,t58345)])
theorem t29834_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,5,0,4,0] [] [] t29834 = true := by
  dsimp only [t29834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58341_ok,t58342_ok,t58343_ok,t58344_ok,t58345_ok]
  decide +kernel
def t29833 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t29833_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,5,0,4,0] [] [] t29833 = true := by
  decide +kernel
def t29832 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t29832_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,0,4,0] [7] [] t29832 = true := by
  decide +kernel
def t29801 : CertTree := (.branch false t58261 [(2,t58262),(3,t58263),(5,t58264),(6,t58265)])
theorem t29801_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,7,4,6] [] [] t29801 = true := by
  dsimp only [t29801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58261_ok,t58262_ok,t58263_ok,t58264_ok,t58265_ok]
  decide +kernel
def t29800 : CertTree := (.branch false t58256 [(2,t58257),(3,t58258),(5,t58259),(7,t58260)])
theorem t29800_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,0,4,6] [] [] t29800 = true := by
  dsimp only [t29800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58256_ok,t58257_ok,t58258_ok,t58259_ok,t58260_ok]
  decide +kernel
def t29799 : CertTree := (.branch false t58251 [(2,t58252),(3,t58253),(6,t58254),(7,t58255)])
theorem t29799_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,0,4,6] [] [] t29799 = true := by
  dsimp only [t29799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58251_ok,t58252_ok,t58253_ok,t58254_ok,t58255_ok]
  decide +kernel
def t29798 : CertTree := (.branch false t58246 [(2,t58247),(5,t58248),(6,t58249),(7,t58250)])
theorem t29798_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,0,4,6] [] [] t29798 = true := by
  dsimp only [t29798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58246_ok,t58247_ok,t58248_ok,t58249_ok,t58250_ok]
  decide +kernel
def t29797 : CertTree := (.conflictDup 0 3 8 10)
theorem t29797_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,0,4,6] [] [] t29797 = true := by
  decide +kernel
def t29796 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29796_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,0,4,6] [7] [] t29796 = true := by
  decide +kernel
def t29795 : CertTree := (.branch false t58241 [(2,t58242),(3,t58243),(5,t58244),(6,t58245)])
theorem t29795_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,6,4,7] [] [] t29795 = true := by
  dsimp only [t29795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58241_ok,t58242_ok,t58243_ok,t58244_ok,t58245_ok]
  decide +kernel
def t29794 : CertTree := (.branch false t58236 [(2,t58237),(3,t58238),(5,t58239),(9,t58240)])
theorem t29794_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,6,4,0] [] [] t29794 = true := by
  dsimp only [t29794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58236_ok,t58237_ok,t58238_ok,t58239_ok,t58240_ok]
  decide +kernel
def t29793 : CertTree := (.branch false t58231 [(2,t58232),(3,t58233),(6,t58234),(9,t58235)])
theorem t29793_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,6,4,0] [] [] t29793 = true := by
  dsimp only [t29793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58231_ok,t58232_ok,t58233_ok,t58234_ok,t58235_ok]
  decide +kernel
def t29792 : CertTree := (.branch false t58226 [(2,t58227),(5,t58228),(6,t58229),(9,t58230)])
theorem t29792_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,6,4,0] [] [] t29792 = true := by
  dsimp only [t29792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58226_ok,t58227_ok,t58228_ok,t58229_ok,t58230_ok]
  decide +kernel
def t29791 : CertTree := (.conflictDup 0 3 7 9)
theorem t29791_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,6,4,0] [] [] t29791 = true := by
  decide +kernel
def t29790 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29790_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,6,4,0] [7] [] t29790 = true := by
  decide +kernel
def t12321 : CertTree := (.branch false t29832 [(2,t29833),(4,t29834),(5,t29835),(7,t29836),(9,t29837)])
theorem t12321_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,5,0,4,0] [] [] t12321 = true := by
  dsimp only [t12321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29832_ok,t29833_ok,t29834_ok,t29835_ok,t29836_ok,t29837_ok]
  decide +kernel
def t12320 : CertTree := (.dual 5 [(1,p 0x2a529254941c79a58841842082102),(2,p 0x294a1a294a)] [])
theorem t12320_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,5,0,4,0] [] [] t12320 = true := by
  decide +kernel
def t12319 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t12319_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,0,4,0] [6] [] t12319 = true := by
  decide +kernel
def t12311 : CertTree := (.branch false t29796 [(2,t29797),(3,t29798),(5,t29799),(6,t29800),(7,t29801)])
theorem t12311_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,0,4,6] [] [] t12311 = true := by
  dsimp only [t12311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29796_ok,t29797_ok,t29798_ok,t29799_ok,t29800_ok,t29801_ok]
  decide +kernel
def t12310 : CertTree := (.branch false t29790 [(2,t29791),(3,t29792),(5,t29793),(6,t29794),(9,t29795)])
theorem t12310_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,6,4,0] [] [] t12310 = true := by
  dsimp only [t12310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29790_ok,t29791_ok,t29792_ok,t29793_ok,t29794_ok,t29795_ok]
  decide +kernel
end Pure11L72
