import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229823 : CertTree := (.conflictDup 2 4 7 10)
theorem t229823_ok : checkTreeNode 11 72 17 [4,9,10,11,1,6,8,16,3,2] [] [] t229823 = true := by
  decide +kernel
def t229822 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229822_ok : checkTreeNode 11 72 17 [4,9,10,11,1,6,8,0,3,2] [16] [] t229822 = true := by
  decide +kernel
def t228450 : CertTree := (.branch false t229822 [(7,t229823)])
theorem t228450_ok : checkTreeNode 11 72 16 [4,9,10,11,1,6,8,0,3,2] [] [] t228450 = true := by
  dsimp only [t228450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229822_ok,t229823_ok]
  decide +kernel
def t225781 : CertTree := (.advance 4 7 t228450)
theorem t225781_ok : checkTreeNode 11 72 15 [4,9,10,11,1,6,8,0,3,2] [] [] t225781 = true := by
  dsimp only [t225781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228450_ok]
  decide +kernel
def t225780 : CertTree := (.conflictDup 3 6 7 9)
theorem t225780_ok : checkTreeNode 11 72 15 [4,8,13,10,1,6,9,14,3,2] [] [] t225780 = true := by
  decide +kernel
def t225779 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225779_ok : checkTreeNode 11 72 15 [4,8,13,10,1,6,9,0,3,2] [14] [] t225779 = true := by
  decide +kernel
def t225778 : CertTree := (.conflictDup 5 7 7 9)
theorem t225778_ok : checkTreeNode 11 72 15 [4,8,13,9,1,6,11,14,3,2] [] [] t225778 = true := by
  decide +kernel
def t225777 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225777_ok : checkTreeNode 11 72 15 [4,8,13,9,1,6,11,0,3,2] [14] [] t225777 = true := by
  decide +kernel
def t225776 : CertTree := (.conflictDup 1 3 6 8)
theorem t225776_ok : checkTreeNode 11 72 15 [4,8,14,6,1,10,9,13,3,2] [] [] t225776 = true := by
  decide +kernel
def t225775 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t225775_ok : checkTreeNode 11 72 15 [4,8,0,6,1,10,9,13,3,2] [14] [] t225775 = true := by
  decide +kernel
def t220250 : CertTree := (.advance 5 7 t225781)
theorem t220250_ok : checkTreeNode 11 72 14 [4,9,10,11,1,6,8,0,3,2] [] [] t220250 = true := by
  dsimp only [t220250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225781_ok]
  decide +kernel
def t220249 : CertTree := (.conflictDup 2 6 6 9)
theorem t220249_ok : checkTreeNode 11 72 14 [4,0,8,10,1,6,13,9,3,2] [] [] t220249 = true := by
  decide +kernel
def t220248 : CertTree := (.conflictDup 0 2 3 6)
theorem t220248_ok : checkTreeNode 11 72 14 [4,13,8,10,1,6,0,9,3,2] [] [] t220248 = true := by
  decide +kernel
def t220247 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220247_ok : checkTreeNode 11 72 14 [4,0,8,10,1,6,0,9,3,2] [13] [] t220247 = true := by
  decide +kernel
def t220246 : CertTree := (.conflictDup 4 7 7 9)
theorem t220246_ok : checkTreeNode 11 72 14 [4,8,0,10,1,6,9,13,3,2] [] [] t220246 = true := by
  decide +kernel
def t220245 : CertTree := (.branch false t225779 [(7,t225780)])
theorem t220245_ok : checkTreeNode 11 72 14 [4,8,13,10,1,6,9,0,3,2] [] [] t220245 = true := by
  dsimp only [t220245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225779_ok,t225780_ok]
  decide +kernel
def t220244 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220244_ok : checkTreeNode 11 72 14 [4,8,0,10,1,6,9,0,3,2] [13] [] t220244 = true := by
  decide +kernel
def t220243 : CertTree := (.conflictDup 4 7 7 10)
theorem t220243_ok : checkTreeNode 11 72 14 [4,8,0,9,1,6,11,13,3,2] [] [] t220243 = true := by
  decide +kernel
def t220242 : CertTree := (.branch false t225777 [(7,t225778)])
theorem t220242_ok : checkTreeNode 11 72 14 [4,8,13,9,1,6,11,0,3,2] [] [] t220242 = true := by
  dsimp only [t220242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225777_ok,t225778_ok]
  decide +kernel
def t220241 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t220241_ok : checkTreeNode 11 72 14 [4,8,0,9,1,6,11,0,3,2] [13] [] t220241 = true := by
  decide +kernel
def t220240 : CertTree := (.conflictDup 3 6 7 9)
theorem t220240_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,0,13,3,2] [] [] t220240 = true := by
  decide +kernel
def t220239 : CertTree := (.conflictDup 1 3 5 7)
theorem t220239_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,13,0,3,2] [] [] t220239 = true := by
  decide +kernel
def t220238 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t220238_ok : checkTreeNode 11 72 14 [4,8,11,9,1,6,0,0,3,2] [13] [] t220238 = true := by
  decide +kernel
def t220237 : CertTree := (.branch false t225775 [(2,t225776)])
theorem t220237_ok : checkTreeNode 11 72 14 [4,8,0,6,1,10,9,13,3,2] [] [] t220237 = true := by
  dsimp only [t220237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225775_ok,t225776_ok]
  decide +kernel
def t220236 : CertTree := (.conflictDup 2 4 5 7)
theorem t220236_ok : checkTreeNode 11 72 14 [4,8,13,6,1,10,9,0,3,2] [] [] t220236 = true := by
  decide +kernel
def t220235 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220235_ok : checkTreeNode 11 72 14 [4,8,0,6,1,10,9,0,3,2] [13] [] t220235 = true := by
  decide +kernel
def t220234 : CertTree := (.conflictDup 3 6 7 9)
theorem t220234_ok : checkTreeNode 11 72 14 [4,8,0,6,1,9,11,13,3,2] [] [] t220234 = true := by
  decide +kernel
def t220233 : CertTree := (.conflictDup 2 5 5 7)
theorem t220233_ok : checkTreeNode 11 72 14 [4,8,13,6,1,9,11,0,3,2] [] [] t220233 = true := by
  decide +kernel
def t220232 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220232_ok : checkTreeNode 11 72 14 [4,8,0,6,1,9,11,0,3,2] [13] [] t220232 = true := by
  decide +kernel
def t220231 : CertTree := (.conflictDup 2 5 7 10)
theorem t220231_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,0,13,3,2] [] [] t220231 = true := by
  decide +kernel
def t220230 : CertTree := (.conflictDup 0 3 4 7)
theorem t220230_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,13,0,3,2] [] [] t220230 = true := by
  decide +kernel
def t220229 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t220229_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,0,0,3,2] [13] [] t220229 = true := by
  decide +kernel
def t207521 : CertTree := (.conflictDup 0 3 6 9)
theorem t207521_ok : checkTreeNode 11 72 13 [4,10,9,0,1,6,12,8,3,2] [] [] t207521 = true := by
  decide +kernel
def t207520 : CertTree := (.conflictDup 3 5 7 10)
theorem t207520_ok : checkTreeNode 11 72 13 [4,10,9,12,1,6,0,8,3,2] [] [] t207520 = true := by
  decide +kernel
def t207519 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t207519_ok : checkTreeNode 11 72 13 [4,10,9,0,1,6,0,8,3,2] [12] [] t207519 = true := by
  decide +kernel
def t207518 : CertTree := (.conflictDup 3 6 7 10)
theorem t207518_ok : checkTreeNode 11 72 13 [4,9,0,10,1,6,8,12,3,2] [] [] t207518 = true := by
  decide +kernel
def t207517 : CertTree := (.conflictDup 0 3 3 7)
theorem t207517_ok : checkTreeNode 11 72 13 [4,9,12,10,1,6,8,0,3,2] [] [] t207517 = true := by
  decide +kernel
def t207516 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207516_ok : checkTreeNode 11 72 13 [4,9,0,10,1,6,8,0,3,2] [12] [] t207516 = true := by
  decide +kernel
def t207515 : CertTree := (.advance 0 2 t220250)
theorem t207515_ok : checkTreeNode 11 72 13 [4,9,10,11,1,6,8,0,3,2] [] [] t207515 = true := by
  dsimp only [t207515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220250_ok]
  decide +kernel
def t207514 : CertTree := (.conflictDup 2 4 5 7)
theorem t207514_ok : checkTreeNode 11 72 13 [4,0,10,8,1,6,12,11,3,2] [] [] t207514 = true := by
  decide +kernel
def t207513 : CertTree := (.conflictDup 0 2 7 10)
theorem t207513_ok : checkTreeNode 11 72 13 [4,12,10,8,1,6,0,11,3,2] [] [] t207513 = true := by
  decide +kernel
def t207512 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t207512_ok : checkTreeNode 11 72 13 [4,0,10,8,1,6,0,11,3,2] [12] [] t207512 = true := by
  decide +kernel
def t207511 : CertTree := (.conflictDup 5 7 7 10)
theorem t207511_ok : checkTreeNode 11 72 13 [4,10,0,8,1,6,11,12,3,2] [] [] t207511 = true := by
  decide +kernel
def t207510 : CertTree := (.conflictDup 0 3 3 7)
theorem t207510_ok : checkTreeNode 11 72 13 [4,10,12,8,1,6,11,0,3,2] [] [] t207510 = true := by
  decide +kernel
def t207509 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207509_ok : checkTreeNode 11 72 13 [4,10,0,8,1,6,11,0,3,2] [12] [] t207509 = true := by
  decide +kernel
def t207508 : CertTree := (.conflictDup 3 6 7 9)
theorem t207508_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,0,12,3,2] [] [] t207508 = true := by
  decide +kernel
def t207507 : CertTree := (.conflictDup 2 4 4 7)
theorem t207507_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,12,0,3,2] [] [] t207507 = true := by
  decide +kernel
def t207506 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t207506_ok : checkTreeNode 11 72 13 [4,10,11,8,1,6,0,0,3,2] [12] [] t207506 = true := by
  decide +kernel
def t207505 : CertTree := (.branch false t220247 [(1,t220248),(6,t220249)])
theorem t207505_ok : checkTreeNode 11 72 13 [4,0,8,10,1,6,0,9,3,2] [] [] t207505 = true := by
  dsimp only [t207505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220247_ok,t220248_ok,t220249_ok]
  decide +kernel
def t207504 : CertTree := (.conflictDup 2 4 7 10)
theorem t207504_ok : checkTreeNode 11 72 13 [4,11,8,9,1,6,0,12,3,2] [] [] t207504 = true := by
  decide +kernel
def t207503 : CertTree := (.conflictDup 2 5 5 7)
theorem t207503_ok : checkTreeNode 11 72 13 [4,11,8,9,1,6,12,0,3,2] [] [] t207503 = true := by
  decide +kernel
def t207502 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t207502_ok : checkTreeNode 11 72 13 [4,11,8,9,1,6,0,0,3,2] [12] [] t207502 = true := by
  decide +kernel
def t207501 : CertTree := (.branch false t220244 [(2,t220245),(7,t220246)])
theorem t207501_ok : checkTreeNode 11 72 13 [4,8,0,10,1,6,9,0,3,2] [] [] t207501 = true := by
  dsimp only [t207501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220244_ok,t220245_ok,t220246_ok]
  decide +kernel
def t207500 : CertTree := (.branch false t220241 [(2,t220242),(7,t220243)])
theorem t207500_ok : checkTreeNode 11 72 13 [4,8,0,9,1,6,11,0,3,2] [] [] t207500 = true := by
  dsimp only [t207500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220241_ok,t220242_ok,t220243_ok]
  decide +kernel
def t207499 : CertTree := (.branch false t220238 [(6,t220239),(7,t220240)])
theorem t207499_ok : checkTreeNode 11 72 13 [4,8,11,9,1,6,0,0,3,2] [] [] t207499 = true := by
  dsimp only [t207499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220238_ok,t220239_ok,t220240_ok]
  decide +kernel
def t207498 : CertTree := (.conflictDup 4 6 7 10)
theorem t207498_ok : checkTreeNode 11 72 13 [4,10,0,6,1,12,9,8,3,2] [] [] t207498 = true := by
  decide +kernel
def t207497 : CertTree := (.conflictDup 1 3 6 10)
theorem t207497_ok : checkTreeNode 11 72 13 [4,10,12,6,1,0,9,8,3,2] [] [] t207497 = true := by
  decide +kernel
def t207496 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207496_ok : checkTreeNode 11 72 13 [4,10,0,6,1,0,9,8,3,2] [12] [] t207496 = true := by
  decide +kernel
def t207495 : CertTree := (.conflictDup 5 7 7 10)
theorem t207495_ok : checkTreeNode 11 72 13 [4,11,0,6,1,9,8,12,3,2] [] [] t207495 = true := by
  decide +kernel
def t207494 : CertTree := (.conflictDup 2 4 4 7)
theorem t207494_ok : checkTreeNode 11 72 13 [4,11,12,6,1,9,8,0,3,2] [] [] t207494 = true := by
  decide +kernel
def t207493 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207493_ok : checkTreeNode 11 72 13 [4,11,0,6,1,9,8,0,3,2] [12] [] t207493 = true := by
  decide +kernel
def t207492 : CertTree := (.conflictDup 3 6 7 10)
theorem t207492_ok : checkTreeNode 11 72 13 [4,0,9,6,1,10,8,12,3,2] [] [] t207492 = true := by
  decide +kernel
def t207491 : CertTree := (.conflictDup 0 3 3 7)
theorem t207491_ok : checkTreeNode 11 72 13 [4,12,9,6,1,10,8,0,3,2] [] [] t207491 = true := by
  decide +kernel
def t207490 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207490_ok : checkTreeNode 11 72 13 [4,0,9,6,1,10,8,0,3,2] [12] [] t207490 = true := by
  decide +kernel
def t207489 : CertTree := (.conflictDup 3 6 7 10)
theorem t207489_ok : checkTreeNode 11 72 13 [4,9,0,6,1,10,8,12,3,2] [] [] t207489 = true := by
  decide +kernel
def t207488 : CertTree := (.conflictDup 2 4 5 7)
theorem t207488_ok : checkTreeNode 11 72 13 [4,9,12,6,1,10,8,0,3,2] [] [] t207488 = true := by
  decide +kernel
def t207487 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207487_ok : checkTreeNode 11 72 13 [4,9,0,6,1,10,8,0,3,2] [12] [] t207487 = true := by
  decide +kernel
def t207486 : CertTree := (.conflictDup 2 5 7 10)
theorem t207486_ok : checkTreeNode 11 72 13 [4,0,10,6,1,8,11,12,3,2] [] [] t207486 = true := by
  decide +kernel
def t207485 : CertTree := (.conflictDup 0 3 3 7)
theorem t207485_ok : checkTreeNode 11 72 13 [4,12,10,6,1,8,11,0,3,2] [] [] t207485 = true := by
  decide +kernel
def t207484 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207484_ok : checkTreeNode 11 72 13 [4,0,10,6,1,8,11,0,3,2] [12] [] t207484 = true := by
  decide +kernel
def t207483 : CertTree := (.conflictDup 3 6 7 9)
theorem t207483_ok : checkTreeNode 11 72 13 [4,10,0,6,1,8,11,12,3,2] [] [] t207483 = true := by
  decide +kernel
def t207482 : CertTree := (.conflictDup 2 5 5 7)
theorem t207482_ok : checkTreeNode 11 72 13 [4,10,12,6,1,8,11,0,3,2] [] [] t207482 = true := by
  decide +kernel
def t207481 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207481_ok : checkTreeNode 11 72 13 [4,10,0,6,1,8,11,0,3,2] [12] [] t207481 = true := by
  decide +kernel
def t207480 : CertTree := (.conflictDup 2 4 7 10)
theorem t207480_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,0,12,3,2] [] [] t207480 = true := by
  decide +kernel
def t207479 : CertTree := (.conflictDup 1 3 4 7)
theorem t207479_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,12,0,3,2] [] [] t207479 = true := by
  decide +kernel
def t207478 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t207478_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,0,0,3,2] [12] [] t207478 = true := by
  decide +kernel
def t207477 : CertTree := (.conflictDup 3 6 7 10)
theorem t207477_ok : checkTreeNode 11 72 13 [4,0,8,6,1,10,9,12,3,2] [] [] t207477 = true := by
  decide +kernel
def t207476 : CertTree := (.conflictDup 1 3 4 7)
theorem t207476_ok : checkTreeNode 11 72 13 [4,12,8,6,1,10,9,0,3,2] [] [] t207476 = true := by
  decide +kernel
def t207475 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207475_ok : checkTreeNode 11 72 13 [4,0,8,6,1,10,9,0,3,2] [12] [] t207475 = true := by
  decide +kernel
def t207474 : CertTree := (.conflictDup 2 5 7 9)
theorem t207474_ok : checkTreeNode 11 72 13 [4,0,8,6,1,9,11,12,3,2] [] [] t207474 = true := by
  decide +kernel
def t207473 : CertTree := (.conflictDup 1 3 5 7)
theorem t207473_ok : checkTreeNode 11 72 13 [4,12,8,6,1,9,11,0,3,2] [] [] t207473 = true := by
  decide +kernel
def t207472 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t207472_ok : checkTreeNode 11 72 13 [4,0,8,6,1,9,11,0,3,2] [12] [] t207472 = true := by
  decide +kernel
def t207471 : CertTree := (.branch false t220235 [(2,t220236),(7,t220237)])
theorem t207471_ok : checkTreeNode 11 72 13 [4,8,0,6,1,10,9,0,3,2] [] [] t207471 = true := by
  dsimp only [t207471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220235_ok,t220236_ok,t220237_ok]
  decide +kernel
def t207470 : CertTree := (.branch false t220232 [(2,t220233),(7,t220234)])
theorem t207470_ok : checkTreeNode 11 72 13 [4,8,0,6,1,9,11,0,3,2] [] [] t207470 = true := by
  dsimp only [t207470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220232_ok,t220233_ok,t220234_ok]
  decide +kernel
def t207469 : CertTree := (.branch false t220229 [(6,t220230),(7,t220231)])
theorem t207469_ok : checkTreeNode 11 72 13 [4,8,11,6,1,9,0,0,3,2] [] [] t207469 = true := by
  dsimp only [t207469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220229_ok,t220230_ok,t220231_ok]
  decide +kernel
def t183119 : CertTree := (.branch false t207519 [(3,t207520),(6,t207521)])
theorem t183119_ok : checkTreeNode 11 72 12 [4,10,9,0,1,6,0,8,3,2] [] [] t183119 = true := by
  dsimp only [t183119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207519_ok,t207520_ok,t207521_ok]
  decide +kernel
def t183118 : CertTree := (.branch false t207516 [(2,t207517),(7,t207518)])
theorem t183118_ok : checkTreeNode 11 72 12 [4,9,0,10,1,6,8,0,3,2] [] [] t183118 = true := by
  dsimp only [t183118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207516_ok,t207517_ok,t207518_ok]
  decide +kernel
def t183117 : CertTree := (.conflictDup 5 7 7 9)
theorem t183117_ok : checkTreeNode 11 72 12 [4,9,10,0,1,6,8,11,3,2] [] [] t183117 = true := by
  decide +kernel
def t183116 : CertTree := (.advance 3 5 t207515)
theorem t183116_ok : checkTreeNode 11 72 12 [4,9,10,11,1,6,8,0,3,2] [] [] t183116 = true := by
  dsimp only [t183116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207515_ok]
  decide +kernel
def t183115 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183115_ok : checkTreeNode 11 72 12 [4,9,10,0,1,6,8,0,3,2] [11] [] t183115 = true := by
  decide +kernel
def t183114 : CertTree := (.branch false t207512 [(1,t207513),(6,t207514)])
theorem t183114_ok : checkTreeNode 11 72 12 [4,0,10,8,1,6,0,11,3,2] [] [] t183114 = true := by
  dsimp only [t183114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207512_ok,t207513_ok,t207514_ok]
  decide +kernel
def t183113 : CertTree := (.conflictDup 2 4 4 7)
theorem t183113_ok : checkTreeNode 11 72 12 [4,0,10,8,1,6,11,0,3,2] [] [] t183113 = true := by
  decide +kernel
def t183112 : CertTree := (.conflictDup 0 2 3 6)
theorem t183112_ok : checkTreeNode 11 72 12 [4,11,10,8,1,6,0,0,3,2] [] [] t183112 = true := by
  decide +kernel
def t183111 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183111_ok : checkTreeNode 11 72 12 [4,0,10,8,1,6,0,0,3,2] [11] [] t183111 = true := by
  decide +kernel
def t183110 : CertTree := (.conflictDup 0 2 7 9)
theorem t183110_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,0,11,3,2] [] [] t183110 = true := by
  decide +kernel
def t183109 : CertTree := (.branch false t207509 [(2,t207510),(7,t207511)])
theorem t183109_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,11,0,3,2] [] [] t183109 = true := by
  dsimp only [t183109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207509_ok,t207510_ok,t207511_ok]
  decide +kernel
def t183108 : CertTree := (.branch false t207506 [(6,t207507),(7,t207508)])
theorem t183108_ok : checkTreeNode 11 72 12 [4,10,11,8,1,6,0,0,3,2] [] [] t183108 = true := by
  dsimp only [t183108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207506_ok,t207507_ok,t207508_ok]
  decide +kernel
def t183107 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t183107_ok : checkTreeNode 11 72 12 [4,10,0,8,1,6,0,0,3,2] [11] [] t183107 = true := by
  decide +kernel
def t183106 : CertTree := (.advance 7 9 t207505)
theorem t183106_ok : checkTreeNode 11 72 12 [4,0,8,10,1,6,0,9,3,2] [] [] t183106 = true := by
  dsimp only [t183106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207505_ok]
  decide +kernel
def t183105 : CertTree := (.conflictDup 4 7 7 10)
theorem t183105_ok : checkTreeNode 11 72 12 [4,10,8,0,1,6,9,11,3,2] [] [] t183105 = true := by
  decide +kernel
def t183104 : CertTree := (.conflictDup 1 3 3 6)
theorem t183104_ok : checkTreeNode 11 72 12 [4,10,8,11,1,6,9,0,3,2] [] [] t183104 = true := by
  decide +kernel
def t183103 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t183103_ok : checkTreeNode 11 72 12 [4,10,8,0,1,6,9,0,3,2] [11] [] t183103 = true := by
  decide +kernel
def t183102 : CertTree := (.conflictDup 3 6 7 10)
theorem t183102_ok : checkTreeNode 11 72 12 [4,0,8,9,1,6,0,11,3,2] [] [] t183102 = true := by
  decide +kernel
def t183101 : CertTree := (.conflictDup 2 4 5 7)
theorem t183101_ok : checkTreeNode 11 72 12 [4,0,8,9,1,6,11,0,3,2] [] [] t183101 = true := by
  decide +kernel
def t183100 : CertTree := (.branch false t207502 [(6,t207503),(7,t207504)])
theorem t183100_ok : checkTreeNode 11 72 12 [4,11,8,9,1,6,0,0,3,2] [] [] t183100 = true := by
  dsimp only [t183100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207502_ok,t207503_ok,t207504_ok]
  decide +kernel
def t183099 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183099_ok : checkTreeNode 11 72 12 [4,0,8,9,1,6,0,0,3,2] [11] [] t183099 = true := by
  decide +kernel
def t183098 : CertTree := (.advance 0 2 t207501)
theorem t183098_ok : checkTreeNode 11 72 12 [4,8,0,10,1,6,9,0,3,2] [] [] t183098 = true := by
  dsimp only [t183098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207501_ok]
  decide +kernel
def t183097 : CertTree := (.conflictDup 4 7 7 10)
theorem t183097_ok : checkTreeNode 11 72 12 [4,8,10,0,1,6,9,11,3,2] [] [] t183097 = true := by
  decide +kernel
def t183096 : CertTree := (.conflictDup 1 3 3 6)
theorem t183096_ok : checkTreeNode 11 72 12 [4,8,10,11,1,6,9,0,3,2] [] [] t183096 = true := by
  decide +kernel
def t183095 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t183095_ok : checkTreeNode 11 72 12 [4,8,10,0,1,6,9,0,3,2] [11] [] t183095 = true := by
  decide +kernel
def t183094 : CertTree := (.conflictDup 3 6 7 10)
theorem t183094_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,0,11,3,2] [] [] t183094 = true := by
  decide +kernel
def t183093 : CertTree := (.advance 0 2 t207500)
theorem t183093_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,11,0,3,2] [] [] t183093 = true := by
  dsimp only [t183093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207500_ok]
  decide +kernel
def t183092 : CertTree := (.advance 0 2 t207499)
theorem t183092_ok : checkTreeNode 11 72 12 [4,8,11,9,1,6,0,0,3,2] [] [] t183092 = true := by
  dsimp only [t183092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207499_ok]
  decide +kernel
def t183091 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t183091_ok : checkTreeNode 11 72 12 [4,8,0,9,1,6,0,0,3,2] [11] [] t183091 = true := by
  decide +kernel
def t183090 : CertTree := (.conflictDup 0 3 6 8)
theorem t183090_ok : checkTreeNode 11 72 12 [4,8,9,0,1,6,11,10,3,2] [] [] t183090 = true := by
  decide +kernel
def t183089 : CertTree := (.conflictDup 0 2 3 5)
theorem t183089_ok : checkTreeNode 11 72 12 [4,8,9,11,1,6,0,10,3,2] [] [] t183089 = true := by
  decide +kernel
def t183088 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t183088_ok : checkTreeNode 11 72 12 [4,8,9,0,1,6,0,10,3,2] [11] [] t183088 = true := by
  decide +kernel
def t183087 : CertTree := (.branch false t207496 [(2,t207497),(5,t207498)])
theorem t183087_ok : checkTreeNode 11 72 12 [4,10,0,6,1,0,9,8,3,2] [] [] t183087 = true := by
  dsimp only [t183087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207496_ok,t207497_ok,t207498_ok]
  decide +kernel
def t183086 : CertTree := (.conflictDup 3 6 7 10)
theorem t183086_ok : checkTreeNode 11 72 12 [4,0,0,6,1,9,8,11,3,2] [] [] t183086 = true := by
  decide +kernel
def t183085 : CertTree := (.conflictDup 2 4 5 7)
theorem t183085_ok : checkTreeNode 11 72 12 [4,0,11,6,1,9,8,0,3,2] [] [] t183085 = true := by
  decide +kernel
def t183084 : CertTree := (.branch false t207493 [(2,t207494),(7,t207495)])
theorem t183084_ok : checkTreeNode 11 72 12 [4,11,0,6,1,9,8,0,3,2] [] [] t183084 = true := by
  dsimp only [t183084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207493_ok,t207494_ok,t207495_ok]
  decide +kernel
def t183083 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t183083_ok : checkTreeNode 11 72 12 [4,0,0,6,1,9,8,0,3,2] [11] [] t183083 = true := by
  decide +kernel
def t183082 : CertTree := (.branch false t207490 [(1,t207491),(7,t207492)])
theorem t183082_ok : checkTreeNode 11 72 12 [4,0,9,6,1,10,8,0,3,2] [] [] t183082 = true := by
  dsimp only [t183082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207490_ok,t207491_ok,t207492_ok]
  decide +kernel
def t183081 : CertTree := (.conflictDup 2 5 7 10)
theorem t183081_ok : checkTreeNode 11 72 12 [4,10,9,6,1,0,8,11,3,2] [] [] t183081 = true := by
  decide +kernel
def t183080 : CertTree := (.conflictDup 1 3 5 7)
theorem t183080_ok : checkTreeNode 11 72 12 [4,10,9,6,1,11,8,0,3,2] [] [] t183080 = true := by
  decide +kernel
def t183079 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183079_ok : checkTreeNode 11 72 12 [4,10,9,6,1,0,8,0,3,2] [11] [] t183079 = true := by
  decide +kernel
def t183078 : CertTree := (.branch false t207487 [(2,t207488),(7,t207489)])
theorem t183078_ok : checkTreeNode 11 72 12 [4,9,0,6,1,10,8,0,3,2] [] [] t183078 = true := by
  dsimp only [t183078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207487_ok,t207488_ok,t207489_ok]
  decide +kernel
def t183077 : CertTree := (.conflictDup 2 4 7 10)
theorem t183077_ok : checkTreeNode 11 72 12 [4,9,10,6,1,0,8,11,3,2] [] [] t183077 = true := by
  decide +kernel
def t183076 : CertTree := (.conflictDup 1 3 5 7)
theorem t183076_ok : checkTreeNode 11 72 12 [4,9,10,6,1,11,8,0,3,2] [] [] t183076 = true := by
  decide +kernel
def t183075 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183075_ok : checkTreeNode 11 72 12 [4,9,10,6,1,0,8,0,3,2] [11] [] t183075 = true := by
  decide +kernel
def t183074 : CertTree := (.dual 10 [(1,p 0x6962882)] [])
theorem t183074_ok : checkTreeNode 11 72 12 [4,0,0,6,1,8,10,11,3,2] [] [] t183074 = true := by
  decide +kernel
def t183073 : CertTree := (.conflictDup 2 5 5 7)
theorem t183073_ok : checkTreeNode 11 72 12 [4,0,11,6,1,8,10,0,3,2] [] [] t183073 = true := by
  decide +kernel
def t183072 : CertTree := (.conflictDup 0 2 3 6)
theorem t183072_ok : checkTreeNode 11 72 12 [4,11,0,6,1,8,10,0,3,2] [] [] t183072 = true := by
  decide +kernel
def t183071 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t183071_ok : checkTreeNode 11 72 12 [4,0,0,6,1,8,10,0,3,2] [11] [] t183071 = true := by
  decide +kernel
def t183070 : CertTree := (.conflictDup 2 4 7 10)
theorem t183070_ok : checkTreeNode 11 72 12 [4,0,10,6,1,8,0,11,3,2] [] [] t183070 = true := by
  decide +kernel
def t183069 : CertTree := (.branch false t207484 [(1,t207485),(7,t207486)])
theorem t183069_ok : checkTreeNode 11 72 12 [4,0,10,6,1,8,11,0,3,2] [] [] t183069 = true := by
  dsimp only [t183069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207484_ok,t207485_ok,t207486_ok]
  decide +kernel
def t183068 : CertTree := (.conflictDup 0 2 3 6)
theorem t183068_ok : checkTreeNode 11 72 12 [4,11,10,6,1,8,0,0,3,2] [] [] t183068 = true := by
  decide +kernel
def t183067 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183067_ok : checkTreeNode 11 72 12 [4,0,10,6,1,8,0,0,3,2] [11] [] t183067 = true := by
  decide +kernel
def t183066 : CertTree := (.conflictDup 0 2 7 9)
theorem t183066_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,0,11,3,2] [] [] t183066 = true := by
  decide +kernel
def t183065 : CertTree := (.branch false t207481 [(2,t207482),(7,t207483)])
theorem t183065_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,11,0,3,2] [] [] t183065 = true := by
  dsimp only [t183065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207481_ok,t207482_ok,t207483_ok]
  decide +kernel
def t183064 : CertTree := (.branch false t207478 [(6,t207479),(7,t207480)])
theorem t183064_ok : checkTreeNode 11 72 12 [4,10,11,6,1,8,0,0,3,2] [] [] t183064 = true := by
  dsimp only [t183064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207478_ok,t207479_ok,t207480_ok]
  decide +kernel
def t183063 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t183063_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,0,0,3,2] [11] [] t183063 = true := by
  decide +kernel
def t183062 : CertTree := (.branch false t207475 [(1,t207476),(7,t207477)])
theorem t183062_ok : checkTreeNode 11 72 12 [4,0,8,6,1,10,9,0,3,2] [] [] t183062 = true := by
  dsimp only [t183062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207475_ok,t207476_ok,t207477_ok]
  decide +kernel
def t183061 : CertTree := (.conflictDup 3 6 7 10)
theorem t183061_ok : checkTreeNode 11 72 12 [4,0,8,6,1,9,0,11,3,2] [] [] t183061 = true := by
  decide +kernel
def t183060 : CertTree := (.branch false t207472 [(1,t207473),(7,t207474)])
theorem t183060_ok : checkTreeNode 11 72 12 [4,0,8,6,1,9,11,0,3,2] [] [] t183060 = true := by
  dsimp only [t183060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207472_ok,t207473_ok,t207474_ok]
  decide +kernel
def t183059 : CertTree := (.conflictDup 0 2 2 5)
theorem t183059_ok : checkTreeNode 11 72 12 [4,11,8,6,1,9,0,0,3,2] [] [] t183059 = true := by
  decide +kernel
def t183058 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t183058_ok : checkTreeNode 11 72 12 [4,0,8,6,1,9,0,0,3,2] [11] [] t183058 = true := by
  decide +kernel
def t183057 : CertTree := (.conflictDup 0 2 4 6)
theorem t183057_ok : checkTreeNode 11 72 12 [4,8,0,6,1,11,9,10,3,2] [] [] t183057 = true := by
  decide +kernel
def t183056 : CertTree := (.conflictDup 1 3 6 8)
theorem t183056_ok : checkTreeNode 11 72 12 [4,8,11,6,1,0,9,10,3,2] [] [] t183056 = true := by
  decide +kernel
def t183055 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t183055_ok : checkTreeNode 11 72 12 [4,8,0,6,1,0,9,10,3,2] [11] [] t183055 = true := by
  decide +kernel
def t183054 : CertTree := (.advance 0 2 t207471)
theorem t183054_ok : checkTreeNode 11 72 12 [4,8,0,6,1,10,9,0,3,2] [] [] t183054 = true := by
  dsimp only [t183054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207471_ok]
  decide +kernel
def t183053 : CertTree := (.conflictDup 2 4 7 10)
theorem t183053_ok : checkTreeNode 11 72 12 [4,8,10,6,1,0,9,11,3,2] [] [] t183053 = true := by
  decide +kernel
def t183052 : CertTree := (.conflictDup 0 2 4 6)
theorem t183052_ok : checkTreeNode 11 72 12 [4,8,10,6,1,11,9,0,3,2] [] [] t183052 = true := by
  decide +kernel
def t183051 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183051_ok : checkTreeNode 11 72 12 [4,8,10,6,1,0,9,0,3,2] [11] [] t183051 = true := by
  decide +kernel
def t183050 : CertTree := (.conflictDup 3 6 7 10)
theorem t183050_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,0,11,3,2] [] [] t183050 = true := by
  decide +kernel
def t183049 : CertTree := (.advance 0 2 t207470)
theorem t183049_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,11,0,3,2] [] [] t183049 = true := by
  dsimp only [t183049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207470_ok]
  decide +kernel
def t183048 : CertTree := (.advance 0 2 t207469)
theorem t183048_ok : checkTreeNode 11 72 12 [4,8,11,6,1,9,0,0,3,2] [] [] t183048 = true := by
  dsimp only [t183048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207469_ok]
  decide +kernel
def t183047 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t183047_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,0,0,3,2] [11] [] t183047 = true := by
  decide +kernel
def t183046 : CertTree := (.conflictDup 2 5 7 10)
theorem t183046_ok : checkTreeNode 11 72 12 [4,8,9,6,1,0,10,11,3,2] [] [] t183046 = true := by
  decide +kernel
def t183045 : CertTree := (.conflictDup 0 3 5 7)
theorem t183045_ok : checkTreeNode 11 72 12 [4,8,9,6,1,11,10,0,3,2] [] [] t183045 = true := by
  decide +kernel
def t183044 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183044_ok : checkTreeNode 11 72 12 [4,8,9,6,1,0,10,0,3,2] [11] [] t183044 = true := by
  decide +kernel
def t150204 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t150204_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,10,8,3,2] [] [] t150204 = true := by
  decide +kernel
def t150203 : CertTree := (.conflictDup 3 5 7 9)
theorem t150203_ok : checkTreeNode 11 72 11 [4,0,9,10,1,6,0,8,3,2] [] [] t150203 = true := by
  decide +kernel
def t150202 : CertTree := (.advance 7 9 t183119)
theorem t150202_ok : checkTreeNode 11 72 11 [4,10,9,0,1,6,0,8,3,2] [] [] t150202 = true := by
  dsimp only [t150202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183119_ok]
  decide +kernel
def t150201 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t150201_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,0,8,3,2] [10] [] t150201 = true := by
  decide +kernel
def t150200 : CertTree := (.conflictDup 4 7 7 10)
theorem t150200_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,8,10,3,2] [] [] t150200 = true := by
  decide +kernel
def t150199 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t150199_ok : checkTreeNode 11 72 11 [4,0,9,10,1,6,8,0,3,2] [] [] t150199 = true := by
  decide +kernel
def t150198 : CertTree := (.conflictDup 0 2 5 7)
theorem t150198_ok : checkTreeNode 11 72 11 [4,10,9,0,1,6,8,0,3,2] [] [] t150198 = true := by
  decide +kernel
def t150197 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150197_ok : checkTreeNode 11 72 11 [4,0,9,0,1,6,8,0,3,2] [10] [] t150197 = true := by
  decide +kernel
def t150196 : CertTree := (.conflictDup 4 7 7 10)
theorem t150196_ok : checkTreeNode 11 72 11 [4,9,0,0,1,6,8,10,3,2] [] [] t150196 = true := by
  decide +kernel
def t150195 : CertTree := (.advance 3 5 t183118)
theorem t150195_ok : checkTreeNode 11 72 11 [4,9,0,10,1,6,8,0,3,2] [] [] t150195 = true := by
  dsimp only [t150195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183118_ok]
  decide +kernel
def t150194 : CertTree := (.branch false t183115 [(3,t183116),(7,t183117)])
theorem t150194_ok : checkTreeNode 11 72 11 [4,9,10,0,1,6,8,0,3,2] [] [] t150194 = true := by
  dsimp only [t150194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183115_ok,t183116_ok,t183117_ok]
  decide +kernel
def t150193 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t150193_ok : checkTreeNode 11 72 11 [4,9,0,0,1,6,8,0,3,2] [10] [] t150193 = true := by
  decide +kernel
def t150192 : CertTree := (.conflictDup 3 6 7 10)
theorem t150192_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,0,10,3,2] [] [] t150192 = true := by
  decide +kernel
def t150191 : CertTree := (.dual 9997 [(714,p 0x2a520e290614828941079a3082),(715,p 0xe1084)] [])
theorem t150191_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,10,0,3,2] [] [] t150191 = true := by
  decide +kernel
def t150190 : CertTree := (.branch false t183111 [(1,t183112),(6,t183113),(7,t183114)])
theorem t150190_ok : checkTreeNode 11 72 11 [4,0,10,8,1,6,0,0,3,2] [] [] t150190 = true := by
  dsimp only [t150190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183111_ok,t183112_ok,t183113_ok,t183114_ok]
  decide +kernel
def t150189 : CertTree := (.branch false t183107 [(2,t183108),(6,t183109),(7,t183110)])
theorem t150189_ok : checkTreeNode 11 72 11 [4,10,0,8,1,6,0,0,3,2] [] [] t150189 = true := by
  dsimp only [t150189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183107_ok,t183108_ok,t183109_ok,t183110_ok]
  decide +kernel
def t150188 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t150188_ok : checkTreeNode 11 72 11 [4,0,0,8,1,6,0,0,3,2] [10] [] t150188 = true := by
  decide +kernel
def t150187 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t150187_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,10,9,3,2] [] [] t150187 = true := by
  decide +kernel
def t150186 : CertTree := (.advance 3 5 t183106)
theorem t150186_ok : checkTreeNode 11 72 11 [4,0,8,10,1,6,0,9,3,2] [] [] t150186 = true := by
  dsimp only [t150186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183106_ok]
  decide +kernel
def t150185 : CertTree := (.conflictDup 0 2 7 10)
theorem t150185_ok : checkTreeNode 11 72 11 [4,10,8,0,1,6,0,9,3,2] [] [] t150185 = true := by
  decide +kernel
def t150184 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t150184_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,0,9,3,2] [10] [] t150184 = true := by
  decide +kernel
def t150183 : CertTree := (.conflictDup 5 7 7 10)
theorem t150183_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,9,10,3,2] [] [] t150183 = true := by
  decide +kernel
def t150182 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t150182_ok : checkTreeNode 11 72 11 [4,0,8,10,1,6,9,0,3,2] [] [] t150182 = true := by
  decide +kernel
def t150181 : CertTree := (.branch false t183103 [(3,t183104),(7,t183105)])
theorem t150181_ok : checkTreeNode 11 72 11 [4,10,8,0,1,6,9,0,3,2] [] [] t150181 = true := by
  dsimp only [t150181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183103_ok,t183104_ok,t183105_ok]
  decide +kernel
def t150180 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150180_ok : checkTreeNode 11 72 11 [4,0,8,0,1,6,9,0,3,2] [10] [] t150180 = true := by
  decide +kernel
def t150179 : CertTree := (.branch false t183099 [(1,t183100),(6,t183101),(7,t183102)])
theorem t150179_ok : checkTreeNode 11 72 11 [4,0,8,9,1,6,0,0,3,2] [] [] t150179 = true := by
  dsimp only [t150179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183099_ok,t183100_ok,t183101_ok,t183102_ok]
  decide +kernel
def t150178 : CertTree := (.conflictDup 0 2 7 9)
theorem t150178_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,0,10,3,2] [] [] t150178 = true := by
  decide +kernel
def t150177 : CertTree := (.conflictDup 1 3 4 7)
theorem t150177_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,10,0,3,2] [] [] t150177 = true := by
  decide +kernel
def t150176 : CertTree := (.conflictDup 1 3 3 6)
theorem t150176_ok : checkTreeNode 11 72 11 [4,9,8,10,1,6,0,0,3,2] [] [] t150176 = true := by
  decide +kernel
def t150175 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t150175_ok : checkTreeNode 11 72 11 [4,9,8,0,1,6,0,0,3,2] [10] [] t150175 = true := by
  decide +kernel
def t150174 : CertTree := (.conflictDup 5 7 7 10)
theorem t150174_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,9,10,3,2] [] [] t150174 = true := by
  decide +kernel
def t150173 : CertTree := (.advance 3 5 t183098)
theorem t150173_ok : checkTreeNode 11 72 11 [4,8,0,10,1,6,9,0,3,2] [] [] t150173 = true := by
  dsimp only [t150173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183098_ok]
  decide +kernel
def t150172 : CertTree := (.branch false t183095 [(3,t183096),(7,t183097)])
theorem t150172_ok : checkTreeNode 11 72 11 [4,8,10,0,1,6,9,0,3,2] [] [] t150172 = true := by
  dsimp only [t150172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183095_ok,t183096_ok,t183097_ok]
  decide +kernel
def t150171 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t150171_ok : checkTreeNode 11 72 11 [4,8,0,0,1,6,9,0,3,2] [10] [] t150171 = true := by
  decide +kernel
def t150170 : CertTree := (.branch false t183091 [(2,t183092),(6,t183093),(7,t183094)])
theorem t150170_ok : checkTreeNode 11 72 11 [4,8,0,9,1,6,0,0,3,2] [] [] t150170 = true := by
  dsimp only [t150170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183091_ok,t183092_ok,t183093_ok,t183094_ok]
  decide +kernel
def t150169 : CertTree := (.branch false t183088 [(3,t183089),(6,t183090)])
theorem t150169_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,0,10,3,2] [] [] t150169 = true := by
  dsimp only [t150169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183088_ok,t183089_ok,t183090_ok]
  decide +kernel
def t150168 : CertTree := (.conflictDup 1 3 4 7)
theorem t150168_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,10,0,3,2] [] [] t150168 = true := by
  decide +kernel
def t150167 : CertTree := (.conflictDup 1 3 3 6)
theorem t150167_ok : checkTreeNode 11 72 11 [4,8,9,10,1,6,0,0,3,2] [] [] t150167 = true := by
  decide +kernel
def t150166 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t150166_ok : checkTreeNode 11 72 11 [4,8,9,0,1,6,0,0,3,2] [10] [] t150166 = true := by
  decide +kernel
def t150165 : CertTree := (.conflictDup 4 6 7 9)
theorem t150165_ok : checkTreeNode 11 72 11 [4,0,0,6,1,10,9,8,3,2] [] [] t150165 = true := by
  decide +kernel
def t150164 : CertTree := (.conflictDup 2 5 6 8)
theorem t150164_ok : checkTreeNode 11 72 11 [4,0,10,6,1,0,9,8,3,2] [] [] t150164 = true := by
  decide +kernel
def t150163 : CertTree := (.advance 7 9 t183087)
theorem t150163_ok : checkTreeNode 11 72 11 [4,10,0,6,1,0,9,8,3,2] [] [] t150163 = true := by
  dsimp only [t150163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183087_ok]
  decide +kernel
def t150162 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t150162_ok : checkTreeNode 11 72 11 [4,0,0,6,1,0,9,8,3,2] [10] [] t150162 = true := by
  decide +kernel
def t150161 : CertTree := (.conflictDup 3 6 6 8)
theorem t150161_ok : checkTreeNode 11 72 11 [4,0,0,6,1,10,8,9,3,2] [] [] t150161 = true := by
  decide +kernel
def t150160 : CertTree := (.conflictDup 2 5 6 8)
theorem t150160_ok : checkTreeNode 11 72 11 [4,0,10,6,1,0,8,9,3,2] [] [] t150160 = true := by
  decide +kernel
def t150159 : CertTree := (.conflictDup 0 2 7 10)
theorem t150159_ok : checkTreeNode 11 72 11 [4,10,0,6,1,0,8,9,3,2] [] [] t150159 = true := by
  decide +kernel
def t150158 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t150158_ok : checkTreeNode 11 72 11 [4,0,0,6,1,0,8,9,3,2] [10] [] t150158 = true := by
  decide +kernel
def t150157 : CertTree := (.branch false t183083 [(1,t183084),(2,t183085),(7,t183086)])
theorem t150157_ok : checkTreeNode 11 72 11 [4,0,0,6,1,9,8,0,3,2] [] [] t150157 = true := by
  dsimp only [t150157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183083_ok,t183084_ok,t183085_ok,t183086_ok]
  decide +kernel
def t150156 : CertTree := (.conflictDup 2 4 7 10)
theorem t150156_ok : checkTreeNode 11 72 11 [4,0,9,6,1,0,8,10,3,2] [] [] t150156 = true := by
  decide +kernel
def t150155 : CertTree := (.advance 4 6 t183082)
theorem t150155_ok : checkTreeNode 11 72 11 [4,0,9,6,1,10,8,0,3,2] [] [] t150155 = true := by
  dsimp only [t150155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183082_ok]
  decide +kernel
def t150154 : CertTree := (.branch false t183079 [(5,t183080),(7,t183081)])
theorem t150154_ok : checkTreeNode 11 72 11 [4,10,9,6,1,0,8,0,3,2] [] [] t150154 = true := by
  dsimp only [t150154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183079_ok,t183080_ok,t183081_ok]
  decide +kernel
def t150153 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150153_ok : checkTreeNode 11 72 11 [4,0,9,6,1,0,8,0,3,2] [10] [] t150153 = true := by
  decide +kernel
def t150152 : CertTree := (.conflictDup 0 2 7 9)
theorem t150152_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,8,10,3,2] [] [] t150152 = true := by
  decide +kernel
def t150151 : CertTree := (.advance 4 6 t183078)
theorem t150151_ok : checkTreeNode 11 72 11 [4,9,0,6,1,10,8,0,3,2] [] [] t150151 = true := by
  dsimp only [t150151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183078_ok]
  decide +kernel
def t150150 : CertTree := (.branch false t183075 [(5,t183076),(7,t183077)])
theorem t150150_ok : checkTreeNode 11 72 11 [4,9,10,6,1,0,8,0,3,2] [] [] t150150 = true := by
  dsimp only [t150150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183075_ok,t183076_ok,t183077_ok]
  decide +kernel
def t150149 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t150149_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,8,0,3,2] [10] [] t150149 = true := by
  decide +kernel
def t150148 : CertTree := (.conflictDup 3 6 7 10)
theorem t150148_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,0,10,3,2] [] [] t150148 = true := by
  decide +kernel
def t150147 : CertTree := (.branch false t183071 [(1,t183072),(2,t183073),(7,t183074)])
theorem t150147_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,10,0,3,2] [] [] t150147 = true := by
  dsimp only [t150147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183071_ok,t183072_ok,t183073_ok,t183074_ok]
  decide +kernel
def t150146 : CertTree := (.branch false t183067 [(1,t183068),(6,t183069),(7,t183070)])
theorem t150146_ok : checkTreeNode 11 72 11 [4,0,10,6,1,8,0,0,3,2] [] [] t150146 = true := by
  dsimp only [t150146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183067_ok,t183068_ok,t183069_ok,t183070_ok]
  decide +kernel
def t150145 : CertTree := (.branch false t183063 [(2,t183064),(6,t183065),(7,t183066)])
theorem t150145_ok : checkTreeNode 11 72 11 [4,10,0,6,1,8,0,0,3,2] [] [] t150145 = true := by
  dsimp only [t150145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183063_ok,t183064_ok,t183065_ok,t183066_ok]
  decide +kernel
def t150144 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t150144_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,0,0,3,2] [10] [] t150144 = true := by
  decide +kernel
def t150143 : CertTree := (.conflictDup 2 5 7 10)
theorem t150143_ok : checkTreeNode 11 72 11 [4,0,8,6,1,0,9,10,3,2] [] [] t150143 = true := by
  decide +kernel
def t150142 : CertTree := (.advance 4 6 t183062)
theorem t150142_ok : checkTreeNode 11 72 11 [4,0,8,6,1,10,9,0,3,2] [] [] t150142 = true := by
  dsimp only [t150142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183062_ok]
  decide +kernel
def t150141 : CertTree := (.conflictDup 0 2 2 4)
theorem t150141_ok : checkTreeNode 11 72 11 [4,10,8,6,1,0,9,0,3,2] [] [] t150141 = true := by
  decide +kernel
def t150140 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t150140_ok : checkTreeNode 11 72 11 [4,0,8,6,1,0,9,0,3,2] [10] [] t150140 = true := by
  decide +kernel
def t150139 : CertTree := (.branch false t183058 [(1,t183059),(6,t183060),(7,t183061)])
theorem t150139_ok : checkTreeNode 11 72 11 [4,0,8,6,1,9,0,0,3,2] [] [] t150139 = true := by
  dsimp only [t150139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183058_ok,t183059_ok,t183060_ok,t183061_ok]
  decide +kernel
def t150138 : CertTree := (.branch false t183055 [(2,t183056),(5,t183057)])
theorem t150138_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,9,10,3,2] [] [] t150138 = true := by
  dsimp only [t150138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183055_ok,t183056_ok,t183057_ok]
  decide +kernel
def t150137 : CertTree := (.advance 4 6 t183054)
theorem t150137_ok : checkTreeNode 11 72 11 [4,8,0,6,1,10,9,0,3,2] [] [] t150137 = true := by
  dsimp only [t150137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183054_ok]
  decide +kernel
def t150136 : CertTree := (.branch false t183051 [(5,t183052),(7,t183053)])
theorem t150136_ok : checkTreeNode 11 72 11 [4,8,10,6,1,0,9,0,3,2] [] [] t150136 = true := by
  dsimp only [t150136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183051_ok,t183052_ok,t183053_ok]
  decide +kernel
def t150135 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t150135_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,9,0,3,2] [10] [] t150135 = true := by
  decide +kernel
def t150134 : CertTree := (.branch false t183047 [(2,t183048),(6,t183049),(7,t183050)])
theorem t150134_ok : checkTreeNode 11 72 11 [4,8,0,6,1,9,0,0,3,2] [] [] t150134 = true := by
  dsimp only [t150134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183047_ok,t183048_ok,t183049_ok,t183050_ok]
  decide +kernel
def t150133 : CertTree := (.conflictDup 2 4 7 10)
theorem t150133_ok : checkTreeNode 11 72 11 [4,8,9,6,1,0,0,10,3,2] [] [] t150133 = true := by
  decide +kernel
def t150132 : CertTree := (.branch false t183044 [(5,t183045),(7,t183046)])
theorem t150132_ok : checkTreeNode 11 72 11 [4,8,9,6,1,0,10,0,3,2] [] [] t150132 = true := by
  dsimp only [t150132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183044_ok,t183045_ok,t183046_ok]
  decide +kernel
def t150131 : CertTree := (.conflictDup 1 3 3 6)
theorem t150131_ok : checkTreeNode 11 72 11 [4,8,9,6,1,10,0,0,3,2] [] [] t150131 = true := by
  decide +kernel
def t150130 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t150130_ok : checkTreeNode 11 72 11 [4,8,9,6,1,0,0,0,3,2] [10] [] t150130 = true := by
  decide +kernel
def t111003 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t111003_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,9,8,3,2] [] [] t111003 = true := by
  decide +kernel
def t111002 : CertTree := (.dual 20 [(1,p 0x1528e614728839079a3082),(5,p 0x739c38a1082)] [])
theorem t111002_ok : checkTreeNode 11 72 10 [4,0,0,9,1,6,0,8,3,2] [] [] t111002 = true := by
  decide +kernel
def t111001 : CertTree := (.branch false t150201 [(1,t150202),(3,t150203),(6,t150204)])
theorem t111001_ok : checkTreeNode 11 72 10 [4,0,9,0,1,6,0,8,3,2] [] [] t111001 = true := by
  dsimp only [t111001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150201_ok,t150202_ok,t150203_ok,t150204_ok]
  decide +kernel
def t111000 : CertTree := (.conflictDup 0 2 7 10)
theorem t111000_ok : checkTreeNode 11 72 10 [4,9,0,0,1,6,0,8,3,2] [] [] t111000 = true := by
  decide +kernel
def t110999 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t110999_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,0,8,3,2] [9] [] t110999 = true := by
  decide +kernel
def t110998 : CertTree := (.conflictDup 5 7 7 10)
theorem t110998_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,8,9,3,2] [] [] t110998 = true := by
  decide +kernel
def t110997 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t110997_ok : checkTreeNode 11 72 10 [4,0,0,9,1,6,8,0,3,2] [] [] t110997 = true := by
  decide +kernel
def t110996 : CertTree := (.branch false t150197 [(1,t150198),(3,t150199),(7,t150200)])
theorem t110996_ok : checkTreeNode 11 72 10 [4,0,9,0,1,6,8,0,3,2] [] [] t110996 = true := by
  dsimp only [t110996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150197_ok,t150198_ok,t150199_ok,t150200_ok]
  decide +kernel
def t110995 : CertTree := (.branch false t150193 [(2,t150194),(3,t150195),(7,t150196)])
theorem t110995_ok : checkTreeNode 11 72 10 [4,9,0,0,1,6,8,0,3,2] [] [] t110995 = true := by
  dsimp only [t110995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150193_ok,t150194_ok,t150195_ok,t150196_ok]
  decide +kernel
def t110994 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t110994_ok : checkTreeNode 11 72 10 [4,0,0,0,1,6,8,0,3,2] [9] [] t110994 = true := by
  decide +kernel
def t110993 : CertTree := (.branch false t150188 [(1,t150189),(2,t150190),(6,t150191),(7,t150192)])
theorem t110993_ok : checkTreeNode 11 72 10 [4,0,0,8,1,6,0,0,3,2] [] [] t110993 = true := by
  dsimp only [t110993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150188_ok,t150189_ok,t150190_ok,t150191_ok,t150192_ok]
  decide +kernel
def t110992 : CertTree := (.branch false t150184 [(1,t150185),(3,t150186),(6,t150187)])
theorem t110992_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,0,9,3,2] [] [] t110992 = true := by
  dsimp only [t110992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150184_ok,t150185_ok,t150186_ok,t150187_ok]
  decide +kernel
def t110991 : CertTree := (.branch false t150180 [(1,t150181),(3,t150182),(7,t150183)])
theorem t110991_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,9,0,3,2] [] [] t110991 = true := by
  dsimp only [t110991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150180_ok,t150181_ok,t150182_ok,t150183_ok]
  decide +kernel
def t110990 : CertTree := (.advance 3 5 t150179)
theorem t110990_ok : checkTreeNode 11 72 10 [4,0,8,9,1,6,0,0,3,2] [] [] t110990 = true := by
  dsimp only [t110990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150179_ok]
  decide +kernel
def t110989 : CertTree := (.branch false t150175 [(3,t150176),(6,t150177),(7,t150178)])
theorem t110989_ok : checkTreeNode 11 72 10 [4,9,8,0,1,6,0,0,3,2] [] [] t110989 = true := by
  dsimp only [t110989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150175_ok,t150176_ok,t150177_ok,t150178_ok]
  decide +kernel
def t110988 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t110988_ok : checkTreeNode 11 72 10 [4,0,8,0,1,6,0,0,3,2] [9] [] t110988 = true := by
  decide +kernel
def t110987 : CertTree := (.conflictDup 0 2 7 9)
theorem t110987_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,0,9,3,2] [] [] t110987 = true := by
  decide +kernel
def t110986 : CertTree := (.branch false t150171 [(2,t150172),(3,t150173),(7,t150174)])
theorem t110986_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,9,0,3,2] [] [] t110986 = true := by
  dsimp only [t110986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150171_ok,t150172_ok,t150173_ok,t150174_ok]
  decide +kernel
def t110985 : CertTree := (.advance 3 5 t150170)
theorem t110985_ok : checkTreeNode 11 72 10 [4,8,0,9,1,6,0,0,3,2] [] [] t110985 = true := by
  dsimp only [t110985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150170_ok]
  decide +kernel
def t110984 : CertTree := (.branch false t150166 [(3,t150167),(6,t150168),(7,t150169)])
theorem t110984_ok : checkTreeNode 11 72 10 [4,8,9,0,1,6,0,0,3,2] [] [] t110984 = true := by
  dsimp only [t110984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150166_ok,t150167_ok,t150168_ok,t150169_ok]
  decide +kernel
def t110983 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t110983_ok : checkTreeNode 11 72 10 [4,8,0,0,1,6,0,0,3,2] [9] [] t110983 = true := by
  decide +kernel
def t110982 : CertTree := (.branch false t150162 [(1,t150163),(2,t150164),(5,t150165)])
theorem t110982_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,9,8,3,2] [] [] t110982 = true := by
  dsimp only [t110982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150162_ok,t150163_ok,t150164_ok,t150165_ok]
  decide +kernel
def t110981 : CertTree := (.dual 20 [(1,p 0x1528e614728839079a3082),(5,p 0x739c38a1082)] [])
theorem t110981_ok : checkTreeNode 11 72 10 [4,0,0,6,1,9,0,8,3,2] [] [] t110981 = true := by
  decide +kernel
def t110980 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t110980_ok : checkTreeNode 11 72 10 [4,0,9,6,1,0,0,8,3,2] [] [] t110980 = true := by
  decide +kernel
def t110979 : CertTree := (.conflictDup 0 2 7 10)
theorem t110979_ok : checkTreeNode 11 72 10 [4,9,0,6,1,0,0,8,3,2] [] [] t110979 = true := by
  decide +kernel
def t110978 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t110978_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,0,8,3,2] [9] [] t110978 = true := by
  decide +kernel
def t110977 : CertTree := (.branch false t150158 [(1,t150159),(2,t150160),(5,t150161)])
theorem t110977_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,8,9,3,2] [] [] t110977 = true := by
  dsimp only [t110977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150158_ok,t150159_ok,t150160_ok,t150161_ok]
  decide +kernel
def t110976 : CertTree := (.advance 4 6 t150157)
theorem t110976_ok : checkTreeNode 11 72 10 [4,0,0,6,1,9,8,0,3,2] [] [] t110976 = true := by
  dsimp only [t110976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150157_ok]
  decide +kernel
def t110975 : CertTree := (.branch false t150153 [(1,t150154),(5,t150155),(7,t150156)])
theorem t110975_ok : checkTreeNode 11 72 10 [4,0,9,6,1,0,8,0,3,2] [] [] t110975 = true := by
  dsimp only [t110975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150153_ok,t150154_ok,t150155_ok,t150156_ok]
  decide +kernel
def t110974 : CertTree := (.branch false t150149 [(2,t150150),(5,t150151),(7,t150152)])
theorem t110974_ok : checkTreeNode 11 72 10 [4,9,0,6,1,0,8,0,3,2] [] [] t110974 = true := by
  dsimp only [t110974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150149_ok,t150150_ok,t150151_ok,t150152_ok]
  decide +kernel
def t110973 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t110973_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,8,0,3,2] [9] [] t110973 = true := by
  decide +kernel
def t110972 : CertTree := (.branch false t150144 [(1,t150145),(2,t150146),(6,t150147),(7,t150148)])
theorem t110972_ok : checkTreeNode 11 72 10 [4,0,0,6,1,8,0,0,3,2] [] [] t110972 = true := by
  dsimp only [t110972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150144_ok,t150145_ok,t150146_ok,t150147_ok,t150148_ok]
  decide +kernel
def t110971 : CertTree := (.conflictDup 2 4 7 10)
theorem t110971_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,0,9,3,2] [] [] t110971 = true := by
  decide +kernel
def t110970 : CertTree := (.branch false t150140 [(1,t150141),(5,t150142),(7,t150143)])
theorem t110970_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,9,0,3,2] [] [] t110970 = true := by
  dsimp only [t110970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150140_ok,t150141_ok,t150142_ok,t150143_ok]
  decide +kernel
def t110969 : CertTree := (.advance 4 6 t150139)
theorem t110969_ok : checkTreeNode 11 72 10 [4,0,8,6,1,9,0,0,3,2] [] [] t110969 = true := by
  dsimp only [t110969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150139_ok]
  decide +kernel
def t110968 : CertTree := (.dual 6 [(1,p 0xaaa78e62863103186)] [])
theorem t110968_ok : checkTreeNode 11 72 10 [4,9,8,6,1,0,0,0,3,2] [] [] t110968 = true := by
  decide +kernel
def t110967 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t110967_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,0,0,3,2] [9] [] t110967 = true := by
  decide +kernel
def t110966 : CertTree := (.conflictDup 0 2 7 9)
theorem t110966_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,0,9,3,2] [] [] t110966 = true := by
  decide +kernel
def t110965 : CertTree := (.branch false t150135 [(2,t150136),(5,t150137),(7,t150138)])
theorem t110965_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,9,0,3,2] [] [] t110965 = true := by
  dsimp only [t110965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150135_ok,t150136_ok,t150137_ok,t150138_ok]
  decide +kernel
def t110964 : CertTree := (.advance 4 6 t150134)
theorem t110964_ok : checkTreeNode 11 72 10 [4,8,0,6,1,9,0,0,3,2] [] [] t110964 = true := by
  dsimp only [t110964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150134_ok]
  decide +kernel
def t110963 : CertTree := (.branch false t150130 [(5,t150131),(6,t150132),(7,t150133)])
theorem t110963_ok : checkTreeNode 11 72 10 [4,8,9,6,1,0,0,0,3,2] [] [] t110963 = true := by
  dsimp only [t110963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150130_ok,t150131_ok,t150132_ok,t150133_ok]
  decide +kernel
def t110962 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t110962_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,0,0,3,2] [9] [] t110962 = true := by
  decide +kernel
def t71270 : CertTree := (.branch false t110999 [(1,t111000),(2,t111001),(3,t111002),(6,t111003)])
theorem t71270_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,0,8,3,2] [] [] t71270 = true := by
  dsimp only [t71270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110999_ok,t111000_ok,t111001_ok,t111002_ok,t111003_ok]
  decide +kernel
def t71269 : CertTree := (.branch false t110994 [(1,t110995),(2,t110996),(3,t110997),(7,t110998)])
theorem t71269_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,8,0,3,2] [] [] t71269 = true := by
  dsimp only [t71269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110994_ok,t110995_ok,t110996_ok,t110997_ok,t110998_ok]
  decide +kernel
def t71268 : CertTree := (.advance 3 5 t110993)
theorem t71268_ok : checkTreeNode 11 72 9 [4,0,0,8,1,6,0,0,3,2] [] [] t71268 = true := by
  dsimp only [t71268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110993_ok]
  decide +kernel
def t71267 : CertTree := (.branch false t110988 [(1,t110989),(3,t110990),(6,t110991),(7,t110992)])
theorem t71267_ok : checkTreeNode 11 72 9 [4,0,8,0,1,6,0,0,3,2] [] [] t71267 = true := by
  dsimp only [t71267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110988_ok,t110989_ok,t110990_ok,t110991_ok,t110992_ok]
  decide +kernel
def t71266 : CertTree := (.branch false t110983 [(2,t110984),(3,t110985),(6,t110986),(7,t110987)])
theorem t71266_ok : checkTreeNode 11 72 9 [4,8,0,0,1,6,0,0,3,2] [] [] t71266 = true := by
  dsimp only [t71266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110983_ok,t110984_ok,t110985_ok,t110986_ok,t110987_ok]
  decide +kernel
def t71265 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t71265_ok : checkTreeNode 11 72 9 [4,0,0,0,1,6,0,0,3,2] [8] [] t71265 = true := by
  decide +kernel
def t71264 : CertTree := (.branch false t110978 [(1,t110979),(2,t110980),(5,t110981),(6,t110982)])
theorem t71264_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,0,8,3,2] [] [] t71264 = true := by
  dsimp only [t71264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110978_ok,t110979_ok,t110980_ok,t110981_ok,t110982_ok]
  decide +kernel
def t71263 : CertTree := (.branch false t110973 [(1,t110974),(2,t110975),(5,t110976),(7,t110977)])
theorem t71263_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,8,0,3,2] [] [] t71263 = true := by
  dsimp only [t71263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110973_ok,t110974_ok,t110975_ok,t110976_ok,t110977_ok]
  decide +kernel
def t71262 : CertTree := (.advance 4 6 t110972)
theorem t71262_ok : checkTreeNode 11 72 9 [4,0,0,6,1,8,0,0,3,2] [] [] t71262 = true := by
  dsimp only [t71262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110972_ok]
  decide +kernel
def t71261 : CertTree := (.branch false t110967 [(1,t110968),(5,t110969),(6,t110970),(7,t110971)])
theorem t71261_ok : checkTreeNode 11 72 9 [4,0,8,6,1,0,0,0,3,2] [] [] t71261 = true := by
  dsimp only [t71261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110967_ok,t110968_ok,t110969_ok,t110970_ok,t110971_ok]
  decide +kernel
def t71260 : CertTree := (.branch false t110962 [(2,t110963),(5,t110964),(6,t110965),(7,t110966)])
theorem t71260_ok : checkTreeNode 11 72 9 [4,8,0,6,1,0,0,0,3,2] [] [] t71260 = true := by
  dsimp only [t71260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110962_ok,t110963_ok,t110964_ok,t110965_ok,t110966_ok]
  decide +kernel
def t71259 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t71259_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,0,0,3,2] [8] [] t71259 = true := by
  decide +kernel
def t39279 : CertTree := (.branch false t71265 [(1,t71266),(2,t71267),(3,t71268),(6,t71269),(7,t71270)])
theorem t39279_ok : checkTreeNode 11 72 8 [4,0,0,0,1,6,0,0,3,2] [] [] t39279 = true := by
  dsimp only [t39279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71265_ok,t71266_ok,t71267_ok,t71268_ok,t71269_ok,t71270_ok]
  decide +kernel
def t39278 : CertTree := (.branch false t71259 [(1,t71260),(2,t71261),(5,t71262),(6,t71263),(7,t71264)])
theorem t39278_ok : checkTreeNode 11 72 8 [4,0,0,6,1,0,0,0,3,2] [] [] t39278 = true := by
  dsimp only [t39278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71259_ok,t71260_ok,t71261_ok,t71262_ok,t71263_ok,t71264_ok]
  decide +kernel
def t18966 : CertTree := (.advance 4 6 t39279)
theorem t18966_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,0,0,3,2] [] [] t18966 = true := by
  dsimp only [t18966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39279_ok]
  decide +kernel
def t18965 : CertTree := (.advance 3 5 t39278)
theorem t18965_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,0,0,3,2] [] [] t18965 = true := by
  dsimp only [t18965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39278_ok]
  decide +kernel
end Pure11L72
