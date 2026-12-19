import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207613 : CertTree := (.conflictDup 0 3 8 10)
theorem t207613_ok : checkTreeNode 11 72 14 [1,2,13,5,4,8,7,11,10,6] [] [] t207613 = true := by
  decide +kernel
def t207612 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207612_ok : checkTreeNode 11 72 14 [1,2,0,5,4,8,7,11,10,6] [13] [] t207612 = true := by
  decide +kernel
def t207611 : CertTree := (.conflictDup 1 5 7 10)
theorem t207611_ok : checkTreeNode 11 72 14 [1,2,13,5,4,7,12,10,8,6] [] [] t207611 = true := by
  decide +kernel
def t207610 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207610_ok : checkTreeNode 11 72 14 [1,2,0,5,4,7,12,10,8,6] [13] [] t207610 = true := by
  decide +kernel
def t183254 : CertTree := (.branch false t207612 [(2,t207613)])
theorem t183254_ok : checkTreeNode 11 72 13 [1,2,0,5,4,8,7,11,10,6] [] [] t183254 = true := by
  dsimp only [t183254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207612_ok,t207613_ok]
  decide +kernel
def t183253 : CertTree := (.branch false t207610 [(2,t207611)])
theorem t183253_ok : checkTreeNode 11 72 13 [1,2,0,5,4,7,12,10,8,6] [] [] t183253 = true := by
  dsimp only [t183253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207610_ok,t207611_ok]
  decide +kernel
def t183252 : CertTree := (.conflictDup 1 3 8 10)
theorem t183252_ok : checkTreeNode 11 72 13 [1,2,12,5,4,7,0,10,8,6] [] [] t183252 = true := by
  decide +kernel
def t183251 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183251_ok : checkTreeNode 11 72 13 [1,2,0,5,4,7,0,10,8,6] [12] [] t183251 = true := by
  decide +kernel
def t183250 : CertTree := (.conflictDup 3 7 7 10)
theorem t183250_ok : checkTreeNode 11 72 13 [1,2,0,5,4,7,10,12,8,6] [] [] t183250 = true := by
  decide +kernel
def t183249 : CertTree := (.conflictDup 1 3 8 10)
theorem t183249_ok : checkTreeNode 11 72 13 [1,2,12,5,4,7,10,0,8,6] [] [] t183249 = true := by
  decide +kernel
def t183248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183248_ok : checkTreeNode 11 72 13 [1,2,0,5,4,7,10,0,8,6] [12] [] t183248 = true := by
  decide +kernel
def t183247 : CertTree := (.conflictDup 1 3 8 10)
theorem t183247_ok : checkTreeNode 11 72 13 [1,2,12,5,4,11,7,10,6,8] [] [] t183247 = true := by
  decide +kernel
def t183246 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183246_ok : checkTreeNode 11 72 13 [1,2,0,5,4,11,7,10,6,8] [12] [] t183246 = true := by
  decide +kernel
def t150561 : CertTree := (.conflictDup 5 7 7 10)
theorem t150561_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,8,7,6] [] [] t150561 = true := by
  decide +kernel
def t150560 : CertTree := (.conflictDup 1 3 8 10)
theorem t150560_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,8,7,6] [] [] t150560 = true := by
  decide +kernel
def t150559 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150559_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,8,7,6] [11] [] t150559 = true := by
  decide +kernel
def t150558 : CertTree := (.conflictDup 5 7 7 10)
theorem t150558_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,11,8,7,6] [] [] t150558 = true := by
  decide +kernel
def t150557 : CertTree := (.conflictDup 1 3 8 10)
theorem t150557_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,0,8,7,6] [] [] t150557 = true := by
  decide +kernel
def t150556 : CertTree := (.dual 10 [(1,p 0x4c739839ca34518828c2),(5,p 0x39ce)] [])
theorem t150556_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,0,8,7,6] [11] [] t150556 = true := by
  decide +kernel
def t150555 : CertTree := (.conflictDup 4 7 7 10)
theorem t150555_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,8,10,7,6] [] [] t150555 = true := by
  decide +kernel
def t150554 : CertTree := (.conflictDup 1 3 8 10)
theorem t150554_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,8,10,7,6] [] [] t150554 = true := by
  decide +kernel
def t150553 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150553_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,8,10,7,6] [11] [] t150553 = true := by
  decide +kernel
def t150552 : CertTree := (.conflictDup 5 7 7 9)
theorem t150552_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,11,7,6] [] [] t150552 = true := by
  decide +kernel
def t150551 : CertTree := (.conflictDup 1 3 8 10)
theorem t150551_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,8,0,7,6] [] [] t150551 = true := by
  decide +kernel
def t150550 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150550_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,0,7,6] [11] [] t150550 = true := by
  decide +kernel
def t150549 : CertTree := (.conflictDup 5 7 7 9)
theorem t150549_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,10,11,7,6] [] [] t150549 = true := by
  decide +kernel
def t150548 : CertTree := (.conflictDup 1 3 8 10)
theorem t150548_ok : checkTreeNode 11 72 12 [1,2,11,5,4,8,10,0,7,6] [] [] t150548 = true := by
  decide +kernel
def t150547 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150547_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,10,0,7,6] [11] [] t150547 = true := by
  decide +kernel
def t150546 : CertTree := (.conflictDup 5 7 7 10)
theorem t150546_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,7,8,6] [] [] t150546 = true := by
  decide +kernel
def t150545 : CertTree := (.conflictDup 0 3 8 10)
theorem t150545_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,7,8,6] [] [] t150545 = true := by
  decide +kernel
def t150544 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150544_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,7,8,6] [11] [] t150544 = true := by
  decide +kernel
def t150543 : CertTree := (.conflictDup 4 7 7 10)
theorem t150543_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,8,7,10,6] [] [] t150543 = true := by
  decide +kernel
def t150542 : CertTree := (.conflictDup 2 4 8 10)
theorem t150542_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,8,7,10,6] [] [] t150542 = true := by
  decide +kernel
def t150541 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150541_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,8,7,10,6] [11] [] t150541 = true := by
  decide +kernel
def t150540 : CertTree := (.conflictDup 5 7 7 9)
theorem t150540_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,7,11,6] [] [] t150540 = true := by
  decide +kernel
def t150539 : CertTree := (.conflictDup 1 4 5 7)
theorem t150539_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,8,7,0,6] [] [] t150539 = true := by
  decide +kernel
def t150538 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150538_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,7,0,6] [11] [] t150538 = true := by
  decide +kernel
def t150537 : CertTree := (.conflictDup 5 7 7 9)
theorem t150537_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,7,10,8,6] [] [] t150537 = true := by
  decide +kernel
def t150536 : CertTree := (.conflictDup 0 3 8 10)
theorem t150536_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,7,10,8,6] [] [] t150536 = true := by
  decide +kernel
def t150535 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150535_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,7,10,8,6] [11] [] t150535 = true := by
  decide +kernel
def t150534 : CertTree := (.conflictDup 5 7 7 9)
theorem t150534_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,7,8,10,6] [] [] t150534 = true := by
  decide +kernel
def t150533 : CertTree := (.conflictDup 2 4 8 10)
theorem t150533_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,7,8,10,6] [] [] t150533 = true := by
  decide +kernel
def t150532 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150532_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,7,8,10,6] [11] [] t150532 = true := by
  decide +kernel
def t150531 : CertTree := (.conflictDup 5 7 8 10)
theorem t150531_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,7,8,11,6] [] [] t150531 = true := by
  decide +kernel
def t150530 : CertTree := (.conflictDup 0 3 4 6)
theorem t150530_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,7,8,0,6] [] [] t150530 = true := by
  decide +kernel
def t150529 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150529_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,7,8,0,6] [11] [] t150529 = true := by
  decide +kernel
def t150528 : CertTree := (.advance 4 6 t183254)
theorem t150528_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,7,11,10,6] [] [] t150528 = true := by
  dsimp only [t150528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183254_ok]
  decide +kernel
def t150527 : CertTree := (.conflictDup 2 4 8 10)
theorem t150527_ok : checkTreeNode 11 72 12 [1,2,11,5,4,8,7,0,10,6] [] [] t150527 = true := by
  decide +kernel
def t150526 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150526_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,7,0,10,6] [11] [] t150526 = true := by
  decide +kernel
def t150525 : CertTree := (.branch false t183251 [(2,t183252),(6,t183253)])
theorem t150525_ok : checkTreeNode 11 72 12 [1,2,0,5,4,7,0,10,8,6] [] [] t150525 = true := by
  dsimp only [t150525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183251_ok,t183252_ok,t183253_ok]
  decide +kernel
def t150524 : CertTree := (.branch false t183248 [(2,t183249),(7,t183250)])
theorem t150524_ok : checkTreeNode 11 72 12 [1,2,0,5,4,7,10,0,8,6] [] [] t150524 = true := by
  dsimp only [t150524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183248_ok,t183249_ok,t183250_ok]
  decide +kernel
def t150523 : CertTree := (.conflictDup 5 7 7 10)
theorem t150523_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,8,6,7] [] [] t150523 = true := by
  decide +kernel
def t150522 : CertTree := (.conflictDup 1 3 8 10)
theorem t150522_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,8,6,7] [] [] t150522 = true := by
  decide +kernel
def t150521 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150521_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,8,6,7] [11] [] t150521 = true := by
  decide +kernel
def t150520 : CertTree := (.conflictDup 4 7 7 10)
theorem t150520_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,8,10,6,7] [] [] t150520 = true := by
  decide +kernel
def t150519 : CertTree := (.conflictDup 1 3 8 10)
theorem t150519_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,8,10,6,7] [] [] t150519 = true := by
  decide +kernel
def t150518 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150518_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,8,10,6,7] [11] [] t150518 = true := by
  decide +kernel
def t150517 : CertTree := (.conflictDup 3 6 6 8)
theorem t150517_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,11,6,7] [] [] t150517 = true := by
  decide +kernel
def t150516 : CertTree := (.conflictDup 1 3 8 10)
theorem t150516_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,8,0,6,7] [] [] t150516 = true := by
  decide +kernel
def t150515 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150515_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,8,0,6,7] [11] [] t150515 = true := by
  decide +kernel
def t150514 : CertTree := (.conflictDup 4 7 7 10)
theorem t150514_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,11,10,6,7] [] [] t150514 = true := by
  decide +kernel
def t150513 : CertTree := (.conflictDup 1 3 8 10)
theorem t150513_ok : checkTreeNode 11 72 12 [1,2,11,5,4,8,0,10,6,7] [] [] t150513 = true := by
  decide +kernel
def t150512 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150512_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,0,10,6,7] [11] [] t150512 = true := by
  decide +kernel
def t150511 : CertTree := (.conflictDup 3 6 7 9)
theorem t150511_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,10,11,6,7] [] [] t150511 = true := by
  decide +kernel
def t150510 : CertTree := (.conflictDup 1 3 8 10)
theorem t150510_ok : checkTreeNode 11 72 12 [1,2,11,5,4,8,10,0,6,7] [] [] t150510 = true := by
  decide +kernel
def t150509 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150509_ok : checkTreeNode 11 72 12 [1,2,0,5,4,8,10,0,6,7] [11] [] t150509 = true := by
  decide +kernel
def t150508 : CertTree := (.conflictDup 5 7 7 10)
theorem t150508_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,7,6,8] [] [] t150508 = true := by
  decide +kernel
def t150507 : CertTree := (.conflictDup 0 3 8 10)
theorem t150507_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,7,6,8] [] [] t150507 = true := by
  decide +kernel
def t150506 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150506_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,7,6,8] [11] [] t150506 = true := by
  decide +kernel
def t150505 : CertTree := (.branch false t183246 [(2,t183247)])
theorem t150505_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,7,10,6,8] [] [] t150505 = true := by
  dsimp only [t150505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183246_ok,t183247_ok]
  decide +kernel
def t150504 : CertTree := (.conflictDup 0 3 8 10)
theorem t150504_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,7,10,6,8] [] [] t150504 = true := by
  decide +kernel
def t150503 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150503_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,7,10,6,8] [11] [] t150503 = true := by
  decide +kernel
def t150502 : CertTree := (.conflictDup 4 6 8 10)
theorem t150502_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,6,8,7] [] [] t150502 = true := by
  decide +kernel
def t150501 : CertTree := (.conflictDup 0 3 7 9)
theorem t150501_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,6,8,7] [] [] t150501 = true := by
  decide +kernel
def t150500 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150500_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,6,8,7] [11] [] t150500 = true := by
  decide +kernel
def t150499 : CertTree := (.conflictDup 4 6 8 10)
theorem t150499_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,10,6,7,8] [] [] t150499 = true := by
  decide +kernel
def t150498 : CertTree := (.conflictDup 1 3 7 9)
theorem t150498_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,10,6,7,8] [] [] t150498 = true := by
  decide +kernel
def t150497 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150497_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,10,6,7,8] [11] [] t150497 = true := by
  decide +kernel
def t150496 : CertTree := (.conflictDup 5 7 7 10)
theorem t150496_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,11,6,7,8] [] [] t150496 = true := by
  decide +kernel
def t150495 : CertTree := (.conflictDup 1 3 7 9)
theorem t150495_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,0,6,7,8] [] [] t150495 = true := by
  decide +kernel
def t150494 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150494_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,0,6,7,8] [11] [] t150494 = true := by
  decide +kernel
def t150493 : CertTree := (.conflictDup 4 6 8 10)
theorem t150493_ok : checkTreeNode 11 72 12 [1,2,0,5,4,11,6,10,8,7] [] [] t150493 = true := by
  decide +kernel
def t150492 : CertTree := (.conflictDup 1 4 7 9)
theorem t150492_ok : checkTreeNode 11 72 12 [1,2,11,5,4,0,6,10,8,7] [] [] t150492 = true := by
  decide +kernel
def t150491 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150491_ok : checkTreeNode 11 72 12 [1,2,0,5,4,0,6,10,8,7] [11] [] t150491 = true := by
  decide +kernel
def t150490 : CertTree := (.conflictDup 3 6 7 9)
theorem t150490_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,6,11,8,7] [] [] t150490 = true := by
  decide +kernel
def t150489 : CertTree := (.conflictDup 2 4 5 7)
theorem t150489_ok : checkTreeNode 11 72 12 [1,2,11,5,4,10,6,0,8,7] [] [] t150489 = true := by
  decide +kernel
def t150488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150488_ok : checkTreeNode 11 72 12 [1,2,0,5,4,10,6,0,8,7] [11] [] t150488 = true := by
  decide +kernel
def t111670 : CertTree := (.branch false t150559 [(2,t150560),(5,t150561)])
theorem t111670_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,8,7,6] [] [] t111670 = true := by
  dsimp only [t111670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150559_ok,t150560_ok,t150561_ok]
  decide +kernel
def t111669 : CertTree := (.branch false t150556 [(2,t150557),(6,t150558)])
theorem t111669_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,8,7,6] [] [] t111669 = true := by
  dsimp only [t111669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150556_ok,t150557_ok,t150558_ok]
  decide +kernel
def t111668 : CertTree := (.conflictDup 0 3 8 10)
theorem t111668_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,8,7,6] [] [] t111668 = true := by
  decide +kernel
def t111667 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111667_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,8,7,6] [10] [] t111667 = true := by
  decide +kernel
def t111666 : CertTree := (.branch false t150553 [(2,t150554),(5,t150555)])
theorem t111666_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,10,7,6] [] [] t111666 = true := by
  dsimp only [t111666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150553_ok,t150554_ok,t150555_ok]
  decide +kernel
def t111665 : CertTree := (.branch false t150550 [(2,t150551),(7,t150552)])
theorem t111665_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,8,0,7,6] [] [] t111665 = true := by
  dsimp only [t111665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150550_ok,t150551_ok,t150552_ok]
  decide +kernel
def t111664 : CertTree := (.conflictDup 0 3 8 10)
theorem t111664_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,8,0,7,6] [] [] t111664 = true := by
  decide +kernel
def t111663 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t111663_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,0,7,6] [10] [] t111663 = true := by
  decide +kernel
def t111662 : CertTree := (.conflictDup 3 6 7 9)
theorem t111662_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,10,7,6] [] [] t111662 = true := by
  decide +kernel
def t111661 : CertTree := (.branch false t150547 [(2,t150548),(7,t150549)])
theorem t111661_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,10,0,7,6] [] [] t111661 = true := by
  dsimp only [t111661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150547_ok,t150548_ok,t150549_ok]
  decide +kernel
def t111660 : CertTree := (.conflictDup 0 3 8 10)
theorem t111660_ok : checkTreeNode 11 72 11 [1,2,10,5,4,8,0,0,7,6] [] [] t111660 = true := by
  decide +kernel
def t111659 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111659_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,0,7,6] [10] [] t111659 = true := by
  decide +kernel
def t111658 : CertTree := (.branch false t150544 [(2,t150545),(5,t150546)])
theorem t111658_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,7,8,6] [] [] t111658 = true := by
  dsimp only [t111658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150544_ok,t150545_ok,t150546_ok]
  decide +kernel
def t111657 : CertTree := (.conflictDup 4 6 8 10)
theorem t111657_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,7,8,6] [] [] t111657 = true := by
  decide +kernel
def t111656 : CertTree := (.conflictDup 1 5 7 10)
theorem t111656_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,7,8,6] [] [] t111656 = true := by
  decide +kernel
def t111655 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111655_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,7,8,6] [10] [] t111655 = true := by
  decide +kernel
def t111654 : CertTree := (.branch false t150541 [(2,t150542),(5,t150543)])
theorem t111654_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,7,10,6] [] [] t111654 = true := by
  dsimp only [t111654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150541_ok,t150542_ok,t150543_ok]
  decide +kernel
def t111653 : CertTree := (.branch false t150538 [(2,t150539),(8,t150540)])
theorem t111653_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,8,7,0,6] [] [] t111653 = true := by
  dsimp only [t111653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150538_ok,t150539_ok,t150540_ok]
  decide +kernel
def t111652 : CertTree := (.conflictDup 2 4 6 8)
theorem t111652_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,8,7,0,6] [] [] t111652 = true := by
  decide +kernel
def t111651 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t111651_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,7,0,6] [10] [] t111651 = true := by
  decide +kernel
def t111650 : CertTree := (.conflictDup 3 6 7 9)
theorem t111650_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,7,10,6] [] [] t111650 = true := by
  decide +kernel
def t111649 : CertTree := (.conflictDup 3 6 6 8)
theorem t111649_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,10,7,0,6] [] [] t111649 = true := by
  decide +kernel
def t111648 : CertTree := (.conflictDup 1 3 4 6)
theorem t111648_ok : checkTreeNode 11 72 11 [1,2,10,5,4,8,0,7,0,6] [] [] t111648 = true := by
  decide +kernel
def t111647 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111647_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,7,0,6] [10] [] t111647 = true := by
  decide +kernel
def t111646 : CertTree := (.branch false t150535 [(2,t150536),(5,t150537)])
theorem t111646_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,10,8,6] [] [] t111646 = true := by
  dsimp only [t111646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150535_ok,t150536_ok,t150537_ok]
  decide +kernel
def t111645 : CertTree := (.conflictDup 4 6 8 10)
theorem t111645_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,7,0,8,6] [] [] t111645 = true := by
  decide +kernel
def t111644 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t111644_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,7,0,8,6] [] [] t111644 = true := by
  decide +kernel
def t111643 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t111643_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,0,8,6] [10] [] t111643 = true := by
  decide +kernel
def t111642 : CertTree := (.branch false t150532 [(2,t150533),(5,t150534)])
theorem t111642_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,8,10,6] [] [] t111642 = true := by
  dsimp only [t111642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150532_ok,t150533_ok,t150534_ok]
  decide +kernel
def t111641 : CertTree := (.branch false t150529 [(2,t150530),(8,t150531)])
theorem t111641_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,7,8,0,6] [] [] t111641 = true := by
  dsimp only [t111641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150529_ok,t150530_ok,t150531_ok]
  decide +kernel
def t111640 : CertTree := (.conflictDup 2 4 6 8)
theorem t111640_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,7,8,0,6] [] [] t111640 = true := by
  decide +kernel
def t111639 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t111639_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,8,0,6] [10] [] t111639 = true := by
  decide +kernel
def t111638 : CertTree := (.branch false t150526 [(2,t150527),(7,t150528)])
theorem t111638_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,7,0,10,6] [] [] t111638 = true := by
  dsimp only [t111638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150526_ok,t150527_ok,t150528_ok]
  decide +kernel
def t111637 : CertTree := (.conflictDup 3 6 6 8)
theorem t111637_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,7,10,0,6] [] [] t111637 = true := by
  decide +kernel
def t111636 : CertTree := (.conflictDup 2 4 5 7)
theorem t111636_ok : checkTreeNode 11 72 11 [1,2,10,5,4,8,7,0,0,6] [] [] t111636 = true := by
  decide +kernel
def t111635 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t111635_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,7,0,0,6] [10] [] t111635 = true := by
  decide +kernel
def t111634 : CertTree := (.advance 4 6 t150525)
theorem t111634_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,10,8,6] [] [] t111634 = true := by
  dsimp only [t111634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150525_ok]
  decide +kernel
def t111633 : CertTree := (.advance 4 6 t150524)
theorem t111633_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,10,0,8,6] [] [] t111633 = true := by
  dsimp only [t111633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150524_ok]
  decide +kernel
def t111632 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t111632_ok : checkTreeNode 11 72 11 [1,2,10,5,4,7,0,0,8,6] [] [] t111632 = true := by
  decide +kernel
def t111631 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111631_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,0,8,6] [10] [] t111631 = true := by
  decide +kernel
def t111630 : CertTree := (.conflictDup 3 6 8 10)
theorem t111630_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,8,10,6] [] [] t111630 = true := by
  decide +kernel
def t111629 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t111629_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,10,8,0,6] [] [] t111629 = true := by
  decide +kernel
def t111628 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t111628_ok : checkTreeNode 11 72 11 [1,2,10,5,4,7,0,8,0,6] [] [] t111628 = true := by
  decide +kernel
def t111627 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t111627_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,8,0,6] [10] [] t111627 = true := by
  decide +kernel
def t111626 : CertTree := (.branch false t150521 [(2,t150522),(5,t150523)])
theorem t111626_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,8,6,7] [] [] t111626 = true := by
  dsimp only [t111626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150521_ok,t150522_ok,t150523_ok]
  decide +kernel
def t111625 : CertTree := (.conflictDup 4 6 7 9)
theorem t111625_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,8,6,7] [] [] t111625 = true := by
  decide +kernel
def t111624 : CertTree := (.conflictDup 0 3 8 10)
theorem t111624_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,8,6,7] [] [] t111624 = true := by
  decide +kernel
def t111623 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111623_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,8,6,7] [10] [] t111623 = true := by
  decide +kernel
def t111622 : CertTree := (.branch false t150518 [(2,t150519),(5,t150520)])
theorem t111622_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,10,6,7] [] [] t111622 = true := by
  dsimp only [t111622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150518_ok,t150519_ok,t150520_ok]
  decide +kernel
def t111621 : CertTree := (.branch false t150515 [(2,t150516),(7,t150517)])
theorem t111621_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,8,0,6,7] [] [] t111621 = true := by
  dsimp only [t111621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150515_ok,t150516_ok,t150517_ok]
  decide +kernel
def t111620 : CertTree := (.conflictDup 0 3 8 10)
theorem t111620_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,8,0,6,7] [] [] t111620 = true := by
  decide +kernel
def t111619 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111619_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,8,0,6,7] [10] [] t111619 = true := by
  decide +kernel
def t111618 : CertTree := (.branch false t150512 [(2,t150513),(6,t150514)])
theorem t111618_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,10,6,7] [] [] t111618 = true := by
  dsimp only [t111618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150512_ok,t150513_ok,t150514_ok]
  decide +kernel
def t111617 : CertTree := (.branch false t150509 [(2,t150510),(7,t150511)])
theorem t111617_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,10,0,6,7] [] [] t111617 = true := by
  dsimp only [t111617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150509_ok,t150510_ok,t150511_ok]
  decide +kernel
def t111616 : CertTree := (.conflictDup 0 3 8 10)
theorem t111616_ok : checkTreeNode 11 72 11 [1,2,10,5,4,8,0,0,6,7] [] [] t111616 = true := by
  decide +kernel
def t111615 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111615_ok : checkTreeNode 11 72 11 [1,2,0,5,4,8,0,0,6,7] [10] [] t111615 = true := by
  decide +kernel
def t111614 : CertTree := (.branch false t150506 [(2,t150507),(5,t150508)])
theorem t111614_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,7,6,8] [] [] t111614 = true := by
  dsimp only [t111614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150506_ok,t150507_ok,t150508_ok]
  decide +kernel
def t111613 : CertTree := (.conflictDup 4 6 8 10)
theorem t111613_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,7,6,8] [] [] t111613 = true := by
  decide +kernel
def t111612 : CertTree := (.conflictDup 1 5 7 10)
theorem t111612_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,7,6,8] [] [] t111612 = true := by
  decide +kernel
def t111611 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111611_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,7,6,8] [10] [] t111611 = true := by
  decide +kernel
def t111610 : CertTree := (.branch false t150503 [(2,t150504),(5,t150505)])
theorem t111610_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,10,6,8] [] [] t111610 = true := by
  dsimp only [t111610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150503_ok,t150504_ok,t150505_ok]
  decide +kernel
def t111609 : CertTree := (.conflictDup 4 6 8 10)
theorem t111609_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,7,0,6,8] [] [] t111609 = true := by
  decide +kernel
def t111608 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t111608_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,7,0,6,8] [] [] t111608 = true := by
  decide +kernel
def t111607 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111607_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,7,0,6,8] [10] [] t111607 = true := by
  decide +kernel
def t111606 : CertTree := (.conflictDup 3 6 7 9)
theorem t111606_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,10,6,8] [] [] t111606 = true := by
  decide +kernel
def t111605 : CertTree := (.dual 12 [(1,p 0x152907128309414420834618830c2)] [])
theorem t111605_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,10,0,6,8] [] [] t111605 = true := by
  decide +kernel
def t111604 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t111604_ok : checkTreeNode 11 72 11 [1,2,10,5,4,7,0,0,6,8] [] [] t111604 = true := by
  decide +kernel
def t111603 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111603_ok : checkTreeNode 11 72 11 [1,2,0,5,4,7,0,0,6,8] [10] [] t111603 = true := by
  decide +kernel
def t111602 : CertTree := (.branch false t150500 [(2,t150501),(5,t150502)])
theorem t111602_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,6,8,7] [] [] t111602 = true := by
  dsimp only [t111602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150500_ok,t150501_ok,t150502_ok]
  decide +kernel
def t111601 : CertTree := (.conflictDup 4 6 7 9)
theorem t111601_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,6,8,7] [] [] t111601 = true := by
  decide +kernel
def t111600 : CertTree := (.conflictDup 2 4 8 10)
theorem t111600_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,6,8,7] [] [] t111600 = true := by
  decide +kernel
def t111599 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111599_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,6,8,7] [10] [] t111599 = true := by
  decide +kernel
def t111598 : CertTree := (.branch false t150497 [(2,t150498),(5,t150499)])
theorem t111598_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,10,6,7,8] [] [] t111598 = true := by
  dsimp only [t111598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150497_ok,t150498_ok,t150499_ok]
  decide +kernel
def t111597 : CertTree := (.branch false t150494 [(2,t150495),(6,t150496)])
theorem t111597_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,0,6,7,8] [] [] t111597 = true := by
  dsimp only [t111597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150494_ok,t150495_ok,t150496_ok]
  decide +kernel
def t111596 : CertTree := (.conflictDup 2 4 8 10)
theorem t111596_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,0,6,7,8] [] [] t111596 = true := by
  decide +kernel
def t111595 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111595_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,0,6,7,8] [10] [] t111595 = true := by
  decide +kernel
def t111594 : CertTree := (.branch false t150491 [(2,t150492),(5,t150493)])
theorem t111594_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,6,10,8,7] [] [] t111594 = true := by
  dsimp only [t111594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150491_ok,t150492_ok,t150493_ok]
  decide +kernel
def t111593 : CertTree := (.branch false t150488 [(2,t150489),(7,t150490)])
theorem t111593_ok : checkTreeNode 11 72 11 [1,2,0,5,4,10,6,0,8,7] [] [] t111593 = true := by
  dsimp only [t111593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150488_ok,t150489_ok,t150490_ok]
  decide +kernel
def t111592 : CertTree := (.conflictDup 2 4 8 10)
theorem t111592_ok : checkTreeNode 11 72 11 [1,2,10,5,4,0,6,0,8,7] [] [] t111592 = true := by
  decide +kernel
def t111591 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t111591_ok : checkTreeNode 11 72 11 [1,2,0,5,4,0,6,0,8,7] [10] [] t111591 = true := by
  decide +kernel
def t72037 : CertTree := (.branch false t111667 [(2,t111668),(5,t111669),(6,t111670)])
theorem t72037_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,8,7,6] [] [] t72037 = true := by
  dsimp only [t72037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111667_ok,t111668_ok,t111669_ok,t111670_ok]
  decide +kernel
def t72036 : CertTree := (.branch false t111663 [(2,t111664),(5,t111665),(7,t111666)])
theorem t72036_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,8,0,7,6] [] [] t72036 = true := by
  dsimp only [t72036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111663_ok,t111664_ok,t111665_ok,t111666_ok]
  decide +kernel
def t72035 : CertTree := (.branch false t111659 [(2,t111660),(6,t111661),(7,t111662)])
theorem t72035_ok : checkTreeNode 11 72 10 [1,2,0,5,4,8,0,0,7,6] [] [] t72035 = true := by
  dsimp only [t72035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111659_ok,t111660_ok,t111661_ok,t111662_ok]
  decide +kernel
def t72034 : CertTree := (.branch false t111655 [(2,t111656),(5,t111657),(6,t111658)])
theorem t72034_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,7,8,6] [] [] t72034 = true := by
  dsimp only [t72034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111655_ok,t111656_ok,t111657_ok,t111658_ok]
  decide +kernel
def t72033 : CertTree := (.branch false t111651 [(2,t111652),(5,t111653),(8,t111654)])
theorem t72033_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,8,7,0,6] [] [] t72033 = true := by
  dsimp only [t72033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111651_ok,t111652_ok,t111653_ok,t111654_ok]
  decide +kernel
def t72032 : CertTree := (.branch false t111647 [(2,t111648),(6,t111649),(8,t111650)])
theorem t72032_ok : checkTreeNode 11 72 10 [1,2,0,5,4,8,0,7,0,6] [] [] t72032 = true := by
  dsimp only [t72032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111647_ok,t111648_ok,t111649_ok,t111650_ok]
  decide +kernel
def t72031 : CertTree := (.branch false t111643 [(2,t111644),(5,t111645),(7,t111646)])
theorem t72031_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,7,0,8,6] [] [] t72031 = true := by
  dsimp only [t72031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111643_ok,t111644_ok,t111645_ok,t111646_ok]
  decide +kernel
def t72030 : CertTree := (.branch false t111639 [(2,t111640),(5,t111641),(8,t111642)])
theorem t72030_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,7,8,0,6] [] [] t72030 = true := by
  dsimp only [t72030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111639_ok,t111640_ok,t111641_ok,t111642_ok]
  decide +kernel
def t72029 : CertTree := (.branch false t111635 [(2,t111636),(7,t111637),(8,t111638)])
theorem t72029_ok : checkTreeNode 11 72 10 [1,2,0,5,4,8,7,0,0,6] [] [] t72029 = true := by
  dsimp only [t72029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111635_ok,t111636_ok,t111637_ok,t111638_ok]
  decide +kernel
def t72028 : CertTree := (.branch false t111631 [(2,t111632),(6,t111633),(7,t111634)])
theorem t72028_ok : checkTreeNode 11 72 10 [1,2,0,5,4,7,0,0,8,6] [] [] t72028 = true := by
  dsimp only [t72028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111631_ok,t111632_ok,t111633_ok,t111634_ok]
  decide +kernel
def t72027 : CertTree := (.branch false t111627 [(2,t111628),(6,t111629),(8,t111630)])
theorem t72027_ok : checkTreeNode 11 72 10 [1,2,0,5,4,7,0,8,0,6] [] [] t72027 = true := by
  dsimp only [t72027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111627_ok,t111628_ok,t111629_ok,t111630_ok]
  decide +kernel
def t72026 : CertTree := (.branch false t111623 [(2,t111624),(5,t111625),(6,t111626)])
theorem t72026_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,8,6,7] [] [] t72026 = true := by
  dsimp only [t72026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111623_ok,t111624_ok,t111625_ok,t111626_ok]
  decide +kernel
def t72025 : CertTree := (.branch false t111619 [(2,t111620),(5,t111621),(7,t111622)])
theorem t72025_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,8,0,6,7] [] [] t72025 = true := by
  dsimp only [t72025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111619_ok,t111620_ok,t111621_ok,t111622_ok]
  decide +kernel
def t72024 : CertTree := (.branch false t111615 [(2,t111616),(6,t111617),(7,t111618)])
theorem t72024_ok : checkTreeNode 11 72 10 [1,2,0,5,4,8,0,0,6,7] [] [] t72024 = true := by
  dsimp only [t72024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111615_ok,t111616_ok,t111617_ok,t111618_ok]
  decide +kernel
def t72023 : CertTree := (.branch false t111611 [(2,t111612),(5,t111613),(6,t111614)])
theorem t72023_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,7,6,8] [] [] t72023 = true := by
  dsimp only [t72023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111611_ok,t111612_ok,t111613_ok,t111614_ok]
  decide +kernel
def t72022 : CertTree := (.branch false t111607 [(2,t111608),(5,t111609),(7,t111610)])
theorem t72022_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,7,0,6,8] [] [] t72022 = true := by
  dsimp only [t72022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111607_ok,t111608_ok,t111609_ok,t111610_ok]
  decide +kernel
def t72021 : CertTree := (.branch false t111603 [(2,t111604),(6,t111605),(7,t111606)])
theorem t72021_ok : checkTreeNode 11 72 10 [1,2,0,5,4,7,0,0,6,8] [] [] t72021 = true := by
  dsimp only [t72021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111603_ok,t111604_ok,t111605_ok,t111606_ok]
  decide +kernel
def t72020 : CertTree := (.branch false t111599 [(2,t111600),(5,t111601),(6,t111602)])
theorem t72020_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,6,8,7] [] [] t72020 = true := by
  dsimp only [t72020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111599_ok,t111600_ok,t111601_ok,t111602_ok]
  decide +kernel
def t72019 : CertTree := (.branch false t111595 [(2,t111596),(5,t111597),(6,t111598)])
theorem t72019_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,0,6,7,8] [] [] t72019 = true := by
  dsimp only [t72019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111595_ok,t111596_ok,t111597_ok,t111598_ok]
  decide +kernel
def t72018 : CertTree := (.branch false t111591 [(2,t111592),(5,t111593),(7,t111594)])
theorem t72018_ok : checkTreeNode 11 72 10 [1,2,0,5,4,0,6,0,8,7] [] [] t72018 = true := by
  dsimp only [t72018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111591_ok,t111592_ok,t111593_ok,t111594_ok]
  decide +kernel
def t39843 : CertTree := (.advance 3 5 t72037)
theorem t39843_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,8,7,6] [] [] t39843 = true := by
  dsimp only [t39843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72037_ok]
  decide +kernel
def t39842 : CertTree := (.advance 3 5 t72036)
theorem t39842_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,0,7,6] [] [] t39842 = true := by
  dsimp only [t39842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72036_ok]
  decide +kernel
def t39841 : CertTree := (.advance 3 5 t72035)
theorem t39841_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,0,7,6] [] [] t39841 = true := by
  dsimp only [t39841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72035_ok]
  decide +kernel
def t39840 : CertTree := (.conflictDup 2 4 8 10)
theorem t39840_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,0,7,6] [] [] t39840 = true := by
  decide +kernel
def t39839 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t39839_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,0,7,6] [8] [] t39839 = true := by
  decide +kernel
def t39838 : CertTree := (.advance 3 5 t72034)
theorem t39838_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,7,8,6] [] [] t39838 = true := by
  dsimp only [t39838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72034_ok]
  decide +kernel
def t39837 : CertTree := (.advance 3 5 t72033)
theorem t39837_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,7,0,6] [] [] t39837 = true := by
  dsimp only [t39837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72033_ok]
  decide +kernel
def t39836 : CertTree := (.advance 3 5 t72032)
theorem t39836_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,7,0,6] [] [] t39836 = true := by
  dsimp only [t39836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72032_ok]
  decide +kernel
def t39835 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39835_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,7,0,6] [] [] t39835 = true := by
  decide +kernel
def t39834 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39834_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,7,0,6] [8] [] t39834 = true := by
  decide +kernel
def t39833 : CertTree := (.advance 3 5 t72031)
theorem t39833_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,0,8,6] [] [] t39833 = true := by
  dsimp only [t39833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72031_ok]
  decide +kernel
def t39832 : CertTree := (.advance 3 5 t72030)
theorem t39832_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,8,0,6] [] [] t39832 = true := by
  dsimp only [t39832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72030_ok]
  decide +kernel
def t39831 : CertTree := (.advance 3 5 t72029)
theorem t39831_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,7,0,0,6] [] [] t39831 = true := by
  dsimp only [t39831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72029_ok]
  decide +kernel
def t39830 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39830_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,7,0,0,6] [] [] t39830 = true := by
  decide +kernel
def t39829 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39829_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,0,0,6] [8] [] t39829 = true := by
  decide +kernel
def t39828 : CertTree := (.advance 3 5 t72028)
theorem t39828_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,0,8,6] [] [] t39828 = true := by
  dsimp only [t39828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72028_ok]
  decide +kernel
def t39827 : CertTree := (.advance 3 5 t72027)
theorem t39827_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,8,0,6] [] [] t39827 = true := by
  dsimp only [t39827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72027_ok]
  decide +kernel
def t39826 : CertTree := (.dual 9998 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210),(2500,p 0x4a52)] [])
theorem t39826_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,8,0,0,6] [] [] t39826 = true := by
  decide +kernel
def t39825 : CertTree := (.conflictDup 0 3 4 6)
theorem t39825_ok : checkTreeNode 11 72 9 [1,2,8,5,4,7,0,0,0,6] [] [] t39825 = true := by
  decide +kernel
def t39824 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39824_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,0,0,6] [8] [] t39824 = true := by
  decide +kernel
def t39823 : CertTree := (.advance 3 5 t72026)
theorem t39823_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,8,6,7] [] [] t39823 = true := by
  dsimp only [t39823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72026_ok]
  decide +kernel
def t39822 : CertTree := (.advance 3 5 t72025)
theorem t39822_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,0,6,7] [] [] t39822 = true := by
  dsimp only [t39822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72025_ok]
  decide +kernel
def t39821 : CertTree := (.advance 3 5 t72024)
theorem t39821_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,0,6,7] [] [] t39821 = true := by
  dsimp only [t39821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72024_ok]
  decide +kernel
def t39820 : CertTree := (.conflictDup 2 4 8 10)
theorem t39820_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,0,6,7] [] [] t39820 = true := by
  decide +kernel
def t39819 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t39819_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,0,6,7] [8] [] t39819 = true := by
  decide +kernel
def t39818 : CertTree := (.advance 3 5 t72023)
theorem t39818_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,7,6,8] [] [] t39818 = true := by
  dsimp only [t39818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72023_ok]
  decide +kernel
def t39817 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39817_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,7,6,0] [] [] t39817 = true := by
  decide +kernel
def t39816 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39816_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,7,6,0] [] [] t39816 = true := by
  decide +kernel
def t39815 : CertTree := (.conflictDup 2 4 7 9)
theorem t39815_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,7,6,0] [] [] t39815 = true := by
  decide +kernel
def t39814 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39814_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,7,6,0] [8] [] t39814 = true := by
  decide +kernel
def t39813 : CertTree := (.advance 3 5 t72022)
theorem t39813_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,0,6,8] [] [] t39813 = true := by
  dsimp only [t39813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72022_ok]
  decide +kernel
def t39812 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39812_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,8,6,0] [] [] t39812 = true := by
  decide +kernel
def t39811 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39811_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,7,0,6,0] [] [] t39811 = true := by
  decide +kernel
def t39810 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39810_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,7,0,6,0] [] [] t39810 = true := by
  decide +kernel
def t39809 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39809_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,7,0,6,0] [8] [] t39809 = true := by
  decide +kernel
def t39808 : CertTree := (.advance 3 5 t72021)
theorem t39808_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,0,6,8] [] [] t39808 = true := by
  dsimp only [t39808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72021_ok]
  decide +kernel
def t39807 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39807_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,8,6,0] [] [] t39807 = true := by
  decide +kernel
def t39806 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39806_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,8,0,6,0] [] [] t39806 = true := by
  decide +kernel
def t39805 : CertTree := (.conflictDup 0 3 4 6)
theorem t39805_ok : checkTreeNode 11 72 9 [1,2,8,5,4,7,0,0,6,0] [] [] t39805 = true := by
  decide +kernel
def t39804 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39804_ok : checkTreeNode 11 72 9 [1,2,0,5,4,7,0,0,6,0] [8] [] t39804 = true := by
  decide +kernel
def t39803 : CertTree := (.advance 3 5 t72020)
theorem t39803_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,6,8,7] [] [] t39803 = true := by
  dsimp only [t39803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72020_ok]
  decide +kernel
def t39802 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c),(2,p 0x4a52)] [])
theorem t39802_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,6,0,7] [] [] t39802 = true := by
  decide +kernel
def t39801 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t39801_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,6,0,7] [] [] t39801 = true := by
  decide +kernel
def t39800 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t39800_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,6,0,7] [] [] t39800 = true := by
  decide +kernel
def t39799 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t39799_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,6,0,7] [8] [] t39799 = true := by
  decide +kernel
def t39798 : CertTree := (.advance 3 5 t72019)
theorem t39798_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,6,7,8] [] [] t39798 = true := by
  dsimp only [t39798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72019_ok]
  decide +kernel
def t39797 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39797_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,8,6,7,0] [] [] t39797 = true := by
  decide +kernel
def t39796 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t39796_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,0,6,7,0] [] [] t39796 = true := by
  decide +kernel
def t39795 : CertTree := (.conflictDup 2 4 7 9)
theorem t39795_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,0,6,7,0] [] [] t39795 = true := by
  decide +kernel
def t39794 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t39794_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,0,6,7,0] [8] [] t39794 = true := by
  decide +kernel
def t39793 : CertTree := (.advance 3 5 t72018)
theorem t39793_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,6,0,8,7] [] [] t39793 = true := by
  dsimp only [t39793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72018_ok]
  decide +kernel
def t39792 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c),(2,p 0x4a52)] [])
theorem t39792_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,6,8,0,7] [] [] t39792 = true := by
  decide +kernel
def t39791 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2)] [])
theorem t39791_ok : checkTreeNode 11 72 9 [1,2,0,5,4,8,6,0,0,7] [] [] t39791 = true := by
  decide +kernel
def t39790 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t39790_ok : checkTreeNode 11 72 9 [1,2,8,5,4,0,6,0,0,7] [] [] t39790 = true := by
  decide +kernel
def t39789 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39789_ok : checkTreeNode 11 72 9 [1,2,0,5,4,0,6,0,0,7] [8] [] t39789 = true := by
  decide +kernel
def t19187 : CertTree := (.branch false t39839 [(2,t39840),(5,t39841),(6,t39842),(7,t39843)])
theorem t19187_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,0,7,6] [] [] t19187 = true := by
  dsimp only [t19187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39839_ok,t39840_ok,t39841_ok,t39842_ok,t39843_ok]
  decide +kernel
def t19186 : CertTree := (.branch false t39834 [(2,t39835),(5,t39836),(6,t39837),(8,t39838)])
theorem t19186_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,7,0,6] [] [] t19186 = true := by
  dsimp only [t19186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39834_ok,t39835_ok,t39836_ok,t39837_ok,t39838_ok]
  decide +kernel
def t19185 : CertTree := (.branch false t39829 [(2,t39830),(5,t39831),(7,t39832),(8,t39833)])
theorem t19185_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,7,0,0,6] [] [] t19185 = true := by
  dsimp only [t19185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39829_ok,t39830_ok,t39831_ok,t39832_ok,t39833_ok]
  decide +kernel
def t19184 : CertTree := (.branch false t39824 [(2,t39825),(6,t39826),(7,t39827),(8,t39828)])
theorem t19184_ok : checkTreeNode 11 72 8 [1,2,0,5,4,7,0,0,0,6] [] [] t19184 = true := by
  dsimp only [t19184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39824_ok,t39825_ok,t39826_ok,t39827_ok,t39828_ok]
  decide +kernel
def t19183 : CertTree := (.conflictDup 1 3 3 5)
theorem t19183_ok : checkTreeNode 11 72 8 [1,2,7,5,4,0,0,0,0,6] [] [] t19183 = true := by
  decide +kernel
def t19182 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t19182_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,0,0,6] [7] [] t19182 = true := by
  decide +kernel
def t19181 : CertTree := (.branch false t39819 [(2,t39820),(5,t39821),(6,t39822),(7,t39823)])
theorem t19181_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,0,6,7] [] [] t19181 = true := by
  dsimp only [t19181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39819_ok,t39820_ok,t39821_ok,t39822_ok,t39823_ok]
  decide +kernel
def t19180 : CertTree := (.branch false t39814 [(2,t39815),(5,t39816),(6,t39817),(9,t39818)])
theorem t19180_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,7,6,0] [] [] t19180 = true := by
  dsimp only [t19180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39814_ok,t39815_ok,t39816_ok,t39817_ok,t39818_ok]
  decide +kernel
def t19179 : CertTree := (.branch false t39809 [(2,t39810),(5,t39811),(7,t39812),(9,t39813)])
theorem t19179_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,7,0,6,0] [] [] t19179 = true := by
  dsimp only [t19179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39809_ok,t39810_ok,t39811_ok,t39812_ok,t39813_ok]
  decide +kernel
def t19178 : CertTree := (.branch false t39804 [(2,t39805),(6,t39806),(7,t39807),(9,t39808)])
theorem t19178_ok : checkTreeNode 11 72 8 [1,2,0,5,4,7,0,0,6,0] [] [] t19178 = true := by
  dsimp only [t19178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39804_ok,t39805_ok,t39806_ok,t39807_ok,t39808_ok]
  decide +kernel
def t19177 : CertTree := (.conflictDup 1 3 3 5)
theorem t19177_ok : checkTreeNode 11 72 8 [1,2,7,5,4,0,0,0,6,0] [] [] t19177 = true := by
  decide +kernel
def t19176 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19176_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,0,6,0] [7] [] t19176 = true := by
  decide +kernel
def t19175 : CertTree := (.branch false t39799 [(2,t39800),(5,t39801),(6,t39802),(8,t39803)])
theorem t19175_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,6,0,7] [] [] t19175 = true := by
  dsimp only [t19175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39799_ok,t39800_ok,t39801_ok,t39802_ok,t39803_ok]
  decide +kernel
def t19174 : CertTree := (.branch false t39794 [(2,t39795),(5,t39796),(6,t39797),(9,t39798)])
theorem t19174_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,6,7,0] [] [] t19174 = true := by
  dsimp only [t19174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39794_ok,t39795_ok,t39796_ok,t39797_ok,t39798_ok]
  decide +kernel
def t19173 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19173_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,7,6,0,0] [] [] t19173 = true := by
  decide +kernel
def t19172 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19172_ok : checkTreeNode 11 72 8 [1,2,0,5,4,7,0,6,0,0] [] [] t19172 = true := by
  decide +kernel
def t19171 : CertTree := (.conflictDup 1 3 3 5)
theorem t19171_ok : checkTreeNode 11 72 8 [1,2,7,5,4,0,0,6,0,0] [] [] t19171 = true := by
  decide +kernel
def t19170 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19170_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,0,6,0,0] [7] [] t19170 = true := by
  decide +kernel
def t19169 : CertTree := (.branch false t39789 [(2,t39790),(5,t39791),(7,t39792),(8,t39793)])
theorem t19169_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,6,0,0,7] [] [] t19169 = true := by
  dsimp only [t19169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39789_ok,t39790_ok,t39791_ok,t39792_ok,t39793_ok]
  decide +kernel
def t19168 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t19168_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,6,0,7,0] [] [] t19168 = true := by
  decide +kernel
def t19167 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19167_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,6,7,0,0] [] [] t19167 = true := by
  decide +kernel
def t19166 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19166_ok : checkTreeNode 11 72 8 [1,2,0,5,4,7,6,0,0,0] [] [] t19166 = true := by
  decide +kernel
def t19165 : CertTree := (.conflictDup 1 3 3 5)
theorem t19165_ok : checkTreeNode 11 72 8 [1,2,7,5,4,0,6,0,0,0] [] [] t19165 = true := by
  decide +kernel
def t19164 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19164_ok : checkTreeNode 11 72 8 [1,2,0,5,4,0,6,0,0,0] [7] [] t19164 = true := by
  decide +kernel
def t6967 : CertTree := (.branch false t19182 [(2,t19183),(5,t19184),(6,t19185),(7,t19186),(8,t19187)])
theorem t6967_ok : checkTreeNode 11 72 7 [1,2,0,5,4,0,0,0,0,6] [] [] t6967 = true := by
  dsimp only [t6967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19182_ok,t19183_ok,t19184_ok,t19185_ok,t19186_ok,t19187_ok]
  decide +kernel
def t6966 : CertTree := (.branch false t19176 [(2,t19177),(5,t19178),(6,t19179),(7,t19180),(9,t19181)])
theorem t6966_ok : checkTreeNode 11 72 7 [1,2,0,5,4,0,0,0,6,0] [] [] t6966 = true := by
  dsimp only [t6966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19176_ok,t19177_ok,t19178_ok,t19179_ok,t19180_ok,t19181_ok]
  decide +kernel
def t6965 : CertTree := (.branch false t19170 [(2,t19171),(5,t19172),(6,t19173),(8,t19174),(9,t19175)])
theorem t6965_ok : checkTreeNode 11 72 7 [1,2,0,5,4,0,0,6,0,0] [] [] t6965 = true := by
  dsimp only [t6965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19170_ok,t19171_ok,t19172_ok,t19173_ok,t19174_ok,t19175_ok]
  decide +kernel
def t6964 : CertTree := (.branch false t19164 [(2,t19165),(5,t19166),(7,t19167),(8,t19168),(9,t19169)])
theorem t6964_ok : checkTreeNode 11 72 7 [1,2,0,5,4,0,6,0,0,0] [] [] t6964 = true := by
  dsimp only [t6964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19164_ok,t19165_ok,t19166_ok,t19167_ok,t19168_ok,t19169_ok]
  decide +kernel
def t6963 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t6963_ok : checkTreeNode 11 72 7 [1,2,0,5,4,6,0,0,0,0] [] [] t6963 = true := by
  decide +kernel
def t6962 : CertTree := (.conflictDup 0 3 3 5)
theorem t6962_ok : checkTreeNode 11 72 7 [1,2,6,5,4,0,0,0,0,0] [] [] t6962 = true := by
  decide +kernel
def t6961 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t6961_ok : checkTreeNode 11 72 7 [1,2,0,5,4,0,0,0,0,0] [6] [] t6961 = true := by
  decide +kernel
def t1985 : CertTree := (.branch false t6961 [(2,t6962),(5,t6963),(6,t6964),(7,t6965),(8,t6966),(9,t6967)])
theorem t1985_ok : checkTreeNode 11 72 6 [1,2,0,5,4,0,0,0,0,0] [] [] t1985 = true := by
  dsimp only [t1985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6961_ok,t6962_ok,t6963_ok,t6964_ok,t6965_ok,t6966_ok,t6967_ok]
  decide +kernel
end Pure11L72
