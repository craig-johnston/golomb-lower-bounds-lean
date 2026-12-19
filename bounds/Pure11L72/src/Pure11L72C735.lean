import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230421 : CertTree := (.conflictDup 2 4 6 10)
theorem t230421_ok : checkTreeNode 11 72 19 [1,3,18,7,5,10,6,8,9,2] [13] [] t230421 = true := by
  decide +kernel
def t230420 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230420_ok : checkTreeNode 11 72 19 [1,3,0,7,5,10,6,8,9,2] [18,13] [] t230420 = true := by
  decide +kernel
def t230005 : CertTree := (.branch false t230420 [(2,t230421)])
theorem t230005_ok : checkTreeNode 11 72 18 [1,3,0,7,5,10,6,8,9,2] [13] [] t230005 = true := by
  dsimp only [t230005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230420_ok,t230421_ok]
  decide +kernel
def t229010 : CertTree := (.conflictDup 0 3 7 10)
theorem t229010_ok : checkTreeNode 11 72 17 [1,3,16,10,5,8,6,11,7,2] [12] [] t229010 = true := by
  decide +kernel
def t229009 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229009_ok : checkTreeNode 11 72 17 [1,3,0,10,5,8,6,11,7,2] [16,12] [] t229009 = true := by
  decide +kernel
def t229008 : CertTree := (.conflictDup 1 3 7 10)
theorem t229008_ok : checkTreeNode 11 72 17 [1,3,16,10,5,7,6,8,9,2] [] [] t229008 = true := by
  decide +kernel
def t229007 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229007_ok : checkTreeNode 11 72 17 [1,3,0,10,5,7,6,8,9,2] [16] [] t229007 = true := by
  decide +kernel
def t229006 : CertTree := (.advance 7 9 t230005)
theorem t229006_ok : checkTreeNode 11 72 17 [1,3,0,7,5,10,6,8,9,2] [13] [] t229006 = true := by
  dsimp only [t229006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230005_ok]
  decide +kernel
def t226784 : CertTree := (.branch false t229009 [(2,t229010)])
theorem t226784_ok : checkTreeNode 11 72 16 [1,3,0,10,5,8,6,11,7,2] [12] [] t226784 = true := by
  dsimp only [t226784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229009_ok,t229010_ok]
  decide +kernel
def t226783 : CertTree := (.branch false t229007 [(2,t229008)])
theorem t226783_ok : checkTreeNode 11 72 16 [1,3,0,10,5,7,6,8,9,2] [] [] t226783 = true := by
  dsimp only [t226783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229007_ok,t229008_ok]
  decide +kernel
def t226782 : CertTree := (.advance 5 7 t229006)
theorem t226782_ok : checkTreeNode 11 72 16 [1,3,0,7,5,10,6,8,9,2] [13] [] t226782 = true := by
  dsimp only [t226782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229006_ok]
  decide +kernel
def t222458 : CertTree := (.advance 3 5 t226784)
theorem t222458_ok : checkTreeNode 11 72 15 [1,3,0,10,5,8,6,11,7,2] [12] [] t222458 = true := by
  dsimp only [t222458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226784_ok]
  decide +kernel
def t222457 : CertTree := (.conflictDup 0 3 7 9)
theorem t222457_ok : checkTreeNode 11 72 15 [1,3,14,8,5,10,6,11,7,2] [12] [] t222457 = true := by
  decide +kernel
def t222456 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222456_ok : checkTreeNode 11 72 15 [1,3,0,8,5,10,6,11,7,2] [14,12] [] t222456 = true := by
  decide +kernel
def t222455 : CertTree := (.conflictDup 2 5 6 10)
theorem t222455_ok : checkTreeNode 11 72 15 [1,3,14,8,5,11,6,12,7,2] [10] [] t222455 = true := by
  decide +kernel
def t222454 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222454_ok : checkTreeNode 11 72 15 [1,3,0,8,5,11,6,12,7,2] [14,10] [] t222454 = true := by
  decide +kernel
def t222453 : CertTree := (.conflictDup 4 6 7 10)
theorem t222453_ok : checkTreeNode 11 72 15 [1,3,8,0,5,14,6,10,7,2] [13] [] t222453 = true := by
  decide +kernel
def t222452 : CertTree := (.conflictDup 3 5 7 10)
theorem t222452_ok : checkTreeNode 11 72 15 [1,3,8,14,5,0,6,10,7,2] [13] [] t222452 = true := by
  decide +kernel
def t222451 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t222451_ok : checkTreeNode 11 72 15 [1,3,8,0,5,0,6,10,7,2] [14,13] [] t222451 = true := by
  decide +kernel
def t222450 : CertTree := (.conflictDup 2 4 7 10)
theorem t222450_ok : checkTreeNode 11 72 15 [1,3,8,14,5,10,6,13,7,2] [] [] t222450 = true := by
  decide +kernel
def t222449 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222449_ok : checkTreeNode 11 72 15 [1,3,8,0,5,10,6,13,7,2] [14] [] t222449 = true := by
  decide +kernel
def t222448 : CertTree := (.advance 3 5 t226783)
theorem t222448_ok : checkTreeNode 11 72 15 [1,3,0,10,5,7,6,8,9,2] [] [] t222448 = true := by
  dsimp only [t222448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226783_ok]
  decide +kernel
def t222447 : CertTree := (.advance 4 6 t226782)
theorem t222447_ok : checkTreeNode 11 72 15 [1,3,0,7,5,10,6,8,9,2] [13] [] t222447 = true := by
  dsimp only [t222447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226782_ok]
  decide +kernel
def t212384 : CertTree := (.advance 5 7 t222458)
theorem t212384_ok : checkTreeNode 11 72 14 [1,3,0,10,5,8,6,11,7,2] [12] [] t212384 = true := by
  dsimp only [t212384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222458_ok]
  decide +kernel
def t212383 : CertTree := (.branch false t222456 [(2,t222457)])
theorem t212383_ok : checkTreeNode 11 72 14 [1,3,0,8,5,10,6,11,7,2] [12] [] t212383 = true := by
  dsimp only [t212383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222456_ok,t222457_ok]
  decide +kernel
def t212382 : CertTree := (.branch false t222454 [(2,t222455)])
theorem t212382_ok : checkTreeNode 11 72 14 [1,3,0,8,5,11,6,12,7,2] [10] [] t212382 = true := by
  dsimp only [t212382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222454_ok,t222455_ok]
  decide +kernel
def t212381 : CertTree := (.conflictDup 5 7 7 10)
theorem t212381_ok : checkTreeNode 11 72 14 [1,3,8,0,5,13,6,10,7,2] [] [] t212381 = true := by
  decide +kernel
def t212380 : CertTree := (.conflictDup 0 4 6 10)
theorem t212380_ok : checkTreeNode 11 72 14 [1,3,8,13,5,0,6,10,7,2] [] [] t212380 = true := by
  decide +kernel
def t212379 : CertTree := (.branch false t222451 [(3,t222452),(5,t222453)])
theorem t212379_ok : checkTreeNode 11 72 14 [1,3,8,0,5,0,6,10,7,2] [13] [] t212379 = true := by
  dsimp only [t212379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222451_ok,t222452_ok,t222453_ok]
  decide +kernel
def t212378 : CertTree := (.branch false t222449 [(3,t222450)])
theorem t212378_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,6,13,7,2] [] [] t212378 = true := by
  dsimp only [t212378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222449_ok,t222450_ok]
  decide +kernel
def t212377 : CertTree := (.conflictDup 2 4 4 7)
theorem t212377_ok : checkTreeNode 11 72 14 [1,3,8,13,5,10,6,0,7,2] [] [] t212377 = true := by
  decide +kernel
def t212376 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t212376_ok : checkTreeNode 11 72 14 [1,3,8,0,5,10,6,0,7,2] [13] [] t212376 = true := by
  decide +kernel
def t212375 : CertTree := (.conflictDup 0 4 7 10)
theorem t212375_ok : checkTreeNode 11 72 14 [1,3,8,10,5,0,6,13,7,2] [] [] t212375 = true := by
  decide +kernel
def t212374 : CertTree := (.conflictDup 2 4 4 6)
theorem t212374_ok : checkTreeNode 11 72 14 [1,3,8,10,5,13,6,0,7,2] [] [] t212374 = true := by
  decide +kernel
def t212373 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t212373_ok : checkTreeNode 11 72 14 [1,3,8,10,5,0,6,0,7,2] [13] [] t212373 = true := by
  decide +kernel
def t212372 : CertTree := (.conflictDup 0 4 6 10)
theorem t212372_ok : checkTreeNode 11 72 14 [1,3,13,10,5,11,6,12,7,2] [8] [] t212372 = true := by
  decide +kernel
def t212371 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212371_ok : checkTreeNode 11 72 14 [1,3,0,10,5,11,6,12,7,2] [13,8] [] t212371 = true := by
  decide +kernel
def t212370 : CertTree := (.advance 6 8 t222448)
theorem t212370_ok : checkTreeNode 11 72 14 [1,3,0,10,5,7,6,8,9,2] [] [] t212370 = true := by
  dsimp only [t212370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222448_ok]
  decide +kernel
def t212369 : CertTree := (.conflictDup 5 7 7 10)
theorem t212369_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,6,9,8,2] [11] [] t212369 = true := by
  decide +kernel
def t212368 : CertTree := (.conflictDup 0 3 7 9)
theorem t212368_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,6,9,8,2] [11] [] t212368 = true := by
  decide +kernel
def t212367 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212367_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,6,9,8,2] [13,11] [] t212367 = true := by
  decide +kernel
def t212366 : CertTree := (.conflictDup 3 6 7 9)
theorem t212366_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,6,13,8,2] [11] [] t212366 = true := by
  decide +kernel
def t212365 : CertTree := (.conflictDup 2 4 4 7)
theorem t212365_ok : checkTreeNode 11 72 14 [1,3,13,7,5,9,6,0,8,2] [11] [] t212365 = true := by
  decide +kernel
def t212364 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212364_ok : checkTreeNode 11 72 14 [1,3,0,7,5,9,6,0,8,2] [13,11] [] t212364 = true := by
  decide +kernel
def t212363 : CertTree := (.conflictDup 0 3 7 9)
theorem t212363_ok : checkTreeNode 11 72 14 [1,3,13,7,5,10,6,8,9,2] [] [] t212363 = true := by
  decide +kernel
def t212362 : CertTree := (.advance 6 8 t222447)
theorem t212362_ok : checkTreeNode 11 72 14 [1,3,0,7,5,10,6,8,9,2] [13] [] t212362 = true := by
  dsimp only [t212362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222447_ok]
  decide +kernel
def t212361 : CertTree := (.conflictDup 5 7 7 10)
theorem t212361_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,6,8,9,2] [10] [] t212361 = true := by
  decide +kernel
def t212360 : CertTree := (.conflictDup 0 3 7 9)
theorem t212360_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,6,8,9,2] [10] [] t212360 = true := by
  decide +kernel
def t212359 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212359_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,6,8,9,2] [13,10] [] t212359 = true := by
  decide +kernel
def t192587 : CertTree := (.conflictDup 0 4 6 10)
theorem t192587_ok : checkTreeNode 11 72 13 [1,3,12,10,5,8,6,11,7,2] [] [] t192587 = true := by
  decide +kernel
def t192586 : CertTree := (.advance 4 6 t212384)
theorem t192586_ok : checkTreeNode 11 72 13 [1,3,0,10,5,8,6,11,7,2] [12] [] t192586 = true := by
  dsimp only [t192586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212384_ok]
  decide +kernel
def t192585 : CertTree := (.conflictDup 4 7 7 9)
theorem t192585_ok : checkTreeNode 11 72 13 [1,3,0,10,5,8,6,12,7,2] [11] [] t192585 = true := by
  decide +kernel
def t192584 : CertTree := (.conflictDup 1 3 3 5)
theorem t192584_ok : checkTreeNode 11 72 13 [1,3,12,10,5,8,6,0,7,2] [11] [] t192584 = true := by
  decide +kernel
def t192583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192583_ok : checkTreeNode 11 72 13 [1,3,0,10,5,8,6,0,7,2] [12,11] [] t192583 = true := by
  decide +kernel
def t192582 : CertTree := (.conflictDup 4 7 7 9)
theorem t192582_ok : checkTreeNode 11 72 13 [1,3,0,11,5,8,6,12,7,2] [10] [] t192582 = true := by
  decide +kernel
def t192581 : CertTree := (.conflictDup 0 3 3 5)
theorem t192581_ok : checkTreeNode 11 72 13 [1,3,12,11,5,8,6,0,7,2] [10] [] t192581 = true := by
  decide +kernel
def t192580 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192580_ok : checkTreeNode 11 72 13 [1,3,0,11,5,8,6,0,7,2] [12,10] [] t192580 = true := by
  decide +kernel
def t192579 : CertTree := (.conflictDup 4 6 7 9)
theorem t192579_ok : checkTreeNode 11 72 13 [1,3,0,8,5,12,6,10,7,2] [11] [] t192579 = true := by
  decide +kernel
def t192578 : CertTree := (.conflictDup 2 5 6 10)
theorem t192578_ok : checkTreeNode 11 72 13 [1,3,12,8,5,0,6,10,7,2] [11] [] t192578 = true := by
  decide +kernel
def t192577 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192577_ok : checkTreeNode 11 72 13 [1,3,0,8,5,0,6,10,7,2] [12,11] [] t192577 = true := by
  decide +kernel
def t192576 : CertTree := (.conflictDup 2 4 7 10)
theorem t192576_ok : checkTreeNode 11 72 13 [1,3,12,8,5,10,6,11,7,2] [] [] t192576 = true := by
  decide +kernel
def t192575 : CertTree := (.advance 3 5 t212383)
theorem t192575_ok : checkTreeNode 11 72 13 [1,3,0,8,5,10,6,11,7,2] [12] [] t192575 = true := by
  dsimp only [t192575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212383_ok]
  decide +kernel
def t192574 : CertTree := (.conflictDup 4 7 7 10)
theorem t192574_ok : checkTreeNode 11 72 13 [1,3,0,8,5,10,6,12,7,2] [11] [] t192574 = true := by
  decide +kernel
def t192573 : CertTree := (.conflictDup 0 3 5 7)
theorem t192573_ok : checkTreeNode 11 72 13 [1,3,12,8,5,10,6,0,7,2] [11] [] t192573 = true := by
  decide +kernel
def t192572 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192572_ok : checkTreeNode 11 72 13 [1,3,0,8,5,10,6,0,7,2] [12,11] [] t192572 = true := by
  decide +kernel
def t192571 : CertTree := (.conflictDup 5 7 7 9)
theorem t192571_ok : checkTreeNode 11 72 13 [1,3,0,8,5,12,6,11,7,2] [10] [] t192571 = true := by
  decide +kernel
def t192570 : CertTree := (.conflictDup 2 4 7 10)
theorem t192570_ok : checkTreeNode 11 72 13 [1,3,12,8,5,0,6,11,7,2] [10] [] t192570 = true := by
  decide +kernel
def t192569 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192569_ok : checkTreeNode 11 72 13 [1,3,0,8,5,0,6,11,7,2] [12,10] [] t192569 = true := by
  decide +kernel
def t192568 : CertTree := (.advance 3 5 t212382)
theorem t192568_ok : checkTreeNode 11 72 13 [1,3,0,8,5,11,6,12,7,2] [10] [] t192568 = true := by
  dsimp only [t192568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212382_ok]
  decide +kernel
def t192567 : CertTree := (.conflictDup 0 3 4 6)
theorem t192567_ok : checkTreeNode 11 72 13 [1,3,12,8,5,11,6,0,7,2] [10] [] t192567 = true := by
  decide +kernel
def t192566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192566_ok : checkTreeNode 11 72 13 [1,3,0,8,5,11,6,0,7,2] [12,10] [] t192566 = true := by
  decide +kernel
def t192565 : CertTree := (.branch false t212379 [(3,t212380),(5,t212381)])
theorem t192565_ok : checkTreeNode 11 72 13 [1,3,8,0,5,0,6,10,7,2] [] [] t192565 = true := by
  dsimp only [t192565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212379_ok,t212380_ok,t212381_ok]
  decide +kernel
def t192564 : CertTree := (.branch false t212376 [(3,t212377),(7,t212378)])
theorem t192564_ok : checkTreeNode 11 72 13 [1,3,8,0,5,10,6,0,7,2] [] [] t192564 = true := by
  dsimp only [t192564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212376_ok,t212377_ok,t212378_ok]
  decide +kernel
def t192563 : CertTree := (.branch false t212373 [(5,t212374),(7,t212375)])
theorem t192563_ok : checkTreeNode 11 72 13 [1,3,8,10,5,0,6,0,7,2] [] [] t192563 = true := by
  dsimp only [t192563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212373_ok,t212374_ok,t212375_ok]
  decide +kernel
def t192562 : CertTree := (.conflictDup 5 7 7 9)
theorem t192562_ok : checkTreeNode 11 72 13 [1,3,0,10,5,12,6,11,7,2] [8] [] t192562 = true := by
  decide +kernel
def t192561 : CertTree := (.conflictDup 0 4 6 10)
theorem t192561_ok : checkTreeNode 11 72 13 [1,3,12,10,5,0,6,11,7,2] [8] [] t192561 = true := by
  decide +kernel
def t192560 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192560_ok : checkTreeNode 11 72 13 [1,3,0,10,5,0,6,11,7,2] [12,8] [] t192560 = true := by
  decide +kernel
def t192559 : CertTree := (.branch false t212371 [(2,t212372)])
theorem t192559_ok : checkTreeNode 11 72 13 [1,3,0,10,5,11,6,12,7,2] [8] [] t192559 = true := by
  dsimp only [t192559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212371_ok,t212372_ok]
  decide +kernel
def t192558 : CertTree := (.conflictDup 2 4 4 7)
theorem t192558_ok : checkTreeNode 11 72 13 [1,3,12,10,5,11,6,0,7,2] [8] [] t192558 = true := by
  decide +kernel
def t192557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192557_ok : checkTreeNode 11 72 13 [1,3,0,10,5,11,6,0,7,2] [12,8] [] t192557 = true := by
  decide +kernel
def t192556 : CertTree := (.conflictDup 4 6 7 10)
theorem t192556_ok : checkTreeNode 11 72 13 [1,3,0,9,5,12,6,7,8,2] [11] [] t192556 = true := by
  decide +kernel
def t192555 : CertTree := (.conflictDup 1 3 7 9)
theorem t192555_ok : checkTreeNode 11 72 13 [1,3,12,9,5,0,6,7,8,2] [11] [] t192555 = true := by
  decide +kernel
def t192554 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192554_ok : checkTreeNode 11 72 13 [1,3,0,9,5,0,6,7,8,2] [12,11] [] t192554 = true := by
  decide +kernel
def t192553 : CertTree := (.advance 5 7 t212370)
theorem t192553_ok : checkTreeNode 11 72 13 [1,3,0,10,5,7,6,8,9,2] [] [] t192553 = true := by
  dsimp only [t192553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212370_ok]
  decide +kernel
def t192552 : CertTree := (.branch false t212367 [(2,t212368),(5,t212369)])
theorem t192552_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,6,9,8,2] [11] [] t192552 = true := by
  dsimp only [t192552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212367_ok,t212368_ok,t212369_ok]
  decide +kernel
def t192551 : CertTree := (.branch false t212364 [(2,t212365),(7,t212366)])
theorem t192551_ok : checkTreeNode 11 72 13 [1,3,0,7,5,9,6,0,8,2] [11] [] t192551 = true := by
  dsimp only [t192551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212364_ok,t212365_ok,t212366_ok]
  decide +kernel
def t192550 : CertTree := (.branch false t212362 [(2,t212363)])
theorem t192550_ok : checkTreeNode 11 72 13 [1,3,0,7,5,10,6,8,9,2] [] [] t192550 = true := by
  dsimp only [t192550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212362_ok,t212363_ok]
  decide +kernel
def t192549 : CertTree := (.branch false t212359 [(2,t212360),(5,t212361)])
theorem t192549_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,6,8,9,2] [10] [] t192549 = true := by
  dsimp only [t192549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212359_ok,t212360_ok,t212361_ok]
  decide +kernel
def t192548 : CertTree := (.conflictDup 5 7 8 10)
theorem t192548_ok : checkTreeNode 11 72 13 [1,3,7,0,5,8,6,9,12,2] [] [] t192548 = true := by
  decide +kernel
def t192547 : CertTree := (.conflictDup 0 4 5 8)
theorem t192547_ok : checkTreeNode 11 72 13 [1,3,7,12,5,8,6,9,0,2] [] [] t192547 = true := by
  decide +kernel
def t192546 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192546_ok : checkTreeNode 11 72 13 [1,3,7,0,5,8,6,9,0,2] [12] [] t192546 = true := by
  decide +kernel
def t192545 : CertTree := (.conflictDup 4 6 6 8)
theorem t192545_ok : checkTreeNode 11 72 13 [1,3,0,9,5,12,6,11,8,2] [7] [] t192545 = true := by
  decide +kernel
def t192544 : CertTree := (.conflictDup 2 4 7 10)
theorem t192544_ok : checkTreeNode 11 72 13 [1,3,12,9,5,0,6,11,8,2] [7] [] t192544 = true := by
  decide +kernel
def t192543 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192543_ok : checkTreeNode 11 72 13 [1,3,0,9,5,0,6,11,8,2] [12,7] [] t192543 = true := by
  decide +kernel
def t192542 : CertTree := (.conflictDup 4 7 7 10)
theorem t192542_ok : checkTreeNode 11 72 13 [1,3,0,9,5,11,6,12,8,2] [7] [] t192542 = true := by
  decide +kernel
def t192541 : CertTree := (.conflictDup 0 3 4 6)
theorem t192541_ok : checkTreeNode 11 72 13 [1,3,12,9,5,11,6,0,8,2] [7] [] t192541 = true := by
  decide +kernel
def t192540 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192540_ok : checkTreeNode 11 72 13 [1,3,0,9,5,11,6,0,8,2] [12,7] [] t192540 = true := by
  decide +kernel
def t163354 : CertTree := (.branch false t192586 [(2,t192587)])
theorem t163354_ok : checkTreeNode 11 72 12 [1,3,0,10,5,8,6,11,7,2] [] [] t163354 = true := by
  dsimp only [t163354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192586_ok,t192587_ok]
  decide +kernel
def t163353 : CertTree := (.conflictDup 1 3 5 7)
theorem t163353_ok : checkTreeNode 11 72 12 [1,3,11,10,5,8,6,0,7,2] [] [] t163353 = true := by
  decide +kernel
def t163352 : CertTree := (.branch false t192583 [(2,t192584),(7,t192585)])
theorem t163352_ok : checkTreeNode 11 72 12 [1,3,0,10,5,8,6,0,7,2] [11] [] t163352 = true := by
  dsimp only [t163352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192583_ok,t192584_ok,t192585_ok]
  decide +kernel
def t163351 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t163351_ok : checkTreeNode 11 72 12 [1,3,0,0,5,8,6,11,7,2] [10] [] t163351 = true := by
  decide +kernel
def t163350 : CertTree := (.branch false t192580 [(2,t192581),(7,t192582)])
theorem t163350_ok : checkTreeNode 11 72 12 [1,3,0,11,5,8,6,0,7,2] [10] [] t163350 = true := by
  dsimp only [t163350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192580_ok,t192581_ok,t192582_ok]
  decide +kernel
def t163349 : CertTree := (.conflictDup 1 3 5 7)
theorem t163349_ok : checkTreeNode 11 72 12 [1,3,11,0,5,8,6,0,7,2] [10] [] t163349 = true := by
  decide +kernel
def t163348 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163348_ok : checkTreeNode 11 72 12 [1,3,0,0,5,8,6,0,7,2] [11,10] [] t163348 = true := by
  decide +kernel
def t163347 : CertTree := (.conflictDup 5 7 7 9)
theorem t163347_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,6,10,7,2] [] [] t163347 = true := by
  decide +kernel
def t163346 : CertTree := (.conflictDup 2 4 7 10)
theorem t163346_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,6,10,7,2] [] [] t163346 = true := by
  decide +kernel
def t163345 : CertTree := (.branch false t192577 [(2,t192578),(5,t192579)])
theorem t163345_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,6,10,7,2] [11] [] t163345 = true := by
  dsimp only [t163345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192577_ok,t192578_ok,t192579_ok]
  decide +kernel
def t163344 : CertTree := (.branch false t192575 [(2,t192576)])
theorem t163344_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,6,11,7,2] [] [] t163344 = true := by
  dsimp only [t163344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192575_ok,t192576_ok]
  decide +kernel
def t163343 : CertTree := (.conflictDup 0 3 4 6)
theorem t163343_ok : checkTreeNode 11 72 12 [1,3,11,8,5,10,6,0,7,2] [] [] t163343 = true := by
  decide +kernel
def t163342 : CertTree := (.branch false t192572 [(2,t192573),(7,t192574)])
theorem t163342_ok : checkTreeNode 11 72 12 [1,3,0,8,5,10,6,0,7,2] [11] [] t163342 = true := by
  dsimp only [t163342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192572_ok,t192573_ok,t192574_ok]
  decide +kernel
def t163341 : CertTree := (.branch false t192569 [(2,t192570),(5,t192571)])
theorem t163341_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,6,11,7,2] [10] [] t163341 = true := by
  dsimp only [t163341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192569_ok,t192570_ok,t192571_ok]
  decide +kernel
def t163340 : CertTree := (.branch false t192566 [(2,t192567),(7,t192568)])
theorem t163340_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,6,0,7,2] [10] [] t163340 = true := by
  dsimp only [t163340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192566_ok,t192567_ok,t192568_ok]
  decide +kernel
def t163339 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163339_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,6,0,7,2] [10] [] t163339 = true := by
  decide +kernel
def t163338 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163338_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,6,0,7,2] [11,10] [] t163338 = true := by
  decide +kernel
def t163337 : CertTree := (.advance 0 3 t192565)
theorem t163337_ok : checkTreeNode 11 72 12 [1,3,8,0,5,0,6,10,7,2] [] [] t163337 = true := by
  dsimp only [t163337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192565_ok]
  decide +kernel
def t163336 : CertTree := (.advance 0 3 t192564)
theorem t163336_ok : checkTreeNode 11 72 12 [1,3,8,0,5,10,6,0,7,2] [] [] t163336 = true := by
  dsimp only [t163336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192564_ok]
  decide +kernel
def t163335 : CertTree := (.advance 0 3 t192563)
theorem t163335_ok : checkTreeNode 11 72 12 [1,3,8,10,5,0,6,0,7,2] [] [] t163335 = true := by
  dsimp only [t163335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192563_ok]
  decide +kernel
def t163334 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t163334_ok : checkTreeNode 11 72 12 [1,3,0,0,5,10,6,11,7,2] [8] [] t163334 = true := by
  decide +kernel
def t163333 : CertTree := (.conflictDup 3 5 5 7)
theorem t163333_ok : checkTreeNode 11 72 12 [1,3,0,11,5,10,6,0,7,2] [8] [] t163333 = true := by
  decide +kernel
def t163332 : CertTree := (.conflictDup 0 3 4 6)
theorem t163332_ok : checkTreeNode 11 72 12 [1,3,11,0,5,10,6,0,7,2] [8] [] t163332 = true := by
  decide +kernel
def t163331 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163331_ok : checkTreeNode 11 72 12 [1,3,0,0,5,10,6,0,7,2] [11,8] [] t163331 = true := by
  decide +kernel
def t163330 : CertTree := (.branch false t192560 [(2,t192561),(5,t192562)])
theorem t163330_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,6,11,7,2] [8] [] t163330 = true := by
  dsimp only [t163330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192560_ok,t192561_ok,t192562_ok]
  decide +kernel
def t163329 : CertTree := (.branch false t192557 [(2,t192558),(7,t192559)])
theorem t163329_ok : checkTreeNode 11 72 12 [1,3,0,10,5,11,6,0,7,2] [8] [] t163329 = true := by
  dsimp only [t163329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192557_ok,t192558_ok,t192559_ok]
  decide +kernel
def t163328 : CertTree := (.conflictDup 0 3 3 5)
theorem t163328_ok : checkTreeNode 11 72 12 [1,3,11,10,5,0,6,0,7,2] [8] [] t163328 = true := by
  decide +kernel
def t163327 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163327_ok : checkTreeNode 11 72 12 [1,3,0,10,5,0,6,0,7,2] [11,8] [] t163327 = true := by
  decide +kernel
def t163326 : CertTree := (.conflictDup 5 7 7 10)
theorem t163326_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,6,7,8,2] [] [] t163326 = true := by
  decide +kernel
def t163325 : CertTree := (.conflictDup 0 3 7 9)
theorem t163325_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,6,7,8,2] [] [] t163325 = true := by
  decide +kernel
def t163324 : CertTree := (.branch false t192554 [(2,t192555),(5,t192556)])
theorem t163324_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,6,7,8,2] [11] [] t163324 = true := by
  dsimp only [t163324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192554_ok,t192555_ok,t192556_ok]
  decide +kernel
def t163323 : CertTree := (.conflictDup 5 7 7 9)
theorem t163323_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,6,7,10,2] [8] [] t163323 = true := by
  decide +kernel
def t163322 : CertTree := (.conflictDup 2 5 6 10)
theorem t163322_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,6,7,10,2] [8] [] t163322 = true := by
  decide +kernel
def t163321 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163321_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,6,7,10,2] [11,8] [] t163321 = true := by
  decide +kernel
def t163320 : CertTree := (.conflictDup 3 6 6 9)
theorem t163320_ok : checkTreeNode 11 72 12 [1,3,0,11,5,7,6,9,8,2] [] [] t163320 = true := by
  decide +kernel
def t163319 : CertTree := (.conflictDup 0 3 6 8)
theorem t163319_ok : checkTreeNode 11 72 12 [1,3,11,0,5,7,6,9,8,2] [] [] t163319 = true := by
  decide +kernel
def t163318 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t163318_ok : checkTreeNode 11 72 12 [1,3,0,0,5,7,6,9,8,2] [11] [] t163318 = true := by
  decide +kernel
def t163317 : CertTree := (.conflictDup 3 6 7 10)
theorem t163317_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,6,11,8,2] [] [] t163317 = true := by
  decide +kernel
def t163316 : CertTree := (.conflictDup 1 3 3 5)
theorem t163316_ok : checkTreeNode 11 72 12 [1,3,11,9,5,7,6,0,8,2] [] [] t163316 = true := by
  decide +kernel
def t163315 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t163315_ok : checkTreeNode 11 72 12 [1,3,0,9,5,7,6,0,8,2] [11] [] t163315 = true := by
  decide +kernel
def t163314 : CertTree := (.advance 4 6 t192553)
theorem t163314_ok : checkTreeNode 11 72 12 [1,3,0,10,5,7,6,8,9,2] [] [] t163314 = true := by
  dsimp only [t163314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192553_ok]
  decide +kernel
def t163313 : CertTree := (.conflictDup 5 7 7 9)
theorem t163313_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,6,9,8,2] [] [] t163313 = true := by
  decide +kernel
def t163312 : CertTree := (.conflictDup 2 5 6 9)
theorem t163312_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,6,9,8,2] [] [] t163312 = true := by
  decide +kernel
def t163311 : CertTree := (.advance 3 5 t192552)
theorem t163311_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,6,9,8,2] [11] [] t163311 = true := by
  dsimp only [t163311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192552_ok]
  decide +kernel
def t163310 : CertTree := (.conflictDup 3 6 7 10)
theorem t163310_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,6,11,8,2] [] [] t163310 = true := by
  decide +kernel
def t163309 : CertTree := (.conflictDup 0 3 5 7)
theorem t163309_ok : checkTreeNode 11 72 12 [1,3,11,7,5,9,6,0,8,2] [] [] t163309 = true := by
  decide +kernel
def t163308 : CertTree := (.advance 3 5 t192551)
theorem t163308_ok : checkTreeNode 11 72 12 [1,3,0,7,5,9,6,0,8,2] [11] [] t163308 = true := by
  dsimp only [t163308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192551_ok]
  decide +kernel
def t163307 : CertTree := (.advance 3 5 t192550)
theorem t163307_ok : checkTreeNode 11 72 12 [1,3,0,7,5,10,6,8,9,2] [] [] t163307 = true := by
  dsimp only [t163307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192550_ok]
  decide +kernel
def t163306 : CertTree := (.advance 3 5 t192549)
theorem t163306_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,6,8,9,2] [10] [] t163306 = true := by
  dsimp only [t163306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192549_ok]
  decide +kernel
def t163305 : CertTree := (.branch false t192546 [(3,t192547),(8,t192548)])
theorem t163305_ok : checkTreeNode 11 72 12 [1,3,7,0,5,8,6,9,0,2] [] [] t163305 = true := by
  dsimp only [t163305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192546_ok,t192547_ok,t192548_ok]
  decide +kernel
def t163304 : CertTree := (.branch false t192543 [(2,t192544),(5,t192545)])
theorem t163304_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,6,11,8,2] [7] [] t163304 = true := by
  dsimp only [t163304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192543_ok,t192544_ok,t192545_ok]
  decide +kernel
def t163303 : CertTree := (.branch false t192540 [(2,t192541),(7,t192542)])
theorem t163303_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,6,0,8,2] [7] [] t163303 = true := by
  dsimp only [t163303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192540_ok,t192541_ok,t192542_ok]
  decide +kernel
def t163302 : CertTree := (.conflictDup 1 3 3 5)
theorem t163302_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,6,0,8,2] [7] [] t163302 = true := by
  decide +kernel
def t163301 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163301_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,6,0,8,2] [11,7] [] t163301 = true := by
  decide +kernel
def t126810 : CertTree := (.conflictDup 4 6 7 9)
theorem t126810_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,6,8,7,2] [] [] t126810 = true := by
  decide +kernel
def t126809 : CertTree := (.conflictDup 3 5 7 9)
theorem t126809_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,6,8,7,2] [] [] t126809 = true := by
  decide +kernel
def t126808 : CertTree := (.conflictDup 0 3 6 8)
theorem t126808_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,6,8,7,2] [] [] t126808 = true := by
  decide +kernel
def t126807 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t126807_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,6,8,7,2] [10] [] t126807 = true := by
  decide +kernel
def t126806 : CertTree := (.conflictDup 4 7 7 10)
theorem t126806_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,6,10,7,2] [] [] t126806 = true := by
  decide +kernel
def t126805 : CertTree := (.branch false t163352 [(2,t163353),(7,t163354)])
theorem t126805_ok : checkTreeNode 11 72 11 [1,3,0,10,5,8,6,0,7,2] [] [] t126805 = true := by
  dsimp only [t126805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163352_ok,t163353_ok,t163354_ok]
  decide +kernel
def t126804 : CertTree := (.conflictDup 0 3 5 7)
theorem t126804_ok : checkTreeNode 11 72 11 [1,3,10,0,5,8,6,0,7,2] [] [] t126804 = true := by
  decide +kernel
def t126803 : CertTree := (.branch false t163348 [(2,t163349),(3,t163350),(7,t163351)])
theorem t126803_ok : checkTreeNode 11 72 11 [1,3,0,0,5,8,6,0,7,2] [10] [] t126803 = true := by
  dsimp only [t126803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163348_ok,t163349_ok,t163350_ok,t163351_ok]
  decide +kernel
def t126802 : CertTree := (.branch false t163345 [(2,t163346),(5,t163347)])
theorem t126802_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,6,10,7,2] [] [] t126802 = true := by
  dsimp only [t126802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163345_ok,t163346_ok,t163347_ok]
  decide +kernel
def t126801 : CertTree := (.branch false t163342 [(2,t163343),(7,t163344)])
theorem t126801_ok : checkTreeNode 11 72 11 [1,3,0,8,5,10,6,0,7,2] [] [] t126801 = true := by
  dsimp only [t126801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163342_ok,t163343_ok,t163344_ok]
  decide +kernel
def t126800 : CertTree := (.conflictDup 1 3 3 5)
theorem t126800_ok : checkTreeNode 11 72 11 [1,3,10,8,5,0,6,0,7,2] [] [] t126800 = true := by
  decide +kernel
def t126799 : CertTree := (.branch false t163338 [(2,t163339),(5,t163340),(7,t163341)])
theorem t126799_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,6,0,7,2] [10] [] t126799 = true := by
  dsimp only [t126799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163338_ok,t163339_ok,t163340_ok,t163341_ok]
  decide +kernel
def t126798 : CertTree := (.advance 1 3 t163337)
theorem t126798_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,6,10,7,2] [] [] t126798 = true := by
  dsimp only [t126798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163337_ok]
  decide +kernel
def t126797 : CertTree := (.advance 1 3 t163336)
theorem t126797_ok : checkTreeNode 11 72 11 [1,3,8,0,5,10,6,0,7,2] [] [] t126797 = true := by
  dsimp only [t126797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163336_ok]
  decide +kernel
def t126796 : CertTree := (.advance 1 3 t163335)
theorem t126796_ok : checkTreeNode 11 72 11 [1,3,8,10,5,0,6,0,7,2] [] [] t126796 = true := by
  dsimp only [t126796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163335_ok]
  decide +kernel
def t126795 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126795_ok : checkTreeNode 11 72 11 [1,3,8,0,5,0,6,0,7,2] [10] [] t126795 = true := by
  decide +kernel
def t126794 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t126794_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,6,10,7,2] [8] [] t126794 = true := by
  decide +kernel
def t126793 : CertTree := (.branch false t163331 [(2,t163332),(3,t163333),(7,t163334)])
theorem t126793_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,6,0,7,2] [8] [] t126793 = true := by
  dsimp only [t126793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163331_ok,t163332_ok,t163333_ok,t163334_ok]
  decide +kernel
def t126792 : CertTree := (.branch false t163327 [(2,t163328),(5,t163329),(7,t163330)])
theorem t126792_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,6,0,7,2] [8] [] t126792 = true := by
  dsimp only [t126792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163327_ok,t163328_ok,t163329_ok,t163330_ok]
  decide +kernel
def t126791 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126791_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,6,0,7,2] [8] [] t126791 = true := by
  decide +kernel
def t126790 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126790_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,6,0,7,2] [10,8] [] t126790 = true := by
  decide +kernel
def t126789 : CertTree := (.branch false t163324 [(2,t163325),(5,t163326)])
theorem t126789_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,7,8,2] [] [] t126789 = true := by
  dsimp only [t126789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163324_ok,t163325_ok,t163326_ok]
  decide +kernel
def t126788 : CertTree := (.conflictDup 0 3 8 10)
theorem t126788_ok : checkTreeNode 11 72 11 [1,3,8,0,5,9,6,7,10,2] [] [] t126788 = true := by
  decide +kernel
def t126787 : CertTree := (.conflictDup 0 4 5 8)
theorem t126787_ok : checkTreeNode 11 72 11 [1,3,8,10,5,9,6,7,0,2] [] [] t126787 = true := by
  decide +kernel
def t126786 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t126786_ok : checkTreeNode 11 72 11 [1,3,8,0,5,9,6,7,0,2] [10] [] t126786 = true := by
  decide +kernel
def t126785 : CertTree := (.conflictDup 0 3 8 10)
theorem t126785_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,6,7,10,2] [] [] t126785 = true := by
  decide +kernel
def t126784 : CertTree := (.conflictDup 0 4 4 7)
theorem t126784_ok : checkTreeNode 11 72 11 [1,3,8,9,5,10,6,7,0,2] [] [] t126784 = true := by
  decide +kernel
def t126783 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t126783_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,6,7,0,2] [10] [] t126783 = true := by
  decide +kernel
def t126782 : CertTree := (.branch false t163321 [(2,t163322),(5,t163323)])
theorem t126782_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,7,10,2] [8] [] t126782 = true := by
  dsimp only [t126782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163321_ok,t163322_ok,t163323_ok]
  decide +kernel
def t126781 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126781_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,6,7,0,2] [8] [] t126781 = true := by
  decide +kernel
def t126780 : CertTree := (.conflictDup 1 3 6 8)
theorem t126780_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,6,7,0,2] [8] [] t126780 = true := by
  decide +kernel
def t126779 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t126779_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,7,0,2] [10,8] [] t126779 = true := by
  decide +kernel
def t126778 : CertTree := (.branch false t163318 [(2,t163319),(3,t163320)])
theorem t126778_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,6,9,8,2] [] [] t126778 = true := by
  dsimp only [t126778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163318_ok,t163319_ok,t163320_ok]
  decide +kernel
def t126777 : CertTree := (.branch false t163315 [(2,t163316),(7,t163317)])
theorem t126777_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,6,0,8,2] [] [] t126777 = true := by
  dsimp only [t126777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163315_ok,t163316_ok,t163317_ok]
  decide +kernel
def t126776 : CertTree := (.advance 8 10 t163314)
theorem t126776_ok : checkTreeNode 11 72 11 [1,3,0,10,5,7,6,8,9,2] [] [] t126776 = true := by
  dsimp only [t126776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163314_ok]
  decide +kernel
def t126775 : CertTree := (.conflictDup 0 3 6 8)
theorem t126775_ok : checkTreeNode 11 72 11 [1,3,10,0,5,7,6,8,9,2] [] [] t126775 = true := by
  decide +kernel
def t126774 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t126774_ok : checkTreeNode 11 72 11 [1,3,0,0,5,7,6,8,9,2] [10] [] t126774 = true := by
  decide +kernel
def t126773 : CertTree := (.branch false t163311 [(2,t163312),(5,t163313)])
theorem t126773_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,6,9,8,2] [] [] t126773 = true := by
  dsimp only [t126773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163311_ok,t163312_ok,t163313_ok]
  decide +kernel
def t126772 : CertTree := (.branch false t163308 [(2,t163309),(7,t163310)])
theorem t126772_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,6,0,8,2] [] [] t126772 = true := by
  dsimp only [t126772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163308_ok,t163309_ok,t163310_ok]
  decide +kernel
def t126771 : CertTree := (.advance 8 10 t163307)
theorem t126771_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,6,8,9,2] [] [] t126771 = true := by
  dsimp only [t126771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163307_ok]
  decide +kernel
def t126770 : CertTree := (.conflictDup 2 4 7 9)
theorem t126770_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,6,8,9,2] [] [] t126770 = true := by
  decide +kernel
def t126769 : CertTree := (.advance 8 10 t163306)
theorem t126769_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,6,8,9,2] [10] [] t126769 = true := by
  dsimp only [t126769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163306_ok]
  decide +kernel
def t126768 : CertTree := (.conflictDup 4 7 7 9)
theorem t126768_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,10,9,2] [] [] t126768 = true := by
  decide +kernel
def t126767 : CertTree := (.conflictDup 0 3 5 7)
theorem t126767_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,6,0,9,2] [] [] t126767 = true := by
  decide +kernel
def t126766 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t126766_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,0,9,2] [10] [] t126766 = true := by
  decide +kernel
def t126765 : CertTree := (.conflictDup 3 5 8 10)
theorem t126765_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,9,10,2] [] [] t126765 = true := by
  decide +kernel
def t126764 : CertTree := (.conflictDup 0 3 5 7)
theorem t126764_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,6,9,0,2] [] [] t126764 = true := by
  decide +kernel
def t126763 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126763_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,6,9,0,2] [10] [] t126763 = true := by
  decide +kernel
def t126762 : CertTree := (.advance 0 3 t163305)
theorem t126762_ok : checkTreeNode 11 72 11 [1,3,7,0,5,8,6,9,0,2] [] [] t126762 = true := by
  dsimp only [t126762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163305_ok]
  decide +kernel
def t126761 : CertTree := (.branch false t163301 [(2,t163302),(5,t163303),(7,t163304)])
theorem t126761_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,6,0,8,2] [7] [] t126761 = true := by
  dsimp only [t126761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163301_ok,t163302_ok,t163303_ok,t163304_ok]
  decide +kernel
def t87624 : CertTree := (.branch false t126807 [(2,t126808),(3,t126809),(5,t126810)])
theorem t87624_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,8,7,2] [] [] t87624 = true := by
  dsimp only [t87624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126807_ok,t126808_ok,t126809_ok,t126810_ok]
  decide +kernel
def t87623 : CertTree := (.branch false t126803 [(2,t126804),(3,t126805),(7,t126806)])
theorem t87623_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,6,0,7,2] [] [] t87623 = true := by
  dsimp only [t87623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126803_ok,t126804_ok,t126805_ok,t126806_ok]
  decide +kernel
def t87622 : CertTree := (.branch false t126799 [(2,t126800),(5,t126801),(7,t126802)])
theorem t87622_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,6,0,7,2] [] [] t87622 = true := by
  dsimp only [t87622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126799_ok,t126800_ok,t126801_ok,t126802_ok]
  decide +kernel
def t87621 : CertTree := (.branch false t126795 [(3,t126796),(5,t126797),(7,t126798)])
theorem t87621_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,6,0,7,2] [] [] t87621 = true := by
  dsimp only [t87621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126795_ok,t126796_ok,t126797_ok,t126798_ok]
  decide +kernel
def t87620 : CertTree := (.branch false t126790 [(2,t126791),(3,t126792),(5,t126793),(7,t126794)])
theorem t87620_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,0,7,2] [8] [] t87620 = true := by
  dsimp only [t87620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126790_ok,t126791_ok,t126792_ok,t126793_ok,t126794_ok]
  decide +kernel
def t87619 : CertTree := (.conflictDup 5 7 7 9)
theorem t87619_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,6,7,8,2] [] [] t87619 = true := by
  decide +kernel
def t87618 : CertTree := (.advance 8 10 t126789)
theorem t87618_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,6,7,8,2] [] [] t87618 = true := by
  dsimp only [t87618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126789_ok]
  decide +kernel
def t87617 : CertTree := (.conflictDup 0 3 6 8)
theorem t87617_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,6,7,8,2] [] [] t87617 = true := by
  decide +kernel
def t87616 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87616_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,7,8,2] [9] [] t87616 = true := by
  decide +kernel
def t87615 : CertTree := (.conflictDup 1 3 8 10)
theorem t87615_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,6,7,9,2] [] [] t87615 = true := by
  decide +kernel
def t87614 : CertTree := (.branch false t126786 [(3,t126787),(8,t126788)])
theorem t87614_ok : checkTreeNode 11 72 10 [1,3,8,0,5,9,6,7,0,2] [] [] t87614 = true := by
  dsimp only [t87614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126786_ok,t126787_ok,t126788_ok]
  decide +kernel
def t87613 : CertTree := (.branch false t126783 [(5,t126784),(8,t126785)])
theorem t87613_ok : checkTreeNode 11 72 10 [1,3,8,9,5,0,6,7,0,2] [] [] t87613 = true := by
  dsimp only [t87613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126783_ok,t126784_ok,t126785_ok]
  decide +kernel
def t87612 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731468a41842082102),(1,p 0x52523463142108)] [])
theorem t87612_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,6,7,0,2] [9] [] t87612 = true := by
  decide +kernel
def t87611 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87611_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,7,9,2] [8] [] t87611 = true := by
  decide +kernel
def t87610 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87610_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,6,7,0,2] [8] [] t87610 = true := by
  decide +kernel
def t87609 : CertTree := (.branch false t126779 [(2,t126780),(5,t126781),(8,t126782)])
theorem t87609_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,6,7,0,2] [8] [] t87609 = true := by
  dsimp only [t87609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126779_ok,t126780_ok,t126781_ok,t126782_ok]
  decide +kernel
def t87608 : CertTree := (.conflictDup 0 3 6 8)
theorem t87608_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,6,7,0,2] [8] [] t87608 = true := by
  decide +kernel
def t87607 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t87607_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,7,0,2] [9,8] [] t87607 = true := by
  decide +kernel
def t87606 : CertTree := (.advance 8 10 t126778)
theorem t87606_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,9,8,2] [] [] t87606 = true := by
  dsimp only [t87606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126778_ok]
  decide +kernel
def t87605 : CertTree := (.advance 8 10 t126777)
theorem t87605_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,6,0,8,2] [] [] t87605 = true := by
  dsimp only [t87605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126777_ok]
  decide +kernel
def t87604 : CertTree := (.conflictDup 0 3 5 7)
theorem t87604_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,6,0,8,2] [] [] t87604 = true := by
  decide +kernel
def t87603 : CertTree := (.dual 10000 [(1111,p 0xa90838b1c318818c2),(2222,p 0x10840b1c318818c2),(3334,p 0x84202108)] [])
theorem t87603_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,0,8,2] [9] [] t87603 = true := by
  decide +kernel
def t87602 : CertTree := (.branch false t126774 [(2,t126775),(3,t126776)])
theorem t87602_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,8,9,2] [] [] t87602 = true := by
  dsimp only [t87602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126774_ok,t126775_ok,t126776_ok]
  decide +kernel
def t87601 : CertTree := (.conflictDup 3 5 6 8)
theorem t87601_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,6,8,0,2] [] [] t87601 = true := by
  decide +kernel
def t87600 : CertTree := (.conflictDup 0 3 5 7)
theorem t87600_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,6,8,0,2] [] [] t87600 = true := by
  decide +kernel
def t87599 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87599_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,6,8,0,2] [9] [] t87599 = true := by
  decide +kernel
def t87598 : CertTree := (.advance 8 10 t126773)
theorem t87598_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,9,8,2] [] [] t87598 = true := by
  dsimp only [t87598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126773_ok]
  decide +kernel
def t87597 : CertTree := (.advance 8 10 t126772)
theorem t87597_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,6,0,8,2] [] [] t87597 = true := by
  dsimp only [t87597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126772_ok]
  decide +kernel
def t87596 : CertTree := (.conflictDup 1 3 3 5)
theorem t87596_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,6,0,8,2] [] [] t87596 = true := by
  decide +kernel
def t87595 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t87595_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,0,8,2] [9] [] t87595 = true := by
  decide +kernel
def t87594 : CertTree := (.branch false t126769 [(2,t126770),(5,t126771)])
theorem t87594_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,8,9,2] [] [] t87594 = true := by
  dsimp only [t87594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126769_ok,t126770_ok,t126771_ok]
  decide +kernel
def t87593 : CertTree := (.conflictDup 4 6 6 8)
theorem t87593_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,6,8,0,2] [] [] t87593 = true := by
  decide +kernel
def t87592 : CertTree := (.conflictDup 1 3 3 5)
theorem t87592_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,6,8,0,2] [] [] t87592 = true := by
  decide +kernel
def t87591 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87591_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,6,8,0,2] [9] [] t87591 = true := by
  decide +kernel
def t87590 : CertTree := (.branch false t126766 [(2,t126767),(7,t126768)])
theorem t87590_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,0,9,2] [] [] t87590 = true := by
  dsimp only [t87590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126766_ok,t126767_ok,t126768_ok]
  decide +kernel
def t87589 : CertTree := (.branch false t126763 [(2,t126764),(8,t126765)])
theorem t87589_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,9,0,2] [] [] t87589 = true := by
  dsimp only [t87589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126763_ok,t126764_ok,t126765_ok]
  decide +kernel
def t87588 : CertTree := (.conflictDup 1 4 4 7)
theorem t87588_ok : checkTreeNode 11 72 10 [1,3,9,7,5,8,6,0,0,2] [] [] t87588 = true := by
  decide +kernel
def t87587 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87587_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,6,0,0,2] [9] [] t87587 = true := by
  decide +kernel
def t87586 : CertTree := (.conflictDup 0 3 8 10)
theorem t87586_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,6,8,9,2] [] [] t87586 = true := by
  decide +kernel
def t87585 : CertTree := (.conflictDup 4 6 6 8)
theorem t87585_ok : checkTreeNode 11 72 10 [1,3,7,0,5,9,6,8,0,2] [] [] t87585 = true := by
  decide +kernel
def t87584 : CertTree := (.conflictDup 3 5 6 8)
theorem t87584_ok : checkTreeNode 11 72 10 [1,3,7,9,5,0,6,8,0,2] [] [] t87584 = true := by
  decide +kernel
def t87583 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t87583_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,6,8,0,2] [9] [] t87583 = true := by
  decide +kernel
def t87582 : CertTree := (.conflictDup 0 3 8 10)
theorem t87582_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,6,0,9,2] [] [] t87582 = true := by
  decide +kernel
def t87581 : CertTree := (.advance 1 3 t126762)
theorem t87581_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,6,9,0,2] [] [] t87581 = true := by
  dsimp only [t87581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126762_ok]
  decide +kernel
def t87580 : CertTree := (.conflictDup 3 5 5 7)
theorem t87580_ok : checkTreeNode 11 72 10 [1,3,7,9,5,8,6,0,0,2] [] [] t87580 = true := by
  decide +kernel
def t87579 : CertTree := (.dual 9997 [(370,p 0x555290714830a41488e41872083902),(2593,p 0x1544841c2108),(1111,p 0x94a42108)] [])
theorem t87579_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,6,0,0,2] [9] [] t87579 = true := by
  decide +kernel
def t87578 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87578_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,9,8,2] [7] [] t87578 = true := by
  decide +kernel
def t87577 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t87577_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,6,0,8,2] [7] [] t87577 = true := by
  decide +kernel
def t87576 : CertTree := (.advance 8 10 t126761)
theorem t87576_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,6,0,8,2] [7] [] t87576 = true := by
  dsimp only [t87576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126761_ok]
  decide +kernel
def t87575 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t87575_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,6,0,8,2] [7] [] t87575 = true := by
  decide +kernel
def t87574 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87574_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,0,8,2] [9,7] [] t87574 = true := by
  decide +kernel
def t87573 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87573_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,8,9,2] [7] [] t87573 = true := by
  decide +kernel
def t87572 : CertTree := (.conflictDup 4 6 6 8)
theorem t87572_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,6,8,0,2] [7] [] t87572 = true := by
  decide +kernel
def t87571 : CertTree := (.conflictDup 3 5 6 8)
theorem t87571_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,6,8,0,2] [7] [] t87571 = true := by
  decide +kernel
def t87570 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t87570_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,6,8,0,2] [7] [] t87570 = true := by
  decide +kernel
def t87569 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t87569_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,6,8,0,2] [9,7] [] t87569 = true := by
  decide +kernel
def t52589 : CertTree := (.advance 8 10 t87624)
theorem t52589_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,8,7,2] [] [] t52589 = true := by
  dsimp only [t52589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87624_ok]
  decide +kernel
def t52588 : CertTree := (.advance 8 10 t87623)
theorem t52588_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,6,0,7,2] [] [] t52588 = true := by
  dsimp only [t52588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87623_ok]
  decide +kernel
def t52587 : CertTree := (.advance 8 10 t87622)
theorem t52587_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,6,0,7,2] [] [] t52587 = true := by
  dsimp only [t52587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87622_ok]
  decide +kernel
def t52586 : CertTree := (.advance 8 10 t87621)
theorem t52586_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,6,0,7,2] [] [] t52586 = true := by
  dsimp only [t52586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87621_ok]
  decide +kernel
def t52585 : CertTree := (.advance 8 10 t87620)
theorem t52585_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,0,7,2] [8] [] t52585 = true := by
  dsimp only [t52585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87620_ok]
  decide +kernel
def t52584 : CertTree := (.branch false t87616 [(2,t87617),(3,t87618),(5,t87619)])
theorem t52584_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,7,8,2] [] [] t52584 = true := by
  dsimp only [t52584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87616_ok,t87617_ok,t87618_ok,t87619_ok]
  decide +kernel
def t52583 : CertTree := (.conflictDup 4 6 6 8)
theorem t52583_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,6,7,0,2] [] [] t52583 = true := by
  decide +kernel
def t52582 : CertTree := (.conflictDup 3 5 6 8)
theorem t52582_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,6,7,0,2] [] [] t52582 = true := by
  decide +kernel
def t52581 : CertTree := (.branch false t87612 [(3,t87613),(5,t87614),(8,t87615)])
theorem t52581_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,6,7,0,2] [] [] t52581 = true := by
  dsimp only [t52581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87612_ok,t87613_ok,t87614_ok,t87615_ok]
  decide +kernel
def t52580 : CertTree := (.branch false t87607 [(2,t87608),(3,t87609),(5,t87610),(8,t87611)])
theorem t52580_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,7,0,2] [8] [] t52580 = true := by
  dsimp only [t52580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87607_ok,t87608_ok,t87609_ok,t87610_ok,t87611_ok]
  decide +kernel
def t52579 : CertTree := (.branch false t87603 [(2,t87604),(3,t87605),(7,t87606)])
theorem t52579_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,0,8,2] [] [] t52579 = true := by
  dsimp only [t52579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87603_ok,t87604_ok,t87605_ok,t87606_ok]
  decide +kernel
def t52578 : CertTree := (.branch false t87599 [(2,t87600),(3,t87601),(8,t87602)])
theorem t52578_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,8,0,2] [] [] t52578 = true := by
  dsimp only [t52578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87599_ok,t87600_ok,t87601_ok,t87602_ok]
  decide +kernel
def t52577 : CertTree := (.conflictDup 3 5 5 7)
theorem t52577_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,6,0,0,2] [] [] t52577 = true := by
  decide +kernel
def t52576 : CertTree := (.conflictDup 0 3 4 6)
theorem t52576_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,6,0,0,2] [] [] t52576 = true := by
  decide +kernel
def t52575 : CertTree := (.dual 10001 [(435,p 0xaaa520e210610828f2c518828c2),(435,p 0x2aa90838d1c318818c2),(1304,p 0x2a990838b1c318818c2),(869,p 0x1521081618c6)] [])
theorem t52575_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,6,0,0,2] [8] [] t52575 = true := by
  decide +kernel
def t52574 : CertTree := (.branch false t87595 [(2,t87596),(5,t87597),(7,t87598)])
theorem t52574_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,0,8,2] [] [] t52574 = true := by
  dsimp only [t52574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87595_ok,t87596_ok,t87597_ok,t87598_ok]
  decide +kernel
def t52573 : CertTree := (.branch false t87591 [(2,t87592),(5,t87593),(8,t87594)])
theorem t52573_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,8,0,2] [] [] t52573 = true := by
  dsimp only [t52573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87591_ok,t87592_ok,t87593_ok,t87594_ok]
  decide +kernel
def t52572 : CertTree := (.branch false t87587 [(2,t87588),(7,t87589),(8,t87590)])
theorem t52572_ok : checkTreeNode 11 72 9 [1,3,0,7,5,8,6,0,0,2] [] [] t52572 = true := by
  dsimp only [t52572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87587_ok,t87588_ok,t87589_ok,t87590_ok]
  decide +kernel
def t52571 : CertTree := (.conflictDup 0 3 3 5)
theorem t52571_ok : checkTreeNode 11 72 9 [1,3,8,7,5,0,6,0,0,2] [] [] t52571 = true := by
  decide +kernel
def t52570 : CertTree := (.dual 10000 [(370,p 0xaaa520e4c831439882c518828c2),(741,p 0xaaa520e44731439882c518828c2),(1482,p 0x548420318c)] [])
theorem t52570_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,6,0,0,2] [8] [] t52570 = true := by
  decide +kernel
def t52569 : CertTree := (.conflictDup 1 3 8 10)
theorem t52569_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,0,8,2] [] [] t52569 = true := by
  decide +kernel
def t52568 : CertTree := (.branch false t87583 [(3,t87584),(5,t87585),(8,t87586)])
theorem t52568_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,8,0,2] [] [] t52568 = true := by
  dsimp only [t52568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87583_ok,t87584_ok,t87585_ok,t87586_ok]
  decide +kernel
def t52567 : CertTree := (.branch false t87579 [(3,t87580),(7,t87581),(8,t87582)])
theorem t52567_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,6,0,0,2] [] [] t52567 = true := by
  dsimp only [t52567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87579_ok,t87580_ok,t87581_ok,t87582_ok]
  decide +kernel
def t52566 : CertTree := (.dual 8 [(1,p 0xaaa420e3c73143188),(1,p 0x55521071e318a)] [])
theorem t52566_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,6,0,0,2] [] [] t52566 = true := by
  decide +kernel
def t52565 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t52565_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,6,0,0,2] [8] [] t52565 = true := by
  decide +kernel
def t52564 : CertTree := (.branch false t87574 [(2,t87575),(3,t87576),(5,t87577),(7,t87578)])
theorem t52564_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,0,8,2] [7] [] t52564 = true := by
  dsimp only [t52564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87574_ok,t87575_ok,t87576_ok,t87577_ok,t87578_ok]
  decide +kernel
def t52563 : CertTree := (.branch false t87569 [(2,t87570),(3,t87571),(5,t87572),(8,t87573)])
theorem t52563_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,8,0,2] [7] [] t52563 = true := by
  dsimp only [t52563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87569_ok,t87570_ok,t87571_ok,t87572_ok,t87573_ok]
  decide +kernel
def t52562 : CertTree := (.dual 10001 [(435,p 0xaaa520e210610828f2c518828c2),(435,p 0x2aa90838d1c318818c2),(1304,p 0x2a990838b1c318818c2),(869,p 0x1521081618c6)] [])
theorem t52562_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,6,0,0,2] [7] [] t52562 = true := by
  decide +kernel
def t52561 : CertTree := (.dual 10000 [(370,p 0xaaa520e4c831439882c518828c2),(741,p 0xaaa520e44731439882c518828c2),(1482,p 0x548420318c)] [])
theorem t52561_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,6,0,0,2] [7] [] t52561 = true := by
  decide +kernel
def t52560 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t52560_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,6,0,0,2] [7] [] t52560 = true := by
  decide +kernel
def t52559 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t52559_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,6,0,0,2] [8,7] [] t52559 = true := by
  decide +kernel
def t26926 : CertTree := (.branch false t52585 [(2,t52586),(3,t52587),(5,t52588),(7,t52589)])
theorem t26926_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,0,7,2] [] [] t26926 = true := by
  dsimp only [t26926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52585_ok,t52586_ok,t52587_ok,t52588_ok,t52589_ok]
  decide +kernel
def t26925 : CertTree := (.branch false t52580 [(2,t52581),(3,t52582),(5,t52583),(8,t52584)])
theorem t26925_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,7,0,2] [] [] t26925 = true := by
  dsimp only [t26925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52580_ok,t52581_ok,t52582_ok,t52583_ok,t52584_ok]
  decide +kernel
def t26924 : CertTree := (.branch false t52575 [(2,t52576),(3,t52577),(7,t52578),(8,t52579)])
theorem t26924_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,6,0,0,2] [] [] t26924 = true := by
  dsimp only [t26924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52575_ok,t52576_ok,t52577_ok,t52578_ok,t52579_ok]
  decide +kernel
def t26923 : CertTree := (.branch false t52570 [(2,t52571),(5,t52572),(7,t52573),(8,t52574)])
theorem t26923_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,6,0,0,2] [] [] t26923 = true := by
  dsimp only [t26923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52570_ok,t52571_ok,t52572_ok,t52573_ok,t52574_ok]
  decide +kernel
def t26922 : CertTree := (.branch false t52565 [(3,t52566),(5,t52567),(7,t52568),(8,t52569)])
theorem t26922_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,6,0,0,2] [] [] t26922 = true := by
  dsimp only [t26922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52565_ok,t52566_ok,t52567_ok,t52568_ok,t52569_ok]
  decide +kernel
def t26921 : CertTree := (.branch false t52559 [(2,t52560),(3,t52561),(5,t52562),(7,t52563),(8,t52564)])
theorem t26921_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,6,0,0,2] [7] [] t26921 = true := by
  dsimp only [t26921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52559_ok,t52560_ok,t52561_ok,t52562_ok,t52563_ok,t52564_ok]
  decide +kernel
def t11077 : CertTree := (.branch false t26921 [(2,t26922),(3,t26923),(5,t26924),(7,t26925),(8,t26926)])
theorem t11077_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,6,0,0,2] [] [] t11077 = true := by
  dsimp only [t11077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26921_ok,t26922_ok,t26923_ok,t26924_ok,t26925_ok,t26926_ok]
  decide +kernel
end Pure11L72
