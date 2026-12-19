import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226011 : CertTree := (.conflictDup 1 3 6 9)
theorem t226011_ok : checkTreeNode 11 72 16 [1,5,15,2,11,10,8,9,3,4] [14] [] t226011 = true := by
  decide +kernel
def t226010 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226010_ok : checkTreeNode 11 72 16 [1,5,0,2,11,10,8,9,3,4] [15,14] [] t226010 = true := by
  decide +kernel
def t226009 : CertTree := (.conflictDup 1 5 6 10)
theorem t226009_ok : checkTreeNode 11 72 16 [1,5,15,2,8,9,12,11,3,4] [13] [] t226009 = true := by
  decide +kernel
def t226008 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226008_ok : checkTreeNode 11 72 16 [1,5,0,2,8,9,12,11,3,4] [15,13] [] t226008 = true := by
  decide +kernel
def t220674 : CertTree := (.conflictDup 0 3 6 9)
theorem t220674_ok : checkTreeNode 11 72 15 [1,5,14,2,10,13,9,8,3,4] [] [] t220674 = true := by
  decide +kernel
def t220673 : CertTree := (.dual 10 [(1,p 0x2c418820c2),(3,p 0x18c6)] [])
theorem t220673_ok : checkTreeNode 11 72 15 [1,5,0,2,10,13,9,8,3,4] [14] [] t220673 = true := by
  decide +kernel
def t220672 : CertTree := (.conflictDup 2 4 7 10)
theorem t220672_ok : checkTreeNode 11 72 15 [1,5,14,2,11,10,8,9,3,4] [] [] t220672 = true := by
  decide +kernel
def t220671 : CertTree := (.branch false t226010 [(2,t226011)])
theorem t220671_ok : checkTreeNode 11 72 15 [1,5,0,2,11,10,8,9,3,4] [14] [] t220671 = true := by
  dsimp only [t220671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226010_ok,t226011_ok]
  decide +kernel
def t220670 : CertTree := (.conflictDup 0 3 7 10)
theorem t220670_ok : checkTreeNode 11 72 15 [1,5,14,2,9,8,10,13,3,4] [12] [] t220670 = true := by
  decide +kernel
def t220669 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220669_ok : checkTreeNode 11 72 15 [1,5,0,2,9,8,10,13,3,4] [14,12] [] t220669 = true := by
  decide +kernel
def t220668 : CertTree := (.conflictDup 2 4 7 10)
theorem t220668_ok : checkTreeNode 11 72 15 [1,5,14,2,8,11,13,9,3,4] [] [] t220668 = true := by
  decide +kernel
def t220667 : CertTree := (.dual 10 [(1,p 0x2c418820c2),(3,p 0x18c6)] [])
theorem t220667_ok : checkTreeNode 11 72 15 [1,5,0,2,8,11,13,9,3,4] [14] [] t220667 = true := by
  decide +kernel
def t220666 : CertTree := (.branch false t226008 [(2,t226009)])
theorem t220666_ok : checkTreeNode 11 72 15 [1,5,0,2,8,9,12,11,3,4] [13] [] t220666 = true := by
  dsimp only [t220666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226008_ok,t226009_ok]
  decide +kernel
def t220614 : CertTree := (.conflictDup 5 7 7 10)
theorem t220614_ok : checkTreeNode 11 72 15 [1,6,0,2,10,14,3,8,5,4] [] [] t220614 = true := by
  decide +kernel
def t220613 : CertTree := (.conflictDup 1 3 6 10)
theorem t220613_ok : checkTreeNode 11 72 15 [1,6,14,2,10,0,3,8,5,4] [] [] t220613 = true := by
  decide +kernel
def t220612 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t220612_ok : checkTreeNode 11 72 15 [1,6,0,2,10,0,3,8,5,4] [14] [] t220612 = true := by
  decide +kernel
def t220611 : CertTree := (.conflictDup 3 6 7 10)
theorem t220611_ok : checkTreeNode 11 72 15 [1,6,10,2,13,8,3,14,5,4] [] [] t220611 = true := by
  decide +kernel
def t220610 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t220610_ok : checkTreeNode 11 72 15 [1,6,10,2,13,8,3,0,5,4] [14] [] t220610 = true := by
  decide +kernel
def t208530 : CertTree := (.branch false t220673 [(2,t220674)])
theorem t208530_ok : checkTreeNode 11 72 14 [1,5,0,2,10,13,9,8,3,4] [] [] t208530 = true := by
  dsimp only [t208530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220673_ok,t220674_ok]
  decide +kernel
def t208529 : CertTree := (.conflictDup 2 4 7 10)
theorem t208529_ok : checkTreeNode 11 72 14 [1,5,13,2,10,0,9,8,3,4] [] [] t208529 = true := by
  decide +kernel
def t208528 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t208528_ok : checkTreeNode 11 72 14 [1,5,0,2,10,0,9,8,3,4] [13] [] t208528 = true := by
  decide +kernel
def t208527 : CertTree := (.conflictDup 3 6 6 8)
theorem t208527_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,13,8,3,4] [] [] t208527 = true := by
  decide +kernel
def t208526 : CertTree := (.conflictDup 2 4 7 10)
theorem t208526_ok : checkTreeNode 11 72 14 [1,5,13,2,10,9,0,8,3,4] [] [] t208526 = true := by
  decide +kernel
def t208525 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t208525_ok : checkTreeNode 11 72 14 [1,5,0,2,10,9,0,8,3,4] [13] [] t208525 = true := by
  decide +kernel
def t208524 : CertTree := (.branch false t220671 [(2,t220672)])
theorem t208524_ok : checkTreeNode 11 72 14 [1,5,0,2,11,10,8,9,3,4] [] [] t208524 = true := by
  dsimp only [t208524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220671_ok,t220672_ok]
  decide +kernel
def t208523 : CertTree := (.conflictDup 3 6 6 8)
theorem t208523_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,8,13,3,4] [12] [] t208523 = true := by
  decide +kernel
def t208522 : CertTree := (.conflictDup 1 3 5 7)
theorem t208522_ok : checkTreeNode 11 72 14 [1,5,13,2,9,10,8,0,3,4] [12] [] t208522 = true := by
  decide +kernel
def t208521 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208521_ok : checkTreeNode 11 72 14 [1,5,0,2,9,10,8,0,3,4] [13,12] [] t208521 = true := by
  decide +kernel
def t208520 : CertTree := (.conflictDup 0 3 7 9)
theorem t208520_ok : checkTreeNode 11 72 14 [1,5,10,2,9,0,8,13,3,4] [] [] t208520 = true := by
  decide +kernel
def t208519 : CertTree := (.conflictDup 2 5 5 7)
theorem t208519_ok : checkTreeNode 11 72 14 [1,5,10,2,9,13,8,0,3,4] [] [] t208519 = true := by
  decide +kernel
def t208518 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t208518_ok : checkTreeNode 11 72 14 [1,5,10,2,9,0,8,0,3,4] [13] [] t208518 = true := by
  decide +kernel
def t208517 : CertTree := (.conflictDup 3 6 7 10)
theorem t208517_ok : checkTreeNode 11 72 14 [1,5,0,2,10,8,9,13,3,4] [11] [] t208517 = true := by
  decide +kernel
def t208516 : CertTree := (.conflictDup 1 3 4 6)
theorem t208516_ok : checkTreeNode 11 72 14 [1,5,13,2,10,8,9,0,3,4] [11] [] t208516 = true := by
  decide +kernel
def t208515 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208515_ok : checkTreeNode 11 72 14 [1,5,0,2,10,8,9,0,3,4] [13,11] [] t208515 = true := by
  decide +kernel
def t208514 : CertTree := (.branch false t220669 [(2,t220670)])
theorem t208514_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,10,13,3,4] [12] [] t208514 = true := by
  dsimp only [t208514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220669_ok,t220670_ok]
  decide +kernel
def t208513 : CertTree := (.conflictDup 1 3 5 7)
theorem t208513_ok : checkTreeNode 11 72 14 [1,5,13,2,9,8,10,0,3,4] [12] [] t208513 = true := by
  decide +kernel
def t208512 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208512_ok : checkTreeNode 11 72 14 [1,5,0,2,9,8,10,0,3,4] [13,12] [] t208512 = true := by
  decide +kernel
def t208511 : CertTree := (.conflictDup 3 6 6 9)
theorem t208511_ok : checkTreeNode 11 72 14 [1,5,0,2,8,13,11,9,3,4] [] [] t208511 = true := by
  decide +kernel
def t208510 : CertTree := (.conflictDup 2 5 6 9)
theorem t208510_ok : checkTreeNode 11 72 14 [1,5,13,2,8,0,11,9,3,4] [] [] t208510 = true := by
  decide +kernel
def t208509 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208509_ok : checkTreeNode 11 72 14 [1,5,0,2,8,0,11,9,3,4] [13] [] t208509 = true := by
  decide +kernel
def t208508 : CertTree := (.branch false t220667 [(2,t220668)])
theorem t208508_ok : checkTreeNode 11 72 14 [1,5,0,2,8,11,13,9,3,4] [] [] t208508 = true := by
  dsimp only [t208508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220667_ok,t220668_ok]
  decide +kernel
def t208507 : CertTree := (.conflictDup 0 3 4 6)
theorem t208507_ok : checkTreeNode 11 72 14 [1,5,13,2,8,11,0,9,3,4] [] [] t208507 = true := by
  decide +kernel
def t208506 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t208506_ok : checkTreeNode 11 72 14 [1,5,0,2,8,11,0,9,3,4] [13] [] t208506 = true := by
  decide +kernel
def t208505 : CertTree := (.conflictDup 1 3 7 10)
theorem t208505_ok : checkTreeNode 11 72 14 [1,5,13,2,8,9,12,11,3,4] [] [] t208505 = true := by
  decide +kernel
def t208504 : CertTree := (.advance 7 9 t220666)
theorem t208504_ok : checkTreeNode 11 72 14 [1,5,0,2,8,9,12,11,3,4] [13] [] t208504 = true := by
  dsimp only [t208504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220666_ok]
  decide +kernel
def t208408 : CertTree := (.conflictDup 0 3 7 9)
theorem t208408_ok : checkTreeNode 11 72 14 [1,11,6,2,0,7,3,13,5,4] [] [] t208408 = true := by
  decide +kernel
def t208407 : CertTree := (.conflictDup 0 4 4 6)
theorem t208407_ok : checkTreeNode 11 72 14 [1,11,6,2,13,7,3,0,5,4] [] [] t208407 = true := by
  decide +kernel
def t208406 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208406_ok : checkTreeNode 11 72 14 [1,11,6,2,0,7,3,0,5,4] [13] [] t208406 = true := by
  decide +kernel
def t208405 : CertTree := (.branch false t220612 [(2,t220613),(5,t220614)])
theorem t208405_ok : checkTreeNode 11 72 14 [1,6,0,2,10,0,3,8,5,4] [] [] t208405 = true := by
  dsimp only [t208405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220612_ok,t220613_ok,t220614_ok]
  decide +kernel
def t208404 : CertTree := (.conflictDup 4 6 7 9)
theorem t208404_ok : checkTreeNode 11 72 14 [1,6,0,2,10,8,3,13,5,4] [] [] t208404 = true := by
  decide +kernel
def t208403 : CertTree := (.conflictDup 1 4 4 7)
theorem t208403_ok : checkTreeNode 11 72 14 [1,6,13,2,10,8,3,0,5,4] [] [] t208403 = true := by
  decide +kernel
def t208402 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t208402_ok : checkTreeNode 11 72 14 [1,6,0,2,10,8,3,0,5,4] [13] [] t208402 = true := by
  decide +kernel
def t208401 : CertTree := (.conflictDup 1 4 7 9)
theorem t208401_ok : checkTreeNode 11 72 14 [1,6,10,2,0,8,3,13,5,4] [] [] t208401 = true := by
  decide +kernel
def t208400 : CertTree := (.branch false t220610 [(7,t220611)])
theorem t208400_ok : checkTreeNode 11 72 14 [1,6,10,2,13,8,3,0,5,4] [] [] t208400 = true := by
  dsimp only [t208400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220610_ok,t220611_ok]
  decide +kernel
def t208399 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208399_ok : checkTreeNode 11 72 14 [1,6,10,2,0,8,3,0,5,4] [13] [] t208399 = true := by
  decide +kernel
def t208398 : CertTree := (.conflictDup 0 3 7 9)
theorem t208398_ok : checkTreeNode 11 72 14 [1,11,7,2,0,5,3,13,6,4] [] [] t208398 = true := by
  decide +kernel
def t208397 : CertTree := (.conflictDup 0 4 4 7)
theorem t208397_ok : checkTreeNode 11 72 14 [1,11,7,2,13,5,3,0,6,4] [] [] t208397 = true := by
  decide +kernel
def t208396 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208396_ok : checkTreeNode 11 72 14 [1,11,7,2,0,5,3,0,6,4] [13] [] t208396 = true := by
  decide +kernel
def t185522 : CertTree := (.conflictDup 3 6 6 10)
theorem t185522_ok : checkTreeNode 11 72 13 [1,5,0,2,12,10,9,8,3,4] [] [] t185522 = true := by
  decide +kernel
def t185521 : CertTree := (.conflictDup 0 4 6 9)
theorem t185521_ok : checkTreeNode 11 72 13 [1,5,12,2,0,10,9,8,3,4] [] [] t185521 = true := by
  decide +kernel
def t185520 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t185520_ok : checkTreeNode 11 72 13 [1,5,0,2,0,10,9,8,3,4] [12] [] t185520 = true := by
  decide +kernel
def t185519 : CertTree := (.branch false t208528 [(2,t208529),(5,t208530)])
theorem t185519_ok : checkTreeNode 11 72 13 [1,5,0,2,10,0,9,8,3,4] [] [] t185519 = true := by
  dsimp only [t185519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208528_ok,t208529_ok,t208530_ok]
  decide +kernel
def t185518 : CertTree := (.conflictDup 4 6 6 9)
theorem t185518_ok : checkTreeNode 11 72 13 [1,5,0,2,12,9,10,8,3,4] [] [] t185518 = true := by
  decide +kernel
def t185517 : CertTree := (.conflictDup 0 3 6 8)
theorem t185517_ok : checkTreeNode 11 72 13 [1,5,12,2,0,9,10,8,3,4] [] [] t185517 = true := by
  decide +kernel
def t185516 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t185516_ok : checkTreeNode 11 72 13 [1,5,0,2,0,9,10,8,3,4] [12] [] t185516 = true := by
  decide +kernel
def t185515 : CertTree := (.branch false t208525 [(2,t208526),(6,t208527)])
theorem t185515_ok : checkTreeNode 11 72 13 [1,5,0,2,10,9,0,8,3,4] [] [] t185515 = true := by
  dsimp only [t185515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208525_ok,t208526_ok,t208527_ok]
  decide +kernel
def t185514 : CertTree := (.advance 3 5 t208524)
theorem t185514_ok : checkTreeNode 11 72 13 [1,5,0,2,11,10,8,9,3,4] [] [] t185514 = true := by
  dsimp only [t185514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208524_ok]
  decide +kernel
def t185513 : CertTree := (.conflictDup 4 6 6 9)
theorem t185513_ok : checkTreeNode 11 72 13 [1,5,0,2,9,12,8,10,3,4] [] [] t185513 = true := by
  decide +kernel
def t185512 : CertTree := (.conflictDup 1 3 7 10)
theorem t185512_ok : checkTreeNode 11 72 13 [1,5,12,2,9,0,8,10,3,4] [] [] t185512 = true := by
  decide +kernel
def t185511 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t185511_ok : checkTreeNode 11 72 13 [1,5,0,2,9,0,8,10,3,4] [12] [] t185511 = true := by
  decide +kernel
def t185510 : CertTree := (.conflictDup 4 6 7 10)
theorem t185510_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,8,12,3,4] [] [] t185510 = true := by
  decide +kernel
def t185509 : CertTree := (.conflictDup 0 3 5 7)
theorem t185509_ok : checkTreeNode 11 72 13 [1,5,12,2,9,10,8,0,3,4] [] [] t185509 = true := by
  decide +kernel
def t185508 : CertTree := (.branch false t208521 [(2,t208522),(7,t208523)])
theorem t185508_ok : checkTreeNode 11 72 13 [1,5,0,2,9,10,8,0,3,4] [12] [] t185508 = true := by
  dsimp only [t185508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208521_ok,t208522_ok,t208523_ok]
  decide +kernel
def t185507 : CertTree := (.branch false t208518 [(5,t208519),(7,t208520)])
theorem t185507_ok : checkTreeNode 11 72 13 [1,5,10,2,9,0,8,0,3,4] [] [] t185507 = true := by
  dsimp only [t185507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208518_ok,t208519_ok,t208520_ok]
  decide +kernel
def t185506 : CertTree := (.branch false t208515 [(2,t208516),(7,t208517)])
theorem t185506_ok : checkTreeNode 11 72 13 [1,5,0,2,10,8,9,0,3,4] [11] [] t185506 = true := by
  dsimp only [t185506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208515_ok,t208516_ok,t208517_ok]
  decide +kernel
def t185505 : CertTree := (.conflictDup 3 6 7 10)
theorem t185505_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,10,12,3,4] [] [] t185505 = true := by
  decide +kernel
def t185504 : CertTree := (.conflictDup 0 3 5 7)
theorem t185504_ok : checkTreeNode 11 72 13 [1,5,12,2,9,8,10,0,3,4] [] [] t185504 = true := by
  decide +kernel
def t185503 : CertTree := (.branch false t208512 [(2,t208513),(7,t208514)])
theorem t185503_ok : checkTreeNode 11 72 13 [1,5,0,2,9,8,10,0,3,4] [12] [] t185503 = true := by
  dsimp only [t185503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208512_ok,t208513_ok,t208514_ok]
  decide +kernel
def t185502 : CertTree := (.branch false t208509 [(2,t208510),(5,t208511)])
theorem t185502_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,11,9,3,4] [] [] t185502 = true := by
  dsimp only [t185502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208509_ok,t208510_ok,t208511_ok]
  decide +kernel
def t185501 : CertTree := (.branch false t208506 [(2,t208507),(6,t208508)])
theorem t185501_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,0,9,3,4] [] [] t185501 = true := by
  dsimp only [t185501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208506_ok,t208507_ok,t208508_ok]
  decide +kernel
def t185500 : CertTree := (.conflictDup 4 6 6 8)
theorem t185500_ok : checkTreeNode 11 72 13 [1,5,0,2,8,12,9,11,3,4] [] [] t185500 = true := by
  decide +kernel
def t185499 : CertTree := (.conflictDup 0 3 7 10)
theorem t185499_ok : checkTreeNode 11 72 13 [1,5,12,2,8,0,9,11,3,4] [] [] t185499 = true := by
  decide +kernel
def t185498 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185498_ok : checkTreeNode 11 72 13 [1,5,0,2,8,0,9,11,3,4] [12] [] t185498 = true := by
  decide +kernel
def t185497 : CertTree := (.conflictDup 4 6 7 10)
theorem t185497_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,9,12,3,4] [] [] t185497 = true := by
  decide +kernel
def t185496 : CertTree := (.conflictDup 0 4 5 7)
theorem t185496_ok : checkTreeNode 11 72 13 [1,5,12,2,8,11,9,0,3,4] [] [] t185496 = true := by
  decide +kernel
def t185495 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t185495_ok : checkTreeNode 11 72 13 [1,5,0,2,8,11,9,0,3,4] [12] [] t185495 = true := by
  decide +kernel
def t185494 : CertTree := (.conflictDup 0 4 7 10)
theorem t185494_ok : checkTreeNode 11 72 13 [1,5,11,2,8,0,9,12,3,4] [] [] t185494 = true := by
  decide +kernel
def t185493 : CertTree := (.conflictDup 2 5 5 7)
theorem t185493_ok : checkTreeNode 11 72 13 [1,5,11,2,8,12,9,0,3,4] [] [] t185493 = true := by
  decide +kernel
def t185492 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185492_ok : checkTreeNode 11 72 13 [1,5,11,2,8,0,9,0,3,4] [12] [] t185492 = true := by
  decide +kernel
def t185491 : CertTree := (.branch false t208504 [(2,t208505)])
theorem t185491_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,12,11,3,4] [] [] t185491 = true := by
  dsimp only [t185491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208504_ok,t208505_ok]
  decide +kernel
def t185490 : CertTree := (.conflictDup 0 3 7 10)
theorem t185490_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,0,11,3,4] [] [] t185490 = true := by
  decide +kernel
def t185489 : CertTree := (.dual 6 [(1,p 0x2639cc24418820c2)] [])
theorem t185489_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,0,11,3,4] [12] [] t185489 = true := by
  decide +kernel
def t185488 : CertTree := (.conflictDup 3 6 7 10)
theorem t185488_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,11,12,3,4] [] [] t185488 = true := by
  decide +kernel
def t185487 : CertTree := (.conflictDup 0 4 5 7)
theorem t185487_ok : checkTreeNode 11 72 13 [1,5,12,2,8,9,11,0,3,4] [] [] t185487 = true := by
  decide +kernel
def t185486 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t185486_ok : checkTreeNode 11 72 13 [1,5,0,2,8,9,11,0,3,4] [12] [] t185486 = true := by
  decide +kernel
def t185296 : CertTree := (.branch false t208406 [(4,t208407),(7,t208408)])
theorem t185296_ok : checkTreeNode 11 72 13 [1,11,6,2,0,7,3,0,5,4] [] [] t185296 = true := by
  dsimp only [t185296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208406_ok,t208407_ok,t208408_ok]
  decide +kernel
def t185295 : CertTree := (.advance 7 9 t208405)
theorem t185295_ok : checkTreeNode 11 72 13 [1,6,0,2,10,0,3,8,5,4] [] [] t185295 = true := by
  dsimp only [t185295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208405_ok]
  decide +kernel
def t185294 : CertTree := (.conflictDup 3 6 6 10)
theorem t185294_ok : checkTreeNode 11 72 13 [1,6,0,2,12,8,3,10,5,4] [] [] t185294 = true := by
  decide +kernel
def t185293 : CertTree := (.conflictDup 0 3 7 10)
theorem t185293_ok : checkTreeNode 11 72 13 [1,6,12,2,0,8,3,10,5,4] [] [] t185293 = true := by
  decide +kernel
def t185292 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185292_ok : checkTreeNode 11 72 13 [1,6,0,2,0,8,3,10,5,4] [12] [] t185292 = true := by
  decide +kernel
def t185291 : CertTree := (.branch false t208402 [(2,t208403),(7,t208404)])
theorem t185291_ok : checkTreeNode 11 72 13 [1,6,0,2,10,8,3,0,5,4] [] [] t185291 = true := by
  dsimp only [t185291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208402_ok,t208403_ok,t208404_ok]
  decide +kernel
def t185290 : CertTree := (.branch false t208399 [(4,t208400),(7,t208401)])
theorem t185290_ok : checkTreeNode 11 72 13 [1,6,10,2,0,8,3,0,5,4] [] [] t185290 = true := by
  dsimp only [t185290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208399_ok,t208400_ok,t208401_ok]
  decide +kernel
def t185289 : CertTree := (.conflictDup 4 6 7 10)
theorem t185289_ok : checkTreeNode 11 72 13 [1,6,0,2,8,12,3,11,5,4] [] [] t185289 = true := by
  decide +kernel
def t185288 : CertTree := (.conflictDup 1 4 7 10)
theorem t185288_ok : checkTreeNode 11 72 13 [1,6,12,2,8,0,3,11,5,4] [] [] t185288 = true := by
  decide +kernel
def t185287 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t185287_ok : checkTreeNode 11 72 13 [1,6,0,2,8,0,3,11,5,4] [12] [] t185287 = true := by
  decide +kernel
def t185286 : CertTree := (.conflictDup 3 6 7 10)
theorem t185286_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,3,12,5,4] [] [] t185286 = true := by
  decide +kernel
def t185285 : CertTree := (.conflictDup 2 4 5 7)
theorem t185285_ok : checkTreeNode 11 72 13 [1,6,12,2,8,11,3,0,5,4] [] [] t185285 = true := by
  decide +kernel
def t185284 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185284_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,3,0,5,4] [12] [] t185284 = true := by
  decide +kernel
def t185283 : CertTree := (.conflictDup 2 5 7 10)
theorem t185283_ok : checkTreeNode 11 72 13 [1,6,11,2,8,0,3,12,5,4] [] [] t185283 = true := by
  decide +kernel
def t185282 : CertTree := (.conflictDup 0 4 4 6)
theorem t185282_ok : checkTreeNode 11 72 13 [1,6,11,2,8,12,3,0,5,4] [] [] t185282 = true := by
  decide +kernel
def t185281 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185281_ok : checkTreeNode 11 72 13 [1,6,11,2,8,0,3,0,5,4] [12] [] t185281 = true := by
  decide +kernel
def t185280 : CertTree := (.conflictDup 5 7 7 9)
theorem t185280_ok : checkTreeNode 11 72 13 [1,6,0,2,9,12,3,5,10,4] [] [] t185280 = true := by
  decide +kernel
def t185279 : CertTree := (.conflictDup 2 4 8 10)
theorem t185279_ok : checkTreeNode 11 72 13 [1,6,12,2,9,0,3,5,10,4] [] [] t185279 = true := by
  decide +kernel
def t185278 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185278_ok : checkTreeNode 11 72 13 [1,6,0,2,9,0,3,5,10,4] [12] [] t185278 = true := by
  decide +kernel
def t185277 : CertTree := (.branch false t208396 [(4,t208397),(7,t208398)])
theorem t185277_ok : checkTreeNode 11 72 13 [1,11,7,2,0,5,3,0,6,4] [] [] t185277 = true := by
  dsimp only [t185277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208396_ok,t208397_ok,t208398_ok]
  decide +kernel
def t185276 : CertTree := (.conflictDup 1 3 6 8)
theorem t185276_ok : checkTreeNode 11 72 13 [1,6,9,2,0,5,3,12,10,4] [] [] t185276 = true := by
  decide +kernel
def t185275 : CertTree := (.conflictDup 3 5 8 10)
theorem t185275_ok : checkTreeNode 11 72 13 [1,6,9,2,12,5,3,0,10,4] [] [] t185275 = true := by
  decide +kernel
def t185274 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185274_ok : checkTreeNode 11 72 13 [1,6,9,2,0,5,3,0,10,4] [12] [] t185274 = true := by
  decide +kernel
def t153761 : CertTree := (.branch false t185520 [(2,t185521),(4,t185522)])
theorem t153761_ok : checkTreeNode 11 72 12 [1,5,0,2,0,10,9,8,3,4] [] [] t153761 = true := by
  dsimp only [t153761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185520_ok,t185521_ok,t185522_ok]
  decide +kernel
def t153760 : CertTree := (.advance 3 5 t185519)
theorem t153760_ok : checkTreeNode 11 72 12 [1,5,0,2,10,0,9,8,3,4] [] [] t153760 = true := by
  dsimp only [t153760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185519_ok]
  decide +kernel
def t153759 : CertTree := (.branch false t185516 [(2,t185517),(4,t185518)])
theorem t153759_ok : checkTreeNode 11 72 12 [1,5,0,2,0,9,10,8,3,4] [] [] t153759 = true := by
  dsimp only [t153759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185516_ok,t185517_ok,t185518_ok]
  decide +kernel
def t153758 : CertTree := (.advance 3 5 t185515)
theorem t153758_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,0,8,3,4] [] [] t153758 = true := by
  dsimp only [t153758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185515_ok]
  decide +kernel
def t153757 : CertTree := (.advance 7 9 t185514)
theorem t153757_ok : checkTreeNode 11 72 12 [1,5,0,2,11,10,8,9,3,4] [] [] t153757 = true := by
  dsimp only [t153757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185514_ok]
  decide +kernel
def t153756 : CertTree := (.conflictDup 1 3 7 10)
theorem t153756_ok : checkTreeNode 11 72 12 [1,5,11,2,0,10,8,9,3,4] [] [] t153756 = true := by
  decide +kernel
def t153755 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153755_ok : checkTreeNode 11 72 12 [1,5,0,2,0,10,8,9,3,4] [11] [] t153755 = true := by
  decide +kernel
def t153754 : CertTree := (.conflictDup 4 6 6 8)
theorem t153754_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,8,11,3,4] [] [] t153754 = true := by
  decide +kernel
def t153753 : CertTree := (.conflictDup 0 3 5 7)
theorem t153753_ok : checkTreeNode 11 72 12 [1,5,11,2,10,9,8,0,3,4] [] [] t153753 = true := by
  decide +kernel
def t153752 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t153752_ok : checkTreeNode 11 72 12 [1,5,0,2,10,9,8,0,3,4] [11] [] t153752 = true := by
  decide +kernel
def t153751 : CertTree := (.branch false t185511 [(2,t185512),(5,t185513)])
theorem t153751_ok : checkTreeNode 11 72 12 [1,5,0,2,9,0,8,10,3,4] [] [] t153751 = true := by
  dsimp only [t153751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185511_ok,t185512_ok,t185513_ok]
  decide +kernel
def t153750 : CertTree := (.branch false t185508 [(2,t185509),(7,t185510)])
theorem t153750_ok : checkTreeNode 11 72 12 [1,5,0,2,9,10,8,0,3,4] [] [] t153750 = true := by
  dsimp only [t153750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185508_ok,t185509_ok,t185510_ok]
  decide +kernel
def t153749 : CertTree := (.advance 2 4 t185507)
theorem t153749_ok : checkTreeNode 11 72 12 [1,5,10,2,9,0,8,0,3,4] [] [] t153749 = true := by
  dsimp only [t153749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185507_ok]
  decide +kernel
def t153748 : CertTree := (.conflictDup 4 6 6 8)
theorem t153748_ok : checkTreeNode 11 72 12 [1,5,0,2,11,8,10,9,3,4] [] [] t153748 = true := by
  decide +kernel
def t153747 : CertTree := (.conflictDup 1 3 7 10)
theorem t153747_ok : checkTreeNode 11 72 12 [1,5,11,2,0,8,10,9,3,4] [] [] t153747 = true := by
  decide +kernel
def t153746 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153746_ok : checkTreeNode 11 72 12 [1,5,0,2,0,8,10,9,3,4] [11] [] t153746 = true := by
  decide +kernel
def t153745 : CertTree := (.conflictDup 4 6 7 10)
theorem t153745_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,9,11,3,4] [] [] t153745 = true := by
  decide +kernel
def t153744 : CertTree := (.conflictDup 0 3 5 7)
theorem t153744_ok : checkTreeNode 11 72 12 [1,5,11,2,10,8,9,0,3,4] [] [] t153744 = true := by
  decide +kernel
def t153743 : CertTree := (.advance 3 5 t185506)
theorem t153743_ok : checkTreeNode 11 72 12 [1,5,0,2,10,8,9,0,3,4] [11] [] t153743 = true := by
  dsimp only [t153743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185506_ok]
  decide +kernel
def t153742 : CertTree := (.branch false t185503 [(2,t185504),(7,t185505)])
theorem t153742_ok : checkTreeNode 11 72 12 [1,5,0,2,9,8,10,0,3,4] [] [] t153742 = true := by
  dsimp only [t153742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185503_ok,t185504_ok,t185505_ok]
  decide +kernel
def t153741 : CertTree := (.advance 7 9 t185502)
theorem t153741_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,11,9,3,4] [] [] t153741 = true := by
  dsimp only [t153741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185502_ok]
  decide +kernel
def t153740 : CertTree := (.advance 7 9 t185501)
theorem t153740_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,0,9,3,4] [] [] t153740 = true := by
  dsimp only [t153740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185501_ok]
  decide +kernel
def t153739 : CertTree := (.conflictDup 1 3 7 10)
theorem t153739_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,0,9,3,4] [] [] t153739 = true := by
  decide +kernel
def t153738 : CertTree := (.dual 4 [(1,p 0xf18c61220c4),(3,p 0x1e318c)] [])
theorem t153738_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,0,9,3,4] [11] [] t153738 = true := by
  decide +kernel
def t153737 : CertTree := (.branch false t185498 [(2,t185499),(5,t185500)])
theorem t153737_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,9,11,3,4] [] [] t153737 = true := by
  dsimp only [t153737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185498_ok,t185499_ok,t185500_ok]
  decide +kernel
def t153736 : CertTree := (.branch false t185495 [(2,t185496),(7,t185497)])
theorem t153736_ok : checkTreeNode 11 72 12 [1,5,0,2,8,11,9,0,3,4] [] [] t153736 = true := by
  dsimp only [t153736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185495_ok,t185496_ok,t185497_ok]
  decide +kernel
def t153735 : CertTree := (.branch false t185492 [(5,t185493),(7,t185494)])
theorem t153735_ok : checkTreeNode 11 72 12 [1,5,11,2,8,0,9,0,3,4] [] [] t153735 = true := by
  dsimp only [t153735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185492_ok,t185493_ok,t185494_ok]
  decide +kernel
def t153734 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t153734_ok : checkTreeNode 11 72 12 [1,5,0,2,8,0,9,0,3,4] [11] [] t153734 = true := by
  decide +kernel
def t153733 : CertTree := (.branch false t185489 [(2,t185490),(6,t185491)])
theorem t153733_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,0,11,3,4] [] [] t153733 = true := by
  dsimp only [t153733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185489_ok,t185490_ok,t185491_ok]
  decide +kernel
def t153732 : CertTree := (.branch false t185486 [(2,t185487),(7,t185488)])
theorem t153732_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,11,0,3,4] [] [] t153732 = true := by
  dsimp only [t153732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185486_ok,t185487_ok,t185488_ok]
  decide +kernel
def t153731 : CertTree := (.conflictDup 0 3 4 6)
theorem t153731_ok : checkTreeNode 11 72 12 [1,5,11,2,8,9,0,0,3,4] [] [] t153731 = true := by
  decide +kernel
def t153730 : CertTree := (.dual 7 [(1,p 0xa9e39cc2c418820c2)] [])
theorem t153730_ok : checkTreeNode 11 72 12 [1,5,0,2,8,9,0,0,3,4] [11] [] t153730 = true := by
  decide +kernel
def t153500 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t153500_ok : checkTreeNode 11 72 12 [1,0,6,2,0,7,3,11,5,4] [] [] t153500 = true := by
  decide +kernel
def t153499 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153499_ok : checkTreeNode 11 72 12 [1,0,6,2,11,7,3,0,5,4] [] [] t153499 = true := by
  decide +kernel
def t153498 : CertTree := (.advance 0 2 t185296)
theorem t153498_ok : checkTreeNode 11 72 12 [1,11,6,2,0,7,3,0,5,4] [] [] t153498 = true := by
  dsimp only [t153498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185296_ok]
  decide +kernel
def t153497 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153497_ok : checkTreeNode 11 72 12 [1,0,6,2,0,7,3,0,5,4] [11] [] t153497 = true := by
  decide +kernel
def t153496 : CertTree := (.advance 3 5 t185295)
theorem t153496_ok : checkTreeNode 11 72 12 [1,6,0,2,10,0,3,8,5,4] [] [] t153496 = true := by
  dsimp only [t153496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185295_ok]
  decide +kernel
def t153495 : CertTree := (.branch false t185292 [(2,t185293),(4,t185294)])
theorem t153495_ok : checkTreeNode 11 72 12 [1,6,0,2,0,8,3,10,5,4] [] [] t153495 = true := by
  dsimp only [t153495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185292_ok,t185293_ok,t185294_ok]
  decide +kernel
def t153494 : CertTree := (.advance 3 5 t185291)
theorem t153494_ok : checkTreeNode 11 72 12 [1,6,0,2,10,8,3,0,5,4] [] [] t153494 = true := by
  dsimp only [t153494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185291_ok]
  decide +kernel
def t153493 : CertTree := (.advance 2 4 t185290)
theorem t153493_ok : checkTreeNode 11 72 12 [1,6,10,2,0,8,3,0,5,4] [] [] t153493 = true := by
  dsimp only [t153493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185290_ok]
  decide +kernel
def t153492 : CertTree := (.branch false t185287 [(2,t185288),(5,t185289)])
theorem t153492_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,3,11,5,4] [] [] t153492 = true := by
  dsimp only [t153492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185287_ok,t185288_ok,t185289_ok]
  decide +kernel
def t153491 : CertTree := (.branch false t185284 [(2,t185285),(7,t185286)])
theorem t153491_ok : checkTreeNode 11 72 12 [1,6,0,2,8,11,3,0,5,4] [] [] t153491 = true := by
  dsimp only [t153491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185284_ok,t185285_ok,t185286_ok]
  decide +kernel
def t153490 : CertTree := (.branch false t185281 [(5,t185282),(7,t185283)])
theorem t153490_ok : checkTreeNode 11 72 12 [1,6,11,2,8,0,3,0,5,4] [] [] t153490 = true := by
  dsimp only [t153490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185281_ok,t185282_ok,t185283_ok]
  decide +kernel
def t153489 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153489_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,3,0,5,4] [11] [] t153489 = true := by
  decide +kernel
def t153488 : CertTree := (.conflictDup 5 7 7 9)
theorem t153488_ok : checkTreeNode 11 72 12 [1,6,0,2,10,11,3,5,9,4] [] [] t153488 = true := by
  decide +kernel
def t153487 : CertTree := (.conflictDup 2 4 8 10)
theorem t153487_ok : checkTreeNode 11 72 12 [1,6,11,2,10,0,3,5,9,4] [] [] t153487 = true := by
  decide +kernel
def t153486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153486_ok : checkTreeNode 11 72 12 [1,6,0,2,10,0,3,5,9,4] [11] [] t153486 = true := by
  decide +kernel
def t153485 : CertTree := (.conflictDup 3 6 6 10)
theorem t153485_ok : checkTreeNode 11 72 12 [1,6,0,2,11,9,3,5,10,4] [] [] t153485 = true := by
  decide +kernel
def t153484 : CertTree := (.conflictDup 1 4 7 10)
theorem t153484_ok : checkTreeNode 11 72 12 [1,6,11,2,0,9,3,5,10,4] [] [] t153484 = true := by
  decide +kernel
def t153483 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153483_ok : checkTreeNode 11 72 12 [1,6,0,2,0,9,3,5,10,4] [11] [] t153483 = true := by
  decide +kernel
def t153482 : CertTree := (.branch false t185278 [(2,t185279),(5,t185280)])
theorem t153482_ok : checkTreeNode 11 72 12 [1,6,0,2,9,0,3,5,10,4] [] [] t153482 = true := by
  dsimp only [t153482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185278_ok,t185279_ok,t185280_ok]
  decide +kernel
def t153481 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t153481_ok : checkTreeNode 11 72 12 [1,0,7,2,0,5,3,11,6,4] [] [] t153481 = true := by
  decide +kernel
def t153480 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t153480_ok : checkTreeNode 11 72 12 [1,0,7,2,11,5,3,0,6,4] [] [] t153480 = true := by
  decide +kernel
def t153479 : CertTree := (.advance 0 2 t185277)
theorem t153479_ok : checkTreeNode 11 72 12 [1,11,7,2,0,5,3,0,6,4] [] [] t153479 = true := by
  dsimp only [t153479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185277_ok]
  decide +kernel
def t153478 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153478_ok : checkTreeNode 11 72 12 [1,0,7,2,0,5,3,0,6,4] [11] [] t153478 = true := by
  decide +kernel
def t153477 : CertTree := (.conflictDup 3 7 7 9)
theorem t153477_ok : checkTreeNode 11 72 12 [1,6,0,2,10,5,3,11,9,4] [] [] t153477 = true := by
  decide +kernel
def t153476 : CertTree := (.conflictDup 2 4 8 10)
theorem t153476_ok : checkTreeNode 11 72 12 [1,6,11,2,10,5,3,0,9,4] [] [] t153476 = true := by
  decide +kernel
def t153475 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153475_ok : checkTreeNode 11 72 12 [1,6,0,2,10,5,3,0,9,4] [11] [] t153475 = true := by
  decide +kernel
def t153474 : CertTree := (.conflictDup 0 4 5 8)
theorem t153474_ok : checkTreeNode 11 72 12 [1,6,10,2,0,5,3,11,9,4] [] [] t153474 = true := by
  decide +kernel
def t153473 : CertTree := (.conflictDup 3 5 8 10)
theorem t153473_ok : checkTreeNode 11 72 12 [1,6,10,2,11,5,3,0,9,4] [] [] t153473 = true := by
  decide +kernel
def t153472 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t153472_ok : checkTreeNode 11 72 12 [1,6,10,2,0,5,3,0,9,4] [11] [] t153472 = true := by
  decide +kernel
def t153471 : CertTree := (.conflictDup 4 7 7 9)
theorem t153471_ok : checkTreeNode 11 72 12 [1,6,0,2,11,5,3,9,10,4] [] [] t153471 = true := by
  decide +kernel
def t153470 : CertTree := (.conflictDup 1 4 7 9)
theorem t153470_ok : checkTreeNode 11 72 12 [1,6,11,2,0,5,3,9,10,4] [] [] t153470 = true := by
  decide +kernel
def t153469 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153469_ok : checkTreeNode 11 72 12 [1,6,0,2,0,5,3,9,10,4] [11] [] t153469 = true := by
  decide +kernel
def t153468 : CertTree := (.branch false t185274 [(4,t185275),(7,t185276)])
theorem t153468_ok : checkTreeNode 11 72 12 [1,6,9,2,0,5,3,0,10,4] [] [] t153468 = true := by
  dsimp only [t153468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185274_ok,t185275_ok,t185276_ok]
  decide +kernel
def t116009 : CertTree := (.advance 7 9 t153761)
theorem t116009_ok : checkTreeNode 11 72 11 [1,5,0,2,0,10,9,8,3,4] [] [] t116009 = true := by
  dsimp only [t116009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153761_ok]
  decide +kernel
def t116008 : CertTree := (.advance 7 9 t153760)
theorem t116008_ok : checkTreeNode 11 72 11 [1,5,0,2,10,0,9,8,3,4] [] [] t116008 = true := by
  dsimp only [t116008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153760_ok]
  decide +kernel
def t116007 : CertTree := (.conflictDup 1 3 7 10)
theorem t116007_ok : checkTreeNode 11 72 11 [1,5,10,2,0,0,9,8,3,4] [] [] t116007 = true := by
  decide +kernel
def t116006 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t116006_ok : checkTreeNode 11 72 11 [1,5,0,2,0,0,9,8,3,4] [10] [] t116006 = true := by
  decide +kernel
def t116005 : CertTree := (.advance 7 9 t153759)
theorem t116005_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,10,8,3,4] [] [] t116005 = true := by
  dsimp only [t116005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153759_ok]
  decide +kernel
def t116004 : CertTree := (.advance 7 9 t153758)
theorem t116004_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,0,8,3,4] [] [] t116004 = true := by
  dsimp only [t116004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153758_ok]
  decide +kernel
def t116003 : CertTree := (.conflictDup 1 3 7 10)
theorem t116003_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,0,8,3,4] [] [] t116003 = true := by
  decide +kernel
def t116002 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t116002_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,0,8,3,4] [10] [] t116002 = true := by
  decide +kernel
def t116001 : CertTree := (.branch false t153755 [(2,t153756),(4,t153757)])
theorem t116001_ok : checkTreeNode 11 72 11 [1,5,0,2,0,10,8,9,3,4] [] [] t116001 = true := by
  dsimp only [t116001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153755_ok,t153756_ok,t153757_ok]
  decide +kernel
def t116000 : CertTree := (.conflictDup 3 5 7 9)
theorem t116000_ok : checkTreeNode 11 72 11 [1,5,0,2,10,0,8,9,3,4] [] [] t116000 = true := by
  decide +kernel
def t115999 : CertTree := (.conflictDup 0 3 7 10)
theorem t115999_ok : checkTreeNode 11 72 11 [1,5,10,2,0,0,8,9,3,4] [] [] t115999 = true := by
  decide +kernel
def t115998 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t115998_ok : checkTreeNode 11 72 11 [1,5,0,2,0,0,8,9,3,4] [10] [] t115998 = true := by
  decide +kernel
def t115997 : CertTree := (.conflictDup 5 7 7 10)
theorem t115997_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,8,10,3,4] [] [] t115997 = true := by
  decide +kernel
def t115996 : CertTree := (.branch false t153752 [(2,t153753),(7,t153754)])
theorem t115996_ok : checkTreeNode 11 72 11 [1,5,0,2,10,9,8,0,3,4] [] [] t115996 = true := by
  dsimp only [t115996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153752_ok,t153753_ok,t153754_ok]
  decide +kernel
def t115995 : CertTree := (.conflictDup 1 4 5 7)
theorem t115995_ok : checkTreeNode 11 72 11 [1,5,10,2,0,9,8,0,3,4] [] [] t115995 = true := by
  decide +kernel
def t115994 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t115994_ok : checkTreeNode 11 72 11 [1,5,0,2,0,9,8,0,3,4] [10] [] t115994 = true := by
  decide +kernel
def t115993 : CertTree := (.advance 3 5 t153751)
theorem t115993_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,8,10,3,4] [] [] t115993 = true := by
  dsimp only [t115993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153751_ok]
  decide +kernel
def t115992 : CertTree := (.advance 3 5 t153750)
theorem t115992_ok : checkTreeNode 11 72 11 [1,5,0,2,9,10,8,0,3,4] [] [] t115992 = true := by
  dsimp only [t115992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153750_ok]
  decide +kernel
def t115991 : CertTree := (.advance 3 5 t153749)
theorem t115991_ok : checkTreeNode 11 72 11 [1,5,10,2,9,0,8,0,3,4] [] [] t115991 = true := by
  dsimp only [t115991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153749_ok]
  decide +kernel
def t115990 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115990_ok : checkTreeNode 11 72 11 [1,5,0,2,9,0,8,0,3,4] [10] [] t115990 = true := by
  decide +kernel
def t115989 : CertTree := (.branch false t153746 [(2,t153747),(4,t153748)])
theorem t115989_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,10,9,3,4] [] [] t115989 = true := by
  dsimp only [t115989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153746_ok,t153747_ok,t153748_ok]
  decide +kernel
def t115988 : CertTree := (.conflictDup 3 5 7 9)
theorem t115988_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,0,9,3,4] [] [] t115988 = true := by
  decide +kernel
def t115987 : CertTree := (.conflictDup 0 3 7 10)
theorem t115987_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,0,9,3,4] [] [] t115987 = true := by
  decide +kernel
def t115986 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t115986_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,0,9,3,4] [10] [] t115986 = true := by
  decide +kernel
def t115985 : CertTree := (.conflictDup 5 7 7 10)
theorem t115985_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,10,3,4] [] [] t115985 = true := by
  decide +kernel
def t115984 : CertTree := (.branch false t153743 [(2,t153744),(7,t153745)])
theorem t115984_ok : checkTreeNode 11 72 11 [1,5,0,2,10,8,9,0,3,4] [] [] t115984 = true := by
  dsimp only [t115984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153743_ok,t153744_ok,t153745_ok]
  decide +kernel
def t115983 : CertTree := (.conflictDup 1 4 5 7)
theorem t115983_ok : checkTreeNode 11 72 11 [1,5,10,2,0,8,9,0,3,4] [] [] t115983 = true := by
  decide +kernel
def t115982 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t115982_ok : checkTreeNode 11 72 11 [1,5,0,2,0,8,9,0,3,4] [10] [] t115982 = true := by
  decide +kernel
def t115981 : CertTree := (.conflictDup 4 6 7 10)
theorem t115981_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,10,3,4] [] [] t115981 = true := by
  decide +kernel
def t115980 : CertTree := (.advance 3 5 t153742)
theorem t115980_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,10,0,3,4] [] [] t115980 = true := by
  dsimp only [t115980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153742_ok]
  decide +kernel
def t115979 : CertTree := (.conflictDup 1 4 4 6)
theorem t115979_ok : checkTreeNode 11 72 11 [1,5,10,2,9,8,0,0,3,4] [] [] t115979 = true := by
  decide +kernel
def t115978 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t115978_ok : checkTreeNode 11 72 11 [1,5,0,2,9,8,0,0,3,4] [10] [] t115978 = true := by
  decide +kernel
def t115977 : CertTree := (.branch false t153738 [(2,t153739),(5,t153740),(6,t153741)])
theorem t115977_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,0,9,3,4] [] [] t115977 = true := by
  dsimp only [t115977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153738_ok,t153739_ok,t153740_ok,t153741_ok]
  decide +kernel
def t115976 : CertTree := (.branch false t153734 [(2,t153735),(5,t153736),(7,t153737)])
theorem t115976_ok : checkTreeNode 11 72 11 [1,5,0,2,8,0,9,0,3,4] [] [] t115976 = true := by
  dsimp only [t115976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153734_ok,t153735_ok,t153736_ok,t153737_ok]
  decide +kernel
def t115975 : CertTree := (.branch false t153730 [(2,t153731),(6,t153732),(7,t153733)])
theorem t115975_ok : checkTreeNode 11 72 11 [1,5,0,2,8,9,0,0,3,4] [] [] t115975 = true := by
  dsimp only [t115975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153730_ok,t153731_ok,t153732_ok,t153733_ok]
  decide +kernel
def t115684 : CertTree := (.branch false t153497 [(1,t153498),(4,t153499),(7,t153500)])
theorem t115684_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,3,0,5,4] [] [] t115684 = true := by
  dsimp only [t115684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153497_ok,t153498_ok,t153499_ok,t153500_ok]
  decide +kernel
def t115683 : CertTree := (.conflictDup 5 7 7 9)
theorem t115683_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,3,8,5,4] [] [] t115683 = true := by
  decide +kernel
def t115682 : CertTree := (.advance 6 8 t153496)
theorem t115682_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,3,8,5,4] [] [] t115682 = true := by
  dsimp only [t115682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153496_ok]
  decide +kernel
def t115681 : CertTree := (.conflictDup 0 3 7 10)
theorem t115681_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,3,8,5,4] [] [] t115681 = true := by
  decide +kernel
def t115680 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115680_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,3,8,5,4] [10] [] t115680 = true := by
  decide +kernel
def t115679 : CertTree := (.advance 5 7 t153495)
theorem t115679_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,3,10,5,4] [] [] t115679 = true := by
  dsimp only [t115679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153495_ok]
  decide +kernel
def t115678 : CertTree := (.advance 5 7 t153494)
theorem t115678_ok : checkTreeNode 11 72 11 [1,6,0,2,10,8,3,0,5,4] [] [] t115678 = true := by
  dsimp only [t115678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153494_ok]
  decide +kernel
def t115677 : CertTree := (.advance 5 7 t153493)
theorem t115677_ok : checkTreeNode 11 72 11 [1,6,10,2,0,8,3,0,5,4] [] [] t115677 = true := by
  dsimp only [t115677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153493_ok]
  decide +kernel
def t115676 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t115676_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,3,0,5,4] [10] [] t115676 = true := by
  decide +kernel
def t115675 : CertTree := (.branch false t153489 [(2,t153490),(5,t153491),(7,t153492)])
theorem t115675_ok : checkTreeNode 11 72 11 [1,6,0,2,8,0,3,0,5,4] [] [] t115675 = true := by
  dsimp only [t115675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153489_ok,t153490_ok,t153491_ok,t153492_ok]
  decide +kernel
def t115674 : CertTree := (.conflictDup 5 7 8 10)
theorem t115674_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,3,5,9,4] [] [] t115674 = true := by
  decide +kernel
def t115673 : CertTree := (.branch false t153486 [(2,t153487),(5,t153488)])
theorem t115673_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,3,5,9,4] [] [] t115673 = true := by
  dsimp only [t115673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153486_ok,t153487_ok,t153488_ok]
  decide +kernel
def t115672 : CertTree := (.conflictDup 1 4 7 10)
theorem t115672_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,3,5,9,4] [] [] t115672 = true := by
  decide +kernel
def t115671 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115671_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,3,5,9,4] [10] [] t115671 = true := by
  decide +kernel
def t115670 : CertTree := (.branch false t153483 [(2,t153484),(4,t153485)])
theorem t115670_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,3,5,10,4] [] [] t115670 = true := by
  dsimp only [t115670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153483_ok,t153484_ok,t153485_ok]
  decide +kernel
def t115669 : CertTree := (.conflictDup 3 5 5 7)
theorem t115669_ok : checkTreeNode 11 72 11 [1,6,0,2,10,9,3,5,0,4] [] [] t115669 = true := by
  decide +kernel
def t115668 : CertTree := (.conflictDup 0 3 5 8)
theorem t115668_ok : checkTreeNode 11 72 11 [1,6,10,2,0,9,3,5,0,4] [] [] t115668 = true := by
  decide +kernel
def t115667 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115667_ok : checkTreeNode 11 72 11 [1,6,0,2,0,9,3,5,0,4] [10] [] t115667 = true := by
  decide +kernel
def t115666 : CertTree := (.advance 3 5 t153482)
theorem t115666_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,3,5,10,4] [] [] t115666 = true := by
  dsimp only [t115666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153482_ok]
  decide +kernel
def t115665 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t115665_ok : checkTreeNode 11 72 11 [1,6,0,2,9,10,3,5,0,4] [] [] t115665 = true := by
  decide +kernel
def t115664 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t115664_ok : checkTreeNode 11 72 11 [1,6,10,2,9,0,3,5,0,4] [] [] t115664 = true := by
  decide +kernel
def t115663 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115663_ok : checkTreeNode 11 72 11 [1,6,0,2,9,0,3,5,0,4] [10] [] t115663 = true := by
  decide +kernel
def t115662 : CertTree := (.conflictDup 1 3 7 9)
theorem t115662_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,3,5,10,4] [] [] t115662 = true := by
  decide +kernel
def t115661 : CertTree := (.conflictDup 0 4 5 8)
theorem t115661_ok : checkTreeNode 11 72 11 [1,6,9,2,0,10,3,5,0,4] [] [] t115661 = true := by
  decide +kernel
def t115660 : CertTree := (.dual 5 [(1,p 0x54a4a04a4e4463143188)] [])
theorem t115660_ok : checkTreeNode 11 72 11 [1,6,9,2,10,0,3,5,0,4] [] [] t115660 = true := by
  decide +kernel
def t115659 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t115659_ok : checkTreeNode 11 72 11 [1,6,9,2,0,0,3,5,0,4] [10] [] t115659 = true := by
  decide +kernel
def t115658 : CertTree := (.branch false t153478 [(1,t153479),(4,t153480),(7,t153481)])
theorem t115658_ok : checkTreeNode 11 72 11 [1,0,7,2,0,5,3,0,6,4] [] [] t115658 = true := by
  dsimp only [t115658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153478_ok,t153479_ok,t153480_ok,t153481_ok]
  decide +kernel
def t115657 : CertTree := (.conflictDup 6 8 8 10)
theorem t115657_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,3,10,9,4] [] [] t115657 = true := by
  decide +kernel
def t115656 : CertTree := (.branch false t153475 [(2,t153476),(7,t153477)])
theorem t115656_ok : checkTreeNode 11 72 11 [1,6,0,2,10,5,3,0,9,4] [] [] t115656 = true := by
  dsimp only [t115656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153475_ok,t153476_ok,t153477_ok]
  decide +kernel
def t115655 : CertTree := (.branch false t153472 [(4,t153473),(7,t153474)])
theorem t115655_ok : checkTreeNode 11 72 11 [1,6,10,2,0,5,3,0,9,4] [] [] t115655 = true := by
  dsimp only [t115655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153472_ok,t153473_ok,t153474_ok]
  decide +kernel
def t115654 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t115654_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,3,0,9,4] [10] [] t115654 = true := by
  decide +kernel
def t115653 : CertTree := (.branch false t153469 [(2,t153470),(4,t153471)])
theorem t115653_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,3,9,10,4] [] [] t115653 = true := by
  dsimp only [t115653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153469_ok,t153470_ok,t153471_ok]
  decide +kernel
def t115652 : CertTree := (.conflictDup 3 5 6 8)
theorem t115652_ok : checkTreeNode 11 72 11 [1,6,0,2,10,5,3,9,0,4] [] [] t115652 = true := by
  decide +kernel
def t115651 : CertTree := (.conflictDup 2 4 6 8)
theorem t115651_ok : checkTreeNode 11 72 11 [1,6,10,2,0,5,3,9,0,4] [] [] t115651 = true := by
  decide +kernel
def t115650 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t115650_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,3,9,0,4] [10] [] t115650 = true := by
  decide +kernel
def t115649 : CertTree := (.conflictDup 4 6 8 10)
theorem t115649_ok : checkTreeNode 11 72 11 [1,6,0,2,9,5,3,0,10,4] [] [] t115649 = true := by
  decide +kernel
def t115648 : CertTree := (.dual 9999 [(667,p 0xa94940a49c524c2c518828c2),(666,p 0xa94940a49c4a4c24418820c2)] [])
theorem t115648_ok : checkTreeNode 11 72 11 [1,6,0,2,9,5,3,10,0,4] [] [] t115648 = true := by
  decide +kernel
def t115647 : CertTree := (.conflictDup 0 3 4 7)
theorem t115647_ok : checkTreeNode 11 72 11 [1,6,10,2,9,5,3,0,0,4] [] [] t115647 = true := by
  decide +kernel
def t115646 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t115646_ok : checkTreeNode 11 72 11 [1,6,0,2,9,5,3,0,0,4] [10] [] t115646 = true := by
  decide +kernel
def t115645 : CertTree := (.advance 2 4 t153468)
theorem t115645_ok : checkTreeNode 11 72 11 [1,6,9,2,0,5,3,0,10,4] [] [] t115645 = true := by
  dsimp only [t115645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153468_ok]
  decide +kernel
def t115644 : CertTree := (.conflictDup 0 4 5 8)
theorem t115644_ok : checkTreeNode 11 72 11 [1,6,9,2,0,5,3,10,0,4] [] [] t115644 = true := by
  decide +kernel
def t115643 : CertTree := (.conflictDup 0 4 4 7)
theorem t115643_ok : checkTreeNode 11 72 11 [1,6,9,2,10,5,3,0,0,4] [] [] t115643 = true := by
  decide +kernel
def t115642 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t115642_ok : checkTreeNode 11 72 11 [1,6,9,2,0,5,3,0,0,4] [10] [] t115642 = true := by
  decide +kernel
def t77534 : CertTree := (.branch false t116006 [(2,t116007),(4,t116008),(5,t116009)])
theorem t77534_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,9,8,3,4] [] [] t77534 = true := by
  dsimp only [t77534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116006_ok,t116007_ok,t116008_ok,t116009_ok]
  decide +kernel
def t77533 : CertTree := (.branch false t116002 [(2,t116003),(4,t116004),(6,t116005)])
theorem t77533_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,0,8,3,4] [] [] t77533 = true := by
  dsimp only [t77533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116002_ok,t116003_ok,t116004_ok,t116005_ok]
  decide +kernel
def t77532 : CertTree := (.conflictDup 3 5 7 9)
theorem t77532_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,0,8,3,4] [] [] t77532 = true := by
  decide +kernel
def t77531 : CertTree := (.conflictDup 0 3 7 10)
theorem t77531_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,0,8,3,4] [] [] t77531 = true := by
  decide +kernel
def t77530 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t77530_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,0,8,3,4] [9] [] t77530 = true := by
  decide +kernel
def t77529 : CertTree := (.branch false t115998 [(2,t115999),(4,t116000),(5,t116001)])
theorem t77529_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,8,9,3,4] [] [] t77529 = true := by
  dsimp only [t77529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115998_ok,t115999_ok,t116000_ok,t116001_ok]
  decide +kernel
def t77528 : CertTree := (.branch false t115994 [(2,t115995),(4,t115996),(7,t115997)])
theorem t77528_ok : checkTreeNode 11 72 10 [1,5,0,2,0,9,8,0,3,4] [] [] t77528 = true := by
  dsimp only [t77528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115994_ok,t115995_ok,t115996_ok,t115997_ok]
  decide +kernel
def t77527 : CertTree := (.branch false t115990 [(2,t115991),(5,t115992),(7,t115993)])
theorem t77527_ok : checkTreeNode 11 72 10 [1,5,0,2,9,0,8,0,3,4] [] [] t77527 = true := by
  dsimp only [t77527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115990_ok,t115991_ok,t115992_ok,t115993_ok]
  decide +kernel
def t77526 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t77526_ok : checkTreeNode 11 72 10 [1,5,9,2,0,0,8,0,3,4] [] [] t77526 = true := by
  decide +kernel
def t77525 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t77525_ok : checkTreeNode 11 72 10 [1,5,0,2,0,0,8,0,3,4] [9] [] t77525 = true := by
  decide +kernel
def t77524 : CertTree := (.branch false t115986 [(2,t115987),(4,t115988),(6,t115989)])
theorem t77524_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,9,3,4] [] [] t77524 = true := by
  dsimp only [t77524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115986_ok,t115987_ok,t115988_ok,t115989_ok]
  decide +kernel
def t77523 : CertTree := (.branch false t115982 [(2,t115983),(4,t115984),(7,t115985)])
theorem t77523_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,9,0,3,4] [] [] t77523 = true := by
  dsimp only [t77523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115982_ok,t115983_ok,t115984_ok,t115985_ok]
  decide +kernel
def t77522 : CertTree := (.branch false t115978 [(2,t115979),(6,t115980),(7,t115981)])
theorem t77522_ok : checkTreeNode 11 72 10 [1,5,0,2,9,8,0,0,3,4] [] [] t77522 = true := by
  dsimp only [t77522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115978_ok,t115979_ok,t115980_ok,t115981_ok]
  decide +kernel
def t77521 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t77521_ok : checkTreeNode 11 72 10 [1,5,9,2,0,8,0,0,3,4] [] [] t77521 = true := by
  decide +kernel
def t77520 : CertTree := (.dual 20 [(2,p 0x55520e61e31482c418820c2),(1,p 0x5511ce61a314824418820c2),(2,p 0x111ce7162948)] [])
theorem t77520_ok : checkTreeNode 11 72 10 [1,5,0,2,0,8,0,0,3,4] [9] [] t77520 = true := by
  decide +kernel
def t77519 : CertTree := (.advance 3 5 t115977)
theorem t77519_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,9,3,4] [] [] t77519 = true := by
  dsimp only [t77519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115977_ok]
  decide +kernel
def t77518 : CertTree := (.advance 3 5 t115976)
theorem t77518_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,9,0,3,4] [] [] t77518 = true := by
  dsimp only [t77518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115976_ok]
  decide +kernel
def t77517 : CertTree := (.advance 3 5 t115975)
theorem t77517_ok : checkTreeNode 11 72 10 [1,5,0,2,8,9,0,0,3,4] [] [] t77517 = true := by
  dsimp only [t77517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115975_ok]
  decide +kernel
def t77516 : CertTree := (.dual 10000 [(1111,p 0x5533c63143188),(2222,p 0x99e318c),(3334,p 0x1e318c)] [])
theorem t77516_ok : checkTreeNode 11 72 10 [1,5,9,2,8,0,0,0,3,4] [] [] t77516 = true := by
  decide +kernel
def t77515 : CertTree := (.dual 10000 [(1111,p 0x5533c631431882c418820c2),(2222,p 0x133c631818c6),(3334,p 0x1e318c)] [])
theorem t77515_ok : checkTreeNode 11 72 10 [1,5,0,2,8,0,0,0,3,4] [9] [] t77515 = true := by
  decide +kernel
def t77193 : CertTree := (.advance 5 7 t115684)
theorem t77193_ok : checkTreeNode 11 72 10 [1,0,6,2,0,7,3,0,5,4] [] [] t77193 = true := by
  dsimp only [t77193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115684_ok]
  decide +kernel
def t77192 : CertTree := (.branch false t115680 [(2,t115681),(4,t115682),(5,t115683)])
theorem t77192_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,3,8,5,4] [] [] t77192 = true := by
  dsimp only [t77192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115680_ok,t115681_ok,t115682_ok,t115683_ok]
  decide +kernel
def t77191 : CertTree := (.branch false t115676 [(2,t115677),(4,t115678),(7,t115679)])
theorem t77191_ok : checkTreeNode 11 72 10 [1,6,0,2,0,8,3,0,5,4] [] [] t77191 = true := by
  dsimp only [t77191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115676_ok,t115677_ok,t115678_ok,t115679_ok]
  decide +kernel
def t77190 : CertTree := (.advance 3 5 t115675)
theorem t77190_ok : checkTreeNode 11 72 10 [1,6,0,2,8,0,3,0,5,4] [] [] t77190 = true := by
  dsimp only [t77190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115675_ok]
  decide +kernel
def t77189 : CertTree := (.branch false t115671 [(2,t115672),(4,t115673),(5,t115674)])
theorem t77189_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,3,5,9,4] [] [] t77189 = true := by
  dsimp only [t77189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115671_ok,t115672_ok,t115673_ok,t115674_ok]
  decide +kernel
def t77188 : CertTree := (.branch false t115667 [(2,t115668),(4,t115669),(8,t115670)])
theorem t77188_ok : checkTreeNode 11 72 10 [1,6,0,2,0,9,3,5,0,4] [] [] t77188 = true := by
  dsimp only [t77188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115667_ok,t115668_ok,t115669_ok,t115670_ok]
  decide +kernel
def t77187 : CertTree := (.branch false t115663 [(2,t115664),(5,t115665),(8,t115666)])
theorem t77187_ok : checkTreeNode 11 72 10 [1,6,0,2,9,0,3,5,0,4] [] [] t77187 = true := by
  dsimp only [t77187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115663_ok,t115664_ok,t115665_ok,t115666_ok]
  decide +kernel
def t77186 : CertTree := (.branch false t115659 [(4,t115660),(5,t115661),(8,t115662)])
theorem t77186_ok : checkTreeNode 11 72 10 [1,6,9,2,0,0,3,5,0,4] [] [] t77186 = true := by
  dsimp only [t77186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115659_ok,t115660_ok,t115661_ok,t115662_ok]
  decide +kernel
def t77185 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t77185_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,3,5,0,4] [9] [] t77185 = true := by
  decide +kernel
def t77184 : CertTree := (.advance 8 10 t115658)
theorem t77184_ok : checkTreeNode 11 72 10 [1,0,7,2,0,5,3,0,6,4] [] [] t77184 = true := by
  dsimp only [t77184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115658_ok]
  decide +kernel
def t77183 : CertTree := (.branch false t115654 [(2,t115655),(4,t115656),(7,t115657)])
theorem t77183_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,3,0,9,4] [] [] t77183 = true := by
  dsimp only [t77183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115654_ok,t115655_ok,t115656_ok,t115657_ok]
  decide +kernel
def t77182 : CertTree := (.branch false t115650 [(2,t115651),(4,t115652),(8,t115653)])
theorem t77182_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,3,9,0,4] [] [] t77182 = true := by
  dsimp only [t77182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115650_ok,t115651_ok,t115652_ok,t115653_ok]
  decide +kernel
def t77181 : CertTree := (.branch false t115646 [(2,t115647),(7,t115648),(8,t115649)])
theorem t77181_ok : checkTreeNode 11 72 10 [1,6,0,2,9,5,3,0,0,4] [] [] t77181 = true := by
  dsimp only [t77181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115646_ok,t115647_ok,t115648_ok,t115649_ok]
  decide +kernel
def t77180 : CertTree := (.branch false t115642 [(4,t115643),(7,t115644),(8,t115645)])
theorem t77180_ok : checkTreeNode 11 72 10 [1,6,9,2,0,5,3,0,0,4] [] [] t77180 = true := by
  dsimp only [t77180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115642_ok,t115643_ok,t115644_ok,t115645_ok]
  decide +kernel
def t77179 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t77179_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,3,0,0,4] [9] [] t77179 = true := by
  decide +kernel
def t44391 : CertTree := (.branch false t77530 [(2,t77531),(4,t77532),(5,t77533),(6,t77534)])
theorem t44391_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,8,3,4] [] [] t44391 = true := by
  dsimp only [t44391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77530_ok,t77531_ok,t77532_ok,t77533_ok,t77534_ok]
  decide +kernel
def t44390 : CertTree := (.branch false t77525 [(2,t77526),(4,t77527),(5,t77528),(7,t77529)])
theorem t44390_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,8,0,3,4] [] [] t44390 = true := by
  dsimp only [t44390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77525_ok,t77526_ok,t77527_ok,t77528_ok,t77529_ok]
  decide +kernel
def t44389 : CertTree := (.branch false t77520 [(2,t77521),(4,t77522),(6,t77523),(7,t77524)])
theorem t44389_ok : checkTreeNode 11 72 9 [1,5,0,2,0,8,0,0,3,4] [] [] t44389 = true := by
  dsimp only [t44389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77520_ok,t77521_ok,t77522_ok,t77523_ok,t77524_ok]
  decide +kernel
def t44388 : CertTree := (.branch false t77515 [(2,t77516),(5,t77517),(6,t77518),(7,t77519)])
theorem t44388_ok : checkTreeNode 11 72 9 [1,5,0,2,8,0,0,0,3,4] [] [] t44388 = true := by
  dsimp only [t44388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77515_ok,t77516_ok,t77517_ok,t77518_ok,t77519_ok]
  decide +kernel
def t44387 : CertTree := (.dual 3 [(1,p 0xa9e79a2948)] [])
theorem t44387_ok : checkTreeNode 11 72 9 [1,5,8,2,0,0,0,0,3,4] [] [] t44387 = true := by
  decide +kernel
def t44386 : CertTree := (.dual 7 [(1,p 0xaaa89e31482c418820c2)] [])
theorem t44386_ok : checkTreeNode 11 72 9 [1,5,0,2,0,0,0,0,3,4] [8] [] t44386 = true := by
  decide +kernel
def t44089 : CertTree := (.advance 8 10 t77193)
theorem t44089_ok : checkTreeNode 11 72 9 [1,0,6,2,0,7,3,0,5,4] [] [] t44089 = true := by
  dsimp only [t44089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77193_ok]
  decide +kernel
def t44088 : CertTree := (.advance 8 10 t77192)
theorem t44088_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,3,8,5,4] [] [] t44088 = true := by
  dsimp only [t44088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77192_ok]
  decide +kernel
def t44087 : CertTree := (.advance 8 10 t77191)
theorem t44087_ok : checkTreeNode 11 72 9 [1,6,0,2,0,8,3,0,5,4] [] [] t44087 = true := by
  dsimp only [t44087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77191_ok]
  decide +kernel
def t44086 : CertTree := (.advance 8 10 t77190)
theorem t44086_ok : checkTreeNode 11 72 9 [1,6,0,2,8,0,3,0,5,4] [] [] t44086 = true := by
  dsimp only [t44086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77190_ok]
  decide +kernel
def t44085 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t44085_ok : checkTreeNode 11 72 9 [1,6,8,2,0,0,3,0,5,4] [] [] t44085 = true := by
  decide +kernel
def t44084 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44084_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,3,0,5,4] [8] [] t44084 = true := by
  decide +kernel
def t44083 : CertTree := (.branch false t77185 [(2,t77186),(4,t77187),(5,t77188),(8,t77189)])
theorem t44083_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,3,5,0,4] [] [] t44083 = true := by
  dsimp only [t44083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77185_ok,t77186_ok,t77187_ok,t77188_ok,t77189_ok]
  decide +kernel
def t44082 : CertTree := (.advance 2 4 t77184)
theorem t44082_ok : checkTreeNode 11 72 9 [1,0,7,2,0,5,3,0,6,4] [] [] t44082 = true := by
  dsimp only [t44082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77184_ok]
  decide +kernel
def t44081 : CertTree := (.branch false t77179 [(2,t77180),(4,t77181),(7,t77182),(8,t77183)])
theorem t44081_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,3,0,0,4] [] [] t44081 = true := by
  dsimp only [t44081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77179_ok,t77180_ok,t77181_ok,t77182_ok,t77183_ok]
  decide +kernel
def t21752 : CertTree := (.branch false t44386 [(2,t44387),(4,t44388),(5,t44389),(6,t44390),(7,t44391)])
theorem t21752_ok : checkTreeNode 11 72 8 [1,5,0,2,0,0,0,0,3,4] [] [] t21752 = true := by
  dsimp only [t21752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44386_ok,t44387_ok,t44388_ok,t44389_ok,t44390_ok,t44391_ok]
  decide +kernel
def t21557 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t21557_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,3,7,5,4] [] [] t21557 = true := by
  decide +kernel
def t21556 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21556_ok : checkTreeNode 11 72 8 [1,0,0,2,6,7,3,0,5,4] [] [] t21556 = true := by
  decide +kernel
def t21555 : CertTree := (.conflictDup 2 4 8 10)
theorem t21555_ok : checkTreeNode 11 72 8 [1,0,7,2,6,0,3,0,5,4] [] [] t21555 = true := by
  decide +kernel
def t21554 : CertTree := (.conflictDup 0 2 3 5)
theorem t21554_ok : checkTreeNode 11 72 8 [1,7,0,2,6,0,3,0,5,4] [] [] t21554 = true := by
  decide +kernel
def t21553 : CertTree := (.dual 9999 [(833,p 0x54a41c99262873105962882),(278,p 0x54a41c78e62873105962882)] [])
theorem t21553_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,3,0,5,4] [7] [] t21553 = true := by
  decide +kernel
def t21552 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t21552_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,3,7,5,4] [] [] t21552 = true := by
  decide +kernel
def t21551 : CertTree := (.advance 2 4 t44089)
theorem t21551_ok : checkTreeNode 11 72 8 [1,0,6,2,0,7,3,0,5,4] [] [] t21551 = true := by
  dsimp only [t21551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44089_ok]
  decide +kernel
def t21550 : CertTree := (.conflictDup 3 5 8 10)
theorem t21550_ok : checkTreeNode 11 72 8 [1,0,6,2,7,0,3,0,5,4] [] [] t21550 = true := by
  decide +kernel
def t21549 : CertTree := (.conflictDup 0 2 2 4)
theorem t21549_ok : checkTreeNode 11 72 8 [1,7,6,2,0,0,3,0,5,4] [] [] t21549 = true := by
  decide +kernel
def t21548 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t21548_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,3,0,5,4] [7] [] t21548 = true := by
  decide +kernel
def t21547 : CertTree := (.branch false t44084 [(2,t44085),(4,t44086),(5,t44087),(7,t44088)])
theorem t21547_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,3,0,5,4] [] [] t21547 = true := by
  dsimp only [t21547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44084_ok,t44085_ok,t44086_ok,t44087_ok,t44088_ok]
  decide +kernel
def t21546 : CertTree := (.advance 6 8 t44083)
theorem t21546_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,3,5,0,4] [] [] t21546 = true := by
  dsimp only [t21546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44083_ok]
  decide +kernel
def t21545 : CertTree := (.conflictDup 6 8 8 10)
theorem t21545_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,3,7,6,4] [] [] t21545 = true := by
  decide +kernel
def t21544 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t21544_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,3,0,6,4] [] [] t21544 = true := by
  decide +kernel
def t21543 : CertTree := (.advance 5 7 t44082)
theorem t21543_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,3,0,6,4] [] [] t21543 = true := by
  dsimp only [t21543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44082_ok]
  decide +kernel
def t21542 : CertTree := (.conflictDup 0 2 5 7)
theorem t21542_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,3,0,6,4] [] [] t21542 = true := by
  decide +kernel
def t21541 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t21541_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,3,0,6,4] [7] [] t21541 = true := by
  decide +kernel
def t21540 : CertTree := (.advance 5 7 t44081)
theorem t21540_ok : checkTreeNode 11 72 8 [1,6,0,2,0,5,3,0,0,4] [] [] t21540 = true := by
  dsimp only [t21540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44081_ok]
  decide +kernel
def t8212 : CertTree := (.advance 8 10 t21752)
theorem t8212_ok : checkTreeNode 11 72 7 [1,5,0,2,0,0,0,0,3,4] [] [] t8212 = true := by
  dsimp only [t8212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21752_ok]
  decide +kernel
def t8071 : CertTree := (.conflictDup 6 8 8 10)
theorem t8071_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,6,5,4] [] [] t8071 = true := by
  decide +kernel
def t8070 : CertTree := (.conflictDup 5 7 8 10)
theorem t8070_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,3,0,5,4] [] [] t8070 = true := by
  decide +kernel
def t8069 : CertTree := (.branch false t21553 [(1,t21554),(2,t21555),(5,t21556),(7,t21557)])
theorem t8069_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,3,0,5,4] [] [] t8069 = true := by
  dsimp only [t8069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21553_ok,t21554_ok,t21555_ok,t21556_ok,t21557_ok]
  decide +kernel
def t8068 : CertTree := (.branch false t21548 [(1,t21549),(4,t21550),(5,t21551),(7,t21552)])
theorem t8068_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,3,0,5,4] [] [] t8068 = true := by
  dsimp only [t8068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21548_ok,t21549_ok,t21550_ok,t21551_ok,t21552_ok]
  decide +kernel
def t8067 : CertTree := (.advance 0 2 t21547)
theorem t8067_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,3,0,5,4] [] [] t8067 = true := by
  dsimp only [t8067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21547_ok]
  decide +kernel
def t8066 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t8066_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,0,5,4] [6] [] t8066 = true := by
  decide +kernel
def t8065 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8065_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,5,6,4] [] [] t8065 = true := by
  decide +kernel
def t8064 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8064_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,3,5,0,4] [] [] t8064 = true := by
  decide +kernel
def t8063 : CertTree := (.conflictDup 3 5 6 8)
theorem t8063_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,3,5,0,4] [] [] t8063 = true := by
  decide +kernel
def t8062 : CertTree := (.conflictDup 2 4 6 8)
theorem t8062_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,3,5,0,4] [] [] t8062 = true := by
  decide +kernel
def t8061 : CertTree := (.advance 0 2 t21546)
theorem t8061_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,3,5,0,4] [] [] t8061 = true := by
  dsimp only [t8061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21546_ok]
  decide +kernel
def t8060 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8060_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,3,5,0,4] [6] [] t8060 = true := by
  decide +kernel
def t8059 : CertTree := (.branch false t21541 [(1,t21542),(2,t21543),(4,t21544),(7,t21545)])
theorem t8059_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,0,6,4] [] [] t8059 = true := by
  dsimp only [t8059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21541_ok,t21542_ok,t21543_ok,t21544_ok,t21545_ok]
  decide +kernel
def t8058 : CertTree := (.dual 10000 [(833,p 0xa94940a49c524c4472906922082),(417,p 0xa94940a49c524c3c72904922082),(417,p 0x48a1082),(833,p 0xa1082)] [])
theorem t8058_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,6,0,4] [] [] t8058 = true := by
  decide +kernel
def t8057 : CertTree := (.conflictDup 3 5 5 7)
theorem t8057_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,3,0,0,4] [] [] t8057 = true := by
  decide +kernel
def t8056 : CertTree := (.conflictDup 2 4 5 7)
theorem t8056_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,3,0,0,4] [] [] t8056 = true := by
  decide +kernel
def t8055 : CertTree := (.advance 0 2 t21540)
theorem t8055_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,3,0,0,4] [] [] t8055 = true := by
  dsimp only [t8055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21540_ok]
  decide +kernel
def t8054 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t8054_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,3,0,0,4] [6] [] t8054 = true := by
  decide +kernel
def t2422 : CertTree := (.conflictDup 3 5 8 10)
theorem t2422_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,0,0,3,4] [] [] t2422 = true := by
  decide +kernel
def t2421 : CertTree := (.conflictDup 2 4 8 10)
theorem t2421_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,0,0,3,4] [] [] t2421 = true := by
  decide +kernel
def t2420 : CertTree := (.advance 0 2 t8212)
theorem t2420_ok : checkTreeNode 11 72 6 [1,5,0,2,0,0,0,0,3,4] [] [] t2420 = true := by
  dsimp only [t2420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8212_ok]
  decide +kernel
def t2419 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t2419_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,0,3,4] [5] [] t2419 = true := by
  decide +kernel
def t2346 : CertTree := (.branch false t8066 [(1,t8067),(2,t8068),(4,t8069),(5,t8070),(7,t8071)])
theorem t2346_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,0,5,4] [] [] t2346 = true := by
  dsimp only [t2346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8066_ok,t8067_ok,t8068_ok,t8069_ok,t8070_ok,t8071_ok]
  decide +kernel
def t2345 : CertTree := (.branch false t8060 [(1,t8061),(2,t8062),(4,t8063),(5,t8064),(8,t8065)])
theorem t2345_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,3,5,0,4] [] [] t2345 = true := by
  dsimp only [t2345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8060_ok,t8061_ok,t8062_ok,t8063_ok,t8064_ok,t8065_ok]
  decide +kernel
def t2344 : CertTree := (.branch false t8054 [(1,t8055),(2,t8056),(4,t8057),(7,t8058),(8,t8059)])
theorem t2344_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,3,0,0,4] [] [] t2344 = true := by
  dsimp only [t2344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8054_ok,t8055_ok,t8056_ok,t8057_ok,t8058_ok,t8059_ok]
  decide +kernel
end Pure11L72
