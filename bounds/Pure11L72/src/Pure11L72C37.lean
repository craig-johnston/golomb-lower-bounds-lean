import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228356 : CertTree := (.conflictDup 0 3 6 9)
theorem t228356_ok : checkTreeNode 11 72 16 [4,2,15,12,1,9,7,11,3,5] [] [] t228356 = true := by
  decide +kernel
def t228355 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228355_ok : checkTreeNode 11 72 16 [4,2,0,12,1,9,7,11,3,5] [15] [] t228355 = true := by
  decide +kernel
def t225519 : CertTree := (.branch false t228355 [(2,t228356)])
theorem t225519_ok : checkTreeNode 11 72 15 [4,2,0,12,1,9,7,11,3,5] [] [] t225519 = true := by
  dsimp only [t225519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228355_ok,t228356_ok]
  decide +kernel
def t225518 : CertTree := (.conflictDup 4 7 7 9)
theorem t225518_ok : checkTreeNode 11 72 15 [4,2,13,11,1,9,7,14,3,5] [] [] t225518 = true := by
  decide +kernel
def t225517 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225517_ok : checkTreeNode 11 72 15 [4,2,13,11,1,9,7,0,3,5] [14] [] t225517 = true := by
  decide +kernel
def t219650 : CertTree := (.conflictDup 4 6 6 8)
theorem t219650_ok : checkTreeNode 11 72 14 [6,2,0,10,1,13,5,9,3,4] [] [] t219650 = true := by
  decide +kernel
def t219649 : CertTree := (.conflictDup 0 3 6 10)
theorem t219649_ok : checkTreeNode 11 72 14 [6,2,13,10,1,0,5,9,3,4] [] [] t219649 = true := by
  decide +kernel
def t219648 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219648_ok : checkTreeNode 11 72 14 [6,2,0,10,1,0,5,9,3,4] [13] [] t219648 = true := by
  decide +kernel
def t219647 : CertTree := (.conflictDup 3 6 6 9)
theorem t219647_ok : checkTreeNode 11 72 14 [6,2,0,11,1,9,5,13,3,4] [] [] t219647 = true := by
  decide +kernel
def t219646 : CertTree := (.conflictDup 1 3 4 7)
theorem t219646_ok : checkTreeNode 11 72 14 [6,2,13,11,1,9,5,0,3,4] [] [] t219646 = true := by
  decide +kernel
def t219645 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219645_ok : checkTreeNode 11 72 14 [6,2,0,11,1,9,5,0,3,4] [13] [] t219645 = true := by
  decide +kernel
def t219644 : CertTree := (.conflictDup 5 7 7 9)
theorem t219644_ok : checkTreeNode 11 72 14 [6,2,0,9,1,11,5,13,3,4] [] [] t219644 = true := by
  decide +kernel
def t219643 : CertTree := (.conflictDup 0 3 3 6)
theorem t219643_ok : checkTreeNode 11 72 14 [6,2,13,9,1,11,5,0,3,4] [] [] t219643 = true := by
  decide +kernel
def t219642 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219642_ok : checkTreeNode 11 72 14 [6,2,0,9,1,11,5,0,3,4] [13] [] t219642 = true := by
  decide +kernel
def t219641 : CertTree := (.conflictDup 3 6 6 10)
theorem t219641_ok : checkTreeNode 11 72 14 [4,2,0,10,1,13,7,9,3,5] [] [] t219641 = true := by
  decide +kernel
def t219640 : CertTree := (.conflictDup 2 5 6 10)
theorem t219640_ok : checkTreeNode 11 72 14 [4,2,13,10,1,0,7,9,3,5] [] [] t219640 = true := by
  decide +kernel
def t219639 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219639_ok : checkTreeNode 11 72 14 [4,2,0,10,1,0,7,9,3,5] [13] [] t219639 = true := by
  decide +kernel
def t219638 : CertTree := (.advance 7 9 t225519)
theorem t219638_ok : checkTreeNode 11 72 14 [4,2,0,12,1,9,7,11,3,5] [] [] t219638 = true := by
  dsimp only [t219638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225519_ok]
  decide +kernel
def t219637 : CertTree := (.conflictDup 3 6 7 10)
theorem t219637_ok : checkTreeNode 11 72 14 [4,2,0,11,1,9,7,13,3,5] [] [] t219637 = true := by
  decide +kernel
def t219636 : CertTree := (.branch false t225517 [(7,t225518)])
theorem t219636_ok : checkTreeNode 11 72 14 [4,2,13,11,1,9,7,0,3,5] [] [] t219636 = true := by
  dsimp only [t219636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225517_ok,t225518_ok]
  decide +kernel
def t219635 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219635_ok : checkTreeNode 11 72 14 [4,2,0,11,1,9,7,0,3,5] [13] [] t219635 = true := by
  decide +kernel
def t219634 : CertTree := (.conflictDup 3 6 7 10)
theorem t219634_ok : checkTreeNode 11 72 14 [4,2,0,9,1,11,7,13,3,5] [] [] t219634 = true := by
  decide +kernel
def t219633 : CertTree := (.conflictDup 0 3 4 7)
theorem t219633_ok : checkTreeNode 11 72 14 [4,2,13,9,1,11,7,0,3,5] [] [] t219633 = true := by
  decide +kernel
def t219632 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219632_ok : checkTreeNode 11 72 14 [4,2,0,9,1,11,7,0,3,5] [13] [] t219632 = true := by
  decide +kernel
def t206558 : CertTree := (.branch false t219648 [(2,t219649),(5,t219650)])
theorem t206558_ok : checkTreeNode 11 72 13 [6,2,0,10,1,0,5,9,3,4] [] [] t206558 = true := by
  dsimp only [t206558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219648_ok,t219649_ok,t219650_ok]
  decide +kernel
def t206557 : CertTree := (.branch false t219645 [(2,t219646),(7,t219647)])
theorem t206557_ok : checkTreeNode 11 72 13 [6,2,0,11,1,9,5,0,3,4] [] [] t206557 = true := by
  dsimp only [t206557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219645_ok,t219646_ok,t219647_ok]
  decide +kernel
def t206556 : CertTree := (.conflictDup 0 3 7 10)
theorem t206556_ok : checkTreeNode 11 72 13 [6,2,11,0,1,9,5,12,3,4] [] [] t206556 = true := by
  decide +kernel
def t206555 : CertTree := (.conflictDup 1 3 3 5)
theorem t206555_ok : checkTreeNode 11 72 13 [6,2,11,12,1,9,5,0,3,4] [] [] t206555 = true := by
  decide +kernel
def t206554 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206554_ok : checkTreeNode 11 72 13 [6,2,11,0,1,9,5,0,3,4] [12] [] t206554 = true := by
  decide +kernel
def t206553 : CertTree := (.conflictDup 4 7 7 10)
theorem t206553_ok : checkTreeNode 11 72 13 [6,2,0,9,1,12,5,11,3,4] [] [] t206553 = true := by
  decide +kernel
def t206552 : CertTree := (.conflictDup 1 3 7 9)
theorem t206552_ok : checkTreeNode 11 72 13 [6,2,12,9,1,0,5,11,3,4] [] [] t206552 = true := by
  decide +kernel
def t206551 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206551_ok : checkTreeNode 11 72 13 [6,2,0,9,1,0,5,11,3,4] [12] [] t206551 = true := by
  decide +kernel
def t206550 : CertTree := (.branch false t219642 [(2,t219643),(7,t219644)])
theorem t206550_ok : checkTreeNode 11 72 13 [6,2,0,9,1,11,5,0,3,4] [] [] t206550 = true := by
  dsimp only [t206550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219642_ok,t219643_ok,t219644_ok]
  decide +kernel
def t206549 : CertTree := (.branch false t219639 [(2,t219640),(5,t219641)])
theorem t206549_ok : checkTreeNode 11 72 13 [4,2,0,10,1,0,7,9,3,5] [] [] t206549 = true := by
  dsimp only [t206549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219639_ok,t219640_ok,t219641_ok]
  decide +kernel
def t206548 : CertTree := (.advance 3 5 t219638)
theorem t206548_ok : checkTreeNode 11 72 13 [4,2,0,12,1,9,7,11,3,5] [] [] t206548 = true := by
  dsimp only [t206548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219638_ok]
  decide +kernel
def t206547 : CertTree := (.conflictDup 1 3 7 9)
theorem t206547_ok : checkTreeNode 11 72 13 [4,2,12,0,1,9,7,11,3,5] [] [] t206547 = true := by
  decide +kernel
def t206546 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206546_ok : checkTreeNode 11 72 13 [4,2,0,0,1,9,7,11,3,5] [12] [] t206546 = true := by
  decide +kernel
def t206545 : CertTree := (.branch false t219635 [(2,t219636),(7,t219637)])
theorem t206545_ok : checkTreeNode 11 72 13 [4,2,0,11,1,9,7,0,3,5] [] [] t206545 = true := by
  dsimp only [t206545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219635_ok,t219636_ok,t219637_ok]
  decide +kernel
def t206544 : CertTree := (.conflictDup 5 7 7 10)
theorem t206544_ok : checkTreeNode 11 72 13 [4,2,0,9,1,12,7,11,3,5] [] [] t206544 = true := by
  decide +kernel
def t206543 : CertTree := (.conflictDup 1 3 7 9)
theorem t206543_ok : checkTreeNode 11 72 13 [4,2,12,9,1,0,7,11,3,5] [] [] t206543 = true := by
  decide +kernel
def t206542 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206542_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,7,11,3,5] [12] [] t206542 = true := by
  decide +kernel
def t206541 : CertTree := (.branch false t219632 [(2,t219633),(7,t219634)])
theorem t206541_ok : checkTreeNode 11 72 13 [4,2,0,9,1,11,7,0,3,5] [] [] t206541 = true := by
  dsimp only [t206541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219632_ok,t219633_ok,t219634_ok]
  decide +kernel
def t206540 : CertTree := (.conflictDup 4 6 7 9)
theorem t206540_ok : checkTreeNode 11 72 13 [4,2,9,0,1,12,7,10,3,5] [] [] t206540 = true := by
  decide +kernel
def t206539 : CertTree := (.conflictDup 3 5 7 9)
theorem t206539_ok : checkTreeNode 11 72 13 [4,2,9,12,1,0,7,10,3,5] [] [] t206539 = true := by
  decide +kernel
def t206538 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206538_ok : checkTreeNode 11 72 13 [4,2,9,0,1,0,7,10,3,5] [12] [] t206538 = true := by
  decide +kernel
def t181879 : CertTree := (.advance 7 9 t206558)
theorem t181879_ok : checkTreeNode 11 72 12 [6,2,0,10,1,0,5,9,3,4] [] [] t181879 = true := by
  dsimp only [t181879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206558_ok]
  decide +kernel
def t181878 : CertTree := (.conflictDup 5 7 7 9)
theorem t181878_ok : checkTreeNode 11 72 12 [6,2,0,0,1,9,5,11,3,4] [] [] t181878 = true := by
  decide +kernel
def t181877 : CertTree := (.advance 3 5 t206557)
theorem t181877_ok : checkTreeNode 11 72 12 [6,2,0,11,1,9,5,0,3,4] [] [] t181877 = true := by
  dsimp only [t181877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206557_ok]
  decide +kernel
def t181876 : CertTree := (.branch false t206554 [(3,t206555),(7,t206556)])
theorem t181876_ok : checkTreeNode 11 72 12 [6,2,11,0,1,9,5,0,3,4] [] [] t181876 = true := by
  dsimp only [t181876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206554_ok,t206555_ok,t206556_ok]
  decide +kernel
def t181875 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181875_ok : checkTreeNode 11 72 12 [6,2,0,0,1,9,5,0,3,4] [11] [] t181875 = true := by
  decide +kernel
def t181874 : CertTree := (.branch false t206551 [(2,t206552),(5,t206553)])
theorem t181874_ok : checkTreeNode 11 72 12 [6,2,0,9,1,0,5,11,3,4] [] [] t181874 = true := by
  dsimp only [t181874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206551_ok,t206552_ok,t206553_ok]
  decide +kernel
def t181873 : CertTree := (.advance 4 6 t206550)
theorem t181873_ok : checkTreeNode 11 72 12 [6,2,0,9,1,11,5,0,3,4] [] [] t181873 = true := by
  dsimp only [t181873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206550_ok]
  decide +kernel
def t181872 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t181872_ok : checkTreeNode 11 72 12 [6,2,11,9,1,0,5,0,3,4] [] [] t181872 = true := by
  decide +kernel
def t181871 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181871_ok : checkTreeNode 11 72 12 [6,2,0,9,1,0,5,0,3,4] [11] [] t181871 = true := by
  decide +kernel
def t181870 : CertTree := (.conflictDup 0 3 6 8)
theorem t181870_ok : checkTreeNode 11 72 12 [5,2,8,0,1,0,4,11,3,6] [] [] t181870 = true := by
  decide +kernel
def t181869 : CertTree := (.conflictDup 0 3 5 7)
theorem t181869_ok : checkTreeNode 11 72 12 [5,2,8,0,1,11,4,0,3,6] [] [] t181869 = true := by
  decide +kernel
def t181868 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181868_ok : checkTreeNode 11 72 12 [5,2,8,11,1,0,4,0,3,6] [] [] t181868 = true := by
  decide +kernel
def t181867 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t181867_ok : checkTreeNode 11 72 12 [5,2,8,0,1,0,4,0,3,6] [11] [] t181867 = true := by
  decide +kernel
def t181866 : CertTree := (.advance 7 9 t206549)
theorem t181866_ok : checkTreeNode 11 72 12 [4,2,0,10,1,0,7,9,3,5] [] [] t181866 = true := by
  dsimp only [t181866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206549_ok]
  decide +kernel
def t181865 : CertTree := (.branch false t206546 [(2,t206547),(3,t206548)])
theorem t181865_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,7,11,3,5] [] [] t181865 = true := by
  dsimp only [t181865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206546_ok,t206547_ok,t206548_ok]
  decide +kernel
def t181864 : CertTree := (.advance 3 5 t206545)
theorem t181864_ok : checkTreeNode 11 72 12 [4,2,0,11,1,9,7,0,3,5] [] [] t181864 = true := by
  dsimp only [t181864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206545_ok]
  decide +kernel
def t181863 : CertTree := (.conflictDup 0 3 4 7)
theorem t181863_ok : checkTreeNode 11 72 12 [4,2,11,0,1,9,7,0,3,5] [] [] t181863 = true := by
  decide +kernel
def t181862 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181862_ok : checkTreeNode 11 72 12 [4,2,0,0,1,9,7,0,3,5] [11] [] t181862 = true := by
  decide +kernel
def t181861 : CertTree := (.branch false t206542 [(2,t206543),(5,t206544)])
theorem t181861_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,7,11,3,5] [] [] t181861 = true := by
  dsimp only [t181861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206542_ok,t206543_ok,t206544_ok]
  decide +kernel
def t181860 : CertTree := (.advance 4 6 t206541)
theorem t181860_ok : checkTreeNode 11 72 12 [4,2,0,9,1,11,7,0,3,5] [] [] t181860 = true := by
  dsimp only [t181860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206541_ok]
  decide +kernel
def t181859 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t181859_ok : checkTreeNode 11 72 12 [4,2,11,9,1,0,7,0,3,5] [] [] t181859 = true := by
  decide +kernel
def t181858 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181858_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,7,0,3,5] [11] [] t181858 = true := by
  decide +kernel
def t181857 : CertTree := (.branch false t206538 [(3,t206539),(5,t206540)])
theorem t181857_ok : checkTreeNode 11 72 12 [4,2,9,0,1,0,7,10,3,5] [] [] t181857 = true := by
  dsimp only [t181857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206538_ok,t206539_ok,t206540_ok]
  decide +kernel
def t148531 : CertTree := (.conflictDup 4 7 7 10)
theorem t148531_ok : checkTreeNode 11 72 11 [6,2,0,0,1,10,5,9,3,4] [] [] t148531 = true := by
  decide +kernel
def t148530 : CertTree := (.advance 3 5 t181879)
theorem t148530_ok : checkTreeNode 11 72 11 [6,2,0,10,1,0,5,9,3,4] [] [] t148530 = true := by
  dsimp only [t148530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181879_ok]
  decide +kernel
def t148529 : CertTree := (.conflictDup 1 3 7 9)
theorem t148529_ok : checkTreeNode 11 72 11 [6,2,10,0,1,0,5,9,3,4] [] [] t148529 = true := by
  decide +kernel
def t148528 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148528_ok : checkTreeNode 11 72 11 [6,2,0,0,1,0,5,9,3,4] [10] [] t148528 = true := by
  decide +kernel
def t148527 : CertTree := (.branch false t181875 [(2,t181876),(3,t181877),(7,t181878)])
theorem t148527_ok : checkTreeNode 11 72 11 [6,2,0,0,1,9,5,0,3,4] [] [] t148527 = true := by
  dsimp only [t148527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181875_ok,t181876_ok,t181877_ok,t181878_ok]
  decide +kernel
def t148526 : CertTree := (.branch false t181871 [(2,t181872),(5,t181873),(7,t181874)])
theorem t148526_ok : checkTreeNode 11 72 11 [6,2,0,9,1,0,5,0,3,4] [] [] t148526 = true := by
  dsimp only [t148526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181871_ok,t181872_ok,t181873_ok,t181874_ok]
  decide +kernel
def t148525 : CertTree := (.conflictDup 0 3 7 10)
theorem t148525_ok : checkTreeNode 11 72 11 [6,2,9,0,1,0,5,10,3,4] [] [] t148525 = true := by
  decide +kernel
def t148524 : CertTree := (.conflictDup 1 3 4 6)
theorem t148524_ok : checkTreeNode 11 72 11 [6,2,9,0,1,10,5,0,3,4] [] [] t148524 = true := by
  decide +kernel
def t148523 : CertTree := (.conflictDup 1 3 3 5)
theorem t148523_ok : checkTreeNode 11 72 11 [6,2,9,10,1,0,5,0,3,4] [] [] t148523 = true := by
  decide +kernel
def t148522 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148522_ok : checkTreeNode 11 72 11 [6,2,9,0,1,0,5,0,3,4] [10] [] t148522 = true := by
  decide +kernel
def t148521 : CertTree := (.branch false t181867 [(3,t181868),(5,t181869),(7,t181870)])
theorem t148521_ok : checkTreeNode 11 72 11 [5,2,8,0,1,0,4,0,3,6] [] [] t148521 = true := by
  dsimp only [t148521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181867_ok,t181868_ok,t181869_ok,t181870_ok]
  decide +kernel
def t148520 : CertTree := (.conflictDup 5 7 7 10)
theorem t148520_ok : checkTreeNode 11 72 11 [4,2,0,0,1,10,7,9,3,5] [] [] t148520 = true := by
  decide +kernel
def t148519 : CertTree := (.advance 3 5 t181866)
theorem t148519_ok : checkTreeNode 11 72 11 [4,2,0,10,1,0,7,9,3,5] [] [] t148519 = true := by
  dsimp only [t148519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181866_ok]
  decide +kernel
def t148518 : CertTree := (.conflictDup 1 3 7 9)
theorem t148518_ok : checkTreeNode 11 72 11 [4,2,10,0,1,0,7,9,3,5] [] [] t148518 = true := by
  decide +kernel
def t148517 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148517_ok : checkTreeNode 11 72 11 [4,2,0,0,1,0,7,9,3,5] [10] [] t148517 = true := by
  decide +kernel
def t148516 : CertTree := (.branch false t181862 [(2,t181863),(3,t181864),(7,t181865)])
theorem t148516_ok : checkTreeNode 11 72 11 [4,2,0,0,1,9,7,0,3,5] [] [] t148516 = true := by
  dsimp only [t148516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181862_ok,t181863_ok,t181864_ok,t181865_ok]
  decide +kernel
def t148515 : CertTree := (.branch false t181858 [(2,t181859),(5,t181860),(7,t181861)])
theorem t148515_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,7,0,3,5] [] [] t148515 = true := by
  dsimp only [t148515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181858_ok,t181859_ok,t181860_ok,t181861_ok]
  decide +kernel
def t148514 : CertTree := (.advance 1 3 t181857)
theorem t148514_ok : checkTreeNode 11 72 11 [4,2,9,0,1,0,7,10,3,5] [] [] t148514 = true := by
  dsimp only [t148514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181857_ok]
  decide +kernel
def t148513 : CertTree := (.conflictDup 1 3 4 6)
theorem t148513_ok : checkTreeNode 11 72 11 [4,2,9,0,1,10,7,0,3,5] [] [] t148513 = true := by
  decide +kernel
def t148512 : CertTree := (.conflictDup 1 3 3 5)
theorem t148512_ok : checkTreeNode 11 72 11 [4,2,9,10,1,0,7,0,3,5] [] [] t148512 = true := by
  decide +kernel
def t148511 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148511_ok : checkTreeNode 11 72 11 [4,2,9,0,1,0,7,0,3,5] [10] [] t148511 = true := by
  decide +kernel
def t148510 : CertTree := (.conflictDup 0 3 7 9)
theorem t148510_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,5,10,3,8] [] [] t148510 = true := by
  decide +kernel
def t148509 : CertTree := (.conflictDup 4 6 8 10)
theorem t148509_ok : checkTreeNode 11 72 11 [4,2,7,0,1,10,5,0,3,8] [] [] t148509 = true := by
  decide +kernel
def t148508 : CertTree := (.conflictDup 3 5 8 10)
theorem t148508_ok : checkTreeNode 11 72 11 [4,2,7,10,1,0,5,0,3,8] [] [] t148508 = true := by
  decide +kernel
def t148507 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148507_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,5,0,3,8] [10] [] t148507 = true := by
  decide +kernel
def t109203 : CertTree := (.branch false t148528 [(2,t148529),(3,t148530),(5,t148531)])
theorem t109203_ok : checkTreeNode 11 72 10 [6,2,0,0,1,0,5,9,3,4] [] [] t109203 = true := by
  dsimp only [t109203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148528_ok,t148529_ok,t148530_ok,t148531_ok]
  decide +kernel
def t109202 : CertTree := (.advance 4 6 t148527)
theorem t109202_ok : checkTreeNode 11 72 10 [6,2,0,0,1,9,5,0,3,4] [] [] t109202 = true := by
  dsimp only [t109202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148527_ok]
  decide +kernel
def t109201 : CertTree := (.advance 3 5 t148526)
theorem t109201_ok : checkTreeNode 11 72 10 [6,2,0,9,1,0,5,0,3,4] [] [] t109201 = true := by
  dsimp only [t109201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148526_ok]
  decide +kernel
def t109200 : CertTree := (.branch false t148522 [(3,t148523),(5,t148524),(7,t148525)])
theorem t109200_ok : checkTreeNode 11 72 10 [6,2,9,0,1,0,5,0,3,4] [] [] t109200 = true := by
  dsimp only [t109200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148522_ok,t148523_ok,t148524_ok,t148525_ok]
  decide +kernel
def t109199 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109199_ok : checkTreeNode 11 72 10 [6,2,0,0,1,0,5,0,3,4] [9] [] t109199 = true := by
  decide +kernel
def t109198 : CertTree := (.advance 1 3 t148521)
theorem t109198_ok : checkTreeNode 11 72 10 [5,2,8,0,1,0,4,0,3,6] [] [] t109198 = true := by
  dsimp only [t109198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148521_ok]
  decide +kernel
def t109197 : CertTree := (.branch false t148517 [(2,t148518),(3,t148519),(5,t148520)])
theorem t109197_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,9,3,5] [] [] t109197 = true := by
  dsimp only [t109197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148517_ok,t148518_ok,t148519_ok,t148520_ok]
  decide +kernel
def t109196 : CertTree := (.advance 4 6 t148516)
theorem t109196_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,7,0,3,5] [] [] t109196 = true := by
  dsimp only [t109196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148516_ok]
  decide +kernel
def t109195 : CertTree := (.advance 3 5 t148515)
theorem t109195_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,7,0,3,5] [] [] t109195 = true := by
  dsimp only [t109195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148515_ok]
  decide +kernel
def t109194 : CertTree := (.branch false t148511 [(3,t148512),(5,t148513),(7,t148514)])
theorem t109194_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,7,0,3,5] [] [] t109194 = true := by
  dsimp only [t109194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148511_ok,t148512_ok,t148513_ok,t148514_ok]
  decide +kernel
def t109193 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109193_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,0,3,5] [9] [] t109193 = true := by
  decide +kernel
def t109192 : CertTree := (.conflictDup 4 6 8 10)
theorem t109192_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,5,8,3,7] [] [] t109192 = true := by
  decide +kernel
def t109191 : CertTree := (.conflictDup 3 5 8 10)
theorem t109191_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,5,8,3,7] [] [] t109191 = true := by
  decide +kernel
def t109190 : CertTree := (.conflictDup 1 3 7 9)
theorem t109190_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,5,8,3,7] [] [] t109190 = true := by
  decide +kernel
def t109189 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109189_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,5,8,3,7] [9] [] t109189 = true := by
  decide +kernel
def t109188 : CertTree := (.branch false t148507 [(3,t148508),(5,t148509),(7,t148510)])
theorem t109188_ok : checkTreeNode 11 72 10 [4,2,7,0,1,0,5,0,3,8] [] [] t109188 = true := by
  dsimp only [t109188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148507_ok,t148508_ok,t148509_ok,t148510_ok]
  decide +kernel
def t69604 : CertTree := (.branch false t109199 [(2,t109200),(3,t109201),(5,t109202),(7,t109203)])
theorem t69604_ok : checkTreeNode 11 72 9 [6,2,0,0,1,0,5,0,3,4] [] [] t69604 = true := by
  dsimp only [t69604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109199_ok,t109200_ok,t109201_ok,t109202_ok,t109203_ok]
  decide +kernel
def t69603 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t69603_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,8,3,6] [] [] t69603 = true := by
  decide +kernel
def t69602 : CertTree := (.conflictDup 4 6 8 10)
theorem t69602_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,4,0,3,6] [] [] t69602 = true := by
  decide +kernel
def t69601 : CertTree := (.conflictDup 3 5 8 10)
theorem t69601_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,4,0,3,6] [] [] t69601 = true := by
  decide +kernel
def t69600 : CertTree := (.advance 8 10 t109198)
theorem t69600_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,4,0,3,6] [] [] t69600 = true := by
  dsimp only [t69600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109198_ok]
  decide +kernel
def t69599 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69599_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,4,0,3,6] [8] [] t69599 = true := by
  decide +kernel
def t69598 : CertTree := (.branch false t109193 [(2,t109194),(3,t109195),(5,t109196),(7,t109197)])
theorem t69598_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,0,3,5] [] [] t69598 = true := by
  dsimp only [t69598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109193_ok,t109194_ok,t109195_ok,t109196_ok,t109197_ok]
  decide +kernel
def t69597 : CertTree := (.branch false t109189 [(2,t109190),(3,t109191),(5,t109192)])
theorem t69597_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,8,3,7] [] [] t69597 = true := by
  dsimp only [t69597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109189_ok,t109190_ok,t109191_ok,t109192_ok]
  decide +kernel
def t69596 : CertTree := (.dual 9999 [(294,p 0x2a520e29061482913c718830c2),(294,p 0x2a520e290614828f34618828c2),(883,p 0x990838b1c318818c2)] [])
theorem t69596_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,5,0,3,7] [] [] t69596 = true := by
  decide +kernel
def t69595 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69595_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,5,0,3,7] [] [] t69595 = true := by
  decide +kernel
def t69594 : CertTree := (.conflictDup 1 3 8 10)
theorem t69594_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,5,0,3,7] [] [] t69594 = true := by
  decide +kernel
def t69593 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69593_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,0,3,7] [8] [] t69593 = true := by
  decide +kernel
def t69592 : CertTree := (.advance 1 3 t109188)
theorem t69592_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,0,3,8] [] [] t69592 = true := by
  dsimp only [t69592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109188_ok]
  decide +kernel
def t69591 : CertTree := (.conflictDup 0 3 6 8)
theorem t69591_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,8,3,0] [] [] t69591 = true := by
  decide +kernel
def t69590 : CertTree := (.conflictDup 0 3 5 7)
theorem t69590_ok : checkTreeNode 11 72 9 [4,2,7,0,1,8,5,0,3,0] [] [] t69590 = true := by
  decide +kernel
def t69589 : CertTree := (.conflictDup 1 3 3 5)
theorem t69589_ok : checkTreeNode 11 72 9 [4,2,7,8,1,0,5,0,3,0] [] [] t69589 = true := by
  decide +kernel
def t69588 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t69588_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,0,3,0] [8] [] t69588 = true := by
  decide +kernel
def t37716 : CertTree := (.advance 0 2 t69604)
theorem t37716_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,5,0,3,4] [] [] t37716 = true := by
  dsimp only [t37716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69604_ok]
  decide +kernel
def t37715 : CertTree := (.branch false t69599 [(2,t69600),(3,t69601),(5,t69602),(7,t69603)])
theorem t37715_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,4,0,3,6] [] [] t37715 = true := by
  dsimp only [t37715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69599_ok,t69600_ok,t69601_ok,t69602_ok,t69603_ok]
  decide +kernel
def t37714 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37714_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,7,3,5] [] [] t37714 = true := by
  decide +kernel
def t37713 : CertTree := (.advance 8 10 t69598)
theorem t37713_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,7,0,3,5] [] [] t37713 = true := by
  dsimp only [t37713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69598_ok]
  decide +kernel
def t37712 : CertTree := (.conflictDup 4 6 8 10)
theorem t37712_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,0,0,3,5] [] [] t37712 = true := by
  decide +kernel
def t37711 : CertTree := (.conflictDup 3 5 8 10)
theorem t37711_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,0,0,3,5] [] [] t37711 = true := by
  decide +kernel
def t37710 : CertTree := (.dual 2 [(1,p 0x4cf3463142908),(1,p 0x39ce)] [])
theorem t37710_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,0,0,3,5] [] [] t37710 = true := by
  decide +kernel
def t37709 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37709_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,0,3,5] [7] [] t37709 = true := by
  decide +kernel
def t37708 : CertTree := (.branch false t69593 [(2,t69594),(3,t69595),(5,t69596),(7,t69597)])
theorem t37708_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,0,3,7] [] [] t37708 = true := by
  dsimp only [t37708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69593_ok,t69594_ok,t69595_ok,t69596_ok,t69597_ok]
  decide +kernel
def t37707 : CertTree := (.dual 10001 [(714,p 0x15294914a40a51c992628f2c518828c2),(715,p 0x15294914a40a51c78e628b2c318818c2)] [])
theorem t37707_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,7,3,0] [] [] t37707 = true := by
  decide +kernel
def t37706 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37706_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,5,0,3,0] [] [] t37706 = true := by
  decide +kernel
def t37705 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37705_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,5,0,3,0] [] [] t37705 = true := by
  decide +kernel
def t37704 : CertTree := (.branch false t69588 [(3,t69589),(5,t69590),(7,t69591),(9,t69592)])
theorem t37704_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,5,0,3,0] [] [] t37704 = true := by
  dsimp only [t37704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69588_ok,t69589_ok,t69590_ok,t69591_ok,t69592_ok]
  decide +kernel
def t37703 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37703_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,0,3,0] [7] [] t37703 = true := by
  decide +kernel
def t17727 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17727_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,5,6,3,4] [] [] t17727 = true := by
  decide +kernel
def t17726 : CertTree := (.conflictDup 4 6 8 10)
theorem t17726_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,5,0,3,4] [] [] t17726 = true := by
  decide +kernel
def t17725 : CertTree := (.conflictDup 3 5 8 10)
theorem t17725_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,5,0,3,4] [] [] t17725 = true := by
  decide +kernel
def t17724 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t17724_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,5,0,3,4] [] [] t17724 = true := by
  decide +kernel
def t17723 : CertTree := (.advance 8 10 t37716)
theorem t17723_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,5,0,3,4] [] [] t17723 = true := by
  dsimp only [t17723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37716_ok]
  decide +kernel
def t17722 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17722_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,5,0,3,4] [6] [] t17722 = true := by
  decide +kernel
def t17721 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17721_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,4,6,3,5] [] [] t17721 = true := by
  decide +kernel
def t17720 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t17720_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,4,0,3,5] [] [] t17720 = true := by
  decide +kernel
def t17719 : CertTree := (.dual 10004 [(581,p 0x54a41ca90628731068a310b),(466,p 0x54a41c88e628731058a310b),(348,p 0x21080c6305),(582,p 0x108405),(349,p 0x5)] [])
theorem t17719_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,4,0,3,5] [] [] t17719 = true := by
  decide +kernel
def t17718 : CertTree := (.conflictDup 1 3 8 10)
theorem t17718_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,4,0,3,5] [] [] t17718 = true := by
  decide +kernel
def t17717 : CertTree := (.conflictDup 0 2 8 10)
theorem t17717_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,4,0,3,5] [] [] t17717 = true := by
  decide +kernel
def t17716 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17716_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,4,0,3,5] [6] [] t17716 = true := by
  decide +kernel
def t17715 : CertTree := (.advance 0 2 t37715)
theorem t17715_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,0,3,6] [] [] t17715 = true := by
  dsimp only [t17715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37715_ok]
  decide +kernel
def t17714 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17714_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,6,3,0] [] [] t17714 = true := by
  decide +kernel
def t17713 : CertTree := (.conflictDup 0 2 4 6)
theorem t17713_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,4,0,3,0] [] [] t17713 = true := by
  decide +kernel
def t17712 : CertTree := (.conflictDup 0 2 3 5)
theorem t17712_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,4,0,3,0] [] [] t17712 = true := by
  decide +kernel
def t17711 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908),(2,p 0x5294)] [])
theorem t17711_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,4,0,3,0] [] [] t17711 = true := by
  decide +kernel
def t17710 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17710_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,4,0,3,0] [6] [] t17710 = true := by
  decide +kernel
def t17709 : CertTree := (.branch false t37709 [(2,t37710),(3,t37711),(5,t37712),(6,t37713),(7,t37714)])
theorem t17709_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,0,0,3,5] [] [] t17709 = true := by
  dsimp only [t17709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37709_ok,t37710_ok,t37711_ok,t37712_ok,t37713_ok,t37714_ok]
  decide +kernel
def t17708 : CertTree := (.branch false t37703 [(2,t37704),(3,t37705),(5,t37706),(7,t37707),(9,t37708)])
theorem t17708_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,5,0,3,0] [] [] t17708 = true := by
  dsimp only [t17708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37703_ok,t37704_ok,t37705_ok,t37706_ok,t37707_ok,t37708_ok]
  decide +kernel
def t6313 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t6313_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,5,3,4] [] [] t6313 = true := by
  decide +kernel
def t6312 : CertTree := (.branch false t17722 [(0,t17723),(2,t17724),(3,t17725),(5,t17726),(7,t17727)])
theorem t6312_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,5,0,3,4] [] [] t6312 = true := by
  dsimp only [t6312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17722_ok,t17723_ok,t17724_ok,t17725_ok,t17726_ok,t17727_ok]
  decide +kernel
def t6311 : CertTree := (.dual 9999 [(571,p 0xaaa51cc28e51e68c310d),(858,p 0xa9e39cc1ce51a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t6311_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,0,0,3,4] [] [] t6311 = true := by
  decide +kernel
def t6310 : CertTree := (.dual 10000 [(303,p 0xaaaa94628931068c310d),(909,p 0xaaa78e628631058a3107),(101,p 0x14840d18c50c6205),(5253,p 0x3)] [])
theorem t6310_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,0,0,3,4] [] [] t6310 = true := by
  decide +kernel
def t6309 : CertTree := (.conflictDup 1 3 8 10)
theorem t6309_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,0,0,3,4] [] [] t6309 = true := by
  decide +kernel
def t6308 : CertTree := (.conflictDup 0 2 8 10)
theorem t6308_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,0,0,3,4] [] [] t6308 = true := by
  decide +kernel
def t6307 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t6307_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,0,3,4] [5] [] t6307 = true := by
  decide +kernel
def t6306 : CertTree := (.branch false t17716 [(0,t17717),(2,t17718),(3,t17719),(5,t17720),(7,t17721)])
theorem t6306_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,0,3,5] [] [] t6306 = true := by
  dsimp only [t6306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17716_ok,t17717_ok,t17718_ok,t17719_ok,t17720_ok,t17721_ok]
  decide +kernel
def t6305 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6305_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,5,3,0] [] [] t6305 = true := by
  decide +kernel
def t6304 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6304_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,4,0,3,0] [] [] t6304 = true := by
  decide +kernel
def t6303 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6303_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,4,0,3,0] [] [] t6303 = true := by
  decide +kernel
def t6302 : CertTree := (.dual 10001 [(667,p 0x2a529254a41c890628d14830a410b),(666,p 0x2a529254941c78e628b14830a4107),(1334,p 0xa94a48842068c6287),(666,p 0x14a503)] [])
theorem t6302_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,4,0,3,0] [] [] t6302 = true := by
  decide +kernel
def t6301 : CertTree := (.branch false t17710 [(2,t17711),(3,t17712),(5,t17713),(7,t17714),(9,t17715)])
theorem t6301_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,4,0,3,0] [] [] t6301 = true := by
  dsimp only [t6301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17710_ok,t17711_ok,t17712_ok,t17713_ok,t17714_ok,t17715_ok]
  decide +kernel
def t6300 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6300_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,4,0,3,0] [5] [] t6300 = true := by
  decide +kernel
def t6299 : CertTree := (.advance 0 2 t17709)
theorem t6299_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,0,3,5] [] [] t6299 = true := by
  dsimp only [t6299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17709_ok]
  decide +kernel
def t6298 : CertTree := (.dual 10003 [(213,p 0x2a529229482a992628f34618828c2),(213,p 0x2a529229482a992628d2c518828c2),(212,p 0x2a529229482268c628b1c318818c2),(2553,p 0x15294914a41134631458e18c4)] [])
theorem t6298_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,5,3,0] [] [] t6298 = true := by
  decide +kernel
def t6297 : CertTree := (.advance 0 2 t17708)
theorem t6297_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,5,0,3,0] [] [] t6297 = true := by
  dsimp only [t6297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17708_ok]
  decide +kernel
def t6296 : CertTree := (.conflictDup 0 2 4 6)
theorem t6296_ok : checkTreeNode 11 72 6 [4,2,0,0,1,5,0,0,3,0] [] [] t6296 = true := by
  decide +kernel
def t6295 : CertTree := (.conflictDup 0 2 3 5)
theorem t6295_ok : checkTreeNode 11 72 6 [4,2,0,5,1,0,0,0,3,0] [] [] t6295 = true := by
  decide +kernel
def t6294 : CertTree := (.dual 10001 [(667,p 0x2a529255544831468a41852082902),(666,p 0x1529492a99e398a2c520c2904),(1334,p 0x1529492279a318a),(666,p 0x5294)] [])
theorem t6294_ok : checkTreeNode 11 72 6 [4,2,5,0,1,0,0,0,3,0] [] [] t6294 = true := by
  decide +kernel
def t6293 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t6293_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,0,3,0] [5] [] t6293 = true := by
  decide +kernel
def t1764 : CertTree := (.branch false t6307 [(0,t6308),(2,t6309),(3,t6310),(5,t6311),(6,t6312),(7,t6313)])
theorem t1764_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,0,3,4] [] [] t1764 = true := by
  dsimp only [t1764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6307_ok,t6308_ok,t6309_ok,t6310_ok,t6311_ok,t6312_ok,t6313_ok]
  decide +kernel
def t1763 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1763_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,4,3,0] [] [] t1763 = true := by
  decide +kernel
def t1762 : CertTree := (.branch false t6300 [(0,t6301),(2,t6302),(3,t6303),(5,t6304),(7,t6305),(9,t6306)])
theorem t1762_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,4,0,3,0] [] [] t1762 = true := by
  dsimp only [t1762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6300_ok,t6301_ok,t6302_ok,t6303_ok,t6304_ok,t6305_ok,t6306_ok]
  decide +kernel
def t1761 : CertTree := (.dual 2 [(1,p 0x2a52924cf1ce6163863105)] [])
theorem t1761_ok : checkTreeNode 11 72 5 [0,2,0,0,1,4,0,0,3,0] [] [] t1761 = true := by
  decide +kernel
def t1760 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1760_ok : checkTreeNode 11 72 5 [0,2,0,4,1,0,0,0,3,0] [] [] t1760 = true := by
  decide +kernel
def t1759 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t1759_ok : checkTreeNode 11 72 5 [0,2,4,0,1,0,0,0,3,0] [] [] t1759 = true := by
  decide +kernel
def t1758 : CertTree := (.branch false t6293 [(2,t6294),(3,t6295),(5,t6296),(6,t6297),(7,t6298),(9,t6299)])
theorem t1758_ok : checkTreeNode 11 72 5 [4,2,0,0,1,0,0,0,3,0] [] [] t1758 = true := by
  dsimp only [t1758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6293_ok,t6294_ok,t6295_ok,t6296_ok,t6297_ok,t6298_ok,t6299_ok]
  decide +kernel
def t1757 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e68a310b),(2,p 0xa94a4955511cc51a5883109),(2,p 0xa94a4953cf18c5163863107),(1,p 0xa94a48f18c6084205),(9,p 0x14a503)] [])
theorem t1757_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,0,3,0] [4] [] t1757 = true := by
  decide +kernel
def t342 : CertTree := (.dual 10000 [(714,p 0xaaaaaa51cc28e51e390634d),(715,p 0xaaa4a101c7),(3571,p 0x14a503)] [])
theorem t342_ok : checkTreeNode 11 72 4 [0,0,2,0,1,3,0,0,0,0] [] [] t342 = true := by
  decide +kernel
def t341 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628731031862cb),(2,p 0x5555554473143188249),(2,p 0x2aaaa79e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t341_ok : checkTreeNode 11 72 4 [0,0,2,3,1,0,0,0,0,0] [] [] t341 = true := by
  decide +kernel
def t340 : CertTree := (.dual 10001 [(667,p 0xaaaaaa890628d14830a410b),(666,p 0xaaaaa678e628b14830a4107),(1334,p 0xaaa89e68c6287),(666,p 0x14a503)] [])
theorem t340_ok : checkTreeNode 11 72 4 [0,3,2,0,1,0,0,0,0,0] [] [] t340 = true := by
  decide +kernel
def t338 : CertTree := (.dual 30 [(1,p 0x1555555520c51e31062cb),(2,p 0x155555511cc51a2906249),(2,p 0x55554f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t338_ok : checkTreeNode 11 72 4 [0,0,2,0,1,0,0,0,0,0] [3] [] t338 = true := by
  decide +kernel
def t336 : CertTree := (.branch false t1757 [(0,t1758),(2,t1759),(3,t1760),(5,t1761),(6,t1762),(7,t1763),(9,t1764)])
theorem t336_ok : checkTreeNode 11 72 4 [0,2,0,0,1,0,0,0,3,0] [] [] t336 = true := by
  dsimp only [t336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1757_ok,t1758_ok,t1759_ok,t1760_ok,t1761_ok,t1762_ok,t1763_ok,t1764_ok]
  decide +kernel
end Pure11L72
