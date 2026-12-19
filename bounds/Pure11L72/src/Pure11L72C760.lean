import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230443 : CertTree := (.conflictDup 0 3 6 9)
theorem t230443_ok : checkTreeNode 11 72 19 [1,4,18,12,3,7,6,8,9,2] [] [] t230443 = true := by
  decide +kernel
def t230442 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230442_ok : checkTreeNode 11 72 19 [1,4,0,12,3,7,6,8,9,2] [18] [] t230442 = true := by
  decide +kernel
def t230072 : CertTree := (.branch false t230442 [(2,t230443)])
theorem t230072_ok : checkTreeNode 11 72 18 [1,4,0,12,3,7,6,8,9,2] [] [] t230072 = true := by
  dsimp only [t230072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230442_ok,t230443_ok]
  decide +kernel
def t230071 : CertTree := (.conflictDup 1 3 7 9)
theorem t230071_ok : checkTreeNode 11 72 18 [1,4,17,8,3,7,6,9,12,2] [] [] t230071 = true := by
  decide +kernel
def t230070 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230070_ok : checkTreeNode 11 72 18 [1,4,0,8,3,7,6,9,12,2] [17] [] t230070 = true := by
  decide +kernel
def t229157 : CertTree := (.advance 7 9 t230072)
theorem t229157_ok : checkTreeNode 11 72 17 [1,4,0,12,3,7,6,8,9,2] [] [] t229157 = true := by
  dsimp only [t229157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230072_ok]
  decide +kernel
def t229156 : CertTree := (.branch false t230070 [(2,t230071)])
theorem t229156_ok : checkTreeNode 11 72 17 [1,4,0,8,3,7,6,9,12,2] [] [] t229156 = true := by
  dsimp only [t229156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230070_ok,t230071_ok]
  decide +kernel
def t229155 : CertTree := (.conflictDup 2 4 6 9)
theorem t229155_ok : checkTreeNode 11 72 17 [1,4,16,7,3,12,6,8,9,2] [13] [] t229155 = true := by
  decide +kernel
def t229154 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229154_ok : checkTreeNode 11 72 17 [1,4,0,7,3,12,6,8,9,2] [16,13] [] t229154 = true := by
  decide +kernel
def t227026 : CertTree := (.conflictDup 1 3 7 9)
theorem t227026_ok : checkTreeNode 11 72 16 [1,4,15,10,3,11,6,12,7,2] [8] [] t227026 = true := by
  decide +kernel
def t227025 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227025_ok : checkTreeNode 11 72 16 [1,4,0,10,3,11,6,12,7,2] [15,8] [] t227025 = true := by
  decide +kernel
def t227024 : CertTree := (.advance 4 7 t229157)
theorem t227024_ok : checkTreeNode 11 72 16 [1,4,0,12,3,7,6,8,9,2] [] [] t227024 = true := by
  dsimp only [t227024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229157_ok]
  decide +kernel
def t227023 : CertTree := (.advance 4 7 t229156)
theorem t227023_ok : checkTreeNode 11 72 16 [1,4,0,8,3,7,6,9,12,2] [] [] t227023 = true := by
  dsimp only [t227023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229156_ok]
  decide +kernel
def t227022 : CertTree := (.branch false t229154 [(2,t229155)])
theorem t227022_ok : checkTreeNode 11 72 16 [1,4,0,7,3,12,6,8,9,2] [13] [] t227022 = true := by
  dsimp only [t227022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229154_ok,t229155_ok]
  decide +kernel
def t222968 : CertTree := (.conflictDup 3 6 7 9)
theorem t222968_ok : checkTreeNode 11 72 15 [1,4,0,8,3,10,6,14,7,2] [12] [] t222968 = true := by
  decide +kernel
def t222967 : CertTree := (.conflictDup 0 3 4 7)
theorem t222967_ok : checkTreeNode 11 72 15 [1,4,14,8,3,10,6,0,7,2] [12] [] t222967 = true := by
  decide +kernel
def t222966 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222966_ok : checkTreeNode 11 72 15 [1,4,0,8,3,10,6,0,7,2] [14,12] [] t222966 = true := by
  decide +kernel
def t222965 : CertTree := (.conflictDup 2 4 7 10)
theorem t222965_ok : checkTreeNode 11 72 15 [1,4,14,8,3,12,6,13,7,2] [10] [] t222965 = true := by
  decide +kernel
def t222964 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222964_ok : checkTreeNode 11 72 15 [1,4,0,8,3,12,6,13,7,2] [14,10] [] t222964 = true := by
  decide +kernel
def t222963 : CertTree := (.branch false t227025 [(2,t227026)])
theorem t222963_ok : checkTreeNode 11 72 15 [1,4,0,10,3,11,6,12,7,2] [8] [] t222963 = true := by
  dsimp only [t222963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227025_ok,t227026_ok]
  decide +kernel
def t222962 : CertTree := (.conflictDup 4 6 7 10)
theorem t222962_ok : checkTreeNode 11 72 15 [1,4,0,9,3,14,6,7,8,2] [11] [] t222962 = true := by
  decide +kernel
def t222961 : CertTree := (.conflictDup 2 4 6 10)
theorem t222961_ok : checkTreeNode 11 72 15 [1,4,14,9,3,0,6,7,8,2] [11] [] t222961 = true := by
  decide +kernel
def t222960 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t222960_ok : checkTreeNode 11 72 15 [1,4,0,9,3,0,6,7,8,2] [14,11] [] t222960 = true := by
  decide +kernel
def t222959 : CertTree := (.advance 3 5 t227024)
theorem t222959_ok : checkTreeNode 11 72 15 [1,4,0,12,3,7,6,8,9,2] [] [] t222959 = true := by
  dsimp only [t222959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227024_ok]
  decide +kernel
def t222958 : CertTree := (.advance 6 8 t227023)
theorem t222958_ok : checkTreeNode 11 72 15 [1,4,0,8,3,7,6,9,12,2] [] [] t222958 = true := by
  dsimp only [t222958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227023_ok]
  decide +kernel
def t222957 : CertTree := (.advance 4 6 t227022)
theorem t222957_ok : checkTreeNode 11 72 15 [1,4,0,7,3,12,6,8,9,2] [13] [] t222957 = true := by
  dsimp only [t222957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227022_ok]
  decide +kernel
def t222956 : CertTree := (.conflictDup 4 6 7 9)
theorem t222956_ok : checkTreeNode 11 72 15 [1,4,7,0,3,14,6,9,8,2] [13] [] t222956 = true := by
  decide +kernel
def t222955 : CertTree := (.conflictDup 3 5 7 9)
theorem t222955_ok : checkTreeNode 11 72 15 [1,4,7,14,3,0,6,9,8,2] [13] [] t222955 = true := by
  decide +kernel
def t222954 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t222954_ok : checkTreeNode 11 72 15 [1,4,7,0,3,0,6,9,8,2] [14,13] [] t222954 = true := by
  decide +kernel
def t213487 : CertTree := (.conflictDup 5 7 7 10)
theorem t213487_ok : checkTreeNode 11 72 14 [1,4,0,8,3,13,6,10,7,2] [12] [] t213487 = true := by
  decide +kernel
def t213486 : CertTree := (.conflictDup 1 3 7 9)
theorem t213486_ok : checkTreeNode 11 72 14 [1,4,13,8,3,0,6,10,7,2] [12] [] t213486 = true := by
  decide +kernel
def t213485 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213485_ok : checkTreeNode 11 72 14 [1,4,0,8,3,0,6,10,7,2] [13,12] [] t213485 = true := by
  decide +kernel
def t213484 : CertTree := (.branch false t222966 [(2,t222967),(7,t222968)])
theorem t213484_ok : checkTreeNode 11 72 14 [1,4,0,8,3,10,6,0,7,2] [12] [] t213484 = true := by
  dsimp only [t213484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222966_ok,t222967_ok,t222968_ok]
  decide +kernel
def t213483 : CertTree := (.conflictDup 5 7 7 9)
theorem t213483_ok : checkTreeNode 11 72 14 [1,4,0,8,3,13,6,12,7,2] [10] [] t213483 = true := by
  decide +kernel
def t213482 : CertTree := (.conflictDup 2 4 7 10)
theorem t213482_ok : checkTreeNode 11 72 14 [1,4,13,8,3,0,6,12,7,2] [10] [] t213482 = true := by
  decide +kernel
def t213481 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213481_ok : checkTreeNode 11 72 14 [1,4,0,8,3,0,6,12,7,2] [13,10] [] t213481 = true := by
  decide +kernel
def t213480 : CertTree := (.branch false t222964 [(2,t222965)])
theorem t213480_ok : checkTreeNode 11 72 14 [1,4,0,8,3,12,6,13,7,2] [10] [] t213480 = true := by
  dsimp only [t213480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222964_ok,t222965_ok]
  decide +kernel
def t213479 : CertTree := (.conflictDup 0 3 5 7)
theorem t213479_ok : checkTreeNode 11 72 14 [1,4,13,8,3,12,6,0,7,2] [10] [] t213479 = true := by
  decide +kernel
def t213478 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213478_ok : checkTreeNode 11 72 14 [1,4,0,8,3,12,6,0,7,2] [13,10] [] t213478 = true := by
  decide +kernel
def t213477 : CertTree := (.advance 4 6 t222963)
theorem t213477_ok : checkTreeNode 11 72 14 [1,4,0,10,3,11,6,12,7,2] [8] [] t213477 = true := by
  dsimp only [t213477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222963_ok]
  decide +kernel
def t213476 : CertTree := (.branch false t222960 [(2,t222961),(5,t222962)])
theorem t213476_ok : checkTreeNode 11 72 14 [1,4,0,9,3,0,6,7,8,2] [11] [] t213476 = true := by
  dsimp only [t213476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222960_ok,t222961_ok,t222962_ok]
  decide +kernel
def t213475 : CertTree := (.advance 6 8 t222959)
theorem t213475_ok : checkTreeNode 11 72 14 [1,4,0,12,3,7,6,8,9,2] [] [] t213475 = true := by
  dsimp only [t213475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222959_ok]
  decide +kernel
def t213474 : CertTree := (.advance 8 10 t222958)
theorem t213474_ok : checkTreeNode 11 72 14 [1,4,0,8,3,7,6,9,12,2] [] [] t213474 = true := by
  dsimp only [t213474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222958_ok]
  decide +kernel
def t213473 : CertTree := (.conflictDup 1 3 7 9)
theorem t213473_ok : checkTreeNode 11 72 14 [1,4,13,7,3,12,6,8,9,2] [] [] t213473 = true := by
  decide +kernel
def t213472 : CertTree := (.advance 6 8 t222957)
theorem t213472_ok : checkTreeNode 11 72 14 [1,4,0,7,3,12,6,8,9,2] [13] [] t213472 = true := by
  dsimp only [t213472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222957_ok]
  decide +kernel
def t213471 : CertTree := (.conflictDup 5 7 7 10)
theorem t213471_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,6,8,9,2] [12] [] t213471 = true := by
  decide +kernel
def t213470 : CertTree := (.conflictDup 1 3 7 9)
theorem t213470_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,6,8,9,2] [12] [] t213470 = true := by
  decide +kernel
def t213469 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213469_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,6,8,9,2] [13,12] [] t213469 = true := by
  decide +kernel
def t213468 : CertTree := (.conflictDup 5 7 7 10)
theorem t213468_ok : checkTreeNode 11 72 14 [1,4,7,0,3,13,6,9,8,2] [] [] t213468 = true := by
  decide +kernel
def t213467 : CertTree := (.conflictDup 0 4 6 10)
theorem t213467_ok : checkTreeNode 11 72 14 [1,4,7,13,3,0,6,9,8,2] [] [] t213467 = true := by
  decide +kernel
def t213466 : CertTree := (.branch false t222954 [(3,t222955),(5,t222956)])
theorem t213466_ok : checkTreeNode 11 72 14 [1,4,7,0,3,0,6,9,8,2] [13] [] t213466 = true := by
  dsimp only [t213466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222954_ok,t222955_ok,t222956_ok]
  decide +kernel
def t194626 : CertTree := (.conflictDup 4 6 7 9)
theorem t194626_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,6,8,7,2] [11] [] t194626 = true := by
  decide +kernel
def t194625 : CertTree := (.conflictDup 0 3 7 10)
theorem t194625_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,6,8,7,2] [11] [] t194625 = true := by
  decide +kernel
def t194624 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194624_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,6,8,7,2] [12,11] [] t194624 = true := by
  decide +kernel
def t194623 : CertTree := (.conflictDup 3 6 7 10)
theorem t194623_ok : checkTreeNode 11 72 13 [1,4,0,10,3,8,6,12,7,2] [] [] t194623 = true := by
  decide +kernel
def t194622 : CertTree := (.conflictDup 0 3 4 7)
theorem t194622_ok : checkTreeNode 11 72 13 [1,4,12,10,3,8,6,0,7,2] [] [] t194622 = true := by
  decide +kernel
def t194621 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t194621_ok : checkTreeNode 11 72 13 [1,4,0,10,3,8,6,0,7,2] [12] [] t194621 = true := by
  decide +kernel
def t194620 : CertTree := (.conflictDup 3 6 6 9)
theorem t194620_ok : checkTreeNode 11 72 13 [1,4,0,8,3,12,6,10,7,2] [] [] t194620 = true := by
  decide +kernel
def t194619 : CertTree := (.conflictDup 0 3 7 9)
theorem t194619_ok : checkTreeNode 11 72 13 [1,4,12,8,3,0,6,10,7,2] [] [] t194619 = true := by
  decide +kernel
def t194618 : CertTree := (.branch false t213485 [(2,t213486),(5,t213487)])
theorem t194618_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,6,10,7,2] [12] [] t194618 = true := by
  dsimp only [t194618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213485_ok,t213486_ok,t213487_ok]
  decide +kernel
def t194617 : CertTree := (.conflictDup 3 6 7 10)
theorem t194617_ok : checkTreeNode 11 72 13 [1,4,0,8,3,10,6,12,7,2] [] [] t194617 = true := by
  decide +kernel
def t194616 : CertTree := (.conflictDup 1 3 5 7)
theorem t194616_ok : checkTreeNode 11 72 13 [1,4,12,8,3,10,6,0,7,2] [] [] t194616 = true := by
  decide +kernel
def t194615 : CertTree := (.advance 4 6 t213484)
theorem t194615_ok : checkTreeNode 11 72 13 [1,4,0,8,3,10,6,0,7,2] [12] [] t194615 = true := by
  dsimp only [t194615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213484_ok]
  decide +kernel
def t194614 : CertTree := (.conflictDup 2 5 7 10)
theorem t194614_ok : checkTreeNode 11 72 13 [1,4,10,8,3,0,6,12,7,2] [] [] t194614 = true := by
  decide +kernel
def t194613 : CertTree := (.conflictDup 2 4 5 7)
theorem t194613_ok : checkTreeNode 11 72 13 [1,4,10,8,3,12,6,0,7,2] [] [] t194613 = true := by
  decide +kernel
def t194612 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t194612_ok : checkTreeNode 11 72 13 [1,4,10,8,3,0,6,0,7,2] [12] [] t194612 = true := by
  decide +kernel
def t194611 : CertTree := (.branch false t213481 [(2,t213482),(5,t213483)])
theorem t194611_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,6,12,7,2] [10] [] t194611 = true := by
  dsimp only [t194611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213481_ok,t213482_ok,t213483_ok]
  decide +kernel
def t194610 : CertTree := (.branch false t213478 [(2,t213479),(7,t213480)])
theorem t194610_ok : checkTreeNode 11 72 13 [1,4,0,8,3,12,6,0,7,2] [10] [] t194610 = true := by
  dsimp only [t194610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213478_ok,t213479_ok,t213480_ok]
  decide +kernel
def t194609 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194609_ok : checkTreeNode 11 72 13 [1,4,12,8,3,0,6,0,7,2] [10] [] t194609 = true := by
  decide +kernel
def t194608 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t194608_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,6,0,7,2] [12,10] [] t194608 = true := by
  decide +kernel
def t194607 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t194607_ok : checkTreeNode 11 72 13 [1,4,0,11,3,12,6,10,7,2] [8] [] t194607 = true := by
  decide +kernel
def t194606 : CertTree := (.conflictDup 0 3 7 9)
theorem t194606_ok : checkTreeNode 11 72 13 [1,4,12,11,3,0,6,10,7,2] [8] [] t194606 = true := by
  decide +kernel
def t194605 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194605_ok : checkTreeNode 11 72 13 [1,4,0,11,3,0,6,10,7,2] [12,8] [] t194605 = true := by
  decide +kernel
def t194604 : CertTree := (.conflictDup 4 7 7 9)
theorem t194604_ok : checkTreeNode 11 72 13 [1,4,0,11,3,10,6,12,7,2] [8] [] t194604 = true := by
  decide +kernel
def t194603 : CertTree := (.conflictDup 1 3 5 7)
theorem t194603_ok : checkTreeNode 11 72 13 [1,4,12,11,3,10,6,0,7,2] [8] [] t194603 = true := by
  decide +kernel
def t194602 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194602_ok : checkTreeNode 11 72 13 [1,4,0,11,3,10,6,0,7,2] [12,8] [] t194602 = true := by
  decide +kernel
def t194601 : CertTree := (.conflictDup 5 7 7 9)
theorem t194601_ok : checkTreeNode 11 72 13 [1,4,0,10,3,12,6,11,7,2] [8] [] t194601 = true := by
  decide +kernel
def t194600 : CertTree := (.conflictDup 1 4 6 10)
theorem t194600_ok : checkTreeNode 11 72 13 [1,4,12,10,3,0,6,11,7,2] [8] [] t194600 = true := by
  decide +kernel
def t194599 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194599_ok : checkTreeNode 11 72 13 [1,4,0,10,3,0,6,11,7,2] [12,8] [] t194599 = true := by
  decide +kernel
def t194598 : CertTree := (.advance 3 5 t213477)
theorem t194598_ok : checkTreeNode 11 72 13 [1,4,0,10,3,11,6,12,7,2] [8] [] t194598 = true := by
  dsimp only [t194598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213477_ok]
  decide +kernel
def t194597 : CertTree := (.conflictDup 0 3 5 7)
theorem t194597_ok : checkTreeNode 11 72 13 [1,4,12,10,3,11,6,0,7,2] [8] [] t194597 = true := by
  decide +kernel
def t194596 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194596_ok : checkTreeNode 11 72 13 [1,4,0,10,3,11,6,0,7,2] [12,8] [] t194596 = true := by
  decide +kernel
def t194595 : CertTree := (.advance 6 8 t213476)
theorem t194595_ok : checkTreeNode 11 72 13 [1,4,0,9,3,0,6,7,8,2] [11] [] t194595 = true := by
  dsimp only [t194595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213476_ok]
  decide +kernel
def t194594 : CertTree := (.advance 5 7 t213475)
theorem t194594_ok : checkTreeNode 11 72 13 [1,4,0,12,3,7,6,8,9,2] [] [] t194594 = true := by
  dsimp only [t194594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213475_ok]
  decide +kernel
def t194593 : CertTree := (.conflictDup 0 3 7 9)
theorem t194593_ok : checkTreeNode 11 72 13 [1,4,12,0,3,7,6,8,9,2] [] [] t194593 = true := by
  decide +kernel
def t194592 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t194592_ok : checkTreeNode 11 72 13 [1,4,0,0,3,7,6,8,9,2] [12] [] t194592 = true := by
  decide +kernel
def t194591 : CertTree := (.advance 5 7 t213474)
theorem t194591_ok : checkTreeNode 11 72 13 [1,4,0,8,3,7,6,9,12,2] [] [] t194591 = true := by
  dsimp only [t194591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213474_ok]
  decide +kernel
def t194590 : CertTree := (.conflictDup 0 4 4 8)
theorem t194590_ok : checkTreeNode 11 72 13 [1,4,12,8,3,7,6,9,0,2] [] [] t194590 = true := by
  decide +kernel
def t194589 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194589_ok : checkTreeNode 11 72 13 [1,4,0,8,3,7,6,9,0,2] [12] [] t194589 = true := by
  decide +kernel
def t194588 : CertTree := (.branch false t213472 [(2,t213473)])
theorem t194588_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,6,8,9,2] [] [] t194588 = true := by
  dsimp only [t194588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213472_ok,t213473_ok]
  decide +kernel
def t194587 : CertTree := (.conflictDup 2 4 7 10)
theorem t194587_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,6,8,9,2] [] [] t194587 = true := by
  decide +kernel
def t194586 : CertTree := (.branch false t213469 [(2,t213470),(5,t213471)])
theorem t194586_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,6,8,9,2] [12] [] t194586 = true := by
  dsimp only [t194586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213469_ok,t213470_ok,t213471_ok]
  decide +kernel
def t194585 : CertTree := (.conflictDup 5 7 8 10)
theorem t194585_ok : checkTreeNode 11 72 13 [1,4,0,7,3,8,6,9,12,2] [] [] t194585 = true := by
  decide +kernel
def t194584 : CertTree := (.conflictDup 1 4 5 8)
theorem t194584_ok : checkTreeNode 11 72 13 [1,4,12,7,3,8,6,9,0,2] [] [] t194584 = true := by
  decide +kernel
def t194583 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194583_ok : checkTreeNode 11 72 13 [1,4,0,7,3,8,6,9,0,2] [12] [] t194583 = true := by
  decide +kernel
def t194582 : CertTree := (.branch false t213466 [(3,t213467),(5,t213468)])
theorem t194582_ok : checkTreeNode 11 72 13 [1,4,7,0,3,0,6,9,8,2] [] [] t194582 = true := by
  dsimp only [t194582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213466_ok,t213467_ok,t213468_ok]
  decide +kernel
def t165811 : CertTree := (.conflictDup 3 5 6 8)
theorem t165811_ok : checkTreeNode 11 72 12 [1,4,0,11,3,10,6,8,7,2] [] [] t165811 = true := by
  decide +kernel
def t165810 : CertTree := (.conflictDup 1 3 7 9)
theorem t165810_ok : checkTreeNode 11 72 12 [1,4,11,0,3,10,6,8,7,2] [] [] t165810 = true := by
  decide +kernel
def t165809 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t165809_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,6,8,7,2] [11] [] t165809 = true := by
  decide +kernel
def t165808 : CertTree := (.conflictDup 5 7 7 10)
theorem t165808_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,6,8,7,2] [] [] t165808 = true := by
  decide +kernel
def t165807 : CertTree := (.conflictDup 1 3 7 9)
theorem t165807_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,6,8,7,2] [] [] t165807 = true := by
  decide +kernel
def t165806 : CertTree := (.branch false t194624 [(2,t194625),(5,t194626)])
theorem t165806_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,6,8,7,2] [11] [] t165806 = true := by
  dsimp only [t165806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194624_ok,t194625_ok,t194626_ok]
  decide +kernel
def t165805 : CertTree := (.branch false t194621 [(2,t194622),(7,t194623)])
theorem t165805_ok : checkTreeNode 11 72 12 [1,4,0,10,3,8,6,0,7,2] [] [] t165805 = true := by
  dsimp only [t165805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194621_ok,t194622_ok,t194623_ok]
  decide +kernel
def t165804 : CertTree := (.branch false t194618 [(2,t194619),(5,t194620)])
theorem t165804_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,6,10,7,2] [] [] t165804 = true := by
  dsimp only [t165804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194618_ok,t194619_ok,t194620_ok]
  decide +kernel
def t165803 : CertTree := (.branch false t194615 [(2,t194616),(7,t194617)])
theorem t165803_ok : checkTreeNode 11 72 12 [1,4,0,8,3,10,6,0,7,2] [] [] t165803 = true := by
  dsimp only [t165803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194615_ok,t194616_ok,t194617_ok]
  decide +kernel
def t165802 : CertTree := (.branch false t194612 [(5,t194613),(7,t194614)])
theorem t165802_ok : checkTreeNode 11 72 12 [1,4,10,8,3,0,6,0,7,2] [] [] t165802 = true := by
  dsimp only [t165802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194612_ok,t194613_ok,t194614_ok]
  decide +kernel
def t165801 : CertTree := (.branch false t194608 [(2,t194609),(5,t194610),(7,t194611)])
theorem t165801_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,6,0,7,2] [10] [] t165801 = true := by
  dsimp only [t165801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194608_ok,t194609_ok,t194610_ok,t194611_ok]
  decide +kernel
def t165800 : CertTree := (.conflictDup 5 7 7 9)
theorem t165800_ok : checkTreeNode 11 72 12 [1,4,8,0,3,11,6,10,7,2] [] [] t165800 = true := by
  decide +kernel
def t165799 : CertTree := (.conflictDup 2 4 7 10)
theorem t165799_ok : checkTreeNode 11 72 12 [1,4,8,11,3,0,6,10,7,2] [] [] t165799 = true := by
  decide +kernel
def t165798 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t165798_ok : checkTreeNode 11 72 12 [1,4,8,0,3,0,6,10,7,2] [11] [] t165798 = true := by
  decide +kernel
def t165797 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t165797_ok : checkTreeNode 11 72 12 [1,4,8,0,3,0,6,11,7,2] [10] [] t165797 = true := by
  decide +kernel
def t165796 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t165796_ok : checkTreeNode 11 72 12 [1,4,8,0,3,11,6,0,7,2] [10] [] t165796 = true := by
  decide +kernel
def t165795 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165795_ok : checkTreeNode 11 72 12 [1,4,8,11,3,0,6,0,7,2] [10] [] t165795 = true := by
  decide +kernel
def t165794 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t165794_ok : checkTreeNode 11 72 12 [1,4,8,0,3,0,6,0,7,2] [11,10] [] t165794 = true := by
  decide +kernel
def t165793 : CertTree := (.conflictDup 5 7 7 9)
theorem t165793_ok : checkTreeNode 11 72 12 [1,4,0,0,3,11,6,10,7,2] [8] [] t165793 = true := by
  decide +kernel
def t165792 : CertTree := (.branch false t194605 [(2,t194606),(5,t194607)])
theorem t165792_ok : checkTreeNode 11 72 12 [1,4,0,11,3,0,6,10,7,2] [8] [] t165792 = true := by
  dsimp only [t165792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194605_ok,t194606_ok,t194607_ok]
  decide +kernel
def t165791 : CertTree := (.conflictDup 0 3 6 8)
theorem t165791_ok : checkTreeNode 11 72 12 [1,4,11,0,3,0,6,10,7,2] [8] [] t165791 = true := by
  decide +kernel
def t165790 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t165790_ok : checkTreeNode 11 72 12 [1,4,0,0,3,0,6,10,7,2] [11,8] [] t165790 = true := by
  decide +kernel
def t165789 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t165789_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,6,11,7,2] [8] [] t165789 = true := by
  decide +kernel
def t165788 : CertTree := (.branch false t194602 [(2,t194603),(7,t194604)])
theorem t165788_ok : checkTreeNode 11 72 12 [1,4,0,11,3,10,6,0,7,2] [8] [] t165788 = true := by
  dsimp only [t165788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194602_ok,t194603_ok,t194604_ok]
  decide +kernel
def t165787 : CertTree := (.conflictDup 0 3 5 7)
theorem t165787_ok : checkTreeNode 11 72 12 [1,4,11,0,3,10,6,0,7,2] [8] [] t165787 = true := by
  decide +kernel
def t165786 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t165786_ok : checkTreeNode 11 72 12 [1,4,0,0,3,10,6,0,7,2] [11,8] [] t165786 = true := by
  decide +kernel
def t165785 : CertTree := (.branch false t194599 [(2,t194600),(5,t194601)])
theorem t165785_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,6,11,7,2] [8] [] t165785 = true := by
  dsimp only [t165785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194599_ok,t194600_ok,t194601_ok]
  decide +kernel
def t165784 : CertTree := (.branch false t194596 [(2,t194597),(7,t194598)])
theorem t165784_ok : checkTreeNode 11 72 12 [1,4,0,10,3,11,6,0,7,2] [8] [] t165784 = true := by
  dsimp only [t165784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194596_ok,t194597_ok,t194598_ok]
  decide +kernel
def t165783 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t165783_ok : checkTreeNode 11 72 12 [1,4,11,10,3,0,6,0,7,2] [8] [] t165783 = true := by
  decide +kernel
def t165782 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t165782_ok : checkTreeNode 11 72 12 [1,4,0,10,3,0,6,0,7,2] [11,8] [] t165782 = true := by
  decide +kernel
def t165781 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t165781_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,6,11,7,2] [8] [] t165781 = true := by
  decide +kernel
def t165780 : CertTree := (.conflictDup 1 3 4 6)
theorem t165780_ok : checkTreeNode 11 72 12 [1,4,10,0,3,11,6,0,7,2] [8] [] t165780 = true := by
  decide +kernel
def t165779 : CertTree := (.conflictDup 1 3 3 5)
theorem t165779_ok : checkTreeNode 11 72 12 [1,4,10,11,3,0,6,0,7,2] [8] [] t165779 = true := by
  decide +kernel
def t165778 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t165778_ok : checkTreeNode 11 72 12 [1,4,10,0,3,0,6,0,7,2] [11,8] [] t165778 = true := by
  decide +kernel
def t165777 : CertTree := (.conflictDup 5 7 7 10)
theorem t165777_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,6,7,8,2] [] [] t165777 = true := by
  decide +kernel
def t165776 : CertTree := (.conflictDup 1 3 7 9)
theorem t165776_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,6,7,8,2] [] [] t165776 = true := by
  decide +kernel
def t165775 : CertTree := (.advance 3 5 t194595)
theorem t165775_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,6,7,8,2] [11] [] t165775 = true := by
  dsimp only [t165775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194595_ok]
  decide +kernel
def t165774 : CertTree := (.branch false t194592 [(2,t194593),(3,t194594)])
theorem t165774_ok : checkTreeNode 11 72 12 [1,4,0,0,3,7,6,8,9,2] [] [] t165774 = true := by
  dsimp only [t165774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194592_ok,t194593_ok,t194594_ok]
  decide +kernel
def t165773 : CertTree := (.conflictDup 5 7 8 10)
theorem t165773_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,6,8,11,2] [] [] t165773 = true := by
  decide +kernel
def t165772 : CertTree := (.conflictDup 1 4 4 8)
theorem t165772_ok : checkTreeNode 11 72 12 [1,4,11,9,3,7,6,8,0,2] [] [] t165772 = true := by
  decide +kernel
def t165771 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165771_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,6,8,0,2] [11] [] t165771 = true := by
  decide +kernel
def t165770 : CertTree := (.branch false t194589 [(2,t194590),(8,t194591)])
theorem t165770_ok : checkTreeNode 11 72 12 [1,4,0,8,3,7,6,9,0,2] [] [] t165770 = true := by
  dsimp only [t165770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194589_ok,t194590_ok,t194591_ok]
  decide +kernel
def t165769 : CertTree := (.branch false t194586 [(2,t194587),(5,t194588)])
theorem t165769_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,6,8,9,2] [] [] t165769 = true := by
  dsimp only [t165769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194586_ok,t194587_ok,t194588_ok]
  decide +kernel
def t165768 : CertTree := (.conflictDup 3 6 7 9)
theorem t165768_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,6,8,11,2] [] [] t165768 = true := by
  decide +kernel
def t165767 : CertTree := (.conflictDup 0 4 5 8)
theorem t165767_ok : checkTreeNode 11 72 12 [1,4,11,7,3,9,6,8,0,2] [] [] t165767 = true := by
  decide +kernel
def t165766 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165766_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,6,8,0,2] [11] [] t165766 = true := by
  decide +kernel
def t165765 : CertTree := (.branch false t194583 [(2,t194584),(8,t194585)])
theorem t165765_ok : checkTreeNode 11 72 12 [1,4,0,7,3,8,6,9,0,2] [] [] t165765 = true := by
  dsimp only [t165765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194583_ok,t194584_ok,t194585_ok]
  decide +kernel
def t165764 : CertTree := (.advance 0 3 t194582)
theorem t165764_ok : checkTreeNode 11 72 12 [1,4,7,0,3,0,6,9,8,2] [] [] t165764 = true := by
  dsimp only [t165764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194582_ok]
  decide +kernel
def t129208 : CertTree := (.branch false t165809 [(2,t165810),(3,t165811)])
theorem t129208_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,6,8,7,2] [] [] t129208 = true := by
  dsimp only [t129208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165809_ok,t165810_ok,t165811_ok]
  decide +kernel
def t129207 : CertTree := (.branch false t165806 [(2,t165807),(5,t165808)])
theorem t129207_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,6,8,7,2] [] [] t129207 = true := by
  dsimp only [t129207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165806_ok,t165807_ok,t165808_ok]
  decide +kernel
def t129206 : CertTree := (.conflictDup 0 3 7 9)
theorem t129206_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,6,8,7,2] [] [] t129206 = true := by
  decide +kernel
def t129205 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t129205_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,6,8,7,2] [10] [] t129205 = true := by
  decide +kernel
def t129204 : CertTree := (.conflictDup 4 7 7 9)
theorem t129204_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,6,10,7,2] [] [] t129204 = true := by
  decide +kernel
def t129203 : CertTree := (.advance 4 6 t165805)
theorem t129203_ok : checkTreeNode 11 72 11 [1,4,0,10,3,8,6,0,7,2] [] [] t129203 = true := by
  dsimp only [t129203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165805_ok]
  decide +kernel
def t129202 : CertTree := (.conflictDup 1 3 5 7)
theorem t129202_ok : checkTreeNode 11 72 11 [1,4,10,0,3,8,6,0,7,2] [] [] t129202 = true := by
  decide +kernel
def t129201 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t129201_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,6,0,7,2] [10] [] t129201 = true := by
  decide +kernel
def t129200 : CertTree := (.advance 3 5 t165804)
theorem t129200_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,6,10,7,2] [] [] t129200 = true := by
  dsimp only [t129200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165804_ok]
  decide +kernel
def t129199 : CertTree := (.advance 3 5 t165803)
theorem t129199_ok : checkTreeNode 11 72 11 [1,4,0,8,3,10,6,0,7,2] [] [] t129199 = true := by
  dsimp only [t129199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165803_ok]
  decide +kernel
def t129198 : CertTree := (.advance 3 5 t165802)
theorem t129198_ok : checkTreeNode 11 72 11 [1,4,10,8,3,0,6,0,7,2] [] [] t129198 = true := by
  dsimp only [t129198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165802_ok]
  decide +kernel
def t129197 : CertTree := (.advance 3 5 t165801)
theorem t129197_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,6,0,7,2] [10] [] t129197 = true := by
  dsimp only [t129197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165801_ok]
  decide +kernel
def t129196 : CertTree := (.branch false t165798 [(3,t165799),(5,t165800)])
theorem t129196_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,6,10,7,2] [] [] t129196 = true := by
  dsimp only [t129196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165798_ok,t165799_ok,t165800_ok]
  decide +kernel
def t129195 : CertTree := (.conflictDup 0 3 4 6)
theorem t129195_ok : checkTreeNode 11 72 11 [1,4,8,0,3,10,6,0,7,2] [] [] t129195 = true := by
  decide +kernel
def t129194 : CertTree := (.conflictDup 0 3 3 5)
theorem t129194_ok : checkTreeNode 11 72 11 [1,4,8,10,3,0,6,0,7,2] [] [] t129194 = true := by
  decide +kernel
def t129193 : CertTree := (.branch false t165794 [(3,t165795),(5,t165796),(7,t165797)])
theorem t129193_ok : checkTreeNode 11 72 11 [1,4,8,0,3,0,6,0,7,2] [10] [] t129193 = true := by
  dsimp only [t129193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165794_ok,t165795_ok,t165796_ok,t165797_ok]
  decide +kernel
def t129192 : CertTree := (.branch false t165790 [(2,t165791),(3,t165792),(5,t165793)])
theorem t129192_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,6,10,7,2] [8] [] t129192 = true := by
  dsimp only [t129192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165790_ok,t165791_ok,t165792_ok,t165793_ok]
  decide +kernel
def t129191 : CertTree := (.branch false t165786 [(2,t165787),(3,t165788),(7,t165789)])
theorem t129191_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,6,0,7,2] [8] [] t129191 = true := by
  dsimp only [t129191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165786_ok,t165787_ok,t165788_ok,t165789_ok]
  decide +kernel
def t129190 : CertTree := (.branch false t165782 [(2,t165783),(5,t165784),(7,t165785)])
theorem t129190_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,6,0,7,2] [8] [] t129190 = true := by
  dsimp only [t129190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165782_ok,t165783_ok,t165784_ok,t165785_ok]
  decide +kernel
def t129189 : CertTree := (.branch false t165778 [(3,t165779),(5,t165780),(7,t165781)])
theorem t129189_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,6,0,7,2] [8] [] t129189 = true := by
  dsimp only [t129189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165778_ok,t165779_ok,t165780_ok,t165781_ok]
  decide +kernel
def t129188 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129188_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,6,0,7,2] [10,8] [] t129188 = true := by
  decide +kernel
def t129187 : CertTree := (.branch false t165775 [(2,t165776),(5,t165777)])
theorem t129187_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,6,7,8,2] [] [] t129187 = true := by
  dsimp only [t129187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165775_ok,t165776_ok,t165777_ok]
  decide +kernel
def t129186 : CertTree := (.conflictDup 3 5 8 10)
theorem t129186_ok : checkTreeNode 11 72 11 [1,4,0,9,3,8,6,7,10,2] [] [] t129186 = true := by
  decide +kernel
def t129185 : CertTree := (.conflictDup 1 3 5 7)
theorem t129185_ok : checkTreeNode 11 72 11 [1,4,10,9,3,8,6,7,0,2] [] [] t129185 = true := by
  decide +kernel
def t129184 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129184_ok : checkTreeNode 11 72 11 [1,4,0,9,3,8,6,7,0,2] [10] [] t129184 = true := by
  decide +kernel
def t129183 : CertTree := (.conflictDup 4 6 8 10)
theorem t129183_ok : checkTreeNode 11 72 11 [1,4,0,8,3,9,6,7,10,2] [] [] t129183 = true := by
  decide +kernel
def t129182 : CertTree := (.conflictDup 1 4 5 8)
theorem t129182_ok : checkTreeNode 11 72 11 [1,4,10,8,3,9,6,7,0,2] [] [] t129182 = true := by
  decide +kernel
def t129181 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129181_ok : checkTreeNode 11 72 11 [1,4,0,8,3,9,6,7,0,2] [10] [] t129181 = true := by
  decide +kernel
def t129180 : CertTree := (.advance 8 10 t165774)
theorem t129180_ok : checkTreeNode 11 72 11 [1,4,0,0,3,7,6,8,9,2] [] [] t129180 = true := by
  dsimp only [t129180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165774_ok]
  decide +kernel
def t129179 : CertTree := (.branch false t165771 [(2,t165772),(8,t165773)])
theorem t129179_ok : checkTreeNode 11 72 11 [1,4,0,9,3,7,6,8,0,2] [] [] t129179 = true := by
  dsimp only [t129179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165771_ok,t165772_ok,t165773_ok]
  decide +kernel
def t129178 : CertTree := (.advance 3 5 t165770)
theorem t129178_ok : checkTreeNode 11 72 11 [1,4,0,8,3,7,6,9,0,2] [] [] t129178 = true := by
  dsimp only [t129178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165770_ok]
  decide +kernel
def t129177 : CertTree := (.advance 8 10 t165769)
theorem t129177_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,6,8,9,2] [] [] t129177 = true := by
  dsimp only [t129177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165769_ok]
  decide +kernel
def t129176 : CertTree := (.branch false t165766 [(2,t165767),(8,t165768)])
theorem t129176_ok : checkTreeNode 11 72 11 [1,4,0,7,3,9,6,8,0,2] [] [] t129176 = true := by
  dsimp only [t129176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165766_ok,t165767_ok,t165768_ok]
  decide +kernel
def t129175 : CertTree := (.advance 4 6 t165765)
theorem t129175_ok : checkTreeNode 11 72 11 [1,4,0,7,3,8,6,9,0,2] [] [] t129175 = true := by
  dsimp only [t129175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165765_ok]
  decide +kernel
def t129174 : CertTree := (.advance 1 3 t165764)
theorem t129174_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,6,9,8,2] [] [] t129174 = true := by
  dsimp only [t129174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165764_ok]
  decide +kernel
def t89646 : CertTree := (.branch false t129205 [(2,t129206),(3,t129207),(5,t129208)])
theorem t89646_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,8,7,2] [] [] t89646 = true := by
  dsimp only [t89646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129205_ok,t129206_ok,t129207_ok,t129208_ok]
  decide +kernel
def t89645 : CertTree := (.branch false t129201 [(2,t129202),(3,t129203),(7,t129204)])
theorem t89645_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,6,0,7,2] [] [] t89645 = true := by
  dsimp only [t89645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129201_ok,t129202_ok,t129203_ok,t129204_ok]
  decide +kernel
def t89644 : CertTree := (.branch false t129197 [(2,t129198),(5,t129199),(7,t129200)])
theorem t89644_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,6,0,7,2] [] [] t89644 = true := by
  dsimp only [t89644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129197_ok,t129198_ok,t129199_ok,t129200_ok]
  decide +kernel
def t89643 : CertTree := (.branch false t129193 [(3,t129194),(5,t129195),(7,t129196)])
theorem t89643_ok : checkTreeNode 11 72 10 [1,4,8,0,3,0,6,0,7,2] [] [] t89643 = true := by
  dsimp only [t89643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129193_ok,t129194_ok,t129195_ok,t129196_ok]
  decide +kernel
def t89642 : CertTree := (.branch false t129188 [(2,t129189),(3,t129190),(5,t129191),(7,t129192)])
theorem t89642_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,0,7,2] [8] [] t89642 = true := by
  dsimp only [t89642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129188_ok,t129189_ok,t129190_ok,t129191_ok,t129192_ok]
  decide +kernel
def t89641 : CertTree := (.conflictDup 5 7 7 9)
theorem t89641_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,6,7,8,2] [] [] t89641 = true := by
  decide +kernel
def t89640 : CertTree := (.advance 8 10 t129187)
theorem t89640_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,6,7,8,2] [] [] t89640 = true := by
  dsimp only [t89640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129187_ok]
  decide +kernel
def t89639 : CertTree := (.conflictDup 1 3 6 8)
theorem t89639_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,6,7,8,2] [] [] t89639 = true := by
  decide +kernel
def t89638 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t89638_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,7,8,2] [9] [] t89638 = true := by
  decide +kernel
def t89637 : CertTree := (.conflictDup 4 6 8 10)
theorem t89637_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,6,7,9,2] [] [] t89637 = true := by
  decide +kernel
def t89636 : CertTree := (.branch false t129184 [(2,t129185),(8,t129186)])
theorem t89636_ok : checkTreeNode 11 72 10 [1,4,0,9,3,8,6,7,0,2] [] [] t89636 = true := by
  dsimp only [t89636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129184_ok,t129185_ok,t129186_ok]
  decide +kernel
def t89635 : CertTree := (.conflictDup 1 3 6 8)
theorem t89635_ok : checkTreeNode 11 72 10 [1,4,9,0,3,8,6,7,0,2] [] [] t89635 = true := by
  decide +kernel
def t89634 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t89634_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,6,7,0,2] [9] [] t89634 = true := by
  decide +kernel
def t89633 : CertTree := (.conflictDup 3 5 8 10)
theorem t89633_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,6,7,9,2] [] [] t89633 = true := by
  decide +kernel
def t89632 : CertTree := (.branch false t129181 [(2,t129182),(8,t129183)])
theorem t89632_ok : checkTreeNode 11 72 10 [1,4,0,8,3,9,6,7,0,2] [] [] t89632 = true := by
  dsimp only [t89632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129181_ok,t129182_ok,t129183_ok]
  decide +kernel
def t89631 : CertTree := (.conflictDup 1 3 6 8)
theorem t89631_ok : checkTreeNode 11 72 10 [1,4,9,8,3,0,6,7,0,2] [] [] t89631 = true := by
  decide +kernel
def t89630 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t89630_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,6,7,0,2] [9] [] t89630 = true := by
  decide +kernel
def t89629 : CertTree := (.advance 4 6 t129180)
theorem t89629_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,6,8,9,2] [] [] t89629 = true := by
  dsimp only [t89629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129180_ok]
  decide +kernel
def t89628 : CertTree := (.advance 4 6 t129179)
theorem t89628_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,6,8,0,2] [] [] t89628 = true := by
  dsimp only [t89628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129179_ok]
  decide +kernel
def t89627 : CertTree := (.conflictDup 0 3 6 8)
theorem t89627_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,6,8,0,2] [] [] t89627 = true := by
  decide +kernel
def t89626 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t89626_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,6,8,0,2] [9] [] t89626 = true := by
  decide +kernel
def t89625 : CertTree := (.conflictDup 3 5 8 10)
theorem t89625_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,6,0,9,2] [] [] t89625 = true := by
  decide +kernel
def t89624 : CertTree := (.advance 4 6 t129178)
theorem t89624_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,6,9,0,2] [] [] t89624 = true := by
  dsimp only [t89624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129178_ok]
  decide +kernel
def t89623 : CertTree := (.conflictDup 1 3 5 7)
theorem t89623_ok : checkTreeNode 11 72 10 [1,4,9,8,3,7,6,0,0,2] [] [] t89623 = true := by
  decide +kernel
def t89622 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t89622_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,6,0,0,2] [9] [] t89622 = true := by
  decide +kernel
def t89621 : CertTree := (.advance 3 5 t129177)
theorem t89621_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,6,8,9,2] [] [] t89621 = true := by
  dsimp only [t89621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129177_ok]
  decide +kernel
def t89620 : CertTree := (.advance 3 5 t129176)
theorem t89620_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,6,8,0,2] [] [] t89620 = true := by
  dsimp only [t89620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129176_ok]
  decide +kernel
def t89619 : CertTree := (.conflictDup 0 3 6 8)
theorem t89619_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,6,8,0,2] [] [] t89619 = true := by
  decide +kernel
def t89618 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314398834518828c2),(1,p 0xa4a4318c)] [])
theorem t89618_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,6,8,0,2] [9] [] t89618 = true := by
  decide +kernel
def t89617 : CertTree := (.conflictDup 4 6 8 10)
theorem t89617_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,6,0,9,2] [] [] t89617 = true := by
  decide +kernel
def t89616 : CertTree := (.advance 3 5 t129175)
theorem t89616_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,6,9,0,2] [] [] t89616 = true := by
  dsimp only [t89616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129175_ok]
  decide +kernel
def t89615 : CertTree := (.conflictDup 0 3 5 7)
theorem t89615_ok : checkTreeNode 11 72 10 [1,4,9,7,3,8,6,0,0,2] [] [] t89615 = true := by
  decide +kernel
def t89614 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t89614_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,6,0,0,2] [9] [] t89614 = true := by
  decide +kernel
def t89613 : CertTree := (.advance 8 10 t129174)
theorem t89613_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,9,8,2] [] [] t89613 = true := by
  dsimp only [t89613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129174_ok]
  decide +kernel
def t89612 : CertTree := (.conflictDup 0 3 4 6)
theorem t89612_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,6,0,8,2] [] [] t89612 = true := by
  decide +kernel
def t89611 : CertTree := (.conflictDup 0 3 3 5)
theorem t89611_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,6,0,8,2] [] [] t89611 = true := by
  decide +kernel
def t89610 : CertTree := (.dual 9999 [(769,p 0x2a520e44831468a41852082902),(769,p 0xa90838f1cc5162106),(770,p 0x42103463142108)] [])
theorem t89610_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,0,8,2] [9] [] t89610 = true := by
  decide +kernel
def t89609 : CertTree := (.conflictDup 1 3 8 10)
theorem t89609_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,8,9,2] [] [] t89609 = true := by
  decide +kernel
def t89608 : CertTree := (.conflictDup 0 3 4 6)
theorem t89608_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,6,8,0,2] [] [] t89608 = true := by
  decide +kernel
def t89607 : CertTree := (.conflictDup 0 3 3 5)
theorem t89607_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,6,8,0,2] [] [] t89607 = true := by
  decide +kernel
def t89606 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t89606_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,6,8,0,2] [9] [] t89606 = true := by
  decide +kernel
def t89605 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t89605_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,9,8,2] [7] [] t89605 = true := by
  decide +kernel
def t89604 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t89604_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,6,0,8,2] [7] [] t89604 = true := by
  decide +kernel
def t89603 : CertTree := (.dual 9 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t89603_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,6,0,8,2] [7] [] t89603 = true := by
  decide +kernel
def t89602 : CertTree := (.dual 10004 [(870,p 0x2a520e44831468a41852082902),(652,p 0x2a420e3c73142908),(435,p 0x42103c63142908)] [])
theorem t89602_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,6,0,8,2] [7] [] t89602 = true := by
  decide +kernel
def t89601 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89601_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,6,0,8,2] [9,7] [] t89601 = true := by
  decide +kernel
def t53932 : CertTree := (.advance 8 10 t89646)
theorem t53932_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,8,7,2] [] [] t53932 = true := by
  dsimp only [t53932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89646_ok]
  decide +kernel
def t53931 : CertTree := (.advance 8 10 t89645)
theorem t53931_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,6,0,7,2] [] [] t53931 = true := by
  dsimp only [t53931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89645_ok]
  decide +kernel
def t53930 : CertTree := (.advance 8 10 t89644)
theorem t53930_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,6,0,7,2] [] [] t53930 = true := by
  dsimp only [t53930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89644_ok]
  decide +kernel
def t53929 : CertTree := (.advance 8 10 t89643)
theorem t53929_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,6,0,7,2] [] [] t53929 = true := by
  dsimp only [t53929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89643_ok]
  decide +kernel
def t53928 : CertTree := (.advance 8 10 t89642)
theorem t53928_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,0,7,2] [8] [] t53928 = true := by
  dsimp only [t53928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89642_ok]
  decide +kernel
def t53927 : CertTree := (.branch false t89638 [(2,t89639),(3,t89640),(5,t89641)])
theorem t53927_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,7,8,2] [] [] t53927 = true := by
  dsimp only [t53927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89638_ok,t89639_ok,t89640_ok,t89641_ok]
  decide +kernel
def t53926 : CertTree := (.branch false t89634 [(2,t89635),(3,t89636),(8,t89637)])
theorem t53926_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,6,7,0,2] [] [] t53926 = true := by
  dsimp only [t53926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89634_ok,t89635_ok,t89636_ok,t89637_ok]
  decide +kernel
def t53925 : CertTree := (.branch false t89630 [(2,t89631),(5,t89632),(8,t89633)])
theorem t53925_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,6,7,0,2] [] [] t53925 = true := by
  dsimp only [t53925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89630_ok,t89631_ok,t89632_ok,t89633_ok]
  decide +kernel
def t53924 : CertTree := (.conflictDup 0 3 6 8)
theorem t53924_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,6,7,0,2] [] [] t53924 = true := by
  decide +kernel
def t53923 : CertTree := (.dual 10000 [(833,p 0xa94940a49c890628f2c518828c2),(834,p 0xa94940949c78e628b1c318818c2)] [])
theorem t53923_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,7,0,2] [8] [] t53923 = true := by
  decide +kernel
def t53922 : CertTree := (.conflictDup 4 6 8 10)
theorem t53922_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,0,8,2] [] [] t53922 = true := by
  decide +kernel
def t53921 : CertTree := (.branch false t89626 [(2,t89627),(3,t89628),(8,t89629)])
theorem t53921_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,8,0,2] [] [] t53921 = true := by
  dsimp only [t53921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89626_ok,t89627_ok,t89628_ok,t89629_ok]
  decide +kernel
def t53920 : CertTree := (.branch false t89622 [(2,t89623),(7,t89624),(8,t89625)])
theorem t53920_ok : checkTreeNode 11 72 9 [1,4,0,8,3,7,6,0,0,2] [] [] t53920 = true := by
  dsimp only [t53920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89622_ok,t89623_ok,t89624_ok,t89625_ok]
  decide +kernel
def t53919 : CertTree := (.conflictDup 0 3 5 7)
theorem t53919_ok : checkTreeNode 11 72 9 [1,4,8,0,3,7,6,0,0,2] [] [] t53919 = true := by
  decide +kernel
def t53918 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t53918_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,6,0,0,2] [8] [] t53918 = true := by
  decide +kernel
def t53917 : CertTree := (.conflictDup 3 5 8 10)
theorem t53917_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,0,8,2] [] [] t53917 = true := by
  decide +kernel
def t53916 : CertTree := (.branch false t89618 [(2,t89619),(5,t89620),(8,t89621)])
theorem t53916_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,8,0,2] [] [] t53916 = true := by
  dsimp only [t53916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89618_ok,t89619_ok,t89620_ok,t89621_ok]
  decide +kernel
def t53915 : CertTree := (.branch false t89614 [(2,t89615),(7,t89616),(8,t89617)])
theorem t53915_ok : checkTreeNode 11 72 9 [1,4,0,7,3,8,6,0,0,2] [] [] t53915 = true := by
  dsimp only [t53915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89614_ok,t89615_ok,t89616_ok,t89617_ok]
  decide +kernel
def t53914 : CertTree := (.dual 8 [(1,p 0xaaa420e3c73143188),(1,p 0x55521071e318a)] [])
theorem t53914_ok : checkTreeNode 11 72 9 [1,4,8,7,3,0,6,0,0,2] [] [] t53914 = true := by
  decide +kernel
def t53913 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53913_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,6,0,0,2] [8] [] t53913 = true := by
  decide +kernel
def t53912 : CertTree := (.branch false t89610 [(3,t89611),(5,t89612),(7,t89613)])
theorem t53912_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,0,8,2] [] [] t53912 = true := by
  dsimp only [t53912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89610_ok,t89611_ok,t89612_ok,t89613_ok]
  decide +kernel
def t53911 : CertTree := (.branch false t89606 [(3,t89607),(5,t89608),(8,t89609)])
theorem t53911_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,8,0,2] [] [] t53911 = true := by
  dsimp only [t53911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89606_ok,t89607_ok,t89608_ok,t89609_ok]
  decide +kernel
def t53910 : CertTree := (.conflictDup 1 3 4 6)
theorem t53910_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,6,0,0,2] [] [] t53910 = true := by
  decide +kernel
def t53909 : CertTree := (.conflictDup 1 3 3 5)
theorem t53909_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,6,0,0,2] [] [] t53909 = true := by
  decide +kernel
def t53908 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t53908_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,6,0,0,2] [8] [] t53908 = true := by
  decide +kernel
def t53907 : CertTree := (.branch false t89601 [(2,t89602),(3,t89603),(5,t89604),(7,t89605)])
theorem t53907_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,0,8,2] [7] [] t53907 = true := by
  dsimp only [t53907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89601_ok,t89602_ok,t89603_ok,t89604_ok,t89605_ok]
  decide +kernel
def t53906 : CertTree := (.dual 10000 [(833,p 0xa94940a49c890628f2c518828c2),(834,p 0x54a4a078e628b1c318818c2)] [])
theorem t53906_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,8,0,2] [7] [] t53906 = true := by
  decide +kernel
def t53905 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t53905_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,6,0,0,2] [7] [] t53905 = true := by
  decide +kernel
def t53904 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t53904_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,6,0,0,2] [7] [] t53904 = true := by
  decide +kernel
def t53903 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t53903_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,6,0,0,2] [7] [] t53903 = true := by
  decide +kernel
def t53902 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t53902_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,6,0,0,2] [8,7] [] t53902 = true := by
  decide +kernel
def t27685 : CertTree := (.branch false t53928 [(2,t53929),(3,t53930),(5,t53931),(7,t53932)])
theorem t27685_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,0,7,2] [] [] t27685 = true := by
  dsimp only [t27685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53928_ok,t53929_ok,t53930_ok,t53931_ok,t53932_ok]
  decide +kernel
def t27684 : CertTree := (.branch false t53923 [(2,t53924),(3,t53925),(5,t53926),(8,t53927)])
theorem t27684_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,7,0,2] [] [] t27684 = true := by
  dsimp only [t27684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53923_ok,t53924_ok,t53925_ok,t53926_ok,t53927_ok]
  decide +kernel
def t27683 : CertTree := (.branch false t53918 [(2,t53919),(3,t53920),(7,t53921),(8,t53922)])
theorem t27683_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,6,0,0,2] [] [] t27683 = true := by
  dsimp only [t27683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53918_ok,t53919_ok,t53920_ok,t53921_ok,t53922_ok]
  decide +kernel
def t27682 : CertTree := (.branch false t53913 [(2,t53914),(5,t53915),(7,t53916),(8,t53917)])
theorem t27682_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,6,0,0,2] [] [] t27682 = true := by
  dsimp only [t27682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53913_ok,t53914_ok,t53915_ok,t53916_ok,t53917_ok]
  decide +kernel
def t27681 : CertTree := (.branch false t53908 [(3,t53909),(5,t53910),(7,t53911),(8,t53912)])
theorem t27681_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,6,0,0,2] [] [] t27681 = true := by
  dsimp only [t27681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53908_ok,t53909_ok,t53910_ok,t53911_ok,t53912_ok]
  decide +kernel
def t27680 : CertTree := (.branch false t53902 [(2,t53903),(3,t53904),(5,t53905),(7,t53906),(8,t53907)])
theorem t27680_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,6,0,0,2] [7] [] t27680 = true := by
  dsimp only [t27680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53902_ok,t53903_ok,t53904_ok,t53905_ok,t53906_ok,t53907_ok]
  decide +kernel
def t11426 : CertTree := (.branch false t27680 [(2,t27681),(3,t27682),(5,t27683),(7,t27684),(8,t27685)])
theorem t11426_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,6,0,0,2] [] [] t11426 = true := by
  dsimp only [t11426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27680_ok,t27681_ok,t27682_ok,t27683_ok,t27684_ok,t27685_ok]
  decide +kernel
end Pure11L72
