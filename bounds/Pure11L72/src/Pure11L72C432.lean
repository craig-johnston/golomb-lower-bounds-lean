import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230603 : CertTree := (.conflictDup 1 3 6 9)
theorem t230603_ok : checkTreeNode 11 72 21 [1,3,20,7,9,2,10,5,8,6] [] [] t230603 = true := by
  decide +kernel
def t230602 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230602_ok : checkTreeNode 11 72 21 [1,3,0,7,9,2,10,5,8,6] [20] [] t230602 = true := by
  decide +kernel
def t230561 : CertTree := (.branch false t230602 [(2,t230603)])
theorem t230561_ok : checkTreeNode 11 72 20 [1,3,0,7,9,2,10,5,8,6] [] [] t230561 = true := by
  dsimp only [t230561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230602_ok,t230603_ok]
  decide +kernel
def t230371 : CertTree := (.advance 7 10 t230561)
theorem t230371_ok : checkTreeNode 11 72 19 [1,3,0,7,9,2,10,5,8,6] [] [] t230371 = true := by
  dsimp only [t230371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230561_ok]
  decide +kernel
def t229911 : CertTree := (.advance 3 6 t230371)
theorem t229911_ok : checkTreeNode 11 72 18 [1,3,0,7,9,2,10,5,8,6] [] [] t229911 = true := by
  dsimp only [t229911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230371_ok]
  decide +kernel
def t228674 : CertTree := (.conflictDup 5 7 7 10)
theorem t228674_ok : checkTreeNode 11 72 17 [1,3,11,9,8,2,16,5,7,6] [] [] t228674 = true := by
  decide +kernel
def t228673 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228673_ok : checkTreeNode 11 72 17 [1,3,11,9,8,2,0,5,7,6] [16] [] t228673 = true := by
  decide +kernel
def t228672 : CertTree := (.advance 5 8 t229911)
theorem t228672_ok : checkTreeNode 11 72 17 [1,3,0,7,9,2,10,5,8,6] [] [] t228672 = true := by
  dsimp only [t228672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229911_ok]
  decide +kernel
def t226170 : CertTree := (.branch false t228673 [(6,t228674)])
theorem t226170_ok : checkTreeNode 11 72 16 [1,3,11,9,8,2,0,5,7,6] [] [] t226170 = true := by
  dsimp only [t226170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228673_ok,t228674_ok]
  decide +kernel
def t226169 : CertTree := (.advance 3 5 t228672)
theorem t226169_ok : checkTreeNode 11 72 16 [1,3,0,7,9,2,10,5,8,6] [] [] t226169 = true := by
  dsimp only [t226169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228672_ok]
  decide +kernel
def t221106 : CertTree := (.advance 0 3 t226170)
theorem t221106_ok : checkTreeNode 11 72 15 [1,3,11,9,8,2,0,5,7,6] [] [] t221106 = true := by
  dsimp only [t221106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226170_ok]
  decide +kernel
def t221105 : CertTree := (.advance 6 8 t226169)
theorem t221105_ok : checkTreeNode 11 72 15 [1,3,0,7,9,2,10,5,8,6] [] [] t221105 = true := by
  dsimp only [t221105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226169_ok]
  decide +kernel
def t221104 : CertTree := (.conflictDup 1 5 6 10)
theorem t221104_ok : checkTreeNode 11 72 15 [1,3,12,9,8,2,14,5,6,7] [] [] t221104 = true := by
  decide +kernel
def t221103 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221103_ok : checkTreeNode 11 72 15 [1,3,12,9,8,2,0,5,6,7] [14] [] t221103 = true := by
  decide +kernel
def t209413 : CertTree := (.advance 1 3 t221106)
theorem t209413_ok : checkTreeNode 11 72 14 [1,3,11,9,8,2,0,5,7,6] [] [] t209413 = true := by
  dsimp only [t209413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221106_ok]
  decide +kernel
def t209412 : CertTree := (.conflictDup 5 7 7 9)
theorem t209412_ok : checkTreeNode 11 72 14 [1,3,8,0,7,2,13,5,10,6] [] [] t209412 = true := by
  decide +kernel
def t209411 : CertTree := (.conflictDup 2 4 7 10)
theorem t209411_ok : checkTreeNode 11 72 14 [1,3,8,13,7,2,0,5,10,6] [] [] t209411 = true := by
  decide +kernel
def t209410 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209410_ok : checkTreeNode 11 72 14 [1,3,8,0,7,2,0,5,10,6] [13] [] t209410 = true := by
  decide +kernel
def t209409 : CertTree := (.advance 8 10 t221105)
theorem t209409_ok : checkTreeNode 11 72 14 [1,3,0,7,9,2,10,5,8,6] [] [] t209409 = true := by
  dsimp only [t209409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221105_ok]
  decide +kernel
def t209408 : CertTree := (.branch false t221103 [(6,t221104)])
theorem t209408_ok : checkTreeNode 11 72 14 [1,3,12,9,8,2,0,5,6,7] [] [] t209408 = true := by
  dsimp only [t209408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221103_ok,t221104_ok]
  decide +kernel
def t187044 : CertTree := (.advance 8 10 t209413)
theorem t187044_ok : checkTreeNode 11 72 13 [1,3,11,9,8,2,0,5,7,6] [] [] t187044 = true := by
  dsimp only [t187044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209413_ok]
  decide +kernel
def t187043 : CertTree := (.branch false t209410 [(3,t209411),(6,t209412)])
theorem t187043_ok : checkTreeNode 11 72 13 [1,3,8,0,7,2,0,5,10,6] [] [] t187043 = true := by
  dsimp only [t187043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209410_ok,t209411_ok,t209412_ok]
  decide +kernel
def t187042 : CertTree := (.advance 7 9 t209409)
theorem t187042_ok : checkTreeNode 11 72 13 [1,3,0,7,9,2,10,5,8,6] [] [] t187042 = true := by
  dsimp only [t187042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209409_ok]
  decide +kernel
def t187041 : CertTree := (.conflictDup 3 5 6 8)
theorem t187041_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,12,5,6,7] [] [] t187041 = true := by
  decide +kernel
def t187040 : CertTree := (.advance 8 10 t209408)
theorem t187040_ok : checkTreeNode 11 72 13 [1,3,12,9,8,2,0,5,6,7] [] [] t187040 = true := by
  dsimp only [t187040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209408_ok]
  decide +kernel
def t187039 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187039_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,0,5,6,7] [12] [] t187039 = true := by
  decide +kernel
def t155917 : CertTree := (.conflictDup 5 7 8 10)
theorem t155917_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,11,5,7,6] [] [] t155917 = true := by
  decide +kernel
def t155916 : CertTree := (.advance 7 9 t187044)
theorem t155916_ok : checkTreeNode 11 72 12 [1,3,11,9,8,2,0,5,7,6] [] [] t155916 = true := by
  dsimp only [t155916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187044_ok]
  decide +kernel
def t155915 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t155915_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,5,7,6] [11] [] t155915 = true := by
  decide +kernel
def t155914 : CertTree := (.advance 0 3 t187043)
theorem t155914_ok : checkTreeNode 11 72 12 [1,3,8,0,7,2,0,5,10,6] [] [] t155914 = true := by
  dsimp only [t155914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187043_ok]
  decide +kernel
def t155913 : CertTree := (.advance 5 7 t187042)
theorem t155913_ok : checkTreeNode 11 72 12 [1,3,0,7,9,2,10,5,8,6] [] [] t155913 = true := by
  dsimp only [t155913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187042_ok]
  decide +kernel
def t155912 : CertTree := (.branch false t187039 [(2,t187040),(6,t187041)])
theorem t155912_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,5,6,7] [] [] t155912 = true := by
  dsimp only [t155912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187039_ok,t187040_ok,t187041_ok]
  decide +kernel
def t155911 : CertTree := (.conflictDup 0 3 5 7)
theorem t155911_ok : checkTreeNode 11 72 12 [1,3,9,0,6,2,11,5,10,7] [] [] t155911 = true := by
  decide +kernel
def t155910 : CertTree := (.conflictDup 3 5 8 10)
theorem t155910_ok : checkTreeNode 11 72 12 [1,3,9,11,6,2,0,5,10,7] [] [] t155910 = true := by
  decide +kernel
def t155909 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155909_ok : checkTreeNode 11 72 12 [1,3,9,0,6,2,0,5,10,7] [11] [] t155909 = true := by
  decide +kernel
def t155908 : CertTree := (.conflictDup 6 8 8 10)
theorem t155908_ok : checkTreeNode 11 72 12 [1,3,10,0,6,2,11,5,7,9] [] [] t155908 = true := by
  decide +kernel
def t155907 : CertTree := (.conflictDup 2 4 7 10)
theorem t155907_ok : checkTreeNode 11 72 12 [1,3,10,11,6,2,0,5,7,9] [] [] t155907 = true := by
  decide +kernel
def t155906 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155906_ok : checkTreeNode 11 72 12 [1,3,10,0,6,2,0,5,7,9] [11] [] t155906 = true := by
  decide +kernel
def t155905 : CertTree := (.conflictDup 5 7 7 9)
theorem t155905_ok : checkTreeNode 11 72 12 [1,3,6,0,0,2,11,5,8,7] [] [] t155905 = true := by
  decide +kernel
def t155904 : CertTree := (.conflictDup 4 6 7 9)
theorem t155904_ok : checkTreeNode 11 72 12 [1,3,6,0,11,2,0,5,8,7] [] [] t155904 = true := by
  decide +kernel
def t155903 : CertTree := (.conflictDup 1 4 7 10)
theorem t155903_ok : checkTreeNode 11 72 12 [1,3,6,11,0,2,0,5,8,7] [] [] t155903 = true := by
  decide +kernel
def t155902 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t155902_ok : checkTreeNode 11 72 12 [1,3,6,0,0,2,0,5,8,7] [11] [] t155902 = true := by
  decide +kernel
def t118602 : CertTree := (.branch false t155915 [(2,t155916),(6,t155917)])
theorem t118602_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,5,7,6] [] [] t118602 = true := by
  dsimp only [t118602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155915_ok,t155916_ok,t155917_ok]
  decide +kernel
def t118601 : CertTree := (.conflictDup 5 7 7 9)
theorem t118601_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,10,5,7,6] [] [] t118601 = true := by
  decide +kernel
def t118600 : CertTree := (.conflictDup 1 3 8 10)
theorem t118600_ok : checkTreeNode 11 72 11 [1,3,10,8,9,2,0,5,7,6] [] [] t118600 = true := by
  decide +kernel
def t118599 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118599_ok : checkTreeNode 11 72 11 [1,3,0,8,9,2,0,5,7,6] [10] [] t118599 = true := by
  decide +kernel
def t118598 : CertTree := (.conflictDup 4 7 7 10)
theorem t118598_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,5,8,6] [] [] t118598 = true := by
  decide +kernel
def t118597 : CertTree := (.conflictDup 3 6 7 10)
theorem t118597_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,5,8,6] [] [] t118597 = true := by
  decide +kernel
def t118596 : CertTree := (.conflictDup 0 3 8 10)
theorem t118596_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,5,8,6] [] [] t118596 = true := by
  decide +kernel
def t118595 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118595_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,5,8,6] [10] [] t118595 = true := by
  decide +kernel
def t118594 : CertTree := (.conflictDup 3 5 7 9)
theorem t118594_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,5,10,6] [] [] t118594 = true := by
  decide +kernel
def t118593 : CertTree := (.conflictDup 3 5 6 8)
theorem t118593_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,10,5,0,6] [] [] t118593 = true := by
  decide +kernel
def t118592 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118592_ok : checkTreeNode 11 72 11 [1,3,10,8,7,2,0,5,0,6] [] [] t118592 = true := by
  decide +kernel
def t118591 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118591_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,5,0,6] [10] [] t118591 = true := by
  decide +kernel
def t118590 : CertTree := (.advance 1 3 t155914)
theorem t118590_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,0,5,10,6] [] [] t118590 = true := by
  dsimp only [t118590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155914_ok]
  decide +kernel
def t118589 : CertTree := (.conflictDup 0 3 5 7)
theorem t118589_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,10,5,0,6] [] [] t118589 = true := by
  decide +kernel
def t118588 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118588_ok : checkTreeNode 11 72 11 [1,3,8,10,7,2,0,5,0,6] [] [] t118588 = true := by
  decide +kernel
def t118587 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118587_ok : checkTreeNode 11 72 11 [1,3,8,0,7,2,0,5,0,6] [10] [] t118587 = true := by
  decide +kernel
def t118586 : CertTree := (.advance 4 6 t155913)
theorem t118586_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,10,5,8,6] [] [] t118586 = true := by
  dsimp only [t118586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155913_ok]
  decide +kernel
def t118585 : CertTree := (.conflictDup 0 3 8 10)
theorem t118585_ok : checkTreeNode 11 72 11 [1,3,10,7,9,2,0,5,8,6] [] [] t118585 = true := by
  decide +kernel
def t118584 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118584_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,0,5,8,6] [10] [] t118584 = true := by
  decide +kernel
def t118583 : CertTree := (.advance 7 9 t155912)
theorem t118583_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,5,6,7] [] [] t118583 = true := by
  dsimp only [t118583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155912_ok]
  decide +kernel
def t118582 : CertTree := (.conflictDup 4 7 7 10)
theorem t118582_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,5,6,8] [] [] t118582 = true := by
  decide +kernel
def t118581 : CertTree := (.conflictDup 3 6 7 10)
theorem t118581_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,5,6,8] [] [] t118581 = true := by
  decide +kernel
def t118580 : CertTree := (.conflictDup 0 3 8 10)
theorem t118580_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,5,6,8] [] [] t118580 = true := by
  decide +kernel
def t118579 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118579_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,5,6,8] [10] [] t118579 = true := by
  decide +kernel
def t118578 : CertTree := (.dual 10001 [(1429,p 0xd1c318818c2),(1428,p 0xb1c318818c2),(1429,p 0x1618c6)] [])
theorem t118578_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,5,9,7] [] [] t118578 = true := by
  decide +kernel
def t118577 : CertTree := (.conflictDup 3 5 8 10)
theorem t118577_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,5,9,7] [] [] t118577 = true := by
  decide +kernel
def t118576 : CertTree := (.conflictDup 0 3 7 9)
theorem t118576_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,5,9,7] [] [] t118576 = true := by
  decide +kernel
def t118575 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118575_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,5,9,7] [10] [] t118575 = true := by
  decide +kernel
def t118574 : CertTree := (.branch false t155909 [(3,t155910),(6,t155911)])
theorem t118574_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,0,5,10,7] [] [] t118574 = true := by
  dsimp only [t118574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155909_ok,t155910_ok,t155911_ok]
  decide +kernel
def t118573 : CertTree := (.conflictDup 1 3 5 7)
theorem t118573_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,10,5,0,7] [] [] t118573 = true := by
  decide +kernel
def t118572 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118572_ok : checkTreeNode 11 72 11 [1,3,9,10,6,2,0,5,0,7] [] [] t118572 = true := by
  decide +kernel
def t118571 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118571_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,0,5,0,7] [10] [] t118571 = true := by
  decide +kernel
def t118570 : CertTree := (.conflictDup 5 7 7 9)
theorem t118570_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,5,7,9] [] [] t118570 = true := by
  decide +kernel
def t118569 : CertTree := (.conflictDup 3 5 8 10)
theorem t118569_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,5,7,9] [] [] t118569 = true := by
  decide +kernel
def t118568 : CertTree := (.branch false t155906 [(3,t155907),(6,t155908)])
theorem t118568_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,5,7,9] [] [] t118568 = true := by
  dsimp only [t118568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155906_ok,t155907_ok,t155908_ok]
  decide +kernel
def t118567 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118567_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,5,7,9] [10] [] t118567 = true := by
  decide +kernel
def t118566 : CertTree := (.branch false t155902 [(3,t155903),(4,t155904),(6,t155905)])
theorem t118566_ok : checkTreeNode 11 72 11 [1,3,6,0,0,2,0,5,8,7] [] [] t118566 = true := by
  dsimp only [t118566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155902_ok,t155903_ok,t155904_ok,t155905_ok]
  decide +kernel
def t80038 : CertTree := (.dual 4 [(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t80038_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,5,7,6] [] [] t80038 = true := by
  decide +kernel
def t80037 : CertTree := (.advance 4 6 t118602)
theorem t80037_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,5,7,6] [] [] t80037 = true := by
  dsimp only [t80037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118602_ok]
  decide +kernel
def t80036 : CertTree := (.conflictDup 0 3 8 10)
theorem t80036_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,5,7,6] [] [] t80036 = true := by
  decide +kernel
def t80035 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80035_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,5,7,6] [9] [] t80035 = true := by
  decide +kernel
def t80034 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t80034_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,5,7,6] [] [] t80034 = true := by
  decide +kernel
def t80033 : CertTree := (.branch false t118599 [(2,t118600),(6,t118601)])
theorem t80033_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,5,7,6] [] [] t80033 = true := by
  dsimp only [t80033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118599_ok,t118600_ok,t118601_ok]
  decide +kernel
def t80032 : CertTree := (.conflictDup 0 3 8 10)
theorem t80032_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,5,7,6] [] [] t80032 = true := by
  decide +kernel
def t80031 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80031_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,5,7,6] [9] [] t80031 = true := by
  decide +kernel
def t80030 : CertTree := (.branch false t118595 [(2,t118596),(3,t118597),(6,t118598)])
theorem t80030_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,5,8,6] [] [] t80030 = true := by
  dsimp only [t80030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118595_ok,t118596_ok,t118597_ok,t118598_ok]
  decide +kernel
def t80029 : CertTree := (.branch false t118591 [(2,t118592),(6,t118593),(8,t118594)])
theorem t80029_ok : checkTreeNode 11 72 10 [1,3,0,8,7,2,0,5,0,6] [] [] t80029 = true := by
  dsimp only [t80029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118591_ok,t118592_ok,t118593_ok,t118594_ok]
  decide +kernel
def t80028 : CertTree := (.branch false t118587 [(3,t118588),(6,t118589),(8,t118590)])
theorem t80028_ok : checkTreeNode 11 72 10 [1,3,8,0,7,2,0,5,0,6] [] [] t80028 = true := by
  dsimp only [t80028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118587_ok,t118588_ok,t118589_ok,t118590_ok]
  decide +kernel
def t80027 : CertTree := (.conflictDup 6 8 8 10)
theorem t80027_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,5,8,6] [] [] t80027 = true := by
  decide +kernel
def t80026 : CertTree := (.branch false t118584 [(2,t118585),(6,t118586)])
theorem t80026_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,5,8,6] [] [] t80026 = true := by
  dsimp only [t80026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118584_ok,t118585_ok,t118586_ok]
  decide +kernel
def t80025 : CertTree := (.conflictDup 1 4 7 10)
theorem t80025_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,5,8,6] [] [] t80025 = true := by
  decide +kernel
def t80024 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80024_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,5,8,6] [9] [] t80024 = true := by
  decide +kernel
def t80023 : CertTree := (.conflictDup 5 8 8 10)
theorem t80023_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,5,9,6] [] [] t80023 = true := by
  decide +kernel
def t80022 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t80022_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,8,5,0,6] [] [] t80022 = true := by
  decide +kernel
def t80021 : CertTree := (.conflictDup 0 3 6 8)
theorem t80021_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,8,5,0,6] [] [] t80021 = true := by
  decide +kernel
def t80020 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80020_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,5,0,6] [9] [] t80020 = true := by
  decide +kernel
def t80019 : CertTree := (.conflictDup 3 5 8 10)
theorem t80019_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,5,9,6] [] [] t80019 = true := by
  decide +kernel
def t80018 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t80018_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,5,0,6] [] [] t80018 = true := by
  decide +kernel
def t80017 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80017_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,5,0,6] [] [] t80017 = true := by
  decide +kernel
def t80016 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80016_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,5,0,6] [9] [] t80016 = true := by
  decide +kernel
def t80015 : CertTree := (.conflictDup 6 8 8 10)
theorem t80015_ok : checkTreeNode 11 72 10 [1,3,7,0,0,2,9,5,8,6] [] [] t80015 = true := by
  decide +kernel
def t80014 : CertTree := (.conflictDup 0 3 4 6)
theorem t80014_ok : checkTreeNode 11 72 10 [1,3,7,0,9,2,0,5,8,6] [] [] t80014 = true := by
  decide +kernel
def t80013 : CertTree := (.conflictDup 1 4 7 10)
theorem t80013_ok : checkTreeNode 11 72 10 [1,3,7,9,0,2,0,5,8,6] [] [] t80013 = true := by
  decide +kernel
def t80012 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t80012_ok : checkTreeNode 11 72 10 [1,3,7,0,0,2,0,5,8,6] [9] [] t80012 = true := by
  decide +kernel
def t80011 : CertTree := (.conflictDup 5 7 7 9)
theorem t80011_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,5,6,7] [] [] t80011 = true := by
  decide +kernel
def t80010 : CertTree := (.advance 4 6 t118583)
theorem t80010_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,5,6,7] [] [] t80010 = true := by
  dsimp only [t80010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118583_ok]
  decide +kernel
def t80009 : CertTree := (.conflictDup 0 3 8 10)
theorem t80009_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,5,6,7] [] [] t80009 = true := by
  decide +kernel
def t80008 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80008_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,5,6,7] [9] [] t80008 = true := by
  decide +kernel
def t80007 : CertTree := (.conflictDup 5 7 7 9)
theorem t80007_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,5,6,7] [] [] t80007 = true := by
  decide +kernel
def t80006 : CertTree := (.conflictDup 4 6 7 9)
theorem t80006_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,5,6,7] [] [] t80006 = true := by
  decide +kernel
def t80005 : CertTree := (.conflictDup 0 3 8 10)
theorem t80005_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,5,6,7] [] [] t80005 = true := by
  decide +kernel
def t80004 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80004_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,5,6,7] [9] [] t80004 = true := by
  decide +kernel
def t80003 : CertTree := (.branch false t118579 [(2,t118580),(3,t118581),(6,t118582)])
theorem t80003_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,5,6,8] [] [] t80003 = true := by
  dsimp only [t80003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118579_ok,t118580_ok,t118581_ok,t118582_ok]
  decide +kernel
def t80002 : CertTree := (.conflictDup 6 8 8 10)
theorem t80002_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,5,6,8] [] [] t80002 = true := by
  decide +kernel
def t80001 : CertTree := (.conflictDup 4 6 7 9)
theorem t80001_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,5,6,8] [] [] t80001 = true := by
  decide +kernel
def t80000 : CertTree := (.conflictDup 1 4 7 10)
theorem t80000_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,5,6,8] [] [] t80000 = true := by
  decide +kernel
def t79999 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79999_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,5,6,8] [9] [] t79999 = true := by
  decide +kernel
def t79998 : CertTree := (.conflictDup 3 5 8 10)
theorem t79998_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,5,6,9] [] [] t79998 = true := by
  decide +kernel
def t79997 : CertTree := (.conflictDup 5 7 7 9)
theorem t79997_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,5,6,0] [] [] t79997 = true := by
  decide +kernel
def t79996 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t79996_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,5,6,0] [] [] t79996 = true := by
  decide +kernel
def t79995 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t79995_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,5,6,0] [9] [] t79995 = true := by
  decide +kernel
def t79994 : CertTree := (.branch false t118575 [(2,t118576),(3,t118577),(6,t118578)])
theorem t79994_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,5,9,7] [] [] t79994 = true := by
  dsimp only [t79994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118575_ok,t118576_ok,t118577_ok,t118578_ok]
  decide +kernel
def t79993 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t79993_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,5,0,7] [] [] t79993 = true := by
  decide +kernel
def t79992 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t79992_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,5,0,7] [] [] t79992 = true := by
  decide +kernel
def t79991 : CertTree := (.branch false t118571 [(3,t118572),(6,t118573),(8,t118574)])
theorem t79991_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,5,0,7] [] [] t79991 = true := by
  dsimp only [t79991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118571_ok,t118572_ok,t118573_ok,t118574_ok]
  decide +kernel
def t79990 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t79990_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,5,0,7] [9] [] t79990 = true := by
  decide +kernel
def t79989 : CertTree := (.branch false t118567 [(2,t118568),(3,t118569),(6,t118570)])
theorem t79989_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,5,7,9] [] [] t79989 = true := by
  dsimp only [t79989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118567_ok,t118568_ok,t118569_ok,t118570_ok]
  decide +kernel
def t79988 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79988_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,5,7,0] [] [] t79988 = true := by
  decide +kernel
def t79987 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79987_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,5,7,0] [] [] t79987 = true := by
  decide +kernel
def t79986 : CertTree := (.conflictDup 1 3 7 9)
theorem t79986_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,5,7,0] [] [] t79986 = true := by
  decide +kernel
def t79985 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t79985_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,5,7,0] [9] [] t79985 = true := by
  decide +kernel
def t79984 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t79984_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,5,8,7] [] [] t79984 = true := by
  decide +kernel
def t79983 : CertTree := (.conflictDup 3 5 8 10)
theorem t79983_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,5,8,7] [] [] t79983 = true := by
  decide +kernel
def t79982 : CertTree := (.conflictDup 2 4 8 10)
theorem t79982_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,5,8,7] [] [] t79982 = true := by
  decide +kernel
def t79981 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79981_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,5,8,7] [9] [] t79981 = true := by
  decide +kernel
def t79980 : CertTree := (.conflictDup 3 6 8 10)
theorem t79980_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,5,9,7] [] [] t79980 = true := by
  decide +kernel
def t79979 : CertTree := (.conflictDup 3 5 6 8)
theorem t79979_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,9,5,0,7] [] [] t79979 = true := by
  decide +kernel
def t79978 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t79978_ok : checkTreeNode 11 72 10 [1,3,9,6,8,2,0,5,0,7] [] [] t79978 = true := by
  decide +kernel
def t79977 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t79977_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,5,0,7] [9] [] t79977 = true := by
  decide +kernel
def t79976 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t79976_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,5,7,8] [] [] t79976 = true := by
  decide +kernel
def t79975 : CertTree := (.conflictDup 3 5 8 10)
theorem t79975_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,5,7,8] [] [] t79975 = true := by
  decide +kernel
def t79974 : CertTree := (.conflictDup 2 4 8 10)
theorem t79974_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,5,7,8] [] [] t79974 = true := by
  decide +kernel
def t79973 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79973_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,5,7,8] [9] [] t79973 = true := by
  decide +kernel
def t79972 : CertTree := (.advance 0 3 t118566)
theorem t79972_ok : checkTreeNode 11 72 10 [1,3,6,0,0,2,0,5,8,7] [] [] t79972 = true := by
  dsimp only [t79972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118566_ok]
  decide +kernel
def t46431 : CertTree := (.conflictDup 6 8 8 10)
theorem t46431_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,5,7,6] [] [] t46431 = true := by
  decide +kernel
def t46430 : CertTree := (.branch false t80035 [(2,t80036),(3,t80037),(6,t80038)])
theorem t46430_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,5,7,6] [] [] t46430 = true := by
  dsimp only [t46430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80035_ok,t80036_ok,t80037_ok,t80038_ok]
  decide +kernel
def t46429 : CertTree := (.branch false t80031 [(2,t80032),(4,t80033),(6,t80034)])
theorem t46429_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,5,7,6] [] [] t46429 = true := by
  dsimp only [t46429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80031_ok,t80032_ok,t80033_ok,t80034_ok]
  decide +kernel
def t46428 : CertTree := (.conflictDup 0 3 7 9)
theorem t46428_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,5,7,6] [] [] t46428 = true := by
  decide +kernel
def t46427 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46427_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,5,7,6] [8] [] t46427 = true := by
  decide +kernel
def t46426 : CertTree := (.advance 4 6 t80030)
theorem t46426_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,5,8,6] [] [] t46426 = true := by
  dsimp only [t46426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80030_ok]
  decide +kernel
def t46425 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t46425_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,5,0,6] [] [] t46425 = true := by
  decide +kernel
def t46424 : CertTree := (.advance 4 6 t80029)
theorem t46424_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,5,0,6] [] [] t46424 = true := by
  dsimp only [t46424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80029_ok]
  decide +kernel
def t46423 : CertTree := (.advance 4 6 t80028)
theorem t46423_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,5,0,6] [] [] t46423 = true := by
  dsimp only [t46423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80028_ok]
  decide +kernel
def t46422 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t46422_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,5,0,6] [8] [] t46422 = true := by
  decide +kernel
def t46421 : CertTree := (.branch false t80024 [(2,t80025),(4,t80026),(6,t80027)])
theorem t46421_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,5,8,6] [] [] t46421 = true := by
  dsimp only [t46421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80024_ok,t80025_ok,t80026_ok,t80027_ok]
  decide +kernel
def t46420 : CertTree := (.branch false t80020 [(2,t80021),(4,t80022),(8,t80023)])
theorem t46420_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,5,0,6] [] [] t46420 = true := by
  dsimp only [t46420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80020_ok,t80021_ok,t80022_ok,t80023_ok]
  decide +kernel
def t46419 : CertTree := (.branch false t80016 [(2,t80017),(6,t80018),(8,t80019)])
theorem t46419_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,5,0,6] [] [] t46419 = true := by
  dsimp only [t46419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80016_ok,t80017_ok,t80018_ok,t80019_ok]
  decide +kernel
def t46418 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46418_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,5,0,6] [] [] t46418 = true := by
  decide +kernel
def t46417 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46417_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,5,0,6] [8] [] t46417 = true := by
  decide +kernel
def t46416 : CertTree := (.branch false t80012 [(3,t80013),(4,t80014),(6,t80015)])
theorem t46416_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,0,5,8,6] [] [] t46416 = true := by
  dsimp only [t46416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80012_ok,t80013_ok,t80014_ok,t80015_ok]
  decide +kernel
def t46415 : CertTree := (.conflictDup 1 3 5 7)
theorem t46415_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,8,5,0,6] [] [] t46415 = true := by
  decide +kernel
def t46414 : CertTree := (.conflictDup 1 3 4 6)
theorem t46414_ok : checkTreeNode 11 72 9 [1,3,7,0,8,2,0,5,0,6] [] [] t46414 = true := by
  decide +kernel
def t46413 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46413_ok : checkTreeNode 11 72 9 [1,3,7,8,0,2,0,5,0,6] [] [] t46413 = true := by
  decide +kernel
def t46412 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46412_ok : checkTreeNode 11 72 9 [1,3,7,0,0,2,0,5,0,6] [8] [] t46412 = true := by
  decide +kernel
def t46411 : CertTree := (.conflictDup 6 8 8 10)
theorem t46411_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,5,6,7] [] [] t46411 = true := by
  decide +kernel
def t46410 : CertTree := (.branch false t80008 [(2,t80009),(3,t80010),(6,t80011)])
theorem t46410_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,5,6,7] [] [] t46410 = true := by
  dsimp only [t46410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80008_ok,t80009_ok,t80010_ok,t80011_ok]
  decide +kernel
def t46409 : CertTree := (.branch false t80004 [(2,t80005),(4,t80006),(6,t80007)])
theorem t46409_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,5,6,7] [] [] t46409 = true := by
  dsimp only [t46409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80004_ok,t80005_ok,t80006_ok,t80007_ok]
  decide +kernel
def t46408 : CertTree := (.conflictDup 1 3 7 9)
theorem t46408_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,5,6,7] [] [] t46408 = true := by
  decide +kernel
def t46407 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46407_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,5,6,7] [8] [] t46407 = true := by
  decide +kernel
def t46406 : CertTree := (.advance 4 6 t80003)
theorem t46406_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,5,6,8] [] [] t46406 = true := by
  dsimp only [t46406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80003_ok]
  decide +kernel
def t46405 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t46405_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,5,6,0] [] [] t46405 = true := by
  decide +kernel
def t46404 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t46404_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,5,6,0] [] [] t46404 = true := by
  decide +kernel
def t46403 : CertTree := (.conflictDup 1 3 7 9)
theorem t46403_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,5,6,0] [] [] t46403 = true := by
  decide +kernel
def t46402 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t46402_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,5,6,0] [8] [] t46402 = true := by
  decide +kernel
def t46401 : CertTree := (.branch false t79999 [(2,t80000),(4,t80001),(6,t80002)])
theorem t46401_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,5,6,8] [] [] t46401 = true := by
  dsimp only [t46401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79999_ok,t80000_ok,t80001_ok,t80002_ok]
  decide +kernel
def t46400 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46400_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,5,6,0] [] [] t46400 = true := by
  decide +kernel
def t46399 : CertTree := (.branch false t79995 [(2,t79996),(6,t79997),(9,t79998)])
theorem t46399_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,5,6,0] [] [] t46399 = true := by
  dsimp only [t46399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79995_ok,t79996_ok,t79997_ok,t79998_ok]
  decide +kernel
def t46398 : CertTree := (.conflictDup 1 3 7 9)
theorem t46398_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,5,6,0] [] [] t46398 = true := by
  decide +kernel
def t46397 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46397_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,5,6,0] [8] [] t46397 = true := by
  decide +kernel
def t46396 : CertTree := (.branch false t79990 [(2,t79991),(3,t79992),(6,t79993),(8,t79994)])
theorem t46396_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,5,0,7] [] [] t46396 = true := by
  dsimp only [t46396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79990_ok,t79991_ok,t79992_ok,t79993_ok,t79994_ok]
  decide +kernel
def t46395 : CertTree := (.branch false t79985 [(2,t79986),(3,t79987),(6,t79988),(9,t79989)])
theorem t46395_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,5,7,0] [] [] t46395 = true := by
  dsimp only [t46395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79985_ok,t79986_ok,t79987_ok,t79988_ok,t79989_ok]
  decide +kernel
def t46394 : CertTree := (.branch false t79981 [(2,t79982),(4,t79983),(6,t79984)])
theorem t46394_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,5,8,7] [] [] t46394 = true := by
  dsimp only [t46394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79981_ok,t79982_ok,t79983_ok,t79984_ok]
  decide +kernel
def t46393 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t46393_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,5,0,7] [] [] t46393 = true := by
  decide +kernel
def t46392 : CertTree := (.branch false t79977 [(2,t79978),(6,t79979),(8,t79980)])
theorem t46392_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,5,0,7] [] [] t46392 = true := by
  dsimp only [t46392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79977_ok,t79978_ok,t79979_ok,t79980_ok]
  decide +kernel
def t46391 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46391_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,5,0,7] [] [] t46391 = true := by
  decide +kernel
def t46390 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46390_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,5,0,7] [8] [] t46390 = true := by
  decide +kernel
def t46389 : CertTree := (.branch false t79973 [(2,t79974),(4,t79975),(6,t79976)])
theorem t46389_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,5,7,8] [] [] t46389 = true := by
  dsimp only [t46389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79973_ok,t79974_ok,t79975_ok,t79976_ok]
  decide +kernel
def t46388 : CertTree := (.dual 33 [(1,p 0xa94a48a520528e29462641483c718838c2),(3,p 0x2a529229481e314824418820c2)] [])
theorem t46388_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,5,7,0] [] [] t46388 = true := by
  decide +kernel
def t46387 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t46387_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,5,7,0] [] [] t46387 = true := by
  decide +kernel
def t46386 : CertTree := (.conflictDup 0 3 7 9)
theorem t46386_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,5,7,0] [] [] t46386 = true := by
  decide +kernel
def t46385 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46385_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,5,7,0] [8] [] t46385 = true := by
  decide +kernel
def t46384 : CertTree := (.advance 1 3 t79972)
theorem t46384_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,0,5,8,7] [] [] t46384 = true := by
  dsimp only [t46384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79972_ok]
  decide +kernel
def t46383 : CertTree := (.conflictDup 0 3 5 7)
theorem t46383_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,8,5,0,7] [] [] t46383 = true := by
  decide +kernel
def t46382 : CertTree := (.conflictDup 0 3 4 6)
theorem t46382_ok : checkTreeNode 11 72 9 [1,3,6,0,8,2,0,5,0,7] [] [] t46382 = true := by
  decide +kernel
def t46381 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46381_ok : checkTreeNode 11 72 9 [1,3,6,8,0,2,0,5,0,7] [] [] t46381 = true := by
  decide +kernel
def t46380 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46380_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,0,5,0,7] [8] [] t46380 = true := by
  decide +kernel
def t23075 : CertTree := (.branch false t46427 [(2,t46428),(3,t46429),(4,t46430),(6,t46431)])
theorem t23075_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,5,7,6] [] [] t23075 = true := by
  dsimp only [t23075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46427_ok,t46428_ok,t46429_ok,t46430_ok,t46431_ok]
  decide +kernel
def t23074 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c44d24418820c2)] [])
theorem t23074_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,5,0,6] [] [] t23074 = true := by
  decide +kernel
def t23073 : CertTree := (.branch false t46422 [(2,t46423),(3,t46424),(6,t46425),(8,t46426)])
theorem t23073_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,5,0,6] [] [] t23073 = true := by
  dsimp only [t23073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46422_ok,t46423_ok,t46424_ok,t46425_ok,t46426_ok]
  decide +kernel
def t23072 : CertTree := (.branch false t46417 [(2,t46418),(4,t46419),(6,t46420),(8,t46421)])
theorem t23072_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,5,0,6] [] [] t23072 = true := by
  dsimp only [t23072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46417_ok,t46418_ok,t46419_ok,t46420_ok,t46421_ok]
  decide +kernel
def t23071 : CertTree := (.branch false t46412 [(3,t46413),(4,t46414),(6,t46415),(8,t46416)])
theorem t23071_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,5,0,6] [] [] t23071 = true := by
  dsimp only [t23071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46412_ok,t46413_ok,t46414_ok,t46415_ok,t46416_ok]
  decide +kernel
def t23070 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t23070_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,5,0,6] [7] [] t23070 = true := by
  decide +kernel
def t23069 : CertTree := (.branch false t46407 [(2,t46408),(3,t46409),(4,t46410),(6,t46411)])
theorem t23069_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,5,6,7] [] [] t23069 = true := by
  dsimp only [t23069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46407_ok,t46408_ok,t46409_ok,t46410_ok,t46411_ok]
  decide +kernel
def t23068 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t23068_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,5,6,0] [] [] t23068 = true := by
  decide +kernel
def t23067 : CertTree := (.branch false t46402 [(2,t46403),(3,t46404),(6,t46405),(9,t46406)])
theorem t23067_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,5,6,0] [] [] t23067 = true := by
  dsimp only [t23067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46402_ok,t46403_ok,t46404_ok,t46405_ok,t46406_ok]
  decide +kernel
def t23066 : CertTree := (.branch false t46397 [(2,t46398),(4,t46399),(6,t46400),(9,t46401)])
theorem t23066_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,5,6,0] [] [] t23066 = true := by
  dsimp only [t23066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46397_ok,t46398_ok,t46399_ok,t46400_ok,t46401_ok]
  decide +kernel
def t23065 : CertTree := (.conflictDup 0 3 7 9)
theorem t23065_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,5,6,0] [] [] t23065 = true := by
  decide +kernel
def t23064 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t23064_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,5,6,0] [7] [] t23064 = true := by
  decide +kernel
def t23063 : CertTree := (.advance 4 6 t46396)
theorem t23063_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,5,0,7] [] [] t23063 = true := by
  dsimp only [t23063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46396_ok]
  decide +kernel
def t23062 : CertTree := (.advance 4 6 t46395)
theorem t23062_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,5,7,0] [] [] t23062 = true := by
  dsimp only [t23062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46395_ok]
  decide +kernel
def t23061 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t23061_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,7,5,0,0] [] [] t23061 = true := by
  decide +kernel
def t23060 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23060_ok : checkTreeNode 11 72 8 [1,3,0,7,6,2,0,5,0,0] [] [] t23060 = true := by
  decide +kernel
def t23059 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t23059_ok : checkTreeNode 11 72 8 [1,3,7,0,6,2,0,5,0,0] [] [] t23059 = true := by
  decide +kernel
def t23058 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t23058_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,5,0,0] [7] [] t23058 = true := by
  decide +kernel
def t23057 : CertTree := (.branch false t46390 [(2,t46391),(4,t46392),(6,t46393),(8,t46394)])
theorem t23057_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,5,0,7] [] [] t23057 = true := by
  dsimp only [t23057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46390_ok,t46391_ok,t46392_ok,t46393_ok,t46394_ok]
  decide +kernel
def t23056 : CertTree := (.branch false t46385 [(2,t46386),(4,t46387),(6,t46388),(9,t46389)])
theorem t23056_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,5,7,0] [] [] t23056 = true := by
  dsimp only [t23056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46385_ok,t46386_ok,t46387_ok,t46388_ok,t46389_ok]
  decide +kernel
def t23055 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t23055_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,7,5,0,0] [] [] t23055 = true := by
  decide +kernel
def t23054 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23054_ok : checkTreeNode 11 72 8 [1,3,0,6,7,2,0,5,0,0] [] [] t23054 = true := by
  decide +kernel
def t23053 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23053_ok : checkTreeNode 11 72 8 [1,3,7,6,0,2,0,5,0,0] [] [] t23053 = true := by
  decide +kernel
def t23052 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23052_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,5,0,0] [7] [] t23052 = true := by
  decide +kernel
def t23051 : CertTree := (.branch false t46380 [(3,t46381),(4,t46382),(6,t46383),(8,t46384)])
theorem t23051_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,5,0,7] [] [] t23051 = true := by
  dsimp only [t23051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46380_ok,t46381_ok,t46382_ok,t46383_ok,t46384_ok]
  decide +kernel
def t23050 : CertTree := (.dual 2 [(1,p 0x2a52923c73986922106)] [])
theorem t23050_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,5,7,0] [] [] t23050 = true := by
  decide +kernel
def t23049 : CertTree := (.conflictDup 1 3 5 7)
theorem t23049_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,7,5,0,0] [] [] t23049 = true := by
  decide +kernel
def t23048 : CertTree := (.conflictDup 1 3 4 6)
theorem t23048_ok : checkTreeNode 11 72 8 [1,3,6,0,7,2,0,5,0,0] [] [] t23048 = true := by
  decide +kernel
def t23047 : CertTree := (.dual 16 [(1,p 0xaaa52504c939878c520628c3144),(1,p 0xaaa5250448398394a),(1,p 0xaaa52503c7398314a),(1,p 0x2a52523c7398314a),(5,p 0x5294)] [])
theorem t23047_ok : checkTreeNode 11 72 8 [1,3,6,7,0,2,0,5,0,0] [] [] t23047 = true := by
  decide +kernel
def t23046 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t23046_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,5,0,0] [7] [] t23046 = true := by
  decide +kernel
def t8925 : CertTree := (.branch false t23070 [(2,t23071),(3,t23072),(4,t23073),(6,t23074),(8,t23075)])
theorem t8925_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,5,0,6] [] [] t8925 = true := by
  dsimp only [t8925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23070_ok,t23071_ok,t23072_ok,t23073_ok,t23074_ok,t23075_ok]
  decide +kernel
def t8924 : CertTree := (.branch false t23064 [(2,t23065),(3,t23066),(4,t23067),(6,t23068),(9,t23069)])
theorem t8924_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,5,6,0] [] [] t8924 = true := by
  dsimp only [t8924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23064_ok,t23065_ok,t23066_ok,t23067_ok,t23068_ok,t23069_ok]
  decide +kernel
def t8923 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t8923_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,6,5,0,0] [] [] t8923 = true := by
  decide +kernel
def t8922 : CertTree := (.branch false t23058 [(2,t23059),(3,t23060),(6,t23061),(8,t23062),(9,t23063)])
theorem t8922_ok : checkTreeNode 11 72 7 [1,3,0,0,6,2,0,5,0,0] [] [] t8922 = true := by
  dsimp only [t8922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23058_ok,t23059_ok,t23060_ok,t23061_ok,t23062_ok,t23063_ok]
  decide +kernel
def t8921 : CertTree := (.branch false t23052 [(2,t23053),(4,t23054),(6,t23055),(8,t23056),(9,t23057)])
theorem t8921_ok : checkTreeNode 11 72 7 [1,3,0,6,0,2,0,5,0,0] [] [] t8921 = true := by
  dsimp only [t8921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23052_ok,t23053_ok,t23054_ok,t23055_ok,t23056_ok,t23057_ok]
  decide +kernel
def t8920 : CertTree := (.branch false t23046 [(3,t23047),(4,t23048),(6,t23049),(8,t23050),(9,t23051)])
theorem t8920_ok : checkTreeNode 11 72 7 [1,3,6,0,0,2,0,5,0,0] [] [] t8920 = true := by
  dsimp only [t8920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23046_ok,t23047_ok,t23048_ok,t23049_ok,t23050_ok,t23051_ok]
  decide +kernel
def t8919 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t8919_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,5,0,0] [6] [] t8919 = true := by
  decide +kernel
def t2727 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2727_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,0,0,4] [5] [] t2727 = true := by
  decide +kernel
def t2689 : CertTree := (.branch false t8919 [(2,t8920),(3,t8921),(4,t8922),(6,t8923),(8,t8924),(9,t8925)])
theorem t2689_ok : checkTreeNode 11 72 6 [1,3,0,0,0,2,0,5,0,0] [] [] t2689 = true := by
  dsimp only [t2689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8919_ok,t8920_ok,t8921_ok,t8922_ok,t8923_ok,t8924_ok,t8925_ok]
  decide +kernel
end Pure11L72
