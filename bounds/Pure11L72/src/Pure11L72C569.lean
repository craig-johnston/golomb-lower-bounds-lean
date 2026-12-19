import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t217026 : CertTree := (.conflictDup 4 7 7 10)
theorem t217026_ok : checkTreeNode 11 72 14 [10,1,3,0,9,7,5,13,6,2] [] [] t217026 = true := by
  decide +kernel
def t217025 : CertTree := (.conflictDup 2 4 4 6)
theorem t217025_ok : checkTreeNode 11 72 14 [10,1,3,13,9,7,5,0,6,2] [] [] t217025 = true := by
  decide +kernel
def t217024 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217024_ok : checkTreeNode 11 72 14 [10,1,3,0,9,7,5,0,6,2] [13] [] t217024 = true := by
  decide +kernel
def t201876 : CertTree := (.conflictDup 6 8 8 10)
theorem t201876_ok : checkTreeNode 11 72 13 [7,1,3,0,6,10,9,5,12,2] [] [] t201876 = true := by
  decide +kernel
def t201875 : CertTree := (.conflictDup 1 4 4 6)
theorem t201875_ok : checkTreeNode 11 72 13 [7,1,3,12,6,10,9,5,0,2] [] [] t201875 = true := by
  decide +kernel
def t201874 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201874_ok : checkTreeNode 11 72 13 [7,1,3,0,6,10,9,5,0,2] [12] [] t201874 = true := by
  decide +kernel
def t201873 : CertTree := (.branch false t217024 [(3,t217025),(7,t217026)])
theorem t201873_ok : checkTreeNode 11 72 13 [10,1,3,0,9,7,5,0,6,2] [] [] t201873 = true := by
  dsimp only [t201873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217024_ok,t217025_ok,t217026_ok]
  decide +kernel
def t201872 : CertTree := (.conflictDup 6 8 8 10)
theorem t201872_ok : checkTreeNode 11 72 13 [7,1,3,0,6,10,5,9,12,2] [] [] t201872 = true := by
  decide +kernel
def t201871 : CertTree := (.conflictDup 2 4 5 7)
theorem t201871_ok : checkTreeNode 11 72 13 [7,1,3,12,6,10,5,9,0,2] [] [] t201871 = true := by
  decide +kernel
def t201870 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201870_ok : checkTreeNode 11 72 13 [7,1,3,0,6,10,5,9,0,2] [12] [] t201870 = true := by
  decide +kernel
def t201869 : CertTree := (.conflictDup 4 6 8 10)
theorem t201869_ok : checkTreeNode 11 72 13 [7,1,3,0,9,5,10,6,12,2] [] [] t201869 = true := by
  decide +kernel
def t201868 : CertTree := (.conflictDup 1 4 6 8)
theorem t201868_ok : checkTreeNode 11 72 13 [7,1,3,12,9,5,10,6,0,2] [] [] t201868 = true := by
  decide +kernel
def t201867 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201867_ok : checkTreeNode 11 72 13 [7,1,3,0,9,5,10,6,0,2] [12] [] t201867 = true := by
  decide +kernel
def t201866 : CertTree := (.conflictDup 4 6 8 10)
theorem t201866_ok : checkTreeNode 11 72 13 [6,1,3,0,9,5,11,8,12,2] [] [] t201866 = true := by
  decide +kernel
def t201865 : CertTree := (.conflictDup 2 5 5 8)
theorem t201865_ok : checkTreeNode 11 72 13 [6,1,3,12,9,5,11,8,0,2] [] [] t201865 = true := by
  decide +kernel
def t201864 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201864_ok : checkTreeNode 11 72 13 [6,1,3,0,9,5,11,8,0,2] [12] [] t201864 = true := by
  decide +kernel
def t175330 : CertTree := (.conflictDup 4 6 8 10)
theorem t175330_ok : checkTreeNode 11 72 12 [8,1,3,0,6,7,10,5,11,2] [] [] t175330 = true := by
  decide +kernel
def t175329 : CertTree := (.conflictDup 1 4 6 8)
theorem t175329_ok : checkTreeNode 11 72 12 [8,1,3,11,6,7,10,5,0,2] [] [] t175329 = true := by
  decide +kernel
def t175328 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175328_ok : checkTreeNode 11 72 12 [8,1,3,0,6,7,10,5,0,2] [11] [] t175328 = true := by
  decide +kernel
def t175327 : CertTree := (.branch false t201874 [(3,t201875),(8,t201876)])
theorem t175327_ok : checkTreeNode 11 72 12 [7,1,3,0,6,10,9,5,0,2] [] [] t175327 = true := by
  dsimp only [t175327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201874_ok,t201875_ok,t201876_ok]
  decide +kernel
def t175326 : CertTree := (.advance 5 7 t201873)
theorem t175326_ok : checkTreeNode 11 72 12 [10,1,3,0,9,7,5,0,6,2] [] [] t175326 = true := by
  dsimp only [t175326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201873_ok]
  decide +kernel
def t175325 : CertTree := (.branch false t201870 [(3,t201871),(8,t201872)])
theorem t175325_ok : checkTreeNode 11 72 12 [7,1,3,0,6,10,5,9,0,2] [] [] t175325 = true := by
  dsimp only [t175325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201870_ok,t201871_ok,t201872_ok]
  decide +kernel
def t175324 : CertTree := (.branch false t201867 [(3,t201868),(8,t201869)])
theorem t175324_ok : checkTreeNode 11 72 12 [7,1,3,0,9,5,10,6,0,2] [] [] t175324 = true := by
  dsimp only [t175324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201867_ok,t201868_ok,t201869_ok]
  decide +kernel
def t175323 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t175323_ok : checkTreeNode 11 72 12 [6,1,3,0,9,5,0,8,11,2] [] [] t175323 = true := by
  decide +kernel
def t175322 : CertTree := (.branch false t201864 [(3,t201865),(8,t201866)])
theorem t175322_ok : checkTreeNode 11 72 12 [6,1,3,0,9,5,11,8,0,2] [] [] t175322 = true := by
  dsimp only [t175322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201864_ok,t201865_ok,t201866_ok]
  decide +kernel
def t175321 : CertTree := (.conflictDup 2 4 4 6)
theorem t175321_ok : checkTreeNode 11 72 12 [6,1,3,11,9,5,0,8,0,2] [] [] t175321 = true := by
  decide +kernel
def t175320 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t175320_ok : checkTreeNode 11 72 12 [6,1,3,0,9,5,0,8,0,2] [11] [] t175320 = true := by
  decide +kernel
def t140761 : CertTree := (.conflictDup 0 3 8 10)
theorem t140761_ok : checkTreeNode 11 72 11 [8,1,3,0,7,6,0,5,10,2] [] [] t140761 = true := by
  decide +kernel
def t140760 : CertTree := (.dual 4 [(1,p 0x2a52502c420c2104)] [])
theorem t140760_ok : checkTreeNode 11 72 11 [8,1,3,0,7,6,10,5,0,2] [] [] t140760 = true := by
  decide +kernel
def t140759 : CertTree := (.conflictDup 2 4 4 6)
theorem t140759_ok : checkTreeNode 11 72 11 [8,1,3,10,7,6,0,5,0,2] [] [] t140759 = true := by
  decide +kernel
def t140758 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t140758_ok : checkTreeNode 11 72 11 [8,1,3,0,7,6,0,5,0,2] [10] [] t140758 = true := by
  decide +kernel
def t140757 : CertTree := (.conflictDup 0 3 8 10)
theorem t140757_ok : checkTreeNode 11 72 11 [8,1,3,0,6,7,0,5,10,2] [] [] t140757 = true := by
  decide +kernel
def t140756 : CertTree := (.branch false t175328 [(3,t175329),(8,t175330)])
theorem t140756_ok : checkTreeNode 11 72 11 [8,1,3,0,6,7,10,5,0,2] [] [] t140756 = true := by
  dsimp only [t140756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175328_ok,t175329_ok,t175330_ok]
  decide +kernel
def t140755 : CertTree := (.conflictDup 2 4 4 6)
theorem t140755_ok : checkTreeNode 11 72 11 [8,1,3,10,6,7,0,5,0,2] [] [] t140755 = true := by
  decide +kernel
def t140754 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t140754_ok : checkTreeNode 11 72 11 [8,1,3,0,6,7,0,5,0,2] [10] [] t140754 = true := by
  decide +kernel
def t140753 : CertTree := (.dual 10003 [(1429,p 0x44731458a41852082102),(2857,p 0x318c)] [])
theorem t140753_ok : checkTreeNode 11 72 11 [7,1,3,0,6,0,9,5,10,2] [] [] t140753 = true := by
  decide +kernel
def t140752 : CertTree := (.advance 0 3 t175327)
theorem t140752_ok : checkTreeNode 11 72 11 [7,1,3,0,6,10,9,5,0,2] [] [] t140752 = true := by
  dsimp only [t140752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175327_ok]
  decide +kernel
def t140751 : CertTree := (.conflictDup 1 4 6 8)
theorem t140751_ok : checkTreeNode 11 72 11 [7,1,3,10,6,0,9,5,0,2] [] [] t140751 = true := by
  decide +kernel
def t140750 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140750_ok : checkTreeNode 11 72 11 [7,1,3,0,6,0,9,5,0,2] [10] [] t140750 = true := by
  decide +kernel
def t140749 : CertTree := (.conflictDup 4 6 7 9)
theorem t140749_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,0,5,10,2] [] [] t140749 = true := by
  decide +kernel
def t140748 : CertTree := (.conflictDup 4 6 6 8)
theorem t140748_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,10,5,0,2] [] [] t140748 = true := by
  decide +kernel
def t140747 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t140747_ok : checkTreeNode 11 72 11 [7,1,3,10,6,9,0,5,0,2] [] [] t140747 = true := by
  decide +kernel
def t140746 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t140746_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,0,5,0,2] [10] [] t140746 = true := by
  decide +kernel
def t140745 : CertTree := (.conflictDup 4 6 7 9)
theorem t140745_ok : checkTreeNode 11 72 11 [0,1,3,0,9,7,5,10,6,2] [] [] t140745 = true := by
  decide +kernel
def t140744 : CertTree := (.dual 30 [(1,p 0x2a520e290610828b),(2,p 0x152907108309),(2,p 0x148407),(1,p 0x5),(9,p 0x3)] [])
theorem t140744_ok : checkTreeNode 11 72 11 [0,1,3,10,9,7,5,0,6,2] [] [] t140744 = true := by
  decide +kernel
def t140743 : CertTree := (.advance 0 2 t175326)
theorem t140743_ok : checkTreeNode 11 72 11 [10,1,3,0,9,7,5,0,6,2] [] [] t140743 = true := by
  dsimp only [t140743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175326_ok]
  decide +kernel
def t140742 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t140742_ok : checkTreeNode 11 72 11 [0,1,3,0,9,7,5,0,6,2] [10] [] t140742 = true := by
  decide +kernel
def t140741 : CertTree := (.dual 10003 [(1429,p 0x44731458a41852082102),(2857,p 0x318c)] [])
theorem t140741_ok : checkTreeNode 11 72 11 [7,1,3,0,6,0,5,9,10,2] [] [] t140741 = true := by
  decide +kernel
def t140740 : CertTree := (.advance 0 3 t175325)
theorem t140740_ok : checkTreeNode 11 72 11 [7,1,3,0,6,10,5,9,0,2] [] [] t140740 = true := by
  dsimp only [t140740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175325_ok]
  decide +kernel
def t140739 : CertTree := (.conflictDup 1 4 6 8)
theorem t140739_ok : checkTreeNode 11 72 11 [7,1,3,10,6,0,5,9,0,2] [] [] t140739 = true := by
  decide +kernel
def t140738 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140738_ok : checkTreeNode 11 72 11 [7,1,3,0,6,0,5,9,0,2] [10] [] t140738 = true := by
  decide +kernel
def t140737 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t140737_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,5,0,10,2] [] [] t140737 = true := by
  decide +kernel
def t140736 : CertTree := (.conflictDup 4 6 6 8)
theorem t140736_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,5,10,0,2] [] [] t140736 = true := by
  decide +kernel
def t140735 : CertTree := (.conflictDup 1 4 5 7)
theorem t140735_ok : checkTreeNode 11 72 11 [7,1,3,10,6,9,5,0,0,2] [] [] t140735 = true := by
  decide +kernel
def t140734 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t140734_ok : checkTreeNode 11 72 11 [7,1,3,0,6,9,5,0,0,2] [10] [] t140734 = true := by
  decide +kernel
def t140733 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t140733_ok : checkTreeNode 11 72 11 [7,1,3,0,9,5,0,6,10,2] [] [] t140733 = true := by
  decide +kernel
def t140732 : CertTree := (.advance 0 3 t175324)
theorem t140732_ok : checkTreeNode 11 72 11 [7,1,3,0,9,5,10,6,0,2] [] [] t140732 = true := by
  dsimp only [t140732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175324_ok]
  decide +kernel
def t140731 : CertTree := (.conflictDup 1 4 4 6)
theorem t140731_ok : checkTreeNode 11 72 11 [7,1,3,10,9,5,0,6,0,2] [] [] t140731 = true := by
  decide +kernel
def t140730 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t140730_ok : checkTreeNode 11 72 11 [7,1,3,0,9,5,0,6,0,2] [10] [] t140730 = true := by
  decide +kernel
def t140729 : CertTree := (.branch false t175320 [(3,t175321),(6,t175322),(8,t175323)])
theorem t140729_ok : checkTreeNode 11 72 11 [6,1,3,0,9,5,0,8,0,2] [] [] t140729 = true := by
  dsimp only [t140729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175320_ok,t175321_ok,t175322_ok,t175323_ok]
  decide +kernel
def t101439 : CertTree := (.branch false t140758 [(3,t140759),(6,t140760),(8,t140761)])
theorem t101439_ok : checkTreeNode 11 72 10 [8,1,3,0,7,6,0,5,0,2] [] [] t101439 = true := by
  dsimp only [t101439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140758_ok,t140759_ok,t140760_ok,t140761_ok]
  decide +kernel
def t101438 : CertTree := (.branch false t140754 [(3,t140755),(6,t140756),(8,t140757)])
theorem t101438_ok : checkTreeNode 11 72 10 [8,1,3,0,6,7,0,5,0,2] [] [] t101438 = true := by
  dsimp only [t101438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140754_ok,t140755_ok,t140756_ok,t140757_ok]
  decide +kernel
def t101437 : CertTree := (.conflictDup 0 3 8 10)
theorem t101437_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,0,5,9,2] [] [] t101437 = true := by
  decide +kernel
def t101436 : CertTree := (.branch false t140750 [(3,t140751),(5,t140752),(8,t140753)])
theorem t101436_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,9,5,0,2] [] [] t101436 = true := by
  dsimp only [t101436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140750_ok,t140751_ok,t140752_ok,t140753_ok]
  decide +kernel
def t101435 : CertTree := (.branch false t140746 [(3,t140747),(6,t140748),(8,t140749)])
theorem t101435_ok : checkTreeNode 11 72 10 [7,1,3,0,6,9,0,5,0,2] [] [] t101435 = true := by
  dsimp only [t101435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140746_ok,t140747_ok,t140748_ok,t140749_ok]
  decide +kernel
def t101434 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101434_ok : checkTreeNode 11 72 10 [7,1,3,9,6,0,0,5,0,2] [] [] t101434 = true := by
  decide +kernel
def t101433 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101433_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,0,5,0,2] [9] [] t101433 = true := by
  decide +kernel
def t101432 : CertTree := (.dual 30 [(1,p 0x44f18830a410b),(2,p 0x3cd1483084109),(2,p 0x68a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t101432_ok : checkTreeNode 11 72 10 [0,1,3,0,0,7,5,9,6,2] [] [] t101432 = true := by
  decide +kernel
def t101431 : CertTree := (.branch false t140742 [(0,t140743),(3,t140744),(7,t140745)])
theorem t101431_ok : checkTreeNode 11 72 10 [0,1,3,0,9,7,5,0,6,2] [] [] t101431 = true := by
  dsimp only [t101431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140742_ok,t140743_ok,t140744_ok,t140745_ok]
  decide +kernel
def t101430 : CertTree := (.conflictDup 2 4 5 7)
theorem t101430_ok : checkTreeNode 11 72 10 [0,1,3,9,0,7,5,0,6,2] [] [] t101430 = true := by
  decide +kernel
def t101429 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t101429_ok : checkTreeNode 11 72 10 [9,1,3,0,0,7,5,0,6,2] [] [] t101429 = true := by
  decide +kernel
def t101428 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t101428_ok : checkTreeNode 11 72 10 [0,1,3,0,0,7,5,0,6,2] [9] [] t101428 = true := by
  decide +kernel
def t101427 : CertTree := (.conflictDup 0 3 8 10)
theorem t101427_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,5,0,9,2] [] [] t101427 = true := by
  decide +kernel
def t101426 : CertTree := (.branch false t140738 [(3,t140739),(5,t140740),(8,t140741)])
theorem t101426_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,5,9,0,2] [] [] t101426 = true := by
  dsimp only [t101426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140738_ok,t140739_ok,t140740_ok,t140741_ok]
  decide +kernel
def t101425 : CertTree := (.branch false t140734 [(3,t140735),(7,t140736),(8,t140737)])
theorem t101425_ok : checkTreeNode 11 72 10 [7,1,3,0,6,9,5,0,0,2] [] [] t101425 = true := by
  dsimp only [t101425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140734_ok,t140735_ok,t140736_ok,t140737_ok]
  decide +kernel
def t101424 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101424_ok : checkTreeNode 11 72 10 [7,1,3,9,6,0,5,0,0,2] [] [] t101424 = true := by
  decide +kernel
def t101423 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101423_ok : checkTreeNode 11 72 10 [7,1,3,0,6,0,5,0,0,2] [9] [] t101423 = true := by
  decide +kernel
def t101422 : CertTree := (.dual 10003 [(1429,p 0x2a420e3c731458a41852082102),(4285,p 0x8420318c)] [])
theorem t101422_ok : checkTreeNode 11 72 10 [6,1,3,0,8,0,5,0,9,2] [] [] t101422 = true := by
  decide +kernel
def t101421 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731458a41852082102),(1,p 0x1494863182108),(2,p 0x318c)] [])
theorem t101421_ok : checkTreeNode 11 72 10 [6,1,3,0,8,0,5,9,0,2] [] [] t101421 = true := by
  decide +kernel
def t101420 : CertTree := (.dual 4 [(1,p 0xaa2420e24420c2104),(1,p 0x5484202108)] [])
theorem t101420_ok : checkTreeNode 11 72 10 [6,1,3,0,8,9,5,0,0,2] [] [] t101420 = true := by
  decide +kernel
def t101419 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101419_ok : checkTreeNode 11 72 10 [6,1,3,9,8,0,5,0,0,2] [] [] t101419 = true := by
  decide +kernel
def t101418 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101418_ok : checkTreeNode 11 72 10 [6,1,3,0,8,0,5,0,0,2] [9] [] t101418 = true := by
  decide +kernel
def t101417 : CertTree := (.conflictDup 0 3 8 10)
theorem t101417_ok : checkTreeNode 11 72 10 [7,1,3,0,0,5,0,6,9,2] [] [] t101417 = true := by
  decide +kernel
def t101416 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262268c41862082902),(3,p 0xa94940d24420c2104)] [])
theorem t101416_ok : checkTreeNode 11 72 10 [7,1,3,0,0,5,9,6,0,2] [] [] t101416 = true := by
  decide +kernel
def t101415 : CertTree := (.branch false t140730 [(3,t140731),(6,t140732),(8,t140733)])
theorem t101415_ok : checkTreeNode 11 72 10 [7,1,3,0,9,5,0,6,0,2] [] [] t101415 = true := by
  dsimp only [t101415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140730_ok,t140731_ok,t140732_ok,t140733_ok]
  decide +kernel
def t101414 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t101414_ok : checkTreeNode 11 72 10 [7,1,3,9,0,5,0,6,0,2] [] [] t101414 = true := by
  decide +kernel
def t101413 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t101413_ok : checkTreeNode 11 72 10 [7,1,3,0,0,5,0,6,0,2] [9] [] t101413 = true := by
  decide +kernel
def t101412 : CertTree := (.dual 4 [(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108)] [])
theorem t101412_ok : checkTreeNode 11 72 10 [6,1,3,0,0,5,0,8,9,2] [] [] t101412 = true := by
  decide +kernel
def t101411 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x2929162108),(1,p 0x294a)] [])
theorem t101411_ok : checkTreeNode 11 72 10 [6,1,3,0,0,5,9,8,0,2] [] [] t101411 = true := by
  decide +kernel
def t101410 : CertTree := (.advance 0 3 t140729)
theorem t101410_ok : checkTreeNode 11 72 10 [6,1,3,0,9,5,0,8,0,2] [] [] t101410 = true := by
  dsimp only [t101410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140729_ok]
  decide +kernel
def t101409 : CertTree := (.dual 2 [(1,p 0x52523c7398314a)] [])
theorem t101409_ok : checkTreeNode 11 72 10 [6,1,3,9,0,5,0,8,0,2] [] [] t101409 = true := by
  decide +kernel
def t101408 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t101408_ok : checkTreeNode 11 72 10 [6,1,3,0,0,5,0,8,0,2] [9] [] t101408 = true := by
  decide +kernel
def t62577 : CertTree := (.conflictDup 4 6 7 9)
theorem t62577_ok : checkTreeNode 11 72 9 [0,1,3,0,7,6,0,5,8,2] [] [] t62577 = true := by
  decide +kernel
def t62576 : CertTree := (.conflictDup 4 6 6 8)
theorem t62576_ok : checkTreeNode 11 72 9 [0,1,3,0,7,6,8,5,0,2] [] [] t62576 = true := by
  decide +kernel
def t62575 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t62575_ok : checkTreeNode 11 72 9 [0,1,3,8,7,6,0,5,0,2] [] [] t62575 = true := by
  decide +kernel
def t62574 : CertTree := (.advance 0 2 t101439)
theorem t62574_ok : checkTreeNode 11 72 9 [8,1,3,0,7,6,0,5,0,2] [] [] t62574 = true := by
  dsimp only [t62574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101439_ok]
  decide +kernel
def t62573 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t62573_ok : checkTreeNode 11 72 9 [0,1,3,0,7,6,0,5,0,2] [8] [] t62573 = true := by
  decide +kernel
def t62572 : CertTree := (.conflictDup 4 6 7 9)
theorem t62572_ok : checkTreeNode 11 72 9 [0,1,3,0,6,7,0,5,8,2] [] [] t62572 = true := by
  decide +kernel
def t62571 : CertTree := (.conflictDup 4 6 6 8)
theorem t62571_ok : checkTreeNode 11 72 9 [0,1,3,0,6,7,8,5,0,2] [] [] t62571 = true := by
  decide +kernel
def t62570 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720b),(2,p 0xa94941520e60e7289),(2,p 0x54a4a078e7307),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t62570_ok : checkTreeNode 11 72 9 [0,1,3,8,6,7,0,5,0,2] [] [] t62570 = true := by
  decide +kernel
def t62569 : CertTree := (.advance 0 2 t101438)
theorem t62569_ok : checkTreeNode 11 72 9 [8,1,3,0,6,7,0,5,0,2] [] [] t62569 = true := by
  dsimp only [t62569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101438_ok]
  decide +kernel
def t62568 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t62568_ok : checkTreeNode 11 72 9 [0,1,3,0,6,7,0,5,0,2] [8] [] t62568 = true := by
  decide +kernel
def t62567 : CertTree := (.branch false t101433 [(3,t101434),(5,t101435),(6,t101436),(8,t101437)])
theorem t62567_ok : checkTreeNode 11 72 9 [7,1,3,0,6,0,0,5,0,2] [] [] t62567 = true := by
  dsimp only [t62567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101433_ok,t101434_ok,t101435_ok,t101436_ok,t101437_ok]
  decide +kernel
def t62566 : CertTree := (.branch false t101428 [(0,t101429),(3,t101430),(4,t101431),(7,t101432)])
theorem t62566_ok : checkTreeNode 11 72 9 [0,1,3,0,0,7,5,0,6,2] [] [] t62566 = true := by
  dsimp only [t62566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101428_ok,t101429_ok,t101430_ok,t101431_ok,t101432_ok]
  decide +kernel
def t62565 : CertTree := (.branch false t101423 [(3,t101424),(5,t101425),(7,t101426),(8,t101427)])
theorem t62565_ok : checkTreeNode 11 72 9 [7,1,3,0,6,0,5,0,0,2] [] [] t62565 = true := by
  dsimp only [t62565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101423_ok,t101424_ok,t101425_ok,t101426_ok,t101427_ok]
  decide +kernel
def t62564 : CertTree := (.conflictDup 0 3 8 10)
theorem t62564_ok : checkTreeNode 11 72 9 [6,1,3,0,0,0,5,0,8,2] [] [] t62564 = true := by
  decide +kernel
def t62563 : CertTree := (.dual 10000 [(833,p 0xa94940a49c89e58a41852082102),(834,p 0x52523cd24420c2104),(1666,p 0xa4a46962108),(1667,p 0x1a294a)] [])
theorem t62563_ok : checkTreeNode 11 72 9 [6,1,3,0,0,0,5,8,0,2] [] [] t62563 = true := by
  decide +kernel
def t62562 : CertTree := (.dual 4 [(1,p 0x2a890838d24420c2104),(1,p 0x1521081a2108)] [])
theorem t62562_ok : checkTreeNode 11 72 9 [6,1,3,0,0,8,5,0,0,2] [] [] t62562 = true := by
  decide +kernel
def t62561 : CertTree := (.branch false t101418 [(3,t101419),(5,t101420),(7,t101421),(8,t101422)])
theorem t62561_ok : checkTreeNode 11 72 9 [6,1,3,0,8,0,5,0,0,2] [] [] t62561 = true := by
  dsimp only [t62561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101418_ok,t101419_ok,t101420_ok,t101421_ok,t101422_ok]
  decide +kernel
def t62560 : CertTree := (.dual 2 [(1,p 0x55121071e294a)] [])
theorem t62560_ok : checkTreeNode 11 72 9 [6,1,3,8,0,0,5,0,0,2] [] [] t62560 = true := by
  decide +kernel
def t62559 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t62559_ok : checkTreeNode 11 72 9 [6,1,3,0,0,0,5,0,0,2] [8] [] t62559 = true := by
  decide +kernel
def t62558 : CertTree := (.dual 9 [(2,p 0x88e730b1083084107),(1,p 0x111ce6084207)] [])
theorem t62558_ok : checkTreeNode 11 72 9 [0,1,3,0,7,5,0,6,8,2] [] [] t62558 = true := by
  decide +kernel
def t62557 : CertTree := (.dual 10001 [(667,p 0x15292814938d14830a410b),(666,p 0x15292812938b14830a4107),(1334,p 0x149487),(666,p 0x3)] [])
theorem t62557_ok : checkTreeNode 11 72 9 [0,1,3,0,7,5,8,6,0,2] [] [] t62557 = true := by
  decide +kernel
def t62556 : CertTree := (.conflictDup 1 4 4 6)
theorem t62556_ok : checkTreeNode 11 72 9 [0,1,3,8,7,5,0,6,0,2] [] [] t62556 = true := by
  decide +kernel
def t62555 : CertTree := (.conflictDup 0 3 4 6)
theorem t62555_ok : checkTreeNode 11 72 9 [8,1,3,0,7,5,0,6,0,2] [] [] t62555 = true := by
  decide +kernel
def t62554 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t62554_ok : checkTreeNode 11 72 9 [0,1,3,0,7,5,0,6,0,2] [8] [] t62554 = true := by
  decide +kernel
def t62553 : CertTree := (.branch false t101413 [(3,t101414),(4,t101415),(6,t101416),(8,t101417)])
theorem t62553_ok : checkTreeNode 11 72 9 [7,1,3,0,0,5,0,6,0,2] [] [] t62553 = true := by
  dsimp only [t62553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101413_ok,t101414_ok,t101415_ok,t101416_ok,t101417_ok]
  decide +kernel
def t62552 : CertTree := (.conflictDup 0 3 8 10)
theorem t62552_ok : checkTreeNode 11 72 9 [6,1,3,0,0,5,0,0,8,2] [] [] t62552 = true := by
  decide +kernel
def t62551 : CertTree := (.branch false t101408 [(3,t101409),(4,t101410),(6,t101411),(8,t101412)])
theorem t62551_ok : checkTreeNode 11 72 9 [6,1,3,0,0,5,0,8,0,2] [] [] t62551 = true := by
  dsimp only [t62551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101408_ok,t101409_ok,t101410_ok,t101411_ok,t101412_ok]
  decide +kernel
def t62550 : CertTree := (.dual 4 [(1,p 0x2a890838d24420c2104),(1,p 0x1521081a2108)] [])
theorem t62550_ok : checkTreeNode 11 72 9 [6,1,3,0,0,5,8,0,0,2] [] [] t62550 = true := by
  decide +kernel
def t62549 : CertTree := (.dual 10000 [(625,p 0xaaa890730739468c41862082102),(3437,p 0x5513c73982108),(313,p 0x5484202108)] [])
theorem t62549_ok : checkTreeNode 11 72 9 [6,1,3,0,8,5,0,0,0,2] [] [] t62549 = true := by
  decide +kernel
def t62548 : CertTree := (.dual 10000 [(1053,p 0x155511ce61a2948),(526,p 0x154d11ce61a2948),(1053,p 0x154511ce61a2948),(526,p 0x1544f1ce61a2948),(526,p 0x5513c7398294a)] [])
theorem t62548_ok : checkTreeNode 11 72 9 [6,1,3,8,0,5,0,0,0,2] [] [] t62548 = true := by
  decide +kernel
def t62547 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t62547_ok : checkTreeNode 11 72 9 [6,1,3,0,0,5,0,0,0,2] [8] [] t62547 = true := by
  decide +kernel
def t31956 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t31956_ok : checkTreeNode 11 72 8 [0,1,3,0,0,6,0,5,7,2] [] [] t31956 = true := by
  decide +kernel
def t31955 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t31955_ok : checkTreeNode 11 72 8 [0,1,3,0,0,6,7,5,0,2] [] [] t31955 = true := by
  decide +kernel
def t31954 : CertTree := (.branch false t62573 [(0,t62574),(3,t62575),(6,t62576),(8,t62577)])
theorem t31954_ok : checkTreeNode 11 72 8 [0,1,3,0,7,6,0,5,0,2] [] [] t31954 = true := by
  dsimp only [t31954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62573_ok,t62574_ok,t62575_ok,t62576_ok,t62577_ok]
  decide +kernel
def t31953 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t31953_ok : checkTreeNode 11 72 8 [0,1,3,7,0,6,0,5,0,2] [] [] t31953 = true := by
  decide +kernel
def t31952 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x294a)] [])
theorem t31952_ok : checkTreeNode 11 72 8 [7,1,3,0,0,6,0,5,0,2] [] [] t31952 = true := by
  decide +kernel
def t31951 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t31951_ok : checkTreeNode 11 72 8 [0,1,3,0,0,6,0,5,0,2] [7] [] t31951 = true := by
  decide +kernel
def t31950 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t31950_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,0,5,7,2] [] [] t31950 = true := by
  decide +kernel
def t31949 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t31949_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,7,5,0,2] [] [] t31949 = true := by
  decide +kernel
def t31948 : CertTree := (.branch false t62568 [(0,t62569),(3,t62570),(6,t62571),(8,t62572)])
theorem t31948_ok : checkTreeNode 11 72 8 [0,1,3,0,6,7,0,5,0,2] [] [] t31948 = true := by
  dsimp only [t31948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62568_ok,t62569_ok,t62570_ok,t62571_ok,t62572_ok]
  decide +kernel
def t31947 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t31947_ok : checkTreeNode 11 72 8 [0,1,3,7,6,0,0,5,0,2] [] [] t31947 = true := by
  decide +kernel
def t31946 : CertTree := (.advance 0 2 t62567)
theorem t31946_ok : checkTreeNode 11 72 8 [7,1,3,0,6,0,0,5,0,2] [] [] t31946 = true := by
  dsimp only [t31946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62567_ok]
  decide +kernel
def t31945 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t31945_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,0,5,0,2] [7] [] t31945 = true := by
  decide +kernel
def t31944 : CertTree := (.dual 10000 [(294,p 0xf3cb14830a4109),(1471,p 0xf3cb1083084107),(588,p 0xf3491083084107),(294,p 0x1a5884207),(882,p 0x68a5285)] [])
theorem t31944_ok : checkTreeNode 11 72 8 [0,1,3,0,0,0,5,7,6,2] [] [] t31944 = true := by
  decide +kernel
def t31943 : CertTree := (.advance 8 10 t62566)
theorem t31943_ok : checkTreeNode 11 72 8 [0,1,3,0,0,7,5,0,6,2] [] [] t31943 = true := by
  dsimp only [t31943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62566_ok]
  decide +kernel
def t31942 : CertTree := (.dual 10003 [(476,p 0x54a41c88e628d14830a4109),(476,p 0x54a41c88e628b14830a4109),(477,p 0x54a41c88e628b14830a4107),(2381,p 0xc6305)] [])
theorem t31942_ok : checkTreeNode 11 72 8 [0,1,3,0,7,0,5,0,6,2] [] [] t31942 = true := by
  decide +kernel
def t31941 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a30a510b),(2,p 0x2a520e44f18a40a5189),(2,p 0x29081e68a5207),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31941_ok : checkTreeNode 11 72 8 [0,1,3,7,0,0,5,0,6,2] [] [] t31941 = true := by
  decide +kernel
def t31940 : CertTree := (.conflictDup 0 2 8 10)
theorem t31940_ok : checkTreeNode 11 72 8 [7,1,3,0,0,0,5,0,6,2] [] [] t31940 = true := by
  decide +kernel
def t31939 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t31939_ok : checkTreeNode 11 72 8 [0,1,3,0,0,0,5,0,6,2] [7] [] t31939 = true := by
  decide +kernel
def t31938 : CertTree := (.dual 10003 [(476,p 0x54a41c88e628d14830a4109),(476,p 0x54a41c88e628b14830a4109),(477,p 0x54a41c88e628b14830a4107),(2381,p 0xc6305)] [])
theorem t31938_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,5,0,7,2] [] [] t31938 = true := by
  decide +kernel
def t31937 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t31937_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,5,7,0,2] [] [] t31937 = true := by
  decide +kernel
def t31936 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t31936_ok : checkTreeNode 11 72 8 [0,1,3,0,6,7,5,0,0,2] [] [] t31936 = true := by
  decide +kernel
def t31935 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t31935_ok : checkTreeNode 11 72 8 [0,1,3,7,6,0,5,0,0,2] [] [] t31935 = true := by
  decide +kernel
def t31934 : CertTree := (.advance 0 2 t62565)
theorem t31934_ok : checkTreeNode 11 72 8 [7,1,3,0,6,0,5,0,0,2] [] [] t31934 = true := by
  dsimp only [t31934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62565_ok]
  decide +kernel
def t31933 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t31933_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,5,0,0,2] [7] [] t31933 = true := by
  decide +kernel
def t31932 : CertTree := (.branch false t62559 [(3,t62560),(4,t62561),(5,t62562),(7,t62563),(8,t62564)])
theorem t31932_ok : checkTreeNode 11 72 8 [6,1,3,0,0,0,5,0,0,2] [] [] t31932 = true := by
  dsimp only [t31932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62559_ok,t62560_ok,t62561_ok,t62562_ok,t62563_ok,t62564_ok]
  decide +kernel
def t31931 : CertTree := (.dual 3 [(1,p 0x2239cc3491083084107)] [])
theorem t31931_ok : checkTreeNode 11 72 8 [0,1,3,0,0,5,0,6,7,2] [] [] t31931 = true := by
  decide +kernel
def t31930 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c44f18830a410b),(3,p 0x2a52503c91083084107)] [])
theorem t31930_ok : checkTreeNode 11 72 8 [0,1,3,0,0,5,7,6,0,2] [] [] t31930 = true := by
  decide +kernel
def t31929 : CertTree := (.branch false t62554 [(0,t62555),(3,t62556),(6,t62557),(8,t62558)])
theorem t31929_ok : checkTreeNode 11 72 8 [0,1,3,0,7,5,0,6,0,2] [] [] t31929 = true := by
  dsimp only [t31929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62554_ok,t62555_ok,t62556_ok,t62557_ok,t62558_ok]
  decide +kernel
def t31928 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t31928_ok : checkTreeNode 11 72 8 [0,1,3,7,0,5,0,6,0,2] [] [] t31928 = true := by
  decide +kernel
def t31927 : CertTree := (.advance 0 2 t62553)
theorem t31927_ok : checkTreeNode 11 72 8 [7,1,3,0,0,5,0,6,0,2] [] [] t31927 = true := by
  dsimp only [t31927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62553_ok]
  decide +kernel
def t31926 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f18830a410b),(2,p 0x1529282a41cc3cd1483084109),(2,p 0x2a52503c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t31926_ok : checkTreeNode 11 72 8 [0,1,3,0,0,5,0,6,0,2] [7] [] t31926 = true := by
  decide +kernel
def t31925 : CertTree := (.branch false t62547 [(3,t62548),(4,t62549),(6,t62550),(7,t62551),(8,t62552)])
theorem t31925_ok : checkTreeNode 11 72 8 [6,1,3,0,0,5,0,0,0,2] [] [] t31925 = true := by
  dsimp only [t31925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62547_ok,t62548_ok,t62549_ok,t62550_ok,t62551_ok,t62552_ok]
  decide +kernel
def t13385 : CertTree := (.dual 10000 [(294,p 0x54f3cb14830a4109),(1471,p 0x44f3cb1083084107),(588,p 0x3cf3491083084107),(294,p 0x79a5884207),(882,p 0x1e68a5285)] [])
theorem t13385_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,0,5,6,2] [] [] t13385 = true := by
  decide +kernel
def t13384 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t13384_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,6,5,0,2] [] [] t13384 = true := by
  decide +kernel
def t13383 : CertTree := (.branch false t31951 [(0,t31952),(3,t31953),(4,t31954),(6,t31955),(8,t31956)])
theorem t13383_ok : checkTreeNode 11 72 7 [0,1,3,0,0,6,0,5,0,2] [] [] t13383 = true := by
  dsimp only [t13383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31951_ok,t31952_ok,t31953_ok,t31954_ok,t31955_ok,t31956_ok]
  decide +kernel
def t13382 : CertTree := (.branch false t31945 [(0,t31946),(3,t31947),(5,t31948),(6,t31949),(8,t31950)])
theorem t13382_ok : checkTreeNode 11 72 7 [0,1,3,0,6,0,0,5,0,2] [] [] t13382 = true := by
  dsimp only [t13382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31945_ok,t31946_ok,t31947_ok,t31948_ok,t31949_ok,t31950_ok]
  decide +kernel
def t13381 : CertTree := (.dual 9999 [(833,p 0x1529282a99e314818a30a5109),(417,p 0xa94941344d18a40c5189),(208,p 0xa9494113cd14a40a5189),(209,p 0xa4a478c6303),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t13381_ok : checkTreeNode 11 72 7 [0,1,3,6,0,0,0,5,0,2] [] [] t13381 = true := by
  decide +kernel
def t13380 : CertTree := (.dual 4 [(1,p 0xa9494113cd2c420c2104),(1,p 0x79a294a)] [])
theorem t13380_ok : checkTreeNode 11 72 7 [6,1,3,0,0,0,0,5,0,2] [] [] t13380 = true := by
  decide +kernel
def t13379 : CertTree := (.dual 30 [(1,p 0x2a525055544f18830a410b),(2,p 0x2a52505513cd1483084109),(2,p 0x54a4a079e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t13379_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,0,5,0,2] [6] [] t13379 = true := by
  decide +kernel
def t13378 : CertTree := (.branch false t31939 [(0,t31940),(3,t31941),(4,t31942),(5,t31943),(7,t31944)])
theorem t13378_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,5,0,6,2] [] [] t13378 = true := by
  dsimp only [t13378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31939_ok,t31940_ok,t31941_ok,t31942_ok,t31943_ok,t31944_ok]
  decide +kernel
def t13377 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t13377_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,5,6,0,2] [] [] t13377 = true := by
  decide +kernel
def t13376 : CertTree := (.dual 9999 [(204,p 0x1554a41c520c44f18830c4109),(612,p 0x1554841c420c3c91083084107),(408,p 0x154c841c420c3c91083084107),(613,p 0xaa6420e3c91083084107),(714,p 0x2a42103491083084107),(714,p 0x5484206884207)] [])
theorem t13376_ok : checkTreeNode 11 72 7 [0,1,3,0,0,6,5,0,0,2] [] [] t13376 = true := by
  decide +kernel
def t13375 : CertTree := (.branch false t31933 [(0,t31934),(3,t31935),(5,t31936),(7,t31937),(8,t31938)])
theorem t13375_ok : checkTreeNode 11 72 7 [0,1,3,0,6,0,5,0,0,2] [] [] t13375 = true := by
  dsimp only [t13375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31933_ok,t31934_ok,t31935_ok,t31936_ok,t31937_ok,t31938_ok]
  decide +kernel
def t13374 : CertTree := (.dual 10000 [(294,p 0x1554a41c8a2314818a30c510b),(588,p 0x1554941c89e294814a30a5109),(589,p 0x1554841c78c5287),(294,p 0x1544841c78c5287),(294,p 0x54842078c5287),(882,p 0x54842068a5287)] [])
theorem t13374_ok : checkTreeNode 11 72 7 [0,1,3,6,0,0,5,0,0,2] [] [] t13374 = true := by
  decide +kernel
def t13373 : CertTree := (.advance 0 2 t31932)
theorem t13373_ok : checkTreeNode 11 72 7 [6,1,3,0,0,0,5,0,0,2] [] [] t13373 = true := by
  dsimp only [t13373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31932_ok]
  decide +kernel
def t13372 : CertTree := (.dual 30 [(1,p 0x2aa94839544f18830a410b),(2,p 0x2aa9483913cd1483084109),(2,p 0x1529081e68a4207),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t13372_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,5,0,0,2] [6] [] t13372 = true := by
  decide +kernel
def t13371 : CertTree := (.dual 10000 [(1667,p 0xaa239cc3cb1083084107),(833,p 0xa9e39cc3491083084107),(833,p 0x113c73986884207)] [])
theorem t13371_ok : checkTreeNode 11 72 7 [0,1,3,0,0,5,0,0,6,2] [] [] t13371 = true := by
  decide +kernel
def t13370 : CertTree := (.branch false t31926 [(0,t31927),(3,t31928),(4,t31929),(6,t31930),(8,t31931)])
theorem t13370_ok : checkTreeNode 11 72 7 [0,1,3,0,0,5,0,6,0,2] [] [] t13370 = true := by
  dsimp only [t13370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31926_ok,t31927_ok,t31928_ok,t31929_ok,t31930_ok,t31931_ok]
  decide +kernel
def t13369 : CertTree := (.dual 9999 [(204,p 0x1554a41c520c44f18830c4109),(612,p 0x1554841c420c3c91083084107),(408,p 0x154c841c420c3c91083084107),(613,p 0xaa6420e3c91083084107),(714,p 0x2a42103491083084107),(714,p 0x5484206884207)] [])
theorem t13369_ok : checkTreeNode 11 72 7 [0,1,3,0,0,5,6,0,0,2] [] [] t13369 = true := by
  decide +kernel
def t13368 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t13368_ok : checkTreeNode 11 72 7 [0,1,3,0,6,5,0,0,0,2] [] [] t13368 = true := by
  decide +kernel
def t13367 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t13367_ok : checkTreeNode 11 72 7 [0,1,3,6,0,5,0,0,0,2] [] [] t13367 = true := by
  decide +kernel
def t13366 : CertTree := (.advance 0 2 t31925)
theorem t13366_ok : checkTreeNode 11 72 7 [6,1,3,0,0,5,0,0,0,2] [] [] t13366 = true := by
  dsimp only [t13366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31925_ok]
  decide +kernel
def t13365 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f18830a410b),(2,p 0x2aaaa41cc3cd1483084109),(2,p 0x5553c739868a4207),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t13365_ok : checkTreeNode 11 72 7 [0,1,3,0,0,5,0,0,0,2] [6] [] t13365 = true := by
  decide +kernel
def t4330 : CertTree := (.branch false t13379 [(0,t13380),(3,t13381),(4,t13382),(5,t13383),(6,t13384),(8,t13385)])
theorem t4330_ok : checkTreeNode 11 72 6 [0,1,3,0,0,0,0,5,0,2] [] [] t4330 = true := by
  dsimp only [t4330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13379_ok,t13380_ok,t13381_ok,t13382_ok,t13383_ok,t13384_ok,t13385_ok]
  decide +kernel
def t4329 : CertTree := (.branch false t13372 [(0,t13373),(3,t13374),(4,t13375),(5,t13376),(7,t13377),(8,t13378)])
theorem t4329_ok : checkTreeNode 11 72 6 [0,1,3,0,0,0,5,0,0,2] [] [] t4329 = true := by
  dsimp only [t4329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13372_ok,t13373_ok,t13374_ok,t13375_ok,t13376_ok,t13377_ok,t13378_ok]
  decide +kernel
def t4328 : CertTree := (.branch false t13365 [(0,t13366),(3,t13367),(4,t13368),(6,t13369),(7,t13370),(8,t13371)])
theorem t4328_ok : checkTreeNode 11 72 6 [0,1,3,0,0,5,0,0,0,2] [] [] t4328 = true := by
  dsimp only [t4328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13365_ok,t13366_ok,t13367_ok,t13368_ok,t13369_ok,t13370_ok,t13371_ok]
  decide +kernel
end Pure11L72
