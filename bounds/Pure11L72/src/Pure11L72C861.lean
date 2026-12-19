import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230502 : CertTree := (.conflictDup 1 6 6 9)
theorem t230502_ok : checkTreeNode 11 72 19 [3,1,12,9,5,6,18,7,8,2] [] [] t230502 = true := by
  decide +kernel
def t230501 : CertTree := (.dual 1 [] [])
theorem t230501_ok : checkTreeNode 11 72 19 [3,1,12,9,5,6,0,7,8,2] [18] [] t230501 = true := by
  decide +kernel
def t230189 : CertTree := (.conflictDup 0 4 7 10)
theorem t230189_ok : checkTreeNode 11 72 18 [3,1,12,10,5,6,8,17,7,2] [] [] t230189 = true := by
  decide +kernel
def t230188 : CertTree := (.dual 1 [] [])
theorem t230188_ok : checkTreeNode 11 72 18 [3,1,12,10,5,6,8,0,7,2] [17] [] t230188 = true := by
  decide +kernel
def t230187 : CertTree := (.branch false t230501 [(6,t230502)])
theorem t230187_ok : checkTreeNode 11 72 18 [3,1,12,9,5,6,0,7,8,2] [] [] t230187 = true := by
  dsimp only [t230187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230501_ok,t230502_ok]
  decide +kernel
def t229504 : CertTree := (.branch false t230188 [(7,t230189)])
theorem t229504_ok : checkTreeNode 11 72 17 [3,1,12,10,5,6,8,0,7,2] [] [] t229504 = true := by
  dsimp only [t229504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230188_ok,t230189_ok]
  decide +kernel
def t229503 : CertTree := (.conflictDup 1 3 7 10)
theorem t229503_ok : checkTreeNode 11 72 17 [3,1,16,9,5,6,12,7,8,2] [13] [] t229503 = true := by
  decide +kernel
def t229502 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229502_ok : checkTreeNode 11 72 17 [3,1,0,9,5,6,12,7,8,2] [16,13] [] t229502 = true := by
  decide +kernel
def t229501 : CertTree := (.advance 7 10 t230187)
theorem t229501_ok : checkTreeNode 11 72 17 [3,1,12,9,5,6,0,7,8,2] [] [] t229501 = true := by
  dsimp only [t229501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230187_ok]
  decide +kernel
def t229500 : CertTree := (.conflictDup 2 4 7 10)
theorem t229500_ok : checkTreeNode 11 72 17 [3,1,16,7,5,6,9,13,8,2] [14] [] t229500 = true := by
  decide +kernel
def t229499 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229499_ok : checkTreeNode 11 72 17 [3,1,0,7,5,6,9,13,8,2] [16,14] [] t229499 = true := by
  decide +kernel
def t229498 : CertTree := (.conflictDup 1 4 7 10)
theorem t229498_ok : checkTreeNode 11 72 17 [3,1,16,7,5,6,9,14,8,2] [13] [] t229498 = true := by
  decide +kernel
def t229497 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229497_ok : checkTreeNode 11 72 17 [3,1,0,7,5,6,9,14,8,2] [16,13] [] t229497 = true := by
  decide +kernel
def t229496 : CertTree := (.conflictDup 1 3 7 10)
theorem t229496_ok : checkTreeNode 11 72 17 [3,1,16,6,5,9,12,7,8,2] [13] [] t229496 = true := by
  decide +kernel
def t229495 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229495_ok : checkTreeNode 11 72 17 [3,1,0,6,5,9,12,7,8,2] [16,13] [] t229495 = true := by
  decide +kernel
def t227754 : CertTree := (.advance 0 3 t229504)
theorem t227754_ok : checkTreeNode 11 72 16 [3,1,12,10,5,6,8,0,7,2] [] [] t227754 = true := by
  dsimp only [t227754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229504_ok]
  decide +kernel
def t227753 : CertTree := (.branch false t229502 [(2,t229503)])
theorem t227753_ok : checkTreeNode 11 72 16 [3,1,0,9,5,6,12,7,8,2] [13] [] t227753 = true := by
  dsimp only [t227753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229502_ok,t229503_ok]
  decide +kernel
def t227752 : CertTree := (.advance 0 3 t229501)
theorem t227752_ok : checkTreeNode 11 72 16 [3,1,12,9,5,6,0,7,8,2] [] [] t227752 = true := by
  dsimp only [t227752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229501_ok]
  decide +kernel
def t227751 : CertTree := (.conflictDup 3 6 7 10)
theorem t227751_ok : checkTreeNode 11 72 16 [3,1,8,15,5,6,7,10,14,2] [] [] t227751 = true := by
  decide +kernel
def t227750 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227750_ok : checkTreeNode 11 72 16 [3,1,8,0,5,6,7,10,14,2] [15] [] t227750 = true := by
  decide +kernel
def t227749 : CertTree := (.conflictDup 0 3 7 10)
theorem t227749_ok : checkTreeNode 11 72 16 [3,1,15,7,5,6,14,9,8,2] [13] [] t227749 = true := by
  decide +kernel
def t227748 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227748_ok : checkTreeNode 11 72 16 [3,1,0,7,5,6,14,9,8,2] [15,13] [] t227748 = true := by
  decide +kernel
def t227747 : CertTree := (.branch false t229499 [(2,t229500)])
theorem t227747_ok : checkTreeNode 11 72 16 [3,1,0,7,5,6,9,13,8,2] [14] [] t227747 = true := by
  dsimp only [t227747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229499_ok,t229500_ok]
  decide +kernel
def t227746 : CertTree := (.branch false t229497 [(2,t229498)])
theorem t227746_ok : checkTreeNode 11 72 16 [3,1,0,7,5,6,9,14,8,2] [13] [] t227746 = true := by
  dsimp only [t227746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229497_ok,t229498_ok]
  decide +kernel
def t227745 : CertTree := (.branch false t229495 [(2,t229496)])
theorem t227745_ok : checkTreeNode 11 72 16 [3,1,0,6,5,9,12,7,8,2] [13] [] t227745 = true := by
  dsimp only [t227745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229495_ok,t229496_ok]
  decide +kernel
def t227744 : CertTree := (.conflictDup 0 3 7 10)
theorem t227744_ok : checkTreeNode 11 72 16 [3,1,15,6,5,7,13,9,8,2] [14] [] t227744 = true := by
  decide +kernel
def t227743 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227743_ok : checkTreeNode 11 72 16 [3,1,0,6,5,7,13,9,8,2] [15,14] [] t227743 = true := by
  decide +kernel
def t227742 : CertTree := (.conflictDup 0 3 7 10)
theorem t227742_ok : checkTreeNode 11 72 16 [3,1,15,6,5,7,14,9,8,2] [13] [] t227742 = true := by
  decide +kernel
def t227741 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227741_ok : checkTreeNode 11 72 16 [3,1,0,6,5,7,14,9,8,2] [15,13] [] t227741 = true := by
  decide +kernel
def t227740 : CertTree := (.conflictDup 1 5 7 10)
theorem t227740_ok : checkTreeNode 11 72 16 [3,1,13,6,5,7,9,15,8,2] [] [] t227740 = true := by
  decide +kernel
def t227739 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227739_ok : checkTreeNode 11 72 16 [3,1,13,6,5,7,9,0,8,2] [15] [] t227739 = true := by
  decide +kernel
def t224428 : CertTree := (.advance 3 5 t227754)
theorem t224428_ok : checkTreeNode 11 72 15 [3,1,12,10,5,6,8,0,7,2] [] [] t224428 = true := by
  dsimp only [t224428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227754_ok]
  decide +kernel
def t224427 : CertTree := (.advance 7 9 t227753)
theorem t224427_ok : checkTreeNode 11 72 15 [3,1,0,9,5,6,12,7,8,2] [13] [] t224427 = true := by
  dsimp only [t224427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227753_ok]
  decide +kernel
def t224426 : CertTree := (.advance 7 9 t227752)
theorem t224426_ok : checkTreeNode 11 72 15 [3,1,12,9,5,6,0,7,8,2] [] [] t224426 = true := by
  dsimp only [t224426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227752_ok]
  decide +kernel
def t224425 : CertTree := (.conflictDup 2 4 7 10)
theorem t224425_ok : checkTreeNode 11 72 15 [3,1,8,14,5,6,10,7,13,2] [] [] t224425 = true := by
  decide +kernel
def t224424 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t224424_ok : checkTreeNode 11 72 15 [3,1,8,0,5,6,10,7,13,2] [14] [] t224424 = true := by
  decide +kernel
def t224423 : CertTree := (.branch false t227750 [(3,t227751)])
theorem t224423_ok : checkTreeNode 11 72 15 [3,1,8,0,5,6,7,10,14,2] [] [] t224423 = true := by
  dsimp only [t224423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227750_ok,t227751_ok]
  decide +kernel
def t224422 : CertTree := (.conflictDup 1 4 5 8)
theorem t224422_ok : checkTreeNode 11 72 15 [3,1,8,14,5,6,7,10,0,2] [] [] t224422 = true := by
  decide +kernel
def t224421 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t224421_ok : checkTreeNode 11 72 15 [3,1,8,0,5,6,7,10,0,2] [14] [] t224421 = true := by
  decide +kernel
def t224420 : CertTree := (.branch false t227748 [(2,t227749)])
theorem t224420_ok : checkTreeNode 11 72 15 [3,1,0,7,5,6,14,9,8,2] [13] [] t224420 = true := by
  dsimp only [t224420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227748_ok,t227749_ok]
  decide +kernel
def t224419 : CertTree := (.conflictDup 0 3 3 6)
theorem t224419_ok : checkTreeNode 11 72 15 [3,1,14,7,5,6,0,9,8,2] [13] [] t224419 = true := by
  decide +kernel
def t224418 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224418_ok : checkTreeNode 11 72 15 [3,1,0,7,5,6,0,9,8,2] [14,13] [] t224418 = true := by
  decide +kernel
def t224417 : CertTree := (.conflictDup 2 4 7 9)
theorem t224417_ok : checkTreeNode 11 72 15 [3,1,14,7,5,6,9,13,8,2] [] [] t224417 = true := by
  decide +kernel
def t224416 : CertTree := (.advance 5 7 t227747)
theorem t224416_ok : checkTreeNode 11 72 15 [3,1,0,7,5,6,9,13,8,2] [14] [] t224416 = true := by
  dsimp only [t224416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227747_ok]
  decide +kernel
def t224415 : CertTree := (.advance 5 7 t227746)
theorem t224415_ok : checkTreeNode 11 72 15 [3,1,0,7,5,6,9,14,8,2] [13] [] t224415 = true := by
  dsimp only [t224415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227746_ok]
  decide +kernel
def t224414 : CertTree := (.conflictDup 1 3 5 7)
theorem t224414_ok : checkTreeNode 11 72 15 [3,1,14,7,5,6,9,0,8,2] [13] [] t224414 = true := by
  decide +kernel
def t224413 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224413_ok : checkTreeNode 11 72 15 [3,1,0,7,5,6,9,0,8,2] [14,13] [] t224413 = true := by
  decide +kernel
def t224412 : CertTree := (.advance 7 9 t227745)
theorem t224412_ok : checkTreeNode 11 72 15 [3,1,0,6,5,9,12,7,8,2] [13] [] t224412 = true := by
  dsimp only [t224412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227745_ok]
  decide +kernel
def t224411 : CertTree := (.conflictDup 2 6 6 10)
theorem t224411_ok : checkTreeNode 11 72 15 [3,1,14,6,5,7,13,9,8,2] [] [] t224411 = true := by
  decide +kernel
def t224410 : CertTree := (.branch false t227743 [(2,t227744)])
theorem t224410_ok : checkTreeNode 11 72 15 [3,1,0,6,5,7,13,9,8,2] [14] [] t224410 = true := by
  dsimp only [t224410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227743_ok,t227744_ok]
  decide +kernel
def t224409 : CertTree := (.branch false t227741 [(2,t227742)])
theorem t224409_ok : checkTreeNode 11 72 15 [3,1,0,6,5,7,14,9,8,2] [13] [] t224409 = true := by
  dsimp only [t224409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227741_ok,t227742_ok]
  decide +kernel
def t224408 : CertTree := (.conflictDup 0 3 3 6)
theorem t224408_ok : checkTreeNode 11 72 15 [3,1,14,6,5,7,0,9,8,2] [13] [] t224408 = true := by
  decide +kernel
def t224407 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224407_ok : checkTreeNode 11 72 15 [3,1,0,6,5,7,0,9,8,2] [14,13] [] t224407 = true := by
  decide +kernel
def t224406 : CertTree := (.branch false t227739 [(7,t227740)])
theorem t224406_ok : checkTreeNode 11 72 15 [3,1,13,6,5,7,9,0,8,2] [] [] t224406 = true := by
  dsimp only [t224406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227739_ok,t227740_ok]
  decide +kernel
def t216799 : CertTree := (.advance 5 7 t224428)
theorem t216799_ok : checkTreeNode 11 72 14 [3,1,12,10,5,6,8,0,7,2] [] [] t216799 = true := by
  dsimp only [t216799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224428_ok]
  decide +kernel
def t216798 : CertTree := (.conflictDup 3 6 6 8)
theorem t216798_ok : checkTreeNode 11 72 14 [3,1,0,10,5,6,8,13,7,2] [12] [] t216798 = true := by
  decide +kernel
def t216797 : CertTree := (.conflictDup 1 3 5 7)
theorem t216797_ok : checkTreeNode 11 72 14 [3,1,13,10,5,6,8,0,7,2] [12] [] t216797 = true := by
  decide +kernel
def t216796 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216796_ok : checkTreeNode 11 72 14 [3,1,0,10,5,6,8,0,7,2] [13,12] [] t216796 = true := by
  decide +kernel
def t216795 : CertTree := (.conflictDup 0 3 7 10)
theorem t216795_ok : checkTreeNode 11 72 14 [3,1,13,9,5,6,12,7,8,2] [] [] t216795 = true := by
  decide +kernel
def t216794 : CertTree := (.advance 3 5 t224427)
theorem t216794_ok : checkTreeNode 11 72 14 [3,1,0,9,5,6,12,7,8,2] [13] [] t216794 = true := by
  dsimp only [t216794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224427_ok]
  decide +kernel
def t216793 : CertTree := (.advance 3 5 t224426)
theorem t216793_ok : checkTreeNode 11 72 14 [3,1,12,9,5,6,0,7,8,2] [] [] t216793 = true := by
  dsimp only [t216793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224426_ok]
  decide +kernel
def t216792 : CertTree := (.branch false t224424 [(3,t224425)])
theorem t216792_ok : checkTreeNode 11 72 14 [3,1,8,0,5,6,10,7,13,2] [] [] t216792 = true := by
  dsimp only [t216792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224424_ok,t224425_ok]
  decide +kernel
def t216791 : CertTree := (.conflictDup 2 4 4 7)
theorem t216791_ok : checkTreeNode 11 72 14 [3,1,8,13,5,6,10,7,0,2] [] [] t216791 = true := by
  decide +kernel
def t216790 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t216790_ok : checkTreeNode 11 72 14 [3,1,8,0,5,6,10,7,0,2] [13] [] t216790 = true := by
  decide +kernel
def t216789 : CertTree := (.branch false t224421 [(3,t224422),(8,t224423)])
theorem t216789_ok : checkTreeNode 11 72 14 [3,1,8,0,5,6,7,10,0,2] [] [] t216789 = true := by
  dsimp only [t216789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224421_ok,t224422_ok,t224423_ok]
  decide +kernel
def t216788 : CertTree := (.conflictDup 5 7 7 10)
theorem t216788_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,13,9,8,2] [] [] t216788 = true := by
  decide +kernel
def t216787 : CertTree := (.conflictDup 0 3 7 9)
theorem t216787_ok : checkTreeNode 11 72 14 [3,1,13,7,5,6,0,9,8,2] [] [] t216787 = true := by
  decide +kernel
def t216786 : CertTree := (.branch false t224418 [(2,t224419),(6,t224420)])
theorem t216786_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,0,9,8,2] [13] [] t216786 = true := by
  dsimp only [t216786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224418_ok,t224419_ok,t224420_ok]
  decide +kernel
def t216785 : CertTree := (.branch false t224416 [(2,t224417)])
theorem t216785_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,9,13,8,2] [] [] t216785 = true := by
  dsimp only [t216785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224416_ok,t224417_ok]
  decide +kernel
def t216784 : CertTree := (.conflictDup 2 4 4 7)
theorem t216784_ok : checkTreeNode 11 72 14 [3,1,13,7,5,6,9,0,8,2] [] [] t216784 = true := by
  decide +kernel
def t216783 : CertTree := (.branch false t224413 [(2,t224414),(7,t224415)])
theorem t216783_ok : checkTreeNode 11 72 14 [3,1,0,7,5,6,9,0,8,2] [13] [] t216783 = true := by
  dsimp only [t216783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224413_ok,t224414_ok,t224415_ok]
  decide +kernel
def t216782 : CertTree := (.conflictDup 3 6 6 9)
theorem t216782_ok : checkTreeNode 11 72 14 [3,1,0,6,5,13,9,7,8,2] [12] [] t216782 = true := by
  decide +kernel
def t216781 : CertTree := (.conflictDup 0 3 7 10)
theorem t216781_ok : checkTreeNode 11 72 14 [3,1,13,6,5,0,9,7,8,2] [12] [] t216781 = true := by
  decide +kernel
def t216780 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216780_ok : checkTreeNode 11 72 14 [3,1,0,6,5,0,9,7,8,2] [13,12] [] t216780 = true := by
  decide +kernel
def t216779 : CertTree := (.conflictDup 0 3 7 10)
theorem t216779_ok : checkTreeNode 11 72 14 [3,1,13,6,5,9,12,7,8,2] [] [] t216779 = true := by
  decide +kernel
def t216778 : CertTree := (.advance 4 6 t224412)
theorem t216778_ok : checkTreeNode 11 72 14 [3,1,0,6,5,9,12,7,8,2] [13] [] t216778 = true := by
  dsimp only [t216778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224412_ok]
  decide +kernel
def t216777 : CertTree := (.conflictDup 3 6 6 8)
theorem t216777_ok : checkTreeNode 11 72 14 [3,1,0,6,5,9,13,7,8,2] [12] [] t216777 = true := by
  decide +kernel
def t216776 : CertTree := (.conflictDup 0 3 7 10)
theorem t216776_ok : checkTreeNode 11 72 14 [3,1,13,6,5,9,0,7,8,2] [12] [] t216776 = true := by
  decide +kernel
def t216775 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216775_ok : checkTreeNode 11 72 14 [3,1,0,6,5,9,0,7,8,2] [13,12] [] t216775 = true := by
  decide +kernel
def t216774 : CertTree := (.branch false t224410 [(2,t224411)])
theorem t216774_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,13,9,8,2] [] [] t216774 = true := by
  dsimp only [t216774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224410_ok,t224411_ok]
  decide +kernel
def t216773 : CertTree := (.conflictDup 2 4 7 10)
theorem t216773_ok : checkTreeNode 11 72 14 [3,1,13,6,5,7,0,9,8,2] [] [] t216773 = true := by
  decide +kernel
def t216772 : CertTree := (.branch false t224407 [(2,t224408),(6,t224409)])
theorem t216772_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,0,9,8,2] [13] [] t216772 = true := by
  dsimp only [t216772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224407_ok,t224408_ok,t224409_ok]
  decide +kernel
def t216771 : CertTree := (.conflictDup 4 7 7 9)
theorem t216771_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,9,13,8,2] [] [] t216771 = true := by
  decide +kernel
def t216770 : CertTree := (.advance 1 3 t224406)
theorem t216770_ok : checkTreeNode 11 72 14 [3,1,13,6,5,7,9,0,8,2] [] [] t216770 = true := by
  dsimp only [t216770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224406_ok]
  decide +kernel
def t216769 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t216769_ok : checkTreeNode 11 72 14 [3,1,0,6,5,7,9,0,8,2] [13] [] t216769 = true := by
  decide +kernel
def t201123 : CertTree := (.conflictDup 3 5 7 10)
theorem t201123_ok : checkTreeNode 11 72 13 [3,1,0,12,5,6,10,8,7,2] [] [] t201123 = true := by
  decide +kernel
def t201122 : CertTree := (.conflictDup 0 3 5 7)
theorem t201122_ok : checkTreeNode 11 72 13 [3,1,12,0,5,6,10,8,7,2] [] [] t201122 = true := by
  decide +kernel
def t201121 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t201121_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,10,8,7,2] [12] [] t201121 = true := by
  decide +kernel
def t201120 : CertTree := (.conflictDup 3 6 7 10)
theorem t201120_ok : checkTreeNode 11 72 13 [3,1,0,10,5,6,8,12,7,2] [] [] t201120 = true := by
  decide +kernel
def t201119 : CertTree := (.advance 1 3 t216799)
theorem t201119_ok : checkTreeNode 11 72 13 [3,1,12,10,5,6,8,0,7,2] [] [] t201119 = true := by
  dsimp only [t201119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216799_ok]
  decide +kernel
def t201118 : CertTree := (.branch false t216796 [(2,t216797),(7,t216798)])
theorem t201118_ok : checkTreeNode 11 72 13 [3,1,0,10,5,6,8,0,7,2] [12] [] t201118 = true := by
  dsimp only [t201118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216796_ok,t216797_ok,t216798_ok]
  decide +kernel
def t201117 : CertTree := (.conflictDup 4 7 7 10)
theorem t201117_ok : checkTreeNode 11 72 13 [3,1,0,8,5,6,10,12,7,2] [] [] t201117 = true := by
  decide +kernel
def t201116 : CertTree := (.conflictDup 0 3 5 7)
theorem t201116_ok : checkTreeNode 11 72 13 [3,1,12,8,5,6,10,0,7,2] [] [] t201116 = true := by
  decide +kernel
def t201115 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t201115_ok : checkTreeNode 11 72 13 [3,1,0,8,5,6,10,0,7,2] [12] [] t201115 = true := by
  decide +kernel
def t201114 : CertTree := (.branch false t216794 [(2,t216795)])
theorem t201114_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,12,7,8,2] [] [] t201114 = true := by
  dsimp only [t201114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216794_ok,t216795_ok]
  decide +kernel
def t201113 : CertTree := (.advance 1 3 t216793)
theorem t201113_ok : checkTreeNode 11 72 13 [3,1,12,9,5,6,0,7,8,2] [] [] t201113 = true := by
  dsimp only [t201113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216793_ok]
  decide +kernel
def t201112 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t201112_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,0,7,8,2] [12] [] t201112 = true := by
  decide +kernel
def t201111 : CertTree := (.conflictDup 5 7 8 10)
theorem t201111_ok : checkTreeNode 11 72 13 [3,1,9,0,5,6,8,7,12,2] [] [] t201111 = true := by
  decide +kernel
def t201110 : CertTree := (.conflictDup 2 4 5 8)
theorem t201110_ok : checkTreeNode 11 72 13 [3,1,9,12,5,6,8,7,0,2] [] [] t201110 = true := by
  decide +kernel
def t201109 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201109_ok : checkTreeNode 11 72 13 [3,1,9,0,5,6,8,7,0,2] [12] [] t201109 = true := by
  decide +kernel
def t201108 : CertTree := (.branch false t216790 [(3,t216791),(8,t216792)])
theorem t201108_ok : checkTreeNode 11 72 13 [3,1,8,0,5,6,10,7,0,2] [] [] t201108 = true := by
  dsimp only [t201108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216790_ok,t216791_ok,t216792_ok]
  decide +kernel
def t201107 : CertTree := (.conflictDup 3 5 7 9)
theorem t201107_ok : checkTreeNode 11 72 13 [3,1,0,12,5,6,7,9,8,2] [] [] t201107 = true := by
  decide +kernel
def t201106 : CertTree := (.conflictDup 0 3 6 8)
theorem t201106_ok : checkTreeNode 11 72 13 [3,1,12,0,5,6,7,9,8,2] [] [] t201106 = true := by
  decide +kernel
def t201105 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201105_ok : checkTreeNode 11 72 13 [3,1,0,0,5,6,7,9,8,2] [12] [] t201105 = true := by
  decide +kernel
def t201104 : CertTree := (.conflictDup 3 6 7 9)
theorem t201104_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,7,12,8,2] [] [] t201104 = true := by
  decide +kernel
def t201103 : CertTree := (.conflictDup 1 3 5 7)
theorem t201103_ok : checkTreeNode 11 72 13 [3,1,12,9,5,6,7,0,8,2] [] [] t201103 = true := by
  decide +kernel
def t201102 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t201102_ok : checkTreeNode 11 72 13 [3,1,0,9,5,6,7,0,8,2] [12] [] t201102 = true := by
  decide +kernel
def t201101 : CertTree := (.advance 5 7 t216789)
theorem t201101_ok : checkTreeNode 11 72 13 [3,1,8,0,5,6,7,10,0,2] [] [] t201101 = true := by
  dsimp only [t201101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216789_ok]
  decide +kernel
def t201100 : CertTree := (.branch false t216786 [(2,t216787),(6,t216788)])
theorem t201100_ok : checkTreeNode 11 72 13 [3,1,0,7,5,6,0,9,8,2] [] [] t201100 = true := by
  dsimp only [t201100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216786_ok,t216787_ok,t216788_ok]
  decide +kernel
def t201099 : CertTree := (.branch false t216783 [(2,t216784),(7,t216785)])
theorem t201099_ok : checkTreeNode 11 72 13 [3,1,0,7,5,6,9,0,8,2] [] [] t201099 = true := by
  dsimp only [t201099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216783_ok,t216784_ok,t216785_ok]
  decide +kernel
def t201098 : CertTree := (.conflictDup 4 6 7 10)
theorem t201098_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,10,8,7,2] [] [] t201098 = true := by
  decide +kernel
def t201097 : CertTree := (.conflictDup 0 5 6 10)
theorem t201097_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,10,8,7,2] [] [] t201097 = true := by
  decide +kernel
def t201096 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201096_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,10,8,7,2] [12] [] t201096 = true := by
  decide +kernel
def t201095 : CertTree := (.conflictDup 4 6 7 9)
theorem t201095_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,8,10,7,2] [] [] t201095 = true := by
  decide +kernel
def t201094 : CertTree := (.conflictDup 1 4 7 10)
theorem t201094_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,8,10,7,2] [] [] t201094 = true := by
  decide +kernel
def t201093 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t201093_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,8,10,7,2] [12] [] t201093 = true := by
  decide +kernel
def t201092 : CertTree := (.conflictDup 3 6 7 10)
theorem t201092_ok : checkTreeNode 11 72 13 [3,1,0,6,5,10,8,12,7,2] [] [] t201092 = true := by
  decide +kernel
def t201091 : CertTree := (.conflictDup 2 4 5 7)
theorem t201091_ok : checkTreeNode 11 72 13 [3,1,12,6,5,10,8,0,7,2] [] [] t201091 = true := by
  decide +kernel
def t201090 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t201090_ok : checkTreeNode 11 72 13 [3,1,0,6,5,10,8,0,7,2] [12] [] t201090 = true := by
  decide +kernel
def t201089 : CertTree := (.conflictDup 3 6 7 9)
theorem t201089_ok : checkTreeNode 11 72 13 [3,1,0,6,5,8,10,12,7,2] [] [] t201089 = true := by
  decide +kernel
def t201088 : CertTree := (.conflictDup 2 4 5 7)
theorem t201088_ok : checkTreeNode 11 72 13 [3,1,12,6,5,8,10,0,7,2] [] [] t201088 = true := by
  decide +kernel
def t201087 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e2c518828c2),(4445,p 0x4210)] [])
theorem t201087_ok : checkTreeNode 11 72 13 [3,1,0,6,5,8,10,0,7,2] [12] [] t201087 = true := by
  decide +kernel
def t201086 : CertTree := (.conflictDup 4 6 7 10)
theorem t201086_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,9,7,8,2] [] [] t201086 = true := by
  decide +kernel
def t201085 : CertTree := (.conflictDup 1 5 6 9)
theorem t201085_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,9,7,8,2] [] [] t201085 = true := by
  decide +kernel
def t201084 : CertTree := (.branch false t216780 [(2,t216781),(5,t216782)])
theorem t201084_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,9,7,8,2] [12] [] t201084 = true := by
  dsimp only [t201084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216780_ok,t216781_ok,t216782_ok]
  decide +kernel
def t201083 : CertTree := (.branch false t216778 [(2,t216779)])
theorem t201083_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,12,7,8,2] [] [] t201083 = true := by
  dsimp only [t201083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216778_ok,t216779_ok]
  decide +kernel
def t201082 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t201082_ok : checkTreeNode 11 72 13 [3,1,12,6,5,9,0,7,8,2] [] [] t201082 = true := by
  decide +kernel
def t201081 : CertTree := (.branch false t216775 [(2,t216776),(6,t216777)])
theorem t201081_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,0,7,8,2] [12] [] t201081 = true := by
  dsimp only [t201081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216775_ok,t216776_ok,t216777_ok]
  decide +kernel
def t201080 : CertTree := (.conflictDup 5 7 7 10)
theorem t201080_ok : checkTreeNode 11 72 13 [3,1,0,6,5,12,7,9,8,2] [] [] t201080 = true := by
  decide +kernel
def t201079 : CertTree := (.conflictDup 1 4 7 10)
theorem t201079_ok : checkTreeNode 11 72 13 [3,1,12,6,5,0,7,9,8,2] [] [] t201079 = true := by
  decide +kernel
def t201078 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t201078_ok : checkTreeNode 11 72 13 [3,1,0,6,5,0,7,9,8,2] [12] [] t201078 = true := by
  decide +kernel
def t201077 : CertTree := (.conflictDup 3 6 7 9)
theorem t201077_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,7,12,8,2] [] [] t201077 = true := by
  decide +kernel
def t201076 : CertTree := (.conflictDup 0 3 5 7)
theorem t201076_ok : checkTreeNode 11 72 13 [3,1,12,6,5,9,7,0,8,2] [] [] t201076 = true := by
  decide +kernel
def t201075 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t201075_ok : checkTreeNode 11 72 13 [3,1,0,6,5,9,7,0,8,2] [12] [] t201075 = true := by
  decide +kernel
def t201074 : CertTree := (.branch false t216772 [(2,t216773),(6,t216774)])
theorem t201074_ok : checkTreeNode 11 72 13 [3,1,0,6,5,7,0,9,8,2] [] [] t201074 = true := by
  dsimp only [t201074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216772_ok,t216773_ok,t216774_ok]
  decide +kernel
def t201073 : CertTree := (.branch false t216769 [(2,t216770),(7,t216771)])
theorem t201073_ok : checkTreeNode 11 72 13 [3,1,0,6,5,7,9,0,8,2] [] [] t201073 = true := by
  dsimp only [t201073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216769_ok,t216770_ok,t216771_ok]
  decide +kernel
def t174522 : CertTree := (.branch false t201121 [(2,t201122),(3,t201123)])
theorem t174522_ok : checkTreeNode 11 72 12 [3,1,0,0,5,6,10,8,7,2] [] [] t174522 = true := by
  dsimp only [t174522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201121_ok,t201122_ok,t201123_ok]
  decide +kernel
def t174521 : CertTree := (.branch false t201118 [(2,t201119),(7,t201120)])
theorem t174521_ok : checkTreeNode 11 72 12 [3,1,0,10,5,6,8,0,7,2] [] [] t174521 = true := by
  dsimp only [t174521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201118_ok,t201119_ok,t201120_ok]
  decide +kernel
def t174520 : CertTree := (.branch false t201115 [(2,t201116),(7,t201117)])
theorem t174520_ok : checkTreeNode 11 72 12 [3,1,0,8,5,6,10,0,7,2] [] [] t174520 = true := by
  dsimp only [t174520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201115_ok,t201116_ok,t201117_ok]
  decide +kernel
def t174519 : CertTree := (.branch false t201112 [(2,t201113),(6,t201114)])
theorem t174519_ok : checkTreeNode 11 72 12 [3,1,0,9,5,6,0,7,8,2] [] [] t174519 = true := by
  dsimp only [t174519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201112_ok,t201113_ok,t201114_ok]
  decide +kernel
def t174518 : CertTree := (.branch false t201109 [(3,t201110),(8,t201111)])
theorem t174518_ok : checkTreeNode 11 72 12 [3,1,9,0,5,6,8,7,0,2] [] [] t174518 = true := by
  dsimp only [t174518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201109_ok,t201110_ok,t201111_ok]
  decide +kernel
def t174517 : CertTree := (.advance 0 3 t201108)
theorem t174517_ok : checkTreeNode 11 72 12 [3,1,8,0,5,6,10,7,0,2] [] [] t174517 = true := by
  dsimp only [t174517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201108_ok]
  decide +kernel
def t174516 : CertTree := (.branch false t201105 [(2,t201106),(3,t201107)])
theorem t174516_ok : checkTreeNode 11 72 12 [3,1,0,0,5,6,7,9,8,2] [] [] t174516 = true := by
  dsimp only [t174516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201105_ok,t201106_ok,t201107_ok]
  decide +kernel
def t174515 : CertTree := (.branch false t201102 [(2,t201103),(7,t201104)])
theorem t174515_ok : checkTreeNode 11 72 12 [3,1,0,9,5,6,7,0,8,2] [] [] t174515 = true := by
  dsimp only [t174515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201102_ok,t201103_ok,t201104_ok]
  decide +kernel
def t174514 : CertTree := (.advance 0 3 t201101)
theorem t174514_ok : checkTreeNode 11 72 12 [3,1,8,0,5,6,7,10,0,2] [] [] t174514 = true := by
  dsimp only [t174514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201101_ok]
  decide +kernel
def t174513 : CertTree := (.advance 3 5 t201100)
theorem t174513_ok : checkTreeNode 11 72 12 [3,1,0,7,5,6,0,9,8,2] [] [] t174513 = true := by
  dsimp only [t174513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201100_ok]
  decide +kernel
def t174512 : CertTree := (.advance 3 5 t201099)
theorem t174512_ok : checkTreeNode 11 72 12 [3,1,0,7,5,6,9,0,8,2] [] [] t174512 = true := by
  dsimp only [t174512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201099_ok]
  decide +kernel
def t174511 : CertTree := (.branch false t201096 [(2,t201097),(5,t201098)])
theorem t174511_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,10,8,7,2] [] [] t174511 = true := by
  dsimp only [t174511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201096_ok,t201097_ok,t201098_ok]
  decide +kernel
def t174510 : CertTree := (.branch false t201093 [(2,t201094),(5,t201095)])
theorem t174510_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,8,10,7,2] [] [] t174510 = true := by
  dsimp only [t174510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201093_ok,t201094_ok,t201095_ok]
  decide +kernel
def t174509 : CertTree := (.branch false t201090 [(2,t201091),(7,t201092)])
theorem t174509_ok : checkTreeNode 11 72 12 [3,1,0,6,5,10,8,0,7,2] [] [] t174509 = true := by
  dsimp only [t174509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201090_ok,t201091_ok,t201092_ok]
  decide +kernel
def t174508 : CertTree := (.branch false t201087 [(2,t201088),(7,t201089)])
theorem t174508_ok : checkTreeNode 11 72 12 [3,1,0,6,5,8,10,0,7,2] [] [] t174508 = true := by
  dsimp only [t174508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201087_ok,t201088_ok,t201089_ok]
  decide +kernel
def t174507 : CertTree := (.branch false t201084 [(2,t201085),(5,t201086)])
theorem t174507_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,9,7,8,2] [] [] t174507 = true := by
  dsimp only [t174507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201084_ok,t201085_ok,t201086_ok]
  decide +kernel
def t174506 : CertTree := (.branch false t201081 [(2,t201082),(6,t201083)])
theorem t174506_ok : checkTreeNode 11 72 12 [3,1,0,6,5,9,0,7,8,2] [] [] t174506 = true := by
  dsimp only [t174506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201081_ok,t201082_ok,t201083_ok]
  decide +kernel
def t174505 : CertTree := (.branch false t201078 [(2,t201079),(5,t201080)])
theorem t174505_ok : checkTreeNode 11 72 12 [3,1,0,6,5,0,7,9,8,2] [] [] t174505 = true := by
  dsimp only [t174505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201078_ok,t201079_ok,t201080_ok]
  decide +kernel
def t174504 : CertTree := (.branch false t201075 [(2,t201076),(7,t201077)])
theorem t174504_ok : checkTreeNode 11 72 12 [3,1,0,6,5,9,7,0,8,2] [] [] t174504 = true := by
  dsimp only [t174504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201075_ok,t201076_ok,t201077_ok]
  decide +kernel
def t174503 : CertTree := (.advance 4 6 t201074)
theorem t174503_ok : checkTreeNode 11 72 12 [3,1,0,6,5,7,0,9,8,2] [] [] t174503 = true := by
  dsimp only [t174503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201074_ok]
  decide +kernel
def t174502 : CertTree := (.advance 4 6 t201073)
theorem t174502_ok : checkTreeNode 11 72 12 [3,1,0,6,5,7,9,0,8,2] [] [] t174502 = true := by
  dsimp only [t174502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201073_ok]
  decide +kernel
def t139813 : CertTree := (.advance 4 6 t174522)
theorem t139813_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,10,8,7,2] [] [] t139813 = true := by
  dsimp only [t139813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174522_ok]
  decide +kernel
def t139812 : CertTree := (.conflictDup 3 5 7 9)
theorem t139812_ok : checkTreeNode 11 72 11 [3,1,0,10,5,6,0,8,7,2] [] [] t139812 = true := by
  decide +kernel
def t139811 : CertTree := (.conflictDup 1 3 4 6)
theorem t139811_ok : checkTreeNode 11 72 11 [3,1,10,0,5,6,0,8,7,2] [] [] t139811 = true := by
  decide +kernel
def t139810 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t139810_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,0,8,7,2] [10] [] t139810 = true := by
  decide +kernel
def t139809 : CertTree := (.conflictDup 4 7 7 10)
theorem t139809_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,8,10,7,2] [] [] t139809 = true := by
  decide +kernel
def t139808 : CertTree := (.advance 4 6 t174521)
theorem t139808_ok : checkTreeNode 11 72 11 [3,1,0,10,5,6,8,0,7,2] [] [] t139808 = true := by
  dsimp only [t139808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174521_ok]
  decide +kernel
def t139807 : CertTree := (.conflictDup 0 3 5 7)
theorem t139807_ok : checkTreeNode 11 72 11 [3,1,10,0,5,6,8,0,7,2] [] [] t139807 = true := by
  decide +kernel
def t139806 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t139806_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,8,0,7,2] [10] [] t139806 = true := by
  decide +kernel
def t139805 : CertTree := (.conflictDup 3 6 7 10)
theorem t139805_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,0,10,7,2] [] [] t139805 = true := by
  decide +kernel
def t139804 : CertTree := (.advance 4 6 t174520)
theorem t139804_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,10,0,7,2] [] [] t139804 = true := by
  dsimp only [t139804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174520_ok]
  decide +kernel
def t139803 : CertTree := (.conflictDup 1 3 4 6)
theorem t139803_ok : checkTreeNode 11 72 11 [3,1,10,8,5,6,0,0,7,2] [] [] t139803 = true := by
  decide +kernel
def t139802 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t139802_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,0,0,7,2] [10] [] t139802 = true := by
  decide +kernel
def t139801 : CertTree := (.advance 4 6 t174519)
theorem t139801_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,0,7,8,2] [] [] t139801 = true := by
  dsimp only [t139801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174519_ok]
  decide +kernel
def t139800 : CertTree := (.advance 4 6 t174518)
theorem t139800_ok : checkTreeNode 11 72 11 [3,1,9,0,5,6,8,7,0,2] [] [] t139800 = true := by
  dsimp only [t139800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174518_ok]
  decide +kernel
def t139799 : CertTree := (.conflictDup 3 6 7 10)
theorem t139799_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,9,7,10,2] [] [] t139799 = true := by
  decide +kernel
def t139798 : CertTree := (.conflictDup 0 4 5 8)
theorem t139798_ok : checkTreeNode 11 72 11 [3,1,10,8,5,6,9,7,0,2] [] [] t139798 = true := by
  decide +kernel
def t139797 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139797_ok : checkTreeNode 11 72 11 [3,1,0,8,5,6,9,7,0,2] [10] [] t139797 = true := by
  decide +kernel
def t139796 : CertTree := (.conflictDup 0 3 8 10)
theorem t139796_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,0,7,10,2] [] [] t139796 = true := by
  decide +kernel
def t139795 : CertTree := (.advance 4 6 t174517)
theorem t139795_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,10,7,0,2] [] [] t139795 = true := by
  dsimp only [t139795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174517_ok]
  decide +kernel
def t139794 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t139794_ok : checkTreeNode 11 72 11 [3,1,8,10,5,6,0,7,0,2] [] [] t139794 = true := by
  decide +kernel
def t139793 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2106),(1666,p 0x14948739c2908)] [])
theorem t139793_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,0,7,0,2] [10] [] t139793 = true := by
  decide +kernel
def t139792 : CertTree := (.advance 4 6 t174516)
theorem t139792_ok : checkTreeNode 11 72 11 [3,1,0,0,5,6,7,9,8,2] [] [] t139792 = true := by
  dsimp only [t139792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174516_ok]
  decide +kernel
def t139791 : CertTree := (.advance 4 6 t174515)
theorem t139791_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,7,0,8,2] [] [] t139791 = true := by
  dsimp only [t139791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174515_ok]
  decide +kernel
def t139790 : CertTree := (.conflictDup 3 6 7 10)
theorem t139790_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,7,8,10,2] [] [] t139790 = true := by
  decide +kernel
def t139789 : CertTree := (.conflictDup 1 3 4 6)
theorem t139789_ok : checkTreeNode 11 72 11 [3,1,10,9,5,6,7,8,0,2] [] [] t139789 = true := by
  decide +kernel
def t139788 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139788_ok : checkTreeNode 11 72 11 [3,1,0,9,5,6,7,8,0,2] [10] [] t139788 = true := by
  decide +kernel
def t139787 : CertTree := (.conflictDup 0 3 8 10)
theorem t139787_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,7,0,10,2] [] [] t139787 = true := by
  decide +kernel
def t139786 : CertTree := (.advance 4 6 t174514)
theorem t139786_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,7,10,0,2] [] [] t139786 = true := by
  dsimp only [t139786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174514_ok]
  decide +kernel
def t139785 : CertTree := (.conflictDup 2 4 4 7)
theorem t139785_ok : checkTreeNode 11 72 11 [3,1,8,10,5,6,7,0,0,2] [] [] t139785 = true := by
  decide +kernel
def t139784 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(2291,p 0x1544841c2108),(625,p 0xa4a42108)] [])
theorem t139784_ok : checkTreeNode 11 72 11 [3,1,8,0,5,6,7,0,0,2] [10] [] t139784 = true := by
  decide +kernel
def t139783 : CertTree := (.advance 4 6 t174513)
theorem t139783_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,0,9,8,2] [] [] t139783 = true := by
  dsimp only [t139783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174513_ok]
  decide +kernel
def t139782 : CertTree := (.advance 4 6 t174512)
theorem t139782_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,9,0,8,2] [] [] t139782 = true := by
  dsimp only [t139782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174512_ok]
  decide +kernel
def t139781 : CertTree := (.conflictDup 3 5 8 10)
theorem t139781_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,9,8,10,2] [] [] t139781 = true := by
  decide +kernel
def t139780 : CertTree := (.conflictDup 2 4 6 8)
theorem t139780_ok : checkTreeNode 11 72 11 [3,1,10,7,5,6,9,8,0,2] [] [] t139780 = true := by
  decide +kernel
def t139779 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139779_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,9,8,0,2] [10] [] t139779 = true := by
  decide +kernel
def t139778 : CertTree := (.conflictDup 3 5 8 10)
theorem t139778_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,8,9,10,2] [] [] t139778 = true := by
  decide +kernel
def t139777 : CertTree := (.conflictDup 2 4 6 8)
theorem t139777_ok : checkTreeNode 11 72 11 [3,1,10,7,5,6,8,9,0,2] [] [] t139777 = true := by
  decide +kernel
def t139776 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139776_ok : checkTreeNode 11 72 11 [3,1,0,7,5,6,8,9,0,2] [10] [] t139776 = true := by
  decide +kernel
def t139775 : CertTree := (.advance 3 5 t174511)
theorem t139775_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,10,8,7,2] [] [] t139775 = true := by
  dsimp only [t139775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174511_ok]
  decide +kernel
def t139774 : CertTree := (.conflictDup 4 6 7 9)
theorem t139774_ok : checkTreeNode 11 72 11 [3,1,0,6,5,10,0,8,7,2] [] [] t139774 = true := by
  decide +kernel
def t139773 : CertTree := (.conflictDup 1 4 7 10)
theorem t139773_ok : checkTreeNode 11 72 11 [3,1,10,6,5,0,0,8,7,2] [] [] t139773 = true := by
  decide +kernel
def t139772 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t139772_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,0,8,7,2] [10] [] t139772 = true := by
  decide +kernel
def t139771 : CertTree := (.advance 3 5 t174510)
theorem t139771_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,8,10,7,2] [] [] t139771 = true := by
  dsimp only [t139771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174510_ok]
  decide +kernel
def t139770 : CertTree := (.advance 3 5 t174509)
theorem t139770_ok : checkTreeNode 11 72 11 [3,1,0,6,5,10,8,0,7,2] [] [] t139770 = true := by
  dsimp only [t139770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174509_ok]
  decide +kernel
def t139769 : CertTree := (.conflictDup 1 3 3 5)
theorem t139769_ok : checkTreeNode 11 72 11 [3,1,10,6,5,0,8,0,7,2] [] [] t139769 = true := by
  decide +kernel
def t139768 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t139768_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,8,0,7,2] [10] [] t139768 = true := by
  decide +kernel
def t139767 : CertTree := (.conflictDup 3 6 7 10)
theorem t139767_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,0,10,7,2] [] [] t139767 = true := by
  decide +kernel
def t139766 : CertTree := (.advance 3 5 t174508)
theorem t139766_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,10,0,7,2] [] [] t139766 = true := by
  dsimp only [t139766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174508_ok]
  decide +kernel
def t139765 : CertTree := (.conflictDup 1 3 3 5)
theorem t139765_ok : checkTreeNode 11 72 11 [3,1,10,6,5,8,0,0,7,2] [] [] t139765 = true := by
  decide +kernel
def t139764 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t139764_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,0,0,7,2] [10] [] t139764 = true := by
  decide +kernel
def t139763 : CertTree := (.advance 3 5 t174507)
theorem t139763_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,9,7,8,2] [] [] t139763 = true := by
  dsimp only [t139763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174507_ok]
  decide +kernel
def t139762 : CertTree := (.advance 3 5 t174506)
theorem t139762_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,0,7,8,2] [] [] t139762 = true := by
  dsimp only [t139762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174506_ok]
  decide +kernel
def t139761 : CertTree := (.conflictDup 5 7 7 9)
theorem t139761_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,8,7,10,2] [] [] t139761 = true := by
  decide +kernel
def t139760 : CertTree := (.conflictDup 1 4 5 7)
theorem t139760_ok : checkTreeNode 11 72 11 [3,1,10,6,5,9,8,7,0,2] [] [] t139760 = true := by
  decide +kernel
def t139759 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139759_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,8,7,0,2] [10] [] t139759 = true := by
  decide +kernel
def t139758 : CertTree := (.conflictDup 3 6 7 10)
theorem t139758_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,9,7,10,2] [] [] t139758 = true := by
  decide +kernel
def t139757 : CertTree := (.conflictDup 2 4 6 8)
theorem t139757_ok : checkTreeNode 11 72 11 [3,1,10,6,5,8,9,7,0,2] [] [] t139757 = true := by
  decide +kernel
def t139756 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139756_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,9,7,0,2] [10] [] t139756 = true := by
  decide +kernel
def t139755 : CertTree := (.advance 3 5 t174505)
theorem t139755_ok : checkTreeNode 11 72 11 [3,1,0,6,5,0,7,9,8,2] [] [] t139755 = true := by
  dsimp only [t139755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174505_ok]
  decide +kernel
def t139754 : CertTree := (.advance 3 5 t174504)
theorem t139754_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,7,0,8,2] [] [] t139754 = true := by
  dsimp only [t139754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174504_ok]
  decide +kernel
def t139753 : CertTree := (.conflictDup 3 6 7 10)
theorem t139753_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,7,8,10,2] [] [] t139753 = true := by
  decide +kernel
def t139752 : CertTree := (.conflictDup 2 4 5 7)
theorem t139752_ok : checkTreeNode 11 72 11 [3,1,10,6,5,9,7,8,0,2] [] [] t139752 = true := by
  decide +kernel
def t139751 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139751_ok : checkTreeNode 11 72 11 [3,1,0,6,5,9,7,8,0,2] [10] [] t139751 = true := by
  decide +kernel
def t139750 : CertTree := (.conflictDup 3 6 7 9)
theorem t139750_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,7,9,10,2] [] [] t139750 = true := by
  decide +kernel
def t139749 : CertTree := (.conflictDup 2 4 6 8)
theorem t139749_ok : checkTreeNode 11 72 11 [3,1,10,6,5,8,7,9,0,2] [] [] t139749 = true := by
  decide +kernel
def t139748 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139748_ok : checkTreeNode 11 72 11 [3,1,0,6,5,8,7,9,0,2] [10] [] t139748 = true := by
  decide +kernel
def t139747 : CertTree := (.advance 3 5 t174503)
theorem t139747_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,0,9,8,2] [] [] t139747 = true := by
  dsimp only [t139747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174503_ok]
  decide +kernel
def t139746 : CertTree := (.advance 3 5 t174502)
theorem t139746_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,9,0,8,2] [] [] t139746 = true := by
  dsimp only [t139746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174502_ok]
  decide +kernel
def t139745 : CertTree := (.conflictDup 4 6 8 10)
theorem t139745_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,9,8,10,2] [] [] t139745 = true := by
  decide +kernel
def t139744 : CertTree := (.conflictDup 1 4 6 8)
theorem t139744_ok : checkTreeNode 11 72 11 [3,1,10,6,5,7,9,8,0,2] [] [] t139744 = true := by
  decide +kernel
def t139743 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139743_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,9,8,0,2] [10] [] t139743 = true := by
  decide +kernel
def t139742 : CertTree := (.conflictDup 4 6 8 10)
theorem t139742_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,8,9,10,2] [] [] t139742 = true := by
  decide +kernel
def t139741 : CertTree := (.conflictDup 1 4 6 8)
theorem t139741_ok : checkTreeNode 11 72 11 [3,1,10,6,5,7,8,9,0,2] [] [] t139741 = true := by
  decide +kernel
def t139740 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139740_ok : checkTreeNode 11 72 11 [3,1,0,6,5,7,8,9,0,2] [10] [] t139740 = true := by
  decide +kernel
def t100696 : CertTree := (.branch false t139810 [(2,t139811),(3,t139812),(6,t139813)])
theorem t100696_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,8,7,2] [] [] t100696 = true := by
  dsimp only [t100696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139810_ok,t139811_ok,t139812_ok,t139813_ok]
  decide +kernel
def t100695 : CertTree := (.branch false t139806 [(2,t139807),(3,t139808),(7,t139809)])
theorem t100695_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,8,0,7,2] [] [] t100695 = true := by
  dsimp only [t100695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139806_ok,t139807_ok,t139808_ok,t139809_ok]
  decide +kernel
def t100694 : CertTree := (.branch false t139802 [(2,t139803),(6,t139804),(7,t139805)])
theorem t100694_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,0,7,2] [] [] t100694 = true := by
  dsimp only [t100694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139802_ok,t139803_ok,t139804_ok,t139805_ok]
  decide +kernel
def t100693 : CertTree := (.conflictDup 5 7 7 9)
theorem t100693_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,9,7,8,2] [] [] t100693 = true := by
  decide +kernel
def t100692 : CertTree := (.advance 8 10 t139801)
theorem t100692_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,0,7,8,2] [] [] t100692 = true := by
  dsimp only [t100692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139801_ok]
  decide +kernel
def t100691 : CertTree := (.conflictDup 1 3 8 10)
theorem t100691_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,0,7,8,2] [] [] t100691 = true := by
  decide +kernel
def t100690 : CertTree := (.dual 2 [(1,p 0x739c58e18c4),(1,p 0x39ce)] [])
theorem t100690_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,0,7,8,2] [9] [] t100690 = true := by
  decide +kernel
def t100689 : CertTree := (.conflictDup 4 6 8 10)
theorem t100689_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,8,7,9,2] [] [] t100689 = true := by
  decide +kernel
def t100688 : CertTree := (.conflictDup 3 5 5 7)
theorem t100688_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,8,7,0,2] [] [] t100688 = true := by
  decide +kernel
def t100687 : CertTree := (.advance 1 3 t139800)
theorem t100687_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,8,7,0,2] [] [] t100687 = true := by
  dsimp only [t100687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139800_ok]
  decide +kernel
def t100686 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100686_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,8,7,0,2] [9] [] t100686 = true := by
  decide +kernel
def t100685 : CertTree := (.conflictDup 4 6 8 10)
theorem t100685_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,7,9,2] [] [] t100685 = true := by
  decide +kernel
def t100684 : CertTree := (.branch false t139797 [(2,t139798),(8,t139799)])
theorem t100684_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,9,7,0,2] [] [] t100684 = true := by
  dsimp only [t100684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139797_ok,t139798_ok,t139799_ok]
  decide +kernel
def t100683 : CertTree := (.conflictDup 0 3 3 5)
theorem t100683_ok : checkTreeNode 11 72 10 [3,1,9,8,5,6,0,7,0,2] [] [] t100683 = true := by
  decide +kernel
def t100682 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100682_ok : checkTreeNode 11 72 10 [3,1,0,8,5,6,0,7,0,2] [9] [] t100682 = true := by
  decide +kernel
def t100681 : CertTree := (.branch false t139793 [(3,t139794),(6,t139795),(8,t139796)])
theorem t100681_ok : checkTreeNode 11 72 10 [3,1,8,0,5,6,0,7,0,2] [] [] t100681 = true := by
  dsimp only [t100681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139793_ok,t139794_ok,t139795_ok,t139796_ok]
  decide +kernel
def t100680 : CertTree := (.advance 8 10 t139792)
theorem t100680_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,9,8,2] [] [] t100680 = true := by
  dsimp only [t100680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139792_ok]
  decide +kernel
def t100679 : CertTree := (.advance 8 10 t139791)
theorem t100679_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,7,0,8,2] [] [] t100679 = true := by
  dsimp only [t100679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139791_ok]
  decide +kernel
def t100678 : CertTree := (.conflictDup 1 3 8 10)
theorem t100678_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,7,0,8,2] [] [] t100678 = true := by
  decide +kernel
def t100677 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t100677_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,0,8,2] [9] [] t100677 = true := by
  decide +kernel
def t100676 : CertTree := (.conflictDup 4 6 8 10)
theorem t100676_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,8,9,2] [] [] t100676 = true := by
  decide +kernel
def t100675 : CertTree := (.branch false t139788 [(2,t139789),(8,t139790)])
theorem t100675_ok : checkTreeNode 11 72 10 [3,1,0,9,5,6,7,8,0,2] [] [] t100675 = true := by
  dsimp only [t100675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139788_ok,t139789_ok,t139790_ok]
  decide +kernel
def t100674 : CertTree := (.conflictDup 0 3 5 7)
theorem t100674_ok : checkTreeNode 11 72 10 [3,1,9,0,5,6,7,8,0,2] [] [] t100674 = true := by
  decide +kernel
def t100673 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100673_ok : checkTreeNode 11 72 10 [3,1,0,0,5,6,7,8,0,2] [9] [] t100673 = true := by
  decide +kernel
def t100672 : CertTree := (.branch false t139784 [(3,t139785),(7,t139786),(8,t139787)])
theorem t100672_ok : checkTreeNode 11 72 10 [3,1,8,0,5,6,7,0,0,2] [] [] t100672 = true := by
  dsimp only [t100672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139784_ok,t139785_ok,t139786_ok,t139787_ok]
  decide +kernel
def t100671 : CertTree := (.advance 8 10 t139783)
theorem t100671_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,9,8,2] [] [] t100671 = true := by
  dsimp only [t100671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139783_ok]
  decide +kernel
def t100670 : CertTree := (.advance 8 10 t139782)
theorem t100670_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,9,0,8,2] [] [] t100670 = true := by
  dsimp only [t100670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139782_ok]
  decide +kernel
def t100669 : CertTree := (.conflictDup 1 3 8 10)
theorem t100669_ok : checkTreeNode 11 72 10 [3,1,9,7,5,6,0,0,8,2] [] [] t100669 = true := by
  decide +kernel
def t100668 : CertTree := (.dual 9998 [(714,p 0x2aa92730939439c834618830c2),(715,p 0x131ce70e18c4),(1428,p 0x2239ce)] [])
theorem t100668_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,0,8,2] [9] [] t100668 = true := by
  decide +kernel
def t100667 : CertTree := (.conflictDup 4 6 8 10)
theorem t100667_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,8,9,2] [] [] t100667 = true := by
  decide +kernel
def t100666 : CertTree := (.branch false t139779 [(2,t139780),(8,t139781)])
theorem t100666_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,9,8,0,2] [] [] t100666 = true := by
  dsimp only [t100666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139779_ok,t139780_ok,t139781_ok]
  decide +kernel
def t100665 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t100665_ok : checkTreeNode 11 72 10 [3,1,9,7,5,6,0,8,0,2] [] [] t100665 = true := by
  decide +kernel
def t100664 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100664_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,0,8,0,2] [9] [] t100664 = true := by
  decide +kernel
def t100663 : CertTree := (.conflictDup 4 6 8 10)
theorem t100663_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,8,0,9,2] [] [] t100663 = true := by
  decide +kernel
def t100662 : CertTree := (.branch false t139776 [(2,t139777),(8,t139778)])
theorem t100662_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,8,9,0,2] [] [] t100662 = true := by
  dsimp only [t100662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139776_ok,t139777_ok,t139778_ok]
  decide +kernel
def t100661 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t100661_ok : checkTreeNode 11 72 10 [3,1,9,7,5,6,8,0,0,2] [] [] t100661 = true := by
  decide +kernel
def t100660 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t100660_ok : checkTreeNode 11 72 10 [3,1,0,7,5,6,8,0,0,2] [9] [] t100660 = true := by
  decide +kernel
def t100659 : CertTree := (.branch false t139772 [(2,t139773),(5,t139774),(6,t139775)])
theorem t100659_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,8,7,2] [] [] t100659 = true := by
  dsimp only [t100659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139772_ok,t139773_ok,t139774_ok,t139775_ok]
  decide +kernel
def t100658 : CertTree := (.branch false t139768 [(2,t139769),(5,t139770),(7,t139771)])
theorem t100658_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,8,0,7,2] [] [] t100658 = true := by
  dsimp only [t100658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139768_ok,t139769_ok,t139770_ok,t139771_ok]
  decide +kernel
def t100657 : CertTree := (.branch false t139764 [(2,t139765),(6,t139766),(7,t139767)])
theorem t100657_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,0,7,2] [] [] t100657 = true := by
  dsimp only [t100657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139764_ok,t139765_ok,t139766_ok,t139767_ok]
  decide +kernel
def t100656 : CertTree := (.advance 8 10 t139763)
theorem t100656_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,9,7,8,2] [] [] t100656 = true := by
  dsimp only [t100656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139763_ok]
  decide +kernel
def t100655 : CertTree := (.advance 8 10 t139762)
theorem t100655_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,0,7,8,2] [] [] t100655 = true := by
  dsimp only [t100655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139762_ok]
  decide +kernel
def t100654 : CertTree := (.conflictDup 1 3 8 10)
theorem t100654_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,0,7,8,2] [] [] t100654 = true := by
  decide +kernel
def t100653 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100653_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,0,7,8,2] [9] [] t100653 = true := by
  decide +kernel
def t100652 : CertTree := (.conflictDup 3 5 8 10)
theorem t100652_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,8,7,9,2] [] [] t100652 = true := by
  decide +kernel
def t100651 : CertTree := (.branch false t139759 [(2,t139760),(8,t139761)])
theorem t100651_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,8,7,0,2] [] [] t100651 = true := by
  dsimp only [t100651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139759_ok,t139760_ok,t139761_ok]
  decide +kernel
def t100650 : CertTree := (.conflictDup 2 4 6 8)
theorem t100650_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,8,7,0,2] [] [] t100650 = true := by
  decide +kernel
def t100649 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100649_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,8,7,0,2] [9] [] t100649 = true := by
  decide +kernel
def t100648 : CertTree := (.conflictDup 3 5 8 10)
theorem t100648_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,7,9,2] [] [] t100648 = true := by
  decide +kernel
def t100647 : CertTree := (.branch false t139756 [(2,t139757),(8,t139758)])
theorem t100647_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,9,7,0,2] [] [] t100647 = true := by
  dsimp only [t100647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139756_ok,t139757_ok,t139758_ok]
  decide +kernel
def t100646 : CertTree := (.conflictDup 0 3 4 6)
theorem t100646_ok : checkTreeNode 11 72 10 [3,1,9,6,5,8,0,7,0,2] [] [] t100646 = true := by
  decide +kernel
def t100645 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t100645_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,0,7,0,2] [9] [] t100645 = true := by
  decide +kernel
def t100644 : CertTree := (.advance 8 10 t139755)
theorem t100644_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,9,8,2] [] [] t100644 = true := by
  dsimp only [t100644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139755_ok]
  decide +kernel
def t100643 : CertTree := (.advance 8 10 t139754)
theorem t100643_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,7,0,8,2] [] [] t100643 = true := by
  dsimp only [t100643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139754_ok]
  decide +kernel
def t100642 : CertTree := (.conflictDup 1 3 8 10)
theorem t100642_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,7,0,8,2] [] [] t100642 = true := by
  decide +kernel
def t100641 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t100641_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,0,8,2] [9] [] t100641 = true := by
  decide +kernel
def t100640 : CertTree := (.conflictDup 3 5 8 10)
theorem t100640_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,8,9,2] [] [] t100640 = true := by
  decide +kernel
def t100639 : CertTree := (.branch false t139751 [(2,t139752),(8,t139753)])
theorem t100639_ok : checkTreeNode 11 72 10 [3,1,0,6,5,9,7,8,0,2] [] [] t100639 = true := by
  dsimp only [t100639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139751_ok,t139752_ok,t139753_ok]
  decide +kernel
def t100638 : CertTree := (.conflictDup 2 4 6 8)
theorem t100638_ok : checkTreeNode 11 72 10 [3,1,9,6,5,0,7,8,0,2] [] [] t100638 = true := by
  decide +kernel
def t100637 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100637_ok : checkTreeNode 11 72 10 [3,1,0,6,5,0,7,8,0,2] [9] [] t100637 = true := by
  decide +kernel
def t100636 : CertTree := (.conflictDup 3 5 8 10)
theorem t100636_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,0,9,2] [] [] t100636 = true := by
  decide +kernel
def t100635 : CertTree := (.branch false t139748 [(2,t139749),(8,t139750)])
theorem t100635_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,9,0,2] [] [] t100635 = true := by
  dsimp only [t100635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139748_ok,t139749_ok,t139750_ok]
  decide +kernel
def t100634 : CertTree := (.conflictDup 2 4 5 7)
theorem t100634_ok : checkTreeNode 11 72 10 [3,1,9,6,5,8,7,0,0,2] [] [] t100634 = true := by
  decide +kernel
def t100633 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100633_ok : checkTreeNode 11 72 10 [3,1,0,6,5,8,7,0,0,2] [9] [] t100633 = true := by
  decide +kernel
def t100632 : CertTree := (.advance 8 10 t139747)
theorem t100632_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,9,8,2] [] [] t100632 = true := by
  dsimp only [t100632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139747_ok]
  decide +kernel
def t100631 : CertTree := (.advance 8 10 t139746)
theorem t100631_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,9,0,8,2] [] [] t100631 = true := by
  dsimp only [t100631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139746_ok]
  decide +kernel
def t100630 : CertTree := (.conflictDup 1 3 8 10)
theorem t100630_ok : checkTreeNode 11 72 10 [3,1,9,6,5,7,0,0,8,2] [] [] t100630 = true := by
  decide +kernel
def t100629 : CertTree := (.dual 9998 [(714,p 0x2aa92730939439c834618830c2),(715,p 0x131ce70e18c4),(1428,p 0x2239ce)] [])
theorem t100629_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,0,8,2] [9] [] t100629 = true := by
  decide +kernel
def t100628 : CertTree := (.conflictDup 3 5 8 10)
theorem t100628_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,8,9,2] [] [] t100628 = true := by
  decide +kernel
def t100627 : CertTree := (.branch false t139743 [(2,t139744),(8,t139745)])
theorem t100627_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,9,8,0,2] [] [] t100627 = true := by
  dsimp only [t100627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139743_ok,t139744_ok,t139745_ok]
  decide +kernel
def t100626 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t100626_ok : checkTreeNode 11 72 10 [3,1,9,6,5,7,0,8,0,2] [] [] t100626 = true := by
  decide +kernel
def t100625 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100625_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,0,8,0,2] [9] [] t100625 = true := by
  decide +kernel
def t100624 : CertTree := (.conflictDup 3 5 8 10)
theorem t100624_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,8,0,9,2] [] [] t100624 = true := by
  decide +kernel
def t100623 : CertTree := (.branch false t139740 [(2,t139741),(8,t139742)])
theorem t100623_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,8,9,0,2] [] [] t100623 = true := by
  dsimp only [t100623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139740_ok,t139741_ok,t139742_ok]
  decide +kernel
def t100622 : CertTree := (.conflictDup 2 4 5 7)
theorem t100622_ok : checkTreeNode 11 72 10 [3,1,9,6,5,7,8,0,0,2] [] [] t100622 = true := by
  decide +kernel
def t100621 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t100621_ok : checkTreeNode 11 72 10 [3,1,0,6,5,7,8,0,0,2] [9] [] t100621 = true := by
  decide +kernel
def t62185 : CertTree := (.advance 8 10 t100696)
theorem t62185_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,8,7,2] [] [] t62185 = true := by
  dsimp only [t62185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100696_ok]
  decide +kernel
def t62184 : CertTree := (.advance 8 10 t100695)
theorem t62184_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,0,7,2] [] [] t62184 = true := by
  dsimp only [t62184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100695_ok]
  decide +kernel
def t62183 : CertTree := (.advance 8 10 t100694)
theorem t62183_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,0,7,2] [] [] t62183 = true := by
  dsimp only [t62183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100694_ok]
  decide +kernel
def t62182 : CertTree := (.conflictDup 1 3 8 10)
theorem t62182_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,0,7,2] [] [] t62182 = true := by
  decide +kernel
def t62181 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t62181_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,0,7,2] [8] [] t62181 = true := by
  decide +kernel
def t62180 : CertTree := (.branch false t100690 [(2,t100691),(3,t100692),(6,t100693)])
theorem t62180_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,7,8,2] [] [] t62180 = true := by
  dsimp only [t62180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100690_ok,t100691_ok,t100692_ok,t100693_ok]
  decide +kernel
def t62179 : CertTree := (.branch false t100686 [(2,t100687),(3,t100688),(8,t100689)])
theorem t62179_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,8,7,0,2] [] [] t62179 = true := by
  dsimp only [t62179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100686_ok,t100687_ok,t100688_ok,t100689_ok]
  decide +kernel
def t62178 : CertTree := (.branch false t100682 [(2,t100683),(6,t100684),(8,t100685)])
theorem t62178_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,0,7,0,2] [] [] t62178 = true := by
  dsimp only [t62178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100682_ok,t100683_ok,t100684_ok,t100685_ok]
  decide +kernel
def t62177 : CertTree := (.advance 1 3 t100681)
theorem t62177_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,0,7,0,2] [] [] t62177 = true := by
  dsimp only [t62177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100681_ok]
  decide +kernel
def t62176 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t62176_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,0,7,0,2] [8] [] t62176 = true := by
  decide +kernel
def t62175 : CertTree := (.branch false t100677 [(2,t100678),(3,t100679),(7,t100680)])
theorem t62175_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,0,8,2] [] [] t62175 = true := by
  dsimp only [t62175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100677_ok,t100678_ok,t100679_ok,t100680_ok]
  decide +kernel
def t62174 : CertTree := (.branch false t100673 [(2,t100674),(3,t100675),(8,t100676)])
theorem t62174_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,8,0,2] [] [] t62174 = true := by
  dsimp only [t62174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100673_ok,t100674_ok,t100675_ok,t100676_ok]
  decide +kernel
def t62173 : CertTree := (.conflictDup 3 5 5 7)
theorem t62173_ok : checkTreeNode 11 72 9 [3,1,0,8,5,6,7,0,0,2] [] [] t62173 = true := by
  decide +kernel
def t62172 : CertTree := (.advance 1 3 t100672)
theorem t62172_ok : checkTreeNode 11 72 9 [3,1,8,0,5,6,7,0,0,2] [] [] t62172 = true := by
  dsimp only [t62172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100672_ok]
  decide +kernel
def t62171 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t62171_ok : checkTreeNode 11 72 9 [3,1,0,0,5,6,7,0,0,2] [8] [] t62171 = true := by
  decide +kernel
def t62170 : CertTree := (.branch false t100668 [(2,t100669),(6,t100670),(7,t100671)])
theorem t62170_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,0,8,2] [] [] t62170 = true := by
  dsimp only [t62170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100668_ok,t100669_ok,t100670_ok,t100671_ok]
  decide +kernel
def t62169 : CertTree := (.branch false t100664 [(2,t100665),(6,t100666),(8,t100667)])
theorem t62169_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,8,0,2] [] [] t62169 = true := by
  dsimp only [t62169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100664_ok,t100665_ok,t100666_ok,t100667_ok]
  decide +kernel
def t62168 : CertTree := (.branch false t100660 [(2,t100661),(7,t100662),(8,t100663)])
theorem t62168_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,8,0,0,2] [] [] t62168 = true := by
  dsimp only [t62168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100660_ok,t100661_ok,t100662_ok,t100663_ok]
  decide +kernel
def t62167 : CertTree := (.conflictDup 0 3 3 5)
theorem t62167_ok : checkTreeNode 11 72 9 [3,1,8,7,5,6,0,0,0,2] [] [] t62167 = true := by
  decide +kernel
def t62166 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t62166_ok : checkTreeNode 11 72 9 [3,1,0,7,5,6,0,0,0,2] [8] [] t62166 = true := by
  decide +kernel
def t62165 : CertTree := (.advance 8 10 t100659)
theorem t62165_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,8,7,2] [] [] t62165 = true := by
  dsimp only [t62165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100659_ok]
  decide +kernel
def t62164 : CertTree := (.advance 8 10 t100658)
theorem t62164_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,0,7,2] [] [] t62164 = true := by
  dsimp only [t62164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100658_ok]
  decide +kernel
def t62163 : CertTree := (.advance 8 10 t100657)
theorem t62163_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,0,7,2] [] [] t62163 = true := by
  dsimp only [t62163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100657_ok]
  decide +kernel
def t62162 : CertTree := (.conflictDup 1 3 8 10)
theorem t62162_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,0,7,2] [] [] t62162 = true := by
  decide +kernel
def t62161 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t62161_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,0,7,2] [8] [] t62161 = true := by
  decide +kernel
def t62160 : CertTree := (.branch false t100653 [(2,t100654),(5,t100655),(6,t100656)])
theorem t62160_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,7,8,2] [] [] t62160 = true := by
  dsimp only [t62160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100653_ok,t100654_ok,t100655_ok,t100656_ok]
  decide +kernel
def t62159 : CertTree := (.branch false t100649 [(2,t100650),(5,t100651),(8,t100652)])
theorem t62159_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,8,7,0,2] [] [] t62159 = true := by
  dsimp only [t62159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100649_ok,t100650_ok,t100651_ok,t100652_ok]
  decide +kernel
def t62158 : CertTree := (.branch false t100645 [(2,t100646),(6,t100647),(8,t100648)])
theorem t62158_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,0,7,0,2] [] [] t62158 = true := by
  dsimp only [t62158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100645_ok,t100646_ok,t100647_ok,t100648_ok]
  decide +kernel
def t62157 : CertTree := (.dual 9 [(1,p 0xa9494134463143188),(1,p 0x54a4a08a2318a)] [])
theorem t62157_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,0,7,0,2] [] [] t62157 = true := by
  decide +kernel
def t62156 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t62156_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,0,7,0,2] [8] [] t62156 = true := by
  decide +kernel
def t62155 : CertTree := (.branch false t100641 [(2,t100642),(5,t100643),(7,t100644)])
theorem t62155_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,0,8,2] [] [] t62155 = true := by
  dsimp only [t62155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100641_ok,t100642_ok,t100643_ok,t100644_ok]
  decide +kernel
def t62154 : CertTree := (.branch false t100637 [(2,t100638),(5,t100639),(8,t100640)])
theorem t62154_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,8,0,2] [] [] t62154 = true := by
  dsimp only [t62154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100637_ok,t100638_ok,t100639_ok,t100640_ok]
  decide +kernel
def t62153 : CertTree := (.branch false t100633 [(2,t100634),(7,t100635),(8,t100636)])
theorem t62153_ok : checkTreeNode 11 72 9 [3,1,0,6,5,8,7,0,0,2] [] [] t62153 = true := by
  dsimp only [t62153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100633_ok,t100634_ok,t100635_ok,t100636_ok]
  decide +kernel
def t62152 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t62152_ok : checkTreeNode 11 72 9 [3,1,8,6,5,0,7,0,0,2] [] [] t62152 = true := by
  decide +kernel
def t62151 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62151_ok : checkTreeNode 11 72 9 [3,1,0,6,5,0,7,0,0,2] [8] [] t62151 = true := by
  decide +kernel
def t62150 : CertTree := (.branch false t100629 [(2,t100630),(6,t100631),(7,t100632)])
theorem t62150_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,0,8,2] [] [] t62150 = true := by
  dsimp only [t62150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100629_ok,t100630_ok,t100631_ok,t100632_ok]
  decide +kernel
def t62149 : CertTree := (.branch false t100625 [(2,t100626),(6,t100627),(8,t100628)])
theorem t62149_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,8,0,2] [] [] t62149 = true := by
  dsimp only [t62149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100625_ok,t100626_ok,t100627_ok,t100628_ok]
  decide +kernel
def t62148 : CertTree := (.branch false t100621 [(2,t100622),(7,t100623),(8,t100624)])
theorem t62148_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,8,0,0,2] [] [] t62148 = true := by
  dsimp only [t62148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100621_ok,t100622_ok,t100623_ok,t100624_ok]
  decide +kernel
def t62147 : CertTree := (.conflictDup 0 3 4 6)
theorem t62147_ok : checkTreeNode 11 72 9 [3,1,8,6,5,7,0,0,0,2] [] [] t62147 = true := by
  decide +kernel
def t62146 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t62146_ok : checkTreeNode 11 72 9 [3,1,0,6,5,7,0,0,0,2] [8] [] t62146 = true := by
  decide +kernel
def t31790 : CertTree := (.branch false t62181 [(2,t62182),(3,t62183),(6,t62184),(7,t62185)])
theorem t31790_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,0,7,2] [] [] t31790 = true := by
  dsimp only [t31790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62181_ok,t62182_ok,t62183_ok,t62184_ok,t62185_ok]
  decide +kernel
def t31789 : CertTree := (.branch false t62176 [(2,t62177),(3,t62178),(6,t62179),(8,t62180)])
theorem t31789_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,7,0,2] [] [] t31789 = true := by
  dsimp only [t31789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62176_ok,t62177_ok,t62178_ok,t62179_ok,t62180_ok]
  decide +kernel
def t31788 : CertTree := (.branch false t62171 [(2,t62172),(3,t62173),(7,t62174),(8,t62175)])
theorem t31788_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,7,0,0,2] [] [] t31788 = true := by
  dsimp only [t31788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62171_ok,t62172_ok,t62173_ok,t62174_ok,t62175_ok]
  decide +kernel
def t31787 : CertTree := (.branch false t62166 [(2,t62167),(6,t62168),(7,t62169),(8,t62170)])
theorem t31787_ok : checkTreeNode 11 72 8 [3,1,0,7,5,6,0,0,0,2] [] [] t31787 = true := by
  dsimp only [t31787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62166_ok,t62167_ok,t62168_ok,t62169_ok,t62170_ok]
  decide +kernel
def t31786 : CertTree := (.conflictDup 0 3 4 6)
theorem t31786_ok : checkTreeNode 11 72 8 [3,1,7,0,5,6,0,0,0,2] [] [] t31786 = true := by
  decide +kernel
def t31785 : CertTree := (.dual 10000 [(238,p 0x1555520e610728f34618830c2),(1667,p 0x155511ce60e728d1c318818c2),(238,p 0xaa278e730b1c318818c2),(714,p 0x1544739c58e18c4)] [])
theorem t31785_ok : checkTreeNode 11 72 8 [3,1,0,0,5,6,0,0,0,2] [7] [] t31785 = true := by
  decide +kernel
def t31784 : CertTree := (.branch false t62161 [(2,t62162),(5,t62163),(6,t62164),(7,t62165)])
theorem t31784_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,0,7,2] [] [] t31784 = true := by
  dsimp only [t31784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62161_ok,t62162_ok,t62163_ok,t62164_ok,t62165_ok]
  decide +kernel
def t31783 : CertTree := (.branch false t62156 [(2,t62157),(5,t62158),(6,t62159),(8,t62160)])
theorem t31783_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,7,0,2] [] [] t31783 = true := by
  dsimp only [t31783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62156_ok,t62157_ok,t62158_ok,t62159_ok,t62160_ok]
  decide +kernel
def t31782 : CertTree := (.branch false t62151 [(2,t62152),(5,t62153),(7,t62154),(8,t62155)])
theorem t31782_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,7,0,0,2] [] [] t31782 = true := by
  dsimp only [t31782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62151_ok,t62152_ok,t62153_ok,t62154_ok,t62155_ok]
  decide +kernel
def t31781 : CertTree := (.branch false t62146 [(2,t62147),(6,t62148),(7,t62149),(8,t62150)])
theorem t31781_ok : checkTreeNode 11 72 8 [3,1,0,6,5,7,0,0,0,2] [] [] t31781 = true := by
  dsimp only [t31781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62146_ok,t62147_ok,t62148_ok,t62149_ok,t62150_ok]
  decide +kernel
def t31780 : CertTree := (.conflictDup 0 3 3 5)
theorem t31780_ok : checkTreeNode 11 72 8 [3,1,7,6,5,0,0,0,0,2] [] [] t31780 = true := by
  decide +kernel
def t31779 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t31779_ok : checkTreeNode 11 72 8 [3,1,0,6,5,0,0,0,0,2] [7] [] t31779 = true := by
  decide +kernel
def t13326 : CertTree := (.branch false t31785 [(2,t31786),(3,t31787),(6,t31788),(7,t31789),(8,t31790)])
theorem t13326_ok : checkTreeNode 11 72 7 [3,1,0,0,5,6,0,0,0,2] [] [] t13326 = true := by
  dsimp only [t13326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31785_ok,t31786_ok,t31787_ok,t31788_ok,t31789_ok,t31790_ok]
  decide +kernel
def t13325 : CertTree := (.branch false t31779 [(2,t31780),(5,t31781),(6,t31782),(7,t31783),(8,t31784)])
theorem t13325_ok : checkTreeNode 11 72 7 [3,1,0,6,5,0,0,0,0,2] [] [] t13325 = true := by
  dsimp only [t13325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31779_ok,t31780_ok,t31781_ok,t31782_ok,t31783_ok,t31784_ok]
  decide +kernel
end Pure11L72
