import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230204 : CertTree := (.conflictDup 3 6 7 10)
theorem t230204_ok : checkTreeNode 11 72 18 [8,1,13,11,5,7,3,17,4,2] [] [] t230204 = true := by
  decide +kernel
def t230203 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230203_ok : checkTreeNode 11 72 18 [8,1,13,11,5,7,3,0,4,2] [17] [] t230203 = true := by
  decide +kernel
def t229559 : CertTree := (.branch false t230203 [(7,t230204)])
theorem t229559_ok : checkTreeNode 11 72 17 [8,1,13,11,5,7,3,0,4,2] [] [] t229559 = true := by
  dsimp only [t229559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230203_ok,t230204_ok]
  decide +kernel
def t229558 : CertTree := (.conflictDup 2 4 7 9)
theorem t229558_ok : checkTreeNode 11 72 17 [7,1,11,9,5,10,3,16,4,2] [] [] t229558 = true := by
  decide +kernel
def t229557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229557_ok : checkTreeNode 11 72 17 [7,1,11,9,5,10,3,0,4,2] [16] [] t229557 = true := by
  decide +kernel
def t227889 : CertTree := (.advance 3 5 t229559)
theorem t227889_ok : checkTreeNode 11 72 16 [8,1,13,11,5,7,3,0,4,2] [] [] t227889 = true := by
  dsimp only [t227889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229559_ok]
  decide +kernel
def t227888 : CertTree := (.branch false t229557 [(7,t229558)])
theorem t227888_ok : checkTreeNode 11 72 16 [7,1,11,9,5,10,3,0,4,2] [] [] t227888 = true := by
  dsimp only [t227888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229557_ok,t229558_ok]
  decide +kernel
def t224684 : CertTree := (.advance 4 7 t227889)
theorem t224684_ok : checkTreeNode 11 72 15 [8,1,13,11,5,7,3,0,4,2] [] [] t224684 = true := by
  dsimp only [t224684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227889_ok]
  decide +kernel
def t224683 : CertTree := (.advance 4 6 t227888)
theorem t224683_ok : checkTreeNode 11 72 15 [7,1,11,9,5,10,3,0,4,2] [] [] t224683 = true := by
  dsimp only [t224683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227888_ok]
  decide +kernel
def t217467 : CertTree := (.conflictDup 4 6 7 10)
theorem t217467_ok : checkTreeNode 11 72 14 [6,1,4,0,8,10,9,3,13,2] [] [] t217467 = true := by
  decide +kernel
def t217466 : CertTree := (.conflictDup 1 4 4 6)
theorem t217466_ok : checkTreeNode 11 72 14 [6,1,4,13,8,10,9,3,0,2] [] [] t217466 = true := by
  decide +kernel
def t217465 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217465_ok : checkTreeNode 11 72 14 [6,1,4,0,8,10,9,3,0,2] [13] [] t217465 = true := by
  decide +kernel
def t217423 : CertTree := (.conflictDup 3 5 6 8)
theorem t217423_ok : checkTreeNode 11 72 14 [8,1,0,11,5,7,3,13,4,2] [] [] t217423 = true := by
  decide +kernel
def t217422 : CertTree := (.advance 1 3 t224684)
theorem t217422_ok : checkTreeNode 11 72 14 [8,1,13,11,5,7,3,0,4,2] [] [] t217422 = true := by
  dsimp only [t217422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224684_ok]
  decide +kernel
def t217421 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217421_ok : checkTreeNode 11 72 14 [8,1,0,11,5,7,3,0,4,2] [13] [] t217421 = true := by
  decide +kernel
def t217420 : CertTree := (.conflictDup 4 7 7 9)
theorem t217420_ok : checkTreeNode 11 72 14 [10,1,7,0,5,9,3,13,4,2] [] [] t217420 = true := by
  decide +kernel
def t217419 : CertTree := (.conflictDup 0 3 3 5)
theorem t217419_ok : checkTreeNode 11 72 14 [10,1,7,13,5,9,3,0,4,2] [] [] t217419 = true := by
  decide +kernel
def t217418 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217418_ok : checkTreeNode 11 72 14 [10,1,7,0,5,9,3,0,4,2] [13] [] t217418 = true := by
  decide +kernel
def t217417 : CertTree := (.conflictDup 4 7 7 9)
theorem t217417_ok : checkTreeNode 11 72 14 [7,1,10,0,5,9,3,13,4,2] [] [] t217417 = true := by
  decide +kernel
def t217416 : CertTree := (.conflictDup 0 3 3 5)
theorem t217416_ok : checkTreeNode 11 72 14 [7,1,10,13,5,9,3,0,4,2] [] [] t217416 = true := by
  decide +kernel
def t217415 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217415_ok : checkTreeNode 11 72 14 [7,1,10,0,5,9,3,0,4,2] [13] [] t217415 = true := by
  decide +kernel
def t217414 : CertTree := (.advance 3 5 t224683)
theorem t217414_ok : checkTreeNode 11 72 14 [7,1,11,9,5,10,3,0,4,2] [] [] t217414 = true := by
  dsimp only [t217414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224683_ok]
  decide +kernel
def t217413 : CertTree := (.conflictDup 1 4 7 9)
theorem t217413_ok : checkTreeNode 11 72 14 [8,1,11,5,0,7,3,13,4,2] [] [] t217413 = true := by
  decide +kernel
def t217412 : CertTree := (.conflictDup 0 3 4 6)
theorem t217412_ok : checkTreeNode 11 72 14 [8,1,11,5,13,7,3,0,4,2] [] [] t217412 = true := by
  decide +kernel
def t217411 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217411_ok : checkTreeNode 11 72 14 [8,1,11,5,0,7,3,0,4,2] [13] [] t217411 = true := by
  decide +kernel
def t217410 : CertTree := (.conflictDup 1 4 6 8)
theorem t217410_ok : checkTreeNode 11 72 14 [7,1,10,5,0,9,3,13,4,2] [] [] t217410 = true := by
  decide +kernel
def t217409 : CertTree := (.conflictDup 0 3 3 5)
theorem t217409_ok : checkTreeNode 11 72 14 [7,1,10,5,13,9,3,0,4,2] [] [] t217409 = true := by
  decide +kernel
def t217408 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217408_ok : checkTreeNode 11 72 14 [7,1,10,5,0,9,3,0,4,2] [13] [] t217408 = true := by
  decide +kernel
def t202783 : CertTree := (.branch false t217465 [(3,t217466),(8,t217467)])
theorem t202783_ok : checkTreeNode 11 72 13 [6,1,4,0,8,10,9,3,0,2] [] [] t202783 = true := by
  dsimp only [t202783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217465_ok,t217466_ok,t217467_ok]
  decide +kernel
def t202782 : CertTree := (.conflictDup 4 6 7 10)
theorem t202782_ok : checkTreeNode 11 72 13 [6,1,4,0,8,9,10,3,12,2] [] [] t202782 = true := by
  decide +kernel
def t202781 : CertTree := (.conflictDup 1 4 4 6)
theorem t202781_ok : checkTreeNode 11 72 13 [6,1,4,12,8,9,10,3,0,2] [] [] t202781 = true := by
  decide +kernel
def t202780 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202780_ok : checkTreeNode 11 72 13 [6,1,4,0,8,9,10,3,0,2] [12] [] t202780 = true := by
  decide +kernel
def t202740 : CertTree := (.branch false t217421 [(2,t217422),(7,t217423)])
theorem t202740_ok : checkTreeNode 11 72 13 [8,1,0,11,5,7,3,0,4,2] [] [] t202740 = true := by
  dsimp only [t202740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217421_ok,t217422_ok,t217423_ok]
  decide +kernel
def t202739 : CertTree := (.branch false t217418 [(3,t217419),(7,t217420)])
theorem t202739_ok : checkTreeNode 11 72 13 [10,1,7,0,5,9,3,0,4,2] [] [] t202739 = true := by
  dsimp only [t202739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217418_ok,t217419_ok,t217420_ok]
  decide +kernel
def t202738 : CertTree := (.conflictDup 4 6 7 9)
theorem t202738_ok : checkTreeNode 11 72 13 [9,1,7,0,5,11,3,12,4,2] [] [] t202738 = true := by
  decide +kernel
def t202737 : CertTree := (.conflictDup 2 4 4 7)
theorem t202737_ok : checkTreeNode 11 72 13 [9,1,7,12,5,11,3,0,4,2] [] [] t202737 = true := by
  decide +kernel
def t202736 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202736_ok : checkTreeNode 11 72 13 [9,1,7,0,5,11,3,0,4,2] [12] [] t202736 = true := by
  decide +kernel
def t202735 : CertTree := (.branch false t217415 [(3,t217416),(7,t217417)])
theorem t202735_ok : checkTreeNode 11 72 13 [7,1,10,0,5,9,3,0,4,2] [] [] t202735 = true := by
  dsimp only [t202735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217415_ok,t217416_ok,t217417_ok]
  decide +kernel
def t202734 : CertTree := (.advance 5 7 t217414)
theorem t202734_ok : checkTreeNode 11 72 13 [7,1,11,9,5,10,3,0,4,2] [] [] t202734 = true := by
  dsimp only [t202734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217414_ok]
  decide +kernel
def t202733 : CertTree := (.conflictDup 0 3 7 10)
theorem t202733_ok : checkTreeNode 11 72 13 [7,1,10,9,5,0,3,12,4,2] [] [] t202733 = true := by
  decide +kernel
def t202732 : CertTree := (.conflictDup 1 4 4 7)
theorem t202732_ok : checkTreeNode 11 72 13 [7,1,10,9,5,12,3,0,4,2] [] [] t202732 = true := by
  decide +kernel
def t202731 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202731_ok : checkTreeNode 11 72 13 [7,1,10,9,5,0,3,0,4,2] [12] [] t202731 = true := by
  decide +kernel
def t202730 : CertTree := (.conflictDup 4 6 7 9)
theorem t202730_ok : checkTreeNode 11 72 13 [7,1,9,0,5,11,3,12,4,2] [] [] t202730 = true := by
  decide +kernel
def t202729 : CertTree := (.conflictDup 0 3 3 5)
theorem t202729_ok : checkTreeNode 11 72 13 [7,1,9,12,5,11,3,0,4,2] [] [] t202729 = true := by
  decide +kernel
def t202728 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202728_ok : checkTreeNode 11 72 13 [7,1,9,0,5,11,3,0,4,2] [12] [] t202728 = true := by
  decide +kernel
def t202727 : CertTree := (.conflictDup 3 5 7 9)
theorem t202727_ok : checkTreeNode 11 72 13 [7,1,9,11,5,0,3,12,4,2] [] [] t202727 = true := by
  decide +kernel
def t202726 : CertTree := (.conflictDup 2 4 4 7)
theorem t202726_ok : checkTreeNode 11 72 13 [7,1,9,11,5,12,3,0,4,2] [] [] t202726 = true := by
  decide +kernel
def t202725 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202725_ok : checkTreeNode 11 72 13 [7,1,9,11,5,0,3,0,4,2] [12] [] t202725 = true := by
  decide +kernel
def t202724 : CertTree := (.conflictDup 4 6 7 10)
theorem t202724_ok : checkTreeNode 11 72 13 [8,1,0,5,11,7,3,12,4,2] [] [] t202724 = true := by
  decide +kernel
def t202723 : CertTree := (.conflictDup 0 3 4 7)
theorem t202723_ok : checkTreeNode 11 72 13 [8,1,12,5,11,7,3,0,4,2] [] [] t202723 = true := by
  decide +kernel
def t202722 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202722_ok : checkTreeNode 11 72 13 [8,1,0,5,11,7,3,0,4,2] [12] [] t202722 = true := by
  decide +kernel
def t202721 : CertTree := (.branch false t217411 [(4,t217412),(7,t217413)])
theorem t202721_ok : checkTreeNode 11 72 13 [8,1,11,5,0,7,3,0,4,2] [] [] t202721 = true := by
  dsimp only [t202721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217411_ok,t217412_ok,t217413_ok]
  decide +kernel
def t202720 : CertTree := (.branch false t217408 [(4,t217409),(7,t217410)])
theorem t202720_ok : checkTreeNode 11 72 13 [7,1,10,5,0,9,3,0,4,2] [] [] t202720 = true := by
  dsimp only [t202720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217408_ok,t217409_ok,t217410_ok]
  decide +kernel
def t202719 : CertTree := (.conflictDup 0 3 7 10)
theorem t202719_ok : checkTreeNode 11 72 13 [7,1,10,5,9,0,3,12,4,2] [] [] t202719 = true := by
  decide +kernel
def t202718 : CertTree := (.conflictDup 2 4 5 7)
theorem t202718_ok : checkTreeNode 11 72 13 [7,1,10,5,9,12,3,0,4,2] [] [] t202718 = true := by
  decide +kernel
def t202717 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202717_ok : checkTreeNode 11 72 13 [7,1,10,5,9,0,3,0,4,2] [12] [] t202717 = true := by
  decide +kernel
def t202716 : CertTree := (.conflictDup 3 5 7 9)
theorem t202716_ok : checkTreeNode 11 72 13 [7,1,9,5,11,0,3,12,4,2] [] [] t202716 = true := by
  decide +kernel
def t202715 : CertTree := (.conflictDup 1 4 5 7)
theorem t202715_ok : checkTreeNode 11 72 13 [7,1,9,5,11,12,3,0,4,2] [] [] t202715 = true := by
  decide +kernel
def t202714 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202714_ok : checkTreeNode 11 72 13 [7,1,9,5,11,0,3,0,4,2] [12] [] t202714 = true := by
  decide +kernel
def t176546 : CertTree := (.conflictDup 6 8 8 10)
theorem t176546_ok : checkTreeNode 11 72 12 [7,1,4,0,6,9,10,3,11,2] [] [] t176546 = true := by
  decide +kernel
def t176545 : CertTree := (.conflictDup 1 5 5 8)
theorem t176545_ok : checkTreeNode 11 72 12 [7,1,4,11,6,9,10,3,0,2] [] [] t176545 = true := by
  decide +kernel
def t176544 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t176544_ok : checkTreeNode 11 72 12 [7,1,4,0,6,9,10,3,0,2] [11] [] t176544 = true := by
  decide +kernel
def t176543 : CertTree := (.advance 6 8 t202783)
theorem t176543_ok : checkTreeNode 11 72 12 [6,1,4,0,8,10,9,3,0,2] [] [] t176543 = true := by
  dsimp only [t176543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202783_ok]
  decide +kernel
def t176542 : CertTree := (.branch false t202780 [(3,t202781),(8,t202782)])
theorem t176542_ok : checkTreeNode 11 72 12 [6,1,4,0,8,9,10,3,0,2] [] [] t176542 = true := by
  dsimp only [t176542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202780_ok,t202781_ok,t202782_ok]
  decide +kernel
def t176458 : CertTree := (.conflictDup 4 7 7 9)
theorem t176458_ok : checkTreeNode 11 72 12 [8,1,0,0,5,7,3,11,4,2] [] [] t176458 = true := by
  decide +kernel
def t176457 : CertTree := (.advance 4 6 t202740)
theorem t176457_ok : checkTreeNode 11 72 12 [8,1,0,11,5,7,3,0,4,2] [] [] t176457 = true := by
  dsimp only [t176457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202740_ok]
  decide +kernel
def t176456 : CertTree := (.conflictDup 1 3 4 6)
theorem t176456_ok : checkTreeNode 11 72 12 [8,1,11,0,5,7,3,0,4,2] [] [] t176456 = true := by
  decide +kernel
def t176455 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176455_ok : checkTreeNode 11 72 12 [8,1,0,0,5,7,3,0,4,2] [11] [] t176455 = true := by
  decide +kernel
def t176454 : CertTree := (.conflictDup 4 6 7 10)
theorem t176454_ok : checkTreeNode 11 72 12 [8,1,0,7,5,11,3,10,4,2] [] [] t176454 = true := by
  decide +kernel
def t176453 : CertTree := (.conflictDup 1 4 6 10)
theorem t176453_ok : checkTreeNode 11 72 12 [8,1,11,7,5,0,3,10,4,2] [] [] t176453 = true := by
  decide +kernel
def t176452 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176452_ok : checkTreeNode 11 72 12 [8,1,0,7,5,0,3,10,4,2] [11] [] t176452 = true := by
  decide +kernel
def t176451 : CertTree := (.conflictDup 4 6 7 9)
theorem t176451_ok : checkTreeNode 11 72 12 [8,1,0,7,5,10,3,11,4,2] [] [] t176451 = true := by
  decide +kernel
def t176450 : CertTree := (.conflictDup 2 4 4 7)
theorem t176450_ok : checkTreeNode 11 72 12 [8,1,11,7,5,10,3,0,4,2] [] [] t176450 = true := by
  decide +kernel
def t176449 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176449_ok : checkTreeNode 11 72 12 [8,1,0,7,5,10,3,0,4,2] [11] [] t176449 = true := by
  decide +kernel
def t176448 : CertTree := (.advance 5 7 t202739)
theorem t176448_ok : checkTreeNode 11 72 12 [10,1,7,0,5,9,3,0,4,2] [] [] t176448 = true := by
  dsimp only [t176448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202739_ok]
  decide +kernel
def t176447 : CertTree := (.conflictDup 0 3 7 10)
theorem t176447_ok : checkTreeNode 11 72 12 [9,1,7,0,5,0,3,11,4,2] [] [] t176447 = true := by
  decide +kernel
def t176446 : CertTree := (.branch false t202736 [(3,t202737),(7,t202738)])
theorem t176446_ok : checkTreeNode 11 72 12 [9,1,7,0,5,11,3,0,4,2] [] [] t176446 = true := by
  dsimp only [t176446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202736_ok,t202737_ok,t202738_ok]
  decide +kernel
def t176445 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t176445_ok : checkTreeNode 11 72 12 [9,1,7,11,5,0,3,0,4,2] [] [] t176445 = true := by
  decide +kernel
def t176444 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176444_ok : checkTreeNode 11 72 12 [9,1,7,0,5,0,3,0,4,2] [11] [] t176444 = true := by
  decide +kernel
def t176443 : CertTree := (.conflictDup 4 7 7 10)
theorem t176443_ok : checkTreeNode 11 72 12 [7,1,0,10,5,9,3,11,4,2] [] [] t176443 = true := by
  decide +kernel
def t176442 : CertTree := (.conflictDup 1 3 5 7)
theorem t176442_ok : checkTreeNode 11 72 12 [7,1,11,10,5,9,3,0,4,2] [] [] t176442 = true := by
  decide +kernel
def t176441 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176441_ok : checkTreeNode 11 72 12 [7,1,0,10,5,9,3,0,4,2] [11] [] t176441 = true := by
  decide +kernel
def t176440 : CertTree := (.advance 5 7 t202735)
theorem t176440_ok : checkTreeNode 11 72 12 [7,1,10,0,5,9,3,0,4,2] [] [] t176440 = true := by
  dsimp only [t176440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202735_ok]
  decide +kernel
def t176439 : CertTree := (.conflictDup 4 6 7 9)
theorem t176439_ok : checkTreeNode 11 72 12 [7,1,0,9,5,10,3,11,4,2] [] [] t176439 = true := by
  decide +kernel
def t176438 : CertTree := (.advance 1 3 t202734)
theorem t176438_ok : checkTreeNode 11 72 12 [7,1,11,9,5,10,3,0,4,2] [] [] t176438 = true := by
  dsimp only [t176438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202734_ok]
  decide +kernel
def t176437 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176437_ok : checkTreeNode 11 72 12 [7,1,0,9,5,10,3,0,4,2] [11] [] t176437 = true := by
  decide +kernel
def t176436 : CertTree := (.branch false t202731 [(5,t202732),(7,t202733)])
theorem t176436_ok : checkTreeNode 11 72 12 [7,1,10,9,5,0,3,0,4,2] [] [] t176436 = true := by
  dsimp only [t176436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202731_ok,t202732_ok,t202733_ok]
  decide +kernel
def t176435 : CertTree := (.conflictDup 0 3 7 10)
theorem t176435_ok : checkTreeNode 11 72 12 [7,1,9,0,5,0,3,11,4,2] [] [] t176435 = true := by
  decide +kernel
def t176434 : CertTree := (.branch false t202728 [(3,t202729),(7,t202730)])
theorem t176434_ok : checkTreeNode 11 72 12 [7,1,9,0,5,11,3,0,4,2] [] [] t176434 = true := by
  dsimp only [t176434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202728_ok,t202729_ok,t202730_ok]
  decide +kernel
def t176433 : CertTree := (.branch false t202725 [(5,t202726),(7,t202727)])
theorem t176433_ok : checkTreeNode 11 72 12 [7,1,9,11,5,0,3,0,4,2] [] [] t176433 = true := by
  dsimp only [t176433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202725_ok,t202726_ok,t202727_ok]
  decide +kernel
def t176432 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176432_ok : checkTreeNode 11 72 12 [7,1,9,0,5,0,3,0,4,2] [11] [] t176432 = true := by
  decide +kernel
def t176431 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t176431_ok : checkTreeNode 11 72 12 [8,1,0,5,0,7,3,11,4,2] [] [] t176431 = true := by
  decide +kernel
def t176430 : CertTree := (.branch false t202722 [(2,t202723),(7,t202724)])
theorem t176430_ok : checkTreeNode 11 72 12 [8,1,0,5,11,7,3,0,4,2] [] [] t176430 = true := by
  dsimp only [t176430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202722_ok,t202723_ok,t202724_ok]
  decide +kernel
def t176429 : CertTree := (.advance 1 3 t202721)
theorem t176429_ok : checkTreeNode 11 72 12 [8,1,11,5,0,7,3,0,4,2] [] [] t176429 = true := by
  dsimp only [t176429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202721_ok]
  decide +kernel
def t176428 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t176428_ok : checkTreeNode 11 72 12 [8,1,0,5,0,7,3,0,4,2] [11] [] t176428 = true := by
  decide +kernel
def t176427 : CertTree := (.conflictDup 5 7 7 9)
theorem t176427_ok : checkTreeNode 11 72 12 [8,1,0,5,7,11,3,10,4,2] [] [] t176427 = true := by
  decide +kernel
def t176426 : CertTree := (.conflictDup 2 4 7 10)
theorem t176426_ok : checkTreeNode 11 72 12 [8,1,11,5,7,0,3,10,4,2] [] [] t176426 = true := by
  decide +kernel
def t176425 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176425_ok : checkTreeNode 11 72 12 [8,1,0,5,7,0,3,10,4,2] [11] [] t176425 = true := by
  decide +kernel
def t176424 : CertTree := (.conflictDup 4 6 7 10)
theorem t176424_ok : checkTreeNode 11 72 12 [8,1,0,5,7,10,3,11,4,2] [] [] t176424 = true := by
  decide +kernel
def t176423 : CertTree := (.conflictDup 0 3 4 7)
theorem t176423_ok : checkTreeNode 11 72 12 [8,1,11,5,7,10,3,0,4,2] [] [] t176423 = true := by
  decide +kernel
def t176422 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176422_ok : checkTreeNode 11 72 12 [8,1,0,5,7,10,3,0,4,2] [11] [] t176422 = true := by
  decide +kernel
def t176421 : CertTree := (.conflictDup 3 5 7 9)
theorem t176421_ok : checkTreeNode 11 72 12 [7,1,0,5,10,9,3,11,4,2] [] [] t176421 = true := by
  decide +kernel
def t176420 : CertTree := (.conflictDup 1 3 5 7)
theorem t176420_ok : checkTreeNode 11 72 12 [7,1,11,5,10,9,3,0,4,2] [] [] t176420 = true := by
  decide +kernel
def t176419 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176419_ok : checkTreeNode 11 72 12 [7,1,0,5,10,9,3,0,4,2] [11] [] t176419 = true := by
  decide +kernel
def t176418 : CertTree := (.advance 5 7 t202720)
theorem t176418_ok : checkTreeNode 11 72 12 [7,1,10,5,0,9,3,0,4,2] [] [] t176418 = true := by
  dsimp only [t176418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202720_ok]
  decide +kernel
def t176417 : CertTree := (.conflictDup 3 5 6 8)
theorem t176417_ok : checkTreeNode 11 72 12 [7,1,0,5,9,10,3,11,4,2] [] [] t176417 = true := by
  decide +kernel
def t176416 : CertTree := (.conflictDup 0 3 4 6)
theorem t176416_ok : checkTreeNode 11 72 12 [7,1,11,5,9,10,3,0,4,2] [] [] t176416 = true := by
  decide +kernel
def t176415 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176415_ok : checkTreeNode 11 72 12 [7,1,0,5,9,10,3,0,4,2] [11] [] t176415 = true := by
  decide +kernel
def t176414 : CertTree := (.branch false t202717 [(5,t202718),(7,t202719)])
theorem t176414_ok : checkTreeNode 11 72 12 [7,1,10,5,9,0,3,0,4,2] [] [] t176414 = true := by
  dsimp only [t176414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202717_ok,t202718_ok,t202719_ok]
  decide +kernel
def t176413 : CertTree := (.conflictDup 0 3 7 10)
theorem t176413_ok : checkTreeNode 11 72 12 [7,1,9,5,0,0,3,11,4,2] [] [] t176413 = true := by
  decide +kernel
def t176412 : CertTree := (.conflictDup 2 4 5 7)
theorem t176412_ok : checkTreeNode 11 72 12 [7,1,9,5,0,11,3,0,4,2] [] [] t176412 = true := by
  decide +kernel
def t176411 : CertTree := (.branch false t202714 [(5,t202715),(7,t202716)])
theorem t176411_ok : checkTreeNode 11 72 12 [7,1,9,5,11,0,3,0,4,2] [] [] t176411 = true := by
  dsimp only [t176411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202714_ok,t202715_ok,t202716_ok]
  decide +kernel
def t176410 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176410_ok : checkTreeNode 11 72 12 [7,1,9,5,0,0,3,0,4,2] [11] [] t176410 = true := by
  decide +kernel
def t142116 : CertTree := (.conflictDup 0 3 8 10)
theorem t142116_ok : checkTreeNode 11 72 11 [7,1,4,0,6,9,0,3,10,2] [] [] t142116 = true := by
  decide +kernel
def t142115 : CertTree := (.branch false t176544 [(3,t176545),(8,t176546)])
theorem t142115_ok : checkTreeNode 11 72 11 [7,1,4,0,6,9,10,3,0,2] [] [] t142115 = true := by
  dsimp only [t142115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176544_ok,t176545_ok,t176546_ok]
  decide +kernel
def t142114 : CertTree := (.conflictDup 1 4 4 6)
theorem t142114_ok : checkTreeNode 11 72 11 [7,1,4,10,6,9,0,3,0,2] [] [] t142114 = true := by
  decide +kernel
def t142113 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142113_ok : checkTreeNode 11 72 11 [7,1,4,0,6,9,0,3,0,2] [10] [] t142113 = true := by
  decide +kernel
def t142112 : CertTree := (.conflictDup 6 8 8 10)
theorem t142112_ok : checkTreeNode 11 72 11 [6,1,4,0,8,0,9,3,10,2] [] [] t142112 = true := by
  decide +kernel
def t142111 : CertTree := (.advance 0 3 t176543)
theorem t142111_ok : checkTreeNode 11 72 11 [6,1,4,0,8,10,9,3,0,2] [] [] t142111 = true := by
  dsimp only [t142111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176543_ok]
  decide +kernel
def t142110 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t142110_ok : checkTreeNode 11 72 11 [6,1,4,10,8,0,9,3,0,2] [] [] t142110 = true := by
  decide +kernel
def t142109 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t142109_ok : checkTreeNode 11 72 11 [6,1,4,0,8,0,9,3,0,2] [10] [] t142109 = true := by
  decide +kernel
def t142108 : CertTree := (.dual 4 [(1,p 0x41ce2c420c2104),(2,p 0x39ce)] [])
theorem t142108_ok : checkTreeNode 11 72 11 [6,1,4,0,8,9,0,3,10,2] [] [] t142108 = true := by
  decide +kernel
def t142107 : CertTree := (.advance 0 3 t176542)
theorem t142107_ok : checkTreeNode 11 72 11 [6,1,4,0,8,9,10,3,0,2] [] [] t142107 = true := by
  dsimp only [t142107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176542_ok]
  decide +kernel
def t142106 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t142106_ok : checkTreeNode 11 72 11 [6,1,4,10,8,9,0,3,0,2] [] [] t142106 = true := by
  decide +kernel
def t142105 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t142105_ok : checkTreeNode 11 72 11 [6,1,4,0,8,9,0,3,0,2] [10] [] t142105 = true := by
  decide +kernel
def t142000 : CertTree := (.branch false t176455 [(2,t176456),(3,t176457),(7,t176458)])
theorem t142000_ok : checkTreeNode 11 72 11 [8,1,0,0,5,7,3,0,4,2] [] [] t142000 = true := by
  dsimp only [t142000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176455_ok,t176456_ok,t176457_ok,t176458_ok]
  decide +kernel
def t141999 : CertTree := (.branch false t176452 [(2,t176453),(5,t176454)])
theorem t141999_ok : checkTreeNode 11 72 11 [8,1,0,7,5,0,3,10,4,2] [] [] t141999 = true := by
  dsimp only [t141999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176452_ok,t176453_ok,t176454_ok]
  decide +kernel
def t141998 : CertTree := (.branch false t176449 [(2,t176450),(7,t176451)])
theorem t141998_ok : checkTreeNode 11 72 11 [8,1,0,7,5,10,3,0,4,2] [] [] t141998 = true := by
  dsimp only [t141998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176449_ok,t176450_ok,t176451_ok]
  decide +kernel
def t141997 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t141997_ok : checkTreeNode 11 72 11 [8,1,10,7,5,0,3,0,4,2] [] [] t141997 = true := by
  decide +kernel
def t141996 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141996_ok : checkTreeNode 11 72 11 [8,1,0,7,5,0,3,0,4,2] [10] [] t141996 = true := by
  decide +kernel
def t141995 : CertTree := (.conflictDup 4 6 7 9)
theorem t141995_ok : checkTreeNode 11 72 11 [0,1,7,0,5,9,3,10,4,2] [] [] t141995 = true := by
  decide +kernel
def t141994 : CertTree := (.conflictDup 2 4 4 7)
theorem t141994_ok : checkTreeNode 11 72 11 [0,1,7,10,5,9,3,0,4,2] [] [] t141994 = true := by
  decide +kernel
def t141993 : CertTree := (.advance 0 2 t176448)
theorem t141993_ok : checkTreeNode 11 72 11 [10,1,7,0,5,9,3,0,4,2] [] [] t141993 = true := by
  dsimp only [t141993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176448_ok]
  decide +kernel
def t141992 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t141992_ok : checkTreeNode 11 72 11 [0,1,7,0,5,9,3,0,4,2] [10] [] t141992 = true := by
  decide +kernel
def t141991 : CertTree := (.branch false t176444 [(3,t176445),(5,t176446),(7,t176447)])
theorem t141991_ok : checkTreeNode 11 72 11 [9,1,7,0,5,0,3,0,4,2] [] [] t141991 = true := by
  dsimp only [t141991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176444_ok,t176445_ok,t176446_ok,t176447_ok]
  decide +kernel
def t141990 : CertTree := (.conflictDup 4 6 7 9)
theorem t141990_ok : checkTreeNode 11 72 11 [7,1,0,0,5,9,3,10,4,2] [] [] t141990 = true := by
  decide +kernel
def t141989 : CertTree := (.branch false t176441 [(2,t176442),(7,t176443)])
theorem t141989_ok : checkTreeNode 11 72 11 [7,1,0,10,5,9,3,0,4,2] [] [] t141989 = true := by
  dsimp only [t141989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176441_ok,t176442_ok,t176443_ok]
  decide +kernel
def t141988 : CertTree := (.advance 1 3 t176440)
theorem t141988_ok : checkTreeNode 11 72 11 [7,1,10,0,5,9,3,0,4,2] [] [] t141988 = true := by
  dsimp only [t141988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176440_ok]
  decide +kernel
def t141987 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141987_ok : checkTreeNode 11 72 11 [7,1,0,0,5,9,3,0,4,2] [10] [] t141987 = true := by
  decide +kernel
def t141986 : CertTree := (.conflictDup 3 5 7 9)
theorem t141986_ok : checkTreeNode 11 72 11 [7,1,0,9,5,0,3,10,4,2] [] [] t141986 = true := by
  decide +kernel
def t141985 : CertTree := (.branch false t176437 [(2,t176438),(7,t176439)])
theorem t141985_ok : checkTreeNode 11 72 11 [7,1,0,9,5,10,3,0,4,2] [] [] t141985 = true := by
  dsimp only [t141985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176437_ok,t176438_ok,t176439_ok]
  decide +kernel
def t141984 : CertTree := (.advance 1 3 t176436)
theorem t141984_ok : checkTreeNode 11 72 11 [7,1,10,9,5,0,3,0,4,2] [] [] t141984 = true := by
  dsimp only [t141984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176436_ok]
  decide +kernel
def t141983 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141983_ok : checkTreeNode 11 72 11 [7,1,0,9,5,0,3,0,4,2] [10] [] t141983 = true := by
  decide +kernel
def t141982 : CertTree := (.branch false t176432 [(3,t176433),(5,t176434),(7,t176435)])
theorem t141982_ok : checkTreeNode 11 72 11 [7,1,9,0,5,0,3,0,4,2] [] [] t141982 = true := by
  dsimp only [t141982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176432_ok,t176433_ok,t176434_ok,t176435_ok]
  decide +kernel
def t141981 : CertTree := (.branch false t176428 [(2,t176429),(4,t176430),(7,t176431)])
theorem t141981_ok : checkTreeNode 11 72 11 [8,1,0,5,0,7,3,0,4,2] [] [] t141981 = true := by
  dsimp only [t141981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176428_ok,t176429_ok,t176430_ok,t176431_ok]
  decide +kernel
def t141980 : CertTree := (.branch false t176425 [(2,t176426),(5,t176427)])
theorem t141980_ok : checkTreeNode 11 72 11 [8,1,0,5,7,0,3,10,4,2] [] [] t141980 = true := by
  dsimp only [t141980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176425_ok,t176426_ok,t176427_ok]
  decide +kernel
def t141979 : CertTree := (.branch false t176422 [(2,t176423),(7,t176424)])
theorem t141979_ok : checkTreeNode 11 72 11 [8,1,0,5,7,10,3,0,4,2] [] [] t141979 = true := by
  dsimp only [t141979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176422_ok,t176423_ok,t176424_ok]
  decide +kernel
def t141978 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t141978_ok : checkTreeNode 11 72 11 [8,1,10,5,7,0,3,0,4,2] [] [] t141978 = true := by
  decide +kernel
def t141977 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141977_ok : checkTreeNode 11 72 11 [8,1,0,5,7,0,3,0,4,2] [10] [] t141977 = true := by
  decide +kernel
def t141976 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t141976_ok : checkTreeNode 11 72 11 [7,1,0,5,0,9,3,10,4,2] [] [] t141976 = true := by
  decide +kernel
def t141975 : CertTree := (.branch false t176419 [(2,t176420),(7,t176421)])
theorem t141975_ok : checkTreeNode 11 72 11 [7,1,0,5,10,9,3,0,4,2] [] [] t141975 = true := by
  dsimp only [t141975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176419_ok,t176420_ok,t176421_ok]
  decide +kernel
def t141974 : CertTree := (.advance 1 3 t176418)
theorem t141974_ok : checkTreeNode 11 72 11 [7,1,10,5,0,9,3,0,4,2] [] [] t141974 = true := by
  dsimp only [t141974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176418_ok]
  decide +kernel
def t141973 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t141973_ok : checkTreeNode 11 72 11 [7,1,0,5,0,9,3,0,4,2] [10] [] t141973 = true := by
  decide +kernel
def t141972 : CertTree := (.conflictDup 3 5 7 9)
theorem t141972_ok : checkTreeNode 11 72 11 [7,1,0,5,9,0,3,10,4,2] [] [] t141972 = true := by
  decide +kernel
def t141971 : CertTree := (.branch false t176415 [(2,t176416),(7,t176417)])
theorem t141971_ok : checkTreeNode 11 72 11 [7,1,0,5,9,10,3,0,4,2] [] [] t141971 = true := by
  dsimp only [t141971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176415_ok,t176416_ok,t176417_ok]
  decide +kernel
def t141970 : CertTree := (.advance 1 3 t176414)
theorem t141970_ok : checkTreeNode 11 72 11 [7,1,10,5,9,0,3,0,4,2] [] [] t141970 = true := by
  dsimp only [t141970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176414_ok]
  decide +kernel
def t141969 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141969_ok : checkTreeNode 11 72 11 [7,1,0,5,9,0,3,0,4,2] [10] [] t141969 = true := by
  decide +kernel
def t141968 : CertTree := (.branch false t176410 [(4,t176411),(5,t176412),(7,t176413)])
theorem t141968_ok : checkTreeNode 11 72 11 [7,1,9,5,0,0,3,0,4,2] [] [] t141968 = true := by
  dsimp only [t141968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176410_ok,t176411_ok,t176412_ok,t176413_ok]
  decide +kernel
def t102654 : CertTree := (.conflictDup 0 3 7 9)
theorem t102654_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,0,3,9,2] [] [] t102654 = true := by
  decide +kernel
def t102653 : CertTree := (.conflictDup 0 3 6 8)
theorem t102653_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,9,3,0,2] [] [] t102653 = true := by
  decide +kernel
def t102652 : CertTree := (.branch false t142113 [(3,t142114),(6,t142115),(8,t142116)])
theorem t102652_ok : checkTreeNode 11 72 10 [7,1,4,0,6,9,0,3,0,2] [] [] t102652 = true := by
  dsimp only [t102652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142113_ok,t142114_ok,t142115_ok,t142116_ok]
  decide +kernel
def t102651 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t102651_ok : checkTreeNode 11 72 10 [7,1,4,9,6,0,0,3,0,2] [] [] t102651 = true := by
  decide +kernel
def t102650 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102650_ok : checkTreeNode 11 72 10 [7,1,4,0,6,0,0,3,0,2] [9] [] t102650 = true := by
  decide +kernel
def t102649 : CertTree := (.conflictDup 0 3 8 10)
theorem t102649_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,0,3,9,2] [] [] t102649 = true := by
  decide +kernel
def t102648 : CertTree := (.branch false t142109 [(3,t142110),(5,t142111),(8,t142112)])
theorem t102648_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,9,3,0,2] [] [] t102648 = true := by
  dsimp only [t102648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142109_ok,t142110_ok,t142111_ok,t142112_ok]
  decide +kernel
def t102647 : CertTree := (.branch false t142105 [(3,t142106),(6,t142107),(8,t142108)])
theorem t102647_ok : checkTreeNode 11 72 10 [6,1,4,0,8,9,0,3,0,2] [] [] t102647 = true := by
  dsimp only [t102647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142105_ok,t142106_ok,t142107_ok,t142108_ok]
  decide +kernel
def t102646 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t102646_ok : checkTreeNode 11 72 10 [6,1,4,9,8,0,0,3,0,2] [] [] t102646 = true := by
  decide +kernel
def t102645 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t102645_ok : checkTreeNode 11 72 10 [6,1,4,0,8,0,0,3,0,2] [9] [] t102645 = true := by
  decide +kernel
def t102530 : CertTree := (.advance 5 7 t142000)
theorem t102530_ok : checkTreeNode 11 72 10 [8,1,0,0,5,7,3,0,4,2] [] [] t102530 = true := by
  dsimp only [t102530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142000_ok]
  decide +kernel
def t102529 : CertTree := (.branch false t141996 [(2,t141997),(5,t141998),(7,t141999)])
theorem t102529_ok : checkTreeNode 11 72 10 [8,1,0,7,5,0,3,0,4,2] [] [] t102529 = true := by
  dsimp only [t102529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141996_ok,t141997_ok,t141998_ok,t141999_ok]
  decide +kernel
def t102528 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t102528_ok : checkTreeNode 11 72 10 [0,1,7,0,5,0,3,9,4,2] [] [] t102528 = true := by
  decide +kernel
def t102527 : CertTree := (.branch false t141992 [(0,t141993),(3,t141994),(7,t141995)])
theorem t102527_ok : checkTreeNode 11 72 10 [0,1,7,0,5,9,3,0,4,2] [] [] t102527 = true := by
  dsimp only [t102527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141992_ok,t141993_ok,t141994_ok,t141995_ok]
  decide +kernel
def t102526 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e6209),(666,p 0xa9483911cc50e6209),(4667,p 0x3)] [])
theorem t102526_ok : checkTreeNode 11 72 10 [0,1,7,9,5,0,3,0,4,2] [] [] t102526 = true := by
  decide +kernel
def t102525 : CertTree := (.advance 0 2 t141991)
theorem t102525_ok : checkTreeNode 11 72 10 [9,1,7,0,5,0,3,0,4,2] [] [] t102525 = true := by
  dsimp only [t102525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141991_ok]
  decide +kernel
def t102524 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t102524_ok : checkTreeNode 11 72 10 [0,1,7,0,5,0,3,0,4,2] [9] [] t102524 = true := by
  decide +kernel
def t102523 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t102523_ok : checkTreeNode 11 72 10 [7,1,0,0,5,0,3,9,4,2] [] [] t102523 = true := by
  decide +kernel
def t102522 : CertTree := (.branch false t141987 [(2,t141988),(3,t141989),(7,t141990)])
theorem t102522_ok : checkTreeNode 11 72 10 [7,1,0,0,5,9,3,0,4,2] [] [] t102522 = true := by
  dsimp only [t102522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141987_ok,t141988_ok,t141989_ok,t141990_ok]
  decide +kernel
def t102521 : CertTree := (.branch false t141983 [(2,t141984),(5,t141985),(7,t141986)])
theorem t102521_ok : checkTreeNode 11 72 10 [7,1,0,9,5,0,3,0,4,2] [] [] t102521 = true := by
  dsimp only [t102521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141983_ok,t141984_ok,t141985_ok,t141986_ok]
  decide +kernel
def t102520 : CertTree := (.advance 1 3 t141982)
theorem t102520_ok : checkTreeNode 11 72 10 [7,1,9,0,5,0,3,0,4,2] [] [] t102520 = true := by
  dsimp only [t102520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141982_ok]
  decide +kernel
def t102519 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102519_ok : checkTreeNode 11 72 10 [7,1,0,0,5,0,3,0,4,2] [9] [] t102519 = true := by
  decide +kernel
def t102518 : CertTree := (.advance 5 7 t141981)
theorem t102518_ok : checkTreeNode 11 72 10 [8,1,0,5,0,7,3,0,4,2] [] [] t102518 = true := by
  dsimp only [t102518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141981_ok]
  decide +kernel
def t102517 : CertTree := (.branch false t141977 [(2,t141978),(5,t141979),(7,t141980)])
theorem t102517_ok : checkTreeNode 11 72 10 [8,1,0,5,7,0,3,0,4,2] [] [] t102517 = true := by
  dsimp only [t102517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141977_ok,t141978_ok,t141979_ok,t141980_ok]
  decide +kernel
def t102516 : CertTree := (.dual 2 [(1,p 0x3cb14a40e18c4)] [])
theorem t102516_ok : checkTreeNode 11 72 10 [7,1,0,5,0,0,3,9,4,2] [] [] t102516 = true := by
  decide +kernel
def t102515 : CertTree := (.branch false t141973 [(2,t141974),(4,t141975),(7,t141976)])
theorem t102515_ok : checkTreeNode 11 72 10 [7,1,0,5,0,9,3,0,4,2] [] [] t102515 = true := by
  dsimp only [t102515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141973_ok,t141974_ok,t141975_ok,t141976_ok]
  decide +kernel
def t102514 : CertTree := (.branch false t141969 [(2,t141970),(5,t141971),(7,t141972)])
theorem t102514_ok : checkTreeNode 11 72 10 [7,1,0,5,9,0,3,0,4,2] [] [] t102514 = true := by
  dsimp only [t102514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141969_ok,t141970_ok,t141971_ok,t141972_ok]
  decide +kernel
def t102513 : CertTree := (.advance 1 3 t141968)
theorem t102513_ok : checkTreeNode 11 72 10 [7,1,9,5,0,0,3,0,4,2] [] [] t102513 = true := by
  dsimp only [t102513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141968_ok]
  decide +kernel
def t102512 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102512_ok : checkTreeNode 11 72 10 [7,1,0,5,0,0,3,0,4,2] [9] [] t102512 = true := by
  decide +kernel
def t63488 : CertTree := (.conflictDup 4 6 7 10)
theorem t63488_ok : checkTreeNode 11 72 9 [0,1,4,0,6,7,0,3,8,2] [] [] t63488 = true := by
  decide +kernel
def t63487 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f18830a410b),(2,p 0x15292814938d1483084109),(2,p 0x1529280a4207),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t63487_ok : checkTreeNode 11 72 9 [0,1,4,0,6,7,8,3,0,2] [] [] t63487 = true := by
  decide +kernel
def t63486 : CertTree := (.conflictDup 1 4 4 6)
theorem t63486_ok : checkTreeNode 11 72 9 [0,1,4,8,6,7,0,3,0,2] [] [] t63486 = true := by
  decide +kernel
def t63485 : CertTree := (.conflictDup 0 3 4 6)
theorem t63485_ok : checkTreeNode 11 72 9 [8,1,4,0,6,7,0,3,0,2] [] [] t63485 = true := by
  decide +kernel
def t63484 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f18830a410b),(2,p 0xa94941520e60e728d1483084109),(2,p 0xa94940f1ce60a4207),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t63484_ok : checkTreeNode 11 72 9 [0,1,4,0,6,7,0,3,0,2] [8] [] t63484 = true := by
  decide +kernel
def t63483 : CertTree := (.branch false t102650 [(3,t102651),(5,t102652),(6,t102653),(8,t102654)])
theorem t63483_ok : checkTreeNode 11 72 9 [7,1,4,0,6,0,0,3,0,2] [] [] t63483 = true := by
  dsimp only [t63483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102650_ok,t102651_ok,t102652_ok,t102653_ok,t102654_ok]
  decide +kernel
def t63482 : CertTree := (.conflictDup 0 3 7 9)
theorem t63482_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,0,3,8,2] [] [] t63482 = true := by
  decide +kernel
def t63481 : CertTree := (.conflictDup 0 3 6 8)
theorem t63481_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,8,3,0,2] [] [] t63481 = true := by
  decide +kernel
def t63480 : CertTree := (.dual 8 [(1,p 0xa94941120e61a58841842082102),(1,p 0x54a4a0890730d24420c2104)] [])
theorem t63480_ok : checkTreeNode 11 72 9 [6,1,4,0,0,8,0,3,0,2] [] [] t63480 = true := by
  decide +kernel
def t63479 : CertTree := (.branch false t102645 [(3,t102646),(5,t102647),(6,t102648),(8,t102649)])
theorem t63479_ok : checkTreeNode 11 72 9 [6,1,4,0,8,0,0,3,0,2] [] [] t63479 = true := by
  dsimp only [t63479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102645_ok,t102646_ok,t102647_ok,t102648_ok,t102649_ok]
  decide +kernel
def t63478 : CertTree := (.dual 4 [(1,p 0x1529282279a2948),(1,p 0x79a294a)] [])
theorem t63478_ok : checkTreeNode 11 72 9 [6,1,4,8,0,0,0,3,0,2] [] [] t63478 = true := by
  decide +kernel
def t63477 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t63477_ok : checkTreeNode 11 72 9 [6,1,4,0,0,0,0,3,0,2] [8] [] t63477 = true := by
  decide +kernel
def t63392 : CertTree := (.conflictDup 4 6 7 9)
theorem t63392_ok : checkTreeNode 11 72 9 [0,1,0,0,5,7,3,8,4,2] [] [] t63392 = true := by
  decide +kernel
def t63391 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63391_ok : checkTreeNode 11 72 9 [0,1,0,8,5,7,3,0,4,2] [] [] t63391 = true := by
  decide +kernel
def t63390 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t63390_ok : checkTreeNode 11 72 9 [0,1,8,0,5,7,3,0,4,2] [] [] t63390 = true := by
  decide +kernel
def t63389 : CertTree := (.advance 0 2 t102530)
theorem t63389_ok : checkTreeNode 11 72 9 [8,1,0,0,5,7,3,0,4,2] [] [] t63389 = true := by
  dsimp only [t63389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102530_ok]
  decide +kernel
def t63388 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e68a310b),(2,p 0x2a520e21061a5883109),(2,p 0x2908163863107),(1,p 0x84205),(9,p 0x3)] [])
theorem t63388_ok : checkTreeNode 11 72 9 [0,1,0,0,5,7,3,0,4,2] [8] [] t63388 = true := by
  decide +kernel
def t63387 : CertTree := (.conflictDup 3 5 7 9)
theorem t63387_ok : checkTreeNode 11 72 9 [0,1,0,7,5,0,3,8,4,2] [] [] t63387 = true := by
  decide +kernel
def t63386 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63386_ok : checkTreeNode 11 72 9 [0,1,0,7,5,8,3,0,4,2] [] [] t63386 = true := by
  decide +kernel
def t63385 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63385_ok : checkTreeNode 11 72 9 [0,1,8,7,5,0,3,0,4,2] [] [] t63385 = true := by
  decide +kernel
def t63384 : CertTree := (.advance 0 2 t102529)
theorem t63384_ok : checkTreeNode 11 72 9 [8,1,0,7,5,0,3,0,4,2] [] [] t63384 = true := by
  dsimp only [t63384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102529_ok]
  decide +kernel
def t63383 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63383_ok : checkTreeNode 11 72 9 [0,1,0,7,5,0,3,0,4,2] [8] [] t63383 = true := by
  decide +kernel
def t63382 : CertTree := (.branch false t102524 [(0,t102525),(3,t102526),(5,t102527),(7,t102528)])
theorem t63382_ok : checkTreeNode 11 72 9 [0,1,7,0,5,0,3,0,4,2] [] [] t63382 = true := by
  dsimp only [t63382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102524_ok,t102525_ok,t102526_ok,t102527_ok,t102528_ok]
  decide +kernel
def t63381 : CertTree := (.branch false t102519 [(2,t102520),(3,t102521),(5,t102522),(7,t102523)])
theorem t63381_ok : checkTreeNode 11 72 9 [7,1,0,0,5,0,3,0,4,2] [] [] t63381 = true := by
  dsimp only [t63381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102519_ok,t102520_ok,t102521_ok,t102522_ok,t102523_ok]
  decide +kernel
def t63380 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63380_ok : checkTreeNode 11 72 9 [0,1,0,5,0,7,3,8,4,2] [] [] t63380 = true := by
  decide +kernel
def t63379 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63379_ok : checkTreeNode 11 72 9 [0,1,0,5,8,7,3,0,4,2] [] [] t63379 = true := by
  decide +kernel
def t63378 : CertTree := (.dual 10001 [(513,p 0x2a520e29061e314814a30a5109),(769,p 0xa94838841878a5207),(2821,p 0xa5285)] [])
theorem t63378_ok : checkTreeNode 11 72 9 [0,1,8,5,0,7,3,0,4,2] [] [] t63378 = true := by
  decide +kernel
def t63377 : CertTree := (.advance 0 2 t102518)
theorem t63377_ok : checkTreeNode 11 72 9 [8,1,0,5,0,7,3,0,4,2] [] [] t63377 = true := by
  dsimp only [t63377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102518_ok]
  decide +kernel
def t63376 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63376_ok : checkTreeNode 11 72 9 [0,1,0,5,0,7,3,0,4,2] [8] [] t63376 = true := by
  decide +kernel
def t63375 : CertTree := (.conflictDup 3 5 7 9)
theorem t63375_ok : checkTreeNode 11 72 9 [0,1,0,5,7,0,3,8,4,2] [] [] t63375 = true := by
  decide +kernel
def t63374 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t63374_ok : checkTreeNode 11 72 9 [0,1,0,5,7,8,3,0,4,2] [] [] t63374 = true := by
  decide +kernel
def t63373 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63373_ok : checkTreeNode 11 72 9 [0,1,8,5,7,0,3,0,4,2] [] [] t63373 = true := by
  decide +kernel
def t63372 : CertTree := (.advance 0 2 t102517)
theorem t63372_ok : checkTreeNode 11 72 9 [8,1,0,5,7,0,3,0,4,2] [] [] t63372 = true := by
  dsimp only [t63372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102517_ok]
  decide +kernel
def t63371 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63371_ok : checkTreeNode 11 72 9 [0,1,0,5,7,0,3,0,4,2] [8] [] t63371 = true := by
  decide +kernel
def t63370 : CertTree := (.branch false t102512 [(2,t102513),(4,t102514),(5,t102515),(7,t102516)])
theorem t63370_ok : checkTreeNode 11 72 9 [7,1,0,5,0,0,3,0,4,2] [] [] t63370 = true := by
  dsimp only [t63370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102512_ok,t102513_ok,t102514_ok,t102515_ok,t102516_ok]
  decide +kernel
def t32380 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t32380_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,0,3,7,2] [] [] t32380 = true := by
  decide +kernel
def t32379 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t32379_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,7,3,0,2] [] [] t32379 = true := by
  decide +kernel
def t32378 : CertTree := (.branch false t63484 [(0,t63485),(3,t63486),(6,t63487),(8,t63488)])
theorem t32378_ok : checkTreeNode 11 72 8 [0,1,4,0,6,7,0,3,0,2] [] [] t32378 = true := by
  dsimp only [t32378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63484_ok,t63485_ok,t63486_ok,t63487_ok,t63488_ok]
  decide +kernel
def t32377 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t32377_ok : checkTreeNode 11 72 8 [0,1,4,7,6,0,0,3,0,2] [] [] t32377 = true := by
  decide +kernel
def t32376 : CertTree := (.advance 0 2 t63483)
theorem t32376_ok : checkTreeNode 11 72 8 [7,1,4,0,6,0,0,3,0,2] [] [] t32376 = true := by
  dsimp only [t32376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63483_ok]
  decide +kernel
def t32375 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t32375_ok : checkTreeNode 11 72 8 [0,1,4,0,6,0,0,3,0,2] [7] [] t32375 = true := by
  decide +kernel
def t32374 : CertTree := (.branch false t63477 [(3,t63478),(4,t63479),(5,t63480),(6,t63481),(8,t63482)])
theorem t32374_ok : checkTreeNode 11 72 8 [6,1,4,0,0,0,0,3,0,2] [] [] t32374 = true := by
  dsimp only [t32374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63477_ok,t63478_ok,t63479_ok,t63480_ok,t63481_ok,t63482_ok]
  decide +kernel
def t32348 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32348_ok : checkTreeNode 11 72 8 [0,1,0,0,0,5,3,7,4,2] [] [] t32348 = true := by
  decide +kernel
def t32347 : CertTree := (.dual 10000 [(833,p 0x54a41c520c29051e68c3109),(834,p 0x123863105),(5000,p 0x3)] [])
theorem t32347_ok : checkTreeNode 11 72 8 [0,1,0,0,7,5,3,0,4,2] [] [] t32347 = true := by
  decide +kernel
def t32346 : CertTree := (.dual 10000 [(1111,p 0x54a41c520c3c729058a3109),(556,p 0x52943863105),(555,p 0xa5285),(3334,p 0x3)] [])
theorem t32346_ok : checkTreeNode 11 72 8 [0,1,0,7,0,5,3,0,4,2] [] [] t32346 = true := by
  decide +kernel
def t32345 : CertTree := (.conflictDup 1 3 5 7)
theorem t32345_ok : checkTreeNode 11 72 8 [0,1,7,0,0,5,3,0,4,2] [] [] t32345 = true := by
  decide +kernel
def t32344 : CertTree := (.conflictDup 0 2 5 7)
theorem t32344_ok : checkTreeNode 11 72 8 [7,1,0,0,0,5,3,0,4,2] [] [] t32344 = true := by
  decide +kernel
def t32343 : CertTree := (.dual 30 [(1,p 0xa94838a41889e68a310b),(2,p 0xa94838841879a5883109),(2,p 0xa4206963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t32343_ok : checkTreeNode 11 72 8 [0,1,0,0,0,5,3,0,4,2] [7] [] t32343 = true := by
  decide +kernel
def t32342 : CertTree := (.dual 10000 [(455,p 0x1318c51a4883109),(227,p 0x1118c51a4883109),(454,p 0x1118c51a4883107),(1591,p 0xd18c5163863105),(228,p 0xd18c5123863105),(227,p 0x18c6084205)] [])
theorem t32342_ok : checkTreeNode 11 72 8 [0,1,0,0,5,0,3,7,4,2] [] [] t32342 = true := by
  decide +kernel
def t32341 : CertTree := (.branch false t63388 [(0,t63389),(2,t63390),(3,t63391),(7,t63392)])
theorem t32341_ok : checkTreeNode 11 72 8 [0,1,0,0,5,7,3,0,4,2] [] [] t32341 = true := by
  dsimp only [t32341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63388_ok,t63389_ok,t63390_ok,t63391_ok,t63392_ok]
  decide +kernel
def t32340 : CertTree := (.branch false t63383 [(0,t63384),(2,t63385),(5,t63386),(7,t63387)])
theorem t32340_ok : checkTreeNode 11 72 8 [0,1,0,7,5,0,3,0,4,2] [] [] t32340 = true := by
  dsimp only [t32340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63383_ok,t63384_ok,t63385_ok,t63386_ok,t63387_ok]
  decide +kernel
def t32339 : CertTree := (.advance 1 3 t63382)
theorem t32339_ok : checkTreeNode 11 72 8 [0,1,7,0,5,0,3,0,4,2] [] [] t32339 = true := by
  dsimp only [t32339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63382_ok]
  decide +kernel
def t32338 : CertTree := (.advance 0 2 t63381)
theorem t32338_ok : checkTreeNode 11 72 8 [7,1,0,0,5,0,3,0,4,2] [] [] t32338 = true := by
  dsimp only [t32338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63381_ok]
  decide +kernel
def t32337 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t32337_ok : checkTreeNode 11 72 8 [0,1,0,0,5,0,3,0,4,2] [7] [] t32337 = true := by
  decide +kernel
def t32336 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32336_ok : checkTreeNode 11 72 8 [0,1,0,5,0,0,3,7,4,2] [] [] t32336 = true := by
  decide +kernel
def t32335 : CertTree := (.branch false t63376 [(0,t63377),(2,t63378),(4,t63379),(7,t63380)])
theorem t32335_ok : checkTreeNode 11 72 8 [0,1,0,5,0,7,3,0,4,2] [] [] t32335 = true := by
  dsimp only [t32335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63376_ok,t63377_ok,t63378_ok,t63379_ok,t63380_ok]
  decide +kernel
def t32334 : CertTree := (.branch false t63371 [(0,t63372),(2,t63373),(5,t63374),(7,t63375)])
theorem t32334_ok : checkTreeNode 11 72 8 [0,1,0,5,7,0,3,0,4,2] [] [] t32334 = true := by
  dsimp only [t32334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63371_ok,t63372_ok,t63373_ok,t63374_ok,t63375_ok]
  decide +kernel
def t32333 : CertTree := (.dual 10001 [(882,p 0x54a41c99e314814a30a5109),(589,p 0x1525071e68a5209),(2058,p 0x68a5285)] [])
theorem t32333_ok : checkTreeNode 11 72 8 [0,1,7,5,0,0,3,0,4,2] [] [] t32333 = true := by
  decide +kernel
def t32332 : CertTree := (.advance 0 2 t63370)
theorem t32332_ok : checkTreeNode 11 72 8 [7,1,0,5,0,0,3,0,4,2] [] [] t32332 = true := by
  dsimp only [t32332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63370_ok]
  decide +kernel
def t32331 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t32331_ok : checkTreeNode 11 72 8 [0,1,0,5,0,0,3,0,4,2] [7] [] t32331 = true := by
  decide +kernel
def t13711 : CertTree := (.dual 10000 [(294,p 0x54f3cb14830a4109),(1471,p 0x44f3cb1083084107),(588,p 0x3cf3491083084107),(294,p 0x79a5884207),(882,p 0x1e68a5285)] [])
theorem t13711_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,0,3,6,2] [] [] t13711 = true := by
  decide +kernel
def t13710 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t13710_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,6,3,0,2] [] [] t13710 = true := by
  decide +kernel
def t13709 : CertTree := (.dual 8 [(2,p 0x1529282241cc34b1083084107),(1,p 0xa5285)] [])
theorem t13709_ok : checkTreeNode 11 72 7 [0,1,4,0,0,6,0,3,0,2] [] [] t13709 = true := by
  decide +kernel
def t13708 : CertTree := (.branch false t32375 [(0,t32376),(3,t32377),(5,t32378),(6,t32379),(8,t32380)])
theorem t13708_ok : checkTreeNode 11 72 7 [0,1,4,0,6,0,0,3,0,2] [] [] t13708 = true := by
  dsimp only [t13708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32375_ok,t32376_ok,t32377_ok,t32378_ok,t32379_ok,t32380_ok]
  decide +kernel
def t13707 : CertTree := (.dual 10002 [(395,p 0x1529282aaa2314814a30a5109),(789,p 0x1529282a89a294814a30a5109),(132,p 0x1529282288c5287),(395,p 0x1529282268c5287),(1842,p 0x68a5285),(131,p 0x318c)] [])
theorem t13707_ok : checkTreeNode 11 72 7 [0,1,4,6,0,0,0,3,0,2] [] [] t13707 = true := by
  decide +kernel
def t13706 : CertTree := (.advance 0 2 t32374)
theorem t13706_ok : checkTreeNode 11 72 7 [6,1,4,0,0,0,0,3,0,2] [] [] t13706 = true := by
  dsimp only [t13706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32374_ok]
  decide +kernel
def t13705 : CertTree := (.dual 30 [(1,p 0x2a525055544f18830a410b),(2,p 0x2a52505513cd1483084109),(2,p 0x54a4a079e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t13705_ok : checkTreeNode 11 72 7 [0,1,4,0,0,0,0,3,0,2] [6] [] t13705 = true := by
  decide +kernel
def t13697 : CertTree := (.branch false t32343 [(0,t32344),(2,t32345),(3,t32346),(4,t32347),(7,t32348)])
theorem t13697_ok : checkTreeNode 11 72 7 [0,1,0,0,0,5,3,0,4,2] [] [] t13697 = true := by
  dsimp only [t13697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32343_ok,t32344_ok,t32345_ok,t32346_ok,t32347_ok,t32348_ok]
  decide +kernel
def t13696 : CertTree := (.branch false t32337 [(0,t32338),(2,t32339),(3,t32340),(5,t32341),(7,t32342)])
theorem t13696_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,3,0,4,2] [] [] t13696 = true := by
  dsimp only [t13696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32337_ok,t32338_ok,t32339_ok,t32340_ok,t32341_ok,t32342_ok]
  decide +kernel
def t13695 : CertTree := (.branch false t32331 [(0,t32332),(2,t32333),(4,t32334),(5,t32335),(7,t32336)])
theorem t13695_ok : checkTreeNode 11 72 7 [0,1,0,5,0,0,3,0,4,2] [] [] t13695 = true := by
  dsimp only [t13695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32331_ok,t32332_ok,t32333_ok,t32334_ok,t32335_ok,t32336_ok]
  decide +kernel
def t4480 : CertTree := (.branch false t13705 [(0,t13706),(3,t13707),(4,t13708),(5,t13709),(6,t13710),(8,t13711)])
theorem t4480_ok : checkTreeNode 11 72 6 [0,1,4,0,0,0,0,3,0,2] [] [] t4480 = true := by
  dsimp only [t4480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13705_ok,t13706_ok,t13707_ok,t13708_ok,t13709_ok,t13710_ok,t13711_ok]
  decide +kernel
def t4478 : CertTree := (.dual 30 [(1,p 0x2a89e68a310b),(2,p 0x2279a5883109),(2,p 0x1e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4478_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,5,4,2] [] [] t4478 = true := by
  decide +kernel
def t4477 : CertTree := (.advance 8 10 t13697)
theorem t4477_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,3,0,4,2] [] [] t4477 = true := by
  dsimp only [t4477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13697_ok]
  decide +kernel
def t4476 : CertTree := (.advance 8 10 t13696)
theorem t4476_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,3,0,4,2] [] [] t4476 = true := by
  dsimp only [t4476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13696_ok]
  decide +kernel
def t4475 : CertTree := (.advance 8 10 t13695)
theorem t4475_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,3,0,4,2] [] [] t4475 = true := by
  dsimp only [t4475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13695_ok]
  decide +kernel
def t4474 : CertTree := (.conflictDup 1 3 8 10)
theorem t4474_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,3,0,4,2] [] [] t4474 = true := by
  decide +kernel
def t4473 : CertTree := (.conflictDup 0 2 8 10)
theorem t4473_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,3,0,4,2] [] [] t4473 = true := by
  decide +kernel
def t4472 : CertTree := (.dual 30 [(1,p 0x1529072a89e68a310b),(2,p 0x1529072279a5883109),(2,p 0x29081e6963863107),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t4472_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,0,4,2] [5] [] t4472 = true := by
  decide +kernel
def t1122 : CertTree := (.advance 1 3 t4480)
theorem t1122_ok : checkTreeNode 11 72 5 [0,1,4,0,0,0,0,3,0,2] [] [] t1122 = true := by
  dsimp only [t1122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4480_ok]
  decide +kernel
def t1120 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e68a310b),(2,p 0x54a4a0aa279a5883109),(2,p 0x54a4a079e6963863107),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t1120_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,0,3,0,2] [4] [] t1120 = true := by
  decide +kernel
def t1119 : CertTree := (.branch false t4472 [(0,t4473),(2,t4474),(3,t4475),(4,t4476),(5,t4477),(7,t4478)])
theorem t1119_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,0,4,2] [] [] t1119 = true := by
  dsimp only [t1119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4472_ok,t4473_ok,t4474_ok,t4475_ok,t4476_ok,t4477_ok,t4478_ok]
  decide +kernel
end Pure11L72
