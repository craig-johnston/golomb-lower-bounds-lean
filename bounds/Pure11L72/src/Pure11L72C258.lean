import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229596 : CertTree := (.conflictDup 3 5 7 10)
theorem t229596_ok : checkTreeNode 11 72 17 [5,9,1,12,11,6,2,16,4,3] [] [] t229596 = true := by
  decide +kernel
def t229595 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229595_ok : checkTreeNode 11 72 17 [5,9,1,12,11,6,2,0,4,3] [16] [] t229595 = true := by
  decide +kernel
def t227986 : CertTree := (.branch false t229595 [(7,t229596)])
theorem t227986_ok : checkTreeNode 11 72 16 [5,9,1,12,11,6,2,0,4,3] [] [] t227986 = true := by
  dsimp only [t227986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229595_ok,t229596_ok]
  decide +kernel
def t224850 : CertTree := (.conflictDup 6 8 8 10)
theorem t224850_ok : checkTreeNode 11 72 15 [3,6,1,0,8,4,14,2,11,5] [] [] t224850 = true := by
  decide +kernel
def t224849 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t224849_ok : checkTreeNode 11 72 15 [3,6,1,14,8,4,0,2,11,5] [] [] t224849 = true := by
  decide +kernel
def t224848 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224848_ok : checkTreeNode 11 72 15 [3,6,1,0,8,4,0,2,11,5] [14] [] t224848 = true := by
  decide +kernel
def t224847 : CertTree := (.conflictDup 6 8 8 10)
theorem t224847_ok : checkTreeNode 11 72 15 [3,6,1,0,4,8,14,2,11,5] [] [] t224847 = true := by
  decide +kernel
def t224846 : CertTree := (.conflictDup 3 5 7 10)
theorem t224846_ok : checkTreeNode 11 72 15 [3,6,1,14,4,8,0,2,11,5] [] [] t224846 = true := by
  decide +kernel
def t224845 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t224845_ok : checkTreeNode 11 72 15 [3,6,1,0,4,8,0,2,11,5] [14] [] t224845 = true := by
  decide +kernel
def t224844 : CertTree := (.advance 0 3 t227986)
theorem t224844_ok : checkTreeNode 11 72 15 [5,9,1,12,11,6,2,0,4,3] [] [] t224844 = true := by
  dsimp only [t224844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227986_ok]
  decide +kernel
def t217860 : CertTree := (.branch false t224848 [(3,t224849),(6,t224850)])
theorem t217860_ok : checkTreeNode 11 72 14 [3,6,1,0,8,4,0,2,11,5] [] [] t217860 = true := by
  dsimp only [t217860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224848_ok,t224849_ok,t224850_ok]
  decide +kernel
def t217859 : CertTree := (.branch false t224845 [(3,t224846),(6,t224847)])
theorem t217859_ok : checkTreeNode 11 72 14 [3,6,1,0,4,8,0,2,11,5] [] [] t217859 = true := by
  dsimp only [t217859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224845_ok,t224846_ok,t224847_ok]
  decide +kernel
def t217858 : CertTree := (.advance 0 2 t224844)
theorem t217858_ok : checkTreeNode 11 72 14 [5,9,1,12,11,6,2,0,4,3] [] [] t217858 = true := by
  dsimp only [t217858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224844_ok]
  decide +kernel
def t217857 : CertTree := (.conflictDup 0 3 6 8)
theorem t217857_ok : checkTreeNode 11 72 14 [5,9,1,11,0,6,2,13,4,3] [] [] t217857 = true := by
  decide +kernel
def t217856 : CertTree := (.conflictDup 1 4 4 7)
theorem t217856_ok : checkTreeNode 11 72 14 [5,9,1,11,13,6,2,0,4,3] [] [] t217856 = true := by
  decide +kernel
def t217855 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217855_ok : checkTreeNode 11 72 14 [5,9,1,11,0,6,2,0,4,3] [13] [] t217855 = true := by
  decide +kernel
def t203479 : CertTree := (.advance 7 9 t217860)
theorem t203479_ok : checkTreeNode 11 72 13 [3,6,1,0,8,4,0,2,11,5] [] [] t203479 = true := by
  dsimp only [t203479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217860_ok]
  decide +kernel
def t203478 : CertTree := (.advance 7 9 t217859)
theorem t203478_ok : checkTreeNode 11 72 13 [3,6,1,0,4,8,0,2,11,5] [] [] t203478 = true := by
  dsimp only [t203478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217859_ok]
  decide +kernel
def t203477 : CertTree := (.conflictDup 4 7 7 10)
theorem t203477_ok : checkTreeNode 11 72 13 [5,9,1,0,11,6,2,12,4,3] [] [] t203477 = true := by
  decide +kernel
def t203476 : CertTree := (.advance 2 4 t217858)
theorem t203476_ok : checkTreeNode 11 72 13 [5,9,1,12,11,6,2,0,4,3] [] [] t203476 = true := by
  dsimp only [t203476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217858_ok]
  decide +kernel
def t203475 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203475_ok : checkTreeNode 11 72 13 [5,9,1,0,11,6,2,0,4,3] [12] [] t203475 = true := by
  decide +kernel
def t203474 : CertTree := (.branch false t217855 [(4,t217856),(7,t217857)])
theorem t203474_ok : checkTreeNode 11 72 13 [5,9,1,11,0,6,2,0,4,3] [] [] t203474 = true := by
  dsimp only [t203474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217855_ok,t217856_ok,t217857_ok]
  decide +kernel
def t177442 : CertTree := (.advance 4 6 t203479)
theorem t177442_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,0,2,11,5] [] [] t177442 = true := by
  dsimp only [t177442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203479_ok]
  decide +kernel
def t177441 : CertTree := (.dual 20 [(2,p 0x15292814938949868c41852082902),(3,p 0x264a50)] [])
theorem t177441_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,11,2,0,5] [] [] t177441 = true := by
  decide +kernel
def t177440 : CertTree := (.conflictDup 2 4 4 6)
theorem t177440_ok : checkTreeNode 11 72 12 [3,6,1,11,8,4,0,2,0,5] [] [] t177440 = true := by
  decide +kernel
def t177439 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177439_ok : checkTreeNode 11 72 12 [3,6,1,0,8,4,0,2,0,5] [11] [] t177439 = true := by
  decide +kernel
def t177438 : CertTree := (.advance 4 6 t203478)
theorem t177438_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,0,2,11,5] [] [] t177438 = true := by
  dsimp only [t177438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203478_ok]
  decide +kernel
def t177437 : CertTree := (.dual 20 [(2,p 0x15292814938949868c41852082902),(3,p 0x264a50)] [])
theorem t177437_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,11,2,0,5] [] [] t177437 = true := by
  decide +kernel
def t177436 : CertTree := (.conflictDup 2 4 4 6)
theorem t177436_ok : checkTreeNode 11 72 12 [3,6,1,11,4,8,0,2,0,5] [] [] t177436 = true := by
  decide +kernel
def t177435 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177435_ok : checkTreeNode 11 72 12 [3,6,1,0,4,8,0,2,0,5] [11] [] t177435 = true := by
  decide +kernel
def t177434 : CertTree := (.conflictDup 0 3 7 9)
theorem t177434_ok : checkTreeNode 11 72 12 [5,9,1,0,0,6,2,11,4,3] [] [] t177434 = true := by
  decide +kernel
def t177433 : CertTree := (.branch false t203475 [(3,t203476),(7,t203477)])
theorem t177433_ok : checkTreeNode 11 72 12 [5,9,1,0,11,6,2,0,4,3] [] [] t177433 = true := by
  dsimp only [t177433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203475_ok,t203476_ok,t203477_ok]
  decide +kernel
def t177432 : CertTree := (.advance 2 4 t203474)
theorem t177432_ok : checkTreeNode 11 72 12 [5,9,1,11,0,6,2,0,4,3] [] [] t177432 = true := by
  dsimp only [t177432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203474_ok]
  decide +kernel
def t177431 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177431_ok : checkTreeNode 11 72 12 [5,9,1,0,0,6,2,0,4,3] [11] [] t177431 = true := by
  decide +kernel
def t177430 : CertTree := (.conflictDup 4 7 7 10)
theorem t177430_ok : checkTreeNode 11 72 12 [5,8,1,0,6,10,2,11,4,3] [] [] t177430 = true := by
  decide +kernel
def t177429 : CertTree := (.conflictDup 2 4 5 7)
theorem t177429_ok : checkTreeNode 11 72 12 [5,8,1,11,6,10,2,0,4,3] [] [] t177429 = true := by
  decide +kernel
def t177428 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177428_ok : checkTreeNode 11 72 12 [5,8,1,0,6,10,2,0,4,3] [11] [] t177428 = true := by
  decide +kernel
def t143156 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143156_ok : checkTreeNode 11 72 11 [3,0,1,0,8,7,10,2,4,5] [] [] t143156 = true := by
  decide +kernel
def t143155 : CertTree := (.conflictDup 2 4 7 10)
theorem t143155_ok : checkTreeNode 11 72 11 [3,0,1,10,8,7,0,2,4,5] [] [] t143155 = true := by
  decide +kernel
def t143154 : CertTree := (.conflictDup 1 3 7 10)
theorem t143154_ok : checkTreeNode 11 72 11 [3,10,1,0,8,7,0,2,4,5] [] [] t143154 = true := by
  decide +kernel
def t143153 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143153_ok : checkTreeNode 11 72 11 [3,0,1,0,8,7,0,2,4,5] [10] [] t143153 = true := by
  decide +kernel
def t143152 : CertTree := (.branch false t177439 [(3,t177440),(6,t177441),(8,t177442)])
theorem t143152_ok : checkTreeNode 11 72 11 [3,6,1,0,8,4,0,2,0,5] [] [] t143152 = true := by
  dsimp only [t143152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177439_ok,t177440_ok,t177441_ok,t177442_ok]
  decide +kernel
def t143151 : CertTree := (.branch false t177435 [(3,t177436),(6,t177437),(8,t177438)])
theorem t143151_ok : checkTreeNode 11 72 11 [3,6,1,0,4,8,0,2,0,5] [] [] t143151 = true := by
  dsimp only [t143151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177435_ok,t177436_ok,t177437_ok,t177438_ok]
  decide +kernel
def t143150 : CertTree := (.conflictDup 0 2 7 9)
theorem t143150_ok : checkTreeNode 11 72 11 [6,8,1,0,5,0,2,10,4,3] [] [] t143150 = true := by
  decide +kernel
def t143149 : CertTree := (.conflictDup 0 3 4 6)
theorem t143149_ok : checkTreeNode 11 72 11 [6,8,1,0,5,10,2,0,4,3] [] [] t143149 = true := by
  decide +kernel
def t143148 : CertTree := (.conflictDup 0 3 3 5)
theorem t143148_ok : checkTreeNode 11 72 11 [6,8,1,10,5,0,2,0,4,3] [] [] t143148 = true := by
  decide +kernel
def t143147 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143147_ok : checkTreeNode 11 72 11 [6,8,1,0,5,0,2,0,4,3] [10] [] t143147 = true := by
  decide +kernel
def t143146 : CertTree := (.conflictDup 4 7 7 10)
theorem t143146_ok : checkTreeNode 11 72 11 [5,0,1,0,9,6,2,10,4,3] [] [] t143146 = true := by
  decide +kernel
def t143145 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t143145_ok : checkTreeNode 11 72 11 [5,0,1,10,9,6,2,0,4,3] [] [] t143145 = true := by
  decide +kernel
def t143144 : CertTree := (.conflictDup 0 2 4 6)
theorem t143144_ok : checkTreeNode 11 72 11 [5,10,1,0,9,6,2,0,4,3] [] [] t143144 = true := by
  decide +kernel
def t143143 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143143_ok : checkTreeNode 11 72 11 [5,0,1,0,9,6,2,0,4,3] [10] [] t143143 = true := by
  decide +kernel
def t143142 : CertTree := (.branch false t177431 [(3,t177432),(4,t177433),(7,t177434)])
theorem t143142_ok : checkTreeNode 11 72 11 [5,9,1,0,0,6,2,0,4,3] [] [] t143142 = true := by
  dsimp only [t143142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177431_ok,t177432_ok,t177433_ok,t177434_ok]
  decide +kernel
def t143141 : CertTree := (.conflictDup 0 3 7 9)
theorem t143141_ok : checkTreeNode 11 72 11 [5,8,1,0,6,0,2,10,4,3] [] [] t143141 = true := by
  decide +kernel
def t143140 : CertTree := (.branch false t177428 [(3,t177429),(7,t177430)])
theorem t143140_ok : checkTreeNode 11 72 11 [5,8,1,0,6,10,2,0,4,3] [] [] t143140 = true := by
  dsimp only [t143140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177428_ok,t177429_ok,t177430_ok]
  decide +kernel
def t143139 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t143139_ok : checkTreeNode 11 72 11 [5,8,1,10,6,0,2,0,4,3] [] [] t143139 = true := by
  decide +kernel
def t143138 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143138_ok : checkTreeNode 11 72 11 [5,8,1,0,6,0,2,0,4,3] [10] [] t143138 = true := by
  decide +kernel
def t103727 : CertTree := (.branch false t143153 [(1,t143154),(3,t143155),(6,t143156)])
theorem t103727_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,0,2,4,5] [] [] t103727 = true := by
  dsimp only [t103727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143153_ok,t143154_ok,t143155_ok,t143156_ok]
  decide +kernel
def t103726 : CertTree := (.advance 0 3 t143152)
theorem t103726_ok : checkTreeNode 11 72 10 [3,6,1,0,8,4,0,2,0,5] [] [] t103726 = true := by
  dsimp only [t103726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143152_ok]
  decide +kernel
def t103725 : CertTree := (.advance 0 3 t143151)
theorem t103725_ok : checkTreeNode 11 72 10 [3,6,1,0,4,8,0,2,0,5] [] [] t103725 = true := by
  dsimp only [t103725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143151_ok]
  decide +kernel
def t103724 : CertTree := (.branch false t143147 [(3,t143148),(5,t143149),(7,t143150)])
theorem t103724_ok : checkTreeNode 11 72 10 [6,8,1,0,5,0,2,0,4,3] [] [] t103724 = true := by
  dsimp only [t103724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143147_ok,t143148_ok,t143149_ok,t143150_ok]
  decide +kernel
def t103723 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103723_ok : checkTreeNode 11 72 10 [5,0,1,0,0,6,2,9,4,3] [] [] t103723 = true := by
  decide +kernel
def t103722 : CertTree := (.branch false t143143 [(1,t143144),(3,t143145),(7,t143146)])
theorem t103722_ok : checkTreeNode 11 72 10 [5,0,1,0,9,6,2,0,4,3] [] [] t103722 = true := by
  dsimp only [t103722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143143_ok,t143144_ok,t143145_ok,t143146_ok]
  decide +kernel
def t103721 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t103721_ok : checkTreeNode 11 72 10 [5,0,1,9,0,6,2,0,4,3] [] [] t103721 = true := by
  decide +kernel
def t103720 : CertTree := (.advance 1 3 t143142)
theorem t103720_ok : checkTreeNode 11 72 10 [5,9,1,0,0,6,2,0,4,3] [] [] t103720 = true := by
  dsimp only [t103720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143142_ok]
  decide +kernel
def t103719 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103719_ok : checkTreeNode 11 72 10 [5,0,1,0,0,6,2,0,4,3] [9] [] t103719 = true := by
  decide +kernel
def t103718 : CertTree := (.conflictDup 4 7 7 10)
theorem t103718_ok : checkTreeNode 11 72 10 [5,0,1,0,6,8,2,9,4,3] [] [] t103718 = true := by
  decide +kernel
def t103717 : CertTree := (.conflictDup 2 4 5 7)
theorem t103717_ok : checkTreeNode 11 72 10 [5,0,1,9,6,8,2,0,4,3] [] [] t103717 = true := by
  decide +kernel
def t103716 : CertTree := (.conflictDup 1 3 5 7)
theorem t103716_ok : checkTreeNode 11 72 10 [5,9,1,0,6,8,2,0,4,3] [] [] t103716 = true := by
  decide +kernel
def t103715 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103715_ok : checkTreeNode 11 72 10 [5,0,1,0,6,8,2,0,4,3] [9] [] t103715 = true := by
  decide +kernel
def t103714 : CertTree := (.branch false t143138 [(3,t143139),(5,t143140),(7,t143141)])
theorem t103714_ok : checkTreeNode 11 72 10 [5,8,1,0,6,0,2,0,4,3] [] [] t103714 = true := by
  dsimp only [t103714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143138_ok,t143139_ok,t143140_ok,t143141_ok]
  decide +kernel
def t64692 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64692_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,8,2,4,5] [] [] t64692 = true := by
  decide +kernel
def t64691 : CertTree := (.advance 8 10 t103727)
theorem t64691_ok : checkTreeNode 11 72 9 [3,0,1,0,8,7,0,2,4,5] [] [] t64691 = true := by
  dsimp only [t64691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103727_ok]
  decide +kernel
def t64690 : CertTree := (.conflictDup 2 4 8 10)
theorem t64690_ok : checkTreeNode 11 72 9 [3,0,1,8,0,7,0,2,4,5] [] [] t64690 = true := by
  decide +kernel
def t64689 : CertTree := (.conflictDup 1 3 8 10)
theorem t64689_ok : checkTreeNode 11 72 9 [3,8,1,0,0,7,0,2,4,5] [] [] t64689 = true := by
  decide +kernel
def t64688 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64688_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,0,2,4,5] [8] [] t64688 = true := by
  decide +kernel
def t64687 : CertTree := (.conflictDup 5 7 8 10)
theorem t64687_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,8,2,7,5] [] [] t64687 = true := by
  decide +kernel
def t64686 : CertTree := (.conflictDup 3 5 7 10)
theorem t64686_ok : checkTreeNode 11 72 9 [3,0,1,8,6,4,0,2,7,5] [] [] t64686 = true := by
  decide +kernel
def t64685 : CertTree := (.conflictDup 0 3 8 10)
theorem t64685_ok : checkTreeNode 11 72 9 [3,8,1,0,6,4,0,2,7,5] [] [] t64685 = true := by
  decide +kernel
def t64684 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64684_ok : checkTreeNode 11 72 9 [3,0,1,0,6,4,0,2,7,5] [8] [] t64684 = true := by
  decide +kernel
def t64683 : CertTree := (.conflictDup 0 3 7 9)
theorem t64683_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,0,2,8,5] [] [] t64683 = true := by
  decide +kernel
def t64682 : CertTree := (.conflictDup 0 3 6 8)
theorem t64682_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,8,2,0,5] [] [] t64682 = true := by
  decide +kernel
def t64681 : CertTree := (.advance 0 2 t103726)
theorem t64681_ok : checkTreeNode 11 72 9 [3,6,1,0,8,4,0,2,0,5] [] [] t64681 = true := by
  dsimp only [t64681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103726_ok]
  decide +kernel
def t64680 : CertTree := (.conflictDup 0 2 2 4)
theorem t64680_ok : checkTreeNode 11 72 9 [3,6,1,8,0,4,0,2,0,5] [] [] t64680 = true := by
  decide +kernel
def t64679 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64679_ok : checkTreeNode 11 72 9 [3,6,1,0,0,4,0,2,0,5] [8] [] t64679 = true := by
  decide +kernel
def t64678 : CertTree := (.conflictDup 5 7 7 10)
theorem t64678_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,8,2,7,5] [] [] t64678 = true := by
  decide +kernel
def t64677 : CertTree := (.conflictDup 3 5 8 10)
theorem t64677_ok : checkTreeNode 11 72 9 [3,0,1,8,4,6,0,2,7,5] [] [] t64677 = true := by
  decide +kernel
def t64676 : CertTree := (.conflictDup 0 3 8 10)
theorem t64676_ok : checkTreeNode 11 72 9 [3,8,1,0,4,6,0,2,7,5] [] [] t64676 = true := by
  decide +kernel
def t64675 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64675_ok : checkTreeNode 11 72 9 [3,0,1,0,4,6,0,2,7,5] [8] [] t64675 = true := by
  decide +kernel
def t64674 : CertTree := (.conflictDup 0 3 7 9)
theorem t64674_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,0,2,8,5] [] [] t64674 = true := by
  decide +kernel
def t64673 : CertTree := (.conflictDup 0 3 6 8)
theorem t64673_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,8,2,0,5] [] [] t64673 = true := by
  decide +kernel
def t64672 : CertTree := (.advance 0 2 t103725)
theorem t64672_ok : checkTreeNode 11 72 9 [3,6,1,0,4,8,0,2,0,5] [] [] t64672 = true := by
  dsimp only [t64672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103725_ok]
  decide +kernel
def t64671 : CertTree := (.conflictDup 0 2 2 4)
theorem t64671_ok : checkTreeNode 11 72 9 [3,6,1,8,4,0,0,2,0,5] [] [] t64671 = true := by
  decide +kernel
def t64670 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64670_ok : checkTreeNode 11 72 9 [3,6,1,0,4,0,0,2,0,5] [8] [] t64670 = true := by
  decide +kernel
def t64669 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64669_ok : checkTreeNode 11 72 9 [6,0,1,0,5,0,2,8,4,3] [] [] t64669 = true := by
  decide +kernel
def t64668 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t64668_ok : checkTreeNode 11 72 9 [6,0,1,0,5,8,2,0,4,3] [] [] t64668 = true := by
  decide +kernel
def t64667 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64667_ok : checkTreeNode 11 72 9 [6,0,1,8,5,0,2,0,4,3] [] [] t64667 = true := by
  decide +kernel
def t64666 : CertTree := (.advance 1 3 t103724)
theorem t64666_ok : checkTreeNode 11 72 9 [6,8,1,0,5,0,2,0,4,3] [] [] t64666 = true := by
  dsimp only [t64666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103724_ok]
  decide +kernel
def t64665 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64665_ok : checkTreeNode 11 72 9 [6,0,1,0,5,0,2,0,4,3] [8] [] t64665 = true := by
  decide +kernel
def t64664 : CertTree := (.branch false t103719 [(1,t103720),(3,t103721),(4,t103722),(7,t103723)])
theorem t64664_ok : checkTreeNode 11 72 9 [5,0,1,0,0,6,2,0,4,3] [] [] t64664 = true := by
  dsimp only [t64664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103719_ok,t103720_ok,t103721_ok,t103722_ok,t103723_ok]
  decide +kernel
def t64663 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64663_ok : checkTreeNode 11 72 9 [5,0,1,0,6,0,2,8,4,3] [] [] t64663 = true := by
  decide +kernel
def t64662 : CertTree := (.branch false t103715 [(1,t103716),(3,t103717),(7,t103718)])
theorem t64662_ok : checkTreeNode 11 72 9 [5,0,1,0,6,8,2,0,4,3] [] [] t64662 = true := by
  dsimp only [t64662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103715_ok,t103716_ok,t103717_ok,t103718_ok]
  decide +kernel
def t64661 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64661_ok : checkTreeNode 11 72 9 [5,0,1,8,6,0,2,0,4,3] [] [] t64661 = true := by
  decide +kernel
def t64660 : CertTree := (.advance 1 3 t103714)
theorem t64660_ok : checkTreeNode 11 72 9 [5,8,1,0,6,0,2,0,4,3] [] [] t64660 = true := by
  dsimp only [t64660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103714_ok]
  decide +kernel
def t64659 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64659_ok : checkTreeNode 11 72 9 [5,0,1,0,6,0,2,0,4,3] [8] [] t64659 = true := by
  decide +kernel
def t33757 : CertTree := (.conflictDup 6 8 8 10)
theorem t33757_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,7,2,4,5] [] [] t33757 = true := by
  decide +kernel
def t33756 : CertTree := (.branch false t64688 [(1,t64689),(3,t64690),(4,t64691),(6,t64692)])
theorem t33756_ok : checkTreeNode 11 72 8 [3,0,1,0,0,7,0,2,4,5] [] [] t33756 = true := by
  dsimp only [t33756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64688_ok,t64689_ok,t64690_ok,t64691_ok,t64692_ok]
  decide +kernel
def t33755 : CertTree := (.dual 10000 [(833,p 0x2a88c628b14830e1882),(1667,p 0x2668c628b14830e1882)] [])
theorem t33755_ok : checkTreeNode 11 72 8 [3,0,1,0,7,0,0,2,4,5] [] [] t33755 = true := by
  decide +kernel
def t33754 : CertTree := (.dual 10002 [(833,p 0x2a99a314818a3122082),(834,p 0x2689a314814a3122082)] [])
theorem t33754_ok : checkTreeNode 11 72 8 [3,0,1,7,0,0,0,2,4,5] [] [] t33754 = true := by
  decide +kernel
def t33753 : CertTree := (.conflictDup 0 3 7 10)
theorem t33753_ok : checkTreeNode 11 72 8 [3,7,1,0,0,0,0,2,4,5] [] [] t33753 = true := by
  decide +kernel
def t33752 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t33752_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,0,2,4,5] [7] [] t33752 = true := by
  decide +kernel
def t33751 : CertTree := (.conflictDup 5 7 8 10)
theorem t33751_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,7,2,6,5] [] [] t33751 = true := by
  decide +kernel
def t33750 : CertTree := (.conflictDup 4 6 8 10)
theorem t33750_ok : checkTreeNode 11 72 8 [3,0,1,0,7,4,0,2,6,5] [] [] t33750 = true := by
  decide +kernel
def t33749 : CertTree := (.conflictDup 2 4 7 9)
theorem t33749_ok : checkTreeNode 11 72 8 [3,0,1,7,0,4,0,2,6,5] [] [] t33749 = true := by
  decide +kernel
def t33748 : CertTree := (.conflictDup 0 3 8 10)
theorem t33748_ok : checkTreeNode 11 72 8 [3,7,1,0,0,4,0,2,6,5] [] [] t33748 = true := by
  decide +kernel
def t33747 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33747_ok : checkTreeNode 11 72 8 [3,0,1,0,0,4,0,2,6,5] [7] [] t33747 = true := by
  decide +kernel
def t33746 : CertTree := (.branch false t64684 [(1,t64685),(3,t64686),(6,t64687)])
theorem t33746_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,2,7,5] [] [] t33746 = true := by
  dsimp only [t33746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64684_ok,t64685_ok,t64686_ok,t64687_ok]
  decide +kernel
def t33745 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33745_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,7,2,0,5] [] [] t33745 = true := by
  decide +kernel
def t33744 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33744_ok : checkTreeNode 11 72 8 [3,0,1,7,6,4,0,2,0,5] [] [] t33744 = true := by
  decide +kernel
def t33743 : CertTree := (.conflictDup 0 2 4 6)
theorem t33743_ok : checkTreeNode 11 72 8 [3,7,1,0,6,4,0,2,0,5] [] [] t33743 = true := by
  decide +kernel
def t33742 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33742_ok : checkTreeNode 11 72 8 [3,0,1,0,6,4,0,2,0,5] [7] [] t33742 = true := by
  decide +kernel
def t33741 : CertTree := (.branch false t64679 [(3,t64680),(4,t64681),(6,t64682),(8,t64683)])
theorem t33741_ok : checkTreeNode 11 72 8 [3,6,1,0,0,4,0,2,0,5] [] [] t33741 = true := by
  dsimp only [t33741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64679_ok,t64680_ok,t64681_ok,t64682_ok,t64683_ok]
  decide +kernel
def t33740 : CertTree := (.conflictDup 4 6 7 9)
theorem t33740_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,2,7,6] [] [] t33740 = true := by
  decide +kernel
def t33739 : CertTree := (.conflictDup 4 6 6 8)
theorem t33739_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,7,2,0,6] [] [] t33739 = true := by
  decide +kernel
def t33738 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33738_ok : checkTreeNode 11 72 8 [3,0,1,7,5,4,0,2,0,6] [] [] t33738 = true := by
  decide +kernel
def t33737 : CertTree := (.dual 9998 [(882,p 0x54a4a0a92730839468c41852082902),(294,p 0x1529282641cc20e5162906),(1177,p 0x264a50)] [])
theorem t33737_ok : checkTreeNode 11 72 8 [3,7,1,0,5,4,0,2,0,6] [] [] t33737 = true := by
  decide +kernel
def t33736 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33736_ok : checkTreeNode 11 72 8 [3,0,1,0,5,4,0,2,0,6] [7] [] t33736 = true := by
  decide +kernel
def t33735 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33735_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,7,2,6,5] [] [] t33735 = true := by
  decide +kernel
def t33734 : CertTree := (.conflictDup 4 6 8 10)
theorem t33734_ok : checkTreeNode 11 72 8 [3,0,1,0,4,7,0,2,6,5] [] [] t33734 = true := by
  decide +kernel
def t33733 : CertTree := (.conflictDup 3 5 8 10)
theorem t33733_ok : checkTreeNode 11 72 8 [3,0,1,7,4,0,0,2,6,5] [] [] t33733 = true := by
  decide +kernel
def t33732 : CertTree := (.conflictDup 0 3 8 10)
theorem t33732_ok : checkTreeNode 11 72 8 [3,7,1,0,4,0,0,2,6,5] [] [] t33732 = true := by
  decide +kernel
def t33731 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33731_ok : checkTreeNode 11 72 8 [3,0,1,0,4,0,0,2,6,5] [7] [] t33731 = true := by
  decide +kernel
def t33730 : CertTree := (.branch false t64675 [(1,t64676),(3,t64677),(6,t64678)])
theorem t33730_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,2,7,5] [] [] t33730 = true := by
  dsimp only [t33730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64675_ok,t64676_ok,t64677_ok,t64678_ok]
  decide +kernel
def t33729 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33729_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,7,2,0,5] [] [] t33729 = true := by
  decide +kernel
def t33728 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33728_ok : checkTreeNode 11 72 8 [3,0,1,7,4,6,0,2,0,5] [] [] t33728 = true := by
  decide +kernel
def t33727 : CertTree := (.conflictDup 0 2 4 6)
theorem t33727_ok : checkTreeNode 11 72 8 [3,7,1,0,4,6,0,2,0,5] [] [] t33727 = true := by
  decide +kernel
def t33726 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33726_ok : checkTreeNode 11 72 8 [3,0,1,0,4,6,0,2,0,5] [7] [] t33726 = true := by
  decide +kernel
def t33725 : CertTree := (.branch false t64670 [(3,t64671),(5,t64672),(6,t64673),(8,t64674)])
theorem t33725_ok : checkTreeNode 11 72 8 [3,6,1,0,4,0,0,2,0,5] [] [] t33725 = true := by
  dsimp only [t33725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64670_ok,t64671_ok,t64672_ok,t64673_ok,t64674_ok]
  decide +kernel
def t33724 : CertTree := (.conflictDup 4 6 7 9)
theorem t33724_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,2,7,6] [] [] t33724 = true := by
  decide +kernel
def t33723 : CertTree := (.conflictDup 4 6 6 8)
theorem t33723_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,7,2,0,6] [] [] t33723 = true := by
  decide +kernel
def t33722 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33722_ok : checkTreeNode 11 72 8 [3,0,1,7,4,5,0,2,0,6] [] [] t33722 = true := by
  decide +kernel
def t33721 : CertTree := (.dual 9998 [(882,p 0x54a4a0a92730839468c41852082902),(294,p 0x1529282641cc20e5162906),(1177,p 0x264a50)] [])
theorem t33721_ok : checkTreeNode 11 72 8 [3,7,1,0,4,5,0,2,0,6] [] [] t33721 = true := by
  decide +kernel
def t33720 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33720_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,2,0,6] [7] [] t33720 = true := by
  decide +kernel
def t33719 : CertTree := (.branch false t64665 [(1,t64666),(3,t64667),(5,t64668),(7,t64669)])
theorem t33719_ok : checkTreeNode 11 72 8 [6,0,1,0,5,0,2,0,4,3] [] [] t33719 = true := by
  dsimp only [t33719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64665_ok,t64666_ok,t64667_ok,t64668_ok,t64669_ok]
  decide +kernel
def t33718 : CertTree := (.advance 5 7 t64664)
theorem t33718_ok : checkTreeNode 11 72 8 [5,0,1,0,0,6,2,0,4,3] [] [] t33718 = true := by
  dsimp only [t33718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64664_ok]
  decide +kernel
def t33717 : CertTree := (.branch false t64659 [(1,t64660),(3,t64661),(5,t64662),(7,t64663)])
theorem t33717_ok : checkTreeNode 11 72 8 [5,0,1,0,6,0,2,0,4,3] [] [] t33717 = true := by
  dsimp only [t33717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64659_ok,t64660_ok,t64661_ok,t64662_ok,t64663_ok]
  decide +kernel
def t14844 : CertTree := (.branch false t33752 [(1,t33753),(3,t33754),(4,t33755),(5,t33756),(6,t33757)])
theorem t14844_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,0,2,4,5] [] [] t14844 = true := by
  dsimp only [t14844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33752_ok,t33753_ok,t33754_ok,t33755_ok,t33756_ok,t33757_ok]
  decide +kernel
def t14843 : CertTree := (.branch false t33747 [(1,t33748),(3,t33749),(4,t33750),(6,t33751)])
theorem t14843_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,2,6,5] [] [] t14843 = true := by
  dsimp only [t14843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33747_ok,t33748_ok,t33749_ok,t33750_ok,t33751_ok]
  decide +kernel
def t14842 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14842_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,6,2,0,5] [] [] t14842 = true := by
  decide +kernel
def t14841 : CertTree := (.branch false t33742 [(1,t33743),(3,t33744),(6,t33745),(8,t33746)])
theorem t14841_ok : checkTreeNode 11 72 7 [3,0,1,0,6,4,0,2,0,5] [] [] t14841 = true := by
  dsimp only [t14841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33742_ok,t33743_ok,t33744_ok,t33745_ok,t33746_ok]
  decide +kernel
def t14840 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14840_ok : checkTreeNode 11 72 7 [3,0,1,6,0,4,0,2,0,5] [] [] t14840 = true := by
  decide +kernel
def t14839 : CertTree := (.advance 1 3 t33741)
theorem t14839_ok : checkTreeNode 11 72 7 [3,6,1,0,0,4,0,2,0,5] [] [] t14839 = true := by
  dsimp only [t14839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33741_ok]
  decide +kernel
def t14838 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14838_ok : checkTreeNode 11 72 7 [3,0,1,0,0,4,0,2,0,5] [6] [] t14838 = true := by
  decide +kernel
def t14837 : CertTree := (.branch false t33736 [(1,t33737),(3,t33738),(6,t33739),(8,t33740)])
theorem t14837_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,2,0,6] [] [] t14837 = true := by
  dsimp only [t14837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33736_ok,t33737_ok,t33738_ok,t33739_ok,t33740_ok]
  decide +kernel
def t14836 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14836_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,2,6,0] [] [] t14836 = true := by
  decide +kernel
def t14835 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t14835_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,6,2,0,0] [] [] t14835 = true := by
  decide +kernel
def t14834 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t14834_ok : checkTreeNode 11 72 7 [3,0,1,6,5,4,0,2,0,0] [] [] t14834 = true := by
  decide +kernel
def t14833 : CertTree := (.conflictDup 0 2 4 6)
theorem t14833_ok : checkTreeNode 11 72 7 [3,6,1,0,5,4,0,2,0,0] [] [] t14833 = true := by
  decide +kernel
def t14832 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t14832_ok : checkTreeNode 11 72 7 [3,0,1,0,5,4,0,2,0,0] [6] [] t14832 = true := by
  decide +kernel
def t14831 : CertTree := (.branch false t33731 [(1,t33732),(3,t33733),(5,t33734),(6,t33735)])
theorem t14831_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,2,6,5] [] [] t14831 = true := by
  dsimp only [t14831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33731_ok,t33732_ok,t33733_ok,t33734_ok,t33735_ok]
  decide +kernel
def t14830 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14830_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,6,2,0,5] [] [] t14830 = true := by
  decide +kernel
def t14829 : CertTree := (.branch false t33726 [(1,t33727),(3,t33728),(6,t33729),(8,t33730)])
theorem t14829_ok : checkTreeNode 11 72 7 [3,0,1,0,4,6,0,2,0,5] [] [] t14829 = true := by
  dsimp only [t14829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33726_ok,t33727_ok,t33728_ok,t33729_ok,t33730_ok]
  decide +kernel
def t14828 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14828_ok : checkTreeNode 11 72 7 [3,0,1,6,4,0,0,2,0,5] [] [] t14828 = true := by
  decide +kernel
def t14827 : CertTree := (.advance 1 3 t33725)
theorem t14827_ok : checkTreeNode 11 72 7 [3,6,1,0,4,0,0,2,0,5] [] [] t14827 = true := by
  dsimp only [t14827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33725_ok]
  decide +kernel
def t14826 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14826_ok : checkTreeNode 11 72 7 [3,0,1,0,4,0,0,2,0,5] [6] [] t14826 = true := by
  decide +kernel
def t14825 : CertTree := (.branch false t33720 [(1,t33721),(3,t33722),(6,t33723),(8,t33724)])
theorem t14825_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,2,0,6] [] [] t14825 = true := by
  dsimp only [t14825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33720_ok,t33721_ok,t33722_ok,t33723_ok,t33724_ok]
  decide +kernel
def t14824 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14824_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,2,6,0] [] [] t14824 = true := by
  decide +kernel
def t14823 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t14823_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,6,2,0,0] [] [] t14823 = true := by
  decide +kernel
def t14822 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t14822_ok : checkTreeNode 11 72 7 [3,0,1,6,4,5,0,2,0,0] [] [] t14822 = true := by
  decide +kernel
def t14821 : CertTree := (.conflictDup 0 2 4 6)
theorem t14821_ok : checkTreeNode 11 72 7 [3,6,1,0,4,5,0,2,0,0] [] [] t14821 = true := by
  decide +kernel
def t14820 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t14820_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,2,0,0] [6] [] t14820 = true := by
  decide +kernel
def t14819 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14819_ok : checkTreeNode 11 72 7 [0,0,1,0,5,0,2,6,4,3] [] [] t14819 = true := by
  decide +kernel
def t14818 : CertTree := (.dual 10005 [(556,p 0x54a41c520c21051e3906349),(1111,p 0x26420e2106122106247),(4444,p 0x3)] [])
theorem t14818_ok : checkTreeNode 11 72 7 [0,0,1,0,5,6,2,0,4,3] [] [] t14818 = true := by
  decide +kernel
def t14817 : CertTree := (.conflictDup 2 4 8 10)
theorem t14817_ok : checkTreeNode 11 72 7 [0,0,1,6,5,0,2,0,4,3] [] [] t14817 = true := by
  decide +kernel
def t14816 : CertTree := (.conflictDup 1 3 8 10)
theorem t14816_ok : checkTreeNode 11 72 7 [0,6,1,0,5,0,2,0,4,3] [] [] t14816 = true := by
  decide +kernel
def t14815 : CertTree := (.advance 8 10 t33719)
theorem t14815_ok : checkTreeNode 11 72 7 [6,0,1,0,5,0,2,0,4,3] [] [] t14815 = true := by
  dsimp only [t14815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33719_ok]
  decide +kernel
def t14814 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14814_ok : checkTreeNode 11 72 7 [0,0,1,0,5,0,2,0,4,3] [6] [] t14814 = true := by
  decide +kernel
def t14813 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14813_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,2,6,4,3] [] [] t14813 = true := by
  decide +kernel
def t14812 : CertTree := (.advance 8 10 t33718)
theorem t14812_ok : checkTreeNode 11 72 7 [5,0,1,0,0,6,2,0,4,3] [] [] t14812 = true := by
  dsimp only [t14812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33718_ok]
  decide +kernel
def t14811 : CertTree := (.advance 8 10 t33717)
theorem t14811_ok : checkTreeNode 11 72 7 [5,0,1,0,6,0,2,0,4,3] [] [] t14811 = true := by
  dsimp only [t14811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33717_ok]
  decide +kernel
def t14810 : CertTree := (.conflictDup 2 4 8 10)
theorem t14810_ok : checkTreeNode 11 72 7 [5,0,1,6,0,0,2,0,4,3] [] [] t14810 = true := by
  decide +kernel
def t14809 : CertTree := (.conflictDup 1 3 8 10)
theorem t14809_ok : checkTreeNode 11 72 7 [5,6,1,0,0,0,2,0,4,3] [] [] t14809 = true := by
  decide +kernel
def t14808 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14808_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,2,0,4,3] [6] [] t14808 = true := by
  decide +kernel
def t4998 : CertTree := (.advance 7 9 t14844)
theorem t4998_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,2,4,5] [] [] t4998 = true := by
  dsimp only [t4998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14844_ok]
  decide +kernel
def t4997 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f1883162882),(2,p 0x2a5292294814a3913cd1483122082),(2,p 0x54a52452903cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4997_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,2,4,0] [] [] t4997 = true := by
  decide +kernel
def t4996 : CertTree := (.dual 20 [(2,p 0x2a529229482a49cc44d1883122082),(1,p 0xa94a48a52041ce34910830e1882),(1,p 0x54a524529034910830e1882)] [])
theorem t4996_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,2,4,0] [] [] t4996 = true := by
  decide +kernel
def t4995 : CertTree := (.dual 10001 [(1667,p 0x2a529229482688c628b14830e1882),(833,p 0x2a529229482268c628b14830e1882),(1667,p 0xa528318c)] [])
theorem t4995_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,2,4,0] [] [] t4995 = true := by
  decide +kernel
def t4994 : CertTree := (.conflictDup 2 4 7 9)
theorem t4994_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,2,4,0] [] [] t4994 = true := by
  decide +kernel
def t4993 : CertTree := (.conflictDup 1 3 7 9)
theorem t4993_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,2,4,0] [] [] t4993 = true := by
  decide +kernel
def t4992 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t4992_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,2,4,0] [5] [] t4992 = true := by
  decide +kernel
def t4991 : CertTree := (.branch false t14838 [(1,t14839),(3,t14840),(4,t14841),(6,t14842),(8,t14843)])
theorem t4991_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,2,0,5] [] [] t4991 = true := by
  dsimp only [t4991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14838_ok,t14839_ok,t14840_ok,t14841_ok,t14842_ok,t14843_ok]
  decide +kernel
def t4990 : CertTree := (.dual 20 [(2,p 0x2a529229482a49cc44d1883122082),(1,p 0xa94a48a52041ce34910830e1882),(1,p 0x54a524529034910830e1882)] [])
theorem t4990_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,2,5,0] [] [] t4990 = true := by
  decide +kernel
def t4989 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f1883162882),(2,p 0x1554a4a0524e3cd1483122082),(2,p 0x2aa94940d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t4989_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,5,2,0,0] [] [] t4989 = true := by
  decide +kernel
def t4988 : CertTree := (.branch false t14832 [(1,t14833),(3,t14834),(6,t14835),(8,t14836),(9,t14837)])
theorem t4988_ok : checkTreeNode 11 72 6 [3,0,1,0,5,4,0,2,0,0] [] [] t4988 = true := by
  dsimp only [t4988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14832_ok,t14833_ok,t14834_ok,t14835_ok,t14836_ok,t14837_ok]
  decide +kernel
def t4987 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t4987_ok : checkTreeNode 11 72 6 [3,0,1,5,0,4,0,2,0,0] [] [] t4987 = true := by
  decide +kernel
def t4986 : CertTree := (.dual 10001 [(91,p 0x2aa94941324e62268c41852082902),(1454,p 0x2aa94941120e61a58841842082102),(819,p 0xaaa52504483986922106),(181,p 0xaa64a501ce71a2108),(2728,p 0xa528294a)] [])
theorem t4986_ok : checkTreeNode 11 72 6 [3,5,1,0,0,4,0,2,0,0] [] [] t4986 = true := by
  decide +kernel
def t4985 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t4985_ok : checkTreeNode 11 72 6 [3,0,1,0,0,4,0,2,0,0] [5] [] t4985 = true := by
  decide +kernel
def t4984 : CertTree := (.branch false t14826 [(1,t14827),(3,t14828),(5,t14829),(6,t14830),(8,t14831)])
theorem t4984_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,2,0,5] [] [] t4984 = true := by
  dsimp only [t4984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14826_ok,t14827_ok,t14828_ok,t14829_ok,t14830_ok,t14831_ok]
  decide +kernel
def t4983 : CertTree := (.dual 10001 [(1667,p 0x2a529229482688c628b14830e1882),(833,p 0x2a529229482268c628b14830e1882),(1667,p 0xa528318c)] [])
theorem t4983_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,2,5,0] [] [] t4983 = true := by
  decide +kernel
def t4982 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4982_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,5,2,0,0] [] [] t4982 = true := by
  decide +kernel
def t4981 : CertTree := (.branch false t14820 [(1,t14821),(3,t14822),(6,t14823),(8,t14824),(9,t14825)])
theorem t4981_ok : checkTreeNode 11 72 6 [3,0,1,0,4,5,0,2,0,0] [] [] t4981 = true := by
  dsimp only [t4981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14820_ok,t14821_ok,t14822_ok,t14823_ok,t14824_ok,t14825_ok]
  decide +kernel
def t4980 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t4980_ok : checkTreeNode 11 72 6 [3,0,1,5,4,0,0,2,0,0] [] [] t4980 = true := by
  decide +kernel
def t4979 : CertTree := (.dual 16 [(1,p 0x2aa94941544831468c41852082902),(1,p 0xaaa525044d18c5162106),(3,p 0x2a99294113463142108),(6,p 0x5294)] [])
theorem t4979_ok : checkTreeNode 11 72 6 [3,5,1,0,4,0,0,2,0,0] [] [] t4979 = true := by
  decide +kernel
def t4978 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t4978_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,2,0,0] [5] [] t4978 = true := by
  decide +kernel
def t4977 : CertTree := (.conflictDup 6 8 8 10)
theorem t4977_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,2,5,4,3] [] [] t4977 = true := by
  decide +kernel
def t4976 : CertTree := (.conflictDup 5 7 8 10)
theorem t4976_ok : checkTreeNode 11 72 6 [0,0,1,0,0,5,2,0,4,3] [] [] t4976 = true := by
  decide +kernel
def t4975 : CertTree := (.branch false t14814 [(0,t14815),(1,t14816),(3,t14817),(5,t14818),(7,t14819)])
theorem t4975_ok : checkTreeNode 11 72 6 [0,0,1,0,5,0,2,0,4,3] [] [] t4975 = true := by
  dsimp only [t4975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14814_ok,t14815_ok,t14816_ok,t14817_ok,t14818_ok,t14819_ok]
  decide +kernel
def t4974 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t4974_ok : checkTreeNode 11 72 6 [0,0,1,5,0,0,2,0,4,3] [] [] t4974 = true := by
  decide +kernel
def t4973 : CertTree := (.dual 10003 [(1429,p 0xa9483913cb14830a4109),(1428,p 0x78a5283),(2857,p 0x3)] [])
theorem t4973_ok : checkTreeNode 11 72 6 [0,5,1,0,0,0,2,0,4,3] [] [] t4973 = true := by
  decide +kernel
def t4972 : CertTree := (.branch false t14808 [(1,t14809),(3,t14810),(4,t14811),(5,t14812),(7,t14813)])
theorem t4972_ok : checkTreeNode 11 72 6 [5,0,1,0,0,0,2,0,4,3] [] [] t4972 = true := by
  dsimp only [t4972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14808_ok,t14809_ok,t14810_ok,t14811_ok,t14812_ok,t14813_ok]
  decide +kernel
def t4971 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t4971_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,2,0,4,3] [5] [] t4971 = true := by
  decide +kernel
def t1294 : CertTree := (.branch false t4992 [(1,t4993),(3,t4994),(4,t4995),(5,t4996),(6,t4997),(9,t4998)])
theorem t1294_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,2,4,0] [] [] t1294 = true := by
  dsimp only [t1294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4992_ok,t4993_ok,t4994_ok,t4995_ok,t4996_ok,t4997_ok,t4998_ok]
  decide +kernel
def t1293 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t1293_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,4,2,0,0] [] [] t1293 = true := by
  decide +kernel
def t1292 : CertTree := (.branch false t4985 [(1,t4986),(3,t4987),(4,t4988),(6,t4989),(8,t4990),(9,t4991)])
theorem t1292_ok : checkTreeNode 11 72 5 [3,0,1,0,0,4,0,2,0,0] [] [] t1292 = true := by
  dsimp only [t1292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4985_ok,t4986_ok,t4987_ok,t4988_ok,t4989_ok,t4990_ok,t4991_ok]
  decide +kernel
def t1291 : CertTree := (.branch false t4978 [(1,t4979),(3,t4980),(5,t4981),(6,t4982),(8,t4983),(9,t4984)])
theorem t1291_ok : checkTreeNode 11 72 5 [3,0,1,0,4,0,0,2,0,0] [] [] t1291 = true := by
  dsimp only [t1291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4978_ok,t4979_ok,t4980_ok,t4981_ok,t4982_ok,t4983_ok,t4984_ok]
  decide +kernel
def t1290 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t1290_ok : checkTreeNode 11 72 5 [3,0,1,4,0,0,0,2,0,0] [] [] t1290 = true := by
  decide +kernel
def t1289 : CertTree := (.dual 10002 [(1429,p 0x55529282689a58a41842082102),(1428,p 0x5532528226962108),(2857,p 0x294a1a294a),(1429,p 0x5294)] [])
theorem t1289_ok : checkTreeNode 11 72 5 [3,4,1,0,0,0,0,2,0,0] [] [] t1289 = true := by
  decide +kernel
def t1288 : CertTree := (.dual 30 [(1,p 0xaaa525055544f1883162882),(2,p 0xaaa52505513cd1483122082),(2,p 0x2aa94940f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t1288_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,2,0,0] [4] [] t1288 = true := by
  decide +kernel
def t1287 : CertTree := (.branch false t4971 [(0,t4972),(1,t4973),(3,t4974),(4,t4975),(5,t4976),(7,t4977)])
theorem t1287_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,0,4,3] [] [] t1287 = true := by
  dsimp only [t1287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4971_ok,t4972_ok,t4973_ok,t4974_ok,t4975_ok,t4976_ok,t4977_ok]
  decide +kernel
end Pure11L72
