import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230286 : CertTree := (.conflictDup 0 4 6 10)
theorem t230286_ok : checkTreeNode 11 72 18 [5,2,6,17,1,9,11,3,12,4] [] [] t230286 = true := by
  decide +kernel
def t230285 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230285_ok : checkTreeNode 11 72 18 [5,2,6,0,1,9,11,3,12,4] [17] [] t230285 = true := by
  decide +kernel
def t229769 : CertTree := (.branch false t230285 [(3,t230286)])
theorem t229769_ok : checkTreeNode 11 72 17 [5,2,6,0,1,9,11,3,12,4] [] [] t229769 = true := by
  dsimp only [t229769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230285_ok,t230286_ok]
  decide +kernel
def t229768 : CertTree := (.conflictDup 1 6 6 10)
theorem t229768_ok : checkTreeNode 11 72 17 [4,2,13,10,1,7,16,3,9,5] [] [] t229768 = true := by
  decide +kernel
def t229767 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229767_ok : checkTreeNode 11 72 17 [4,2,13,10,1,7,0,3,9,5] [16] [] t229767 = true := by
  decide +kernel
def t228354 : CertTree := (.advance 8 10 t229769)
theorem t228354_ok : checkTreeNode 11 72 16 [5,2,6,0,1,9,11,3,12,4] [] [] t228354 = true := by
  dsimp only [t228354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229769_ok]
  decide +kernel
def t228353 : CertTree := (.branch false t229767 [(6,t229768)])
theorem t228353_ok : checkTreeNode 11 72 16 [4,2,13,10,1,7,0,3,9,5] [] [] t228353 = true := by
  dsimp only [t228353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229767_ok,t229768_ok]
  decide +kernel
def t228352 : CertTree := (.conflictDup 1 3 7 10)
theorem t228352_ok : checkTreeNode 11 72 16 [4,2,15,7,1,10,13,3,9,5] [] [] t228352 = true := by
  decide +kernel
def t228351 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228351_ok : checkTreeNode 11 72 16 [4,2,0,7,1,10,13,3,9,5] [15] [] t228351 = true := by
  decide +kernel
def t225516 : CertTree := (.advance 7 9 t228354)
theorem t225516_ok : checkTreeNode 11 72 15 [5,2,6,0,1,9,11,3,12,4] [] [] t225516 = true := by
  dsimp only [t225516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228354_ok]
  decide +kernel
def t225515 : CertTree := (.advance 1 3 t228353)
theorem t225515_ok : checkTreeNode 11 72 15 [4,2,13,10,1,7,0,3,9,5] [] [] t225515 = true := by
  dsimp only [t225515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228353_ok]
  decide +kernel
def t225514 : CertTree := (.branch false t228351 [(2,t228352)])
theorem t225514_ok : checkTreeNode 11 72 15 [4,2,0,7,1,10,13,3,9,5] [] [] t225514 = true := by
  dsimp only [t225514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228351_ok,t228352_ok]
  decide +kernel
def t219631 : CertTree := (.advance 6 8 t225516)
theorem t219631_ok : checkTreeNode 11 72 14 [5,2,6,0,1,9,11,3,12,4] [] [] t219631 = true := by
  dsimp only [t219631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225516_ok]
  decide +kernel
def t219630 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t219630_ok : checkTreeNode 11 72 14 [4,2,0,10,1,7,13,3,9,5] [] [] t219630 = true := by
  decide +kernel
def t219629 : CertTree := (.advance 8 10 t225515)
theorem t219629_ok : checkTreeNode 11 72 14 [4,2,13,10,1,7,0,3,9,5] [] [] t219629 = true := by
  dsimp only [t219629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225515_ok]
  decide +kernel
def t219628 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t219628_ok : checkTreeNode 11 72 14 [4,2,0,10,1,7,0,3,9,5] [13] [] t219628 = true := by
  decide +kernel
def t219627 : CertTree := (.advance 8 10 t225514)
theorem t219627_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,13,3,9,5] [] [] t219627 = true := by
  dsimp only [t219627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225514_ok]
  decide +kernel
def t219626 : CertTree := (.dual 7 [(1,p 0x4c839841ca)] [])
theorem t219626_ok : checkTreeNode 11 72 14 [4,2,13,7,1,10,0,3,9,5] [] [] t219626 = true := by
  decide +kernel
def t219625 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t219625_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,0,3,9,5] [13] [] t219625 = true := by
  decide +kernel
def t206537 : CertTree := (.conflictDup 6 8 8 10)
theorem t206537_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,12,3,11,4] [] [] t206537 = true := by
  decide +kernel
def t206536 : CertTree := (.conflictDup 2 4 7 10)
theorem t206536_ok : checkTreeNode 11 72 13 [5,2,6,12,1,9,0,3,11,4] [] [] t206536 = true := by
  decide +kernel
def t206535 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206535_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,0,3,11,4] [12] [] t206535 = true := by
  decide +kernel
def t206534 : CertTree := (.advance 0 3 t219631)
theorem t206534_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,11,3,12,4] [] [] t206534 = true := by
  dsimp only [t206534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219631_ok]
  decide +kernel
def t206533 : CertTree := (.conflictDup 1 4 5 7)
theorem t206533_ok : checkTreeNode 11 72 13 [5,2,6,12,1,9,11,3,0,4] [] [] t206533 = true := by
  decide +kernel
def t206532 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206532_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,11,3,0,4] [12] [] t206532 = true := by
  decide +kernel
def t206531 : CertTree := (.branch false t219628 [(2,t219629),(6,t219630)])
theorem t206531_ok : checkTreeNode 11 72 13 [4,2,0,10,1,7,0,3,9,5] [] [] t206531 = true := by
  dsimp only [t206531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219628_ok,t219629_ok,t219630_ok]
  decide +kernel
def t206530 : CertTree := (.branch false t219625 [(2,t219626),(6,t219627)])
theorem t206530_ok : checkTreeNode 11 72 13 [4,2,0,7,1,10,0,3,9,5] [] [] t206530 = true := by
  dsimp only [t206530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219625_ok,t219626_ok,t219627_ok]
  decide +kernel
def t181856 : CertTree := (.branch false t206535 [(3,t206536),(6,t206537)])
theorem t181856_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,0,3,11,4] [] [] t181856 = true := by
  dsimp only [t181856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206535_ok,t206536_ok,t206537_ok]
  decide +kernel
def t181855 : CertTree := (.branch false t206532 [(3,t206533),(8,t206534)])
theorem t181855_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,11,3,0,4] [] [] t181855 = true := by
  dsimp only [t181855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206532_ok,t206533_ok,t206534_ok]
  decide +kernel
def t181854 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t181854_ok : checkTreeNode 11 72 12 [5,2,6,11,1,9,0,3,0,4] [] [] t181854 = true := by
  decide +kernel
def t181853 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t181853_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,0,3,0,4] [11] [] t181853 = true := by
  decide +kernel
def t181852 : CertTree := (.advance 7 9 t206531)
theorem t181852_ok : checkTreeNode 11 72 12 [4,2,0,10,1,7,0,3,9,5] [] [] t181852 = true := by
  dsimp only [t181852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206531_ok]
  decide +kernel
def t181851 : CertTree := (.conflictDup 4 6 7 9)
theorem t181851_ok : checkTreeNode 11 72 12 [4,2,0,7,1,11,10,3,9,5] [] [] t181851 = true := by
  decide +kernel
def t181850 : CertTree := (.conflictDup 0 3 7 10)
theorem t181850_ok : checkTreeNode 11 72 12 [4,2,11,7,1,0,10,3,9,5] [] [] t181850 = true := by
  decide +kernel
def t181849 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181849_ok : checkTreeNode 11 72 12 [4,2,0,7,1,0,10,3,9,5] [11] [] t181849 = true := by
  decide +kernel
def t181848 : CertTree := (.advance 7 9 t206530)
theorem t181848_ok : checkTreeNode 11 72 12 [4,2,0,7,1,10,0,3,9,5] [] [] t181848 = true := by
  dsimp only [t181848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206530_ok]
  decide +kernel
def t148506 : CertTree := (.branch false t181853 [(3,t181854),(6,t181855),(8,t181856)])
theorem t148506_ok : checkTreeNode 11 72 11 [5,2,6,0,1,9,0,3,0,4] [] [] t148506 = true := by
  dsimp only [t148506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181853_ok,t181854_ok,t181855_ok,t181856_ok]
  decide +kernel
def t148505 : CertTree := (.conflictDup 5 7 7 10)
theorem t148505_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,10,3,9,5] [] [] t148505 = true := by
  decide +kernel
def t148504 : CertTree := (.advance 3 5 t181852)
theorem t148504_ok : checkTreeNode 11 72 11 [4,2,0,10,1,7,0,3,9,5] [] [] t148504 = true := by
  dsimp only [t148504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181852_ok]
  decide +kernel
def t148503 : CertTree := (.conflictDup 1 3 7 9)
theorem t148503_ok : checkTreeNode 11 72 11 [4,2,10,0,1,7,0,3,9,5] [] [] t148503 = true := by
  decide +kernel
def t148502 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148502_ok : checkTreeNode 11 72 11 [4,2,0,0,1,7,0,3,9,5] [10] [] t148502 = true := by
  decide +kernel
def t148501 : CertTree := (.conflictDup 0 3 8 10)
theorem t148501_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,0,3,10,5] [] [] t148501 = true := by
  decide +kernel
def t148500 : CertTree := (.dual 9998 [(571,p 0x2a5250292714930a49478c41862083102),(858,p 0x54a4a03108),(285,p 0x5252),(286,p 0x4a52)] [])
theorem t148500_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,10,3,0,5] [] [] t148500 = true := by
  decide +kernel
def t148499 : CertTree := (.conflictDup 1 3 3 5)
theorem t148499_ok : checkTreeNode 11 72 11 [4,2,9,10,1,7,0,3,0,5] [] [] t148499 = true := by
  decide +kernel
def t148498 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148498_ok : checkTreeNode 11 72 11 [4,2,9,0,1,7,0,3,0,5] [10] [] t148498 = true := by
  decide +kernel
def t148497 : CertTree := (.branch false t181849 [(2,t181850),(5,t181851)])
theorem t148497_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,10,3,9,5] [] [] t148497 = true := by
  dsimp only [t148497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181849_ok,t181850_ok,t181851_ok]
  decide +kernel
def t148496 : CertTree := (.advance 4 6 t181848)
theorem t148496_ok : checkTreeNode 11 72 11 [4,2,0,7,1,10,0,3,9,5] [] [] t148496 = true := by
  dsimp only [t148496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181848_ok]
  decide +kernel
def t148495 : CertTree := (.conflictDup 2 4 7 10)
theorem t148495_ok : checkTreeNode 11 72 11 [4,2,10,7,1,0,0,3,9,5] [] [] t148495 = true := by
  decide +kernel
def t148494 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148494_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,0,3,9,5] [10] [] t148494 = true := by
  decide +kernel
def t109187 : CertTree := (.conflictDup 0 3 8 10)
theorem t109187_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,0,3,9,4] [] [] t109187 = true := by
  decide +kernel
def t109186 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t109186_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,9,3,0,4] [] [] t109186 = true := by
  decide +kernel
def t109185 : CertTree := (.advance 4 6 t148506)
theorem t109185_ok : checkTreeNode 11 72 10 [5,2,6,0,1,9,0,3,0,4] [] [] t109185 = true := by
  dsimp only [t109185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148506_ok]
  decide +kernel
def t109184 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109184_ok : checkTreeNode 11 72 10 [5,2,6,9,1,0,0,3,0,4] [] [] t109184 = true := by
  decide +kernel
def t109183 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109183_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,0,3,0,4] [9] [] t109183 = true := by
  decide +kernel
def t109182 : CertTree := (.conflictDup 5 7 7 10)
theorem t109182_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,7,3,8,5] [] [] t109182 = true := by
  decide +kernel
def t109181 : CertTree := (.conflictDup 3 5 6 8)
theorem t109181_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,7,3,8,5] [] [] t109181 = true := by
  decide +kernel
def t109180 : CertTree := (.conflictDup 1 3 7 9)
theorem t109180_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,7,3,8,5] [] [] t109180 = true := by
  decide +kernel
def t109179 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109179_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,7,3,8,5] [9] [] t109179 = true := by
  decide +kernel
def t109178 : CertTree := (.branch false t148502 [(2,t148503),(3,t148504),(6,t148505)])
theorem t109178_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,0,3,9,5] [] [] t109178 = true := by
  dsimp only [t109178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148502_ok,t148503_ok,t148504_ok,t148505_ok]
  decide +kernel
def t109177 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t109177_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,9,3,0,5] [] [] t109177 = true := by
  decide +kernel
def t109176 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109176_ok : checkTreeNode 11 72 10 [4,2,0,9,1,7,0,3,0,5] [] [] t109176 = true := by
  decide +kernel
def t109175 : CertTree := (.branch false t148498 [(3,t148499),(6,t148500),(8,t148501)])
theorem t109175_ok : checkTreeNode 11 72 10 [4,2,9,0,1,7,0,3,0,5] [] [] t109175 = true := by
  dsimp only [t109175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148498_ok,t148499_ok,t148500_ok,t148501_ok]
  decide +kernel
def t109174 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109174_ok : checkTreeNode 11 72 10 [4,2,0,0,1,7,0,3,0,5] [9] [] t109174 = true := by
  decide +kernel
def t109173 : CertTree := (.branch false t148494 [(2,t148495),(5,t148496),(6,t148497)])
theorem t109173_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,0,3,9,5] [] [] t109173 = true := by
  dsimp only [t109173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148494_ok,t148495_ok,t148496_ok,t148497_ok]
  decide +kernel
def t109172 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t109172_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,9,3,0,5] [] [] t109172 = true := by
  decide +kernel
def t109171 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t109171_ok : checkTreeNode 11 72 10 [4,2,0,7,1,9,0,3,0,5] [] [] t109171 = true := by
  decide +kernel
def t109170 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109170_ok : checkTreeNode 11 72 10 [4,2,9,7,1,0,0,3,0,5] [] [] t109170 = true := by
  decide +kernel
def t109169 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109169_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,0,3,0,5] [9] [] t109169 = true := by
  decide +kernel
def t69587 : CertTree := (.branch false t109183 [(3,t109184),(5,t109185),(6,t109186),(8,t109187)])
theorem t69587_ok : checkTreeNode 11 72 9 [5,2,6,0,1,0,0,3,0,4] [] [] t69587 = true := by
  dsimp only [t69587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109183_ok,t109184_ok,t109185_ok,t109186_ok,t109187_ok]
  decide +kernel
def t69586 : CertTree := (.branch false t109179 [(2,t109180),(3,t109181),(5,t109182)])
theorem t69586_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,3,8,5] [] [] t69586 = true := by
  dsimp only [t69586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109179_ok,t109180_ok,t109181_ok,t109182_ok]
  decide +kernel
def t69585 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t69585_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,7,3,0,5] [] [] t69585 = true := by
  decide +kernel
def t69584 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69584_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,7,3,0,5] [] [] t69584 = true := by
  decide +kernel
def t69583 : CertTree := (.conflictDup 1 3 6 8)
theorem t69583_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,7,3,0,5] [] [] t69583 = true := by
  decide +kernel
def t69582 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69582_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,7,3,0,5] [8] [] t69582 = true := by
  decide +kernel
def t69581 : CertTree := (.branch false t109174 [(2,t109175),(3,t109176),(6,t109177),(8,t109178)])
theorem t69581_ok : checkTreeNode 11 72 9 [4,2,0,0,1,7,0,3,0,5] [] [] t69581 = true := by
  dsimp only [t69581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109174_ok,t109175_ok,t109176_ok,t109177_ok,t109178_ok]
  decide +kernel
def t69580 : CertTree := (.branch false t109169 [(2,t109170),(5,t109171),(6,t109172),(8,t109173)])
theorem t69580_ok : checkTreeNode 11 72 9 [4,2,0,7,1,0,0,3,0,5] [] [] t69580 = true := by
  dsimp only [t69580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109169_ok,t109170_ok,t109171_ok,t109172_ok,t109173_ok]
  decide +kernel
def t69579 : CertTree := (.conflictDup 0 3 8 10)
theorem t69579_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,0,3,8,5] [] [] t69579 = true := by
  decide +kernel
def t69578 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t69578_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,8,3,0,5] [] [] t69578 = true := by
  decide +kernel
def t69577 : CertTree := (.conflictDup 1 3 4 6)
theorem t69577_ok : checkTreeNode 11 72 9 [4,2,7,0,1,8,0,3,0,5] [] [] t69577 = true := by
  decide +kernel
def t69576 : CertTree := (.conflictDup 1 3 3 5)
theorem t69576_ok : checkTreeNode 11 72 9 [4,2,7,8,1,0,0,3,0,5] [] [] t69576 = true := by
  decide +kernel
def t69575 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69575_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,0,3,0,5] [8] [] t69575 = true := by
  decide +kernel
def t37702 : CertTree := (.advance 1 3 t69587)
theorem t37702_ok : checkTreeNode 11 72 8 [5,2,6,0,1,0,0,3,0,4] [] [] t37702 = true := by
  dsimp only [t37702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69587_ok]
  decide +kernel
def t37701 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37701_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,3,7,5] [] [] t37701 = true := by
  decide +kernel
def t37700 : CertTree := (.branch false t69582 [(2,t69583),(3,t69584),(5,t69585),(8,t69586)])
theorem t37700_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,7,3,0,5] [] [] t37700 = true := by
  dsimp only [t37700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69582_ok,t69583_ok,t69584_ok,t69585_ok,t69586_ok]
  decide +kernel
def t37699 : CertTree := (.advance 4 6 t69581)
theorem t37699_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,0,3,0,5] [] [] t37699 = true := by
  dsimp only [t37699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69581_ok]
  decide +kernel
def t37698 : CertTree := (.advance 3 5 t69580)
theorem t37698_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,0,3,0,5] [] [] t37698 = true := by
  dsimp only [t37698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69580_ok]
  decide +kernel
def t37697 : CertTree := (.branch false t69575 [(3,t69576),(5,t69577),(6,t69578),(8,t69579)])
theorem t37697_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,0,3,0,5] [] [] t37697 = true := by
  dsimp only [t37697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69575_ok,t69576_ok,t69577_ok,t69578_ok,t69579_ok]
  decide +kernel
def t37696 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t37696_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,0,3,0,5] [7] [] t37696 = true := by
  decide +kernel
def t17707 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t17707_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,0,3,6,4] [] [] t17707 = true := by
  decide +kernel
def t17706 : CertTree := (.dual 9999 [(1304,p 0xa94940a49c890628d2c518818c2),(435,p 0x54a4a04a4e34631458e18c4)] [])
theorem t17706_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,6,3,0,4] [] [] t17706 = true := by
  decide +kernel
def t17705 : CertTree := (.conflictDup 0 2 4 6)
theorem t17705_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,0,3,0,4] [] [] t17705 = true := by
  decide +kernel
def t17704 : CertTree := (.conflictDup 0 2 3 5)
theorem t17704_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,0,3,0,4] [] [] t17704 = true := by
  decide +kernel
def t17703 : CertTree := (.advance 0 2 t37702)
theorem t17703_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,0,3,0,4] [] [] t17703 = true := by
  dsimp only [t17703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37702_ok]
  decide +kernel
def t17702 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17702_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,0,3,0,4] [6] [] t17702 = true := by
  decide +kernel
def t17701 : CertTree := (.branch false t37696 [(2,t37697),(3,t37698),(5,t37699),(6,t37700),(8,t37701)])
theorem t17701_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,0,3,0,5] [] [] t17701 = true := by
  dsimp only [t17701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37696_ok,t37697_ok,t37698_ok,t37699_ok,t37700_ok,t37701_ok]
  decide +kernel
def t6292 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t6292_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,3,5,4] [] [] t6292 = true := by
  decide +kernel
def t6291 : CertTree := (.dual 10000 [(667,p 0x15292814939320c51e58a3109),(666,p 0x15292814939120c51658a3107),(1334,p 0x129485),(1333,p 0x5)] [])
theorem t6291_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,5,3,0,4] [] [] t6291 = true := by
  decide +kernel
def t6290 : CertTree := (.dual 9999 [(769,p 0x1529282a51cc28e51e68c310d),(385,p 0x5494a03863105),(1154,p 0x129483),(3461,p 0x3)] [])
theorem t6290_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,0,3,0,4] [] [] t6290 = true := by
  decide +kernel
def t6289 : CertTree := (.dual 20 [(1,p 0x1529282aa90628831068c310b),(1,p 0x1529282a88e628731058a310b),(6,p 0x129483),(4,p 0x3)] [])
theorem t6289_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,0,3,0,4] [] [] t6289 = true := by
  decide +kernel
def t6288 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t6288_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,0,3,0,4] [] [] t6288 = true := by
  decide +kernel
def t6287 : CertTree := (.branch false t17702 [(2,t17703),(3,t17704),(5,t17705),(6,t17706),(8,t17707)])
theorem t6287_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,0,3,0,4] [] [] t6287 = true := by
  dsimp only [t6287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17702_ok,t17703_ok,t17704_ok,t17705_ok,t17706_ok,t17707_ok]
  decide +kernel
def t6286 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6286_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,3,0,4] [5] [] t6286 = true := by
  decide +kernel
def t6285 : CertTree := (.advance 0 2 t17701)
theorem t6285_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,3,0,5] [] [] t6285 = true := by
  dsimp only [t6285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17701_ok]
  decide +kernel
def t6284 : CertTree := (.dual 10003 [(213,p 0x2a529229482a992628f34618828c2),(213,p 0x2a529229482a992628d2c518828c2),(212,p 0x2a529229482268c628b1c318818c2),(2553,p 0x15294914a41134631458e18c4)] [])
theorem t6284_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,3,5,0] [] [] t6284 = true := by
  decide +kernel
def t6283 : CertTree := (.dual 10000 [(667,p 0x2aa94940a49c992628f2c518828c2),(333,p 0x2aa94940a49c890628b2c518828c2),(333,p 0x2aa94940949c78e628b1c318818c2),(1000,p 0x2a4a52),(4000,p 0x5294)] [])
theorem t6283_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,5,3,0,0] [] [] t6283 = true := by
  decide +kernel
def t6282 : CertTree := (.conflictDup 0 2 4 6)
theorem t6282_ok : checkTreeNode 11 72 6 [4,2,0,0,1,5,0,3,0,0] [] [] t6282 = true := by
  decide +kernel
def t6281 : CertTree := (.conflictDup 0 2 3 5)
theorem t6281_ok : checkTreeNode 11 72 6 [4,2,0,5,1,0,0,3,0,0] [] [] t6281 = true := by
  decide +kernel
def t6280 : CertTree := (.dual 10000 [(909,p 0x2aa94941544831468a41852082902),(909,p 0x2aa9294113463142908),(909,p 0x154c94a079a318a),(3637,p 0x5294)] [])
theorem t6280_ok : checkTreeNode 11 72 6 [4,2,5,0,1,0,0,3,0,0] [] [] t6280 = true := by
  decide +kernel
def t6279 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t6279_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,3,0,0] [5] [] t6279 = true := by
  decide +kernel
def t1756 : CertTree := (.branch false t6286 [(0,t6287),(2,t6288),(3,t6289),(5,t6290),(6,t6291),(8,t6292)])
theorem t1756_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,3,0,4] [] [] t1756 = true := by
  dsimp only [t1756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6286_ok,t6287_ok,t6288_ok,t6289_ok,t6290_ok,t6291_ok,t6292_ok]
  decide +kernel
def t1755 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1755_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,3,4,0] [] [] t1755 = true := by
  decide +kernel
def t1754 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t1754_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,4,3,0,0] [] [] t1754 = true := by
  decide +kernel
def t1753 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52268c310d),(715,p 0x154c94a03863105),(1428,p 0xa929485),(1429,p 0x14a503)] [])
theorem t1753_ok : checkTreeNode 11 72 5 [0,2,0,0,1,4,0,3,0,0] [] [] t1753 = true := by
  decide +kernel
def t1752 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1752_ok : checkTreeNode 11 72 5 [0,2,0,4,1,0,0,3,0,0] [] [] t1752 = true := by
  decide +kernel
def t1751 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t1751_ok : checkTreeNode 11 72 5 [0,2,4,0,1,0,0,3,0,0] [] [] t1751 = true := by
  decide +kernel
def t1750 : CertTree := (.branch false t6279 [(2,t6280),(3,t6281),(5,t6282),(6,t6283),(8,t6284),(9,t6285)])
theorem t1750_ok : checkTreeNode 11 72 5 [4,2,0,0,1,0,0,3,0,0] [] [] t1750 = true := by
  dsimp only [t1750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6279_ok,t6280_ok,t6281_ok,t6282_ok,t6283_ok,t6284_ok,t6285_ok]
  decide +kernel
def t1749 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e68a310b),(2,p 0xaaa52505511cc51a5883109),(2,p 0xaaa52503cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t1749_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,3,0,0] [4] [] t1749 = true := by
  decide +kernel
def t335 : CertTree := (.branch false t1749 [(0,t1750),(2,t1751),(3,t1752),(5,t1753),(6,t1754),(8,t1755),(9,t1756)])
theorem t335_ok : checkTreeNode 11 72 4 [0,2,0,0,1,0,0,3,0,0] [] [] t335 = true := by
  dsimp only [t335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1749_ok,t1750_ok,t1751_ok,t1752_ok,t1753_ok,t1754_ok,t1755_ok,t1756_ok]
  decide +kernel
end Pure11L72
