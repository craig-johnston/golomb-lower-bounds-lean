import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230231 : CertTree := (.conflictDup 3 5 7 9)
theorem t230231_ok : checkTreeNode 11 72 18 [3,10,1,17,4,5,7,15,6,2] [] [] t230231 = true := by
  decide +kernel
def t230230 : CertTree := (.dual 12 [(1,p 0x78e41852082902)] [])
theorem t230230_ok : checkTreeNode 11 72 18 [3,10,1,0,4,5,7,15,6,2] [17] [] t230230 = true := by
  decide +kernel
def t229606 : CertTree := (.branch false t230230 [(3,t230231)])
theorem t229606_ok : checkTreeNode 11 72 17 [3,10,1,0,4,5,7,15,6,2] [] [] t229606 = true := by
  dsimp only [t229606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230230_ok,t230231_ok]
  decide +kernel
def t228009 : CertTree := (.advance 4 7 t229606)
theorem t228009_ok : checkTreeNode 11 72 16 [3,10,1,0,4,5,7,15,6,2] [] [] t228009 = true := by
  dsimp only [t228009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229606_ok]
  decide +kernel
def t228008 : CertTree := (.conflictDup 2 4 4 7)
theorem t228008_ok : checkTreeNode 11 72 16 [3,10,1,15,4,5,7,0,6,2] [] [] t228008 = true := by
  decide +kernel
def t228007 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t228007_ok : checkTreeNode 11 72 16 [3,10,1,0,4,5,7,0,6,2] [15] [] t228007 = true := by
  decide +kernel
def t228006 : CertTree := (.conflictDup 2 5 7 10)
theorem t228006_ok : checkTreeNode 11 72 16 [3,5,1,15,4,10,12,7,11,2] [] [] t228006 = true := by
  decide +kernel
def t228005 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t228005_ok : checkTreeNode 11 72 16 [3,5,1,0,4,10,12,7,11,2] [15] [] t228005 = true := by
  decide +kernel
def t228004 : CertTree := (.conflictDup 1 5 7 10)
theorem t228004_ok : checkTreeNode 11 72 16 [3,5,1,15,4,10,7,12,11,2] [] [] t228004 = true := by
  decide +kernel
def t228003 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228003_ok : checkTreeNode 11 72 16 [3,5,1,0,4,10,7,12,11,2] [15] [] t228003 = true := by
  decide +kernel
def t227999 : CertTree := (.conflictDup 0 4 6 9)
theorem t227999_ok : checkTreeNode 11 72 16 [3,10,1,8,0,7,5,15,2,4] [] [] t227999 = true := by
  decide +kernel
def t227998 : CertTree := (.conflictDup 0 4 4 6)
theorem t227998_ok : checkTreeNode 11 72 16 [3,10,1,8,15,7,5,0,2,4] [] [] t227998 = true := by
  decide +kernel
def t227997 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t227997_ok : checkTreeNode 11 72 16 [3,10,1,8,0,7,5,0,2,4] [15] [] t227997 = true := by
  decide +kernel
def t224881 : CertTree := (.branch false t228007 [(3,t228008),(7,t228009)])
theorem t224881_ok : checkTreeNode 11 72 15 [3,10,1,0,4,5,7,0,6,2] [] [] t224881 = true := by
  dsimp only [t224881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228007_ok,t228008_ok,t228009_ok]
  decide +kernel
def t224880 : CertTree := (.conflictDup 2 5 7 10)
theorem t224880_ok : checkTreeNode 11 72 15 [3,5,1,14,4,11,13,7,10,2] [] [] t224880 = true := by
  decide +kernel
def t224879 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224879_ok : checkTreeNode 11 72 15 [3,5,1,0,4,11,13,7,10,2] [14] [] t224879 = true := by
  decide +kernel
def t224878 : CertTree := (.conflictDup 1 4 7 10)
theorem t224878_ok : checkTreeNode 11 72 15 [3,5,1,14,4,12,10,7,11,2] [] [] t224878 = true := by
  decide +kernel
def t224877 : CertTree := (.dual 11 [(1,p 0x78c41852082902)] [])
theorem t224877_ok : checkTreeNode 11 72 15 [3,5,1,0,4,12,10,7,11,2] [14] [] t224877 = true := by
  decide +kernel
def t224876 : CertTree := (.branch false t228005 [(3,t228006)])
theorem t224876_ok : checkTreeNode 11 72 15 [3,5,1,0,4,10,12,7,11,2] [] [] t224876 = true := by
  dsimp only [t224876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228005_ok,t228006_ok]
  decide +kernel
def t224875 : CertTree := (.conflictDup 0 4 7 10)
theorem t224875_ok : checkTreeNode 11 72 15 [3,5,1,14,4,13,7,11,10,2] [] [] t224875 = true := by
  decide +kernel
def t224874 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224874_ok : checkTreeNode 11 72 15 [3,5,1,0,4,13,7,11,10,2] [14] [] t224874 = true := by
  decide +kernel
def t224873 : CertTree := (.conflictDup 0 4 7 9)
theorem t224873_ok : checkTreeNode 11 72 15 [3,5,1,14,4,11,7,13,10,2] [] [] t224873 = true := by
  decide +kernel
def t224872 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224872_ok : checkTreeNode 11 72 15 [3,5,1,0,4,11,7,13,10,2] [14] [] t224872 = true := by
  decide +kernel
def t224871 : CertTree := (.branch false t228003 [(3,t228004)])
theorem t224871_ok : checkTreeNode 11 72 15 [3,5,1,0,4,10,7,12,11,2] [] [] t224871 = true := by
  dsimp only [t224871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228003_ok,t228004_ok]
  decide +kernel
def t224859 : CertTree := (.branch false t227997 [(4,t227998),(7,t227999)])
theorem t224859_ok : checkTreeNode 11 72 15 [3,10,1,8,0,7,5,0,2,4] [] [] t224859 = true := by
  dsimp only [t224859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227997_ok,t227998_ok,t227999_ok]
  decide +kernel
def t224858 : CertTree := (.conflictDup 2 4 7 9)
theorem t224858_ok : checkTreeNode 11 72 15 [3,7,1,14,9,12,5,13,2,4] [] [] t224858 = true := by
  decide +kernel
def t224857 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224857_ok : checkTreeNode 11 72 15 [3,7,1,0,9,12,5,13,2,4] [14] [] t224857 = true := by
  decide +kernel
def t217959 : CertTree := (.advance 0 3 t224881)
theorem t217959_ok : checkTreeNode 11 72 14 [3,10,1,0,4,5,7,0,6,2] [] [] t217959 = true := by
  dsimp only [t217959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224881_ok]
  decide +kernel
def t217958 : CertTree := (.conflictDup 5 7 7 9)
theorem t217958_ok : checkTreeNode 11 72 14 [3,7,1,0,4,5,13,6,12,2] [] [] t217958 = true := by
  decide +kernel
def t217957 : CertTree := (.conflictDup 2 4 8 10)
theorem t217957_ok : checkTreeNode 11 72 14 [3,7,1,13,4,5,0,6,12,2] [] [] t217957 = true := by
  decide +kernel
def t217956 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t217956_ok : checkTreeNode 11 72 14 [3,7,1,0,4,5,0,6,12,2] [13] [] t217956 = true := by
  decide +kernel
def t217955 : CertTree := (.conflictDup 4 7 7 10)
theorem t217955_ok : checkTreeNode 11 72 14 [3,7,1,0,4,5,12,6,13,2] [] [] t217955 = true := by
  decide +kernel
def t217954 : CertTree := (.conflictDup 2 5 6 8)
theorem t217954_ok : checkTreeNode 11 72 14 [3,7,1,13,4,5,12,6,0,2] [] [] t217954 = true := by
  decide +kernel
def t217953 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217953_ok : checkTreeNode 11 72 14 [3,7,1,0,4,5,12,6,0,2] [13] [] t217953 = true := by
  decide +kernel
def t217952 : CertTree := (.conflictDup 4 6 7 9)
theorem t217952_ok : checkTreeNode 11 72 14 [3,5,1,0,4,13,11,7,10,2] [] [] t217952 = true := by
  decide +kernel
def t217951 : CertTree := (.conflictDup 1 4 7 10)
theorem t217951_ok : checkTreeNode 11 72 14 [3,5,1,13,4,0,11,7,10,2] [] [] t217951 = true := by
  decide +kernel
def t217950 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217950_ok : checkTreeNode 11 72 14 [3,5,1,0,4,0,11,7,10,2] [13] [] t217950 = true := by
  decide +kernel
def t217949 : CertTree := (.branch false t224879 [(3,t224880)])
theorem t217949_ok : checkTreeNode 11 72 14 [3,5,1,0,4,11,13,7,10,2] [] [] t217949 = true := by
  dsimp only [t217949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224879_ok,t224880_ok]
  decide +kernel
def t217948 : CertTree := (.conflictDup 1 4 7 10)
theorem t217948_ok : checkTreeNode 11 72 14 [3,5,1,13,4,11,0,7,10,2] [] [] t217948 = true := by
  decide +kernel
def t217947 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t217947_ok : checkTreeNode 11 72 14 [3,5,1,0,4,11,0,7,10,2] [13] [] t217947 = true := by
  decide +kernel
def t217946 : CertTree := (.branch false t224877 [(3,t224878)])
theorem t217946_ok : checkTreeNode 11 72 14 [3,5,1,0,4,12,10,7,11,2] [] [] t217946 = true := by
  dsimp only [t217946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224877_ok,t224878_ok]
  decide +kernel
def t217945 : CertTree := (.advance 4 6 t224876)
theorem t217945_ok : checkTreeNode 11 72 14 [3,5,1,0,4,10,12,7,11,2] [] [] t217945 = true := by
  dsimp only [t217945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224876_ok]
  decide +kernel
def t217944 : CertTree := (.branch false t224874 [(3,t224875)])
theorem t217944_ok : checkTreeNode 11 72 14 [3,5,1,0,4,13,7,11,10,2] [] [] t217944 = true := by
  dsimp only [t217944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224874_ok,t224875_ok]
  decide +kernel
def t217943 : CertTree := (.conflictDup 1 5 7 10)
theorem t217943_ok : checkTreeNode 11 72 14 [3,5,1,13,4,0,7,11,10,2] [] [] t217943 = true := by
  decide +kernel
def t217942 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217942_ok : checkTreeNode 11 72 14 [3,5,1,0,4,0,7,11,10,2] [13] [] t217942 = true := by
  decide +kernel
def t217941 : CertTree := (.branch false t224872 [(3,t224873)])
theorem t217941_ok : checkTreeNode 11 72 14 [3,5,1,0,4,11,7,13,10,2] [] [] t217941 = true := by
  dsimp only [t217941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224872_ok,t224873_ok]
  decide +kernel
def t217940 : CertTree := (.conflictDup 2 5 5 7)
theorem t217940_ok : checkTreeNode 11 72 14 [3,5,1,13,4,11,7,0,10,2] [] [] t217940 = true := by
  decide +kernel
def t217939 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217939_ok : checkTreeNode 11 72 14 [3,5,1,0,4,11,7,0,10,2] [13] [] t217939 = true := by
  decide +kernel
def t217938 : CertTree := (.advance 4 6 t224871)
theorem t217938_ok : checkTreeNode 11 72 14 [3,5,1,0,4,10,7,12,11,2] [] [] t217938 = true := by
  dsimp only [t217938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224871_ok]
  decide +kernel
def t217900 : CertTree := (.conflictDup 4 6 6 9)
theorem t217900_ok : checkTreeNode 11 72 14 [3,0,1,9,12,8,13,5,2,4] [] [] t217900 = true := by
  decide +kernel
def t217899 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t217899_ok : checkTreeNode 11 72 14 [3,13,1,9,12,8,0,5,2,4] [] [] t217899 = true := by
  decide +kernel
def t217898 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217898_ok : checkTreeNode 11 72 14 [3,0,1,9,12,8,0,5,2,4] [13] [] t217898 = true := by
  decide +kernel
def t217897 : CertTree := (.advance 0 3 t224859)
theorem t217897_ok : checkTreeNode 11 72 14 [3,10,1,8,0,7,5,0,2,4] [] [] t217897 = true := by
  dsimp only [t217897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224859_ok]
  decide +kernel
def t217896 : CertTree := (.conflictDup 5 7 7 9)
theorem t217896_ok : checkTreeNode 11 72 14 [3,8,1,0,7,10,5,13,2,4] [] [] t217896 = true := by
  decide +kernel
def t217895 : CertTree := (.conflictDup 1 4 4 7)
theorem t217895_ok : checkTreeNode 11 72 14 [3,8,1,13,7,10,5,0,2,4] [] [] t217895 = true := by
  decide +kernel
def t217894 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217894_ok : checkTreeNode 11 72 14 [3,8,1,0,7,10,5,0,2,4] [13] [] t217894 = true := by
  decide +kernel
def t217893 : CertTree := (.branch false t224857 [(3,t224858)])
theorem t217893_ok : checkTreeNode 11 72 14 [3,7,1,0,9,12,5,13,2,4] [] [] t217893 = true := by
  dsimp only [t217893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224857_ok,t224858_ok]
  decide +kernel
def t217892 : CertTree := (.conflictDup 1 4 4 6)
theorem t217892_ok : checkTreeNode 11 72 14 [3,7,1,13,9,12,5,0,2,4] [] [] t217892 = true := by
  decide +kernel
def t217891 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217891_ok : checkTreeNode 11 72 14 [3,7,1,0,9,12,5,0,2,4] [13] [] t217891 = true := by
  decide +kernel
def t203596 : CertTree := (.advance 0 2 t217959)
theorem t203596_ok : checkTreeNode 11 72 13 [3,10,1,0,4,5,7,0,6,2] [] [] t203596 = true := by
  dsimp only [t203596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217959_ok]
  decide +kernel
def t203595 : CertTree := (.branch false t217956 [(3,t217957),(6,t217958)])
theorem t203595_ok : checkTreeNode 11 72 13 [3,7,1,0,4,5,0,6,12,2] [] [] t203595 = true := by
  dsimp only [t203595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217956_ok,t217957_ok,t217958_ok]
  decide +kernel
def t203594 : CertTree := (.branch false t217953 [(3,t217954),(8,t217955)])
theorem t203594_ok : checkTreeNode 11 72 13 [3,7,1,0,4,5,12,6,0,2] [] [] t203594 = true := by
  dsimp only [t203594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217953_ok,t217954_ok,t217955_ok]
  decide +kernel
def t203593 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203593_ok : checkTreeNode 11 72 13 [3,7,1,12,4,5,0,6,0,2] [] [] t203593 = true := by
  decide +kernel
def t203592 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t203592_ok : checkTreeNode 11 72 13 [3,7,1,0,4,5,0,6,0,2] [12] [] t203592 = true := by
  decide +kernel
def t203591 : CertTree := (.branch false t217950 [(3,t217951),(5,t217952)])
theorem t203591_ok : checkTreeNode 11 72 13 [3,5,1,0,4,0,11,7,10,2] [] [] t203591 = true := by
  dsimp only [t203591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217950_ok,t217951_ok,t217952_ok]
  decide +kernel
def t203590 : CertTree := (.branch false t217947 [(3,t217948),(6,t217949)])
theorem t203590_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,0,7,10,2] [] [] t203590 = true := by
  dsimp only [t203590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217947_ok,t217948_ok,t217949_ok]
  decide +kernel
def t203589 : CertTree := (.advance 8 10 t217946)
theorem t203589_ok : checkTreeNode 11 72 13 [3,5,1,0,4,12,10,7,11,2] [] [] t203589 = true := by
  dsimp only [t203589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217946_ok]
  decide +kernel
def t203588 : CertTree := (.conflictDup 2 4 8 10)
theorem t203588_ok : checkTreeNode 11 72 13 [3,5,1,12,4,0,10,7,11,2] [] [] t203588 = true := by
  decide +kernel
def t203587 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203587_ok : checkTreeNode 11 72 13 [3,5,1,0,4,0,10,7,11,2] [12] [] t203587 = true := by
  decide +kernel
def t203586 : CertTree := (.conflictDup 5 7 7 10)
theorem t203586_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,10,7,12,2] [] [] t203586 = true := by
  decide +kernel
def t203585 : CertTree := (.conflictDup 2 5 6 8)
theorem t203585_ok : checkTreeNode 11 72 13 [3,5,1,12,4,11,10,7,0,2] [] [] t203585 = true := by
  decide +kernel
def t203584 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203584_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,10,7,0,2] [12] [] t203584 = true := by
  decide +kernel
def t203583 : CertTree := (.advance 8 10 t217945)
theorem t203583_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,12,7,11,2] [] [] t203583 = true := by
  dsimp only [t203583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217945_ok]
  decide +kernel
def t203582 : CertTree := (.conflictDup 2 4 8 10)
theorem t203582_ok : checkTreeNode 11 72 13 [3,5,1,12,4,10,0,7,11,2] [] [] t203582 = true := by
  decide +kernel
def t203581 : CertTree := (.dual 1 [(1,p 0x739c2106)] [])
theorem t203581_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,0,7,11,2] [12] [] t203581 = true := by
  decide +kernel
def t203580 : CertTree := (.conflictDup 4 6 8 10)
theorem t203580_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,11,7,12,2] [] [] t203580 = true := by
  decide +kernel
def t203579 : CertTree := (.conflictDup 1 4 6 8)
theorem t203579_ok : checkTreeNode 11 72 13 [3,5,1,12,4,10,11,7,0,2] [] [] t203579 = true := by
  decide +kernel
def t203578 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203578_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,11,7,0,2] [12] [] t203578 = true := by
  decide +kernel
def t203577 : CertTree := (.branch false t217942 [(3,t217943),(5,t217944)])
theorem t203577_ok : checkTreeNode 11 72 13 [3,5,1,0,4,0,7,11,10,2] [] [] t203577 = true := by
  dsimp only [t203577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217942_ok,t217943_ok,t217944_ok]
  decide +kernel
def t203576 : CertTree := (.branch false t217939 [(3,t217940),(7,t217941)])
theorem t203576_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,7,0,10,2] [] [] t203576 = true := by
  dsimp only [t203576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217939_ok,t217940_ok,t217941_ok]
  decide +kernel
def t203575 : CertTree := (.conflictDup 4 7 7 10)
theorem t203575_ok : checkTreeNode 11 72 13 [3,5,1,0,4,12,7,10,11,2] [] [] t203575 = true := by
  decide +kernel
def t203574 : CertTree := (.conflictDup 2 4 8 10)
theorem t203574_ok : checkTreeNode 11 72 13 [3,5,1,12,4,0,7,10,11,2] [] [] t203574 = true := by
  decide +kernel
def t203573 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203573_ok : checkTreeNode 11 72 13 [3,5,1,0,4,0,7,10,11,2] [12] [] t203573 = true := by
  decide +kernel
def t203572 : CertTree := (.conflictDup 4 7 7 9)
theorem t203572_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,7,10,12,2] [] [] t203572 = true := by
  decide +kernel
def t203571 : CertTree := (.conflictDup 2 5 6 8)
theorem t203571_ok : checkTreeNode 11 72 13 [3,5,1,12,4,11,7,10,0,2] [] [] t203571 = true := by
  decide +kernel
def t203570 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t203570_ok : checkTreeNode 11 72 13 [3,5,1,0,4,11,7,10,0,2] [12] [] t203570 = true := by
  decide +kernel
def t203569 : CertTree := (.advance 8 10 t217938)
theorem t203569_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,7,12,11,2] [] [] t203569 = true := by
  dsimp only [t203569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217938_ok]
  decide +kernel
def t203568 : CertTree := (.conflictDup 2 4 8 10)
theorem t203568_ok : checkTreeNode 11 72 13 [3,5,1,12,4,10,7,0,11,2] [] [] t203568 = true := by
  decide +kernel
def t203567 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t203567_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,7,0,11,2] [12] [] t203567 = true := by
  decide +kernel
def t203566 : CertTree := (.conflictDup 4 6 8 10)
theorem t203566_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,7,11,12,2] [] [] t203566 = true := by
  decide +kernel
def t203565 : CertTree := (.conflictDup 1 4 6 8)
theorem t203565_ok : checkTreeNode 11 72 13 [3,5,1,12,4,10,7,11,0,2] [] [] t203565 = true := by
  decide +kernel
def t203564 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t203564_ok : checkTreeNode 11 72 13 [3,5,1,0,4,10,7,11,0,2] [12] [] t203564 = true := by
  decide +kernel
def t203515 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t203515_ok : checkTreeNode 11 72 13 [3,0,1,9,0,8,12,5,2,4] [] [] t203515 = true := by
  decide +kernel
def t203514 : CertTree := (.branch false t217898 [(1,t217899),(6,t217900)])
theorem t203514_ok : checkTreeNode 11 72 13 [3,0,1,9,12,8,0,5,2,4] [] [] t203514 = true := by
  dsimp only [t203514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217898_ok,t217899_ok,t217900_ok]
  decide +kernel
def t203513 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t203513_ok : checkTreeNode 11 72 13 [3,12,1,9,0,8,0,5,2,4] [] [] t203513 = true := by
  decide +kernel
def t203512 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t203512_ok : checkTreeNode 11 72 13 [3,0,1,9,0,8,0,5,2,4] [12] [] t203512 = true := by
  decide +kernel
def t203511 : CertTree := (.advance 0 2 t217897)
theorem t203511_ok : checkTreeNode 11 72 13 [3,10,1,8,0,7,5,0,2,4] [] [] t203511 = true := by
  dsimp only [t203511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217897_ok]
  decide +kernel
def t203510 : CertTree := (.branch false t217894 [(3,t217895),(7,t217896)])
theorem t203510_ok : checkTreeNode 11 72 13 [3,8,1,0,7,10,5,0,2,4] [] [] t203510 = true := by
  dsimp only [t203510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217894_ok,t217895_ok,t217896_ok]
  decide +kernel
def t203509 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t203509_ok : checkTreeNode 11 72 13 [3,7,1,0,9,0,5,12,2,4] [] [] t203509 = true := by
  decide +kernel
def t203508 : CertTree := (.branch false t217891 [(3,t217892),(7,t217893)])
theorem t203508_ok : checkTreeNode 11 72 13 [3,7,1,0,9,12,5,0,2,4] [] [] t203508 = true := by
  dsimp only [t203508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217891_ok,t217892_ok,t217893_ok]
  decide +kernel
def t203507 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203507_ok : checkTreeNode 11 72 13 [3,7,1,12,9,0,5,0,2,4] [] [] t203507 = true := by
  decide +kernel
def t203506 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t203506_ok : checkTreeNode 11 72 13 [3,7,1,0,9,0,5,0,2,4] [12] [] t203506 = true := by
  decide +kernel
def t177637 : CertTree := (.advance 5 7 t203596)
theorem t177637_ok : checkTreeNode 11 72 12 [3,10,1,0,4,5,7,0,6,2] [] [] t177637 = true := by
  dsimp only [t177637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203596_ok]
  decide +kernel
def t177636 : CertTree := (.branch false t203592 [(3,t203593),(6,t203594),(8,t203595)])
theorem t177636_ok : checkTreeNode 11 72 12 [3,7,1,0,4,5,0,6,0,2] [] [] t177636 = true := by
  dsimp only [t177636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203592_ok,t203593_ok,t203594_ok,t203595_ok]
  decide +kernel
def t177635 : CertTree := (.advance 8 10 t203591)
theorem t177635_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,11,7,10,2] [] [] t177635 = true := by
  dsimp only [t177635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203591_ok]
  decide +kernel
def t177634 : CertTree := (.advance 8 10 t203590)
theorem t177634_ok : checkTreeNode 11 72 12 [3,5,1,0,4,11,0,7,10,2] [] [] t177634 = true := by
  dsimp only [t177634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203590_ok]
  decide +kernel
def t177633 : CertTree := (.conflictDup 2 4 8 10)
theorem t177633_ok : checkTreeNode 11 72 12 [3,5,1,11,4,0,0,7,10,2] [] [] t177633 = true := by
  decide +kernel
def t177632 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t177632_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,0,7,10,2] [11] [] t177632 = true := by
  decide +kernel
def t177631 : CertTree := (.branch false t203587 [(3,t203588),(5,t203589)])
theorem t177631_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,10,7,11,2] [] [] t177631 = true := by
  dsimp only [t177631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203587_ok,t203588_ok,t203589_ok]
  decide +kernel
def t177630 : CertTree := (.branch false t203584 [(3,t203585),(8,t203586)])
theorem t177630_ok : checkTreeNode 11 72 12 [3,5,1,0,4,11,10,7,0,2] [] [] t177630 = true := by
  dsimp only [t177630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203584_ok,t203585_ok,t203586_ok]
  decide +kernel
def t177629 : CertTree := (.conflictDup 1 4 6 8)
theorem t177629_ok : checkTreeNode 11 72 12 [3,5,1,11,4,0,10,7,0,2] [] [] t177629 = true := by
  decide +kernel
def t177628 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177628_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,10,7,0,2] [11] [] t177628 = true := by
  decide +kernel
def t177627 : CertTree := (.branch false t203581 [(3,t203582),(6,t203583)])
theorem t177627_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,0,7,11,2] [] [] t177627 = true := by
  dsimp only [t177627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203581_ok,t203582_ok,t203583_ok]
  decide +kernel
def t177626 : CertTree := (.branch false t203578 [(3,t203579),(8,t203580)])
theorem t177626_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,11,7,0,2] [] [] t177626 = true := by
  dsimp only [t177626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203578_ok,t203579_ok,t203580_ok]
  decide +kernel
def t177625 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177625_ok : checkTreeNode 11 72 12 [3,5,1,11,4,10,0,7,0,2] [] [] t177625 = true := by
  decide +kernel
def t177624 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177624_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,0,7,0,2] [11] [] t177624 = true := by
  decide +kernel
def t177623 : CertTree := (.advance 8 10 t203577)
theorem t177623_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,7,11,10,2] [] [] t177623 = true := by
  dsimp only [t177623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203577_ok]
  decide +kernel
def t177622 : CertTree := (.advance 8 10 t203576)
theorem t177622_ok : checkTreeNode 11 72 12 [3,5,1,0,4,11,7,0,10,2] [] [] t177622 = true := by
  dsimp only [t177622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203576_ok]
  decide +kernel
def t177621 : CertTree := (.conflictDup 2 4 8 10)
theorem t177621_ok : checkTreeNode 11 72 12 [3,5,1,11,4,0,7,0,10,2] [] [] t177621 = true := by
  decide +kernel
def t177620 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t177620_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,7,0,10,2] [11] [] t177620 = true := by
  decide +kernel
def t177619 : CertTree := (.branch false t203573 [(3,t203574),(5,t203575)])
theorem t177619_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,7,10,11,2] [] [] t177619 = true := by
  dsimp only [t177619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203573_ok,t203574_ok,t203575_ok]
  decide +kernel
def t177618 : CertTree := (.branch false t203570 [(3,t203571),(8,t203572)])
theorem t177618_ok : checkTreeNode 11 72 12 [3,5,1,0,4,11,7,10,0,2] [] [] t177618 = true := by
  dsimp only [t177618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203570_ok,t203571_ok,t203572_ok]
  decide +kernel
def t177617 : CertTree := (.conflictDup 1 4 6 8)
theorem t177617_ok : checkTreeNode 11 72 12 [3,5,1,11,4,0,7,10,0,2] [] [] t177617 = true := by
  decide +kernel
def t177616 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177616_ok : checkTreeNode 11 72 12 [3,5,1,0,4,0,7,10,0,2] [11] [] t177616 = true := by
  decide +kernel
def t177615 : CertTree := (.branch false t203567 [(3,t203568),(7,t203569)])
theorem t177615_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,7,0,11,2] [] [] t177615 = true := by
  dsimp only [t177615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203567_ok,t203568_ok,t203569_ok]
  decide +kernel
def t177614 : CertTree := (.branch false t203564 [(3,t203565),(8,t203566)])
theorem t177614_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,7,11,0,2] [] [] t177614 = true := by
  dsimp only [t177614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203564_ok,t203565_ok,t203566_ok]
  decide +kernel
def t177613 : CertTree := (.conflictDup 1 4 5 7)
theorem t177613_ok : checkTreeNode 11 72 12 [3,5,1,11,4,10,7,0,0,2] [] [] t177613 = true := by
  decide +kernel
def t177612 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t177612_ok : checkTreeNode 11 72 12 [3,5,1,0,4,10,7,0,0,2] [11] [] t177612 = true := by
  decide +kernel
def t177505 : CertTree := (.branch false t203512 [(1,t203513),(4,t203514),(6,t203515)])
theorem t177505_ok : checkTreeNode 11 72 12 [3,0,1,9,0,8,0,5,2,4] [] [] t177505 = true := by
  dsimp only [t177505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203512_ok,t203513_ok,t203514_ok,t203515_ok]
  decide +kernel
def t177504 : CertTree := (.conflictDup 4 6 7 10)
theorem t177504_ok : checkTreeNode 11 72 12 [3,0,1,8,10,7,5,11,2,4] [] [] t177504 = true := by
  decide +kernel
def t177503 : CertTree := (.conflictDup 1 3 5 7)
theorem t177503_ok : checkTreeNode 11 72 12 [3,11,1,8,10,7,5,0,2,4] [] [] t177503 = true := by
  decide +kernel
def t177502 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177502_ok : checkTreeNode 11 72 12 [3,0,1,8,10,7,5,0,2,4] [11] [] t177502 = true := by
  decide +kernel
def t177501 : CertTree := (.advance 5 7 t203511)
theorem t177501_ok : checkTreeNode 11 72 12 [3,10,1,8,0,7,5,0,2,4] [] [] t177501 = true := by
  dsimp only [t177501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203511_ok]
  decide +kernel
def t177500 : CertTree := (.advance 0 3 t203510)
theorem t177500_ok : checkTreeNode 11 72 12 [3,8,1,0,7,10,5,0,2,4] [] [] t177500 = true := by
  dsimp only [t177500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203510_ok]
  decide +kernel
def t177499 : CertTree := (.conflictDup 3 5 7 10)
theorem t177499_ok : checkTreeNode 11 72 12 [3,0,1,7,10,9,5,11,2,4] [] [] t177499 = true := by
  decide +kernel
def t177498 : CertTree := (.conflictDup 0 2 5 7)
theorem t177498_ok : checkTreeNode 11 72 12 [3,11,1,7,10,9,5,0,2,4] [] [] t177498 = true := by
  decide +kernel
def t177497 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177497_ok : checkTreeNode 11 72 12 [3,0,1,7,10,9,5,0,2,4] [11] [] t177497 = true := by
  decide +kernel
def t177496 : CertTree := (.branch false t203506 [(3,t203507),(5,t203508),(7,t203509)])
theorem t177496_ok : checkTreeNode 11 72 12 [3,7,1,0,9,0,5,0,2,4] [] [] t177496 = true := by
  dsimp only [t177496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203506_ok,t203507_ok,t203508_ok,t203509_ok]
  decide +kernel
def t143522 : CertTree := (.conflictDup 5 7 7 10)
theorem t143522_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,10,7,6,2] [] [] t143522 = true := by
  decide +kernel
def t143521 : CertTree := (.conflictDup 2 5 7 10)
theorem t143521_ok : checkTreeNode 11 72 11 [3,0,1,10,4,5,0,7,6,2] [] [] t143521 = true := by
  decide +kernel
def t143520 : CertTree := (.conflictDup 0 2 7 9)
theorem t143520_ok : checkTreeNode 11 72 11 [3,10,1,0,4,5,0,7,6,2] [] [] t143520 = true := by
  decide +kernel
def t143519 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t143519_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,0,7,6,2] [10] [] t143519 = true := by
  decide +kernel
def t143518 : CertTree := (.conflictDup 4 7 7 9)
theorem t143518_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,7,10,6,2] [] [] t143518 = true := by
  decide +kernel
def t143517 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143517_ok : checkTreeNode 11 72 11 [3,0,1,10,4,5,7,0,6,2] [] [] t143517 = true := by
  decide +kernel
def t143516 : CertTree := (.advance 1 3 t177637)
theorem t143516_ok : checkTreeNode 11 72 11 [3,10,1,0,4,5,7,0,6,2] [] [] t143516 = true := by
  dsimp only [t143516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177637_ok]
  decide +kernel
def t143515 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143515_ok : checkTreeNode 11 72 11 [3,0,1,0,4,5,7,0,6,2] [10] [] t143515 = true := by
  decide +kernel
def t143514 : CertTree := (.advance 0 3 t177636)
theorem t143514_ok : checkTreeNode 11 72 11 [3,7,1,0,4,5,0,6,0,2] [] [] t143514 = true := by
  dsimp only [t143514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177636_ok]
  decide +kernel
def t143513 : CertTree := (.branch false t177632 [(3,t177633),(5,t177634),(6,t177635)])
theorem t143513_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,0,7,10,2] [] [] t143513 = true := by
  dsimp only [t143513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177632_ok,t177633_ok,t177634_ok,t177635_ok]
  decide +kernel
def t143512 : CertTree := (.branch false t177628 [(3,t177629),(5,t177630),(8,t177631)])
theorem t143512_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,10,7,0,2] [] [] t143512 = true := by
  dsimp only [t143512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177628_ok,t177629_ok,t177630_ok,t177631_ok]
  decide +kernel
def t143511 : CertTree := (.branch false t177624 [(3,t177625),(6,t177626),(8,t177627)])
theorem t143511_ok : checkTreeNode 11 72 11 [3,5,1,0,4,10,0,7,0,2] [] [] t143511 = true := by
  dsimp only [t143511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177624_ok,t177625_ok,t177626_ok,t177627_ok]
  decide +kernel
def t143510 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t143510_ok : checkTreeNode 11 72 11 [3,5,1,10,4,0,0,7,0,2] [] [] t143510 = true := by
  decide +kernel
def t143509 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t143509_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,0,7,0,2] [10] [] t143509 = true := by
  decide +kernel
def t143508 : CertTree := (.branch false t177620 [(3,t177621),(5,t177622),(7,t177623)])
theorem t143508_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,7,0,10,2] [] [] t143508 = true := by
  dsimp only [t143508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177620_ok,t177621_ok,t177622_ok,t177623_ok]
  decide +kernel
def t143507 : CertTree := (.branch false t177616 [(3,t177617),(5,t177618),(8,t177619)])
theorem t143507_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,7,10,0,2] [] [] t143507 = true := by
  dsimp only [t143507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177616_ok,t177617_ok,t177618_ok,t177619_ok]
  decide +kernel
def t143506 : CertTree := (.branch false t177612 [(3,t177613),(7,t177614),(8,t177615)])
theorem t143506_ok : checkTreeNode 11 72 11 [3,5,1,0,4,10,7,0,0,2] [] [] t143506 = true := by
  dsimp only [t143506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177612_ok,t177613_ok,t177614_ok,t177615_ok]
  decide +kernel
def t143505 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t143505_ok : checkTreeNode 11 72 11 [3,5,1,10,4,0,7,0,0,2] [] [] t143505 = true := by
  decide +kernel
def t143504 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t143504_ok : checkTreeNode 11 72 11 [3,5,1,0,4,0,7,0,0,2] [10] [] t143504 = true := by
  decide +kernel
def t143261 : CertTree := (.conflictDup 4 6 6 9)
theorem t143261_ok : checkTreeNode 11 72 11 [3,0,1,0,9,8,10,5,2,4] [] [] t143261 = true := by
  decide +kernel
def t143260 : CertTree := (.conflictDup 2 4 7 10)
theorem t143260_ok : checkTreeNode 11 72 11 [3,0,1,10,9,8,0,5,2,4] [] [] t143260 = true := by
  decide +kernel
def t143259 : CertTree := (.conflictDup 1 3 7 10)
theorem t143259_ok : checkTreeNode 11 72 11 [3,10,1,0,9,8,0,5,2,4] [] [] t143259 = true := by
  decide +kernel
def t143258 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143258_ok : checkTreeNode 11 72 11 [3,0,1,0,9,8,0,5,2,4] [10] [] t143258 = true := by
  decide +kernel
def t143257 : CertTree := (.advance 7 10 t177505)
theorem t143257_ok : checkTreeNode 11 72 11 [3,0,1,9,0,8,0,5,2,4] [] [] t143257 = true := by
  dsimp only [t143257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177505_ok]
  decide +kernel
def t143256 : CertTree := (.conflictDup 4 6 6 9)
theorem t143256_ok : checkTreeNode 11 72 11 [3,0,1,0,8,9,10,5,2,4] [] [] t143256 = true := by
  decide +kernel
def t143255 : CertTree := (.conflictDup 2 4 7 10)
theorem t143255_ok : checkTreeNode 11 72 11 [3,0,1,10,8,9,0,5,2,4] [] [] t143255 = true := by
  decide +kernel
def t143254 : CertTree := (.conflictDup 1 3 7 10)
theorem t143254_ok : checkTreeNode 11 72 11 [3,10,1,0,8,9,0,5,2,4] [] [] t143254 = true := by
  decide +kernel
def t143253 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143253_ok : checkTreeNode 11 72 11 [3,0,1,0,8,9,0,5,2,4] [10] [] t143253 = true := by
  decide +kernel
def t143252 : CertTree := (.conflictDup 5 7 7 9)
theorem t143252_ok : checkTreeNode 11 72 11 [3,0,1,8,0,7,5,10,2,4] [] [] t143252 = true := by
  decide +kernel
def t143251 : CertTree := (.branch false t177502 [(1,t177503),(7,t177504)])
theorem t143251_ok : checkTreeNode 11 72 11 [3,0,1,8,10,7,5,0,2,4] [] [] t143251 = true := by
  dsimp only [t143251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177502_ok,t177503_ok,t177504_ok]
  decide +kernel
def t143250 : CertTree := (.advance 1 3 t177501)
theorem t143250_ok : checkTreeNode 11 72 11 [3,10,1,8,0,7,5,0,2,4] [] [] t143250 = true := by
  dsimp only [t143250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177501_ok]
  decide +kernel
def t143249 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143249_ok : checkTreeNode 11 72 11 [3,0,1,8,0,7,5,0,2,4] [10] [] t143249 = true := by
  decide +kernel
def t143248 : CertTree := (.conflictDup 2 5 7 10)
theorem t143248_ok : checkTreeNode 11 72 11 [3,0,1,8,7,0,5,10,2,4] [] [] t143248 = true := by
  decide +kernel
def t143247 : CertTree := (.conflictDup 3 5 5 7)
theorem t143247_ok : checkTreeNode 11 72 11 [3,0,1,8,7,10,5,0,2,4] [] [] t143247 = true := by
  decide +kernel
def t143246 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143246_ok : checkTreeNode 11 72 11 [3,10,1,8,7,0,5,0,2,4] [] [] t143246 = true := by
  decide +kernel
def t143245 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143245_ok : checkTreeNode 11 72 11 [3,0,1,8,7,0,5,0,2,4] [10] [] t143245 = true := by
  decide +kernel
def t143244 : CertTree := (.conflictDup 0 3 7 9)
theorem t143244_ok : checkTreeNode 11 72 11 [3,8,1,0,7,0,5,10,2,4] [] [] t143244 = true := by
  decide +kernel
def t143243 : CertTree := (.advance 0 2 t177500)
theorem t143243_ok : checkTreeNode 11 72 11 [3,8,1,0,7,10,5,0,2,4] [] [] t143243 = true := by
  dsimp only [t143243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177500_ok]
  decide +kernel
def t143242 : CertTree := (.conflictDup 0 2 2 4)
theorem t143242_ok : checkTreeNode 11 72 11 [3,8,1,10,7,0,5,0,2,4] [] [] t143242 = true := by
  decide +kernel
def t143241 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143241_ok : checkTreeNode 11 72 11 [3,8,1,0,7,0,5,0,2,4] [10] [] t143241 = true := by
  decide +kernel
def t143240 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143240_ok : checkTreeNode 11 72 11 [3,0,1,7,0,9,5,10,2,4] [] [] t143240 = true := by
  decide +kernel
def t143239 : CertTree := (.branch false t177497 [(1,t177498),(7,t177499)])
theorem t143239_ok : checkTreeNode 11 72 11 [3,0,1,7,10,9,5,0,2,4] [] [] t143239 = true := by
  dsimp only [t143239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177497_ok,t177498_ok,t177499_ok]
  decide +kernel
def t143238 : CertTree := (.conflictDup 0 3 5 7)
theorem t143238_ok : checkTreeNode 11 72 11 [3,10,1,7,0,9,5,0,2,4] [] [] t143238 = true := by
  decide +kernel
def t143237 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143237_ok : checkTreeNode 11 72 11 [3,0,1,7,0,9,5,0,2,4] [10] [] t143237 = true := by
  decide +kernel
def t143236 : CertTree := (.conflictDup 3 5 7 10)
theorem t143236_ok : checkTreeNode 11 72 11 [3,0,1,7,9,0,5,10,2,4] [] [] t143236 = true := by
  decide +kernel
def t143235 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t143235_ok : checkTreeNode 11 72 11 [3,0,1,7,9,10,5,0,2,4] [] [] t143235 = true := by
  decide +kernel
def t143234 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143234_ok : checkTreeNode 11 72 11 [3,10,1,7,9,0,5,0,2,4] [] [] t143234 = true := by
  decide +kernel
def t143233 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143233_ok : checkTreeNode 11 72 11 [3,0,1,7,9,0,5,0,2,4] [10] [] t143233 = true := by
  decide +kernel
def t143232 : CertTree := (.advance 0 3 t177496)
theorem t143232_ok : checkTreeNode 11 72 11 [3,7,1,0,9,0,5,0,2,4] [] [] t143232 = true := by
  dsimp only [t143232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177496_ok]
  decide +kernel
def t104116 : CertTree := (.branch false t143519 [(1,t143520),(3,t143521),(6,t143522)])
theorem t104116_ok : checkTreeNode 11 72 10 [3,0,1,0,4,5,0,7,6,2] [] [] t104116 = true := by
  dsimp only [t104116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143519_ok,t143520_ok,t143521_ok,t143522_ok]
  decide +kernel
def t104115 : CertTree := (.branch false t143515 [(1,t143516),(3,t143517),(7,t143518)])
theorem t104115_ok : checkTreeNode 11 72 10 [3,0,1,0,4,5,7,0,6,2] [] [] t104115 = true := by
  dsimp only [t104115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143515_ok,t143516_ok,t143517_ok,t143518_ok]
  decide +kernel
def t104114 : CertTree := (.advance 0 2 t143514)
theorem t104114_ok : checkTreeNode 11 72 10 [3,7,1,0,4,5,0,6,0,2] [] [] t104114 = true := by
  dsimp only [t104114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143514_ok]
  decide +kernel
def t104113 : CertTree := (.branch false t143509 [(3,t143510),(5,t143511),(6,t143512),(8,t143513)])
theorem t104113_ok : checkTreeNode 11 72 10 [3,5,1,0,4,0,0,7,0,2] [] [] t104113 = true := by
  dsimp only [t104113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143509_ok,t143510_ok,t143511_ok,t143512_ok,t143513_ok]
  decide +kernel
def t104112 : CertTree := (.branch false t143504 [(3,t143505),(5,t143506),(7,t143507),(8,t143508)])
theorem t104112_ok : checkTreeNode 11 72 10 [3,5,1,0,4,0,7,0,0,2] [] [] t104112 = true := by
  dsimp only [t104112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143504_ok,t143505_ok,t143506_ok,t143507_ok,t143508_ok]
  decide +kernel
def t103884 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t103884_ok : checkTreeNode 11 72 10 [3,0,1,0,0,8,9,5,2,4] [] [] t103884 = true := by
  decide +kernel
def t103883 : CertTree := (.branch false t143258 [(1,t143259),(3,t143260),(6,t143261)])
theorem t103883_ok : checkTreeNode 11 72 10 [3,0,1,0,9,8,0,5,2,4] [] [] t103883 = true := by
  dsimp only [t103883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143258_ok,t143259_ok,t143260_ok,t143261_ok]
  decide +kernel
def t103882 : CertTree := (.advance 2 4 t143257)
theorem t103882_ok : checkTreeNode 11 72 10 [3,0,1,9,0,8,0,5,2,4] [] [] t103882 = true := by
  dsimp only [t103882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143257_ok]
  decide +kernel
def t103881 : CertTree := (.dual 8 [(1,p 0x111ce61a58a41842082102),(1,p 0x4473986922106),(2,p 0x739c294a)] [])
theorem t103881_ok : checkTreeNode 11 72 10 [3,9,1,0,0,8,0,5,2,4] [] [] t103881 = true := by
  decide +kernel
def t103880 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103880_ok : checkTreeNode 11 72 10 [3,0,1,0,0,8,0,5,2,4] [9] [] t103880 = true := by
  decide +kernel
def t103879 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t103879_ok : checkTreeNode 11 72 10 [3,0,1,0,8,0,9,5,2,4] [] [] t103879 = true := by
  decide +kernel
def t103878 : CertTree := (.branch false t143253 [(1,t143254),(3,t143255),(6,t143256)])
theorem t103878_ok : checkTreeNode 11 72 10 [3,0,1,0,8,9,0,5,2,4] [] [] t103878 = true := by
  dsimp only [t103878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143253_ok,t143254_ok,t143255_ok,t143256_ok]
  decide +kernel
def t103877 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t103877_ok : checkTreeNode 11 72 10 [3,0,1,9,8,0,0,5,2,4] [] [] t103877 = true := by
  decide +kernel
def t103876 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t103876_ok : checkTreeNode 11 72 10 [3,9,1,0,8,0,0,5,2,4] [] [] t103876 = true := by
  decide +kernel
def t103875 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t103875_ok : checkTreeNode 11 72 10 [3,0,1,0,8,0,0,5,2,4] [9] [] t103875 = true := by
  decide +kernel
def t103874 : CertTree := (.conflictDup 4 6 7 10)
theorem t103874_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,5,9,2,4] [] [] t103874 = true := by
  decide +kernel
def t103873 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103873_ok : checkTreeNode 11 72 10 [3,0,1,9,8,7,5,0,2,4] [] [] t103873 = true := by
  decide +kernel
def t103872 : CertTree := (.conflictDup 0 2 5 7)
theorem t103872_ok : checkTreeNode 11 72 10 [3,9,1,0,8,7,5,0,2,4] [] [] t103872 = true := by
  decide +kernel
def t103871 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103871_ok : checkTreeNode 11 72 10 [3,0,1,0,8,7,5,0,2,4] [9] [] t103871 = true := by
  decide +kernel
def t103870 : CertTree := (.branch false t143249 [(1,t143250),(4,t143251),(7,t143252)])
theorem t103870_ok : checkTreeNode 11 72 10 [3,0,1,8,0,7,5,0,2,4] [] [] t103870 = true := by
  dsimp only [t103870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143249_ok,t143250_ok,t143251_ok,t143252_ok]
  decide +kernel
def t103869 : CertTree := (.conflictDup 4 6 7 10)
theorem t103869_ok : checkTreeNode 11 72 10 [3,0,1,0,7,8,5,9,2,4] [] [] t103869 = true := by
  decide +kernel
def t103868 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t103868_ok : checkTreeNode 11 72 10 [3,0,1,9,7,8,5,0,2,4] [] [] t103868 = true := by
  decide +kernel
def t103867 : CertTree := (.conflictDup 0 3 5 7)
theorem t103867_ok : checkTreeNode 11 72 10 [3,9,1,0,7,8,5,0,2,4] [] [] t103867 = true := by
  decide +kernel
def t103866 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103866_ok : checkTreeNode 11 72 10 [3,0,1,0,7,8,5,0,2,4] [9] [] t103866 = true := by
  decide +kernel
def t103865 : CertTree := (.branch false t143245 [(1,t143246),(5,t143247),(7,t143248)])
theorem t103865_ok : checkTreeNode 11 72 10 [3,0,1,8,7,0,5,0,2,4] [] [] t103865 = true := by
  dsimp only [t103865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143245_ok,t143246_ok,t143247_ok,t143248_ok]
  decide +kernel
def t103864 : CertTree := (.branch false t143241 [(3,t143242),(5,t143243),(7,t143244)])
theorem t103864_ok : checkTreeNode 11 72 10 [3,8,1,0,7,0,5,0,2,4] [] [] t103864 = true := by
  dsimp only [t103864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143241_ok,t143242_ok,t143243_ok,t143244_ok]
  decide +kernel
def t103863 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t103863_ok : checkTreeNode 11 72 10 [3,0,1,7,0,0,5,9,2,4] [] [] t103863 = true := by
  decide +kernel
def t103862 : CertTree := (.branch false t143237 [(1,t143238),(4,t143239),(7,t143240)])
theorem t103862_ok : checkTreeNode 11 72 10 [3,0,1,7,0,9,5,0,2,4] [] [] t103862 = true := by
  dsimp only [t103862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143237_ok,t143238_ok,t143239_ok,t143240_ok]
  decide +kernel
def t103861 : CertTree := (.branch false t143233 [(1,t143234),(5,t143235),(7,t143236)])
theorem t103861_ok : checkTreeNode 11 72 10 [3,0,1,7,9,0,5,0,2,4] [] [] t103861 = true := by
  dsimp only [t103861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143233_ok,t143234_ok,t143235_ok,t143236_ok]
  decide +kernel
def t103860 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t103860_ok : checkTreeNode 11 72 10 [3,9,1,7,0,0,5,0,2,4] [] [] t103860 = true := by
  decide +kernel
def t103859 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103859_ok : checkTreeNode 11 72 10 [3,0,1,7,0,0,5,0,2,4] [9] [] t103859 = true := by
  decide +kernel
def t103858 : CertTree := (.conflictDup 0 3 7 9)
theorem t103858_ok : checkTreeNode 11 72 10 [3,7,1,0,0,0,5,9,2,4] [] [] t103858 = true := by
  decide +kernel
def t103857 : CertTree := (.dual 2 [(1,p 0x94205922106),(1,p 0x294a)] [])
theorem t103857_ok : checkTreeNode 11 72 10 [3,7,1,0,0,9,5,0,2,4] [] [] t103857 = true := by
  decide +kernel
def t103856 : CertTree := (.advance 0 2 t143232)
theorem t103856_ok : checkTreeNode 11 72 10 [3,7,1,0,9,0,5,0,2,4] [] [] t103856 = true := by
  dsimp only [t103856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143232_ok]
  decide +kernel
def t103855 : CertTree := (.conflictDup 0 2 2 4)
theorem t103855_ok : checkTreeNode 11 72 10 [3,7,1,9,0,0,5,0,2,4] [] [] t103855 = true := by
  decide +kernel
def t103854 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t103854_ok : checkTreeNode 11 72 10 [3,7,1,0,0,0,5,0,2,4] [9] [] t103854 = true := by
  decide +kernel
def t65076 : CertTree := (.advance 4 6 t104116)
theorem t65076_ok : checkTreeNode 11 72 9 [3,0,1,0,4,5,0,7,6,2] [] [] t65076 = true := by
  dsimp only [t65076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104116_ok]
  decide +kernel
def t65075 : CertTree := (.advance 4 6 t104115)
theorem t65075_ok : checkTreeNode 11 72 9 [3,0,1,0,4,5,7,0,6,2] [] [] t65075 = true := by
  dsimp only [t65075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104115_ok]
  decide +kernel
def t65074 : CertTree := (.advance 4 6 t104114)
theorem t65074_ok : checkTreeNode 11 72 9 [3,7,1,0,4,5,0,6,0,2] [] [] t65074 = true := by
  dsimp only [t65074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104114_ok]
  decide +kernel
def t65073 : CertTree := (.advance 0 3 t104113)
theorem t65073_ok : checkTreeNode 11 72 9 [3,5,1,0,4,0,0,7,0,2] [] [] t65073 = true := by
  dsimp only [t65073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104113_ok]
  decide +kernel
def t65072 : CertTree := (.advance 0 3 t104112)
theorem t65072_ok : checkTreeNode 11 72 9 [3,5,1,0,4,0,7,0,0,2] [] [] t65072 = true := by
  dsimp only [t65072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104112_ok]
  decide +kernel
def t64844 : CertTree := (.dual 10002 [(417,p 0x1334d1883122082),(625,p 0x1134b14830e1882),(833,p 0xd34b14830e1882),(417,p 0xd34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t64844_ok : checkTreeNode 11 72 9 [3,0,1,0,0,0,8,5,2,4] [] [] t64844 = true := by
  decide +kernel
def t64843 : CertTree := (.branch false t103880 [(1,t103881),(3,t103882),(4,t103883),(6,t103884)])
theorem t64843_ok : checkTreeNode 11 72 9 [3,0,1,0,0,8,0,5,2,4] [] [] t64843 = true := by
  dsimp only [t64843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103880_ok,t103881_ok,t103882_ok,t103883_ok,t103884_ok]
  decide +kernel
def t64842 : CertTree := (.branch false t103875 [(1,t103876),(3,t103877),(5,t103878),(6,t103879)])
theorem t64842_ok : checkTreeNode 11 72 9 [3,0,1,0,8,0,0,5,2,4] [] [] t64842 = true := by
  dsimp only [t64842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103875_ok,t103876_ok,t103877_ok,t103878_ok,t103879_ok]
  decide +kernel
def t64841 : CertTree := (.dual 2 [(1,p 0xf3452941884),(1,p 0x79a294a)] [])
theorem t64841_ok : checkTreeNode 11 72 9 [3,0,1,8,0,0,0,5,2,4] [] [] t64841 = true := by
  decide +kernel
def t64840 : CertTree := (.conflictDup 0 2 7 10)
theorem t64840_ok : checkTreeNode 11 72 9 [3,8,1,0,0,0,0,5,2,4] [] [] t64840 = true := by
  decide +kernel
def t64839 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t64839_ok : checkTreeNode 11 72 9 [3,0,1,0,0,0,0,5,2,4] [8] [] t64839 = true := by
  decide +kernel
def t64838 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64838_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,5,8,2,4] [] [] t64838 = true := by
  decide +kernel
def t64837 : CertTree := (.branch false t103871 [(1,t103872),(3,t103873),(7,t103874)])
theorem t64837_ok : checkTreeNode 11 72 9 [3,0,1,0,8,7,5,0,2,4] [] [] t64837 = true := by
  dsimp only [t64837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103871_ok,t103872_ok,t103873_ok,t103874_ok]
  decide +kernel
def t64836 : CertTree := (.advance 2 4 t103870)
theorem t64836_ok : checkTreeNode 11 72 9 [3,0,1,8,0,7,5,0,2,4] [] [] t64836 = true := by
  dsimp only [t64836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103870_ok]
  decide +kernel
def t64835 : CertTree := (.conflictDup 0 3 5 7)
theorem t64835_ok : checkTreeNode 11 72 9 [3,8,1,0,0,7,5,0,2,4] [] [] t64835 = true := by
  decide +kernel
def t64834 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64834_ok : checkTreeNode 11 72 9 [3,0,1,0,0,7,5,0,2,4] [8] [] t64834 = true := by
  decide +kernel
def t64833 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64833_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,5,8,2,4] [] [] t64833 = true := by
  decide +kernel
def t64832 : CertTree := (.branch false t103866 [(1,t103867),(3,t103868),(7,t103869)])
theorem t64832_ok : checkTreeNode 11 72 9 [3,0,1,0,7,8,5,0,2,4] [] [] t64832 = true := by
  dsimp only [t64832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103866_ok,t103867_ok,t103868_ok,t103869_ok]
  decide +kernel
def t64831 : CertTree := (.advance 2 4 t103865)
theorem t64831_ok : checkTreeNode 11 72 9 [3,0,1,8,7,0,5,0,2,4] [] [] t64831 = true := by
  dsimp only [t64831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103865_ok]
  decide +kernel
def t64830 : CertTree := (.advance 1 3 t103864)
theorem t64830_ok : checkTreeNode 11 72 9 [3,8,1,0,7,0,5,0,2,4] [] [] t64830 = true := by
  dsimp only [t64830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103864_ok]
  decide +kernel
def t64829 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64829_ok : checkTreeNode 11 72 9 [3,0,1,0,7,0,5,0,2,4] [8] [] t64829 = true := by
  decide +kernel
def t64828 : CertTree := (.branch false t103859 [(1,t103860),(4,t103861),(5,t103862),(7,t103863)])
theorem t64828_ok : checkTreeNode 11 72 9 [3,0,1,7,0,0,5,0,2,4] [] [] t64828 = true := by
  dsimp only [t64828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103859_ok,t103860_ok,t103861_ok,t103862_ok,t103863_ok]
  decide +kernel
def t64827 : CertTree := (.branch false t103854 [(3,t103855),(4,t103856),(5,t103857),(7,t103858)])
theorem t64827_ok : checkTreeNode 11 72 9 [3,7,1,0,0,0,5,0,2,4] [] [] t64827 = true := by
  dsimp only [t64827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103854_ok,t103855_ok,t103856_ok,t103857_ok,t103858_ok]
  decide +kernel
def t34081 : CertTree := (.advance 8 10 t65076)
theorem t34081_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,7,6,2] [] [] t34081 = true := by
  dsimp only [t34081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65076_ok]
  decide +kernel
def t34080 : CertTree := (.advance 8 10 t65075)
theorem t34080_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,7,0,6,2] [] [] t34080 = true := by
  dsimp only [t34080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65075_ok]
  decide +kernel
def t34079 : CertTree := (.conflictDup 2 4 8 10)
theorem t34079_ok : checkTreeNode 11 72 8 [3,0,1,7,4,5,0,0,6,2] [] [] t34079 = true := by
  decide +kernel
def t34078 : CertTree := (.conflictDup 1 3 8 10)
theorem t34078_ok : checkTreeNode 11 72 8 [3,7,1,0,4,5,0,0,6,2] [] [] t34078 = true := by
  decide +kernel
def t34077 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t34077_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,0,6,2] [7] [] t34077 = true := by
  decide +kernel
def t34076 : CertTree := (.conflictDup 4 6 8 10)
theorem t34076_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,6,7,2] [] [] t34076 = true := by
  decide +kernel
def t34075 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t34075_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,7,6,0,2] [] [] t34075 = true := by
  decide +kernel
def t34074 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34074_ok : checkTreeNode 11 72 8 [3,0,1,7,4,5,0,6,0,2] [] [] t34074 = true := by
  decide +kernel
def t34073 : CertTree := (.advance 1 3 t65074)
theorem t34073_ok : checkTreeNode 11 72 8 [3,7,1,0,4,5,0,6,0,2] [] [] t34073 = true := by
  dsimp only [t34073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65074_ok]
  decide +kernel
def t34072 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34072_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,0,6,0,2] [7] [] t34072 = true := by
  decide +kernel
def t34071 : CertTree := (.conflictDup 4 6 8 10)
theorem t34071_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,6,0,7,2] [] [] t34071 = true := by
  decide +kernel
def t34070 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t34070_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,6,7,0,2] [] [] t34070 = true := by
  decide +kernel
def t34069 : CertTree := (.conflictDup 3 5 5 7)
theorem t34069_ok : checkTreeNode 11 72 8 [3,0,1,7,4,5,6,0,0,2] [] [] t34069 = true := by
  decide +kernel
def t34068 : CertTree := (.conflictDup 0 3 5 7)
theorem t34068_ok : checkTreeNode 11 72 8 [3,7,1,0,4,5,6,0,0,2] [] [] t34068 = true := by
  decide +kernel
def t34067 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34067_ok : checkTreeNode 11 72 8 [3,0,1,0,4,5,6,0,0,2] [7] [] t34067 = true := by
  decide +kernel
def t34066 : CertTree := (.conflictDup 0 3 8 10)
theorem t34066_ok : checkTreeNode 11 72 8 [3,5,1,0,4,0,0,0,7,2] [] [] t34066 = true := by
  decide +kernel
def t34065 : CertTree := (.advance 0 2 t65073)
theorem t34065_ok : checkTreeNode 11 72 8 [3,5,1,0,4,0,0,7,0,2] [] [] t34065 = true := by
  dsimp only [t34065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65073_ok]
  decide +kernel
def t34064 : CertTree := (.advance 0 2 t65072)
theorem t34064_ok : checkTreeNode 11 72 8 [3,5,1,0,4,0,7,0,0,2] [] [] t34064 = true := by
  dsimp only [t34064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65072_ok]
  decide +kernel
def t34063 : CertTree := (.dual 2 [(1,p 0x5511ce7122106),(1,p 0x2239ce)] [])
theorem t34063_ok : checkTreeNode 11 72 8 [3,5,1,0,4,7,0,0,0,2] [] [] t34063 = true := by
  decide +kernel
def t34062 : CertTree := (.conflictDup 0 2 2 4)
theorem t34062_ok : checkTreeNode 11 72 8 [3,5,1,7,4,0,0,0,0,2] [] [] t34062 = true := by
  decide +kernel
def t34061 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t34061_ok : checkTreeNode 11 72 8 [3,5,1,0,4,0,0,0,0,2] [7] [] t34061 = true := by
  decide +kernel
def t33927 : CertTree := (.branch false t64839 [(1,t64840),(3,t64841),(4,t64842),(5,t64843),(6,t64844)])
theorem t33927_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,0,5,2,4] [] [] t33927 = true := by
  dsimp only [t33927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64839_ok,t64840_ok,t64841_ok,t64842_ok,t64843_ok,t64844_ok]
  decide +kernel
def t33926 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t33926_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,5,7,2,4] [] [] t33926 = true := by
  decide +kernel
def t33925 : CertTree := (.branch false t64834 [(1,t64835),(3,t64836),(4,t64837),(7,t64838)])
theorem t33925_ok : checkTreeNode 11 72 8 [3,0,1,0,0,7,5,0,2,4] [] [] t33925 = true := by
  dsimp only [t33925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64834_ok,t64835_ok,t64836_ok,t64837_ok,t64838_ok]
  decide +kernel
def t33924 : CertTree := (.branch false t64829 [(1,t64830),(3,t64831),(5,t64832),(7,t64833)])
theorem t33924_ok : checkTreeNode 11 72 8 [3,0,1,0,7,0,5,0,2,4] [] [] t33924 = true := by
  dsimp only [t33924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64829_ok,t64830_ok,t64831_ok,t64832_ok,t64833_ok]
  decide +kernel
def t33923 : CertTree := (.advance 2 4 t64828)
theorem t33923_ok : checkTreeNode 11 72 8 [3,0,1,7,0,0,5,0,2,4] [] [] t33923 = true := by
  dsimp only [t33923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64828_ok]
  decide +kernel
def t33922 : CertTree := (.advance 1 3 t64827)
theorem t33922_ok : checkTreeNode 11 72 8 [3,7,1,0,0,0,5,0,2,4] [] [] t33922 = true := by
  dsimp only [t33922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64827_ok]
  decide +kernel
def t33921 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t33921_ok : checkTreeNode 11 72 8 [3,0,1,0,0,0,5,0,2,4] [7] [] t33921 = true := by
  decide +kernel
def t15093 : CertTree := (.branch false t34077 [(1,t34078),(3,t34079),(6,t34080),(7,t34081)])
theorem t15093_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,0,6,2] [] [] t15093 = true := by
  dsimp only [t15093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34077_ok,t34078_ok,t34079_ok,t34080_ok,t34081_ok]
  decide +kernel
def t15092 : CertTree := (.branch false t34072 [(1,t34073),(3,t34074),(6,t34075),(8,t34076)])
theorem t15092_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,6,0,2] [] [] t15092 = true := by
  dsimp only [t15092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34072_ok,t34073_ok,t34074_ok,t34075_ok,t34076_ok]
  decide +kernel
def t15091 : CertTree := (.branch false t34067 [(1,t34068),(3,t34069),(7,t34070),(8,t34071)])
theorem t15091_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,6,0,0,2] [] [] t15091 = true := by
  dsimp only [t15091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34067_ok,t34068_ok,t34069_ok,t34070_ok,t34071_ok]
  decide +kernel
def t15090 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t15090_ok : checkTreeNode 11 72 7 [3,0,1,6,4,5,0,0,0,2] [] [] t15090 = true := by
  decide +kernel
def t15089 : CertTree := (.conflictDup 0 2 4 6)
theorem t15089_ok : checkTreeNode 11 72 7 [3,6,1,0,4,5,0,0,0,2] [] [] t15089 = true := by
  decide +kernel
def t15088 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15088_ok : checkTreeNode 11 72 7 [3,0,1,0,4,5,0,0,0,2] [6] [] t15088 = true := by
  decide +kernel
def t15087 : CertTree := (.branch false t34061 [(3,t34062),(5,t34063),(6,t34064),(7,t34065),(8,t34066)])
theorem t15087_ok : checkTreeNode 11 72 7 [3,5,1,0,4,0,0,0,0,2] [] [] t15087 = true := by
  dsimp only [t15087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34061_ok,t34062_ok,t34063_ok,t34064_ok,t34065_ok,t34066_ok]
  decide +kernel
def t14994 : CertTree := (.advance 7 9 t33927)
theorem t14994_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,0,5,2,4] [] [] t14994 = true := by
  dsimp only [t14994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33927_ok]
  decide +kernel
def t14993 : CertTree := (.branch false t33921 [(1,t33922),(3,t33923),(4,t33924),(5,t33925),(7,t33926)])
theorem t14993_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,5,0,2,4] [] [] t14993 = true := by
  dsimp only [t14993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33921_ok,t33922_ok,t33923_ok,t33924_ok,t33925_ok,t33926_ok]
  decide +kernel
def t5140 : CertTree := (.branch false t15088 [(1,t15089),(3,t15090),(6,t15091),(7,t15092),(8,t15093)])
theorem t5140_ok : checkTreeNode 11 72 6 [3,0,1,0,4,5,0,0,0,2] [] [] t5140 = true := by
  dsimp only [t5140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15088_ok,t15089_ok,t15090_ok,t15091_ok,t15092_ok,t15093_ok]
  decide +kernel
def t5139 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t5139_ok : checkTreeNode 11 72 6 [3,0,1,5,4,0,0,0,0,2] [] [] t5139 = true := by
  decide +kernel
def t5138 : CertTree := (.advance 1 3 t15087)
theorem t5138_ok : checkTreeNode 11 72 6 [3,5,1,0,4,0,0,0,0,2] [] [] t5138 = true := by
  dsimp only [t5138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15087_ok]
  decide +kernel
def t5137 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t5137_ok : checkTreeNode 11 72 6 [3,0,1,0,4,0,0,0,0,2] [5] [] t5137 = true := by
  decide +kernel
def t5089 : CertTree := (.advance 8 10 t14994)
theorem t5089_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,5,2,4] [] [] t5089 = true := by
  dsimp only [t5089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14994_ok]
  decide +kernel
def t5088 : CertTree := (.advance 8 10 t14993)
theorem t5088_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,0,2,4] [] [] t5088 = true := by
  dsimp only [t5088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14993_ok]
  decide +kernel
end Pure11L72
