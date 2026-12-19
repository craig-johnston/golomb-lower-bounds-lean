import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228375 : CertTree := (.conflictDup 3 5 7 9)
theorem t228375_ok : checkTreeNode 11 72 16 [3,6,4,15,1,11,8,14,2,5] [] [] t228375 = true := by
  decide +kernel
def t228374 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228374_ok : checkTreeNode 11 72 16 [3,6,4,0,1,11,8,14,2,5] [15] [] t228374 = true := by
  decide +kernel
def t225557 : CertTree := (.branch false t228374 [(3,t228375)])
theorem t225557_ok : checkTreeNode 11 72 15 [3,6,4,0,1,11,8,14,2,5] [] [] t225557 = true := by
  dsimp only [t225557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228374_ok,t228375_ok]
  decide +kernel
def t225556 : CertTree := (.conflictDup 2 5 5 7)
theorem t225556_ok : checkTreeNode 11 72 15 [3,6,4,14,1,11,8,0,2,5] [] [] t225556 = true := by
  decide +kernel
def t225555 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t225555_ok : checkTreeNode 11 72 15 [3,6,4,0,1,11,8,0,2,5] [14] [] t225555 = true := by
  decide +kernel
def t219767 : CertTree := (.conflictDup 5 7 7 10)
theorem t219767_ok : checkTreeNode 11 72 14 [3,7,12,0,1,4,13,9,2,6] [] [] t219767 = true := by
  decide +kernel
def t219766 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t219766_ok : checkTreeNode 11 72 14 [3,7,12,13,1,4,0,9,2,6] [] [] t219766 = true := by
  decide +kernel
def t219765 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219765_ok : checkTreeNode 11 72 14 [3,7,12,0,1,4,0,9,2,6] [13] [] t219765 = true := by
  decide +kernel
def t219764 : CertTree := (.conflictDup 4 7 7 10)
theorem t219764_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,9,13,2,6] [] [] t219764 = true := by
  decide +kernel
def t219763 : CertTree := (.conflictDup 1 3 5 7)
theorem t219763_ok : checkTreeNode 11 72 14 [3,7,13,4,1,11,9,0,2,6] [] [] t219763 = true := by
  decide +kernel
def t219762 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219762_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,9,0,2,6] [13] [] t219762 = true := by
  decide +kernel
def t219761 : CertTree := (.branch false t225555 [(3,t225556),(7,t225557)])
theorem t219761_ok : checkTreeNode 11 72 14 [3,6,4,0,1,11,8,0,2,5] [] [] t219761 = true := by
  dsimp only [t219761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225555_ok,t225556_ok,t225557_ok]
  decide +kernel
def t206742 : CertTree := (.conflictDup 4 7 7 10)
theorem t206742_ok : checkTreeNode 11 72 13 [3,7,0,0,1,4,12,9,2,6] [] [] t206742 = true := by
  decide +kernel
def t206741 : CertTree := (.conflictDup 3 6 7 10)
theorem t206741_ok : checkTreeNode 11 72 13 [3,7,0,12,1,4,0,9,2,6] [] [] t206741 = true := by
  decide +kernel
def t206740 : CertTree := (.branch false t219765 [(3,t219766),(6,t219767)])
theorem t206740_ok : checkTreeNode 11 72 13 [3,7,12,0,1,4,0,9,2,6] [] [] t206740 = true := by
  dsimp only [t206740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219765_ok,t219766_ok,t219767_ok]
  decide +kernel
def t206739 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t206739_ok : checkTreeNode 11 72 13 [3,7,0,0,1,4,0,9,2,6] [12] [] t206739 = true := by
  decide +kernel
def t206738 : CertTree := (.conflictDup 4 6 7 9)
theorem t206738_ok : checkTreeNode 11 72 13 [3,7,0,4,1,12,9,11,2,6] [] [] t206738 = true := by
  decide +kernel
def t206737 : CertTree := (.conflictDup 1 3 7 10)
theorem t206737_ok : checkTreeNode 11 72 13 [3,7,12,4,1,0,9,11,2,6] [] [] t206737 = true := by
  decide +kernel
def t206736 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206736_ok : checkTreeNode 11 72 13 [3,7,0,4,1,0,9,11,2,6] [12] [] t206736 = true := by
  decide +kernel
def t206735 : CertTree := (.branch false t219762 [(2,t219763),(7,t219764)])
theorem t206735_ok : checkTreeNode 11 72 13 [3,7,0,4,1,11,9,0,2,6] [] [] t206735 = true := by
  dsimp only [t206735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219762_ok,t219763_ok,t219764_ok]
  decide +kernel
def t206734 : CertTree := (.conflictDup 0 3 6 8)
theorem t206734_ok : checkTreeNode 11 72 13 [3,11,4,0,1,9,12,6,2,5] [] [] t206734 = true := by
  decide +kernel
def t206733 : CertTree := (.conflictDup 3 5 7 10)
theorem t206733_ok : checkTreeNode 11 72 13 [3,11,4,12,1,9,0,6,2,5] [] [] t206733 = true := by
  decide +kernel
def t206732 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206732_ok : checkTreeNode 11 72 13 [3,11,4,0,1,9,0,6,2,5] [12] [] t206732 = true := by
  decide +kernel
def t206731 : CertTree := (.advance 0 3 t219761)
theorem t206731_ok : checkTreeNode 11 72 13 [3,6,4,0,1,11,8,0,2,5] [] [] t206731 = true := by
  dsimp only [t206731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219761_ok]
  decide +kernel
def t206730 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t206730_ok : checkTreeNode 11 72 13 [3,11,4,0,1,9,12,5,2,6] [] [] t206730 = true := by
  decide +kernel
def t206729 : CertTree := (.conflictDup 3 5 7 10)
theorem t206729_ok : checkTreeNode 11 72 13 [3,11,4,12,1,9,0,5,2,6] [] [] t206729 = true := by
  decide +kernel
def t206728 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206728_ok : checkTreeNode 11 72 13 [3,11,4,0,1,9,0,5,2,6] [12] [] t206728 = true := by
  decide +kernel
def t182106 : CertTree := (.branch false t206739 [(2,t206740),(3,t206741),(6,t206742)])
theorem t182106_ok : checkTreeNode 11 72 12 [3,7,0,0,1,4,0,9,2,6] [] [] t182106 = true := by
  dsimp only [t182106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206739_ok,t206740_ok,t206741_ok,t206742_ok]
  decide +kernel
def t182105 : CertTree := (.conflictDup 0 3 7 10)
theorem t182105_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,0,11,2,6] [] [] t182105 = true := by
  decide +kernel
def t182104 : CertTree := (.conflictDup 1 3 4 7)
theorem t182104_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,11,0,2,6] [] [] t182104 = true := by
  decide +kernel
def t182103 : CertTree := (.conflictDup 1 3 3 6)
theorem t182103_ok : checkTreeNode 11 72 12 [3,7,9,11,1,4,0,0,2,6] [] [] t182103 = true := by
  decide +kernel
def t182102 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182102_ok : checkTreeNode 11 72 12 [3,7,9,0,1,4,0,0,2,6] [11] [] t182102 = true := by
  decide +kernel
def t182101 : CertTree := (.branch false t206736 [(2,t206737),(5,t206738)])
theorem t182101_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,9,11,2,6] [] [] t182101 = true := by
  dsimp only [t182101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206736_ok,t206737_ok,t206738_ok]
  decide +kernel
def t182100 : CertTree := (.advance 4 6 t206735)
theorem t182100_ok : checkTreeNode 11 72 12 [3,7,0,4,1,11,9,0,2,6] [] [] t182100 = true := by
  dsimp only [t182100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206735_ok]
  decide +kernel
def t182099 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182099_ok : checkTreeNode 11 72 12 [3,7,11,4,1,0,9,0,2,6] [] [] t182099 = true := by
  decide +kernel
def t182098 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182098_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,9,0,2,6] [11] [] t182098 = true := by
  decide +kernel
def t182097 : CertTree := (.dual 5 [(1,p 0xd14830e1882)] [])
theorem t182097_ok : checkTreeNode 11 72 12 [3,0,4,0,1,9,11,6,2,5] [] [] t182097 = true := by
  decide +kernel
def t182096 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t182096_ok : checkTreeNode 11 72 12 [3,0,4,11,1,9,0,6,2,5] [] [] t182096 = true := by
  decide +kernel
def t182095 : CertTree := (.branch false t206732 [(3,t206733),(6,t206734)])
theorem t182095_ok : checkTreeNode 11 72 12 [3,11,4,0,1,9,0,6,2,5] [] [] t182095 = true := by
  dsimp only [t182095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206732_ok,t206733_ok,t206734_ok]
  decide +kernel
def t182094 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182094_ok : checkTreeNode 11 72 12 [3,0,4,0,1,9,0,6,2,5] [11] [] t182094 = true := by
  decide +kernel
def t182093 : CertTree := (.conflictDup 0 3 7 9)
theorem t182093_ok : checkTreeNode 11 72 12 [3,6,4,0,1,0,8,11,2,5] [] [] t182093 = true := by
  decide +kernel
def t182092 : CertTree := (.advance 4 6 t206731)
theorem t182092_ok : checkTreeNode 11 72 12 [3,6,4,0,1,11,8,0,2,5] [] [] t182092 = true := by
  dsimp only [t182092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206731_ok]
  decide +kernel
def t182091 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t182091_ok : checkTreeNode 11 72 12 [3,6,4,11,1,0,8,0,2,5] [] [] t182091 = true := by
  decide +kernel
def t182090 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182090_ok : checkTreeNode 11 72 12 [3,6,4,0,1,0,8,0,2,5] [11] [] t182090 = true := by
  decide +kernel
def t182089 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182089_ok : checkTreeNode 11 72 12 [3,0,4,0,1,9,11,5,2,6] [] [] t182089 = true := by
  decide +kernel
def t182088 : CertTree := (.dual 10000 [(833,p 0x2a49cc24e5162882),(834,p 0x20e70e1882)] [])
theorem t182088_ok : checkTreeNode 11 72 12 [3,0,4,11,1,9,0,5,2,6] [] [] t182088 = true := by
  decide +kernel
def t182087 : CertTree := (.branch false t206728 [(3,t206729),(6,t206730)])
theorem t182087_ok : checkTreeNode 11 72 12 [3,11,4,0,1,9,0,5,2,6] [] [] t182087 = true := by
  dsimp only [t182087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206728_ok,t206729_ok,t206730_ok]
  decide +kernel
def t182086 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182086_ok : checkTreeNode 11 72 12 [3,0,4,0,1,9,0,5,2,6] [11] [] t182086 = true := by
  decide +kernel
def t148933 : CertTree := (.conflictDup 0 2 7 9)
theorem t148933_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,0,10,2,6] [] [] t148933 = true := by
  decide +kernel
def t148932 : CertTree := (.dual 9998 [(714,p 0x15290714830a41478e41862083102),(715,p 0x4a10)] [])
theorem t148932_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,10,0,2,6] [] [] t148932 = true := by
  decide +kernel
def t148931 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t148931_ok : checkTreeNode 11 72 11 [3,9,7,10,1,4,0,0,2,6] [] [] t148931 = true := by
  decide +kernel
def t148930 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148930_ok : checkTreeNode 11 72 11 [3,9,7,0,1,4,0,0,2,6] [10] [] t148930 = true := by
  decide +kernel
def t148929 : CertTree := (.advance 7 9 t182106)
theorem t148929_ok : checkTreeNode 11 72 11 [3,7,0,0,1,4,0,9,2,6] [] [] t148929 = true := by
  dsimp only [t148929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182106_ok]
  decide +kernel
def t148928 : CertTree := (.branch false t182102 [(3,t182103),(6,t182104),(7,t182105)])
theorem t148928_ok : checkTreeNode 11 72 11 [3,7,9,0,1,4,0,0,2,6] [] [] t148928 = true := by
  dsimp only [t148928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182102_ok,t182103_ok,t182104_ok,t182105_ok]
  decide +kernel
def t148927 : CertTree := (.branch false t182098 [(2,t182099),(5,t182100),(7,t182101)])
theorem t148927_ok : checkTreeNode 11 72 11 [3,7,0,4,1,0,9,0,2,6] [] [] t148927 = true := by
  dsimp only [t148927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182098_ok,t182099_ok,t182100_ok,t182101_ok]
  decide +kernel
def t148926 : CertTree := (.branch false t182094 [(1,t182095),(3,t182096),(6,t182097)])
theorem t148926_ok : checkTreeNode 11 72 11 [3,0,4,0,1,9,0,6,2,5] [] [] t148926 = true := by
  dsimp only [t148926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182094_ok,t182095_ok,t182096_ok,t182097_ok]
  decide +kernel
def t148925 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148925_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,6,10,2,5] [] [] t148925 = true := by
  decide +kernel
def t148924 : CertTree := (.conflictDup 2 4 5 7)
theorem t148924_ok : checkTreeNode 11 72 11 [3,0,4,10,1,8,6,0,2,5] [] [] t148924 = true := by
  decide +kernel
def t148923 : CertTree := (.conflictDup 1 3 5 7)
theorem t148923_ok : checkTreeNode 11 72 11 [3,10,4,0,1,8,6,0,2,5] [] [] t148923 = true := by
  decide +kernel
def t148922 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148922_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,6,0,2,5] [10] [] t148922 = true := by
  decide +kernel
def t148921 : CertTree := (.branch false t182090 [(3,t182091),(5,t182092),(7,t182093)])
theorem t148921_ok : checkTreeNode 11 72 11 [3,6,4,0,1,0,8,0,2,5] [] [] t148921 = true := by
  dsimp only [t148921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182090_ok,t182091_ok,t182092_ok,t182093_ok]
  decide +kernel
def t148920 : CertTree := (.branch false t182086 [(1,t182087),(3,t182088),(6,t182089)])
theorem t148920_ok : checkTreeNode 11 72 11 [3,0,4,0,1,9,0,5,2,6] [] [] t148920 = true := by
  dsimp only [t148920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182086_ok,t182087_ok,t182088_ok,t182089_ok]
  decide +kernel
def t148919 : CertTree := (.conflictDup 1 3 7 9)
theorem t148919_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,0,10,2,7] [] [] t148919 = true := by
  decide +kernel
def t148918 : CertTree := (.conflictDup 0 3 5 7)
theorem t148918_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,10,0,2,7] [] [] t148918 = true := by
  decide +kernel
def t148917 : CertTree := (.conflictDup 0 2 3 5)
theorem t148917_ok : checkTreeNode 11 72 11 [3,8,4,10,1,5,0,0,2,7] [] [] t148917 = true := by
  decide +kernel
def t148916 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148916_ok : checkTreeNode 11 72 11 [3,8,4,0,1,5,0,0,2,7] [10] [] t148916 = true := by
  decide +kernel
def t109730 : CertTree := (.dual 14 [(1,p 0x1528e614728f1c831a3082)] [])
theorem t109730_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,0,9,2,6] [] [] t109730 = true := by
  decide +kernel
def t109729 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t109729_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,9,0,2,6] [] [] t109729 = true := by
  decide +kernel
def t109728 : CertTree := (.dual 2 [(1,p 0x4cf1ce60a1082)] [])
theorem t109728_ok : checkTreeNode 11 72 10 [3,0,7,9,1,4,0,0,2,6] [] [] t109728 = true := by
  decide +kernel
def t109727 : CertTree := (.branch false t148930 [(3,t148931),(6,t148932),(7,t148933)])
theorem t109727_ok : checkTreeNode 11 72 10 [3,9,7,0,1,4,0,0,2,6] [] [] t109727 = true := by
  dsimp only [t109727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148930_ok,t148931_ok,t148932_ok,t148933_ok]
  decide +kernel
def t109726 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109726_ok : checkTreeNode 11 72 10 [3,0,7,0,1,4,0,0,2,6] [9] [] t109726 = true := by
  decide +kernel
def t109725 : CertTree := (.advance 0 2 t148929)
theorem t109725_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,0,9,2,6] [] [] t109725 = true := by
  dsimp only [t109725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148929_ok]
  decide +kernel
def t109724 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t109724_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,9,0,2,6] [] [] t109724 = true := by
  decide +kernel
def t109723 : CertTree := (.conflictDup 0 2 3 5)
theorem t109723_ok : checkTreeNode 11 72 10 [3,7,0,9,1,4,0,0,2,6] [] [] t109723 = true := by
  decide +kernel
def t109722 : CertTree := (.advance 0 2 t148928)
theorem t109722_ok : checkTreeNode 11 72 10 [3,7,9,0,1,4,0,0,2,6] [] [] t109722 = true := by
  dsimp only [t109722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148928_ok]
  decide +kernel
def t109721 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109721_ok : checkTreeNode 11 72 10 [3,7,0,0,1,4,0,0,2,6] [9] [] t109721 = true := by
  decide +kernel
def t109720 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t109720_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,0,9,2,6] [] [] t109720 = true := by
  decide +kernel
def t109719 : CertTree := (.advance 0 2 t148927)
theorem t109719_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,9,0,2,6] [] [] t109719 = true := by
  dsimp only [t109719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148927_ok]
  decide +kernel
def t109718 : CertTree := (.conflictDup 0 2 4 6)
theorem t109718_ok : checkTreeNode 11 72 10 [3,7,0,4,1,9,0,0,2,6] [] [] t109718 = true := by
  decide +kernel
def t109717 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t109717_ok : checkTreeNode 11 72 10 [3,7,9,4,1,0,0,0,2,6] [] [] t109717 = true := by
  decide +kernel
def t109716 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109716_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,0,0,2,6] [9] [] t109716 = true := by
  decide +kernel
def t109715 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t109715_ok : checkTreeNode 11 72 10 [3,0,4,0,1,0,9,6,2,5] [] [] t109715 = true := by
  decide +kernel
def t109714 : CertTree := (.advance 4 6 t148926)
theorem t109714_ok : checkTreeNode 11 72 10 [3,0,4,0,1,9,0,6,2,5] [] [] t109714 = true := by
  dsimp only [t109714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148926_ok]
  decide +kernel
def t109713 : CertTree := (.conflictDup 2 4 7 10)
theorem t109713_ok : checkTreeNode 11 72 10 [3,0,4,9,1,0,0,6,2,5] [] [] t109713 = true := by
  decide +kernel
def t109712 : CertTree := (.conflictDup 1 3 7 10)
theorem t109712_ok : checkTreeNode 11 72 10 [3,9,4,0,1,0,0,6,2,5] [] [] t109712 = true := by
  decide +kernel
def t109711 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t109711_ok : checkTreeNode 11 72 10 [3,0,4,0,1,0,0,6,2,5] [9] [] t109711 = true := by
  decide +kernel
def t109710 : CertTree := (.branch false t148922 [(1,t148923),(3,t148924),(7,t148925)])
theorem t109710_ok : checkTreeNode 11 72 10 [3,0,4,0,1,8,6,0,2,5] [] [] t109710 = true := by
  dsimp only [t109710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148922_ok,t148923_ok,t148924_ok,t148925_ok]
  decide +kernel
def t109709 : CertTree := (.conflictDup 0 2 7 9)
theorem t109709_ok : checkTreeNode 11 72 10 [3,8,4,0,1,0,6,9,2,5] [] [] t109709 = true := by
  decide +kernel
def t109708 : CertTree := (.conflictDup 0 3 5 7)
theorem t109708_ok : checkTreeNode 11 72 10 [3,8,4,0,1,9,6,0,2,5] [] [] t109708 = true := by
  decide +kernel
def t109707 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109707_ok : checkTreeNode 11 72 10 [3,8,4,9,1,0,6,0,2,5] [] [] t109707 = true := by
  decide +kernel
def t109706 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109706_ok : checkTreeNode 11 72 10 [3,8,4,0,1,0,6,0,2,5] [9] [] t109706 = true := by
  decide +kernel
def t109705 : CertTree := (.advance 1 3 t148921)
theorem t109705_ok : checkTreeNode 11 72 10 [3,6,4,0,1,0,8,0,2,5] [] [] t109705 = true := by
  dsimp only [t109705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148921_ok]
  decide +kernel
def t109704 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t109704_ok : checkTreeNode 11 72 10 [3,0,4,0,1,0,9,5,2,6] [] [] t109704 = true := by
  decide +kernel
def t109703 : CertTree := (.advance 4 6 t148920)
theorem t109703_ok : checkTreeNode 11 72 10 [3,0,4,0,1,9,0,5,2,6] [] [] t109703 = true := by
  dsimp only [t109703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148920_ok]
  decide +kernel
def t109702 : CertTree := (.conflictDup 2 4 7 10)
theorem t109702_ok : checkTreeNode 11 72 10 [3,0,4,9,1,0,0,5,2,6] [] [] t109702 = true := by
  decide +kernel
def t109701 : CertTree := (.conflictDup 1 3 7 10)
theorem t109701_ok : checkTreeNode 11 72 10 [3,9,4,0,1,0,0,5,2,6] [] [] t109701 = true := by
  decide +kernel
def t109700 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t109700_ok : checkTreeNode 11 72 10 [3,0,4,0,1,0,0,5,2,6] [9] [] t109700 = true := by
  decide +kernel
def t109699 : CertTree := (.conflictDup 1 3 7 9)
theorem t109699_ok : checkTreeNode 11 72 10 [3,7,4,0,1,0,5,9,2,6] [] [] t109699 = true := by
  decide +kernel
def t109698 : CertTree := (.conflictDup 0 3 5 7)
theorem t109698_ok : checkTreeNode 11 72 10 [3,7,4,0,1,9,5,0,2,6] [] [] t109698 = true := by
  decide +kernel
def t109697 : CertTree := (.conflictDup 0 2 3 5)
theorem t109697_ok : checkTreeNode 11 72 10 [3,7,4,9,1,0,5,0,2,6] [] [] t109697 = true := by
  decide +kernel
def t109696 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109696_ok : checkTreeNode 11 72 10 [3,7,4,0,1,0,5,0,2,6] [9] [] t109696 = true := by
  decide +kernel
def t109695 : CertTree := (.branch false t148916 [(3,t148917),(6,t148918),(7,t148919)])
theorem t109695_ok : checkTreeNode 11 72 10 [3,8,4,0,1,5,0,0,2,7] [] [] t109695 = true := by
  dsimp only [t109695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148916_ok,t148917_ok,t148918_ok,t148919_ok]
  decide +kernel
def t70157 : CertTree := (.branch false t109726 [(1,t109727),(3,t109728),(6,t109729),(7,t109730)])
theorem t70157_ok : checkTreeNode 11 72 9 [3,0,7,0,1,4,0,0,2,6] [] [] t70157 = true := by
  dsimp only [t70157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109726_ok,t109727_ok,t109728_ok,t109729_ok,t109730_ok]
  decide +kernel
def t70156 : CertTree := (.branch false t109721 [(2,t109722),(3,t109723),(6,t109724),(7,t109725)])
theorem t70156_ok : checkTreeNode 11 72 9 [3,7,0,0,1,4,0,0,2,6] [] [] t70156 = true := by
  dsimp only [t70156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109721_ok,t109722_ok,t109723_ok,t109724_ok,t109725_ok]
  decide +kernel
def t70155 : CertTree := (.branch false t109716 [(2,t109717),(5,t109718),(6,t109719),(7,t109720)])
theorem t70155_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,0,0,2,6] [] [] t70155 = true := by
  dsimp only [t70155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109716_ok,t109717_ok,t109718_ok,t109719_ok,t109720_ok]
  decide +kernel
def t70154 : CertTree := (.branch false t109711 [(1,t109712),(3,t109713),(5,t109714),(6,t109715)])
theorem t70154_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,0,6,2,5] [] [] t70154 = true := by
  dsimp only [t70154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109711_ok,t109712_ok,t109713_ok,t109714_ok,t109715_ok]
  decide +kernel
def t70153 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70153_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,6,8,2,5] [] [] t70153 = true := by
  decide +kernel
def t70152 : CertTree := (.advance 4 6 t109710)
theorem t70152_ok : checkTreeNode 11 72 9 [3,0,4,0,1,8,6,0,2,5] [] [] t70152 = true := by
  dsimp only [t70152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109710_ok]
  decide +kernel
def t70151 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t70151_ok : checkTreeNode 11 72 9 [3,0,4,8,1,0,6,0,2,5] [] [] t70151 = true := by
  decide +kernel
def t70150 : CertTree := (.branch false t109706 [(3,t109707),(5,t109708),(7,t109709)])
theorem t70150_ok : checkTreeNode 11 72 9 [3,8,4,0,1,0,6,0,2,5] [] [] t70150 = true := by
  dsimp only [t70150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109706_ok,t109707_ok,t109708_ok,t109709_ok]
  decide +kernel
def t70149 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70149_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,6,0,2,5] [8] [] t70149 = true := by
  decide +kernel
def t70148 : CertTree := (.conflictDup 1 3 7 9)
theorem t70148_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,0,8,2,5] [] [] t70148 = true := by
  decide +kernel
def t70147 : CertTree := (.advance 0 2 t109705)
theorem t70147_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,8,0,2,5] [] [] t70147 = true := by
  dsimp only [t70147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109705_ok]
  decide +kernel
def t70146 : CertTree := (.conflictDup 0 2 4 6)
theorem t70146_ok : checkTreeNode 11 72 9 [3,6,4,0,1,8,0,0,2,5] [] [] t70146 = true := by
  decide +kernel
def t70145 : CertTree := (.conflictDup 0 2 3 5)
theorem t70145_ok : checkTreeNode 11 72 9 [3,6,4,8,1,0,0,0,2,5] [] [] t70145 = true := by
  decide +kernel
def t70144 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70144_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,0,0,2,5] [8] [] t70144 = true := by
  decide +kernel
def t70143 : CertTree := (.branch false t109700 [(1,t109701),(3,t109702),(5,t109703),(6,t109704)])
theorem t70143_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,0,5,2,6] [] [] t70143 = true := by
  dsimp only [t70143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109700_ok,t109701_ok,t109702_ok,t109703_ok,t109704_ok]
  decide +kernel
def t70142 : CertTree := (.branch false t109696 [(3,t109697),(5,t109698),(7,t109699)])
theorem t70142_ok : checkTreeNode 11 72 9 [3,7,4,0,1,0,5,0,2,6] [] [] t70142 = true := by
  dsimp only [t70142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109696_ok,t109697_ok,t109698_ok,t109699_ok]
  decide +kernel
def t70141 : CertTree := (.dual 9997 [(714,p 0x1528e614729118831a3082),(2857,p 0x1084)] [])
theorem t70141_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,8,2,7] [] [] t70141 = true := by
  decide +kernel
def t70140 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70140_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,8,0,2,7] [] [] t70140 = true := by
  decide +kernel
def t70139 : CertTree := (.conflictDup 3 5 8 10)
theorem t70139_ok : checkTreeNode 11 72 9 [3,0,4,8,1,5,0,0,2,7] [] [] t70139 = true := by
  decide +kernel
def t70138 : CertTree := (.advance 8 10 t109695)
theorem t70138_ok : checkTreeNode 11 72 9 [3,8,4,0,1,5,0,0,2,7] [] [] t70138 = true := by
  dsimp only [t70138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109695_ok]
  decide +kernel
def t70137 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t70137_ok : checkTreeNode 11 72 9 [3,0,4,0,1,5,0,0,2,7] [8] [] t70137 = true := by
  decide +kernel
def t38401 : CertTree := (.dual 9999 [(769,p 0x2a51cc28e51e69a2882),(257,p 0x1a38a1082),(1282,p 0x38a1082)] [])
theorem t38401_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,7,2,6] [] [] t38401 = true := by
  decide +kernel
def t38400 : CertTree := (.dual 9999 [(625,p 0x54a41c520c29051e79a3082),(208,p 0x54a41c520c29051e58e1882),(834,p 0x38a1082)] [])
theorem t38400_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,7,0,2,6] [] [] t38400 = true := by
  decide +kernel
def t38399 : CertTree := (.conflictDup 3 5 8 10)
theorem t38399_ok : checkTreeNode 11 72 8 [3,0,0,7,1,4,0,0,2,6] [] [] t38399 = true := by
  decide +kernel
def t38398 : CertTree := (.advance 8 10 t70157)
theorem t38398_ok : checkTreeNode 11 72 8 [3,0,7,0,1,4,0,0,2,6] [] [] t38398 = true := by
  dsimp only [t38398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70157_ok]
  decide +kernel
def t38397 : CertTree := (.advance 8 10 t70156)
theorem t38397_ok : checkTreeNode 11 72 8 [3,7,0,0,1,4,0,0,2,6] [] [] t38397 = true := by
  dsimp only [t38397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70156_ok]
  decide +kernel
def t38396 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t38396_ok : checkTreeNode 11 72 8 [3,0,0,0,1,4,0,0,2,6] [7] [] t38396 = true := by
  decide +kernel
def t38395 : CertTree := (.dual 9 [(1,p 0x2668c628631058e1082),(1,p 0x1134631458a1082),(2,p 0x1134631438a1082)] [])
theorem t38395_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,7,2,6] [] [] t38395 = true := by
  decide +kernel
def t38394 : CertTree := (.dual 10003 [(769,p 0x54a41c99262873106962882),(257,p 0x54a41c78e62873105962882),(384,p 0x25080a1082),(1026,p 0x1084)] [])
theorem t38394_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,7,0,2,6] [] [] t38394 = true := by
  decide +kernel
def t38393 : CertTree := (.conflictDup 4 6 8 10)
theorem t38393_ok : checkTreeNode 11 72 8 [3,0,0,4,1,7,0,0,2,6] [] [] t38393 = true := by
  decide +kernel
def t38392 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t38392_ok : checkTreeNode 11 72 8 [3,0,7,4,1,0,0,0,2,6] [] [] t38392 = true := by
  decide +kernel
def t38391 : CertTree := (.advance 8 10 t70155)
theorem t38391_ok : checkTreeNode 11 72 8 [3,7,0,4,1,0,0,0,2,6] [] [] t38391 = true := by
  dsimp only [t38391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70155_ok]
  decide +kernel
def t38390 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t38390_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,0,2,6] [7] [] t38390 = true := by
  decide +kernel
def t38389 : CertTree := (.advance 7 9 t70154)
theorem t38389_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,6,2,5] [] [] t38389 = true := by
  dsimp only [t38389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70154_ok]
  decide +kernel
def t38388 : CertTree := (.branch false t70149 [(1,t70150),(3,t70151),(5,t70152),(7,t70153)])
theorem t38388_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,6,0,2,5] [] [] t38388 = true := by
  dsimp only [t38388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70149_ok,t70150_ok,t70151_ok,t70152_ok,t70153_ok]
  decide +kernel
def t38387 : CertTree := (.branch false t70144 [(3,t70145),(5,t70146),(6,t70147),(7,t70148)])
theorem t38387_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,0,2,5] [] [] t38387 = true := by
  dsimp only [t38387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70144_ok,t70145_ok,t70146_ok,t70147_ok,t70148_ok]
  decide +kernel
def t38386 : CertTree := (.advance 8 10 t70143)
theorem t38386_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,5,2,6] [] [] t38386 = true := by
  dsimp only [t38386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70143_ok]
  decide +kernel
def t38385 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38385_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,7,2,6] [] [] t38385 = true := by
  decide +kernel
def t38384 : CertTree := (.conflictDup 4 6 8 10)
theorem t38384_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,5,0,2,6] [] [] t38384 = true := by
  decide +kernel
def t38383 : CertTree := (.conflictDup 3 5 8 10)
theorem t38383_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,5,0,2,6] [] [] t38383 = true := by
  decide +kernel
def t38382 : CertTree := (.advance 8 10 t70142)
theorem t38382_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,5,0,2,6] [] [] t38382 = true := by
  dsimp only [t38382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70142_ok]
  decide +kernel
def t38381 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38381_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,5,0,2,6] [7] [] t38381 = true := by
  decide +kernel
def t38380 : CertTree := (.conflictDup 0 2 8 10)
theorem t38380_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,0,2,7] [] [] t38380 = true := by
  decide +kernel
def t38379 : CertTree := (.conflictDup 0 2 7 9)
theorem t38379_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,7,2,0] [] [] t38379 = true := by
  decide +kernel
def t38378 : CertTree := (.conflictDup 0 3 4 7)
theorem t38378_ok : checkTreeNode 11 72 8 [3,6,4,0,1,7,5,0,2,0] [] [] t38378 = true := by
  decide +kernel
def t38377 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t38377_ok : checkTreeNode 11 72 8 [3,6,4,7,1,0,5,0,2,0] [] [] t38377 = true := by
  decide +kernel
def t38376 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38376_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,5,0,2,0] [7] [] t38376 = true := by
  decide +kernel
def t38375 : CertTree := (.branch false t70137 [(1,t70138),(3,t70139),(6,t70140),(7,t70141)])
theorem t38375_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,0,2,7] [] [] t38375 = true := by
  dsimp only [t38375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70137_ok,t70138_ok,t70139_ok,t70140_ok,t70141_ok]
  decide +kernel
def t38374 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t38374_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,7,2,0] [] [] t38374 = true := by
  decide +kernel
def t38373 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t38373_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,7,0,2,0] [] [] t38373 = true := by
  decide +kernel
def t38372 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t38372_ok : checkTreeNode 11 72 8 [3,0,4,7,1,5,0,0,2,0] [] [] t38372 = true := by
  decide +kernel
def t38371 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t38371_ok : checkTreeNode 11 72 8 [3,7,4,0,1,5,0,0,2,0] [] [] t38371 = true := by
  decide +kernel
def t38370 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t38370_ok : checkTreeNode 11 72 8 [3,0,4,0,1,5,0,0,2,0] [7] [] t38370 = true := by
  decide +kernel
def t38369 : CertTree := (.conflictDup 1 3 8 10)
theorem t38369_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,0,2,7] [] [] t38369 = true := by
  decide +kernel
def t38368 : CertTree := (.conflictDup 1 3 7 9)
theorem t38368_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,7,2,0] [] [] t38368 = true := by
  decide +kernel
def t38367 : CertTree := (.conflictDup 0 2 4 6)
theorem t38367_ok : checkTreeNode 11 72 8 [3,5,4,0,1,7,6,0,2,0] [] [] t38367 = true := by
  decide +kernel
def t38366 : CertTree := (.conflictDup 0 2 3 5)
theorem t38366_ok : checkTreeNode 11 72 8 [3,5,4,7,1,0,6,0,2,0] [] [] t38366 = true := by
  decide +kernel
def t38365 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38365_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,6,0,2,0] [7] [] t38365 = true := by
  decide +kernel
def t18384 : CertTree := (.branch false t38396 [(1,t38397),(2,t38398),(3,t38399),(6,t38400),(7,t38401)])
theorem t18384_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,0,2,6] [] [] t18384 = true := by
  dsimp only [t18384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38396_ok,t38397_ok,t38398_ok,t38399_ok,t38400_ok,t38401_ok]
  decide +kernel
def t18383 : CertTree := (.dual 9998 [(714,p 0x2a529229482a51cc28e52269a3082),(1429,p 0x54a52438a1082)] [])
theorem t18383_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,6,2,0] [] [] t18383 = true := by
  decide +kernel
def t18382 : CertTree := (.dual 10005 [(556,p 0x2a529254a41c520c29051e69a3082),(555,p 0x2a529229081a38e1882),(556,p 0x2a529229081638e1882),(3333,p 0x5294)] [])
theorem t18382_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,6,0,2,0] [] [] t18382 = true := by
  decide +kernel
def t18381 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t18381_ok : checkTreeNode 11 72 7 [3,0,0,6,1,4,0,0,2,0] [] [] t18381 = true := by
  decide +kernel
def t18380 : CertTree := (.dual 10003 [(270,p 0x2a529255528e614728f18831a3082),(271,p 0x2a529255528e614728f18831a2882),(270,p 0x2a529255524e612728f18831a2882),(811,p 0x2a529221080a1082),(810,p 0xa5281084)] [])
theorem t18380_ok : checkTreeNode 11 72 7 [3,0,6,0,1,4,0,0,2,0] [] [] t18380 = true := by
  decide +kernel
def t18379 : CertTree := (.dual 9998 [(769,p 0x2a529255528e614728f34618830c2),(385,p 0xa94a48942018c6),(384,p 0x54a52418c6)] [])
theorem t18379_ok : checkTreeNode 11 72 7 [3,6,0,0,1,4,0,0,2,0] [] [] t18379 = true := by
  decide +kernel
def t18378 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t18378_ok : checkTreeNode 11 72 7 [3,0,0,0,1,4,0,0,2,0] [6] [] t18378 = true := by
  decide +kernel
def t18377 : CertTree := (.branch false t38390 [(1,t38391),(2,t38392),(5,t38393),(6,t38394),(7,t38395)])
theorem t18377_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,0,2,6] [] [] t18377 = true := by
  dsimp only [t18377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38390_ok,t38391_ok,t38392_ok,t38393_ok,t38394_ok,t38395_ok]
  decide +kernel
def t18376 : CertTree := (.dual 10000 [(333,p 0x2a529229482a99262883106962882),(667,p 0x2a529229482668c628631058e1082),(1333,p 0x2a529229482268c628631058a1082),(1334,p 0x2a52921ce70a1082)] [])
theorem t18376_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,6,2,0] [] [] t18376 = true := by
  decide +kernel
def t18375 : CertTree := (.dual 9998 [(357,p 0x2a529254a41ca9262893106962882),(714,p 0x2a529254a41c88e62873105962882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18375_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,6,0,2,0] [] [] t18375 = true := by
  decide +kernel
def t18374 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t18374_ok : checkTreeNode 11 72 7 [3,0,0,4,1,6,0,0,2,0] [] [] t18374 = true := by
  decide +kernel
def t18373 : CertTree := (.dual 50 [(2,p 0x2a5292555549314498818c31a2882),(1,p 0x2a5292555447314398818c3162882),(2,p 0x1529492aa9e398a1cc4162882),(3,p 0xa94a4884201084),(2,p 0x14a5084201084),(3,p 0xa5281084),(17,p 0x5294)] [])
theorem t18373_ok : checkTreeNode 11 72 7 [3,0,6,4,1,0,0,0,2,0] [] [] t18373 = true := by
  decide +kernel
def t18372 : CertTree := (.dual 9999 [(270,p 0x2a52925554c9314398834518828c2),(811,p 0x2a52925553c731439882c518828c2),(1081,p 0x1529492679a318a),(270,p 0x1529492239ce)] [])
theorem t18372_ok : checkTreeNode 11 72 7 [3,6,0,4,1,0,0,0,2,0] [] [] t18372 = true := by
  decide +kernel
def t18371 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t18371_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,0,2,0] [6] [] t18371 = true := by
  decide +kernel
def t18370 : CertTree := (.advance 8 10 t38389)
theorem t18370_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,6,2,5] [] [] t18370 = true := by
  dsimp only [t18370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38389_ok]
  decide +kernel
def t18369 : CertTree := (.advance 8 10 t38388)
theorem t18369_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,0,2,5] [] [] t18369 = true := by
  dsimp only [t18369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38388_ok]
  decide +kernel
def t18368 : CertTree := (.conflictDup 4 6 8 10)
theorem t18368_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,0,2,5] [] [] t18368 = true := by
  decide +kernel
def t18367 : CertTree := (.conflictDup 3 5 8 10)
theorem t18367_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,0,2,5] [] [] t18367 = true := by
  decide +kernel
def t18366 : CertTree := (.advance 8 10 t38387)
theorem t18366_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,0,2,5] [] [] t18366 = true := by
  dsimp only [t18366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38387_ok]
  decide +kernel
def t18365 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18365_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,0,2,5] [6] [] t18365 = true := by
  decide +kernel
def t18364 : CertTree := (.advance 7 9 t38386)
theorem t18364_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,5,2,6] [] [] t18364 = true := by
  dsimp only [t18364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38386_ok]
  decide +kernel
def t18363 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18363_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,5,2,0] [] [] t18363 = true := by
  decide +kernel
def t18362 : CertTree := (.conflictDup 4 6 7 9)
theorem t18362_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,5,2,0] [] [] t18362 = true := by
  decide +kernel
def t18361 : CertTree := (.conflictDup 3 5 7 9)
theorem t18361_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,5,2,0] [] [] t18361 = true := by
  decide +kernel
def t18360 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t18360_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,5,2,0] [] [] t18360 = true := by
  decide +kernel
def t18359 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t18359_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,5,2,0] [6] [] t18359 = true := by
  decide +kernel
def t18358 : CertTree := (.branch false t38381 [(1,t38382),(3,t38383),(5,t38384),(7,t38385)])
theorem t18358_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,0,2,6] [] [] t18358 = true := by
  dsimp only [t18358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38381_ok,t38382_ok,t38383_ok,t38384_ok,t38385_ok]
  decide +kernel
def t18357 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18357_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,6,2,0] [] [] t18357 = true := by
  decide +kernel
def t18356 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t18356_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,5,0,2,0] [] [] t18356 = true := by
  decide +kernel
def t18355 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18355_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,5,0,2,0] [] [] t18355 = true := by
  decide +kernel
def t18354 : CertTree := (.branch false t38376 [(3,t38377),(5,t38378),(7,t38379),(9,t38380)])
theorem t18354_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,5,0,2,0] [] [] t18354 = true := by
  dsimp only [t18354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38376_ok,t38377_ok,t38378_ok,t38379_ok,t38380_ok]
  decide +kernel
def t18353 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18353_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,5,0,2,0] [6] [] t18353 = true := by
  decide +kernel
def t18352 : CertTree := (.branch false t38370 [(1,t38371),(3,t38372),(6,t38373),(7,t38374),(9,t38375)])
theorem t18352_ok : checkTreeNode 11 72 7 [3,0,4,0,1,5,0,0,2,0] [] [] t18352 = true := by
  dsimp only [t18352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38370_ok,t38371_ok,t38372_ok,t38373_ok,t38374_ok,t38375_ok]
  decide +kernel
def t18351 : CertTree := (.conflictDup 0 2 8 10)
theorem t18351_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,0,2,6] [] [] t18351 = true := by
  decide +kernel
def t18350 : CertTree := (.conflictDup 0 2 7 9)
theorem t18350_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,6,2,0] [] [] t18350 = true := by
  decide +kernel
def t18349 : CertTree := (.branch false t38365 [(3,t38366),(5,t38367),(7,t38368),(9,t38369)])
theorem t18349_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,6,0,2,0] [] [] t18349 = true := by
  dsimp only [t18349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38365_ok,t38366_ok,t38367_ok,t38368_ok,t38369_ok]
  decide +kernel
def t18348 : CertTree := (.dual 10000 [(1111,p 0x1529492a98e730739468a41852082902),(2222,p 0x1529492639ce),(2223,p 0xa52839ce)] [])
theorem t18348_ok : checkTreeNode 11 72 7 [3,5,4,0,1,6,0,0,2,0] [] [] t18348 = true := by
  decide +kernel
def t18347 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t18347_ok : checkTreeNode 11 72 7 [3,5,4,6,1,0,0,0,2,0] [] [] t18347 = true := by
  decide +kernel
def t18346 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t18346_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,0,0,2,0] [6] [] t18346 = true := by
  decide +kernel
def t6659 : CertTree := (.branch false t18378 [(1,t18379),(2,t18380),(3,t18381),(6,t18382),(7,t18383),(9,t18384)])
theorem t6659_ok : checkTreeNode 11 72 6 [3,0,0,0,1,4,0,0,2,0] [] [] t6659 = true := by
  dsimp only [t6659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18378_ok,t18379_ok,t18380_ok,t18381_ok,t18382_ok,t18383_ok,t18384_ok]
  decide +kernel
def t6658 : CertTree := (.branch false t18371 [(1,t18372),(2,t18373),(5,t18374),(6,t18375),(7,t18376),(9,t18377)])
theorem t6658_ok : checkTreeNode 11 72 6 [3,0,0,4,1,0,0,0,2,0] [] [] t6658 = true := by
  dsimp only [t6658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18371_ok,t18372_ok,t18373_ok,t18374_ok,t18375_ok,t18376_ok,t18377_ok]
  decide +kernel
def t6657 : CertTree := (.branch false t18365 [(1,t18366),(3,t18367),(5,t18368),(6,t18369),(7,t18370)])
theorem t6657_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,0,2,5] [] [] t6657 = true := by
  dsimp only [t6657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18365_ok,t18366_ok,t18367_ok,t18368_ok,t18369_ok,t18370_ok]
  decide +kernel
def t6656 : CertTree := (.branch false t18359 [(1,t18360),(3,t18361),(5,t18362),(6,t18363),(9,t18364)])
theorem t6656_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,5,2,0] [] [] t6656 = true := by
  dsimp only [t6656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18359_ok,t18360_ok,t18361_ok,t18362_ok,t18363_ok,t18364_ok]
  decide +kernel
def t6655 : CertTree := (.branch false t18353 [(1,t18354),(3,t18355),(5,t18356),(7,t18357),(9,t18358)])
theorem t6655_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,5,0,2,0] [] [] t6655 = true := by
  dsimp only [t6655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18353_ok,t18354_ok,t18355_ok,t18356_ok,t18357_ok,t18358_ok]
  decide +kernel
def t6654 : CertTree := (.advance 4 6 t18352)
theorem t6654_ok : checkTreeNode 11 72 6 [3,0,4,0,1,5,0,0,2,0] [] [] t6654 = true := by
  dsimp only [t6654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18352_ok]
  decide +kernel
def t6653 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882),(2344,p 0x5294)] [])
theorem t6653_ok : checkTreeNode 11 72 6 [3,0,4,5,1,0,0,0,2,0] [] [] t6653 = true := by
  decide +kernel
def t6652 : CertTree := (.branch false t18346 [(3,t18347),(5,t18348),(6,t18349),(7,t18350),(9,t18351)])
theorem t6652_ok : checkTreeNode 11 72 6 [3,5,4,0,1,0,0,0,2,0] [] [] t6652 = true := by
  dsimp only [t6652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18346_ok,t18347_ok,t18348_ok,t18349_ok,t18350_ok,t18351_ok]
  decide +kernel
def t6651 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6651_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,0,2,0] [5] [] t6651 = true := by
  decide +kernel
def t1889 : CertTree := (.advance 4 6 t6659)
theorem t1889_ok : checkTreeNode 11 72 5 [3,0,0,0,1,4,0,0,2,0] [] [] t1889 = true := by
  dsimp only [t1889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6659_ok]
  decide +kernel
def t1888 : CertTree := (.advance 3 5 t6658)
theorem t1888_ok : checkTreeNode 11 72 5 [3,0,0,4,1,0,0,0,2,0] [] [] t1888 = true := by
  dsimp only [t1888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6658_ok]
  decide +kernel
def t1887 : CertTree := (.branch false t6651 [(1,t6652),(3,t6653),(5,t6654),(6,t6655),(7,t6656),(9,t6657)])
theorem t1887_ok : checkTreeNode 11 72 5 [3,0,4,0,1,0,0,0,2,0] [] [] t1887 = true := by
  dsimp only [t1887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6651_ok,t6652_ok,t6653_ok,t6654_ok,t6655_ok,t6656_ok,t6657_ok]
  decide +kernel
end Pure11L72
