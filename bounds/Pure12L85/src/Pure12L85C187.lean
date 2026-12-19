import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188735 : CertTree := (.conflictDup 0 3 5 7)
theorem t188735_ok : checkTreeNode 12 85 14 [1,10,4,0,7,2,13,6,12,5,3] [] [] t188735 = true := by
  decide +kernel
def t188734 : CertTree := (.conflictDup 3 5 8 11)
theorem t188734_ok : checkTreeNode 12 85 14 [1,10,4,13,7,2,0,6,12,5,3] [] [] t188734 = true := by
  decide +kernel
def t188733 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188733_ok : checkTreeNode 12 85 14 [1,10,4,0,7,2,0,6,12,5,3] [13] [] t188733 = true := by
  decide +kernel
def t161932 : CertTree := (.branch false t188733 [(3,t188734),(6,t188735)])
theorem t161932_ok : checkTreeNode 12 85 13 [1,10,4,0,7,2,0,6,12,5,3] [] [] t161932 = true := by
  dsimp only [t161932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188733_ok,t188734_ok,t188735_ok]
  decide +kernel
def t161931 : CertTree := (.conflictDup 1 3 5 7)
theorem t161931_ok : checkTreeNode 12 85 13 [1,10,4,0,7,2,12,6,0,5,3] [] [] t161931 = true := by
  decide +kernel
def t161930 : CertTree := (.dual 10001 [(667,p 0x2e5a5044839839ca),(1333,p 0x1725282241cc),(667,p 0x25291e39cc)] [])
theorem t161930_ok : checkTreeNode 12 85 13 [1,10,4,12,7,2,0,6,0,5,3] [] [] t161930 = true := by
  decide +kernel
def t161929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161929_ok : checkTreeNode 12 85 13 [1,10,4,0,7,2,0,6,0,5,3] [12] [] t161929 = true := by
  decide +kernel
def t161928 : CertTree := (.conflictDup 6 8 8 11)
theorem t161928_ok : checkTreeNode 12 85 13 [1,0,4,6,0,2,7,12,11,5,3] [] [] t161928 = true := by
  decide +kernel
def t161927 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t161927_ok : checkTreeNode 12 85 13 [1,0,4,6,12,2,7,0,11,5,3] [] [] t161927 = true := by
  decide +kernel
def t161926 : CertTree := (.conflictDup 1 3 8 10)
theorem t161926_ok : checkTreeNode 12 85 13 [1,12,4,6,0,2,7,0,11,5,3] [] [] t161926 = true := by
  decide +kernel
def t161925 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t161925_ok : checkTreeNode 12 85 13 [1,0,4,6,0,2,7,0,11,5,3] [12] [] t161925 = true := by
  decide +kernel
def t123883 : CertTree := (.branch false t161929 [(3,t161930),(6,t161931),(8,t161932)])
theorem t123883_ok : checkTreeNode 12 85 12 [1,10,4,0,7,2,0,6,0,5,3] [] [] t123883 = true := by
  dsimp only [t123883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161929_ok,t161930_ok,t161931_ok,t161932_ok]
  decide +kernel
def t123882 : CertTree := (.branch false t161925 [(1,t161926),(4,t161927),(7,t161928)])
theorem t123882_ok : checkTreeNode 12 85 12 [1,0,4,6,0,2,7,0,11,5,3] [] [] t123882 = true := by
  dsimp only [t123882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161925_ok,t161926_ok,t161927_ok,t161928_ok]
  decide +kernel
def t123881 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca31a3082),(147,p 0x5cb4a0524e25261e394818a3122082),(1618,p 0x25290a1082)] [])
theorem t123881_ok : checkTreeNode 12 85 12 [1,0,4,6,0,2,7,11,0,5,3] [] [] t123881 = true := by
  decide +kernel
def t123880 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t123880_ok : checkTreeNode 12 85 12 [1,0,4,6,11,2,7,0,0,5,3] [] [] t123880 = true := by
  decide +kernel
def t123879 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c3c62903146),(4285,p 0x264210)] [])
theorem t123879_ok : checkTreeNode 12 85 12 [1,11,4,6,0,2,7,0,0,5,3] [] [] t123879 = true := by
  decide +kernel
def t123878 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123878_ok : checkTreeNode 12 85 12 [1,0,4,6,0,2,7,0,0,5,3] [11] [] t123878 = true := by
  decide +kernel
def t86814 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t86814_ok : checkTreeNode 12 85 11 [1,0,4,0,7,2,0,6,10,5,3] [] [] t86814 = true := by
  decide +kernel
def t86813 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86813_ok : checkTreeNode 12 85 11 [1,0,4,0,7,2,10,6,0,5,3] [] [] t86813 = true := by
  decide +kernel
def t86812 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t86812_ok : checkTreeNode 12 85 11 [1,0,4,10,7,2,0,6,0,5,3] [] [] t86812 = true := by
  decide +kernel
def t86811 : CertTree := (.advance 0 2 t123883)
theorem t86811_ok : checkTreeNode 12 85 11 [1,10,4,0,7,2,0,6,0,5,3] [] [] t86811 = true := by
  dsimp only [t86811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123883_ok]
  decide +kernel
def t86810 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86810_ok : checkTreeNode 12 85 11 [1,0,4,0,7,2,0,6,0,5,3] [10] [] t86810 = true := by
  decide +kernel
def t86809 : CertTree := (.branch false t123878 [(1,t123879),(4,t123880),(7,t123881),(8,t123882)])
theorem t86809_ok : checkTreeNode 12 85 11 [1,0,4,6,0,2,7,0,0,5,3] [] [] t86809 = true := by
  dsimp only [t86809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123878_ok,t123879_ok,t123880_ok,t123881_ok,t123882_ok]
  decide +kernel
def t50875 : CertTree := (.branch false t86810 [(1,t86811),(3,t86812),(6,t86813),(8,t86814)])
theorem t50875_ok : checkTreeNode 12 85 10 [1,0,4,0,7,2,0,6,0,5,3] [] [] t50875 = true := by
  dsimp only [t50875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86810_ok,t86811_ok,t86812_ok,t86813_ok,t86814_ok]
  decide +kernel
def t50874 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t50874_ok : checkTreeNode 12 85 10 [1,0,4,7,0,2,0,6,9,5,3] [] [] t50874 = true := by
  decide +kernel
def t50873 : CertTree := (.conflictDup 2 4 5 7)
theorem t50873_ok : checkTreeNode 12 85 10 [1,0,4,7,0,2,9,6,0,5,3] [] [] t50873 = true := by
  decide +kernel
def t50872 : CertTree := (.conflictDup 2 4 4 6)
theorem t50872_ok : checkTreeNode 12 85 10 [1,0,4,7,9,2,0,6,0,5,3] [] [] t50872 = true := by
  decide +kernel
def t50871 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50871_ok : checkTreeNode 12 85 10 [1,9,4,7,0,2,0,6,0,5,3] [] [] t50871 = true := by
  decide +kernel
def t50870 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50870_ok : checkTreeNode 12 85 10 [1,0,4,7,0,2,0,6,0,5,3] [9] [] t50870 = true := by
  decide +kernel
def t50869 : CertTree := (.advance 2 4 t86809)
theorem t50869_ok : checkTreeNode 12 85 10 [1,0,4,6,0,2,7,0,0,5,3] [] [] t50869 = true := by
  dsimp only [t50869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86809_ok]
  decide +kernel
def t26590 : CertTree := (.advance 4 6 t50875)
theorem t26590_ok : checkTreeNode 12 85 9 [1,0,4,0,7,2,0,6,0,5,3] [] [] t26590 = true := by
  dsimp only [t26590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50875_ok]
  decide +kernel
def t26589 : CertTree := (.branch false t50870 [(1,t50871),(4,t50872),(6,t50873),(8,t50874)])
theorem t26589_ok : checkTreeNode 12 85 9 [1,0,4,7,0,2,0,6,0,5,3] [] [] t26589 = true := by
  dsimp only [t26589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50870_ok,t50871_ok,t50872_ok,t50873_ok,t50874_ok]
  decide +kernel
def t26588 : CertTree := (.advance 5 7 t50869)
theorem t26588_ok : checkTreeNode 12 85 9 [1,0,4,6,0,2,7,0,0,5,3] [] [] t26588 = true := by
  dsimp only [t26588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50869_ok]
  decide +kernel
def t13189 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13189_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,7,6,5,3] [] [] t13189 = true := by
  decide +kernel
def t13188 : CertTree := (.dual 10004 [(333,p 0x5cb41c5a0c44f1c83162882),(334,p 0x5cb41c5a0c44f1c83122082),(1333,p 0x421034910830e1882)] [])
theorem t13188_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,7,0,6,5,3] [] [] t13188 = true := by
  decide +kernel
def t13187 : CertTree := (.dual 8 [(1,p 0x5d120e60e728d18830e1882),(1,p 0x4cf1ce60e728910830e1882)] [])
theorem t13187_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,0,0,6,5,3] [] [] t13187 = true := by
  decide +kernel
def t13186 : CertTree := (.conflictDup 2 4 8 10)
theorem t13186_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,0,0,6,5,3] [] [] t13186 = true := by
  decide +kernel
def t13185 : CertTree := (.conflictDup 0 2 9 11)
theorem t13185_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,0,0,6,5,3] [] [] t13185 = true := by
  decide +kernel
def t13184 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t13184_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,0,6,5,3] [7] [] t13184 = true := by
  decide +kernel
def t13183 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13183_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,6,7,5,3] [] [] t13183 = true := by
  decide +kernel
def t13182 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t13182_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,7,6,0,5,3] [] [] t13182 = true := by
  decide +kernel
def t13181 : CertTree := (.advance 9 11 t26590)
theorem t13181_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,0,6,0,5,3] [] [] t13181 = true := by
  dsimp only [t13181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26590_ok]
  decide +kernel
def t13180 : CertTree := (.advance 9 11 t26589)
theorem t13180_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,0,6,0,5,3] [] [] t13180 = true := by
  dsimp only [t13180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26589_ok]
  decide +kernel
def t13179 : CertTree := (.conflictDup 0 2 9 11)
theorem t13179_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,0,6,0,5,3] [] [] t13179 = true := by
  decide +kernel
def t13178 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13178_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,6,0,5,3] [7] [] t13178 = true := by
  decide +kernel
def t13177 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t13177_ok : checkTreeNode 12 85 8 [1,0,4,6,0,2,0,0,7,5,3] [] [] t13177 = true := by
  decide +kernel
def t13176 : CertTree := (.dual 10003 [(1429,p 0xb96941320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t13176_ok : checkTreeNode 12 85 8 [1,0,4,6,0,2,0,7,0,5,3] [] [] t13176 = true := by
  decide +kernel
def t13175 : CertTree := (.advance 9 11 t26588)
theorem t13175_ok : checkTreeNode 12 85 8 [1,0,4,6,0,2,7,0,0,5,3] [] [] t13175 = true := by
  dsimp only [t13175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26588_ok]
  decide +kernel
def t13174 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t13174_ok : checkTreeNode 12 85 8 [1,0,4,6,7,2,0,0,0,5,3] [] [] t13174 = true := by
  decide +kernel
def t13173 : CertTree := (.conflictDup 0 2 9 11)
theorem t13173_ok : checkTreeNode 12 85 8 [1,7,4,6,0,2,0,0,0,5,3] [] [] t13173 = true := by
  decide +kernel
def t13172 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13172_ok : checkTreeNode 12 85 8 [1,0,4,6,0,2,0,0,0,5,3] [7] [] t13172 = true := by
  decide +kernel
def t13171 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13171_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,7,5,6,3] [] [] t13171 = true := by
  decide +kernel
def t13170 : CertTree := (.conflictDup 5 7 9 11)
theorem t13170_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,7,0,5,6,3] [] [] t13170 = true := by
  decide +kernel
def t13169 : CertTree := (.conflictDup 4 6 9 11)
theorem t13169_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,0,0,5,6,3] [] [] t13169 = true := by
  decide +kernel
def t13168 : CertTree := (.conflictDup 2 4 8 10)
theorem t13168_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,0,0,5,6,3] [] [] t13168 = true := by
  decide +kernel
def t13167 : CertTree := (.conflictDup 1 3 8 10)
theorem t13167_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,0,0,5,6,3] [] [] t13167 = true := by
  decide +kernel
def t13166 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t13166_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,0,5,6,3] [7] [] t13166 = true := by
  decide +kernel
def t13165 : CertTree := (.dual 16 [(1,p 0x5cb41c5a0c44f1c83162882),(1,p 0x4a1034910830e1882),(1,p 0x421034910830e1882)] [])
theorem t13165_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,6,0,5,7,3] [] [] t13165 = true := by
  decide +kernel
def t13164 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13164_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,6,7,5,0,3] [] [] t13164 = true := by
  decide +kernel
def t13163 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t13163_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,6,0,5,0,3] [] [] t13163 = true := by
  decide +kernel
def t13162 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t13162_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,6,0,5,0,3] [] [] t13162 = true := by
  decide +kernel
def t13161 : CertTree := (.conflictDup 0 2 5 7)
theorem t13161_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,6,0,5,0,3] [] [] t13161 = true := by
  decide +kernel
def t13160 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13160_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,6,0,5,0,3] [7] [] t13160 = true := by
  decide +kernel
def t13159 : CertTree := (.dual 9998 [(333,p 0x5d72ce614728f1c831a3082),(334,p 0x5d120e60e728d18830e1882),(333,p 0x54f1ce60e728d10830e1882),(1000,p 0x2678e730910830e1882)] [])
theorem t13159_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,0,5,7,3] [] [] t13159 = true := by
  decide +kernel
def t13158 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t13158_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,7,5,0,3] [] [] t13158 = true := by
  decide +kernel
def t13157 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t13157_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,7,0,5,0,3] [] [] t13157 = true := by
  decide +kernel
def t13156 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t13156_ok : checkTreeNode 12 85 8 [1,0,4,7,6,2,0,0,5,0,3] [] [] t13156 = true := by
  decide +kernel
def t13155 : CertTree := (.conflictDup 0 2 4 6)
theorem t13155_ok : checkTreeNode 12 85 8 [1,7,4,0,6,2,0,0,5,0,3] [] [] t13155 = true := by
  decide +kernel
def t13154 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t13154_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,0,5,0,3] [7] [] t13154 = true := by
  decide +kernel
def t5817 : CertTree := (.branch false t13184 [(1,t13185),(3,t13186),(4,t13187),(6,t13188),(7,t13189)])
theorem t5817_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,6,5,3] [] [] t5817 = true := by
  dsimp only [t5817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13184_ok,t13185_ok,t13186_ok,t13187_ok,t13188_ok,t13189_ok]
  decide +kernel
def t5816 : CertTree := (.branch false t13178 [(1,t13179),(3,t13180),(4,t13181),(6,t13182),(8,t13183)])
theorem t5816_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,6,0,5,3] [] [] t5816 = true := by
  dsimp only [t5816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13178_ok,t13179_ok,t13180_ok,t13181_ok,t13182_ok,t13183_ok]
  decide +kernel
def t5815 : CertTree := (.conflictDup 5 7 9 11)
theorem t5815_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,6,0,0,5,3] [] [] t5815 = true := by
  decide +kernel
def t5814 : CertTree := (.conflictDup 4 6 9 11)
theorem t5814_ok : checkTreeNode 12 85 7 [1,0,4,0,6,2,0,0,0,5,3] [] [] t5814 = true := by
  decide +kernel
def t5813 : CertTree := (.branch false t13172 [(1,t13173),(4,t13174),(6,t13175),(7,t13176),(8,t13177)])
theorem t5813_ok : checkTreeNode 12 85 7 [1,0,4,6,0,2,0,0,0,5,3] [] [] t5813 = true := by
  dsimp only [t5813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13172_ok,t13173_ok,t13174_ok,t13175_ok,t13176_ok,t13177_ok]
  decide +kernel
def t5812 : CertTree := (.dual 2 [(1,p 0x5513c73986922106)] [])
theorem t5812_ok : checkTreeNode 12 85 7 [1,6,4,0,0,2,0,0,0,5,3] [] [] t5812 = true := by
  decide +kernel
def t5811 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5811_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,0,5,3] [6] [] t5811 = true := by
  decide +kernel
def t5810 : CertTree := (.branch false t13166 [(1,t13167),(3,t13168),(4,t13169),(6,t13170),(7,t13171)])
theorem t5810_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,5,6,3] [] [] t5810 = true := by
  dsimp only [t5810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13166_ok,t13167_ok,t13168_ok,t13169_ok,t13170_ok,t13171_ok]
  decide +kernel
def t5809 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t5809_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,6,5,0,3] [] [] t5809 = true := by
  decide +kernel
def t5808 : CertTree := (.branch false t13160 [(1,t13161),(3,t13162),(4,t13163),(7,t13164),(9,t13165)])
theorem t5808_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,6,0,5,0,3] [] [] t5808 = true := by
  dsimp only [t5808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13160_ok,t13161_ok,t13162_ok,t13163_ok,t13164_ok,t13165_ok]
  decide +kernel
def t5807 : CertTree := (.branch false t13154 [(1,t13155),(3,t13156),(6,t13157),(7,t13158),(9,t13159)])
theorem t5807_ok : checkTreeNode 12 85 7 [1,0,4,0,6,2,0,0,5,0,3] [] [] t5807 = true := by
  dsimp only [t5807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13154_ok,t13155_ok,t13156_ok,t13157_ok,t13158_ok,t13159_ok]
  decide +kernel
def t5806 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t5806_ok : checkTreeNode 12 85 7 [1,0,4,6,0,2,0,0,5,0,3] [] [] t5806 = true := by
  decide +kernel
def t5805 : CertTree := (.dual 10001 [(185,p 0x2e5a925d728e62678e41862083102),(278,p 0x2e5a925d324e62268c41842082102),(93,p 0x2e5a9255324e61e68c41842082102),(92,p 0x2e5a924d324e61e68841842082102),(1945,p 0xb94a4933c73986922106)] [])
theorem t5805_ok : checkTreeNode 12 85 7 [1,6,4,0,0,2,0,0,5,0,3] [] [] t5805 = true := by
  decide +kernel
def t5804 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t5804_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,5,0,3] [6] [] t5804 = true := by
  decide +kernel
def t2137 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t2137_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,0,0,3] [5] [] t2137 = true := by
  decide +kernel
def t2136 : CertTree := (.branch false t5811 [(1,t5812),(3,t5813),(4,t5814),(6,t5815),(7,t5816),(8,t5817)])
theorem t2136_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,0,5,3] [] [] t2136 = true := by
  dsimp only [t2136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5811_ok,t5812_ok,t5813_ok,t5814_ok,t5815_ok,t5816_ok,t5817_ok]
  decide +kernel
def t2135 : CertTree := (.branch false t5804 [(1,t5805),(3,t5806),(4,t5807),(6,t5808),(7,t5809),(9,t5810)])
theorem t2135_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,5,0,3] [] [] t2135 = true := by
  dsimp only [t2135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5804_ok,t5805_ok,t5806_ok,t5807_ok,t5808_ok,t5809_ok,t5810_ok]
  decide +kernel
end Pure12L85
