import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226430 : CertTree := (.conflictDup 2 4 7 10)
theorem t226430_ok : checkTreeNode 11 72 16 [1,5,3,15,7,10,11,2,12,4] [] [] t226430 = true := by
  decide +kernel
def t226429 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226429_ok : checkTreeNode 11 72 16 [1,5,3,0,7,10,11,2,12,4] [15] [] t226429 = true := by
  decide +kernel
def t221622 : CertTree := (.conflictDup 4 6 8 10)
theorem t221622_ok : checkTreeNode 11 72 15 [1,5,3,13,11,7,10,2,14,4] [] [] t221622 = true := by
  decide +kernel
def t221621 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t221621_ok : checkTreeNode 11 72 15 [1,5,3,13,11,7,10,2,0,4] [14] [] t221621 = true := by
  decide +kernel
def t221620 : CertTree := (.conflictDup 2 4 8 10)
theorem t221620_ok : checkTreeNode 11 72 15 [1,5,3,14,7,11,10,2,13,4] [] [] t221620 = true := by
  decide +kernel
def t221619 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221619_ok : checkTreeNode 11 72 15 [1,5,3,0,7,11,10,2,13,4] [14] [] t221619 = true := by
  decide +kernel
def t221618 : CertTree := (.branch false t226429 [(3,t226430)])
theorem t221618_ok : checkTreeNode 11 72 15 [1,5,3,0,7,10,11,2,12,4] [] [] t221618 = true := by
  dsimp only [t221618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226429_ok,t226430_ok]
  decide +kernel
def t210584 : CertTree := (.conflictDup 5 7 8 10)
theorem t210584_ok : checkTreeNode 11 72 14 [1,5,3,0,11,7,10,2,13,4] [] [] t210584 = true := by
  decide +kernel
def t210583 : CertTree := (.branch false t221621 [(8,t221622)])
theorem t210583_ok : checkTreeNode 11 72 14 [1,5,3,13,11,7,10,2,0,4] [] [] t210583 = true := by
  dsimp only [t210583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221621_ok,t221622_ok]
  decide +kernel
def t210582 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210582_ok : checkTreeNode 11 72 14 [1,5,3,0,11,7,10,2,0,4] [13] [] t210582 = true := by
  decide +kernel
def t210581 : CertTree := (.branch false t221619 [(3,t221620)])
theorem t210581_ok : checkTreeNode 11 72 14 [1,5,3,0,7,11,10,2,13,4] [] [] t210581 = true := by
  dsimp only [t210581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221619_ok,t221620_ok]
  decide +kernel
def t210580 : CertTree := (.conflictDup 2 5 5 8)
theorem t210580_ok : checkTreeNode 11 72 14 [1,5,3,13,7,11,10,2,0,4] [] [] t210580 = true := by
  decide +kernel
def t210579 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210579_ok : checkTreeNode 11 72 14 [1,5,3,0,7,11,10,2,0,4] [13] [] t210579 = true := by
  decide +kernel
def t210578 : CertTree := (.advance 7 9 t221618)
theorem t210578_ok : checkTreeNode 11 72 14 [1,5,3,0,7,10,11,2,12,4] [] [] t210578 = true := by
  dsimp only [t210578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221618_ok]
  decide +kernel
def t189134 : CertTree := (.conflictDup 4 6 6 8)
theorem t189134_ok : checkTreeNode 11 72 13 [1,0,3,10,8,6,12,2,5,4] [] [] t189134 = true := by
  decide +kernel
def t189133 : CertTree := (.conflictDup 0 2 2 4)
theorem t189133_ok : checkTreeNode 11 72 13 [1,12,3,10,8,6,0,2,5,4] [] [] t189133 = true := by
  decide +kernel
def t189132 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189132_ok : checkTreeNode 11 72 13 [1,0,3,10,8,6,0,2,5,4] [12] [] t189132 = true := by
  decide +kernel
def t189131 : CertTree := (.conflictDup 2 5 6 9)
theorem t189131_ok : checkTreeNode 11 72 13 [1,0,3,10,6,8,12,2,5,4] [] [] t189131 = true := by
  decide +kernel
def t189130 : CertTree := (.conflictDup 0 3 3 5)
theorem t189130_ok : checkTreeNode 11 72 13 [1,12,3,10,6,8,0,2,5,4] [] [] t189130 = true := by
  decide +kernel
def t189129 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189129_ok : checkTreeNode 11 72 13 [1,0,3,10,6,8,0,2,5,4] [12] [] t189129 = true := by
  decide +kernel
def t189128 : CertTree := (.branch false t210582 [(3,t210583),(8,t210584)])
theorem t189128_ok : checkTreeNode 11 72 13 [1,5,3,0,11,7,10,2,0,4] [] [] t189128 = true := by
  dsimp only [t189128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210582_ok,t210583_ok,t210584_ok]
  decide +kernel
def t189127 : CertTree := (.conflictDup 5 7 7 10)
theorem t189127_ok : checkTreeNode 11 72 13 [1,5,3,0,10,7,11,2,12,4] [] [] t189127 = true := by
  decide +kernel
def t189126 : CertTree := (.conflictDup 1 4 5 8)
theorem t189126_ok : checkTreeNode 11 72 13 [1,5,3,12,10,7,11,2,0,4] [] [] t189126 = true := by
  decide +kernel
def t189125 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189125_ok : checkTreeNode 11 72 13 [1,5,3,0,10,7,11,2,0,4] [12] [] t189125 = true := by
  decide +kernel
def t189124 : CertTree := (.branch false t210579 [(3,t210580),(8,t210581)])
theorem t189124_ok : checkTreeNode 11 72 13 [1,5,3,0,7,11,10,2,0,4] [] [] t189124 = true := by
  dsimp only [t189124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210579_ok,t210580_ok,t210581_ok]
  decide +kernel
def t189123 : CertTree := (.advance 6 8 t210578)
theorem t189123_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,11,2,12,4] [] [] t189123 = true := by
  dsimp only [t189123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210578_ok]
  decide +kernel
def t189122 : CertTree := (.conflictDup 0 4 5 7)
theorem t189122_ok : checkTreeNode 11 72 13 [1,5,3,12,7,10,11,2,0,4] [] [] t189122 = true := by
  decide +kernel
def t189121 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t189121_ok : checkTreeNode 11 72 13 [1,5,3,0,7,10,11,2,0,4] [12] [] t189121 = true := by
  decide +kernel
def t158921 : CertTree := (.branch false t189132 [(1,t189133),(6,t189134)])
theorem t158921_ok : checkTreeNode 11 72 12 [1,0,3,10,8,6,0,2,5,4] [] [] t158921 = true := by
  dsimp only [t158921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189132_ok,t189133_ok,t189134_ok]
  decide +kernel
def t158920 : CertTree := (.branch false t189129 [(1,t189130),(6,t189131)])
theorem t158920_ok : checkTreeNode 11 72 12 [1,0,3,10,6,8,0,2,5,4] [] [] t158920 = true := by
  dsimp only [t158920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189129_ok,t189130_ok,t189131_ok]
  decide +kernel
def t158919 : CertTree := (.conflictDup 4 6 7 9)
theorem t158919_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,0,2,11,4] [] [] t158919 = true := by
  decide +kernel
def t158918 : CertTree := (.conflictDup 4 6 6 8)
theorem t158918_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,11,2,0,4] [] [] t158918 = true := by
  decide +kernel
def t158917 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t158917_ok : checkTreeNode 11 72 12 [1,6,3,11,8,5,0,2,0,4] [] [] t158917 = true := by
  decide +kernel
def t158916 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158916_ok : checkTreeNode 11 72 12 [1,6,3,0,8,5,0,2,0,4] [11] [] t158916 = true := by
  decide +kernel
def t158915 : CertTree := (.conflictDup 4 6 7 9)
theorem t158915_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,0,2,11,4] [] [] t158915 = true := by
  decide +kernel
def t158914 : CertTree := (.conflictDup 4 6 6 8)
theorem t158914_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,11,2,0,4] [] [] t158914 = true := by
  decide +kernel
def t158913 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t158913_ok : checkTreeNode 11 72 12 [1,6,3,11,5,8,0,2,0,4] [] [] t158913 = true := by
  decide +kernel
def t158912 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158912_ok : checkTreeNode 11 72 12 [1,6,3,0,5,8,0,2,0,4] [11] [] t158912 = true := by
  decide +kernel
def t158911 : CertTree := (.conflictDup 5 7 7 10)
theorem t158911_ok : checkTreeNode 11 72 12 [1,5,3,0,0,7,10,2,11,4] [] [] t158911 = true := by
  decide +kernel
def t158910 : CertTree := (.advance 6 8 t189128)
theorem t158910_ok : checkTreeNode 11 72 12 [1,5,3,0,11,7,10,2,0,4] [] [] t158910 = true := by
  dsimp only [t158910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189128_ok]
  decide +kernel
def t158909 : CertTree := (.conflictDup 1 4 5 8)
theorem t158909_ok : checkTreeNode 11 72 12 [1,5,3,11,0,7,10,2,0,4] [] [] t158909 = true := by
  decide +kernel
def t158908 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t158908_ok : checkTreeNode 11 72 12 [1,5,3,0,0,7,10,2,0,4] [11] [] t158908 = true := by
  decide +kernel
def t158907 : CertTree := (.conflictDup 4 6 7 10)
theorem t158907_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,0,2,11,4] [] [] t158907 = true := by
  decide +kernel
def t158906 : CertTree := (.branch false t189125 [(3,t189126),(8,t189127)])
theorem t158906_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,11,2,0,4] [] [] t158906 = true := by
  dsimp only [t158906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189125_ok,t189126_ok,t189127_ok]
  decide +kernel
def t158905 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t158905_ok : checkTreeNode 11 72 12 [1,5,3,11,10,7,0,2,0,4] [] [] t158905 = true := by
  decide +kernel
def t158904 : CertTree := (.dual 10002 [(395,p 0x54a4a0a94730839468a41852082102),(789,p 0x2a525054839858a41852082102),(132,p 0x1529282241cc24420c2104),(263,p 0x54a4a041ce24420c2104),(132,p 0xa94940839c2108)] [])
theorem t158904_ok : checkTreeNode 11 72 12 [1,5,3,0,10,7,0,2,0,4] [11] [] t158904 = true := by
  decide +kernel
def t158903 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t158903_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,10,2,11,4] [] [] t158903 = true := by
  decide +kernel
def t158902 : CertTree := (.advance 6 8 t189124)
theorem t158902_ok : checkTreeNode 11 72 12 [1,5,3,0,7,11,10,2,0,4] [] [] t158902 = true := by
  dsimp only [t158902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189124_ok]
  decide +kernel
def t158901 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t158901_ok : checkTreeNode 11 72 12 [1,5,3,11,7,0,10,2,0,4] [] [] t158901 = true := by
  decide +kernel
def t158900 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t158900_ok : checkTreeNode 11 72 12 [1,5,3,0,7,0,10,2,0,4] [11] [] t158900 = true := by
  decide +kernel
def t158899 : CertTree := (.conflictDup 4 6 7 10)
theorem t158899_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,0,2,11,4] [] [] t158899 = true := by
  decide +kernel
def t158898 : CertTree := (.branch false t189121 [(3,t189122),(8,t189123)])
theorem t158898_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,11,2,0,4] [] [] t158898 = true := by
  dsimp only [t158898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189121_ok,t189122_ok,t189123_ok]
  decide +kernel
def t158897 : CertTree := (.dual 5 [(1,p 0x1529282641cc)] [])
theorem t158897_ok : checkTreeNode 11 72 12 [1,5,3,11,7,10,0,2,0,4] [] [] t158897 = true := by
  decide +kernel
def t158896 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t158896_ok : checkTreeNode 11 72 12 [1,5,3,0,7,10,0,2,0,4] [11] [] t158896 = true := by
  decide +kernel
def t122191 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122191_ok : checkTreeNode 11 72 11 [1,0,3,0,8,6,10,2,5,4] [] [] t122191 = true := by
  decide +kernel
def t122190 : CertTree := (.advance 7 10 t158921)
theorem t122190_ok : checkTreeNode 11 72 11 [1,0,3,10,8,6,0,2,5,4] [] [] t122190 = true := by
  dsimp only [t122190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158921_ok]
  decide +kernel
def t122189 : CertTree := (.conflictDup 0 2 7 10)
theorem t122189_ok : checkTreeNode 11 72 11 [1,10,3,0,8,6,0,2,5,4] [] [] t122189 = true := by
  decide +kernel
def t122188 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122188_ok : checkTreeNode 11 72 11 [1,0,3,0,8,6,0,2,5,4] [10] [] t122188 = true := by
  decide +kernel
def t122187 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t122187_ok : checkTreeNode 11 72 11 [1,0,3,0,6,8,10,2,5,4] [] [] t122187 = true := by
  decide +kernel
def t122186 : CertTree := (.advance 7 10 t158920)
theorem t122186_ok : checkTreeNode 11 72 11 [1,0,3,10,6,8,0,2,5,4] [] [] t122186 = true := by
  dsimp only [t122186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158920_ok]
  decide +kernel
def t122185 : CertTree := (.conflictDup 0 2 7 10)
theorem t122185_ok : checkTreeNode 11 72 11 [1,10,3,0,6,8,0,2,5,4] [] [] t122185 = true := by
  decide +kernel
def t122184 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122184_ok : checkTreeNode 11 72 11 [1,0,3,0,6,8,0,2,5,4] [10] [] t122184 = true := by
  decide +kernel
def t122183 : CertTree := (.branch false t158916 [(3,t158917),(6,t158918),(8,t158919)])
theorem t122183_ok : checkTreeNode 11 72 11 [1,6,3,0,8,5,0,2,0,4] [] [] t122183 = true := by
  dsimp only [t122183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158916_ok,t158917_ok,t158918_ok,t158919_ok]
  decide +kernel
def t122182 : CertTree := (.branch false t158912 [(3,t158913),(6,t158914),(8,t158915)])
theorem t122182_ok : checkTreeNode 11 72 11 [1,6,3,0,5,8,0,2,0,4] [] [] t122182 = true := by
  dsimp only [t122182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158912_ok,t158913_ok,t158914_ok,t158915_ok]
  decide +kernel
def t122181 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t122181_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,0,2,10,4] [] [] t122181 = true := by
  decide +kernel
def t122180 : CertTree := (.branch false t158908 [(3,t158909),(4,t158910),(8,t158911)])
theorem t122180_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,10,2,0,4] [] [] t122180 = true := by
  dsimp only [t122180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158908_ok,t158909_ok,t158910_ok,t158911_ok]
  decide +kernel
def t122179 : CertTree := (.branch false t158904 [(3,t158905),(6,t158906),(8,t158907)])
theorem t122179_ok : checkTreeNode 11 72 11 [1,5,3,0,10,7,0,2,0,4] [] [] t122179 = true := by
  dsimp only [t122179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158904_ok,t158905_ok,t158906_ok,t158907_ok]
  decide +kernel
def t122178 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t122178_ok : checkTreeNode 11 72 11 [1,5,3,10,0,7,0,2,0,4] [] [] t122178 = true := by
  decide +kernel
def t122177 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t122177_ok : checkTreeNode 11 72 11 [1,5,3,0,0,7,0,2,0,4] [10] [] t122177 = true := by
  decide +kernel
def t122176 : CertTree := (.dual 2 [(1,p 0x1118c6122106)] [])
theorem t122176_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,0,2,10,4] [] [] t122176 = true := by
  decide +kernel
def t122175 : CertTree := (.branch false t158900 [(3,t158901),(5,t158902),(8,t158903)])
theorem t122175_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,10,2,0,4] [] [] t122175 = true := by
  dsimp only [t122175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158900_ok,t158901_ok,t158902_ok,t158903_ok]
  decide +kernel
def t122174 : CertTree := (.branch false t158896 [(3,t158897),(6,t158898),(8,t158899)])
theorem t122174_ok : checkTreeNode 11 72 11 [1,5,3,0,7,10,0,2,0,4] [] [] t122174 = true := by
  dsimp only [t122174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158896_ok,t158897_ok,t158898_ok,t158899_ok]
  decide +kernel
def t122173 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t122173_ok : checkTreeNode 11 72 11 [1,5,3,10,7,0,0,2,0,4] [] [] t122173 = true := by
  decide +kernel
def t122172 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t122172_ok : checkTreeNode 11 72 11 [1,5,3,0,7,0,0,2,0,4] [10] [] t122172 = true := by
  decide +kernel
def t83502 : CertTree := (.branch false t122188 [(1,t122189),(3,t122190),(6,t122191)])
theorem t83502_ok : checkTreeNode 11 72 10 [1,0,3,0,8,6,0,2,5,4] [] [] t83502 = true := by
  dsimp only [t83502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122188_ok,t122189_ok,t122190_ok,t122191_ok]
  decide +kernel
def t83501 : CertTree := (.branch false t122184 [(1,t122185),(3,t122186),(6,t122187)])
theorem t83501_ok : checkTreeNode 11 72 10 [1,0,3,0,6,8,0,2,5,4] [] [] t83501 = true := by
  dsimp only [t83501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122184_ok,t122185_ok,t122186_ok,t122187_ok]
  decide +kernel
def t83500 : CertTree := (.advance 0 3 t122183)
theorem t83500_ok : checkTreeNode 11 72 10 [1,6,3,0,8,5,0,2,0,4] [] [] t83500 = true := by
  dsimp only [t83500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122183_ok]
  decide +kernel
def t83499 : CertTree := (.advance 0 3 t122182)
theorem t83499_ok : checkTreeNode 11 72 10 [1,6,3,0,5,8,0,2,0,4] [] [] t83499 = true := by
  dsimp only [t83499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122182_ok]
  decide +kernel
def t83498 : CertTree := (.branch false t122177 [(3,t122178),(4,t122179),(6,t122180),(8,t122181)])
theorem t83498_ok : checkTreeNode 11 72 10 [1,5,3,0,0,7,0,2,0,4] [] [] t83498 = true := by
  dsimp only [t83498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122177_ok,t122178_ok,t122179_ok,t122180_ok,t122181_ok]
  decide +kernel
def t83497 : CertTree := (.branch false t122172 [(3,t122173),(5,t122174),(6,t122175),(8,t122176)])
theorem t83497_ok : checkTreeNode 11 72 10 [1,5,3,0,7,0,0,2,0,4] [] [] t83497 = true := by
  dsimp only [t83497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122172_ok,t122173_ok,t122174_ok,t122175_ok,t122176_ok]
  decide +kernel
def t49421 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t49421_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,8,2,5,4] [] [] t49421 = true := by
  decide +kernel
def t49420 : CertTree := (.advance 8 10 t83502)
theorem t49420_ok : checkTreeNode 11 72 9 [1,0,3,0,8,6,0,2,5,4] [] [] t49420 = true := by
  dsimp only [t49420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83502_ok]
  decide +kernel
def t49419 : CertTree := (.conflictDup 2 4 7 10)
theorem t49419_ok : checkTreeNode 11 72 9 [1,0,3,8,0,6,0,2,5,4] [] [] t49419 = true := by
  decide +kernel
def t49418 : CertTree := (.conflictDup 0 2 8 10)
theorem t49418_ok : checkTreeNode 11 72 9 [1,8,3,0,0,6,0,2,5,4] [] [] t49418 = true := by
  decide +kernel
def t49417 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49417_ok : checkTreeNode 11 72 9 [1,0,3,0,0,6,0,2,5,4] [8] [] t49417 = true := by
  decide +kernel
def t49416 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49416_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,8,2,5,4] [] [] t49416 = true := by
  decide +kernel
def t49415 : CertTree := (.advance 8 10 t83501)
theorem t49415_ok : checkTreeNode 11 72 9 [1,0,3,0,6,8,0,2,5,4] [] [] t49415 = true := by
  dsimp only [t49415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83501_ok]
  decide +kernel
def t49414 : CertTree := (.conflictDup 2 4 7 10)
theorem t49414_ok : checkTreeNode 11 72 9 [1,0,3,8,6,0,0,2,5,4] [] [] t49414 = true := by
  decide +kernel
def t49413 : CertTree := (.conflictDup 0 2 8 10)
theorem t49413_ok : checkTreeNode 11 72 9 [1,8,3,0,6,0,0,2,5,4] [] [] t49413 = true := by
  decide +kernel
def t49412 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49412_ok : checkTreeNode 11 72 9 [1,0,3,0,6,0,0,2,5,4] [8] [] t49412 = true := by
  decide +kernel
def t49411 : CertTree := (.conflictDup 0 3 7 9)
theorem t49411_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,0,2,8,4] [] [] t49411 = true := by
  decide +kernel
def t49410 : CertTree := (.conflictDup 0 3 6 8)
theorem t49410_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,8,2,0,4] [] [] t49410 = true := by
  decide +kernel
def t49409 : CertTree := (.advance 1 3 t83500)
theorem t49409_ok : checkTreeNode 11 72 9 [1,6,3,0,8,5,0,2,0,4] [] [] t49409 = true := by
  dsimp only [t49409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83500_ok]
  decide +kernel
def t49408 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49408_ok : checkTreeNode 11 72 9 [1,6,3,8,0,5,0,2,0,4] [] [] t49408 = true := by
  decide +kernel
def t49407 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49407_ok : checkTreeNode 11 72 9 [1,6,3,0,0,5,0,2,0,4] [8] [] t49407 = true := by
  decide +kernel
def t49406 : CertTree := (.conflictDup 0 3 7 9)
theorem t49406_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,0,2,8,4] [] [] t49406 = true := by
  decide +kernel
def t49405 : CertTree := (.conflictDup 0 3 6 8)
theorem t49405_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,8,2,0,4] [] [] t49405 = true := by
  decide +kernel
def t49404 : CertTree := (.advance 1 3 t83499)
theorem t49404_ok : checkTreeNode 11 72 9 [1,6,3,0,5,8,0,2,0,4] [] [] t49404 = true := by
  dsimp only [t49404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83499_ok]
  decide +kernel
def t49403 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49403_ok : checkTreeNode 11 72 9 [1,6,3,8,5,0,0,2,0,4] [] [] t49403 = true := by
  decide +kernel
def t49402 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49402_ok : checkTreeNode 11 72 9 [1,6,3,0,5,0,0,2,0,4] [8] [] t49402 = true := by
  decide +kernel
def t49401 : CertTree := (.advance 0 3 t83498)
theorem t49401_ok : checkTreeNode 11 72 9 [1,5,3,0,0,7,0,2,0,4] [] [] t49401 = true := by
  dsimp only [t49401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83498_ok]
  decide +kernel
def t49400 : CertTree := (.advance 0 3 t83497)
theorem t49400_ok : checkTreeNode 11 72 9 [1,5,3,0,7,0,0,2,0,4] [] [] t49400 = true := by
  dsimp only [t49400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83497_ok]
  decide +kernel
def t25100 : CertTree := (.branch false t49417 [(1,t49418),(3,t49419),(4,t49420),(6,t49421)])
theorem t25100_ok : checkTreeNode 11 72 8 [1,0,3,0,0,6,0,2,5,4] [] [] t25100 = true := by
  dsimp only [t25100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49417_ok,t49418_ok,t49419_ok,t49420_ok,t49421_ok]
  decide +kernel
def t25099 : CertTree := (.branch false t49412 [(1,t49413),(3,t49414),(5,t49415),(6,t49416)])
theorem t25099_ok : checkTreeNode 11 72 8 [1,0,3,0,6,0,0,2,5,4] [] [] t25099 = true := by
  dsimp only [t25099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49412_ok,t49413_ok,t49414_ok,t49415_ok,t49416_ok]
  decide +kernel
def t25098 : CertTree := (.conflictDup 5 7 7 10)
theorem t25098_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,2,6,4] [] [] t25098 = true := by
  decide +kernel
def t25097 : CertTree := (.conflictDup 4 6 7 10)
theorem t25097_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,2,6,4] [] [] t25097 = true := by
  decide +kernel
def t25096 : CertTree := (.conflictDup 2 4 8 10)
theorem t25096_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,2,6,4] [] [] t25096 = true := by
  decide +kernel
def t25095 : CertTree := (.conflictDup 1 3 8 10)
theorem t25095_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,2,6,4] [] [] t25095 = true := by
  decide +kernel
def t25094 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25094_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,2,6,4] [7] [] t25094 = true := by
  decide +kernel
def t25093 : CertTree := (.conflictDup 4 6 8 10)
theorem t25093_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,0,2,7,4] [] [] t25093 = true := by
  decide +kernel
def t25092 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25092_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,7,2,0,4] [] [] t25092 = true := by
  decide +kernel
def t25091 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25091_ok : checkTreeNode 11 72 8 [1,0,3,7,6,5,0,2,0,4] [] [] t25091 = true := by
  decide +kernel
def t25090 : CertTree := (.conflictDup 0 3 4 6)
theorem t25090_ok : checkTreeNode 11 72 8 [1,7,3,0,6,5,0,2,0,4] [] [] t25090 = true := by
  decide +kernel
def t25089 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25089_ok : checkTreeNode 11 72 8 [1,0,3,0,6,5,0,2,0,4] [7] [] t25089 = true := by
  decide +kernel
def t25088 : CertTree := (.conflictDup 2 4 7 9)
theorem t25088_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,0,2,7,4] [] [] t25088 = true := by
  decide +kernel
def t25087 : CertTree := (.conflictDup 2 4 6 8)
theorem t25087_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,7,2,0,4] [] [] t25087 = true := by
  decide +kernel
def t25086 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25086_ok : checkTreeNode 11 72 8 [1,0,3,6,7,5,0,2,0,4] [] [] t25086 = true := by
  decide +kernel
def t25085 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25085_ok : checkTreeNode 11 72 8 [1,7,3,6,0,5,0,2,0,4] [] [] t25085 = true := by
  decide +kernel
def t25084 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25084_ok : checkTreeNode 11 72 8 [1,0,3,6,0,5,0,2,0,4] [7] [] t25084 = true := by
  decide +kernel
def t25083 : CertTree := (.branch false t49407 [(3,t49408),(4,t49409),(6,t49410),(8,t49411)])
theorem t25083_ok : checkTreeNode 11 72 8 [1,6,3,0,0,5,0,2,0,4] [] [] t25083 = true := by
  dsimp only [t25083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49407_ok,t49408_ok,t49409_ok,t49410_ok,t49411_ok]
  decide +kernel
def t25082 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25082_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,2,6,4] [] [] t25082 = true := by
  decide +kernel
def t25081 : CertTree := (.conflictDup 4 6 7 10)
theorem t25081_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,2,6,4] [] [] t25081 = true := by
  decide +kernel
def t25080 : CertTree := (.conflictDup 2 4 8 10)
theorem t25080_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,2,6,4] [] [] t25080 = true := by
  decide +kernel
def t25079 : CertTree := (.conflictDup 1 3 8 10)
theorem t25079_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,2,6,4] [] [] t25079 = true := by
  decide +kernel
def t25078 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25078_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,2,6,4] [7] [] t25078 = true := by
  decide +kernel
def t25077 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25077_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,6,2,7,4] [] [] t25077 = true := by
  decide +kernel
def t25076 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25076_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,6,2,0,4] [] [] t25076 = true := by
  decide +kernel
def t25075 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t25075_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,6,2,0,4] [] [] t25075 = true := by
  decide +kernel
def t25074 : CertTree := (.conflictDup 0 2 6 8)
theorem t25074_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,6,2,0,4] [] [] t25074 = true := by
  decide +kernel
def t25073 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25073_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,6,2,0,4] [7] [] t25073 = true := by
  decide +kernel
def t25072 : CertTree := (.conflictDup 4 6 8 10)
theorem t25072_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,0,2,7,4] [] [] t25072 = true := by
  decide +kernel
def t25071 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25071_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,7,2,0,4] [] [] t25071 = true := by
  decide +kernel
def t25070 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25070_ok : checkTreeNode 11 72 8 [1,0,3,7,5,6,0,2,0,4] [] [] t25070 = true := by
  decide +kernel
def t25069 : CertTree := (.conflictDup 0 3 4 6)
theorem t25069_ok : checkTreeNode 11 72 8 [1,7,3,0,5,6,0,2,0,4] [] [] t25069 = true := by
  decide +kernel
def t25068 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25068_ok : checkTreeNode 11 72 8 [1,0,3,0,5,6,0,2,0,4] [7] [] t25068 = true := by
  decide +kernel
def t25067 : CertTree := (.conflictDup 3 5 8 10)
theorem t25067_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,0,2,7,4] [] [] t25067 = true := by
  decide +kernel
def t25066 : CertTree := (.conflictDup 2 4 6 8)
theorem t25066_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,7,2,0,4] [] [] t25066 = true := by
  decide +kernel
def t25065 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25065_ok : checkTreeNode 11 72 8 [1,0,3,6,5,7,0,2,0,4] [] [] t25065 = true := by
  decide +kernel
def t25064 : CertTree := (.conflictDup 0 3 3 5)
theorem t25064_ok : checkTreeNode 11 72 8 [1,7,3,6,5,0,0,2,0,4] [] [] t25064 = true := by
  decide +kernel
def t25063 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25063_ok : checkTreeNode 11 72 8 [1,0,3,6,5,0,0,2,0,4] [7] [] t25063 = true := by
  decide +kernel
def t25062 : CertTree := (.branch false t49402 [(3,t49403),(5,t49404),(6,t49405),(8,t49406)])
theorem t25062_ok : checkTreeNode 11 72 8 [1,6,3,0,5,0,0,2,0,4] [] [] t25062 = true := by
  dsimp only [t25062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49402_ok,t49403_ok,t49404_ok,t49405_ok,t49406_ok]
  decide +kernel
def t25061 : CertTree := (.conflictDup 0 3 7 9)
theorem t25061_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,0,2,7,4] [] [] t25061 = true := by
  decide +kernel
def t25060 : CertTree := (.conflictDup 0 3 6 8)
theorem t25060_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,7,2,0,4] [] [] t25060 = true := by
  decide +kernel
def t25059 : CertTree := (.advance 1 3 t49401)
theorem t25059_ok : checkTreeNode 11 72 8 [1,5,3,0,0,7,0,2,0,4] [] [] t25059 = true := by
  dsimp only [t25059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49401_ok]
  decide +kernel
def t25058 : CertTree := (.advance 1 3 t49400)
theorem t25058_ok : checkTreeNode 11 72 8 [1,5,3,0,7,0,0,2,0,4] [] [] t25058 = true := by
  dsimp only [t25058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49400_ok]
  decide +kernel
def t25057 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t25057_ok : checkTreeNode 11 72 8 [1,5,3,7,0,0,0,2,0,4] [] [] t25057 = true := by
  decide +kernel
def t25056 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t25056_ok : checkTreeNode 11 72 8 [1,5,3,0,0,0,0,2,0,4] [7] [] t25056 = true := by
  decide +kernel
def t10117 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t10117_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,6,2,5,4] [] [] t10117 = true := by
  decide +kernel
def t10116 : CertTree := (.advance 7 9 t25100)
theorem t10116_ok : checkTreeNode 11 72 7 [1,0,3,0,0,6,0,2,5,4] [] [] t10116 = true := by
  dsimp only [t10116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25100_ok]
  decide +kernel
def t10115 : CertTree := (.advance 7 9 t25099)
theorem t10115_ok : checkTreeNode 11 72 7 [1,0,3,0,6,0,0,2,5,4] [] [] t10115 = true := by
  dsimp only [t10115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25099_ok]
  decide +kernel
def t10114 : CertTree := (.conflictDup 2 4 8 10)
theorem t10114_ok : checkTreeNode 11 72 7 [1,0,3,6,0,0,0,2,5,4] [] [] t10114 = true := by
  decide +kernel
def t10113 : CertTree := (.conflictDup 1 3 8 10)
theorem t10113_ok : checkTreeNode 11 72 7 [1,6,3,0,0,0,0,2,5,4] [] [] t10113 = true := by
  decide +kernel
def t10112 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t10112_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,2,5,4] [6] [] t10112 = true := by
  decide +kernel
def t10111 : CertTree := (.branch false t25094 [(1,t25095),(3,t25096),(4,t25097),(6,t25098)])
theorem t10111_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,2,6,4] [] [] t10111 = true := by
  dsimp only [t10111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25094_ok,t25095_ok,t25096_ok,t25097_ok,t25098_ok]
  decide +kernel
def t10110 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t10110_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,6,2,0,4] [] [] t10110 = true := by
  decide +kernel
def t10109 : CertTree := (.branch false t25089 [(1,t25090),(3,t25091),(6,t25092),(8,t25093)])
theorem t10109_ok : checkTreeNode 11 72 7 [1,0,3,0,6,5,0,2,0,4] [] [] t10109 = true := by
  dsimp only [t10109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25089_ok,t25090_ok,t25091_ok,t25092_ok,t25093_ok]
  decide +kernel
def t10108 : CertTree := (.branch false t25084 [(1,t25085),(4,t25086),(6,t25087),(8,t25088)])
theorem t10108_ok : checkTreeNode 11 72 7 [1,0,3,6,0,5,0,2,0,4] [] [] t10108 = true := by
  dsimp only [t10108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25084_ok,t25085_ok,t25086_ok,t25087_ok,t25088_ok]
  decide +kernel
def t10107 : CertTree := (.advance 0 2 t25083)
theorem t10107_ok : checkTreeNode 11 72 7 [1,6,3,0,0,5,0,2,0,4] [] [] t10107 = true := by
  dsimp only [t10107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25083_ok]
  decide +kernel
def t10106 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10106_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,2,0,4] [6] [] t10106 = true := by
  decide +kernel
def t10105 : CertTree := (.branch false t25078 [(1,t25079),(3,t25080),(5,t25081),(6,t25082)])
theorem t10105_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,2,6,4] [] [] t10105 = true := by
  dsimp only [t10105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25078_ok,t25079_ok,t25080_ok,t25081_ok,t25082_ok]
  decide +kernel
def t10104 : CertTree := (.branch false t25073 [(1,t25074),(3,t25075),(5,t25076),(8,t25077)])
theorem t10104_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,6,2,0,4] [] [] t10104 = true := by
  dsimp only [t10104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25073_ok,t25074_ok,t25075_ok,t25076_ok,t25077_ok]
  decide +kernel
def t10103 : CertTree := (.branch false t25068 [(1,t25069),(3,t25070),(6,t25071),(8,t25072)])
theorem t10103_ok : checkTreeNode 11 72 7 [1,0,3,0,5,6,0,2,0,4] [] [] t10103 = true := by
  dsimp only [t10103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25068_ok,t25069_ok,t25070_ok,t25071_ok,t25072_ok]
  decide +kernel
def t10102 : CertTree := (.branch false t25063 [(1,t25064),(5,t25065),(6,t25066),(8,t25067)])
theorem t10102_ok : checkTreeNode 11 72 7 [1,0,3,6,5,0,0,2,0,4] [] [] t10102 = true := by
  dsimp only [t10102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25063_ok,t25064_ok,t25065_ok,t25066_ok,t25067_ok]
  decide +kernel
def t10101 : CertTree := (.advance 0 2 t25062)
theorem t10101_ok : checkTreeNode 11 72 7 [1,6,3,0,5,0,0,2,0,4] [] [] t10101 = true := by
  dsimp only [t10101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25062_ok]
  decide +kernel
def t10100 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10100_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,2,0,4] [6] [] t10100 = true := by
  decide +kernel
def t10099 : CertTree := (.branch false t25056 [(3,t25057),(4,t25058),(5,t25059),(6,t25060),(8,t25061)])
theorem t10099_ok : checkTreeNode 11 72 7 [1,5,3,0,0,0,0,2,0,4] [] [] t10099 = true := by
  dsimp only [t10099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25056_ok,t25057_ok,t25058_ok,t25059_ok,t25060_ok,t25061_ok]
  decide +kernel
def t3139 : CertTree := (.branch false t10112 [(1,t10113),(3,t10114),(4,t10115),(5,t10116),(6,t10117)])
theorem t3139_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,2,5,4] [] [] t3139 = true := by
  dsimp only [t3139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10112_ok,t10113_ok,t10114_ok,t10115_ok,t10116_ok,t10117_ok]
  decide +kernel
def t3138 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t3138_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,2,0,4] [] [] t3138 = true := by
  decide +kernel
def t3137 : CertTree := (.branch false t10106 [(1,t10107),(3,t10108),(4,t10109),(6,t10110),(8,t10111)])
theorem t3137_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,2,0,4] [] [] t3137 = true := by
  dsimp only [t3137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10106_ok,t10107_ok,t10108_ok,t10109_ok,t10110_ok,t10111_ok]
  decide +kernel
def t3136 : CertTree := (.branch false t10100 [(1,t10101),(3,t10102),(5,t10103),(6,t10104),(8,t10105)])
theorem t3136_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,2,0,4] [] [] t3136 = true := by
  dsimp only [t3136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10100_ok,t10101_ok,t10102_ok,t10103_ok,t10104_ok,t10105_ok]
  decide +kernel
def t3135 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t3135_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,2,0,4] [] [] t3135 = true := by
  decide +kernel
def t3134 : CertTree := (.advance 0 2 t10099)
theorem t3134_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,2,0,4] [] [] t3134 = true := by
  dsimp only [t3134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10099_ok]
  decide +kernel
def t3133 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t3133_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,2,0,4] [5] [] t3133 = true := by
  decide +kernel
def t685 : CertTree := (.dual 30 [(1,p 0xaaa52505554472906962882),(2,p 0xaaa52505513c62905922082),(2,p 0xaaa52503cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t685_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,2,0,0] [4] [] t685 = true := by
  decide +kernel
def t684 : CertTree := (.branch false t3133 [(1,t3134),(3,t3135),(4,t3136),(5,t3137),(6,t3138),(8,t3139)])
theorem t684_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,2,0,4] [] [] t684 = true := by
  dsimp only [t684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3133_ok,t3134_ok,t3135_ok,t3136_ok,t3137_ok,t3138_ok,t3139_ok]
  decide +kernel
end Pure11L72
