import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210179 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t210179_ok : checkTreeNode 12 85 16 [3,9,4,0,1,10,8,6,15,5,2] [] [] t210179 = true := by
  decide +kernel
def t210178 : CertTree := (.conflictDup 2 4 4 7)
theorem t210178_ok : checkTreeNode 12 85 16 [3,9,4,15,1,10,8,6,0,5,2] [] [] t210178 = true := by
  decide +kernel
def t210177 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210177_ok : checkTreeNode 12 85 16 [3,9,4,0,1,10,8,6,0,5,2] [15] [] t210177 = true := by
  decide +kernel
def t207946 : CertTree := (.branch false t210177 [(3,t210178),(8,t210179)])
theorem t207946_ok : checkTreeNode 12 85 15 [3,9,4,0,1,10,8,6,0,5,2] [] [] t207946 = true := by
  dsimp only [t207946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210177_ok,t210178_ok,t210179_ok]
  decide +kernel
def t207945 : CertTree := (.conflictDup 6 8 8 11)
theorem t207945_ok : checkTreeNode 12 85 15 [3,8,4,0,1,9,14,6,13,5,2] [] [] t207945 = true := by
  decide +kernel
def t207944 : CertTree := (.conflictDup 2 4 8 10)
theorem t207944_ok : checkTreeNode 12 85 15 [3,8,4,14,1,9,0,6,13,5,2] [] [] t207944 = true := by
  decide +kernel
def t207943 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207943_ok : checkTreeNode 12 85 15 [3,8,4,0,1,9,0,6,13,5,2] [14] [] t207943 = true := by
  decide +kernel
def t207942 : CertTree := (.conflictDup 6 8 8 10)
theorem t207942_ok : checkTreeNode 12 85 15 [3,8,4,0,1,9,13,6,14,5,2] [] [] t207942 = true := by
  decide +kernel
def t207941 : CertTree := (.conflictDup 2 5 6 8)
theorem t207941_ok : checkTreeNode 12 85 15 [3,8,4,14,1,9,13,6,0,5,2] [] [] t207941 = true := by
  decide +kernel
def t207940 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207940_ok : checkTreeNode 12 85 15 [3,8,4,0,1,9,13,6,0,5,2] [14] [] t207940 = true := by
  decide +kernel
def t201301 : CertTree := (.advance 6 8 t207946)
theorem t201301_ok : checkTreeNode 12 85 14 [3,9,4,0,1,10,8,6,0,5,2] [] [] t201301 = true := by
  dsimp only [t201301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207946_ok]
  decide +kernel
def t201300 : CertTree := (.branch false t207943 [(3,t207944),(6,t207945)])
theorem t201300_ok : checkTreeNode 12 85 14 [3,8,4,0,1,9,0,6,13,5,2] [] [] t201300 = true := by
  dsimp only [t201300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207943_ok,t207944_ok,t207945_ok]
  decide +kernel
def t201299 : CertTree := (.branch false t207940 [(3,t207941),(8,t207942)])
theorem t201299_ok : checkTreeNode 12 85 14 [3,8,4,0,1,9,13,6,0,5,2] [] [] t201299 = true := by
  dsimp only [t201299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207940_ok,t207941_ok,t207942_ok]
  decide +kernel
def t201298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201298_ok : checkTreeNode 12 85 14 [3,8,4,13,1,9,0,6,0,5,2] [] [] t201298 = true := by
  decide +kernel
def t201297 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201297_ok : checkTreeNode 12 85 14 [3,8,4,0,1,9,0,6,0,5,2] [13] [] t201297 = true := by
  decide +kernel
def t185915 : CertTree := (.advance 1 3 t201301)
theorem t185915_ok : checkTreeNode 12 85 13 [3,9,4,0,1,10,8,6,0,5,2] [] [] t185915 = true := by
  dsimp only [t185915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201301_ok]
  decide +kernel
def t185914 : CertTree := (.branch false t201297 [(3,t201298),(6,t201299),(8,t201300)])
theorem t185914_ok : checkTreeNode 12 85 13 [3,8,4,0,1,9,0,6,0,5,2] [] [] t185914 = true := by
  dsimp only [t185914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201297_ok,t201298_ok,t201299_ok,t201300_ok]
  decide +kernel
def t185913 : CertTree := (.conflictDup 6 8 8 11)
theorem t185913_ok : checkTreeNode 12 85 13 [3,6,4,0,1,0,11,8,12,5,2] [] [] t185913 = true := by
  decide +kernel
def t185912 : CertTree := (.conflictDup 0 3 4 6)
theorem t185912_ok : checkTreeNode 12 85 13 [3,6,4,0,1,12,11,8,0,5,2] [] [] t185912 = true := by
  decide +kernel
def t185911 : CertTree := (.conflictDup 0 3 3 5)
theorem t185911_ok : checkTreeNode 12 85 13 [3,6,4,12,1,0,11,8,0,5,2] [] [] t185911 = true := by
  decide +kernel
def t185910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185910_ok : checkTreeNode 12 85 13 [3,6,4,0,1,0,11,8,0,5,2] [12] [] t185910 = true := by
  decide +kernel
def t185909 : CertTree := (.conflictDup 6 8 8 11)
theorem t185909_ok : checkTreeNode 12 85 13 [3,6,4,0,1,0,8,11,12,5,2] [] [] t185909 = true := by
  decide +kernel
def t185908 : CertTree := (.conflictDup 0 3 4 6)
theorem t185908_ok : checkTreeNode 12 85 13 [3,6,4,0,1,12,8,11,0,5,2] [] [] t185908 = true := by
  decide +kernel
def t185907 : CertTree := (.conflictDup 0 3 3 5)
theorem t185907_ok : checkTreeNode 12 85 13 [3,6,4,12,1,0,8,11,0,5,2] [] [] t185907 = true := by
  decide +kernel
def t185906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185906_ok : checkTreeNode 12 85 13 [3,6,4,0,1,0,8,11,0,5,2] [12] [] t185906 = true := by
  decide +kernel
def t157056 : CertTree := (.advance 0 2 t185915)
theorem t157056_ok : checkTreeNode 12 85 12 [3,9,4,0,1,10,8,6,0,5,2] [] [] t157056 = true := by
  dsimp only [t157056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185915_ok]
  decide +kernel
def t157055 : CertTree := (.advance 1 3 t185914)
theorem t157055_ok : checkTreeNode 12 85 12 [3,8,4,0,1,9,0,6,0,5,2] [] [] t157055 = true := by
  dsimp only [t157055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185914_ok]
  decide +kernel
def t157054 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a)] [])
theorem t157054_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,0,8,11,5,2] [] [] t157054 = true := by
  decide +kernel
def t157053 : CertTree := (.branch false t185910 [(3,t185911),(5,t185912),(8,t185913)])
theorem t157053_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,11,8,0,5,2] [] [] t157053 = true := by
  dsimp only [t157053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185910_ok,t185911_ok,t185912_ok,t185913_ok]
  decide +kernel
def t157052 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t157052_ok : checkTreeNode 12 85 12 [3,6,4,0,1,11,0,8,0,5,2] [] [] t157052 = true := by
  decide +kernel
def t157051 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t157051_ok : checkTreeNode 12 85 12 [3,6,4,11,1,0,0,8,0,5,2] [] [] t157051 = true := by
  decide +kernel
def t157050 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t157050_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,0,8,0,5,2] [11] [] t157050 = true := by
  decide +kernel
def t157049 : CertTree := (.dual 4 [(1,p 0x990838f1cc5162906)] [])
theorem t157049_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,8,0,11,5,2] [] [] t157049 = true := by
  decide +kernel
def t157048 : CertTree := (.branch false t185906 [(3,t185907),(5,t185908),(8,t185909)])
theorem t157048_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,8,11,0,5,2] [] [] t157048 = true := by
  dsimp only [t157048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185906_ok,t185907_ok,t185908_ok,t185909_ok]
  decide +kernel
def t157047 : CertTree := (.dual 5 [(1,p 0x5d12107162906),(1,p 0x4c84202108),(1,p 0x264210),(1,p 0x4210)] [])
theorem t157047_ok : checkTreeNode 12 85 12 [3,6,4,0,1,11,8,0,0,5,2] [] [] t157047 = true := by
  decide +kernel
def t157046 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t157046_ok : checkTreeNode 12 85 12 [3,6,4,11,1,0,8,0,0,5,2] [] [] t157046 = true := by
  decide +kernel
def t157045 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157045_ok : checkTreeNode 12 85 12 [3,6,4,0,1,0,8,0,0,5,2] [11] [] t157045 = true := by
  decide +kernel
def t117090 : CertTree := (.conflictDup 0 3 7 9)
theorem t117090_ok : checkTreeNode 12 85 11 [3,9,4,0,1,0,8,6,10,5,2] [] [] t117090 = true := by
  decide +kernel
def t117089 : CertTree := (.advance 4 6 t157056)
theorem t117089_ok : checkTreeNode 12 85 11 [3,9,4,0,1,10,8,6,0,5,2] [] [] t117089 = true := by
  dsimp only [t117089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157056_ok]
  decide +kernel
def t117088 : CertTree := (.conflictDup 2 4 6 8)
theorem t117088_ok : checkTreeNode 12 85 11 [3,9,4,10,1,0,8,6,0,5,2] [] [] t117088 = true := by
  decide +kernel
def t117087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117087_ok : checkTreeNode 12 85 11 [3,9,4,0,1,0,8,6,0,5,2] [10] [] t117087 = true := by
  decide +kernel
def t117086 : CertTree := (.advance 0 2 t157055)
theorem t117086_ok : checkTreeNode 12 85 11 [3,8,4,0,1,9,0,6,0,5,2] [] [] t117086 = true := by
  dsimp only [t117086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157055_ok]
  decide +kernel
def t117085 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t117085_ok : checkTreeNode 12 85 11 [3,9,4,0,1,0,6,8,10,5,2] [] [] t117085 = true := by
  decide +kernel
def t117084 : CertTree := (.conflictDup 0 3 5 7)
theorem t117084_ok : checkTreeNode 12 85 11 [3,9,4,0,1,10,6,8,0,5,2] [] [] t117084 = true := by
  decide +kernel
def t117083 : CertTree := (.conflictDup 2 4 6 8)
theorem t117083_ok : checkTreeNode 12 85 11 [3,9,4,10,1,0,6,8,0,5,2] [] [] t117083 = true := by
  decide +kernel
def t117082 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117082_ok : checkTreeNode 12 85 11 [3,9,4,0,1,0,6,8,0,5,2] [10] [] t117082 = true := by
  decide +kernel
def t117081 : CertTree := (.branch false t157050 [(3,t157051),(5,t157052),(6,t157053),(8,t157054)])
theorem t117081_ok : checkTreeNode 12 85 11 [3,6,4,0,1,0,0,8,0,5,2] [] [] t117081 = true := by
  dsimp only [t117081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157050_ok,t157051_ok,t157052_ok,t157053_ok,t157054_ok]
  decide +kernel
def t117080 : CertTree := (.branch false t157045 [(3,t157046),(5,t157047),(7,t157048),(8,t157049)])
theorem t117080_ok : checkTreeNode 12 85 11 [3,6,4,0,1,0,8,0,0,5,2] [] [] t117080 = true := by
  dsimp only [t117080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157045_ok,t157046_ok,t157047_ok,t157048_ok,t157049_ok]
  decide +kernel
def t78146 : CertTree := (.conflictDup 6 8 8 10)
theorem t78146_ok : checkTreeNode 12 85 10 [3,0,4,0,1,0,8,6,9,5,2] [] [] t78146 = true := by
  decide +kernel
def t78145 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t78145_ok : checkTreeNode 12 85 10 [3,0,4,0,1,9,8,6,0,5,2] [] [] t78145 = true := by
  decide +kernel
def t78144 : CertTree := (.conflictDup 2 5 6 8)
theorem t78144_ok : checkTreeNode 12 85 10 [3,0,4,9,1,0,8,6,0,5,2] [] [] t78144 = true := by
  decide +kernel
def t78143 : CertTree := (.branch false t117087 [(3,t117088),(5,t117089),(8,t117090)])
theorem t78143_ok : checkTreeNode 12 85 10 [3,9,4,0,1,0,8,6,0,5,2] [] [] t78143 = true := by
  dsimp only [t78143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117087_ok,t117088_ok,t117089_ok,t117090_ok]
  decide +kernel
def t78142 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78142_ok : checkTreeNode 12 85 10 [3,0,4,0,1,0,8,6,0,5,2] [9] [] t78142 = true := by
  decide +kernel
def t78141 : CertTree := (.conflictDup 0 3 7 9)
theorem t78141_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,0,6,9,5,2] [] [] t78141 = true := by
  decide +kernel
def t78140 : CertTree := (.conflictDup 0 3 6 8)
theorem t78140_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,9,6,0,5,2] [] [] t78140 = true := by
  decide +kernel
def t78139 : CertTree := (.advance 4 6 t117086)
theorem t78139_ok : checkTreeNode 12 85 10 [3,8,4,0,1,9,0,6,0,5,2] [] [] t78139 = true := by
  dsimp only [t78139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117086_ok]
  decide +kernel
def t78138 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78138_ok : checkTreeNode 12 85 10 [3,8,4,9,1,0,0,6,0,5,2] [] [] t78138 = true := by
  decide +kernel
def t78137 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78137_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,0,6,0,5,2] [9] [] t78137 = true := by
  decide +kernel
def t78136 : CertTree := (.conflictDup 6 8 8 10)
theorem t78136_ok : checkTreeNode 12 85 10 [3,0,4,0,1,0,6,8,9,5,2] [] [] t78136 = true := by
  decide +kernel
def t78135 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t78135_ok : checkTreeNode 12 85 10 [3,0,4,0,1,9,6,8,0,5,2] [] [] t78135 = true := by
  decide +kernel
def t78134 : CertTree := (.conflictDup 2 5 6 8)
theorem t78134_ok : checkTreeNode 12 85 10 [3,0,4,9,1,0,6,8,0,5,2] [] [] t78134 = true := by
  decide +kernel
def t78133 : CertTree := (.branch false t117082 [(3,t117083),(5,t117084),(8,t117085)])
theorem t78133_ok : checkTreeNode 12 85 10 [3,9,4,0,1,0,6,8,0,5,2] [] [] t78133 = true := by
  dsimp only [t78133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117082_ok,t117083_ok,t117084_ok,t117085_ok]
  decide +kernel
def t78132 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78132_ok : checkTreeNode 12 85 10 [3,0,4,0,1,0,6,8,0,5,2] [9] [] t78132 = true := by
  decide +kernel
def t78131 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t78131_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,6,0,9,5,2] [] [] t78131 = true := by
  decide +kernel
def t78130 : CertTree := (.conflictDup 0 3 6 8)
theorem t78130_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,6,9,0,5,2] [] [] t78130 = true := by
  decide +kernel
def t78129 : CertTree := (.conflictDup 0 3 5 7)
theorem t78129_ok : checkTreeNode 12 85 10 [3,8,4,0,1,9,6,0,0,5,2] [] [] t78129 = true := by
  decide +kernel
def t78128 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78128_ok : checkTreeNode 12 85 10 [3,8,4,9,1,0,6,0,0,5,2] [] [] t78128 = true := by
  decide +kernel
def t78127 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78127_ok : checkTreeNode 12 85 10 [3,8,4,0,1,0,6,0,0,5,2] [9] [] t78127 = true := by
  decide +kernel
def t78126 : CertTree := (.advance 1 3 t117081)
theorem t78126_ok : checkTreeNode 12 85 10 [3,6,4,0,1,0,0,8,0,5,2] [] [] t78126 = true := by
  dsimp only [t78126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117081_ok]
  decide +kernel
def t78125 : CertTree := (.advance 1 3 t117080)
theorem t78125_ok : checkTreeNode 12 85 10 [3,6,4,0,1,0,8,0,0,5,2] [] [] t78125 = true := by
  dsimp only [t78125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117080_ok]
  decide +kernel
def t78124 : CertTree := (.conflictDup 0 3 7 9)
theorem t78124_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,0,5,9,6,2] [] [] t78124 = true := by
  decide +kernel
def t78123 : CertTree := (.conflictDup 0 3 6 8)
theorem t78123_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,9,5,0,6,2] [] [] t78123 = true := by
  decide +kernel
def t78122 : CertTree := (.conflictDup 0 2 4 6)
theorem t78122_ok : checkTreeNode 12 85 10 [3,7,4,0,1,9,0,5,0,6,2] [] [] t78122 = true := by
  decide +kernel
def t78121 : CertTree := (.conflictDup 0 2 3 5)
theorem t78121_ok : checkTreeNode 12 85 10 [3,7,4,9,1,0,0,5,0,6,2] [] [] t78121 = true := by
  decide +kernel
def t78120 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78120_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,0,5,0,6,2] [9] [] t78120 = true := by
  decide +kernel
def t78119 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t78119_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,5,0,9,6,2] [] [] t78119 = true := by
  decide +kernel
def t78118 : CertTree := (.conflictDup 0 3 6 8)
theorem t78118_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,5,9,0,6,2] [] [] t78118 = true := by
  decide +kernel
def t78117 : CertTree := (.conflictDup 0 3 5 7)
theorem t78117_ok : checkTreeNode 12 85 10 [3,7,4,0,1,9,5,0,0,6,2] [] [] t78117 = true := by
  decide +kernel
def t78116 : CertTree := (.conflictDup 0 2 3 5)
theorem t78116_ok : checkTreeNode 12 85 10 [3,7,4,9,1,0,5,0,0,6,2] [] [] t78116 = true := by
  decide +kernel
def t78115 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78115_ok : checkTreeNode 12 85 10 [3,7,4,0,1,0,5,0,0,6,2] [9] [] t78115 = true := by
  decide +kernel
def t42434 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42434_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,0,6,8,5,2] [] [] t42434 = true := by
  decide +kernel
def t42433 : CertTree := (.branch false t78142 [(1,t78143),(3,t78144),(5,t78145),(8,t78146)])
theorem t42433_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,8,6,0,5,2] [] [] t42433 = true := by
  dsimp only [t42433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78142_ok,t78143_ok,t78144_ok,t78145_ok,t78146_ok]
  decide +kernel
def t42432 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42432_ok : checkTreeNode 12 85 9 [3,0,4,0,1,8,0,6,0,5,2] [] [] t42432 = true := by
  decide +kernel
def t42431 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42431_ok : checkTreeNode 12 85 9 [3,0,4,8,1,0,0,6,0,5,2] [] [] t42431 = true := by
  decide +kernel
def t42430 : CertTree := (.branch false t78137 [(3,t78138),(5,t78139),(6,t78140),(8,t78141)])
theorem t42430_ok : checkTreeNode 12 85 9 [3,8,4,0,1,0,0,6,0,5,2] [] [] t42430 = true := by
  dsimp only [t42430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78137_ok,t78138_ok,t78139_ok,t78140_ok,t78141_ok]
  decide +kernel
def t42429 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42429_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,0,6,0,5,2] [8] [] t42429 = true := by
  decide +kernel
def t42428 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42428_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,6,0,8,5,2] [] [] t42428 = true := by
  decide +kernel
def t42427 : CertTree := (.branch false t78132 [(1,t78133),(3,t78134),(5,t78135),(8,t78136)])
theorem t42427_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,6,8,0,5,2] [] [] t42427 = true := by
  dsimp only [t42427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78132_ok,t78133_ok,t78134_ok,t78135_ok,t78136_ok]
  decide +kernel
def t42426 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42426_ok : checkTreeNode 12 85 9 [3,0,4,0,1,8,6,0,0,5,2] [] [] t42426 = true := by
  decide +kernel
def t42425 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42425_ok : checkTreeNode 12 85 9 [3,0,4,8,1,0,6,0,0,5,2] [] [] t42425 = true := by
  decide +kernel
def t42424 : CertTree := (.branch false t78127 [(3,t78128),(5,t78129),(7,t78130),(8,t78131)])
theorem t42424_ok : checkTreeNode 12 85 9 [3,8,4,0,1,0,6,0,0,5,2] [] [] t42424 = true := by
  dsimp only [t42424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78127_ok,t78128_ok,t78129_ok,t78130_ok,t78131_ok]
  decide +kernel
def t42423 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42423_ok : checkTreeNode 12 85 9 [3,0,4,0,1,0,6,0,0,5,2] [8] [] t42423 = true := by
  decide +kernel
def t42422 : CertTree := (.conflictDup 0 3 8 10)
theorem t42422_ok : checkTreeNode 12 85 9 [3,6,4,0,1,0,0,0,8,5,2] [] [] t42422 = true := by
  decide +kernel
def t42421 : CertTree := (.advance 0 2 t78126)
theorem t42421_ok : checkTreeNode 12 85 9 [3,6,4,0,1,0,0,8,0,5,2] [] [] t42421 = true := by
  dsimp only [t42421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78126_ok]
  decide +kernel
def t42420 : CertTree := (.advance 0 2 t78125)
theorem t42420_ok : checkTreeNode 12 85 9 [3,6,4,0,1,0,8,0,0,5,2] [] [] t42420 = true := by
  dsimp only [t42420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78125_ok]
  decide +kernel
def t42419 : CertTree := (.conflictDup 0 2 4 6)
theorem t42419_ok : checkTreeNode 12 85 9 [3,6,4,0,1,8,0,0,0,5,2] [] [] t42419 = true := by
  decide +kernel
def t42418 : CertTree := (.conflictDup 0 2 3 5)
theorem t42418_ok : checkTreeNode 12 85 9 [3,6,4,8,1,0,0,0,0,5,2] [] [] t42418 = true := by
  decide +kernel
def t42417 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42417_ok : checkTreeNode 12 85 9 [3,6,4,0,1,0,0,0,0,5,2] [8] [] t42417 = true := by
  decide +kernel
def t42416 : CertTree := (.branch false t78120 [(3,t78121),(5,t78122),(6,t78123),(8,t78124)])
theorem t42416_ok : checkTreeNode 12 85 9 [3,7,4,0,1,0,0,5,0,6,2] [] [] t42416 = true := by
  dsimp only [t42416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78120_ok,t78121_ok,t78122_ok,t78123_ok,t78124_ok]
  decide +kernel
def t42415 : CertTree := (.branch false t78115 [(3,t78116),(5,t78117),(7,t78118),(8,t78119)])
theorem t42415_ok : checkTreeNode 12 85 9 [3,7,4,0,1,0,5,0,0,6,2] [] [] t42415 = true := by
  dsimp only [t42415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78115_ok,t78116_ok,t78117_ok,t78118_ok,t78119_ok]
  decide +kernel
def t21195 : CertTree := (.branch false t42429 [(1,t42430),(3,t42431),(5,t42432),(6,t42433),(8,t42434)])
theorem t21195_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,0,6,0,5,2] [] [] t21195 = true := by
  dsimp only [t21195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42429_ok,t42430_ok,t42431_ok,t42432_ok,t42433_ok,t42434_ok]
  decide +kernel
def t21194 : CertTree := (.branch false t42423 [(1,t42424),(3,t42425),(5,t42426),(7,t42427),(8,t42428)])
theorem t21194_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,6,0,0,5,2] [] [] t21194 = true := by
  dsimp only [t21194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42423_ok,t42424_ok,t42425_ok,t42426_ok,t42427_ok,t42428_ok]
  decide +kernel
def t21193 : CertTree := (.branch false t42417 [(3,t42418),(5,t42419),(6,t42420),(7,t42421),(8,t42422)])
theorem t21193_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,0,0,0,5,2] [] [] t21193 = true := by
  dsimp only [t21193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42417_ok,t42418_ok,t42419_ok,t42420_ok,t42421_ok,t42422_ok]
  decide +kernel
def t21192 : CertTree := (.conflictDup 0 2 9 11)
theorem t21192_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,0,0,5,7,2] [] [] t21192 = true := by
  decide +kernel
def t21191 : CertTree := (.dual 10000 [(385,p 0x172d4916a4134c931468c41852082902),(512,p 0x172d4916a41344731468a41842082102),(641,p 0x5cb5245a904cf1cc5162906),(257,p 0x5ca52479a318a)] [])
theorem t21191_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,0,7,5,0,2] [] [] t21191 = true := by
  decide +kernel
def t21190 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21190_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,7,0,5,0,2] [] [] t21190 = true := by
  decide +kernel
def t21189 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939478c41862082902),(2,p 0xb96a4933c73982908)] [])
theorem t21189_ok : checkTreeNode 12 85 8 [3,6,4,0,1,7,0,0,5,0,2] [] [] t21189 = true := by
  decide +kernel
def t21188 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t21188_ok : checkTreeNode 12 85 8 [3,6,4,7,1,0,0,0,5,0,2] [] [] t21188 = true := by
  decide +kernel
def t21187 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t21187_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,0,0,5,0,2] [7] [] t21187 = true := by
  decide +kernel
def t21186 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t21186_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,0,5,7,6,2] [] [] t21186 = true := by
  decide +kernel
def t21185 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21185_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,7,5,0,6,2] [] [] t21185 = true := by
  decide +kernel
def t21184 : CertTree := (.conflictDup 4 6 9 11)
theorem t21184_ok : checkTreeNode 12 85 8 [3,0,4,0,1,7,0,5,0,6,2] [] [] t21184 = true := by
  decide +kernel
def t21183 : CertTree := (.conflictDup 3 5 9 11)
theorem t21183_ok : checkTreeNode 12 85 8 [3,0,4,7,1,0,0,5,0,6,2] [] [] t21183 = true := by
  decide +kernel
def t21182 : CertTree := (.advance 9 11 t42416)
theorem t21182_ok : checkTreeNode 12 85 8 [3,7,4,0,1,0,0,5,0,6,2] [] [] t21182 = true := by
  dsimp only [t21182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42416_ok]
  decide +kernel
def t21181 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21181_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,0,5,0,6,2] [7] [] t21181 = true := by
  decide +kernel
def t21180 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21180_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,5,0,7,6,2] [] [] t21180 = true := by
  decide +kernel
def t21179 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21179_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,5,7,0,6,2] [] [] t21179 = true := by
  decide +kernel
def t21178 : CertTree := (.conflictDup 4 6 9 11)
theorem t21178_ok : checkTreeNode 12 85 8 [3,0,4,0,1,7,5,0,0,6,2] [] [] t21178 = true := by
  decide +kernel
def t21177 : CertTree := (.conflictDup 3 5 9 11)
theorem t21177_ok : checkTreeNode 12 85 8 [3,0,4,7,1,0,5,0,0,6,2] [] [] t21177 = true := by
  decide +kernel
def t21176 : CertTree := (.advance 9 11 t42415)
theorem t21176_ok : checkTreeNode 12 85 8 [3,7,4,0,1,0,5,0,0,6,2] [] [] t21176 = true := by
  dsimp only [t21176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42415_ok]
  decide +kernel
def t21175 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21175_ok : checkTreeNode 12 85 8 [3,0,4,0,1,0,5,0,0,6,2] [7] [] t21175 = true := by
  decide +kernel
def t21174 : CertTree := (.conflictDup 0 2 9 11)
theorem t21174_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,5,0,0,7,2] [] [] t21174 = true := by
  decide +kernel
def t21173 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21173_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,5,0,7,0,2] [] [] t21173 = true := by
  decide +kernel
def t21172 : CertTree := (.dual 9999 [(435,p 0x175cb4a05a4e4c831478c41852082902),(543,p 0x175cb4a05a4e44831468a41852082902),(326,p 0x2e4a523463142108),(435,p 0x1725291a318a),(326,p 0xb528318c)] [])
theorem t21172_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,5,7,0,0,2] [] [] t21172 = true := by
  decide +kernel
def t21171 : CertTree := (.conflictDup 0 3 4 7)
theorem t21171_ok : checkTreeNode 12 85 8 [3,6,4,0,1,7,5,0,0,0,2] [] [] t21171 = true := by
  decide +kernel
def t21170 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t21170_ok : checkTreeNode 12 85 8 [3,6,4,7,1,0,5,0,0,0,2] [] [] t21170 = true := by
  decide +kernel
def t21169 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t21169_ok : checkTreeNode 12 85 8 [3,6,4,0,1,0,5,0,0,0,2] [7] [] t21169 = true := by
  decide +kernel
def t21168 : CertTree := (.conflictDup 1 3 9 11)
theorem t21168_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,0,0,6,7,2] [] [] t21168 = true := by
  decide +kernel
def t21167 : CertTree := (.dual 10000 [(556,p 0x172d4916a41344831468a41852082902),(555,p 0x172d4916a41344731468a41852082902),(1111,p 0xb52879a318a),(556,p 0x2d4a1e318c),(1111,p 0x39ce)] [])
theorem t21167_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,0,7,6,0,2] [] [] t21167 = true := by
  decide +kernel
def t21166 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21166_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,7,0,6,0,2] [] [] t21166 = true := by
  decide +kernel
def t21165 : CertTree := (.conflictDup 0 2 4 6)
theorem t21165_ok : checkTreeNode 12 85 8 [3,5,4,0,1,7,0,0,6,0,2] [] [] t21165 = true := by
  decide +kernel
def t21164 : CertTree := (.conflictDup 0 2 3 5)
theorem t21164_ok : checkTreeNode 12 85 8 [3,5,4,7,1,0,0,0,6,0,2] [] [] t21164 = true := by
  decide +kernel
def t21163 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t21163_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,0,0,6,0,2] [7] [] t21163 = true := by
  decide +kernel
def t21162 : CertTree := (.conflictDup 1 3 9 11)
theorem t21162_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,6,0,0,7,2] [] [] t21162 = true := by
  decide +kernel
def t21161 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21161_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,6,0,7,0,2] [] [] t21161 = true := by
  decide +kernel
def t21160 : CertTree := (.dual 9999 [(435,p 0x175cb4a05a4e4c831478c41852082902),(543,p 0x175cb4a05a4e44831468a41852082902),(326,p 0x2e4a523463142108),(435,p 0x1725291a318a),(326,p 0xb528318c)] [])
theorem t21160_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,6,7,0,0,2] [] [] t21160 = true := by
  decide +kernel
def t21159 : CertTree := (.conflictDup 0 2 4 6)
theorem t21159_ok : checkTreeNode 12 85 8 [3,5,4,0,1,7,6,0,0,0,2] [] [] t21159 = true := by
  decide +kernel
def t21158 : CertTree := (.conflictDup 0 2 3 5)
theorem t21158_ok : checkTreeNode 12 85 8 [3,5,4,7,1,0,6,0,0,0,2] [] [] t21158 = true := by
  decide +kernel
def t21157 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t21157_ok : checkTreeNode 12 85 8 [3,5,4,0,1,0,6,0,0,0,2] [7] [] t21157 = true := by
  decide +kernel
def t10102 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t10102_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,0,6,5,2] [] [] t10102 = true := by
  decide +kernel
def t10101 : CertTree := (.advance 9 11 t21195)
theorem t10101_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,6,0,5,2] [] [] t10101 = true := by
  dsimp only [t10101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21195_ok]
  decide +kernel
def t10100 : CertTree := (.advance 9 11 t21194)
theorem t10100_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,6,0,0,5,2] [] [] t10100 = true := by
  dsimp only [t10100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21194_ok]
  decide +kernel
def t10099 : CertTree := (.conflictDup 4 6 9 11)
theorem t10099_ok : checkTreeNode 12 85 7 [3,0,4,0,1,6,0,0,0,5,2] [] [] t10099 = true := by
  decide +kernel
def t10098 : CertTree := (.conflictDup 3 5 9 11)
theorem t10098_ok : checkTreeNode 12 85 7 [3,0,4,6,1,0,0,0,0,5,2] [] [] t10098 = true := by
  decide +kernel
def t10097 : CertTree := (.advance 9 11 t21193)
theorem t10097_ok : checkTreeNode 12 85 7 [3,6,4,0,1,0,0,0,0,5,2] [] [] t10097 = true := by
  dsimp only [t10097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21193_ok]
  decide +kernel
def t10096 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t10096_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,0,0,5,2] [6] [] t10096 = true := by
  decide +kernel
def t10095 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t10095_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,0,5,6,2] [] [] t10095 = true := by
  decide +kernel
def t10094 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t10094_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,6,5,0,2] [] [] t10094 = true := by
  decide +kernel
def t10093 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10093_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,6,0,5,0,2] [] [] t10093 = true := by
  decide +kernel
def t10092 : CertTree := (.dual 10004 [(40,p 0x2e5a925d72ce616728f1c831a3082),(39,p 0x2e5a925d724e612728f1c831a3082),(477,p 0x2e5a925d324e612728d1883162882),(476,p 0x2e5a925d11ce60e728d14830e1882),(873,p 0xb96a4933c739839ca14840e1882)] [])
theorem t10092_ok : checkTreeNode 12 85 7 [3,0,4,0,1,6,0,0,5,0,2] [] [] t10092 = true := by
  decide +kernel
def t10091 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t10091_ok : checkTreeNode 12 85 7 [3,0,4,6,1,0,0,0,5,0,2] [] [] t10091 = true := by
  decide +kernel
def t10090 : CertTree := (.branch false t21187 [(3,t21188),(5,t21189),(6,t21190),(7,t21191),(9,t21192)])
theorem t10090_ok : checkTreeNode 12 85 7 [3,6,4,0,1,0,0,0,5,0,2] [] [] t10090 = true := by
  dsimp only [t10090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21187_ok,t21188_ok,t21189_ok,t21190_ok,t21191_ok,t21192_ok]
  decide +kernel
def t10089 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t10089_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,0,5,0,2] [6] [] t10089 = true := by
  decide +kernel
def t10088 : CertTree := (.branch false t21181 [(1,t21182),(3,t21183),(5,t21184),(6,t21185),(8,t21186)])
theorem t10088_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,5,0,6,2] [] [] t10088 = true := by
  dsimp only [t10088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21181_ok,t21182_ok,t21183_ok,t21184_ok,t21185_ok,t21186_ok]
  decide +kernel
def t10087 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t10087_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,5,6,0,2] [] [] t10087 = true := by
  decide +kernel
def t10086 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t10086_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,6,5,0,0,2] [] [] t10086 = true := by
  decide +kernel
def t10085 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t10085_ok : checkTreeNode 12 85 7 [3,0,4,0,1,6,0,5,0,0,2] [] [] t10085 = true := by
  decide +kernel
def t10084 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t10084_ok : checkTreeNode 12 85 7 [3,0,4,6,1,0,0,5,0,0,2] [] [] t10084 = true := by
  decide +kernel
def t10083 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10083_ok : checkTreeNode 12 85 7 [3,6,4,0,1,0,0,5,0,0,2] [] [] t10083 = true := by
  decide +kernel
def t10082 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t10082_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,0,5,0,0,2] [6] [] t10082 = true := by
  decide +kernel
def t10081 : CertTree := (.branch false t21175 [(1,t21176),(3,t21177),(5,t21178),(7,t21179),(8,t21180)])
theorem t10081_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,5,0,0,6,2] [] [] t10081 = true := by
  dsimp only [t10081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21175_ok,t21176_ok,t21177_ok,t21178_ok,t21179_ok,t21180_ok]
  decide +kernel
def t10080 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10080_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,5,0,6,0,2] [] [] t10080 = true := by
  decide +kernel
def t10079 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t10079_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,5,6,0,0,2] [] [] t10079 = true := by
  decide +kernel
def t10078 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t10078_ok : checkTreeNode 12 85 7 [3,0,4,0,1,6,5,0,0,0,2] [] [] t10078 = true := by
  decide +kernel
def t10077 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t10077_ok : checkTreeNode 12 85 7 [3,0,4,6,1,0,5,0,0,0,2] [] [] t10077 = true := by
  decide +kernel
def t10076 : CertTree := (.branch false t21169 [(3,t21170),(5,t21171),(7,t21172),(8,t21173),(9,t21174)])
theorem t10076_ok : checkTreeNode 12 85 7 [3,6,4,0,1,0,5,0,0,0,2] [] [] t10076 = true := by
  dsimp only [t10076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21169_ok,t21170_ok,t21171_ok,t21172_ok,t21173_ok,t21174_ok]
  decide +kernel
def t10075 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t10075_ok : checkTreeNode 12 85 7 [3,0,4,0,1,0,5,0,0,0,2] [6] [] t10075 = true := by
  decide +kernel
def t10074 : CertTree := (.conflictDup 0 2 9 11)
theorem t10074_ok : checkTreeNode 12 85 7 [3,5,4,0,1,0,0,0,0,6,2] [] [] t10074 = true := by
  decide +kernel
def t10073 : CertTree := (.branch false t21163 [(3,t21164),(5,t21165),(6,t21166),(7,t21167),(9,t21168)])
theorem t10073_ok : checkTreeNode 12 85 7 [3,5,4,0,1,0,0,0,6,0,2] [] [] t10073 = true := by
  dsimp only [t10073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21163_ok,t21164_ok,t21165_ok,t21166_ok,t21167_ok,t21168_ok]
  decide +kernel
def t10072 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10072_ok : checkTreeNode 12 85 7 [3,5,4,0,1,0,0,6,0,0,2] [] [] t10072 = true := by
  decide +kernel
def t10071 : CertTree := (.branch false t21157 [(3,t21158),(5,t21159),(7,t21160),(8,t21161),(9,t21162)])
theorem t10071_ok : checkTreeNode 12 85 7 [3,5,4,0,1,0,6,0,0,0,2] [] [] t10071 = true := by
  dsimp only [t10071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21157_ok,t21158_ok,t21159_ok,t21160_ok,t21161_ok,t21162_ok]
  decide +kernel
def t10070 : CertTree := (.dual 16 [(1,p 0x2ebaeb92730939478c41862083102),(1,p 0x2eba688e73073943108),(1,p 0xba64210),(2,p 0x5294)] [])
theorem t10070_ok : checkTreeNode 12 85 7 [3,5,4,0,1,6,0,0,0,0,2] [] [] t10070 = true := by
  decide +kernel
def t10069 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t10069_ok : checkTreeNode 12 85 7 [3,5,4,6,1,0,0,0,0,0,2] [] [] t10069 = true := by
  decide +kernel
def t10068 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t10068_ok : checkTreeNode 12 85 7 [3,5,4,0,1,0,0,0,0,0,2] [6] [] t10068 = true := by
  decide +kernel
def t4069 : CertTree := (.branch false t10096 [(1,t10097),(3,t10098),(5,t10099),(6,t10100),(7,t10101),(8,t10102)])
theorem t4069_ok : checkTreeNode 12 85 6 [3,0,4,0,1,0,0,0,0,5,2] [] [] t4069 = true := by
  dsimp only [t4069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10096_ok,t10097_ok,t10098_ok,t10099_ok,t10100_ok,t10101_ok,t10102_ok]
  decide +kernel
def t4068 : CertTree := (.branch false t10089 [(1,t10090),(3,t10091),(5,t10092),(6,t10093),(7,t10094),(9,t10095)])
theorem t4068_ok : checkTreeNode 12 85 6 [3,0,4,0,1,0,0,0,5,0,2] [] [] t4068 = true := by
  dsimp only [t4068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10089_ok,t10090_ok,t10091_ok,t10092_ok,t10093_ok,t10094_ok,t10095_ok]
  decide +kernel
def t4067 : CertTree := (.branch false t10082 [(1,t10083),(3,t10084),(5,t10085),(6,t10086),(8,t10087),(9,t10088)])
theorem t4067_ok : checkTreeNode 12 85 6 [3,0,4,0,1,0,0,5,0,0,2] [] [] t4067 = true := by
  dsimp only [t4067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10082_ok,t10083_ok,t10084_ok,t10085_ok,t10086_ok,t10087_ok,t10088_ok]
  decide +kernel
def t4066 : CertTree := (.branch false t10075 [(1,t10076),(3,t10077),(5,t10078),(7,t10079),(8,t10080),(9,t10081)])
theorem t4066_ok : checkTreeNode 12 85 6 [3,0,4,0,1,0,5,0,0,0,2] [] [] t4066 = true := by
  dsimp only [t4066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10075_ok,t10076_ok,t10077_ok,t10078_ok,t10079_ok,t10080_ok,t10081_ok]
  decide +kernel
def t4065 : CertTree := (.dual 10000 [(116,p 0x5d75d724e612728f1c831a3082),(349,p 0x5d75d320e610728d1883161882),(465,p 0x5d75d120e610728d18830e1882),(465,p 0x5d74d11ce60e728d14830e1882),(233,p 0x175d33c739839ca14840e1882),(698,p 0x174d11ce70e1082)] [])
theorem t4065_ok : checkTreeNode 12 85 6 [3,0,4,0,1,5,0,0,0,0,2] [] [] t4065 = true := by
  decide +kernel
def t4064 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t4064_ok : checkTreeNode 12 85 6 [3,0,4,5,1,0,0,0,0,0,2] [] [] t4064 = true := by
  decide +kernel
def t4063 : CertTree := (.branch false t10068 [(3,t10069),(5,t10070),(6,t10071),(7,t10072),(8,t10073),(9,t10074)])
theorem t4063_ok : checkTreeNode 12 85 6 [3,5,4,0,1,0,0,0,0,0,2] [] [] t4063 = true := by
  dsimp only [t4063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10068_ok,t10069_ok,t10070_ok,t10071_ok,t10072_ok,t10073_ok,t10074_ok]
  decide +kernel
def t4062 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4062_ok : checkTreeNode 12 85 6 [3,0,4,0,1,0,0,0,0,0,2] [5] [] t4062 = true := by
  decide +kernel
def t1379 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t1379_ok : checkTreeNode 12 85 5 [3,0,0,4,1,0,0,0,0,0,2] [] [] t1379 = true := by
  decide +kernel
def t1378 : CertTree := (.branch false t4062 [(1,t4063),(3,t4064),(5,t4065),(6,t4066),(7,t4067),(8,t4068),(9,t4069)])
theorem t1378_ok : checkTreeNode 12 85 5 [3,0,4,0,1,0,0,0,0,0,2] [] [] t1378 = true := by
  dsimp only [t1378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4062_ok,t4063_ok,t4064_ok,t4065_ok,t4066_ok,t4067_ok,t4068_ok,t4069_ok]
  decide +kernel
end Pure12L85
