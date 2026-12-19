import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201314 : CertTree := (.conflictDup 4 7 7 10)
theorem t201314_ok : checkTreeNode 12 85 14 [3,8,6,0,1,9,12,4,13,5,2] [] [] t201314 = true := by
  decide +kernel
def t201313 : CertTree := (.conflictDup 1 3 3 5)
theorem t201313_ok : checkTreeNode 12 85 14 [3,8,6,13,1,9,12,4,0,5,2] [] [] t201313 = true := by
  decide +kernel
def t201312 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201312_ok : checkTreeNode 12 85 14 [3,8,6,0,1,9,12,4,0,5,2] [13] [] t201312 = true := by
  decide +kernel
def t201311 : CertTree := (.conflictDup 5 7 7 10)
theorem t201311_ok : checkTreeNode 12 85 14 [3,6,8,0,1,10,12,4,13,5,2] [] [] t201311 = true := by
  decide +kernel
def t201310 : CertTree := (.conflictDup 2 5 5 7)
theorem t201310_ok : checkTreeNode 12 85 14 [3,6,8,13,1,10,12,4,0,5,2] [] [] t201310 = true := by
  decide +kernel
def t201309 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201309_ok : checkTreeNode 12 85 14 [3,6,8,0,1,10,12,4,0,5,2] [13] [] t201309 = true := by
  decide +kernel
def t185943 : CertTree := (.conflictDup 0 3 6 8)
theorem t185943_ok : checkTreeNode 12 85 13 [3,5,10,0,1,0,6,12,4,7,2] [] [] t185943 = true := by
  decide +kernel
def t185942 : CertTree := (.conflictDup 4 6 8 11)
theorem t185942_ok : checkTreeNode 12 85 13 [3,5,10,0,1,12,6,0,4,7,2] [] [] t185942 = true := by
  decide +kernel
def t185941 : CertTree := (.conflictDup 3 5 8 11)
theorem t185941_ok : checkTreeNode 12 85 13 [3,5,10,12,1,0,6,0,4,7,2] [] [] t185941 = true := by
  decide +kernel
def t185940 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185940_ok : checkTreeNode 12 85 13 [3,5,10,0,1,0,6,0,4,7,2] [12] [] t185940 = true := by
  decide +kernel
def t185939 : CertTree := (.conflictDup 0 3 8 10)
theorem t185939_ok : checkTreeNode 12 85 13 [3,8,6,0,1,9,0,4,12,5,2] [] [] t185939 = true := by
  decide +kernel
def t185938 : CertTree := (.branch false t201312 [(3,t201313),(8,t201314)])
theorem t185938_ok : checkTreeNode 12 85 13 [3,8,6,0,1,9,12,4,0,5,2] [] [] t185938 = true := by
  dsimp only [t185938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201312_ok,t201313_ok,t201314_ok]
  decide +kernel
def t185937 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185937_ok : checkTreeNode 12 85 13 [3,8,6,12,1,9,0,4,0,5,2] [] [] t185937 = true := by
  decide +kernel
def t185936 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185936_ok : checkTreeNode 12 85 13 [3,8,6,0,1,9,0,4,0,5,2] [12] [] t185936 = true := by
  decide +kernel
def t185935 : CertTree := (.conflictDup 0 3 8 10)
theorem t185935_ok : checkTreeNode 12 85 13 [3,6,8,0,1,10,0,4,12,5,2] [] [] t185935 = true := by
  decide +kernel
def t185934 : CertTree := (.branch false t201309 [(3,t201310),(8,t201311)])
theorem t185934_ok : checkTreeNode 12 85 13 [3,6,8,0,1,10,12,4,0,5,2] [] [] t185934 = true := by
  dsimp only [t185934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201309_ok,t201310_ok,t201311_ok]
  decide +kernel
def t185933 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185933_ok : checkTreeNode 12 85 13 [3,6,8,12,1,10,0,4,0,5,2] [] [] t185933 = true := by
  decide +kernel
def t185932 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185932_ok : checkTreeNode 12 85 13 [3,6,8,0,1,10,0,4,0,5,2] [12] [] t185932 = true := by
  decide +kernel
def t157083 : CertTree := (.branch false t185940 [(3,t185941),(5,t185942),(7,t185943)])
theorem t157083_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,6,0,4,7,2] [] [] t157083 = true := by
  dsimp only [t157083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185940_ok,t185941_ok,t185942_ok,t185943_ok]
  decide +kernel
def t157082 : CertTree := (.branch false t185936 [(3,t185937),(6,t185938),(8,t185939)])
theorem t157082_ok : checkTreeNode 12 85 12 [3,8,6,0,1,9,0,4,0,5,2] [] [] t157082 = true := by
  dsimp only [t157082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185936_ok,t185937_ok,t185938_ok,t185939_ok]
  decide +kernel
def t157081 : CertTree := (.conflictDup 1 3 8 10)
theorem t157081_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,8,4,11,5,2] [] [] t157081 = true := by
  decide +kernel
def t157080 : CertTree := (.conflictDup 4 6 6 8)
theorem t157080_ok : checkTreeNode 12 85 12 [3,6,10,0,1,11,8,4,0,5,2] [] [] t157080 = true := by
  decide +kernel
def t157079 : CertTree := (.conflictDup 3 5 6 8)
theorem t157079_ok : checkTreeNode 12 85 12 [3,6,10,11,1,0,8,4,0,5,2] [] [] t157079 = true := by
  decide +kernel
def t157078 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157078_ok : checkTreeNode 12 85 12 [3,6,10,0,1,0,8,4,0,5,2] [11] [] t157078 = true := by
  decide +kernel
def t157077 : CertTree := (.branch false t185932 [(3,t185933),(6,t185934),(8,t185935)])
theorem t157077_ok : checkTreeNode 12 85 12 [3,6,8,0,1,10,0,4,0,5,2] [] [] t157077 = true := by
  dsimp only [t157077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185932_ok,t185933_ok,t185934_ok,t185935_ok]
  decide +kernel
def t117146 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117146_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,6,10,4,7,2] [] [] t117146 = true := by
  decide +kernel
def t117145 : CertTree := (.conflictDup 4 6 8 10)
theorem t117145_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,6,0,4,7,2] [] [] t117145 = true := by
  decide +kernel
def t117144 : CertTree := (.conflictDup 3 5 8 10)
theorem t117144_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,6,0,4,7,2] [] [] t117144 = true := by
  decide +kernel
def t117143 : CertTree := (.advance 8 10 t157083)
theorem t117143_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,6,0,4,7,2] [] [] t117143 = true := by
  dsimp only [t117143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157083_ok]
  decide +kernel
def t117142 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117142_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,6,0,4,7,2] [10] [] t117142 = true := by
  decide +kernel
def t117141 : CertTree := (.conflictDup 0 3 8 11)
theorem t117141_ok : checkTreeNode 12 85 11 [3,8,6,0,1,0,9,4,10,5,2] [] [] t117141 = true := by
  decide +kernel
def t117140 : CertTree := (.conflictDup 0 2 4 6)
theorem t117140_ok : checkTreeNode 12 85 11 [3,8,6,0,1,10,9,4,0,5,2] [] [] t117140 = true := by
  decide +kernel
def t117139 : CertTree := (.conflictDup 0 2 3 5)
theorem t117139_ok : checkTreeNode 12 85 11 [3,8,6,10,1,0,9,4,0,5,2] [] [] t117139 = true := by
  decide +kernel
def t117138 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117138_ok : checkTreeNode 12 85 11 [3,8,6,0,1,0,9,4,0,5,2] [10] [] t117138 = true := by
  decide +kernel
def t117137 : CertTree := (.advance 0 2 t157082)
theorem t117137_ok : checkTreeNode 12 85 11 [3,8,6,0,1,9,0,4,0,5,2] [] [] t117137 = true := by
  dsimp only [t117137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157082_ok]
  decide +kernel
def t117136 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117136_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,8,4,10,5,2] [] [] t117136 = true := by
  decide +kernel
def t117135 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t117135_ok : checkTreeNode 12 85 11 [3,6,0,0,1,10,8,4,0,5,2] [] [] t117135 = true := by
  decide +kernel
def t117134 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117134_ok : checkTreeNode 12 85 11 [3,6,0,10,1,0,8,4,0,5,2] [] [] t117134 = true := by
  decide +kernel
def t117133 : CertTree := (.branch false t157078 [(3,t157079),(5,t157080),(8,t157081)])
theorem t117133_ok : checkTreeNode 12 85 11 [3,6,10,0,1,0,8,4,0,5,2] [] [] t117133 = true := by
  dsimp only [t117133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157078_ok,t157079_ok,t157080_ok,t157081_ok]
  decide +kernel
def t117132 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117132_ok : checkTreeNode 12 85 11 [3,6,0,0,1,0,8,4,0,5,2] [10] [] t117132 = true := by
  decide +kernel
def t117131 : CertTree := (.conflictDup 0 3 8 11)
theorem t117131_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,0,4,10,5,2] [] [] t117131 = true := by
  decide +kernel
def t117130 : CertTree := (.conflictDup 1 3 6 8)
theorem t117130_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,10,4,0,5,2] [] [] t117130 = true := by
  decide +kernel
def t117129 : CertTree := (.advance 4 6 t157077)
theorem t117129_ok : checkTreeNode 12 85 11 [3,6,8,0,1,10,0,4,0,5,2] [] [] t117129 = true := by
  dsimp only [t117129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157077_ok]
  decide +kernel
def t117128 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t117128_ok : checkTreeNode 12 85 11 [3,6,8,10,1,0,0,4,0,5,2] [] [] t117128 = true := by
  decide +kernel
def t117127 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117127_ok : checkTreeNode 12 85 11 [3,6,8,0,1,0,0,4,0,5,2] [10] [] t117127 = true := by
  decide +kernel
def t117126 : CertTree := (.conflictDup 0 3 7 9)
theorem t117126_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,0,4,10,7,2] [] [] t117126 = true := by
  decide +kernel
def t117125 : CertTree := (.conflictDup 0 3 6 8)
theorem t117125_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,10,4,0,7,2] [] [] t117125 = true := by
  decide +kernel
def t117124 : CertTree := (.conflictDup 1 3 4 6)
theorem t117124_ok : checkTreeNode 12 85 11 [3,5,6,0,1,10,0,4,0,7,2] [] [] t117124 = true := by
  decide +kernel
def t117123 : CertTree := (.conflictDup 1 3 3 5)
theorem t117123_ok : checkTreeNode 12 85 11 [3,5,6,10,1,0,0,4,0,7,2] [] [] t117123 = true := by
  decide +kernel
def t117122 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117122_ok : checkTreeNode 12 85 11 [3,5,6,0,1,0,0,4,0,7,2] [10] [] t117122 = true := by
  decide +kernel
def t78186 : CertTree := (.branch false t117142 [(2,t117143),(3,t117144),(5,t117145),(7,t117146)])
theorem t78186_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,6,0,4,7,2] [] [] t78186 = true := by
  dsimp only [t78186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117142_ok,t117143_ok,t117144_ok,t117145_ok,t117146_ok]
  decide +kernel
def t78185 : CertTree := (.conflictDup 1 3 8 10)
theorem t78185_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,0,4,9,5,2] [] [] t78185 = true := by
  decide +kernel
def t78184 : CertTree := (.branch false t117138 [(3,t117139),(5,t117140),(8,t117141)])
theorem t78184_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,9,4,0,5,2] [] [] t78184 = true := by
  dsimp only [t78184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117138_ok,t117139_ok,t117140_ok,t117141_ok]
  decide +kernel
def t78183 : CertTree := (.advance 4 6 t117137)
theorem t78183_ok : checkTreeNode 12 85 10 [3,8,6,0,1,9,0,4,0,5,2] [] [] t78183 = true := by
  dsimp only [t78183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117137_ok]
  decide +kernel
def t78182 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78182_ok : checkTreeNode 12 85 10 [3,8,6,9,1,0,0,4,0,5,2] [] [] t78182 = true := by
  decide +kernel
def t78181 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78181_ok : checkTreeNode 12 85 10 [3,8,6,0,1,0,0,4,0,5,2] [9] [] t78181 = true := by
  decide +kernel
def t78180 : CertTree := (.branch false t117132 [(2,t117133),(3,t117134),(5,t117135),(8,t117136)])
theorem t78180_ok : checkTreeNode 12 85 10 [3,6,0,0,1,0,8,4,0,5,2] [] [] t78180 = true := by
  dsimp only [t78180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117132_ok,t117133_ok,t117134_ok,t117135_ok,t117136_ok]
  decide +kernel
def t78179 : CertTree := (.branch false t117127 [(3,t117128),(5,t117129),(6,t117130),(8,t117131)])
theorem t78179_ok : checkTreeNode 12 85 10 [3,6,8,0,1,0,0,4,0,5,2] [] [] t78179 = true := by
  dsimp only [t78179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117127_ok,t117128_ok,t117129_ok,t117130_ok,t117131_ok]
  decide +kernel
def t78178 : CertTree := (.conflictDup 0 3 8 10)
theorem t78178_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,4,9,6,2] [] [] t78178 = true := by
  decide +kernel
def t78177 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e44831468c41852082902),(1,p 0x25291a318a)] [])
theorem t78177_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,9,4,0,6,2] [] [] t78177 = true := by
  decide +kernel
def t78176 : CertTree := (.conflictDup 0 2 4 6)
theorem t78176_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,0,4,0,6,2] [] [] t78176 = true := by
  decide +kernel
def t78175 : CertTree := (.conflictDup 0 2 3 5)
theorem t78175_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,0,4,0,6,2] [] [] t78175 = true := by
  decide +kernel
def t78174 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78174_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,4,0,6,2] [9] [] t78174 = true := by
  decide +kernel
def t78173 : CertTree := (.branch false t117122 [(3,t117123),(5,t117124),(6,t117125),(8,t117126)])
theorem t78173_ok : checkTreeNode 12 85 10 [3,5,6,0,1,0,0,4,0,7,2] [] [] t78173 = true := by
  dsimp only [t78173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117122_ok,t117123_ok,t117124_ok,t117125_ok,t117126_ok]
  decide +kernel
def t42472 : CertTree := (.advance 9 11 t78186)
theorem t42472_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,6,0,4,7,2] [] [] t42472 = true := by
  dsimp only [t42472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78186_ok]
  decide +kernel
def t42471 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42471_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,0,4,8,5,2] [] [] t42471 = true := by
  decide +kernel
def t42470 : CertTree := (.dual 11 [(1,p 0xb96940b49c992628f1883162882)] [])
theorem t42470_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,8,4,0,5,2] [] [] t42470 = true := by
  decide +kernel
def t42469 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42469_ok : checkTreeNode 12 85 9 [3,0,6,0,1,8,0,4,0,5,2] [] [] t42469 = true := by
  decide +kernel
def t42468 : CertTree := (.dual 10002 [(531,p 0xb9694174c8314398818c3162882),(439,p 0xb969413447314398818c3162882),(151,p 0x5ca4a079a318a18c40a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t42468_ok : checkTreeNode 12 85 9 [3,0,6,8,1,0,0,4,0,5,2] [] [] t42468 = true := by
  decide +kernel
def t42467 : CertTree := (.branch false t78181 [(3,t78182),(5,t78183),(6,t78184),(8,t78185)])
theorem t42467_ok : checkTreeNode 12 85 9 [3,8,6,0,1,0,0,4,0,5,2] [] [] t42467 = true := by
  dsimp only [t42467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78181_ok,t78182_ok,t78183_ok,t78184_ok,t78185_ok]
  decide +kernel
def t42466 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42466_ok : checkTreeNode 12 85 9 [3,0,6,0,1,0,0,4,0,5,2] [8] [] t42466 = true := by
  decide +kernel
def t42465 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42465_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,0,4,8,5,2] [] [] t42465 = true := by
  decide +kernel
def t42464 : CertTree := (.advance 0 2 t78180)
theorem t42464_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,8,4,0,5,2] [] [] t42464 = true := by
  dsimp only [t42464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78180_ok]
  decide +kernel
def t42463 : CertTree := (.conflictDup 0 2 4 6)
theorem t42463_ok : checkTreeNode 12 85 9 [3,6,0,0,1,8,0,4,0,5,2] [] [] t42463 = true := by
  decide +kernel
def t42462 : CertTree := (.conflictDup 0 2 3 5)
theorem t42462_ok : checkTreeNode 12 85 9 [3,6,0,8,1,0,0,4,0,5,2] [] [] t42462 = true := by
  decide +kernel
def t42461 : CertTree := (.advance 0 2 t78179)
theorem t42461_ok : checkTreeNode 12 85 9 [3,6,8,0,1,0,0,4,0,5,2] [] [] t42461 = true := by
  dsimp only [t42461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78179_ok]
  decide +kernel
def t42460 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42460_ok : checkTreeNode 12 85 9 [3,6,0,0,1,0,0,4,0,5,2] [8] [] t42460 = true := by
  decide +kernel
def t42459 : CertTree := (.branch false t78174 [(3,t78175),(5,t78176),(6,t78177),(8,t78178)])
theorem t42459_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,4,0,6,2] [] [] t42459 = true := by
  dsimp only [t42459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78174_ok,t78175_ok,t78176_ok,t78177_ok,t78178_ok]
  decide +kernel
def t42458 : CertTree := (.advance 9 11 t78173)
theorem t42458_ok : checkTreeNode 12 85 9 [3,5,6,0,1,0,0,4,0,7,2] [] [] t42458 = true := by
  dsimp only [t42458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78173_ok]
  decide +kernel
def t21291 : CertTree := (.conflictDup 6 8 8 11)
theorem t21291_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,5,7,4,6,2] [] [] t21291 = true := by
  decide +kernel
def t21290 : CertTree := (.conflictDup 4 6 9 11)
theorem t21290_ok : checkTreeNode 12 85 8 [3,0,0,0,1,7,5,0,4,6,2] [] [] t21290 = true := by
  decide +kernel
def t21289 : CertTree := (.conflictDup 3 5 9 11)
theorem t21289_ok : checkTreeNode 12 85 8 [3,0,0,7,1,0,5,0,4,6,2] [] [] t21289 = true := by
  decide +kernel
def t21288 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21288_ok : checkTreeNode 12 85 8 [3,0,7,0,1,0,5,0,4,6,2] [] [] t21288 = true := by
  decide +kernel
def t21287 : CertTree := (.conflictDup 0 2 8 10)
theorem t21287_ok : checkTreeNode 12 85 8 [3,7,0,0,1,0,5,0,4,6,2] [] [] t21287 = true := by
  decide +kernel
def t21286 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21286_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,5,0,4,6,2] [7] [] t21286 = true := by
  decide +kernel
def t21285 : CertTree := (.conflictDup 0 2 9 11)
theorem t21285_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,5,0,4,7,2] [] [] t21285 = true := by
  decide +kernel
def t21284 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c890628f2c518828c2),(834,p 0x5cb52478e628b1c318818c2)] [])
theorem t21284_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,5,7,4,0,2] [] [] t21284 = true := by
  decide +kernel
def t21283 : CertTree := (.dual 10003 [(388,p 0x172d492e5a0e2d061682933c718838c2),(33,p 0x172d492e5a0e25061282913c718838c2),(129,p 0xb96a491210710830b1c318818c2),(971,p 0x5cb524890838b1c318818c2),(129,p 0xb528890838b1c318818c2)] [])
theorem t21283_ok : checkTreeNode 12 85 8 [3,6,0,0,1,7,5,0,4,0,2] [] [] t21283 = true := by
  decide +kernel
def t21282 : CertTree := (.dual 10003 [(577,p 0x172d492e5a0e4c8314398834518828c2),(449,p 0x172d492e4a0e3c731439882c518828c2),(192,p 0x5cb5244a1034631418c6),(577,p 0x2e529221081a318a),(192,p 0x5294)] [])
theorem t21282_ok : checkTreeNode 12 85 8 [3,6,0,7,1,0,5,0,4,0,2] [] [] t21282 = true := by
  decide +kernel
def t21281 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21281_ok : checkTreeNode 12 85 8 [3,6,7,0,1,0,5,0,4,0,2] [] [] t21281 = true := by
  decide +kernel
def t21280 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21280_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,5,0,4,0,2] [7] [] t21280 = true := by
  decide +kernel
def t21279 : CertTree := (.conflictDup 0 2 9 11)
theorem t21279_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,0,4,7,2] [] [] t21279 = true := by
  decide +kernel
def t21278 : CertTree := (.conflictDup 1 3 7 9)
theorem t21278_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,7,4,0,2] [] [] t21278 = true := by
  decide +kernel
def t21277 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21277_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,7,0,4,0,2] [] [] t21277 = true := by
  decide +kernel
def t21276 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939478c41862082902),(2,p 0xb96a4933c73982908)] [])
theorem t21276_ok : checkTreeNode 12 85 8 [3,6,5,0,1,7,0,0,4,0,2] [] [] t21276 = true := by
  decide +kernel
def t21275 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t21275_ok : checkTreeNode 12 85 8 [3,6,5,7,1,0,0,0,4,0,2] [] [] t21275 = true := by
  decide +kernel
def t21274 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t21274_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,0,4,0,2] [7] [] t21274 = true := by
  decide +kernel
def t21273 : CertTree := (.advance 0 2 t42472)
theorem t21273_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,6,0,4,7,2] [] [] t21273 = true := by
  dsimp only [t21273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42472_ok]
  decide +kernel
def t21272 : CertTree := (.dual 42 [(3,p 0x172d4916a40b51c992628f34518828c2),(1,p 0x172d4916a40a51c890628d2c518828c2),(1,p 0x2d4a1a318a1c318818c2)] [])
theorem t21272_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,6,7,4,0,2] [] [] t21272 = true := by
  decide +kernel
def t21271 : CertTree := (.conflictDup 0 2 4 6)
theorem t21271_ok : checkTreeNode 12 85 8 [3,5,0,0,1,7,6,0,4,0,2] [] [] t21271 = true := by
  decide +kernel
def t21270 : CertTree := (.conflictDup 0 2 3 5)
theorem t21270_ok : checkTreeNode 12 85 8 [3,5,0,7,1,0,6,0,4,0,2] [] [] t21270 = true := by
  decide +kernel
def t21269 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21269_ok : checkTreeNode 12 85 8 [3,5,7,0,1,0,6,0,4,0,2] [] [] t21269 = true := by
  decide +kernel
def t21268 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21268_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,6,0,4,0,2] [7] [] t21268 = true := by
  decide +kernel
def t21267 : CertTree := (.conflictDup 1 3 8 10)
theorem t21267_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,0,4,7,2] [] [] t21267 = true := by
  decide +kernel
def t21266 : CertTree := (.conflictDup 1 3 7 9)
theorem t21266_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,7,4,0,2] [] [] t21266 = true := by
  decide +kernel
def t21265 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21265_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,7,0,4,0,2] [] [] t21265 = true := by
  decide +kernel
def t21264 : CertTree := (.conflictDup 0 2 4 6)
theorem t21264_ok : checkTreeNode 12 85 8 [3,5,6,0,1,7,0,0,4,0,2] [] [] t21264 = true := by
  decide +kernel
def t21263 : CertTree := (.conflictDup 0 2 3 5)
theorem t21263_ok : checkTreeNode 12 85 8 [3,5,6,7,1,0,0,0,4,0,2] [] [] t21263 = true := by
  decide +kernel
def t21262 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t21262_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,0,4,0,2] [7] [] t21262 = true := by
  decide +kernel
def t21261 : CertTree := (.branch false t42466 [(1,t42467),(3,t42468),(5,t42469),(6,t42470),(8,t42471)])
theorem t21261_ok : checkTreeNode 12 85 8 [3,0,6,0,1,0,0,4,0,5,2] [] [] t21261 = true := by
  dsimp only [t21261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42466_ok,t42467_ok,t42468_ok,t42469_ok,t42470_ok,t42471_ok]
  decide +kernel
def t21260 : CertTree := (.branch false t42460 [(2,t42461),(3,t42462),(5,t42463),(6,t42464),(8,t42465)])
theorem t21260_ok : checkTreeNode 12 85 8 [3,6,0,0,1,0,0,4,0,5,2] [] [] t21260 = true := by
  dsimp only [t21260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42460_ok,t42461_ok,t42462_ok,t42463_ok,t42464_ok,t42465_ok]
  decide +kernel
def t21259 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t21259_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,4,7,6,2] [] [] t21259 = true := by
  decide +kernel
def t21258 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21258_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,7,4,0,6,2] [] [] t21258 = true := by
  decide +kernel
def t21257 : CertTree := (.conflictDup 4 6 9 11)
theorem t21257_ok : checkTreeNode 12 85 8 [3,0,5,0,1,7,0,4,0,6,2] [] [] t21257 = true := by
  decide +kernel
def t21256 : CertTree := (.conflictDup 3 5 9 11)
theorem t21256_ok : checkTreeNode 12 85 8 [3,0,5,7,1,0,0,4,0,6,2] [] [] t21256 = true := by
  decide +kernel
def t21255 : CertTree := (.advance 9 11 t42459)
theorem t21255_ok : checkTreeNode 12 85 8 [3,7,5,0,1,0,0,4,0,6,2] [] [] t21255 = true := by
  dsimp only [t21255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42459_ok]
  decide +kernel
def t21254 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21254_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,4,0,6,2] [7] [] t21254 = true := by
  decide +kernel
def t21253 : CertTree := (.conflictDup 0 2 9 11)
theorem t21253_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,4,0,7,2] [] [] t21253 = true := by
  decide +kernel
def t21252 : CertTree := (.conflictDup 1 3 7 9)
theorem t21252_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,4,7,0,2] [] [] t21252 = true := by
  decide +kernel
def t21251 : CertTree := (.conflictDup 1 3 6 8)
theorem t21251_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,7,4,0,0,2] [] [] t21251 = true := by
  decide +kernel
def t21250 : CertTree := (.dual 20 [(1,p 0x175cb4a0b92730939468c41852082902),(1,p 0x175cb4a0990730839468c41852082902),(1,p 0x5c94a441ce),(1,p 0x2e4a52),(1,p 0x5a94)] [])
theorem t21250_ok : checkTreeNode 12 85 8 [3,6,5,0,1,7,0,4,0,0,2] [] [] t21250 = true := by
  decide +kernel
def t21249 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t21249_ok : checkTreeNode 12 85 8 [3,6,5,7,1,0,0,4,0,0,2] [] [] t21249 = true := by
  decide +kernel
def t21248 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t21248_ok : checkTreeNode 12 85 8 [3,6,5,0,1,0,0,4,0,0,2] [7] [] t21248 = true := by
  decide +kernel
def t21247 : CertTree := (.advance 0 2 t42458)
theorem t21247_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,4,0,7,2] [] [] t21247 = true := by
  dsimp only [t21247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42458_ok]
  decide +kernel
def t21246 : CertTree := (.conflictDup 1 3 7 9)
theorem t21246_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,4,7,0,2] [] [] t21246 = true := by
  decide +kernel
def t21245 : CertTree := (.conflictDup 1 3 6 8)
theorem t21245_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,7,4,0,0,2] [] [] t21245 = true := by
  decide +kernel
def t21244 : CertTree := (.conflictDup 0 2 4 6)
theorem t21244_ok : checkTreeNode 12 85 8 [3,5,6,0,1,7,0,4,0,0,2] [] [] t21244 = true := by
  decide +kernel
def t21243 : CertTree := (.conflictDup 0 2 3 5)
theorem t21243_ok : checkTreeNode 12 85 8 [3,5,6,7,1,0,0,4,0,0,2] [] [] t21243 = true := by
  decide +kernel
def t21242 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t21242_ok : checkTreeNode 12 85 8 [3,5,6,0,1,0,0,4,0,0,2] [7] [] t21242 = true := by
  decide +kernel
def t10180 : CertTree := (.branch false t21286 [(1,t21287),(2,t21288),(3,t21289),(5,t21290),(7,t21291)])
theorem t10180_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,5,0,4,6,2] [] [] t10180 = true := by
  dsimp only [t10180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21286_ok,t21287_ok,t21288_ok,t21289_ok,t21290_ok,t21291_ok]
  decide +kernel
def t10179 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t10179_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,5,6,4,0,2] [] [] t10179 = true := by
  decide +kernel
def t10178 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t10178_ok : checkTreeNode 12 85 7 [3,0,0,0,1,6,5,0,4,0,2] [] [] t10178 = true := by
  decide +kernel
def t10177 : CertTree := (.dual 10002 [(531,p 0x2e5a925cb41c99062873106962882),(439,p 0x2e5a925c941c88e62873106962882),(151,p 0xb96a48a42068c628631048a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t10177_ok : checkTreeNode 12 85 7 [3,0,0,6,1,0,5,0,4,0,2] [] [] t10177 = true := by
  decide +kernel
def t10176 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10176_ok : checkTreeNode 12 85 7 [3,0,6,0,1,0,5,0,4,0,2] [] [] t10176 = true := by
  decide +kernel
def t10175 : CertTree := (.branch false t21280 [(2,t21281),(3,t21282),(5,t21283),(7,t21284),(9,t21285)])
theorem t10175_ok : checkTreeNode 12 85 7 [3,6,0,0,1,0,5,0,4,0,2] [] [] t10175 = true := by
  dsimp only [t10175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21280_ok,t21281_ok,t21282_ok,t21283_ok,t21284_ok,t21285_ok]
  decide +kernel
def t10174 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t10174_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,5,0,4,0,2] [6] [] t10174 = true := by
  decide +kernel
def t10173 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t10173_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,0,4,6,2] [] [] t10173 = true := by
  decide +kernel
def t10172 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t10172_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,6,4,0,2] [] [] t10172 = true := by
  decide +kernel
def t10171 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t10171_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,6,0,4,0,2] [] [] t10171 = true := by
  decide +kernel
def t10170 : CertTree := (.dual 10004 [(40,p 0x2e5a925d72ce616728f1c831a3082),(39,p 0x2e5a925d724e612728f1c831a3082),(477,p 0x2e5a925d324e612728d1883162882),(476,p 0x2e5a925d11ce60e728d14830e1882),(873,p 0xb96a4933c739839ca14840e1882)] [])
theorem t10170_ok : checkTreeNode 12 85 7 [3,0,5,0,1,6,0,0,4,0,2] [] [] t10170 = true := by
  decide +kernel
def t10169 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t10169_ok : checkTreeNode 12 85 7 [3,0,5,6,1,0,0,0,4,0,2] [] [] t10169 = true := by
  decide +kernel
def t10168 : CertTree := (.branch false t21274 [(3,t21275),(5,t21276),(6,t21277),(7,t21278),(9,t21279)])
theorem t10168_ok : checkTreeNode 12 85 7 [3,6,5,0,1,0,0,0,4,0,2] [] [] t10168 = true := by
  dsimp only [t10168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21274_ok,t21275_ok,t21276_ok,t21277_ok,t21278_ok,t21279_ok]
  decide +kernel
def t10167 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t10167_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,0,4,0,2] [6] [] t10167 = true := by
  decide +kernel
def t10166 : CertTree := (.conflictDup 0 2 9 11)
theorem t10166_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,0,4,6,2] [] [] t10166 = true := by
  decide +kernel
def t10165 : CertTree := (.dual 10003 [(732,p 0x2e5a922d482e992628f34518828c2),(244,p 0x2e5a9229482268c628b1c318818c2),(487,p 0x172d491e68c628b1c318818c2),(244,p 0xb96a48f34631458e18c4)] [])
theorem t10165_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,6,4,0,2] [] [] t10165 = true := by
  decide +kernel
def t10164 : CertTree := (.branch false t21268 [(2,t21269),(3,t21270),(5,t21271),(7,t21272),(9,t21273)])
theorem t10164_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,6,0,4,0,2] [] [] t10164 = true := by
  dsimp only [t10164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21268_ok,t21269_ok,t21270_ok,t21271_ok,t21272_ok,t21273_ok]
  decide +kernel
def t10163 : CertTree := (.dual 10003 [(536,p 0x2e5a925d724e612728f34618830c2),(357,p 0x2e5a925d11ce60e728d1c318818c2),(178,p 0x2e5a924cf1ce60e728d1c318818c2),(358,p 0x2e5a924cf1ce60e728b1c318818c2),(178,p 0x172d492678e730b1c318818c2),(179,p 0x2e5a924c739c58e18c4)] [])
theorem t10163_ok : checkTreeNode 12 85 7 [3,5,0,0,1,6,0,0,4,0,2] [] [] t10163 = true := by
  decide +kernel
def t10162 : CertTree := (.dual 10000 [(179,p 0x2e5a925d74c8314418834618828c2),(892,p 0x2e5a925d344731439882c518828c2),(1608,p 0xb52889e318c)] [])
theorem t10162_ok : checkTreeNode 12 85 7 [3,5,0,6,1,0,0,0,4,0,2] [] [] t10162 = true := by
  decide +kernel
def t10161 : CertTree := (.branch false t21262 [(3,t21263),(5,t21264),(6,t21265),(7,t21266),(9,t21267)])
theorem t10161_ok : checkTreeNode 12 85 7 [3,5,6,0,1,0,0,0,4,0,2] [] [] t10161 = true := by
  dsimp only [t10161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21262_ok,t21263_ok,t21264_ok,t21265_ok,t21266_ok,t21267_ok]
  decide +kernel
def t10160 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10160_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,0,4,0,2] [6] [] t10160 = true := by
  decide +kernel
def t10159 : CertTree := (.dual 10001 [(1429,p 0x44f1cc51a58e1882),(1428,p 0x3cd18c51638e1082)] [])
theorem t10159_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,0,4,6,5,2] [] [] t10159 = true := by
  decide +kernel
def t10158 : CertTree := (.dual 10003 [(513,p 0x172d2816939324c5226962882),(256,p 0x172d2816939120c51e5962882),(257,p 0x172d2814939120c51a58e1882),(1282,p 0x38a1082),(256,p 0x1084)] [])
theorem t10158_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,6,4,0,5,2] [] [] t10158 = true := by
  decide +kernel
def t10157 : CertTree := (.conflictDup 4 6 9 11)
theorem t10157_ok : checkTreeNode 12 85 7 [3,0,0,0,1,6,0,4,0,5,2] [] [] t10157 = true := by
  decide +kernel
def t10156 : CertTree := (.conflictDup 3 5 9 11)
theorem t10156_ok : checkTreeNode 12 85 7 [3,0,0,6,1,0,0,4,0,5,2] [] [] t10156 = true := by
  decide +kernel
def t10155 : CertTree := (.advance 9 11 t21261)
theorem t10155_ok : checkTreeNode 12 85 7 [3,0,6,0,1,0,0,4,0,5,2] [] [] t10155 = true := by
  dsimp only [t10155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21261_ok]
  decide +kernel
def t10154 : CertTree := (.advance 9 11 t21260)
theorem t10154_ok : checkTreeNode 12 85 7 [3,6,0,0,1,0,0,4,0,5,2] [] [] t10154 = true := by
  dsimp only [t10154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21260_ok]
  decide +kernel
def t10153 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10153_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,0,4,0,5,2] [6] [] t10153 = true := by
  decide +kernel
def t10152 : CertTree := (.branch false t21254 [(1,t21255),(3,t21256),(5,t21257),(6,t21258),(8,t21259)])
theorem t10152_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,4,0,6,2] [] [] t10152 = true := by
  dsimp only [t10152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21254_ok,t21255_ok,t21256_ok,t21257_ok,t21258_ok,t21259_ok]
  decide +kernel
def t10151 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t10151_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,4,6,0,2] [] [] t10151 = true := by
  decide +kernel
def t10150 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t10150_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,6,4,0,0,2] [] [] t10150 = true := by
  decide +kernel
def t10149 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t10149_ok : checkTreeNode 12 85 7 [3,0,5,0,1,6,0,4,0,0,2] [] [] t10149 = true := by
  decide +kernel
def t10148 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t10148_ok : checkTreeNode 12 85 7 [3,0,5,6,1,0,0,4,0,0,2] [] [] t10148 = true := by
  decide +kernel
def t10147 : CertTree := (.branch false t21248 [(3,t21249),(5,t21250),(6,t21251),(8,t21252),(9,t21253)])
theorem t10147_ok : checkTreeNode 12 85 7 [3,6,5,0,1,0,0,4,0,0,2] [] [] t10147 = true := by
  dsimp only [t10147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21248_ok,t21249_ok,t21250_ok,t21251_ok,t21252_ok,t21253_ok]
  decide +kernel
def t10146 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t10146_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,4,0,0,2] [6] [] t10146 = true := by
  decide +kernel
def t10145 : CertTree := (.conflictDup 0 2 9 11)
theorem t10145_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,4,0,6,2] [] [] t10145 = true := by
  decide +kernel
def t10144 : CertTree := (.dual 10003 [(732,p 0x2e5a922d482e992628f34518828c2),(244,p 0x2e5a9229482268c628b1c318818c2),(487,p 0x172d491e68c628b1c318818c2),(244,p 0xb96a48f34631458e18c4)] [])
theorem t10144_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,4,6,0,2] [] [] t10144 = true := by
  decide +kernel
def t10143 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t10143_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,6,4,0,0,2] [] [] t10143 = true := by
  decide +kernel
def t10142 : CertTree := (.dual 10000 [(526,p 0x2eb96941724e612729134618830c2),(527,p 0x2eb96941120e610728d2c318818c2),(1052,p 0x5c94a418c6),(263,p 0x5a94)] [])
theorem t10142_ok : checkTreeNode 12 85 7 [3,5,0,0,1,6,0,4,0,0,2] [] [] t10142 = true := by
  decide +kernel
def t10141 : CertTree := (.dual 10000 [(179,p 0x2eb9694174c8314418834618828c2),(892,p 0x2eb96941344731439882c518828c2),(1608,p 0x1725291e318c)] [])
theorem t10141_ok : checkTreeNode 12 85 7 [3,5,0,6,1,0,0,4,0,0,2] [] [] t10141 = true := by
  decide +kernel
def t10140 : CertTree := (.branch false t21242 [(3,t21243),(5,t21244),(6,t21245),(8,t21246),(9,t21247)])
theorem t10140_ok : checkTreeNode 12 85 7 [3,5,6,0,1,0,0,4,0,0,2] [] [] t10140 = true := by
  dsimp only [t10140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21242_ok,t21243_ok,t21244_ok,t21245_ok,t21246_ok,t21247_ok]
  decide +kernel
def t10139 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10139_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,4,0,0,2] [6] [] t10139 = true := by
  decide +kernel
def t4094 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t4094_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,4,5,2] [] [] t4094 = true := by
  decide +kernel
def t4093 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t4093_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,5,4,0,2] [] [] t4093 = true := by
  decide +kernel
def t4092 : CertTree := (.branch false t10174 [(1,t10175),(2,t10176),(3,t10177),(5,t10178),(7,t10179),(9,t10180)])
theorem t4092_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,5,0,4,0,2] [] [] t4092 = true := by
  dsimp only [t4092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10174_ok,t10175_ok,t10176_ok,t10177_ok,t10178_ok,t10179_ok,t10180_ok]
  decide +kernel
def t4091 : CertTree := (.dual 10000 [(465,p 0x5cb524baa49cc24e51e69a3082),(233,p 0x5cb524ba639cc1ce51a58e1882),(232,p 0x5cb524ba639cc1ce51a38e1882),(233,p 0x5cb524a9e39cc1ce51a38e1882),(77,p 0x5cb52499e39cc1ce51a38e1882),(504,p 0x5cb52499e39cc1ce51638e1882),(78,p 0xb96a4931ce71638a1082),(38,p 0x2e5a924c739c38a1082)] [])
theorem t4091_ok : checkTreeNode 12 85 6 [3,0,0,0,1,5,0,0,4,0,2] [] [] t4091 = true := by
  decide +kernel
def t4090 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t4090_ok : checkTreeNode 12 85 6 [3,0,0,5,1,0,0,0,4,0,2] [] [] t4090 = true := by
  decide +kernel
def t4089 : CertTree := (.branch false t10167 [(1,t10168),(3,t10169),(5,t10170),(6,t10171),(7,t10172),(9,t10173)])
theorem t4089_ok : checkTreeNode 12 85 6 [3,0,5,0,1,0,0,0,4,0,2] [] [] t4089 = true := by
  dsimp only [t4089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10167_ok,t10168_ok,t10169_ok,t10170_ok,t10171_ok,t10172_ok,t10173_ok]
  decide +kernel
def t4088 : CertTree := (.branch false t10160 [(2,t10161),(3,t10162),(5,t10163),(6,t10164),(7,t10165),(9,t10166)])
theorem t4088_ok : checkTreeNode 12 85 6 [3,5,0,0,1,0,0,0,4,0,2] [] [] t4088 = true := by
  dsimp only [t4088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10160_ok,t10161_ok,t10162_ok,t10163_ok,t10164_ok,t10165_ok,t10166_ok]
  decide +kernel
def t4087 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4087_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,4,0,2] [5] [] t4087 = true := by
  decide +kernel
def t4086 : CertTree := (.branch false t10153 [(1,t10154),(2,t10155),(3,t10156),(5,t10157),(6,t10158),(8,t10159)])
theorem t4086_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,4,0,5,2] [] [] t4086 = true := by
  dsimp only [t4086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10153_ok,t10154_ok,t10155_ok,t10156_ok,t10157_ok,t10158_ok,t10159_ok]
  decide +kernel
def t4085 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t4085_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,4,5,0,2] [] [] t4085 = true := by
  decide +kernel
def t4084 : CertTree := (.dual 10000 [(60,p 0x5d72d281693972cc5228a23882),(718,p 0x5d72d2816939320c51e6962882),(240,p 0x5d72d2814939120c51658e1882),(599,p 0xb52838a1082)] [])
theorem t4084_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,5,4,0,0,2] [] [] t4084 = true := by
  decide +kernel
def t4083 : CertTree := (.dual 25 [(1,p 0x5d72d282641cc20e51a6962882),(3,p 0x5d72d282241cc20e51a58e1882)] [])
theorem t4083_ok : checkTreeNode 12 85 6 [3,0,0,0,1,5,0,4,0,0,2] [] [] t4083 = true := by
  decide +kernel
def t4082 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t4082_ok : checkTreeNode 12 85 6 [3,0,0,5,1,0,0,4,0,0,2] [] [] t4082 = true := by
  decide +kernel
def t4081 : CertTree := (.branch false t10146 [(1,t10147),(3,t10148),(5,t10149),(6,t10150),(8,t10151),(9,t10152)])
theorem t4081_ok : checkTreeNode 12 85 6 [3,0,5,0,1,0,0,4,0,0,2] [] [] t4081 = true := by
  dsimp only [t4081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10146_ok,t10147_ok,t10148_ok,t10149_ok,t10150_ok,t10151_ok,t10152_ok]
  decide +kernel
def t4080 : CertTree := (.branch false t10139 [(2,t10140),(3,t10141),(5,t10142),(6,t10143),(8,t10144),(9,t10145)])
theorem t4080_ok : checkTreeNode 12 85 6 [3,5,0,0,1,0,0,4,0,0,2] [] [] t4080 = true := by
  dsimp only [t4080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10139_ok,t10140_ok,t10141_ok,t10142_ok,t10143_ok,t10144_ok,t10145_ok]
  decide +kernel
def t4079 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t4079_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,4,0,0,2] [5] [] t4079 = true := by
  decide +kernel
def t1385 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e68a310b),(1,p 0x175d74d11cc51a5883109),(2,p 0x175d74511cc51a4883109),(3,p 0x175d144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t1385_ok : checkTreeNode 12 85 5 [0,3,0,0,1,0,0,0,0,0,2] [4] [] t1385 = true := by
  decide +kernel
def t1383 : CertTree := (.branch false t4087 [(1,t4088),(2,t4089),(3,t4090),(5,t4091),(6,t4092),(7,t4093),(9,t4094)])
theorem t1383_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,0,4,0,2] [] [] t1383 = true := by
  dsimp only [t1383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4087_ok,t4088_ok,t4089_ok,t4090_ok,t4091_ok,t4092_ok,t4093_ok,t4094_ok]
  decide +kernel
def t1382 : CertTree := (.branch false t4079 [(1,t4080),(2,t4081),(3,t4082),(5,t4083),(6,t4084),(8,t4085),(9,t4086)])
theorem t1382_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,4,0,0,2] [] [] t1382 = true := by
  dsimp only [t1382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4079_ok,t4080_ok,t4081_ok,t4082_ok,t4083_ok,t4084_ok,t4085_ok,t4086_ok]
  decide +kernel
end Pure12L85
