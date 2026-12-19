import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208007 : CertTree := (.conflictDup 5 7 7 9)
theorem t208007_ok : checkTreeNode 12 85 15 [3,8,5,0,1,9,12,7,14,4,2] [] [] t208007 = true := by
  decide +kernel
def t208006 : CertTree := (.conflictDup 2 4 6 8)
theorem t208006_ok : checkTreeNode 12 85 15 [3,8,5,14,1,9,12,7,0,4,2] [] [] t208006 = true := by
  decide +kernel
def t208005 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208005_ok : checkTreeNode 12 85 15 [3,8,5,0,1,9,12,7,0,4,2] [14] [] t208005 = true := by
  decide +kernel
def t201367 : CertTree := (.conflictDup 4 7 8 10)
theorem t201367_ok : checkTreeNode 12 85 14 [3,7,8,0,1,11,5,9,13,4,2] [] [] t201367 = true := by
  decide +kernel
def t201366 : CertTree := (.conflictDup 3 5 6 8)
theorem t201366_ok : checkTreeNode 12 85 14 [3,7,8,13,1,11,5,9,0,4,2] [] [] t201366 = true := by
  decide +kernel
def t201365 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201365_ok : checkTreeNode 12 85 14 [3,7,8,0,1,11,5,9,0,4,2] [13] [] t201365 = true := by
  decide +kernel
def t201364 : CertTree := (.conflictDup 4 7 8 11)
theorem t201364_ok : checkTreeNode 12 85 14 [3,9,5,0,1,10,8,7,13,4,2] [] [] t201364 = true := by
  decide +kernel
def t201363 : CertTree := (.conflictDup 2 4 5 7)
theorem t201363_ok : checkTreeNode 12 85 14 [3,9,5,13,1,10,8,7,0,4,2] [] [] t201363 = true := by
  decide +kernel
def t201362 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201362_ok : checkTreeNode 12 85 14 [3,9,5,0,1,10,8,7,0,4,2] [13] [] t201362 = true := by
  decide +kernel
def t201361 : CertTree := (.branch false t208005 [(3,t208006),(8,t208007)])
theorem t201361_ok : checkTreeNode 12 85 14 [3,8,5,0,1,9,12,7,0,4,2] [] [] t201361 = true := by
  dsimp only [t201361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208005_ok,t208006_ok,t208007_ok]
  decide +kernel
def t201360 : CertTree := (.conflictDup 4 7 8 11)
theorem t201360_ok : checkTreeNode 12 85 14 [3,9,5,0,1,7,11,10,13,4,2] [] [] t201360 = true := by
  decide +kernel
def t201359 : CertTree := (.conflictDup 3 6 6 8)
theorem t201359_ok : checkTreeNode 12 85 14 [3,9,5,13,1,7,11,10,0,4,2] [] [] t201359 = true := by
  decide +kernel
def t201358 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201358_ok : checkTreeNode 12 85 14 [3,9,5,0,1,7,11,10,0,4,2] [13] [] t201358 = true := by
  decide +kernel
def t186015 : CertTree := (.branch false t201365 [(3,t201366),(8,t201367)])
theorem t186015_ok : checkTreeNode 12 85 13 [3,7,8,0,1,11,5,9,0,4,2] [] [] t186015 = true := by
  dsimp only [t186015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201365_ok,t201366_ok,t201367_ok]
  decide +kernel
def t186014 : CertTree := (.branch false t201362 [(3,t201363),(8,t201364)])
theorem t186014_ok : checkTreeNode 12 85 13 [3,9,5,0,1,10,8,7,0,4,2] [] [] t186014 = true := by
  dsimp only [t186014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201362_ok,t201363_ok,t201364_ok]
  decide +kernel
def t186013 : CertTree := (.conflictDup 0 3 8 10)
theorem t186013_ok : checkTreeNode 12 85 13 [3,8,5,0,1,9,0,7,12,4,2] [] [] t186013 = true := by
  decide +kernel
def t186012 : CertTree := (.advance 1 3 t201361)
theorem t186012_ok : checkTreeNode 12 85 13 [3,8,5,0,1,9,12,7,0,4,2] [] [] t186012 = true := by
  dsimp only [t186012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201361_ok]
  decide +kernel
def t186011 : CertTree := (.conflictDup 1 3 3 5)
theorem t186011_ok : checkTreeNode 12 85 13 [3,8,5,12,1,9,0,7,0,4,2] [] [] t186011 = true := by
  decide +kernel
def t186010 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186010_ok : checkTreeNode 12 85 13 [3,8,5,0,1,9,0,7,0,4,2] [12] [] t186010 = true := by
  decide +kernel
def t186009 : CertTree := (.conflictDup 0 3 8 11)
theorem t186009_ok : checkTreeNode 12 85 13 [3,10,5,0,1,7,9,11,12,4,2] [] [] t186009 = true := by
  decide +kernel
def t186008 : CertTree := (.conflictDup 3 6 6 8)
theorem t186008_ok : checkTreeNode 12 85 13 [3,10,5,12,1,7,9,11,0,4,2] [] [] t186008 = true := by
  decide +kernel
def t186007 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t186007_ok : checkTreeNode 12 85 13 [3,10,5,0,1,7,9,11,0,4,2] [12] [] t186007 = true := by
  decide +kernel
def t186006 : CertTree := (.branch false t201358 [(3,t201359),(8,t201360)])
theorem t186006_ok : checkTreeNode 12 85 13 [3,9,5,0,1,7,11,10,0,4,2] [] [] t186006 = true := by
  dsimp only [t186006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201358_ok,t201359_ok,t201360_ok]
  decide +kernel
def t157168 : CertTree := (.conflictDup 0 3 7 9)
theorem t157168_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,5,11,8,4,2] [] [] t157168 = true := by
  decide +kernel
def t157167 : CertTree := (.conflictDup 4 6 8 10)
theorem t157167_ok : checkTreeNode 12 85 12 [3,7,9,0,1,11,5,0,8,4,2] [] [] t157167 = true := by
  decide +kernel
def t157166 : CertTree := (.conflictDup 3 5 8 10)
theorem t157166_ok : checkTreeNode 12 85 12 [3,7,9,11,1,0,5,0,8,4,2] [] [] t157166 = true := by
  decide +kernel
def t157165 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157165_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,5,0,8,4,2] [11] [] t157165 = true := by
  decide +kernel
def t157164 : CertTree := (.conflictDup 0 3 7 9)
theorem t157164_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,5,8,11,4,2] [] [] t157164 = true := by
  decide +kernel
def t157163 : CertTree := (.conflictDup 1 3 5 7)
theorem t157163_ok : checkTreeNode 12 85 12 [3,7,9,0,1,11,5,8,0,4,2] [] [] t157163 = true := by
  decide +kernel
def t157162 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t157162_ok : checkTreeNode 12 85 12 [3,7,9,11,1,0,5,8,0,4,2] [] [] t157162 = true := by
  decide +kernel
def t157161 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157161_ok : checkTreeNode 12 85 12 [3,7,9,0,1,0,5,8,0,4,2] [11] [] t157161 = true := by
  decide +kernel
def t157160 : CertTree := (.conflictDup 1 3 8 10)
theorem t157160_ok : checkTreeNode 12 85 12 [3,7,8,0,1,0,5,9,11,4,2] [] [] t157160 = true := by
  decide +kernel
def t157159 : CertTree := (.advance 4 6 t186015)
theorem t157159_ok : checkTreeNode 12 85 12 [3,7,8,0,1,11,5,9,0,4,2] [] [] t157159 = true := by
  dsimp only [t157159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186015_ok]
  decide +kernel
def t157158 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t157158_ok : checkTreeNode 12 85 12 [3,7,8,11,1,0,5,9,0,4,2] [] [] t157158 = true := by
  decide +kernel
def t157157 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157157_ok : checkTreeNode 12 85 12 [3,7,8,0,1,0,5,9,0,4,2] [11] [] t157157 = true := by
  decide +kernel
def t157156 : CertTree := (.advance 0 2 t186014)
theorem t157156_ok : checkTreeNode 12 85 12 [3,9,5,0,1,10,8,7,0,4,2] [] [] t157156 = true := by
  dsimp only [t157156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186014_ok]
  decide +kernel
def t157155 : CertTree := (.conflictDup 1 3 8 10)
theorem t157155_ok : checkTreeNode 12 85 12 [3,10,5,0,1,8,0,7,11,4,2] [] [] t157155 = true := by
  decide +kernel
def t157154 : CertTree := (.conflictDup 0 3 6 8)
theorem t157154_ok : checkTreeNode 12 85 12 [3,10,5,0,1,8,11,7,0,4,2] [] [] t157154 = true := by
  decide +kernel
def t157153 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t157153_ok : checkTreeNode 12 85 12 [3,10,5,11,1,8,0,7,0,4,2] [] [] t157153 = true := by
  decide +kernel
def t157152 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157152_ok : checkTreeNode 12 85 12 [3,10,5,0,1,8,0,7,0,4,2] [11] [] t157152 = true := by
  decide +kernel
def t157151 : CertTree := (.branch false t186010 [(3,t186011),(6,t186012),(8,t186013)])
theorem t157151_ok : checkTreeNode 12 85 12 [3,8,5,0,1,9,0,7,0,4,2] [] [] t157151 = true := by
  dsimp only [t157151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186010_ok,t186011_ok,t186012_ok,t186013_ok]
  decide +kernel
def t157150 : CertTree := (.conflictDup 1 3 8 10)
theorem t157150_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,0,9,11,4,2] [] [] t157150 = true := by
  decide +kernel
def t157149 : CertTree := (.conflictDup 0 3 5 7)
theorem t157149_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,11,9,0,4,2] [] [] t157149 = true := by
  decide +kernel
def t157148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t157148_ok : checkTreeNode 12 85 12 [3,10,5,11,1,7,0,9,0,4,2] [] [] t157148 = true := by
  decide +kernel
def t157147 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157147_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,0,9,0,4,2] [11] [] t157147 = true := by
  decide +kernel
def t157146 : CertTree := (.conflictDup 4 7 8 11)
theorem t157146_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,9,0,11,4,2] [] [] t157146 = true := by
  decide +kernel
def t157145 : CertTree := (.branch false t186007 [(3,t186008),(8,t186009)])
theorem t157145_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,9,11,0,4,2] [] [] t157145 = true := by
  dsimp only [t157145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186007_ok,t186008_ok,t186009_ok]
  decide +kernel
def t157144 : CertTree := (.conflictDup 2 4 5 7)
theorem t157144_ok : checkTreeNode 12 85 12 [3,10,5,11,1,7,9,0,0,4,2] [] [] t157144 = true := by
  decide +kernel
def t157143 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t157143_ok : checkTreeNode 12 85 12 [3,10,5,0,1,7,9,0,0,4,2] [11] [] t157143 = true := by
  decide +kernel
def t157142 : CertTree := (.conflictDup 0 3 8 11)
theorem t157142_ok : checkTreeNode 12 85 12 [3,9,5,0,1,7,0,10,11,4,2] [] [] t157142 = true := by
  decide +kernel
def t157141 : CertTree := (.advance 0 2 t186006)
theorem t157141_ok : checkTreeNode 12 85 12 [3,9,5,0,1,7,11,10,0,4,2] [] [] t157141 = true := by
  dsimp only [t157141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186006_ok]
  decide +kernel
def t157140 : CertTree := (.conflictDup 0 2 3 5)
theorem t157140_ok : checkTreeNode 12 85 12 [3,9,5,11,1,7,0,10,0,4,2] [] [] t157140 = true := by
  decide +kernel
def t157139 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157139_ok : checkTreeNode 12 85 12 [3,9,5,0,1,7,0,10,0,4,2] [11] [] t157139 = true := by
  decide +kernel
def t157138 : CertTree := (.conflictDup 6 8 8 11)
theorem t157138_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,9,8,11,4,2] [] [] t157138 = true := by
  decide +kernel
def t157137 : CertTree := (.conflictDup 1 3 4 6)
theorem t157137_ok : checkTreeNode 12 85 12 [3,7,5,0,1,11,9,8,0,4,2] [] [] t157137 = true := by
  decide +kernel
def t157136 : CertTree := (.conflictDup 2 5 6 8)
theorem t157136_ok : checkTreeNode 12 85 12 [3,7,5,11,1,0,9,8,0,4,2] [] [] t157136 = true := by
  decide +kernel
def t157135 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157135_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,9,8,0,4,2] [11] [] t157135 = true := by
  decide +kernel
def t157134 : CertTree := (.conflictDup 6 8 8 11)
theorem t157134_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,8,9,11,4,2] [] [] t157134 = true := by
  decide +kernel
def t157133 : CertTree := (.conflictDup 1 3 4 6)
theorem t157133_ok : checkTreeNode 12 85 12 [3,7,5,0,1,11,8,9,0,4,2] [] [] t157133 = true := by
  decide +kernel
def t157132 : CertTree := (.conflictDup 2 5 6 8)
theorem t157132_ok : checkTreeNode 12 85 12 [3,7,5,11,1,0,8,9,0,4,2] [] [] t157132 = true := by
  decide +kernel
def t157131 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157131_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,8,9,0,4,2] [11] [] t157131 = true := by
  decide +kernel
def t117235 : CertTree := (.conflictDup 1 3 7 9)
theorem t117235_ok : checkTreeNode 12 85 11 [3,9,8,0,1,0,5,10,7,4,2] [] [] t117235 = true := by
  decide +kernel
def t117234 : CertTree := (.conflictDup 4 6 8 10)
theorem t117234_ok : checkTreeNode 12 85 11 [3,9,8,0,1,10,5,0,7,4,2] [] [] t117234 = true := by
  decide +kernel
def t117233 : CertTree := (.conflictDup 3 5 8 10)
theorem t117233_ok : checkTreeNode 12 85 11 [3,9,8,10,1,0,5,0,7,4,2] [] [] t117233 = true := by
  decide +kernel
def t117232 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117232_ok : checkTreeNode 12 85 11 [3,9,8,0,1,0,5,0,7,4,2] [10] [] t117232 = true := by
  decide +kernel
def t117231 : CertTree := (.conflictDup 1 3 7 9)
theorem t117231_ok : checkTreeNode 12 85 11 [3,8,9,0,1,0,5,7,10,4,2] [] [] t117231 = true := by
  decide +kernel
def t117230 : CertTree := (.conflictDup 0 2 4 6)
theorem t117230_ok : checkTreeNode 12 85 11 [3,8,9,0,1,10,5,7,0,4,2] [] [] t117230 = true := by
  decide +kernel
def t117229 : CertTree := (.conflictDup 0 2 3 5)
theorem t117229_ok : checkTreeNode 12 85 11 [3,8,9,10,1,0,5,7,0,4,2] [] [] t117229 = true := by
  decide +kernel
def t117228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117228_ok : checkTreeNode 12 85 11 [3,8,9,0,1,0,5,7,0,4,2] [10] [] t117228 = true := by
  decide +kernel
def t117227 : CertTree := (.conflictDup 1 3 8 11)
theorem t117227_ok : checkTreeNode 12 85 11 [3,9,7,0,1,0,5,8,10,4,2] [] [] t117227 = true := by
  decide +kernel
def t117226 : CertTree := (.conflictDup 1 3 4 7)
theorem t117226_ok : checkTreeNode 12 85 11 [3,9,7,0,1,10,5,8,0,4,2] [] [] t117226 = true := by
  decide +kernel
def t117225 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t117225_ok : checkTreeNode 12 85 11 [3,9,7,10,1,0,5,8,0,4,2] [] [] t117225 = true := by
  decide +kernel
def t117224 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117224_ok : checkTreeNode 12 85 11 [3,9,7,0,1,0,5,8,0,4,2] [10] [] t117224 = true := by
  decide +kernel
def t117223 : CertTree := (.conflictDup 6 8 8 10)
theorem t117223_ok : checkTreeNode 12 85 11 [3,8,7,0,1,0,5,9,10,4,2] [] [] t117223 = true := by
  decide +kernel
def t117222 : CertTree := (.conflictDup 1 3 5 7)
theorem t117222_ok : checkTreeNode 12 85 11 [3,8,7,0,1,10,5,9,0,4,2] [] [] t117222 = true := by
  decide +kernel
def t117221 : CertTree := (.conflictDup 0 2 3 5)
theorem t117221_ok : checkTreeNode 12 85 11 [3,8,7,10,1,0,5,9,0,4,2] [] [] t117221 = true := by
  decide +kernel
def t117220 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117220_ok : checkTreeNode 12 85 11 [3,8,7,0,1,0,5,9,0,4,2] [10] [] t117220 = true := by
  decide +kernel
def t117219 : CertTree := (.branch false t157165 [(3,t157166),(5,t157167),(7,t157168)])
theorem t117219_ok : checkTreeNode 12 85 11 [3,7,9,0,1,0,5,0,8,4,2] [] [] t117219 = true := by
  dsimp only [t117219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157165_ok,t157166_ok,t157167_ok,t157168_ok]
  decide +kernel
def t117218 : CertTree := (.branch false t157161 [(3,t157162),(5,t157163),(8,t157164)])
theorem t117218_ok : checkTreeNode 12 85 11 [3,7,9,0,1,0,5,8,0,4,2] [] [] t117218 = true := by
  dsimp only [t117218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157161_ok,t157162_ok,t157163_ok,t157164_ok]
  decide +kernel
def t117217 : CertTree := (.branch false t157157 [(3,t157158),(5,t157159),(8,t157160)])
theorem t117217_ok : checkTreeNode 12 85 11 [3,7,8,0,1,0,5,9,0,4,2] [] [] t117217 = true := by
  dsimp only [t117217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157157_ok,t157158_ok,t157159_ok,t157160_ok]
  decide +kernel
def t117216 : CertTree := (.conflictDup 1 3 8 10)
theorem t117216_ok : checkTreeNode 12 85 11 [3,9,5,0,1,0,8,7,10,4,2] [] [] t117216 = true := by
  decide +kernel
def t117215 : CertTree := (.advance 4 6 t157156)
theorem t117215_ok : checkTreeNode 12 85 11 [3,9,5,0,1,10,8,7,0,4,2] [] [] t117215 = true := by
  dsimp only [t117215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157156_ok]
  decide +kernel
def t117214 : CertTree := (.conflictDup 2 4 6 8)
theorem t117214_ok : checkTreeNode 12 85 11 [3,9,5,10,1,0,8,7,0,4,2] [] [] t117214 = true := by
  decide +kernel
def t117213 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117213_ok : checkTreeNode 12 85 11 [3,9,5,0,1,0,8,7,0,4,2] [10] [] t117213 = true := by
  decide +kernel
def t117212 : CertTree := (.dual 9995 [(333,p 0x172ce61672911c831a3082),(1000,p 0x111ce60e728d14830e1882)] [])
theorem t117212_ok : checkTreeNode 12 85 11 [3,0,5,0,1,8,0,7,10,4,2] [] [] t117212 = true := by
  decide +kernel
def t117211 : CertTree := (.dual 25 [(1,p 0x5cb4a05a4e2d261692911c831a2882),(1,p 0x2e5a502d2712930f1883162882)] [])
theorem t117211_ok : checkTreeNode 12 85 11 [3,0,5,0,1,8,10,7,0,4,2] [] [] t117211 = true := by
  decide +kernel
def t117210 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t117210_ok : checkTreeNode 12 85 11 [3,0,5,10,1,8,0,7,0,4,2] [] [] t117210 = true := by
  decide +kernel
def t117209 : CertTree := (.branch false t157152 [(3,t157153),(6,t157154),(8,t157155)])
theorem t117209_ok : checkTreeNode 12 85 11 [3,10,5,0,1,8,0,7,0,4,2] [] [] t117209 = true := by
  dsimp only [t117209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157152_ok,t157153_ok,t157154_ok,t157155_ok]
  decide +kernel
def t117208 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117208_ok : checkTreeNode 12 85 11 [3,0,5,0,1,8,0,7,0,4,2] [10] [] t117208 = true := by
  decide +kernel
def t117207 : CertTree := (.advance 0 2 t157151)
theorem t117207_ok : checkTreeNode 12 85 11 [3,8,5,0,1,9,0,7,0,4,2] [] [] t117207 = true := by
  dsimp only [t117207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157151_ok]
  decide +kernel
def t117206 : CertTree := (.conflictDup 1 3 8 10)
theorem t117206_ok : checkTreeNode 12 85 11 [3,9,5,0,1,0,7,8,10,4,2] [] [] t117206 = true := by
  decide +kernel
def t117205 : CertTree := (.conflictDup 0 3 5 7)
theorem t117205_ok : checkTreeNode 12 85 11 [3,9,5,0,1,10,7,8,0,4,2] [] [] t117205 = true := by
  decide +kernel
def t117204 : CertTree := (.conflictDup 2 4 6 8)
theorem t117204_ok : checkTreeNode 12 85 11 [3,9,5,10,1,0,7,8,0,4,2] [] [] t117204 = true := by
  decide +kernel
def t117203 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117203_ok : checkTreeNode 12 85 11 [3,9,5,0,1,0,7,8,0,4,2] [10] [] t117203 = true := by
  decide +kernel
def t117202 : CertTree := (.dual 9995 [(333,p 0x172ce61672911c831a3082),(1000,p 0x111ce60e728d14830e1882)] [])
theorem t117202_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,0,9,10,4,2] [] [] t117202 = true := by
  decide +kernel
def t117201 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t117201_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,10,9,0,4,2] [] [] t117201 = true := by
  decide +kernel
def t117200 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t117200_ok : checkTreeNode 12 85 11 [3,0,5,10,1,7,0,9,0,4,2] [] [] t117200 = true := by
  decide +kernel
def t117199 : CertTree := (.branch false t157147 [(3,t157148),(6,t157149),(8,t157150)])
theorem t117199_ok : checkTreeNode 12 85 11 [3,10,5,0,1,7,0,9,0,4,2] [] [] t117199 = true := by
  dsimp only [t117199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157147_ok,t157148_ok,t157149_ok,t157150_ok]
  decide +kernel
def t117198 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117198_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,0,9,0,4,2] [10] [] t117198 = true := by
  decide +kernel
def t117197 : CertTree := (.conflictDup 5 7 8 11)
theorem t117197_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,9,0,10,4,2] [] [] t117197 = true := by
  decide +kernel
def t117196 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t117196_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,9,10,0,4,2] [] [] t117196 = true := by
  decide +kernel
def t117195 : CertTree := (.conflictDup 2 5 5 7)
theorem t117195_ok : checkTreeNode 12 85 11 [3,0,5,10,1,7,9,0,0,4,2] [] [] t117195 = true := by
  decide +kernel
def t117194 : CertTree := (.branch false t157143 [(3,t157144),(7,t157145),(8,t157146)])
theorem t117194_ok : checkTreeNode 12 85 11 [3,10,5,0,1,7,9,0,0,4,2] [] [] t117194 = true := by
  dsimp only [t117194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157143_ok,t157144_ok,t157145_ok,t157146_ok]
  decide +kernel
def t117193 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t117193_ok : checkTreeNode 12 85 11 [3,0,5,0,1,7,9,0,0,4,2] [10] [] t117193 = true := by
  decide +kernel
def t117192 : CertTree := (.conflictDup 1 3 8 10)
theorem t117192_ok : checkTreeNode 12 85 11 [3,9,5,0,1,7,0,0,10,4,2] [] [] t117192 = true := by
  decide +kernel
def t117191 : CertTree := (.branch false t157139 [(3,t157140),(6,t157141),(8,t157142)])
theorem t117191_ok : checkTreeNode 12 85 11 [3,9,5,0,1,7,0,10,0,4,2] [] [] t117191 = true := by
  dsimp only [t117191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157139_ok,t157140_ok,t157141_ok,t157142_ok]
  decide +kernel
def t117190 : CertTree := (.conflictDup 0 3 5 7)
theorem t117190_ok : checkTreeNode 12 85 11 [3,9,5,0,1,7,10,0,0,4,2] [] [] t117190 = true := by
  decide +kernel
def t117189 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t117189_ok : checkTreeNode 12 85 11 [3,9,5,10,1,7,0,0,0,4,2] [] [] t117189 = true := by
  decide +kernel
def t117188 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117188_ok : checkTreeNode 12 85 11 [3,9,5,0,1,7,0,0,0,4,2] [10] [] t117188 = true := by
  decide +kernel
def t117187 : CertTree := (.branch false t157135 [(3,t157136),(5,t157137),(8,t157138)])
theorem t117187_ok : checkTreeNode 12 85 11 [3,7,5,0,1,0,9,8,0,4,2] [] [] t117187 = true := by
  dsimp only [t117187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157135_ok,t157136_ok,t157137_ok,t157138_ok]
  decide +kernel
def t117186 : CertTree := (.branch false t157131 [(3,t157132),(5,t157133),(8,t157134)])
theorem t117186_ok : checkTreeNode 12 85 11 [3,7,5,0,1,0,8,9,0,4,2] [] [] t117186 = true := by
  dsimp only [t117186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157131_ok,t157132_ok,t157133_ok,t157134_ok]
  decide +kernel
def t78281 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78281_ok : checkTreeNode 12 85 10 [3,0,8,0,1,0,5,9,7,4,2] [] [] t78281 = true := by
  decide +kernel
def t78280 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c83162882),(1251,p 0x990838b14830e1882),(625,p 0x990838910830e1882)] [])
theorem t78280_ok : checkTreeNode 12 85 10 [3,0,8,0,1,9,5,0,7,4,2] [] [] t78280 = true := by
  decide +kernel
def t78279 : CertTree := (.dual 10000 [(117,p 0x2e5a0e4c831439881cc3162882),(430,p 0x2e5a0e4c8314398818c3162882),(117,p 0x2e5a0e448314398818c3162882),(78,p 0xb9683911cc5122082),(860,p 0x890838f18c50e1882),(195,p 0x22420e1cc60e1882)] [])
theorem t78279_ok : checkTreeNode 12 85 10 [3,0,8,9,1,0,5,0,7,4,2] [] [] t78279 = true := by
  decide +kernel
def t78278 : CertTree := (.branch false t117232 [(3,t117233),(5,t117234),(7,t117235)])
theorem t78278_ok : checkTreeNode 12 85 10 [3,9,8,0,1,0,5,0,7,4,2] [] [] t78278 = true := by
  dsimp only [t78278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117232_ok,t117233_ok,t117234_ok,t117235_ok]
  decide +kernel
def t78277 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t78277_ok : checkTreeNode 12 85 10 [3,0,8,0,1,0,5,0,7,4,2] [9] [] t78277 = true := by
  decide +kernel
def t78276 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78276_ok : checkTreeNode 12 85 10 [3,8,0,0,1,0,5,7,9,4,2] [] [] t78276 = true := by
  decide +kernel
def t78275 : CertTree := (.dual 2500 [(118,p 0x5cb4a05a4e2d261692913c618830c2),(47,p 0x172d2812938f34618830c2),(59,p 0x25291618c6),(342,p 0x94a418c6)] [])
theorem t78275_ok : checkTreeNode 12 85 10 [3,8,0,0,1,9,5,7,0,4,2] [] [] t78275 = true := by
  decide +kernel
def t78274 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t78274_ok : checkTreeNode 12 85 10 [3,8,0,9,1,0,5,7,0,4,2] [] [] t78274 = true := by
  decide +kernel
def t78273 : CertTree := (.branch false t117228 [(3,t117229),(5,t117230),(8,t117231)])
theorem t78273_ok : checkTreeNode 12 85 10 [3,8,9,0,1,0,5,7,0,4,2] [] [] t78273 = true := by
  dsimp only [t78273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117228_ok,t117229_ok,t117230_ok,t117231_ok]
  decide +kernel
def t78272 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78272_ok : checkTreeNode 12 85 10 [3,8,0,0,1,0,5,7,0,4,2] [9] [] t78272 = true := by
  decide +kernel
def t78271 : CertTree := (.conflictDup 6 8 8 11)
theorem t78271_ok : checkTreeNode 12 85 10 [3,0,7,0,1,0,5,9,8,4,2] [] [] t78271 = true := by
  decide +kernel
def t78270 : CertTree := (.conflictDup 5 7 8 11)
theorem t78270_ok : checkTreeNode 12 85 10 [3,0,7,0,1,9,5,0,8,4,2] [] [] t78270 = true := by
  decide +kernel
def t78269 : CertTree := (.dual 10000 [(106,p 0x2e5a0e5cb314418820c31e3882),(639,p 0x172d0722418a1cc4162882),(851,p 0x890838f18c50e1882),(106,p 0xa1082)] [])
theorem t78269_ok : checkTreeNode 12 85 10 [3,0,7,9,1,0,5,0,8,4,2] [] [] t78269 = true := by
  decide +kernel
def t78268 : CertTree := (.conflictDup 0 2 8 10)
theorem t78268_ok : checkTreeNode 12 85 10 [3,9,7,0,1,0,5,0,8,4,2] [] [] t78268 = true := by
  decide +kernel
def t78267 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t78267_ok : checkTreeNode 12 85 10 [3,0,7,0,1,0,5,0,8,4,2] [9] [] t78267 = true := by
  decide +kernel
def t78266 : CertTree := (.conflictDup 6 8 8 10)
theorem t78266_ok : checkTreeNode 12 85 10 [3,0,7,0,1,0,5,8,9,4,2] [] [] t78266 = true := by
  decide +kernel
def t78265 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(3333,p 0x1084)] [])
theorem t78265_ok : checkTreeNode 12 85 10 [3,0,7,0,1,9,5,8,0,4,2] [] [] t78265 = true := by
  decide +kernel
def t78264 : CertTree := (.dual 10000 [(106,p 0x5cb4a05a4e5cb314418820c31e3882),(639,p 0x2e5a502d2722418a1cc4162882),(851,p 0x16948f18c50e1882),(106,p 0x25290a1082)] [])
theorem t78264_ok : checkTreeNode 12 85 10 [3,0,7,9,1,0,5,8,0,4,2] [] [] t78264 = true := by
  decide +kernel
def t78263 : CertTree := (.branch false t117224 [(3,t117225),(5,t117226),(8,t117227)])
theorem t78263_ok : checkTreeNode 12 85 10 [3,9,7,0,1,0,5,8,0,4,2] [] [] t78263 = true := by
  dsimp only [t78263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117224_ok,t117225_ok,t117226_ok,t117227_ok]
  decide +kernel
def t78262 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78262_ok : checkTreeNode 12 85 10 [3,0,7,0,1,0,5,8,0,4,2] [9] [] t78262 = true := by
  decide +kernel
def t78261 : CertTree := (.conflictDup 1 3 8 11)
theorem t78261_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,5,0,9,4,2] [] [] t78261 = true := by
  decide +kernel
def t78260 : CertTree := (.branch false t117220 [(3,t117221),(5,t117222),(8,t117223)])
theorem t78260_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,5,9,0,4,2] [] [] t78260 = true := by
  dsimp only [t78260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117220_ok,t117221_ok,t117222_ok,t117223_ok]
  decide +kernel
def t78259 : CertTree := (.conflictDup 1 3 4 7)
theorem t78259_ok : checkTreeNode 12 85 10 [3,8,7,0,1,9,5,0,0,4,2] [] [] t78259 = true := by
  decide +kernel
def t78258 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78258_ok : checkTreeNode 12 85 10 [3,8,7,9,1,0,5,0,0,4,2] [] [] t78258 = true := by
  decide +kernel
def t78257 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78257_ok : checkTreeNode 12 85 10 [3,8,7,0,1,0,5,0,0,4,2] [9] [] t78257 = true := by
  decide +kernel
def t78256 : CertTree := (.conflictDup 6 8 8 11)
theorem t78256_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,5,9,8,4,2] [] [] t78256 = true := by
  decide +kernel
def t78255 : CertTree := (.conflictDup 5 7 8 11)
theorem t78255_ok : checkTreeNode 12 85 10 [3,7,0,0,1,9,5,0,8,4,2] [] [] t78255 = true := by
  decide +kernel
def t78254 : CertTree := (.conflictDup 0 2 3 5)
theorem t78254_ok : checkTreeNode 12 85 10 [3,7,0,9,1,0,5,0,8,4,2] [] [] t78254 = true := by
  decide +kernel
def t78253 : CertTree := (.advance 0 2 t117219)
theorem t78253_ok : checkTreeNode 12 85 10 [3,7,9,0,1,0,5,0,8,4,2] [] [] t78253 = true := by
  dsimp only [t78253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117219_ok]
  decide +kernel
def t78252 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78252_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,5,0,8,4,2] [9] [] t78252 = true := by
  decide +kernel
def t78251 : CertTree := (.conflictDup 6 8 8 10)
theorem t78251_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,5,8,9,4,2] [] [] t78251 = true := by
  decide +kernel
def t78250 : CertTree := (.conflictDup 0 2 4 6)
theorem t78250_ok : checkTreeNode 12 85 10 [3,7,0,0,1,9,5,8,0,4,2] [] [] t78250 = true := by
  decide +kernel
def t78249 : CertTree := (.conflictDup 0 2 3 5)
theorem t78249_ok : checkTreeNode 12 85 10 [3,7,0,9,1,0,5,8,0,4,2] [] [] t78249 = true := by
  decide +kernel
def t78248 : CertTree := (.advance 0 2 t117218)
theorem t78248_ok : checkTreeNode 12 85 10 [3,7,9,0,1,0,5,8,0,4,2] [] [] t78248 = true := by
  dsimp only [t78248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117218_ok]
  decide +kernel
def t78247 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78247_ok : checkTreeNode 12 85 10 [3,7,0,0,1,0,5,8,0,4,2] [9] [] t78247 = true := by
  decide +kernel
def t78246 : CertTree := (.conflictDup 1 3 8 11)
theorem t78246_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,5,0,9,4,2] [] [] t78246 = true := by
  decide +kernel
def t78245 : CertTree := (.advance 0 2 t117217)
theorem t78245_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,5,9,0,4,2] [] [] t78245 = true := by
  dsimp only [t78245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117217_ok]
  decide +kernel
def t78244 : CertTree := (.conflictDup 1 3 4 7)
theorem t78244_ok : checkTreeNode 12 85 10 [3,7,8,0,1,9,5,0,0,4,2] [] [] t78244 = true := by
  decide +kernel
def t78243 : CertTree := (.conflictDup 0 2 3 5)
theorem t78243_ok : checkTreeNode 12 85 10 [3,7,8,9,1,0,5,0,0,4,2] [] [] t78243 = true := by
  decide +kernel
def t78242 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78242_ok : checkTreeNode 12 85 10 [3,7,8,0,1,0,5,0,0,4,2] [9] [] t78242 = true := by
  decide +kernel
def t78241 : CertTree := (.conflictDup 6 8 8 11)
theorem t78241_ok : checkTreeNode 12 85 10 [3,0,5,0,1,0,8,7,9,4,2] [] [] t78241 = true := by
  decide +kernel
def t78240 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(3333,p 0x1084)] [])
theorem t78240_ok : checkTreeNode 12 85 10 [3,0,5,0,1,9,8,7,0,4,2] [] [] t78240 = true := by
  decide +kernel
def t78239 : CertTree := (.conflictDup 2 5 6 8)
theorem t78239_ok : checkTreeNode 12 85 10 [3,0,5,9,1,0,8,7,0,4,2] [] [] t78239 = true := by
  decide +kernel
def t78238 : CertTree := (.branch false t117213 [(3,t117214),(5,t117215),(8,t117216)])
theorem t78238_ok : checkTreeNode 12 85 10 [3,9,5,0,1,0,8,7,0,4,2] [] [] t78238 = true := by
  dsimp only [t78238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117213_ok,t117214_ok,t117215_ok,t117216_ok]
  decide +kernel
def t78237 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78237_ok : checkTreeNode 12 85 10 [3,0,5,0,1,0,8,7,0,4,2] [9] [] t78237 = true := by
  decide +kernel
def t78236 : CertTree := (.branch false t117208 [(1,t117209),(3,t117210),(6,t117211),(8,t117212)])
theorem t78236_ok : checkTreeNode 12 85 10 [3,0,5,0,1,8,0,7,0,4,2] [] [] t78236 = true := by
  dsimp only [t78236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117208_ok,t117209_ok,t117210_ok,t117211_ok,t117212_ok]
  decide +kernel
def t78235 : CertTree := (.conflictDup 1 3 8 10)
theorem t78235_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,0,7,9,4,2] [] [] t78235 = true := by
  decide +kernel
def t78234 : CertTree := (.conflictDup 0 3 6 8)
theorem t78234_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,9,7,0,4,2] [] [] t78234 = true := by
  decide +kernel
def t78233 : CertTree := (.advance 4 6 t117207)
theorem t78233_ok : checkTreeNode 12 85 10 [3,8,5,0,1,9,0,7,0,4,2] [] [] t78233 = true := by
  dsimp only [t78233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117207_ok]
  decide +kernel
def t78232 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78232_ok : checkTreeNode 12 85 10 [3,8,5,9,1,0,0,7,0,4,2] [] [] t78232 = true := by
  decide +kernel
def t78231 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78231_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,0,7,0,4,2] [9] [] t78231 = true := by
  decide +kernel
def t78230 : CertTree := (.conflictDup 6 8 8 11)
theorem t78230_ok : checkTreeNode 12 85 10 [3,0,5,0,1,0,7,8,9,4,2] [] [] t78230 = true := by
  decide +kernel
def t78229 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(3333,p 0x1084)] [])
theorem t78229_ok : checkTreeNode 12 85 10 [3,0,5,0,1,9,7,8,0,4,2] [] [] t78229 = true := by
  decide +kernel
def t78228 : CertTree := (.conflictDup 2 5 6 8)
theorem t78228_ok : checkTreeNode 12 85 10 [3,0,5,9,1,0,7,8,0,4,2] [] [] t78228 = true := by
  decide +kernel
def t78227 : CertTree := (.branch false t117203 [(3,t117204),(5,t117205),(8,t117206)])
theorem t78227_ok : checkTreeNode 12 85 10 [3,9,5,0,1,0,7,8,0,4,2] [] [] t78227 = true := by
  dsimp only [t78227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117203_ok,t117204_ok,t117205_ok,t117206_ok]
  decide +kernel
def t78226 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t78226_ok : checkTreeNode 12 85 10 [3,0,5,0,1,0,7,8,0,4,2] [9] [] t78226 = true := by
  decide +kernel
def t78225 : CertTree := (.conflictDup 1 3 8 10)
theorem t78225_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,0,9,4,2] [] [] t78225 = true := by
  decide +kernel
def t78224 : CertTree := (.conflictDup 0 3 6 8)
theorem t78224_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,9,0,4,2] [] [] t78224 = true := by
  decide +kernel
def t78223 : CertTree := (.conflictDup 0 3 5 7)
theorem t78223_ok : checkTreeNode 12 85 10 [3,8,5,0,1,9,7,0,0,4,2] [] [] t78223 = true := by
  decide +kernel
def t78222 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78222_ok : checkTreeNode 12 85 10 [3,8,5,9,1,0,7,0,0,4,2] [] [] t78222 = true := by
  decide +kernel
def t78221 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78221_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,0,0,4,2] [9] [] t78221 = true := by
  decide +kernel
def t78220 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(833,p 0x133c739839ca14840e1882)] [])
theorem t78220_ok : checkTreeNode 12 85 10 [3,0,5,0,1,7,0,0,9,4,2] [] [] t78220 = true := by
  decide +kernel
def t78219 : CertTree := (.branch false t117198 [(1,t117199),(3,t117200),(6,t117201),(8,t117202)])
theorem t78219_ok : checkTreeNode 12 85 10 [3,0,5,0,1,7,0,9,0,4,2] [] [] t78219 = true := by
  dsimp only [t78219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117198_ok,t117199_ok,t117200_ok,t117201_ok,t117202_ok]
  decide +kernel
def t78218 : CertTree := (.branch false t117193 [(1,t117194),(3,t117195),(7,t117196),(8,t117197)])
theorem t78218_ok : checkTreeNode 12 85 10 [3,0,5,0,1,7,9,0,0,4,2] [] [] t78218 = true := by
  dsimp only [t78218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117193_ok,t117194_ok,t117195_ok,t117196_ok,t117197_ok]
  decide +kernel
def t78217 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t78217_ok : checkTreeNode 12 85 10 [3,0,5,9,1,7,0,0,0,4,2] [] [] t78217 = true := by
  decide +kernel
def t78216 : CertTree := (.branch false t117188 [(3,t117189),(6,t117190),(7,t117191),(8,t117192)])
theorem t78216_ok : checkTreeNode 12 85 10 [3,9,5,0,1,7,0,0,0,4,2] [] [] t78216 = true := by
  dsimp only [t78216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117188_ok,t117189_ok,t117190_ok,t117191_ok,t117192_ok]
  decide +kernel
def t78215 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t78215_ok : checkTreeNode 12 85 10 [3,0,5,0,1,7,0,0,0,4,2] [9] [] t78215 = true := by
  decide +kernel
def t78214 : CertTree := (.conflictDup 0 3 8 11)
theorem t78214_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,8,9,4,2] [] [] t78214 = true := by
  decide +kernel
def t78213 : CertTree := (.advance 0 2 t117187)
theorem t78213_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,9,8,0,4,2] [] [] t78213 = true := by
  dsimp only [t78213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117187_ok]
  decide +kernel
def t78212 : CertTree := (.conflictDup 0 2 4 6)
theorem t78212_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,0,8,0,4,2] [] [] t78212 = true := by
  decide +kernel
def t78211 : CertTree := (.conflictDup 0 2 3 5)
theorem t78211_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,0,8,0,4,2] [] [] t78211 = true := by
  decide +kernel
def t78210 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78210_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,8,0,4,2] [9] [] t78210 = true := by
  decide +kernel
def t78209 : CertTree := (.conflictDup 0 3 8 11)
theorem t78209_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,0,9,4,2] [] [] t78209 = true := by
  decide +kernel
def t78208 : CertTree := (.advance 0 2 t117186)
theorem t78208_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,9,0,4,2] [] [] t78208 = true := by
  dsimp only [t78208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117186_ok]
  decide +kernel
def t78207 : CertTree := (.conflictDup 0 2 4 6)
theorem t78207_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,8,0,0,4,2] [] [] t78207 = true := by
  decide +kernel
def t78206 : CertTree := (.conflictDup 0 2 3 5)
theorem t78206_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,8,0,0,4,2] [] [] t78206 = true := by
  decide +kernel
def t78205 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78205_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,0,0,4,2] [9] [] t78205 = true := by
  decide +kernel
def t42518 : CertTree := (.conflictDup 6 8 8 11)
theorem t42518_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,5,8,7,4,2] [] [] t42518 = true := by
  decide +kernel
def t42517 : CertTree := (.conflictDup 5 7 8 11)
theorem t42517_ok : checkTreeNode 12 85 9 [3,0,0,0,1,8,5,0,7,4,2] [] [] t42517 = true := by
  decide +kernel
def t42516 : CertTree := (.dual 5001 [(484,p 0x5cb41c89062873106962882),(161,p 0x42103c731438a1082)] [])
theorem t42516_ok : checkTreeNode 12 85 9 [3,0,0,8,1,0,5,0,7,4,2] [] [] t42516 = true := by
  decide +kernel
def t42515 : CertTree := (.branch false t78277 [(1,t78278),(3,t78279),(5,t78280),(7,t78281)])
theorem t42515_ok : checkTreeNode 12 85 9 [3,0,8,0,1,0,5,0,7,4,2] [] [] t42515 = true := by
  dsimp only [t42515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78277_ok,t78278_ok,t78279_ok,t78280_ok,t78281_ok]
  decide +kernel
def t42514 : CertTree := (.conflictDup 0 2 8 10)
theorem t42514_ok : checkTreeNode 12 85 9 [3,8,0,0,1,0,5,0,7,4,2] [] [] t42514 = true := by
  decide +kernel
def t42513 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42513_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,5,0,7,4,2] [8] [] t42513 = true := by
  decide +kernel
def t42512 : CertTree := (.conflictDup 6 8 8 10)
theorem t42512_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,5,7,8,4,2] [] [] t42512 = true := by
  decide +kernel
def t42511 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t42511_ok : checkTreeNode 12 85 9 [3,0,0,0,1,8,5,7,0,4,2] [] [] t42511 = true := by
  decide +kernel
def t42510 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t42510_ok : checkTreeNode 12 85 9 [3,0,0,8,1,0,5,7,0,4,2] [] [] t42510 = true := by
  decide +kernel
def t42509 : CertTree := (.dual 11 [(1,p 0xb96940b49c992628f1883162882)] [])
theorem t42509_ok : checkTreeNode 12 85 9 [3,0,8,0,1,0,5,7,0,4,2] [] [] t42509 = true := by
  decide +kernel
def t42508 : CertTree := (.branch false t78272 [(2,t78273),(3,t78274),(5,t78275),(8,t78276)])
theorem t42508_ok : checkTreeNode 12 85 9 [3,8,0,0,1,0,5,7,0,4,2] [] [] t42508 = true := by
  dsimp only [t42508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78272_ok,t78273_ok,t78274_ok,t78275_ok,t78276_ok]
  decide +kernel
def t42507 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t42507_ok : checkTreeNode 12 85 9 [3,0,0,0,1,0,5,7,0,4,2] [8] [] t42507 = true := by
  decide +kernel
def t42506 : CertTree := (.branch false t78267 [(1,t78268),(3,t78269),(5,t78270),(7,t78271)])
theorem t42506_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,5,0,8,4,2] [] [] t42506 = true := by
  dsimp only [t42506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78267_ok,t78268_ok,t78269_ok,t78270_ok,t78271_ok]
  decide +kernel
def t42505 : CertTree := (.branch false t78262 [(1,t78263),(3,t78264),(5,t78265),(8,t78266)])
theorem t42505_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,5,8,0,4,2] [] [] t42505 = true := by
  dsimp only [t42505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78262_ok,t78263_ok,t78264_ok,t78265_ok,t78266_ok]
  decide +kernel
def t42504 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t42504_ok : checkTreeNode 12 85 9 [3,0,7,0,1,8,5,0,0,4,2] [] [] t42504 = true := by
  decide +kernel
def t42503 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t42503_ok : checkTreeNode 12 85 9 [3,0,7,8,1,0,5,0,0,4,2] [] [] t42503 = true := by
  decide +kernel
def t42502 : CertTree := (.branch false t78257 [(3,t78258),(5,t78259),(7,t78260),(8,t78261)])
theorem t42502_ok : checkTreeNode 12 85 9 [3,8,7,0,1,0,5,0,0,4,2] [] [] t42502 = true := by
  dsimp only [t42502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78257_ok,t78258_ok,t78259_ok,t78260_ok,t78261_ok]
  decide +kernel
def t42501 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42501_ok : checkTreeNode 12 85 9 [3,0,7,0,1,0,5,0,0,4,2] [8] [] t42501 = true := by
  decide +kernel
def t42500 : CertTree := (.branch false t78252 [(2,t78253),(3,t78254),(5,t78255),(7,t78256)])
theorem t42500_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,5,0,8,4,2] [] [] t42500 = true := by
  dsimp only [t42500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78252_ok,t78253_ok,t78254_ok,t78255_ok,t78256_ok]
  decide +kernel
def t42499 : CertTree := (.branch false t78247 [(2,t78248),(3,t78249),(5,t78250),(8,t78251)])
theorem t42499_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,5,8,0,4,2] [] [] t42499 = true := by
  dsimp only [t42499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78247_ok,t78248_ok,t78249_ok,t78250_ok,t78251_ok]
  decide +kernel
def t42498 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t42498_ok : checkTreeNode 12 85 9 [3,7,0,0,1,8,5,0,0,4,2] [] [] t42498 = true := by
  decide +kernel
def t42497 : CertTree := (.dual 10004 [(938,p 0xbae5a0e448314398834518828c2),(78,p 0xba2420e3c731431882c318818c2),(234,p 0x1744841c78e628631018c6),(625,p 0x4a52)] [])
theorem t42497_ok : checkTreeNode 12 85 9 [3,7,0,8,1,0,5,0,0,4,2] [] [] t42497 = true := by
  decide +kernel
def t42496 : CertTree := (.branch false t78242 [(3,t78243),(5,t78244),(7,t78245),(8,t78246)])
theorem t42496_ok : checkTreeNode 12 85 9 [3,7,8,0,1,0,5,0,0,4,2] [] [] t42496 = true := by
  dsimp only [t42496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78242_ok,t78243_ok,t78244_ok,t78245_ok,t78246_ok]
  decide +kernel
def t42495 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42495_ok : checkTreeNode 12 85 9 [3,7,0,0,1,0,5,0,0,4,2] [8] [] t42495 = true := by
  decide +kernel
def t42494 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42494_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,0,7,8,4,2] [] [] t42494 = true := by
  decide +kernel
def t42493 : CertTree := (.branch false t78237 [(1,t78238),(3,t78239),(5,t78240),(8,t78241)])
theorem t42493_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,8,7,0,4,2] [] [] t42493 = true := by
  dsimp only [t42493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78237_ok,t78238_ok,t78239_ok,t78240_ok,t78241_ok]
  decide +kernel
def t42492 : CertTree := (.advance 4 6 t78236)
theorem t42492_ok : checkTreeNode 12 85 9 [3,0,5,0,1,8,0,7,0,4,2] [] [] t42492 = true := by
  dsimp only [t42492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78236_ok]
  decide +kernel
def t42491 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t42491_ok : checkTreeNode 12 85 9 [3,0,5,8,1,0,0,7,0,4,2] [] [] t42491 = true := by
  decide +kernel
def t42490 : CertTree := (.branch false t78231 [(3,t78232),(5,t78233),(6,t78234),(8,t78235)])
theorem t42490_ok : checkTreeNode 12 85 9 [3,8,5,0,1,0,0,7,0,4,2] [] [] t42490 = true := by
  dsimp only [t42490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78231_ok,t78232_ok,t78233_ok,t78234_ok,t78235_ok]
  decide +kernel
def t42489 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42489_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,0,7,0,4,2] [8] [] t42489 = true := by
  decide +kernel
def t42488 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42488_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,0,8,4,2] [] [] t42488 = true := by
  decide +kernel
def t42487 : CertTree := (.branch false t78226 [(1,t78227),(3,t78228),(5,t78229),(8,t78230)])
theorem t42487_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,8,0,4,2] [] [] t42487 = true := by
  dsimp only [t42487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78226_ok,t78227_ok,t78228_ok,t78229_ok,t78230_ok]
  decide +kernel
def t42486 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t42486_ok : checkTreeNode 12 85 9 [3,0,5,0,1,8,7,0,0,4,2] [] [] t42486 = true := by
  decide +kernel
def t42485 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42485_ok : checkTreeNode 12 85 9 [3,0,5,8,1,0,7,0,0,4,2] [] [] t42485 = true := by
  decide +kernel
def t42484 : CertTree := (.branch false t78221 [(3,t78222),(5,t78223),(7,t78224),(8,t78225)])
theorem t42484_ok : checkTreeNode 12 85 9 [3,8,5,0,1,0,7,0,0,4,2] [] [] t42484 = true := by
  dsimp only [t42484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78221_ok,t78222_ok,t78223_ok,t78224_ok,t78225_ok]
  decide +kernel
def t42483 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42483_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,0,0,4,2] [8] [] t42483 = true := by
  decide +kernel
def t42482 : CertTree := (.branch false t78215 [(1,t78216),(3,t78217),(6,t78218),(7,t78219),(8,t78220)])
theorem t42482_ok : checkTreeNode 12 85 9 [3,0,5,0,1,7,0,0,0,4,2] [] [] t42482 = true := by
  dsimp only [t42482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78215_ok,t78216_ok,t78217_ok,t78218_ok,t78219_ok,t78220_ok]
  decide +kernel
def t42481 : CertTree := (.conflictDup 1 3 8 10)
theorem t42481_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,0,8,4,2] [] [] t42481 = true := by
  decide +kernel
def t42480 : CertTree := (.branch false t78210 [(3,t78211),(5,t78212),(6,t78213),(8,t78214)])
theorem t42480_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,8,0,4,2] [] [] t42480 = true := by
  dsimp only [t42480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78210_ok,t78211_ok,t78212_ok,t78213_ok,t78214_ok]
  decide +kernel
def t42479 : CertTree := (.branch false t78205 [(3,t78206),(5,t78207),(7,t78208),(8,t78209)])
theorem t42479_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,8,0,0,4,2] [] [] t42479 = true := by
  dsimp only [t42479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78205_ok,t78206_ok,t78207_ok,t78208_ok,t78209_ok]
  decide +kernel
def t42478 : CertTree := (.dual 9999 [(833,p 0xbae890730839468c41852082902),(417,p 0x2e89e39cc1ce5162906),(3750,p 0x9a239ce)] [])
theorem t42478_ok : checkTreeNode 12 85 9 [3,7,5,0,1,8,0,0,0,4,2] [] [] t42478 = true := by
  decide +kernel
def t42477 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42477_ok : checkTreeNode 12 85 9 [3,7,5,8,1,0,0,0,0,4,2] [] [] t42477 = true := by
  decide +kernel
def t42476 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42476_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,0,0,4,2] [8] [] t42476 = true := by
  decide +kernel
def t21312 : CertTree := (.branch false t42513 [(1,t42514),(2,t42515),(3,t42516),(5,t42517),(7,t42518)])
theorem t21312_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,5,0,7,4,2] [] [] t21312 = true := by
  dsimp only [t21312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42513_ok,t42514_ok,t42515_ok,t42516_ok,t42517_ok,t42518_ok]
  decide +kernel
def t21311 : CertTree := (.branch false t42507 [(1,t42508),(2,t42509),(3,t42510),(5,t42511),(8,t42512)])
theorem t21311_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,5,7,0,4,2] [] [] t21311 = true := by
  dsimp only [t21311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42507_ok,t42508_ok,t42509_ok,t42510_ok,t42511_ok,t42512_ok]
  decide +kernel
def t21310 : CertTree := (.dual 10006 [(385,p 0x175cb41c5a0c2d052289e3882),(77,p 0x175c941c420c21051e58e1882),(76,p 0x5d121071e38e1882),(1000,p 0x5d121071638e1882),(77,p 0x5d121071638e1082),(77,p 0x5d121071638a1082)] [])
theorem t21310_ok : checkTreeNode 12 85 8 [3,0,0,0,1,7,5,0,0,4,2] [] [] t21310 = true := by
  decide +kernel
def t21309 : CertTree := (.dual 10004 [(48,p 0x175cb41cb96628931079e3882),(914,p 0x175cb41c89062873106962882),(144,p 0xb4a478e628631038a1082),(577,p 0x94a41084)] [])
theorem t21309_ok : checkTreeNode 12 85 8 [3,0,0,7,1,0,5,0,0,4,2] [] [] t21309 = true := by
  decide +kernel
def t21308 : CertTree := (.branch false t42501 [(1,t42502),(3,t42503),(5,t42504),(7,t42505),(8,t42506)])
theorem t21308_ok : checkTreeNode 12 85 8 [3,0,7,0,1,0,5,0,0,4,2] [] [] t21308 = true := by
  dsimp only [t21308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42501_ok,t42502_ok,t42503_ok,t42504_ok,t42505_ok,t42506_ok]
  decide +kernel
def t21307 : CertTree := (.branch false t42495 [(2,t42496),(3,t42497),(5,t42498),(7,t42499),(8,t42500)])
theorem t21307_ok : checkTreeNode 12 85 8 [3,7,0,0,1,0,5,0,0,4,2] [] [] t21307 = true := by
  dsimp only [t21307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42495_ok,t42496_ok,t42497_ok,t42498_ok,t42499_ok,t42500_ok]
  decide +kernel
def t21306 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21306_ok : checkTreeNode 12 85 8 [3,0,0,0,1,0,5,0,0,4,2] [7] [] t21306 = true := by
  decide +kernel
def t21305 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t21305_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,0,7,4,2] [] [] t21305 = true := by
  decide +kernel
def t21304 : CertTree := (.branch false t42489 [(1,t42490),(3,t42491),(5,t42492),(6,t42493),(8,t42494)])
theorem t21304_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,7,0,4,2] [] [] t21304 = true := by
  dsimp only [t21304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42489_ok,t42490_ok,t42491_ok,t42492_ok,t42493_ok,t42494_ok]
  decide +kernel
def t21303 : CertTree := (.branch false t42483 [(1,t42484),(3,t42485),(5,t42486),(7,t42487),(8,t42488)])
theorem t21303_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,7,0,0,4,2] [] [] t21303 = true := by
  dsimp only [t21303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42483_ok,t42484_ok,t42485_ok,t42486_ok,t42487_ok,t42488_ok]
  decide +kernel
def t21302 : CertTree := (.advance 4 6 t42482)
theorem t21302_ok : checkTreeNode 12 85 8 [3,0,5,0,1,7,0,0,0,4,2] [] [] t21302 = true := by
  dsimp only [t21302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42482_ok]
  decide +kernel
def t21301 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t21301_ok : checkTreeNode 12 85 8 [3,0,5,7,1,0,0,0,0,4,2] [] [] t21301 = true := by
  decide +kernel
def t21300 : CertTree := (.branch false t42476 [(3,t42477),(5,t42478),(6,t42479),(7,t42480),(8,t42481)])
theorem t21300_ok : checkTreeNode 12 85 8 [3,7,5,0,1,0,0,0,0,4,2] [] [] t21300 = true := by
  dsimp only [t21300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42476_ok,t42477_ok,t42478_ok,t42479_ok,t42480_ok,t42481_ok]
  decide +kernel
def t21299 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t21299_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,0,0,4,2] [7] [] t21299 = true := by
  decide +kernel
def t10183 : CertTree := (.branch false t21306 [(1,t21307),(2,t21308),(3,t21309),(5,t21310),(7,t21311),(8,t21312)])
theorem t10183_ok : checkTreeNode 12 85 7 [3,0,0,0,1,0,5,0,0,4,2] [] [] t10183 = true := by
  dsimp only [t10183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21306_ok,t21307_ok,t21308_ok,t21309_ok,t21310_ok,t21311_ok,t21312_ok]
  decide +kernel
def t10182 : CertTree := (.branch false t21299 [(1,t21300),(3,t21301),(5,t21302),(6,t21303),(7,t21304),(8,t21305)])
theorem t10182_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,0,0,4,2] [] [] t10182 = true := by
  dsimp only [t10182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21299_ok,t21300_ok,t21301_ok,t21302_ok,t21303_ok,t21304_ok,t21305_ok]
  decide +kernel
def t4100 : CertTree := (.advance 9 11 t10183)
theorem t4100_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,5,0,0,4,2] [] [] t4100 = true := by
  dsimp only [t4100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10183_ok]
  decide +kernel
def t4099 : CertTree := (.conflictDup 4 6 9 11)
theorem t4099_ok : checkTreeNode 12 85 6 [3,0,0,0,1,5,0,0,0,4,2] [] [] t4099 = true := by
  decide +kernel
def t4098 : CertTree := (.conflictDup 3 5 9 11)
theorem t4098_ok : checkTreeNode 12 85 6 [3,0,0,5,1,0,0,0,0,4,2] [] [] t4098 = true := by
  decide +kernel
def t4097 : CertTree := (.advance 9 11 t10182)
theorem t4097_ok : checkTreeNode 12 85 6 [3,0,5,0,1,0,0,0,0,4,2] [] [] t4097 = true := by
  dsimp only [t4097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10182_ok]
  decide +kernel
end Pure12L85
