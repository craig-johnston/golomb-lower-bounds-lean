import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227853 : CertTree := (.conflictDup 2 4 7 9)
theorem t227853_ok : checkTreeNode 11 72 16 [4,1,15,6,7,3,8,9,12,2] [] [] t227853 = true := by
  decide +kernel
def t227852 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227852_ok : checkTreeNode 11 72 16 [4,1,0,6,7,3,8,9,12,2] [15] [] t227852 = true := by
  decide +kernel
def t227838 : CertTree := (.conflictDup 2 4 7 10)
theorem t227838_ok : checkTreeNode 11 72 16 [4,1,12,11,3,7,9,15,6,2] [] [] t227838 = true := by
  decide +kernel
def t227837 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t227837_ok : checkTreeNode 11 72 16 [4,1,12,11,3,7,9,0,6,2] [15] [] t227837 = true := by
  decide +kernel
def t224620 : CertTree := (.conflictDup 0 3 7 10)
theorem t224620_ok : checkTreeNode 11 72 15 [4,1,14,6,7,3,12,8,9,2] [] [] t224620 = true := by
  decide +kernel
def t224619 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t224619_ok : checkTreeNode 11 72 15 [4,1,0,6,7,3,12,8,9,2] [14] [] t224619 = true := by
  decide +kernel
def t224618 : CertTree := (.branch false t227852 [(2,t227853)])
theorem t224618_ok : checkTreeNode 11 72 15 [4,1,0,6,7,3,8,9,12,2] [] [] t224618 = true := by
  dsimp only [t224618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227852_ok,t227853_ok]
  decide +kernel
def t224588 : CertTree := (.conflictDup 3 5 7 10)
theorem t224588_ok : checkTreeNode 11 72 15 [4,1,11,14,3,7,13,9,6,2] [] [] t224588 = true := by
  decide +kernel
def t224587 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224587_ok : checkTreeNode 11 72 15 [4,1,11,0,3,7,13,9,6,2] [14] [] t224587 = true := by
  decide +kernel
def t224586 : CertTree := (.branch false t227837 [(7,t227838)])
theorem t224586_ok : checkTreeNode 11 72 15 [4,1,12,11,3,7,9,0,6,2] [] [] t224586 = true := by
  dsimp only [t224586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227837_ok,t227838_ok]
  decide +kernel
def t217242 : CertTree := (.branch false t224619 [(2,t224620)])
theorem t217242_ok : checkTreeNode 11 72 14 [4,1,0,6,7,3,12,8,9,2] [] [] t217242 = true := by
  dsimp only [t217242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224619_ok,t224620_ok]
  decide +kernel
def t217241 : CertTree := (.advance 8 10 t224618)
theorem t217241_ok : checkTreeNode 11 72 14 [4,1,0,6,7,3,8,9,12,2] [] [] t217241 = true := by
  dsimp only [t217241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224618_ok]
  decide +kernel
def t217167 : CertTree := (.conflictDup 4 7 7 9)
theorem t217167_ok : checkTreeNode 11 72 14 [4,1,10,0,3,9,7,13,6,2] [] [] t217167 = true := by
  decide +kernel
def t217166 : CertTree := (.conflictDup 3 5 5 7)
theorem t217166_ok : checkTreeNode 11 72 14 [4,1,10,13,3,9,7,0,6,2] [] [] t217166 = true := by
  decide +kernel
def t217165 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217165_ok : checkTreeNode 11 72 14 [4,1,10,0,3,9,7,0,6,2] [13] [] t217165 = true := by
  decide +kernel
def t217164 : CertTree := (.conflictDup 2 4 7 9)
theorem t217164_ok : checkTreeNode 11 72 14 [4,1,10,9,3,0,7,13,6,2] [] [] t217164 = true := by
  decide +kernel
def t217163 : CertTree := (.conflictDup 1 4 5 7)
theorem t217163_ok : checkTreeNode 11 72 14 [4,1,10,9,3,13,7,0,6,2] [] [] t217163 = true := by
  decide +kernel
def t217162 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217162_ok : checkTreeNode 11 72 14 [4,1,10,9,3,0,7,0,6,2] [13] [] t217162 = true := by
  decide +kernel
def t217161 : CertTree := (.branch false t224587 [(3,t224588)])
theorem t217161_ok : checkTreeNode 11 72 14 [4,1,11,0,3,7,13,9,6,2] [] [] t217161 = true := by
  dsimp only [t217161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224587_ok,t224588_ok]
  decide +kernel
def t217160 : CertTree := (.conflictDup 0 3 3 5)
theorem t217160_ok : checkTreeNode 11 72 14 [4,1,11,13,3,7,0,9,6,2] [] [] t217160 = true := by
  decide +kernel
def t217159 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t217159_ok : checkTreeNode 11 72 14 [4,1,11,0,3,7,0,9,6,2] [13] [] t217159 = true := by
  decide +kernel
def t217158 : CertTree := (.advance 3 5 t224586)
theorem t217158_ok : checkTreeNode 11 72 14 [4,1,12,11,3,7,9,0,6,2] [] [] t217158 = true := by
  dsimp only [t217158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224586_ok]
  decide +kernel
def t217157 : CertTree := (.conflictDup 4 7 7 10)
theorem t217157_ok : checkTreeNode 11 72 14 [4,1,0,9,3,7,11,13,6,2] [] [] t217157 = true := by
  decide +kernel
def t217156 : CertTree := (.conflictDup 0 3 5 7)
theorem t217156_ok : checkTreeNode 11 72 14 [4,1,13,9,3,7,11,0,6,2] [] [] t217156 = true := by
  decide +kernel
def t217155 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217155_ok : checkTreeNode 11 72 14 [4,1,0,9,3,7,11,0,6,2] [13] [] t217155 = true := by
  decide +kernel
def t217154 : CertTree := (.conflictDup 0 5 6 10)
theorem t217154_ok : checkTreeNode 11 72 14 [4,1,13,7,3,12,9,11,6,2] [] [] t217154 = true := by
  decide +kernel
def t217153 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t217153_ok : checkTreeNode 11 72 14 [4,1,0,7,3,12,9,11,6,2] [13] [] t217153 = true := by
  decide +kernel
def t217152 : CertTree := (.conflictDup 2 5 7 10)
theorem t217152_ok : checkTreeNode 11 72 14 [4,1,11,7,3,0,9,13,6,2] [] [] t217152 = true := by
  decide +kernel
def t217151 : CertTree := (.conflictDup 1 5 5 7)
theorem t217151_ok : checkTreeNode 11 72 14 [4,1,11,7,3,13,9,0,6,2] [] [] t217151 = true := by
  decide +kernel
def t217150 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217150_ok : checkTreeNode 11 72 14 [4,1,11,7,3,0,9,0,6,2] [13] [] t217150 = true := by
  decide +kernel
def t217149 : CertTree := (.conflictDup 3 6 7 9)
theorem t217149_ok : checkTreeNode 11 72 14 [4,1,0,7,3,9,11,13,6,2] [] [] t217149 = true := by
  decide +kernel
def t217148 : CertTree := (.conflictDup 2 4 5 7)
theorem t217148_ok : checkTreeNode 11 72 14 [4,1,13,7,3,9,11,0,6,2] [] [] t217148 = true := by
  decide +kernel
def t217147 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t217147_ok : checkTreeNode 11 72 14 [4,1,0,7,3,9,11,0,6,2] [13] [] t217147 = true := by
  decide +kernel
def t202328 : CertTree := (.conflictDup 3 5 6 8)
theorem t202328_ok : checkTreeNode 11 72 13 [4,1,0,6,12,3,8,10,7,2] [] [] t202328 = true := by
  decide +kernel
def t202327 : CertTree := (.conflictDup 1 4 7 10)
theorem t202327_ok : checkTreeNode 11 72 13 [4,1,12,6,0,3,8,10,7,2] [] [] t202327 = true := by
  decide +kernel
def t202326 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t202326_ok : checkTreeNode 11 72 13 [4,1,0,6,0,3,8,10,7,2] [12] [] t202326 = true := by
  decide +kernel
def t202325 : CertTree := (.conflictDup 4 7 7 10)
theorem t202325_ok : checkTreeNode 11 72 13 [4,1,0,6,10,3,8,12,7,2] [] [] t202325 = true := by
  decide +kernel
def t202324 : CertTree := (.conflictDup 1 3 4 6)
theorem t202324_ok : checkTreeNode 11 72 13 [4,1,12,6,10,3,8,0,7,2] [] [] t202324 = true := by
  decide +kernel
def t202323 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t202323_ok : checkTreeNode 11 72 13 [4,1,0,6,10,3,8,0,7,2] [12] [] t202323 = true := by
  decide +kernel
def t202322 : CertTree := (.conflictDup 4 7 7 10)
theorem t202322_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,10,12,7,2] [] [] t202322 = true := by
  decide +kernel
def t202321 : CertTree := (.conflictDup 1 3 5 7)
theorem t202321_ok : checkTreeNode 11 72 13 [4,1,12,6,8,3,10,0,7,2] [] [] t202321 = true := by
  decide +kernel
def t202320 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t202320_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,10,0,7,2] [12] [] t202320 = true := by
  decide +kernel
def t202319 : CertTree := (.conflictDup 4 6 6 8)
theorem t202319_ok : checkTreeNode 11 72 13 [4,1,0,6,12,3,7,8,9,2] [] [] t202319 = true := by
  decide +kernel
def t202318 : CertTree := (.conflictDup 1 4 7 10)
theorem t202318_ok : checkTreeNode 11 72 13 [4,1,12,6,0,3,7,8,9,2] [] [] t202318 = true := by
  decide +kernel
def t202317 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202317_ok : checkTreeNode 11 72 13 [4,1,0,6,0,3,7,8,9,2] [12] [] t202317 = true := by
  decide +kernel
def t202316 : CertTree := (.conflictDup 3 5 8 10)
theorem t202316_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,7,9,12,2] [] [] t202316 = true := by
  decide +kernel
def t202315 : CertTree := (.conflictDup 1 4 5 8)
theorem t202315_ok : checkTreeNode 11 72 13 [4,1,12,6,8,3,7,9,0,2] [] [] t202315 = true := by
  decide +kernel
def t202314 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202314_ok : checkTreeNode 11 72 13 [4,1,0,6,8,3,7,9,0,2] [12] [] t202314 = true := by
  decide +kernel
def t202313 : CertTree := (.advance 3 5 t217242)
theorem t202313_ok : checkTreeNode 11 72 13 [4,1,0,6,7,3,12,8,9,2] [] [] t202313 = true := by
  dsimp only [t202313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217242_ok]
  decide +kernel
def t202312 : CertTree := (.conflictDup 1 4 7 10)
theorem t202312_ok : checkTreeNode 11 72 13 [4,1,12,6,7,3,0,8,9,2] [] [] t202312 = true := by
  decide +kernel
def t202311 : CertTree := (.dual 10005 [(556,p 0xa94730a39439c834618830c2),(555,p 0x3c739839ca1c318818c2),(556,p 0x1e39cc1c318818c2)] [])
theorem t202311_ok : checkTreeNode 11 72 13 [4,1,0,6,7,3,0,8,9,2] [12] [] t202311 = true := by
  decide +kernel
def t202310 : CertTree := (.advance 3 5 t217241)
theorem t202310_ok : checkTreeNode 11 72 13 [4,1,0,6,7,3,8,9,12,2] [] [] t202310 = true := by
  dsimp only [t202310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217241_ok]
  decide +kernel
def t202309 : CertTree := (.conflictDup 0 3 6 8)
theorem t202309_ok : checkTreeNode 11 72 13 [4,1,12,6,7,3,8,9,0,2] [] [] t202309 = true := by
  decide +kernel
def t202308 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t202308_ok : checkTreeNode 11 72 13 [4,1,0,6,7,3,8,9,0,2] [12] [] t202308 = true := by
  decide +kernel
def t202175 : CertTree := (.branch false t217165 [(3,t217166),(7,t217167)])
theorem t202175_ok : checkTreeNode 11 72 13 [4,1,10,0,3,9,7,0,6,2] [] [] t202175 = true := by
  dsimp only [t202175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217165_ok,t217166_ok,t217167_ok]
  decide +kernel
def t202174 : CertTree := (.branch false t217162 [(5,t217163),(7,t217164)])
theorem t202174_ok : checkTreeNode 11 72 13 [4,1,10,9,3,0,7,0,6,2] [] [] t202174 = true := by
  dsimp only [t202174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217162_ok,t217163_ok,t217164_ok]
  decide +kernel
def t202173 : CertTree := (.conflictDup 5 7 7 10)
theorem t202173_ok : checkTreeNode 11 72 13 [4,1,9,0,3,12,7,11,6,2] [] [] t202173 = true := by
  decide +kernel
def t202172 : CertTree := (.conflictDup 0 4 6 10)
theorem t202172_ok : checkTreeNode 11 72 13 [4,1,9,12,3,0,7,11,6,2] [] [] t202172 = true := by
  decide +kernel
def t202171 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t202171_ok : checkTreeNode 11 72 13 [4,1,9,0,3,0,7,11,6,2] [12] [] t202171 = true := by
  decide +kernel
def t202170 : CertTree := (.conflictDup 3 5 7 9)
theorem t202170_ok : checkTreeNode 11 72 13 [4,1,0,12,3,7,11,9,6,2] [] [] t202170 = true := by
  decide +kernel
def t202169 : CertTree := (.conflictDup 0 3 7 10)
theorem t202169_ok : checkTreeNode 11 72 13 [4,1,12,0,3,7,11,9,6,2] [] [] t202169 = true := by
  decide +kernel
def t202168 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t202168_ok : checkTreeNode 11 72 13 [4,1,0,0,3,7,11,9,6,2] [12] [] t202168 = true := by
  decide +kernel
def t202167 : CertTree := (.conflictDup 3 6 6 8)
theorem t202167_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,12,9,6,2] [] [] t202167 = true := by
  decide +kernel
def t202166 : CertTree := (.conflictDup 0 3 7 10)
theorem t202166_ok : checkTreeNode 11 72 13 [4,1,12,11,3,7,0,9,6,2] [] [] t202166 = true := by
  decide +kernel
def t202165 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202165_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,0,9,6,2] [12] [] t202165 = true := by
  decide +kernel
def t202164 : CertTree := (.branch false t217159 [(3,t217160),(6,t217161)])
theorem t202164_ok : checkTreeNode 11 72 13 [4,1,11,0,3,7,0,9,6,2] [] [] t202164 = true := by
  dsimp only [t202164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217159_ok,t217160_ok,t217161_ok]
  decide +kernel
def t202163 : CertTree := (.conflictDup 3 6 6 8)
theorem t202163_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,9,12,6,2] [] [] t202163 = true := by
  decide +kernel
def t202162 : CertTree := (.advance 1 3 t217158)
theorem t202162_ok : checkTreeNode 11 72 13 [4,1,12,11,3,7,9,0,6,2] [] [] t202162 = true := by
  dsimp only [t202162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217158_ok]
  decide +kernel
def t202161 : CertTree := (.dual 5 [(1,p 0x2a420e1c318818c2),(1,p 0x21080e18c4)] [])
theorem t202161_ok : checkTreeNode 11 72 13 [4,1,0,11,3,7,9,0,6,2] [12] [] t202161 = true := by
  decide +kernel
def t202160 : CertTree := (.branch false t217155 [(2,t217156),(7,t217157)])
theorem t202160_ok : checkTreeNode 11 72 13 [4,1,0,9,3,7,11,0,6,2] [] [] t202160 = true := by
  dsimp only [t202160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217155_ok,t217156_ok,t217157_ok]
  decide +kernel
def t202159 : CertTree := (.conflictDup 4 6 7 9)
theorem t202159_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,11,9,6,2] [] [] t202159 = true := by
  decide +kernel
def t202158 : CertTree := (.conflictDup 0 3 7 10)
theorem t202158_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,11,9,6,2] [] [] t202158 = true := by
  decide +kernel
def t202157 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202157_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,11,9,6,2] [12] [] t202157 = true := by
  decide +kernel
def t202156 : CertTree := (.conflictDup 3 6 6 8)
theorem t202156_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,12,9,6,2] [] [] t202156 = true := by
  decide +kernel
def t202155 : CertTree := (.conflictDup 0 3 7 10)
theorem t202155_ok : checkTreeNode 11 72 13 [4,1,12,7,3,11,0,9,6,2] [] [] t202155 = true := by
  decide +kernel
def t202154 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202154_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,0,9,6,2] [12] [] t202154 = true := by
  decide +kernel
def t202153 : CertTree := (.branch false t217153 [(2,t217154)])
theorem t202153_ok : checkTreeNode 11 72 13 [4,1,0,7,3,12,9,11,6,2] [] [] t202153 = true := by
  dsimp only [t202153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217153_ok,t217154_ok]
  decide +kernel
def t202152 : CertTree := (.conflictDup 2 4 7 10)
theorem t202152_ok : checkTreeNode 11 72 13 [4,1,12,7,3,0,9,11,6,2] [] [] t202152 = true := by
  decide +kernel
def t202151 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202151_ok : checkTreeNode 11 72 13 [4,1,0,7,3,0,9,11,6,2] [12] [] t202151 = true := by
  decide +kernel
def t202150 : CertTree := (.conflictDup 5 7 7 10)
theorem t202150_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,9,12,6,2] [] [] t202150 = true := by
  decide +kernel
def t202149 : CertTree := (.conflictDup 1 4 5 7)
theorem t202149_ok : checkTreeNode 11 72 13 [4,1,12,7,3,11,9,0,6,2] [] [] t202149 = true := by
  decide +kernel
def t202148 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t202148_ok : checkTreeNode 11 72 13 [4,1,0,7,3,11,9,0,6,2] [12] [] t202148 = true := by
  decide +kernel
def t202147 : CertTree := (.branch false t217150 [(5,t217151),(7,t217152)])
theorem t202147_ok : checkTreeNode 11 72 13 [4,1,11,7,3,0,9,0,6,2] [] [] t202147 = true := by
  dsimp only [t202147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217150_ok,t217151_ok,t217152_ok]
  decide +kernel
def t202146 : CertTree := (.branch false t217147 [(2,t217148),(7,t217149)])
theorem t202146_ok : checkTreeNode 11 72 13 [4,1,0,7,3,9,11,0,6,2] [] [] t202146 = true := by
  dsimp only [t202146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217147_ok,t217148_ok,t217149_ok]
  decide +kernel
def t175959 : CertTree := (.conflictDup 3 5 7 10)
theorem t175959_ok : checkTreeNode 11 72 12 [4,1,0,6,11,3,10,8,7,2] [] [] t175959 = true := by
  decide +kernel
def t175958 : CertTree := (.conflictDup 2 4 7 10)
theorem t175958_ok : checkTreeNode 11 72 12 [4,1,11,6,0,3,10,8,7,2] [] [] t175958 = true := by
  decide +kernel
def t175957 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175957_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,10,8,7,2] [11] [] t175957 = true := by
  decide +kernel
def t175956 : CertTree := (.conflictDup 3 6 6 8)
theorem t175956_ok : checkTreeNode 11 72 12 [4,1,0,6,10,3,11,8,7,2] [] [] t175956 = true := by
  decide +kernel
def t175955 : CertTree := (.conflictDup 2 4 7 10)
theorem t175955_ok : checkTreeNode 11 72 12 [4,1,11,6,10,3,0,8,7,2] [] [] t175955 = true := by
  decide +kernel
def t175954 : CertTree := (.dual 5 [(1,p 0x44839839ca24418818c2)] [])
theorem t175954_ok : checkTreeNode 11 72 12 [4,1,0,6,10,3,0,8,7,2] [11] [] t175954 = true := by
  decide +kernel
def t175953 : CertTree := (.branch false t202326 [(2,t202327),(4,t202328)])
theorem t175953_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,8,10,7,2] [] [] t175953 = true := by
  dsimp only [t175953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202326_ok,t202327_ok,t202328_ok]
  decide +kernel
def t175952 : CertTree := (.branch false t202323 [(2,t202324),(7,t202325)])
theorem t175952_ok : checkTreeNode 11 72 12 [4,1,0,6,10,3,8,0,7,2] [] [] t175952 = true := by
  dsimp only [t175952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202323_ok,t202324_ok,t202325_ok]
  decide +kernel
def t175951 : CertTree := (.branch false t202320 [(2,t202321),(7,t202322)])
theorem t175951_ok : checkTreeNode 11 72 12 [4,1,0,6,8,3,10,0,7,2] [] [] t175951 = true := by
  dsimp only [t175951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202320_ok,t202321_ok,t202322_ok]
  decide +kernel
def t175950 : CertTree := (.conflictDup 3 5 7 10)
theorem t175950_ok : checkTreeNode 11 72 12 [4,1,0,6,11,3,9,7,8,2] [] [] t175950 = true := by
  decide +kernel
def t175949 : CertTree := (.conflictDup 2 4 7 10)
theorem t175949_ok : checkTreeNode 11 72 12 [4,1,11,6,0,3,9,7,8,2] [] [] t175949 = true := by
  decide +kernel
def t175948 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175948_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,9,7,8,2] [11] [] t175948 = true := by
  decide +kernel
def t175947 : CertTree := (.branch false t202317 [(2,t202318),(4,t202319)])
theorem t175947_ok : checkTreeNode 11 72 12 [4,1,0,6,0,3,7,8,9,2] [] [] t175947 = true := by
  dsimp only [t175947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202317_ok,t202318_ok,t202319_ok]
  decide +kernel
def t175946 : CertTree := (.branch false t202314 [(2,t202315),(8,t202316)])
theorem t175946_ok : checkTreeNode 11 72 12 [4,1,0,6,8,3,7,9,0,2] [] [] t175946 = true := by
  dsimp only [t175946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202314_ok,t202315_ok,t202316_ok]
  decide +kernel
def t175945 : CertTree := (.branch false t202311 [(2,t202312),(6,t202313)])
theorem t175945_ok : checkTreeNode 11 72 12 [4,1,0,6,7,3,0,8,9,2] [] [] t175945 = true := by
  dsimp only [t175945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202311_ok,t202312_ok,t202313_ok]
  decide +kernel
def t175944 : CertTree := (.conflictDup 3 5 8 10)
theorem t175944_ok : checkTreeNode 11 72 12 [4,1,0,6,7,3,9,8,11,2] [] [] t175944 = true := by
  decide +kernel
def t175943 : CertTree := (.conflictDup 2 4 6 8)
theorem t175943_ok : checkTreeNode 11 72 12 [4,1,11,6,7,3,9,8,0,2] [] [] t175943 = true := by
  decide +kernel
def t175942 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175942_ok : checkTreeNode 11 72 12 [4,1,0,6,7,3,9,8,0,2] [11] [] t175942 = true := by
  decide +kernel
def t175941 : CertTree := (.branch false t202308 [(2,t202309),(8,t202310)])
theorem t175941_ok : checkTreeNode 11 72 12 [4,1,0,6,7,3,8,9,0,2] [] [] t175941 = true := by
  dsimp only [t175941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202308_ok,t202309_ok,t202310_ok]
  decide +kernel
def t175801 : CertTree := (.conflictDup 3 6 6 9)
theorem t175801_ok : checkTreeNode 11 72 12 [4,1,0,11,3,9,10,7,6,2] [] [] t175801 = true := by
  decide +kernel
def t175800 : CertTree := (.conflictDup 1 3 4 6)
theorem t175800_ok : checkTreeNode 11 72 12 [4,1,11,0,3,9,10,7,6,2] [] [] t175800 = true := by
  decide +kernel
def t175799 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t175799_ok : checkTreeNode 11 72 12 [4,1,0,0,3,9,10,7,6,2] [11] [] t175799 = true := by
  decide +kernel
def t175798 : CertTree := (.conflictDup 3 6 6 9)
theorem t175798_ok : checkTreeNode 11 72 12 [4,1,0,9,3,11,10,7,6,2] [] [] t175798 = true := by
  decide +kernel
def t175797 : CertTree := (.conflictDup 0 4 6 10)
theorem t175797_ok : checkTreeNode 11 72 12 [4,1,11,9,3,0,10,7,6,2] [] [] t175797 = true := by
  decide +kernel
def t175796 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t175796_ok : checkTreeNode 11 72 12 [4,1,0,9,3,0,10,7,6,2] [11] [] t175796 = true := by
  decide +kernel
def t175795 : CertTree := (.conflictDup 3 6 6 10)
theorem t175795_ok : checkTreeNode 11 72 12 [4,1,0,10,3,11,7,9,6,2] [] [] t175795 = true := by
  decide +kernel
def t175794 : CertTree := (.conflictDup 2 5 6 10)
theorem t175794_ok : checkTreeNode 11 72 12 [4,1,11,10,3,0,7,9,6,2] [] [] t175794 = true := by
  decide +kernel
def t175793 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t175793_ok : checkTreeNode 11 72 12 [4,1,0,10,3,0,7,9,6,2] [11] [] t175793 = true := by
  decide +kernel
def t175792 : CertTree := (.conflictDup 4 7 7 10)
theorem t175792_ok : checkTreeNode 11 72 12 [4,1,0,10,3,9,7,11,6,2] [] [] t175792 = true := by
  decide +kernel
def t175791 : CertTree := (.conflictDup 0 3 5 7)
theorem t175791_ok : checkTreeNode 11 72 12 [4,1,11,10,3,9,7,0,6,2] [] [] t175791 = true := by
  decide +kernel
def t175790 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t175790_ok : checkTreeNode 11 72 12 [4,1,0,10,3,9,7,0,6,2] [11] [] t175790 = true := by
  decide +kernel
def t175789 : CertTree := (.advance 4 6 t202175)
theorem t175789_ok : checkTreeNode 11 72 12 [4,1,10,0,3,9,7,0,6,2] [] [] t175789 = true := by
  dsimp only [t175789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202175_ok]
  decide +kernel
def t175788 : CertTree := (.conflictDup 5 7 7 10)
theorem t175788_ok : checkTreeNode 11 72 12 [4,1,0,9,3,11,7,10,6,2] [] [] t175788 = true := by
  decide +kernel
def t175787 : CertTree := (.conflictDup 0 3 7 9)
theorem t175787_ok : checkTreeNode 11 72 12 [4,1,11,9,3,0,7,10,6,2] [] [] t175787 = true := by
  decide +kernel
def t175786 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t175786_ok : checkTreeNode 11 72 12 [4,1,0,9,3,0,7,10,6,2] [11] [] t175786 = true := by
  decide +kernel
def t175785 : CertTree := (.conflictDup 5 7 7 9)
theorem t175785_ok : checkTreeNode 11 72 12 [4,1,0,9,3,10,7,11,6,2] [] [] t175785 = true := by
  decide +kernel
def t175784 : CertTree := (.conflictDup 2 4 4 7)
theorem t175784_ok : checkTreeNode 11 72 12 [4,1,11,9,3,10,7,0,6,2] [] [] t175784 = true := by
  decide +kernel
def t175783 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175783_ok : checkTreeNode 11 72 12 [4,1,0,9,3,10,7,0,6,2] [11] [] t175783 = true := by
  decide +kernel
def t175782 : CertTree := (.advance 3 5 t202174)
theorem t175782_ok : checkTreeNode 11 72 12 [4,1,10,9,3,0,7,0,6,2] [] [] t175782 = true := by
  dsimp only [t175782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202174_ok]
  decide +kernel
def t175781 : CertTree := (.branch false t202171 [(3,t202172),(5,t202173)])
theorem t175781_ok : checkTreeNode 11 72 12 [4,1,9,0,3,0,7,11,6,2] [] [] t175781 = true := by
  dsimp only [t175781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202171_ok,t202172_ok,t202173_ok]
  decide +kernel
def t175780 : CertTree := (.conflictDup 0 3 4 6)
theorem t175780_ok : checkTreeNode 11 72 12 [4,1,9,0,3,11,7,0,6,2] [] [] t175780 = true := by
  decide +kernel
def t175779 : CertTree := (.conflictDup 0 3 3 5)
theorem t175779_ok : checkTreeNode 11 72 12 [4,1,9,11,3,0,7,0,6,2] [] [] t175779 = true := by
  decide +kernel
def t175778 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t175778_ok : checkTreeNode 11 72 12 [4,1,9,0,3,0,7,0,6,2] [11] [] t175778 = true := by
  decide +kernel
def t175777 : CertTree := (.branch false t202168 [(2,t202169),(3,t202170)])
theorem t175777_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,11,9,6,2] [] [] t175777 = true := by
  dsimp only [t175777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202168_ok,t202169_ok,t202170_ok]
  decide +kernel
def t175776 : CertTree := (.branch false t202165 [(2,t202166),(6,t202167)])
theorem t175776_ok : checkTreeNode 11 72 12 [4,1,0,11,3,7,0,9,6,2] [] [] t175776 = true := by
  dsimp only [t175776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202165_ok,t202166_ok,t202167_ok]
  decide +kernel
def t175775 : CertTree := (.advance 1 3 t202164)
theorem t175775_ok : checkTreeNode 11 72 12 [4,1,11,0,3,7,0,9,6,2] [] [] t175775 = true := by
  dsimp only [t175775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202164_ok]
  decide +kernel
def t175774 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t175774_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,0,9,6,2] [11] [] t175774 = true := by
  decide +kernel
def t175773 : CertTree := (.conflictDup 4 7 7 10)
theorem t175773_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,9,11,6,2] [] [] t175773 = true := by
  decide +kernel
def t175772 : CertTree := (.branch false t202161 [(2,t202162),(7,t202163)])
theorem t175772_ok : checkTreeNode 11 72 12 [4,1,0,11,3,7,9,0,6,2] [] [] t175772 = true := by
  dsimp only [t175772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202161_ok,t202162_ok,t202163_ok]
  decide +kernel
def t175771 : CertTree := (.conflictDup 0 3 5 7)
theorem t175771_ok : checkTreeNode 11 72 12 [4,1,11,0,3,7,9,0,6,2] [] [] t175771 = true := by
  decide +kernel
def t175770 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t175770_ok : checkTreeNode 11 72 12 [4,1,0,0,3,7,9,0,6,2] [11] [] t175770 = true := by
  decide +kernel
def t175769 : CertTree := (.conflictDup 3 6 7 10)
theorem t175769_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,0,11,6,2] [] [] t175769 = true := by
  decide +kernel
def t175768 : CertTree := (.advance 3 5 t202160)
theorem t175768_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,11,0,6,2] [] [] t175768 = true := by
  dsimp only [t175768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202160_ok]
  decide +kernel
def t175767 : CertTree := (.conflictDup 1 3 3 5)
theorem t175767_ok : checkTreeNode 11 72 12 [4,1,11,9,3,7,0,0,6,2] [] [] t175767 = true := by
  decide +kernel
def t175766 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t175766_ok : checkTreeNode 11 72 12 [4,1,0,9,3,7,0,0,6,2] [11] [] t175766 = true := by
  decide +kernel
def t175765 : CertTree := (.branch false t202157 [(2,t202158),(5,t202159)])
theorem t175765_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,11,9,6,2] [] [] t175765 = true := by
  dsimp only [t175765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202157_ok,t202158_ok,t202159_ok]
  decide +kernel
def t175764 : CertTree := (.branch false t202154 [(2,t202155),(6,t202156)])
theorem t175764_ok : checkTreeNode 11 72 12 [4,1,0,7,3,11,0,9,6,2] [] [] t175764 = true := by
  dsimp only [t175764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202154_ok,t202155_ok,t202156_ok]
  decide +kernel
def t175763 : CertTree := (.dual 3 [(1,p 0x113463143188)] [])
theorem t175763_ok : checkTreeNode 11 72 12 [4,1,11,7,3,0,0,9,6,2] [] [] t175763 = true := by
  decide +kernel
def t175762 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175762_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,0,9,6,2] [11] [] t175762 = true := by
  decide +kernel
def t175761 : CertTree := (.branch false t202151 [(2,t202152),(5,t202153)])
theorem t175761_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,9,11,6,2] [] [] t175761 = true := by
  dsimp only [t175761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202151_ok,t202152_ok,t202153_ok]
  decide +kernel
def t175760 : CertTree := (.branch false t202148 [(2,t202149),(7,t202150)])
theorem t175760_ok : checkTreeNode 11 72 12 [4,1,0,7,3,11,9,0,6,2] [] [] t175760 = true := by
  dsimp only [t175760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202148_ok,t202149_ok,t202150_ok]
  decide +kernel
def t175759 : CertTree := (.advance 1 3 t202147)
theorem t175759_ok : checkTreeNode 11 72 12 [4,1,11,7,3,0,9,0,6,2] [] [] t175759 = true := by
  dsimp only [t175759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202147_ok]
  decide +kernel
def t175758 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t175758_ok : checkTreeNode 11 72 12 [4,1,0,7,3,0,9,0,6,2] [11] [] t175758 = true := by
  decide +kernel
def t175757 : CertTree := (.conflictDup 3 6 7 10)
theorem t175757_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,0,11,6,2] [] [] t175757 = true := by
  decide +kernel
def t175756 : CertTree := (.advance 4 6 t202146)
theorem t175756_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,11,0,6,2] [] [] t175756 = true := by
  dsimp only [t175756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202146_ok]
  decide +kernel
def t175755 : CertTree := (.conflictDup 1 3 4 6)
theorem t175755_ok : checkTreeNode 11 72 12 [4,1,11,7,3,9,0,0,6,2] [] [] t175755 = true := by
  decide +kernel
def t175754 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t175754_ok : checkTreeNode 11 72 12 [4,1,0,7,3,9,0,0,6,2] [11] [] t175754 = true := by
  decide +kernel
def t141464 : CertTree := (.branch false t175957 [(2,t175958),(4,t175959)])
theorem t141464_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,10,8,7,2] [] [] t141464 = true := by
  dsimp only [t141464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175957_ok,t175958_ok,t175959_ok]
  decide +kernel
def t141463 : CertTree := (.branch false t175954 [(2,t175955),(6,t175956)])
theorem t141463_ok : checkTreeNode 11 72 11 [4,1,0,6,10,3,0,8,7,2] [] [] t141463 = true := by
  dsimp only [t141463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175954_ok,t175955_ok,t175956_ok]
  decide +kernel
def t141462 : CertTree := (.conflictDup 1 4 7 10)
theorem t141462_ok : checkTreeNode 11 72 11 [4,1,10,6,0,3,0,8,7,2] [] [] t141462 = true := by
  decide +kernel
def t141461 : CertTree := (.dual 16 [(1,p 0x1524e61e314824418820c2),(2,p 0x1120e61a314824418818c2)] [])
theorem t141461_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,0,8,7,2] [10] [] t141461 = true := by
  decide +kernel
def t141460 : CertTree := (.advance 5 7 t175953)
theorem t141460_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,8,10,7,2] [] [] t141460 = true := by
  dsimp only [t141460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175953_ok]
  decide +kernel
def t141459 : CertTree := (.advance 5 7 t175952)
theorem t141459_ok : checkTreeNode 11 72 11 [4,1,0,6,10,3,8,0,7,2] [] [] t141459 = true := by
  dsimp only [t141459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175952_ok]
  decide +kernel
def t141458 : CertTree := (.conflictDup 1 3 5 7)
theorem t141458_ok : checkTreeNode 11 72 11 [4,1,10,6,0,3,8,0,7,2] [] [] t141458 = true := by
  decide +kernel
def t141457 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t141457_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,8,0,7,2] [10] [] t141457 = true := by
  decide +kernel
def t141456 : CertTree := (.conflictDup 3 6 7 9)
theorem t141456_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,0,10,7,2] [] [] t141456 = true := by
  decide +kernel
def t141455 : CertTree := (.advance 4 6 t175951)
theorem t141455_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,10,0,7,2] [] [] t141455 = true := by
  dsimp only [t141455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175951_ok]
  decide +kernel
def t141454 : CertTree := (.conflictDup 1 3 4 6)
theorem t141454_ok : checkTreeNode 11 72 11 [4,1,10,6,8,3,0,0,7,2] [] [] t141454 = true := by
  decide +kernel
def t141453 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t141453_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,0,0,7,2] [10] [] t141453 = true := by
  decide +kernel
def t141452 : CertTree := (.branch false t175948 [(2,t175949),(4,t175950)])
theorem t141452_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,9,7,8,2] [] [] t141452 = true := by
  dsimp only [t141452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175948_ok,t175949_ok,t175950_ok]
  decide +kernel
def t141451 : CertTree := (.conflictDup 5 7 8 10)
theorem t141451_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,9,7,10,2] [] [] t141451 = true := by
  decide +kernel
def t141450 : CertTree := (.conflictDup 2 4 6 8)
theorem t141450_ok : checkTreeNode 11 72 11 [4,1,10,6,8,3,9,7,0,2] [] [] t141450 = true := by
  decide +kernel
def t141449 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141449_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,9,7,0,2] [10] [] t141449 = true := by
  decide +kernel
def t141448 : CertTree := (.advance 8 10 t175947)
theorem t141448_ok : checkTreeNode 11 72 11 [4,1,0,6,0,3,7,8,9,2] [] [] t141448 = true := by
  dsimp only [t141448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175947_ok]
  decide +kernel
def t141447 : CertTree := (.advance 4 6 t175946)
theorem t141447_ok : checkTreeNode 11 72 11 [4,1,0,6,8,3,7,9,0,2] [] [] t141447 = true := by
  dsimp only [t141447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175946_ok]
  decide +kernel
def t141446 : CertTree := (.advance 8 10 t175945)
theorem t141446_ok : checkTreeNode 11 72 11 [4,1,0,6,7,3,0,8,9,2] [] [] t141446 = true := by
  dsimp only [t141446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175945_ok]
  decide +kernel
def t141445 : CertTree := (.branch false t175942 [(2,t175943),(8,t175944)])
theorem t141445_ok : checkTreeNode 11 72 11 [4,1,0,6,7,3,9,8,0,2] [] [] t141445 = true := by
  dsimp only [t141445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175942_ok,t175943_ok,t175944_ok]
  decide +kernel
def t141444 : CertTree := (.advance 5 7 t175941)
theorem t141444_ok : checkTreeNode 11 72 11 [4,1,0,6,7,3,8,9,0,2] [] [] t141444 = true := by
  dsimp only [t141444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175941_ok]
  decide +kernel
def t141443 : CertTree := (.conflictDup 5 7 8 10)
theorem t141443_ok : checkTreeNode 11 72 11 [4,1,6,0,0,3,9,8,10,2] [] [] t141443 = true := by
  decide +kernel
def t141442 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t141442_ok : checkTreeNode 11 72 11 [4,1,6,0,10,3,9,8,0,2] [] [] t141442 = true := by
  decide +kernel
def t141441 : CertTree := (.conflictDup 1 4 6 8)
theorem t141441_ok : checkTreeNode 11 72 11 [4,1,6,10,0,3,9,8,0,2] [] [] t141441 = true := by
  decide +kernel
def t141440 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t141440_ok : checkTreeNode 11 72 11 [4,1,6,0,0,3,9,8,0,2] [10] [] t141440 = true := by
  decide +kernel
def t141439 : CertTree := (.conflictDup 4 6 8 10)
theorem t141439_ok : checkTreeNode 11 72 11 [4,1,6,0,9,3,0,8,10,2] [] [] t141439 = true := by
  decide +kernel
def t141438 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t141438_ok : checkTreeNode 11 72 11 [4,1,6,0,9,3,10,8,0,2] [] [] t141438 = true := by
  decide +kernel
def t141437 : CertTree := (.dual 10 [(2,p 0x2a525044839839ca),(1,p 0x5252)] [])
theorem t141437_ok : checkTreeNode 11 72 11 [4,1,6,10,9,3,0,8,0,2] [] [] t141437 = true := by
  decide +kernel
def t141436 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t141436_ok : checkTreeNode 11 72 11 [4,1,6,0,9,3,0,8,0,2] [10] [] t141436 = true := by
  decide +kernel
def t141435 : CertTree := (.conflictDup 0 4 7 10)
theorem t141435_ok : checkTreeNode 11 72 11 [4,1,6,9,0,3,0,8,10,2] [] [] t141435 = true := by
  decide +kernel
def t141434 : CertTree := (.dual 10000 [(1667,p 0x1529281a2948),(1666,p 0x29291a2948)] [])
theorem t141434_ok : checkTreeNode 11 72 11 [4,1,6,9,0,3,10,8,0,2] [] [] t141434 = true := by
  decide +kernel
def t141433 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t141433_ok : checkTreeNode 11 72 11 [4,1,6,9,10,3,0,8,0,2] [] [] t141433 = true := by
  decide +kernel
def t141432 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t141432_ok : checkTreeNode 11 72 11 [4,1,6,9,0,3,0,8,0,2] [10] [] t141432 = true := by
  decide +kernel
def t141247 : CertTree := (.conflictDup 4 6 7 9)
theorem t141247_ok : checkTreeNode 11 72 11 [4,1,0,0,3,10,9,7,6,2] [] [] t141247 = true := by
  decide +kernel
def t141246 : CertTree := (.conflictDup 3 5 7 9)
theorem t141246_ok : checkTreeNode 11 72 11 [4,1,0,10,3,0,9,7,6,2] [] [] t141246 = true := by
  decide +kernel
def t141245 : CertTree := (.conflictDup 0 3 7 10)
theorem t141245_ok : checkTreeNode 11 72 11 [4,1,10,0,3,0,9,7,6,2] [] [] t141245 = true := by
  decide +kernel
def t141244 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t141244_ok : checkTreeNode 11 72 11 [4,1,0,0,3,0,9,7,6,2] [10] [] t141244 = true := by
  decide +kernel
def t141243 : CertTree := (.branch false t175799 [(2,t175800),(3,t175801)])
theorem t141243_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,10,7,6,2] [] [] t141243 = true := by
  dsimp only [t141243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175799_ok,t175800_ok,t175801_ok]
  decide +kernel
def t141242 : CertTree := (.conflictDup 3 5 7 9)
theorem t141242_ok : checkTreeNode 11 72 11 [4,1,0,10,3,9,0,7,6,2] [] [] t141242 = true := by
  decide +kernel
def t141241 : CertTree := (.conflictDup 0 3 7 10)
theorem t141241_ok : checkTreeNode 11 72 11 [4,1,10,0,3,9,0,7,6,2] [] [] t141241 = true := by
  decide +kernel
def t141240 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t141240_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,0,7,6,2] [10] [] t141240 = true := by
  decide +kernel
def t141239 : CertTree := (.branch false t175796 [(2,t175797),(5,t175798)])
theorem t141239_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,10,7,6,2] [] [] t141239 = true := by
  dsimp only [t141239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175796_ok,t175797_ok,t175798_ok]
  decide +kernel
def t141238 : CertTree := (.conflictDup 4 6 7 9)
theorem t141238_ok : checkTreeNode 11 72 11 [4,1,0,9,3,10,0,7,6,2] [] [] t141238 = true := by
  decide +kernel
def t141237 : CertTree := (.conflictDup 0 3 7 10)
theorem t141237_ok : checkTreeNode 11 72 11 [4,1,10,9,3,0,0,7,6,2] [] [] t141237 = true := by
  decide +kernel
def t141236 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t141236_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,0,7,6,2] [10] [] t141236 = true := by
  decide +kernel
def t141235 : CertTree := (.conflictDup 5 7 7 10)
theorem t141235_ok : checkTreeNode 11 72 11 [4,1,0,0,3,10,7,9,6,2] [] [] t141235 = true := by
  decide +kernel
def t141234 : CertTree := (.branch false t175793 [(2,t175794),(5,t175795)])
theorem t141234_ok : checkTreeNode 11 72 11 [4,1,0,10,3,0,7,9,6,2] [] [] t141234 = true := by
  dsimp only [t141234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175793_ok,t175794_ok,t175795_ok]
  decide +kernel
def t141233 : CertTree := (.conflictDup 0 3 7 9)
theorem t141233_ok : checkTreeNode 11 72 11 [4,1,10,0,3,0,7,9,6,2] [] [] t141233 = true := by
  decide +kernel
def t141232 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t141232_ok : checkTreeNode 11 72 11 [4,1,0,0,3,0,7,9,6,2] [10] [] t141232 = true := by
  decide +kernel
def t141231 : CertTree := (.conflictDup 5 7 7 9)
theorem t141231_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,7,10,6,2] [] [] t141231 = true := by
  decide +kernel
def t141230 : CertTree := (.branch false t175790 [(2,t175791),(7,t175792)])
theorem t141230_ok : checkTreeNode 11 72 11 [4,1,0,10,3,9,7,0,6,2] [] [] t141230 = true := by
  dsimp only [t141230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175790_ok,t175791_ok,t175792_ok]
  decide +kernel
def t141229 : CertTree := (.advance 1 3 t175789)
theorem t141229_ok : checkTreeNode 11 72 11 [4,1,10,0,3,9,7,0,6,2] [] [] t141229 = true := by
  dsimp only [t141229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175789_ok]
  decide +kernel
def t141228 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t141228_ok : checkTreeNode 11 72 11 [4,1,0,0,3,9,7,0,6,2] [10] [] t141228 = true := by
  decide +kernel
def t141227 : CertTree := (.branch false t175786 [(2,t175787),(5,t175788)])
theorem t141227_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,7,10,6,2] [] [] t141227 = true := by
  dsimp only [t141227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175786_ok,t175787_ok,t175788_ok]
  decide +kernel
def t141226 : CertTree := (.branch false t175783 [(2,t175784),(7,t175785)])
theorem t141226_ok : checkTreeNode 11 72 11 [4,1,0,9,3,10,7,0,6,2] [] [] t141226 = true := by
  dsimp only [t141226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175783_ok,t175784_ok,t175785_ok]
  decide +kernel
def t141225 : CertTree := (.advance 1 3 t175782)
theorem t141225_ok : checkTreeNode 11 72 11 [4,1,10,9,3,0,7,0,6,2] [] [] t141225 = true := by
  dsimp only [t141225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175782_ok]
  decide +kernel
def t141224 : CertTree := (.dual 9 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t141224_ok : checkTreeNode 11 72 11 [4,1,0,9,3,0,7,0,6,2] [10] [] t141224 = true := by
  decide +kernel
def t141223 : CertTree := (.branch false t175778 [(3,t175779),(5,t175780),(7,t175781)])
theorem t141223_ok : checkTreeNode 11 72 11 [4,1,9,0,3,0,7,0,6,2] [] [] t141223 = true := by
  dsimp only [t141223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175778_ok,t175779_ok,t175780_ok,t175781_ok]
  decide +kernel
def t141222 : CertTree := (.branch false t175774 [(2,t175775),(3,t175776),(6,t175777)])
theorem t141222_ok : checkTreeNode 11 72 11 [4,1,0,0,3,7,0,9,6,2] [] [] t141222 = true := by
  dsimp only [t141222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175774_ok,t175775_ok,t175776_ok,t175777_ok]
  decide +kernel
def t141221 : CertTree := (.branch false t175770 [(2,t175771),(3,t175772),(7,t175773)])
theorem t141221_ok : checkTreeNode 11 72 11 [4,1,0,0,3,7,9,0,6,2] [] [] t141221 = true := by
  dsimp only [t141221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175770_ok,t175771_ok,t175772_ok,t175773_ok]
  decide +kernel
def t141220 : CertTree := (.branch false t175766 [(2,t175767),(6,t175768),(7,t175769)])
theorem t141220_ok : checkTreeNode 11 72 11 [4,1,0,9,3,7,0,0,6,2] [] [] t141220 = true := by
  dsimp only [t141220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175766_ok,t175767_ok,t175768_ok,t175769_ok]
  decide +kernel
def t141219 : CertTree := (.branch false t175762 [(2,t175763),(5,t175764),(6,t175765)])
theorem t141219_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,0,9,6,2] [] [] t141219 = true := by
  dsimp only [t141219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175762_ok,t175763_ok,t175764_ok,t175765_ok]
  decide +kernel
def t141218 : CertTree := (.branch false t175758 [(2,t175759),(5,t175760),(7,t175761)])
theorem t141218_ok : checkTreeNode 11 72 11 [4,1,0,7,3,0,9,0,6,2] [] [] t141218 = true := by
  dsimp only [t141218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175758_ok,t175759_ok,t175760_ok,t175761_ok]
  decide +kernel
def t141217 : CertTree := (.branch false t175754 [(2,t175755),(6,t175756),(7,t175757)])
theorem t141217_ok : checkTreeNode 11 72 11 [4,1,0,7,3,9,0,0,6,2] [] [] t141217 = true := by
  dsimp only [t141217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175754_ok,t175755_ok,t175756_ok,t175757_ok]
  decide +kernel
def t102059 : CertTree := (.branch false t141461 [(2,t141462),(4,t141463),(6,t141464)])
theorem t102059_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,0,8,7,2] [] [] t102059 = true := by
  dsimp only [t102059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141461_ok,t141462_ok,t141463_ok,t141464_ok]
  decide +kernel
def t102058 : CertTree := (.branch false t141457 [(2,t141458),(4,t141459),(7,t141460)])
theorem t102058_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,8,0,7,2] [] [] t102058 = true := by
  dsimp only [t102058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141457_ok,t141458_ok,t141459_ok,t141460_ok]
  decide +kernel
def t102057 : CertTree := (.branch false t141453 [(2,t141454),(6,t141455),(7,t141456)])
theorem t102057_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,0,0,7,2] [] [] t102057 = true := by
  dsimp only [t102057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141453_ok,t141454_ok,t141455_ok,t141456_ok]
  decide +kernel
def t102056 : CertTree := (.advance 8 10 t141452)
theorem t102056_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,9,7,8,2] [] [] t102056 = true := by
  dsimp only [t102056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141452_ok]
  decide +kernel
def t102055 : CertTree := (.conflictDup 3 5 7 9)
theorem t102055_ok : checkTreeNode 11 72 10 [4,1,0,6,9,3,0,7,8,2] [] [] t102055 = true := by
  decide +kernel
def t102054 : CertTree := (.conflictDup 1 3 8 10)
theorem t102054_ok : checkTreeNode 11 72 10 [4,1,9,6,0,3,0,7,8,2] [] [] t102054 = true := by
  decide +kernel
def t102053 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t102053_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,0,7,8,2] [9] [] t102053 = true := by
  decide +kernel
def t102052 : CertTree := (.conflictDup 5 7 8 10)
theorem t102052_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,8,7,9,2] [] [] t102052 = true := by
  decide +kernel
def t102051 : CertTree := (.conflictDup 3 5 6 8)
theorem t102051_ok : checkTreeNode 11 72 10 [4,1,0,6,9,3,8,7,0,2] [] [] t102051 = true := by
  decide +kernel
def t102050 : CertTree := (.conflictDup 2 4 6 8)
theorem t102050_ok : checkTreeNode 11 72 10 [4,1,9,6,0,3,8,7,0,2] [] [] t102050 = true := by
  decide +kernel
def t102049 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102049_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,8,7,0,2] [9] [] t102049 = true := by
  decide +kernel
def t102048 : CertTree := (.conflictDup 4 6 8 10)
theorem t102048_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,0,7,9,2] [] [] t102048 = true := by
  decide +kernel
def t102047 : CertTree := (.branch false t141449 [(2,t141450),(8,t141451)])
theorem t102047_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,9,7,0,2] [] [] t102047 = true := by
  dsimp only [t102047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141449_ok,t141450_ok,t141451_ok]
  decide +kernel
def t102046 : CertTree := (.conflictDup 0 3 3 5)
theorem t102046_ok : checkTreeNode 11 72 10 [4,1,9,6,8,3,0,7,0,2] [] [] t102046 = true := by
  decide +kernel
def t102045 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102045_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,0,7,0,2] [9] [] t102045 = true := by
  decide +kernel
def t102044 : CertTree := (.advance 5 7 t141448)
theorem t102044_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,7,8,9,2] [] [] t102044 = true := by
  dsimp only [t102044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141448_ok]
  decide +kernel
def t102043 : CertTree := (.conflictDup 3 5 6 8)
theorem t102043_ok : checkTreeNode 11 72 10 [4,1,0,6,9,3,7,8,0,2] [] [] t102043 = true := by
  decide +kernel
def t102042 : CertTree := (.conflictDup 2 4 6 8)
theorem t102042_ok : checkTreeNode 11 72 10 [4,1,9,6,0,3,7,8,0,2] [] [] t102042 = true := by
  decide +kernel
def t102041 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102041_ok : checkTreeNode 11 72 10 [4,1,0,6,0,3,7,8,0,2] [9] [] t102041 = true := by
  decide +kernel
def t102040 : CertTree := (.conflictDup 4 6 8 10)
theorem t102040_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,7,0,9,2] [] [] t102040 = true := by
  decide +kernel
def t102039 : CertTree := (.advance 5 7 t141447)
theorem t102039_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,7,9,0,2] [] [] t102039 = true := by
  dsimp only [t102039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141447_ok]
  decide +kernel
def t102038 : CertTree := (.conflictDup 1 3 5 7)
theorem t102038_ok : checkTreeNode 11 72 10 [4,1,9,6,8,3,7,0,0,2] [] [] t102038 = true := by
  decide +kernel
def t102037 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102037_ok : checkTreeNode 11 72 10 [4,1,0,6,8,3,7,0,0,2] [9] [] t102037 = true := by
  decide +kernel
def t102036 : CertTree := (.advance 4 6 t141446)
theorem t102036_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,0,8,9,2] [] [] t102036 = true := by
  dsimp only [t102036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141446_ok]
  decide +kernel
def t102035 : CertTree := (.advance 4 6 t141445)
theorem t102035_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,9,8,0,2] [] [] t102035 = true := by
  dsimp only [t102035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141445_ok]
  decide +kernel
def t102034 : CertTree := (.conflictDup 1 3 4 6)
theorem t102034_ok : checkTreeNode 11 72 10 [4,1,9,6,7,3,0,8,0,2] [] [] t102034 = true := by
  decide +kernel
def t102033 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102033_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,0,8,0,2] [9] [] t102033 = true := by
  decide +kernel
def t102032 : CertTree := (.conflictDup 5 7 8 10)
theorem t102032_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,8,0,9,2] [] [] t102032 = true := by
  decide +kernel
def t102031 : CertTree := (.advance 4 6 t141444)
theorem t102031_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,8,9,0,2] [] [] t102031 = true := by
  dsimp only [t102031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141444_ok]
  decide +kernel
def t102030 : CertTree := (.conflictDup 1 3 4 6)
theorem t102030_ok : checkTreeNode 11 72 10 [4,1,9,6,7,3,8,0,0,2] [] [] t102030 = true := by
  decide +kernel
def t102029 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t102029_ok : checkTreeNode 11 72 10 [4,1,0,6,7,3,8,0,0,2] [9] [] t102029 = true := by
  decide +kernel
def t102028 : CertTree := (.conflictDup 0 3 8 10)
theorem t102028_ok : checkTreeNode 11 72 10 [4,1,6,0,0,3,0,8,9,2] [] [] t102028 = true := by
  decide +kernel
def t102027 : CertTree := (.branch false t141440 [(3,t141441),(4,t141442),(8,t141443)])
theorem t102027_ok : checkTreeNode 11 72 10 [4,1,6,0,0,3,9,8,0,2] [] [] t102027 = true := by
  dsimp only [t102027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141440_ok,t141441_ok,t141442_ok,t141443_ok]
  decide +kernel
def t102026 : CertTree := (.branch false t141436 [(3,t141437),(6,t141438),(8,t141439)])
theorem t102026_ok : checkTreeNode 11 72 10 [4,1,6,0,9,3,0,8,0,2] [] [] t102026 = true := by
  dsimp only [t102026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141436_ok,t141437_ok,t141438_ok,t141439_ok]
  decide +kernel
def t102025 : CertTree := (.branch false t141432 [(4,t141433),(6,t141434),(8,t141435)])
theorem t102025_ok : checkTreeNode 11 72 10 [4,1,6,9,0,3,0,8,0,2] [] [] t102025 = true := by
  dsimp only [t102025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141432_ok,t141433_ok,t141434_ok,t141435_ok]
  decide +kernel
def t102024 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t102024_ok : checkTreeNode 11 72 10 [4,1,6,0,0,3,0,8,0,2] [9] [] t102024 = true := by
  decide +kernel
def t101865 : CertTree := (.branch false t141244 [(2,t141245),(3,t141246),(5,t141247)])
theorem t101865_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,9,7,6,2] [] [] t101865 = true := by
  dsimp only [t101865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141244_ok,t141245_ok,t141246_ok,t141247_ok]
  decide +kernel
def t101864 : CertTree := (.branch false t141240 [(2,t141241),(3,t141242),(6,t141243)])
theorem t101864_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,0,7,6,2] [] [] t101864 = true := by
  dsimp only [t101864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141240_ok,t141241_ok,t141242_ok,t141243_ok]
  decide +kernel
def t101863 : CertTree := (.branch false t141236 [(2,t141237),(5,t141238),(6,t141239)])
theorem t101863_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,0,7,6,2] [] [] t101863 = true := by
  dsimp only [t101863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141236_ok,t141237_ok,t141238_ok,t141239_ok]
  decide +kernel
def t101862 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t101862_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,0,7,6,2] [] [] t101862 = true := by
  decide +kernel
def t101861 : CertTree := (.dual 3 [(1,p 0x1e78c628b1c318818c2)] [])
theorem t101861_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,0,7,6,2] [9] [] t101861 = true := by
  decide +kernel
def t101860 : CertTree := (.branch false t141232 [(2,t141233),(3,t141234),(5,t141235)])
theorem t101860_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,7,9,6,2] [] [] t101860 = true := by
  dsimp only [t101860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141232_ok,t141233_ok,t141234_ok,t141235_ok]
  decide +kernel
def t101859 : CertTree := (.branch false t141228 [(2,t141229),(3,t141230),(7,t141231)])
theorem t101859_ok : checkTreeNode 11 72 10 [4,1,0,0,3,9,7,0,6,2] [] [] t101859 = true := by
  dsimp only [t101859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141228_ok,t141229_ok,t141230_ok,t141231_ok]
  decide +kernel
def t101858 : CertTree := (.branch false t141224 [(2,t141225),(5,t141226),(7,t141227)])
theorem t101858_ok : checkTreeNode 11 72 10 [4,1,0,9,3,0,7,0,6,2] [] [] t101858 = true := by
  dsimp only [t101858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141224_ok,t141225_ok,t141226_ok,t141227_ok]
  decide +kernel
def t101857 : CertTree := (.advance 1 3 t141223)
theorem t101857_ok : checkTreeNode 11 72 10 [4,1,9,0,3,0,7,0,6,2] [] [] t101857 = true := by
  dsimp only [t101857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141223_ok]
  decide +kernel
def t101856 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x54841c78e628b1c318818c2)] [])
theorem t101856_ok : checkTreeNode 11 72 10 [4,1,0,0,3,0,7,0,6,2] [9] [] t101856 = true := by
  decide +kernel
def t101855 : CertTree := (.advance 4 6 t141222)
theorem t101855_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,0,9,6,2] [] [] t101855 = true := by
  dsimp only [t101855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141222_ok]
  decide +kernel
def t101854 : CertTree := (.advance 4 6 t141221)
theorem t101854_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,9,0,6,2] [] [] t101854 = true := by
  dsimp only [t101854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141221_ok]
  decide +kernel
def t101853 : CertTree := (.advance 4 6 t141220)
theorem t101853_ok : checkTreeNode 11 72 10 [4,1,0,9,3,7,0,0,6,2] [] [] t101853 = true := by
  dsimp only [t101853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141220_ok]
  decide +kernel
def t101852 : CertTree := (.conflictDup 1 3 4 6)
theorem t101852_ok : checkTreeNode 11 72 10 [4,1,9,0,3,7,0,0,6,2] [] [] t101852 = true := by
  decide +kernel
def t101851 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t101851_ok : checkTreeNode 11 72 10 [4,1,0,0,3,7,0,0,6,2] [9] [] t101851 = true := by
  decide +kernel
def t101850 : CertTree := (.advance 3 5 t141219)
theorem t101850_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,0,9,6,2] [] [] t101850 = true := by
  dsimp only [t101850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141219_ok]
  decide +kernel
def t101849 : CertTree := (.advance 3 5 t141218)
theorem t101849_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,9,0,6,2] [] [] t101849 = true := by
  dsimp only [t101849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141218_ok]
  decide +kernel
def t101848 : CertTree := (.advance 3 5 t141217)
theorem t101848_ok : checkTreeNode 11 72 10 [4,1,0,7,3,9,0,0,6,2] [] [] t101848 = true := by
  dsimp only [t101848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141217_ok]
  decide +kernel
def t101847 : CertTree := (.conflictDup 1 3 3 5)
theorem t101847_ok : checkTreeNode 11 72 10 [4,1,9,7,3,0,0,0,6,2] [] [] t101847 = true := by
  decide +kernel
def t101846 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t101846_ok : checkTreeNode 11 72 10 [4,1,0,7,3,0,0,0,6,2] [9] [] t101846 = true := by
  decide +kernel
def t63022 : CertTree := (.advance 8 10 t102059)
theorem t63022_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,8,7,2] [] [] t63022 = true := by
  dsimp only [t63022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102059_ok]
  decide +kernel
def t63021 : CertTree := (.advance 8 10 t102058)
theorem t63021_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,8,0,7,2] [] [] t63021 = true := by
  dsimp only [t63021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102058_ok]
  decide +kernel
def t63020 : CertTree := (.advance 8 10 t102057)
theorem t63020_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,0,0,7,2] [] [] t63020 = true := by
  dsimp only [t63020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102057_ok]
  decide +kernel
def t63019 : CertTree := (.conflictDup 1 3 8 10)
theorem t63019_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,0,0,7,2] [] [] t63019 = true := by
  decide +kernel
def t63018 : CertTree := (.dual 6 [(1,p 0x55320e61e314824418820c2)] [])
theorem t63018_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,0,7,2] [8] [] t63018 = true := by
  decide +kernel
def t63017 : CertTree := (.branch false t102053 [(2,t102054),(4,t102055),(6,t102056)])
theorem t63017_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,7,8,2] [] [] t63017 = true := by
  dsimp only [t63017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102053_ok,t102054_ok,t102055_ok,t102056_ok]
  decide +kernel
def t63016 : CertTree := (.branch false t102049 [(2,t102050),(4,t102051),(8,t102052)])
theorem t63016_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,8,7,0,2] [] [] t63016 = true := by
  dsimp only [t63016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102049_ok,t102050_ok,t102051_ok,t102052_ok]
  decide +kernel
def t63015 : CertTree := (.branch false t102045 [(2,t102046),(6,t102047),(8,t102048)])
theorem t63015_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,0,7,0,2] [] [] t63015 = true := by
  dsimp only [t63015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102045_ok,t102046_ok,t102047_ok,t102048_ok]
  decide +kernel
def t63014 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t63014_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,0,7,0,2] [] [] t63014 = true := by
  decide +kernel
def t63013 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t63013_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,0,7,0,2] [8] [] t63013 = true := by
  decide +kernel
def t63012 : CertTree := (.conflictDup 5 7 8 10)
theorem t63012_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,0,8,2] [] [] t63012 = true := by
  decide +kernel
def t63011 : CertTree := (.branch false t102041 [(2,t102042),(4,t102043),(8,t102044)])
theorem t63011_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,8,0,2] [] [] t63011 = true := by
  dsimp only [t63011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102041_ok,t102042_ok,t102043_ok,t102044_ok]
  decide +kernel
def t63010 : CertTree := (.branch false t102037 [(2,t102038),(7,t102039),(8,t102040)])
theorem t63010_ok : checkTreeNode 11 72 9 [4,1,0,6,8,3,7,0,0,2] [] [] t63010 = true := by
  dsimp only [t63010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102037_ok,t102038_ok,t102039_ok,t102040_ok]
  decide +kernel
def t63009 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t63009_ok : checkTreeNode 11 72 9 [4,1,8,6,0,3,7,0,0,2] [] [] t63009 = true := by
  decide +kernel
def t63008 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t63008_ok : checkTreeNode 11 72 9 [4,1,0,6,0,3,7,0,0,2] [8] [] t63008 = true := by
  decide +kernel
def t63007 : CertTree := (.conflictDup 4 6 8 10)
theorem t63007_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,0,8,2] [] [] t63007 = true := by
  decide +kernel
def t63006 : CertTree := (.branch false t102033 [(2,t102034),(6,t102035),(8,t102036)])
theorem t63006_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,8,0,2] [] [] t63006 = true := by
  dsimp only [t63006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102033_ok,t102034_ok,t102035_ok,t102036_ok]
  decide +kernel
def t63005 : CertTree := (.branch false t102029 [(2,t102030),(7,t102031),(8,t102032)])
theorem t63005_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,8,0,0,2] [] [] t63005 = true := by
  dsimp only [t63005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102029_ok,t102030_ok,t102031_ok,t102032_ok]
  decide +kernel
def t63004 : CertTree := (.conflictDup 0 3 3 5)
theorem t63004_ok : checkTreeNode 11 72 9 [4,1,8,6,7,3,0,0,0,2] [] [] t63004 = true := by
  decide +kernel
def t63003 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t63003_ok : checkTreeNode 11 72 9 [4,1,0,6,7,3,0,0,0,2] [8] [] t63003 = true := by
  decide +kernel
def t63002 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t63002_ok : checkTreeNode 11 72 9 [4,1,6,0,0,3,0,0,8,2] [] [] t63002 = true := by
  decide +kernel
def t63001 : CertTree := (.branch false t102024 [(3,t102025),(4,t102026),(6,t102027),(8,t102028)])
theorem t63001_ok : checkTreeNode 11 72 9 [4,1,6,0,0,3,0,8,0,2] [] [] t63001 = true := by
  dsimp only [t63001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102024_ok,t102025_ok,t102026_ok,t102027_ok,t102028_ok]
  decide +kernel
def t63000 : CertTree := (.conflictDup 0 3 5 7)
theorem t63000_ok : checkTreeNode 11 72 9 [4,1,6,0,0,3,8,0,0,2] [] [] t63000 = true := by
  decide +kernel
def t62999 : CertTree := (.conflictDup 0 3 4 6)
theorem t62999_ok : checkTreeNode 11 72 9 [4,1,6,0,8,3,0,0,0,2] [] [] t62999 = true := by
  decide +kernel
def t62998 : CertTree := (.dual 10000 [(1053,p 0x155511ce61a2948),(526,p 0x154d11ce61a2948),(1053,p 0x154511ce61a2948),(526,p 0x1544f1ce61a2948),(526,p 0x5513c7398294a)] [])
theorem t62998_ok : checkTreeNode 11 72 9 [4,1,6,8,0,3,0,0,0,2] [] [] t62998 = true := by
  decide +kernel
def t62997 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t62997_ok : checkTreeNode 11 72 9 [4,1,6,0,0,3,0,0,0,2] [8] [] t62997 = true := by
  decide +kernel
def t62896 : CertTree := (.branch false t101861 [(2,t101862),(3,t101863),(5,t101864),(6,t101865)])
theorem t62896_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,0,7,6,2] [] [] t62896 = true := by
  dsimp only [t62896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101861_ok,t101862_ok,t101863_ok,t101864_ok,t101865_ok]
  decide +kernel
def t62895 : CertTree := (.branch false t101856 [(2,t101857),(3,t101858),(5,t101859),(7,t101860)])
theorem t62895_ok : checkTreeNode 11 72 9 [4,1,0,0,3,0,7,0,6,2] [] [] t62895 = true := by
  dsimp only [t62895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101856_ok,t101857_ok,t101858_ok,t101859_ok,t101860_ok]
  decide +kernel
def t62894 : CertTree := (.branch false t101851 [(2,t101852),(3,t101853),(6,t101854),(7,t101855)])
theorem t62894_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,0,6,2] [] [] t62894 = true := by
  dsimp only [t62894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101851_ok,t101852_ok,t101853_ok,t101854_ok,t101855_ok]
  decide +kernel
def t62893 : CertTree := (.branch false t101846 [(2,t101847),(5,t101848),(6,t101849),(7,t101850)])
theorem t62893_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,0,6,2] [] [] t62893 = true := by
  dsimp only [t62893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101846_ok,t101847_ok,t101848_ok,t101849_ok,t101850_ok]
  decide +kernel
def t32168 : CertTree := (.branch false t63018 [(2,t63019),(4,t63020),(6,t63021),(7,t63022)])
theorem t32168_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,0,7,2] [] [] t32168 = true := by
  dsimp only [t32168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63018_ok,t63019_ok,t63020_ok,t63021_ok,t63022_ok]
  decide +kernel
def t32167 : CertTree := (.branch false t63013 [(2,t63014),(4,t63015),(6,t63016),(8,t63017)])
theorem t32167_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,7,0,2] [] [] t32167 = true := by
  dsimp only [t32167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63013_ok,t63014_ok,t63015_ok,t63016_ok,t63017_ok]
  decide +kernel
def t32166 : CertTree := (.branch false t63008 [(2,t63009),(4,t63010),(7,t63011),(8,t63012)])
theorem t32166_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,7,0,0,2] [] [] t32166 = true := by
  dsimp only [t32166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63008_ok,t63009_ok,t63010_ok,t63011_ok,t63012_ok]
  decide +kernel
def t32165 : CertTree := (.branch false t63003 [(2,t63004),(6,t63005),(7,t63006),(8,t63007)])
theorem t32165_ok : checkTreeNode 11 72 8 [4,1,0,6,7,3,0,0,0,2] [] [] t32165 = true := by
  dsimp only [t32165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63003_ok,t63004_ok,t63005_ok,t63006_ok,t63007_ok]
  decide +kernel
def t32164 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t32164_ok : checkTreeNode 11 72 8 [4,1,7,6,0,3,0,0,0,2] [] [] t32164 = true := by
  decide +kernel
def t32163 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t32163_ok : checkTreeNode 11 72 8 [4,1,0,6,0,3,0,0,0,2] [7] [] t32163 = true := by
  decide +kernel
def t32162 : CertTree := (.branch false t62997 [(3,t62998),(4,t62999),(6,t63000),(7,t63001),(8,t63002)])
theorem t32162_ok : checkTreeNode 11 72 8 [4,1,6,0,0,3,0,0,0,2] [] [] t32162 = true := by
  dsimp only [t32162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62997_ok,t62998_ok,t62999_ok,t63000_ok,t63001_ok,t63002_ok]
  decide +kernel
def t32093 : CertTree := (.advance 8 10 t62896)
theorem t32093_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,7,6,2] [] [] t32093 = true := by
  dsimp only [t32093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62896_ok]
  decide +kernel
def t32092 : CertTree := (.advance 8 10 t62895)
theorem t32092_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,7,0,6,2] [] [] t32092 = true := by
  dsimp only [t32092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62895_ok]
  decide +kernel
def t32091 : CertTree := (.advance 8 10 t62894)
theorem t32091_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,0,0,6,2] [] [] t32091 = true := by
  dsimp only [t32091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62894_ok]
  decide +kernel
def t32090 : CertTree := (.advance 8 10 t62893)
theorem t32090_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,0,0,6,2] [] [] t32090 = true := by
  dsimp only [t32090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62893_ok]
  decide +kernel
def t32089 : CertTree := (.conflictDup 1 3 8 10)
theorem t32089_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,0,0,6,2] [] [] t32089 = true := by
  decide +kernel
def t32088 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t32088_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,0,6,2] [7] [] t32088 = true := by
  decide +kernel
def t13553 : CertTree := (.branch false t32163 [(2,t32164),(4,t32165),(6,t32166),(7,t32167),(8,t32168)])
theorem t13553_ok : checkTreeNode 11 72 7 [4,1,0,6,0,3,0,0,0,2] [] [] t13553 = true := by
  dsimp only [t13553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32163_ok,t32164_ok,t32165_ok,t32166_ok,t32167_ok,t32168_ok]
  decide +kernel
def t13552 : CertTree := (.advance 1 3 t32162)
theorem t13552_ok : checkTreeNode 11 72 7 [4,1,6,0,0,3,0,0,0,2] [] [] t13552 = true := by
  dsimp only [t13552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32162_ok]
  decide +kernel
def t13551 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t13551_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,0,0,2] [6] [] t13551 = true := by
  decide +kernel
def t13486 : CertTree := (.branch false t32088 [(2,t32089),(3,t32090),(5,t32091),(6,t32092),(7,t32093)])
theorem t13486_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,0,6,2] [] [] t13486 = true := by
  dsimp only [t13486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32088_ok,t32089_ok,t32090_ok,t32091_ok,t32092_ok,t32093_ok]
  decide +kernel
end Pure11L72
