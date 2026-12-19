import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185128 : CertTree := (.conflictDup 4 6 8 10)
theorem t185128_ok : checkTreeNode 12 85 13 [2,5,0,1,10,8,0,4,12,6,3] [] [] t185128 = true := by
  decide +kernel
def t185127 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t185127_ok : checkTreeNode 12 85 13 [2,5,0,1,10,8,12,4,0,6,3] [] [] t185127 = true := by
  decide +kernel
def t185126 : CertTree := (.conflictDup 1 4 4 6)
theorem t185126_ok : checkTreeNode 12 85 13 [2,5,12,1,10,8,0,4,0,6,3] [] [] t185126 = true := by
  decide +kernel
def t185125 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185125_ok : checkTreeNode 12 85 13 [2,5,0,1,10,8,0,4,0,6,3] [12] [] t185125 = true := by
  decide +kernel
def t185124 : CertTree := (.conflictDup 6 8 8 10)
theorem t185124_ok : checkTreeNode 12 85 13 [2,7,0,1,0,6,4,12,11,5,3] [] [] t185124 = true := by
  decide +kernel
def t185123 : CertTree := (.conflictDup 3 6 8 11)
theorem t185123_ok : checkTreeNode 12 85 13 [2,7,0,1,12,6,4,0,11,5,3] [] [] t185123 = true := by
  decide +kernel
def t185122 : CertTree := (.conflictDup 1 3 8 11)
theorem t185122_ok : checkTreeNode 12 85 13 [2,7,12,1,0,6,4,0,11,5,3] [] [] t185122 = true := by
  decide +kernel
def t185121 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185121_ok : checkTreeNode 12 85 13 [2,7,0,1,0,6,4,0,11,5,3] [12] [] t185121 = true := by
  decide +kernel
def t185120 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t185120_ok : checkTreeNode 12 85 13 [2,7,0,1,0,6,4,11,12,5,3] [] [] t185120 = true := by
  decide +kernel
def t185119 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t185119_ok : checkTreeNode 12 85 13 [2,7,0,1,12,6,4,11,0,5,3] [] [] t185119 = true := by
  decide +kernel
def t185118 : CertTree := (.conflictDup 0 3 5 8)
theorem t185118_ok : checkTreeNode 12 85 13 [2,7,12,1,0,6,4,11,0,5,3] [] [] t185118 = true := by
  decide +kernel
def t185117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185117_ok : checkTreeNode 12 85 13 [2,7,0,1,0,6,4,11,0,5,3] [12] [] t185117 = true := by
  decide +kernel
def t156207 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156207_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,10,4,11,6,3] [] [] t156207 = true := by
  decide +kernel
def t156206 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t156206_ok : checkTreeNode 12 85 12 [2,5,0,1,11,8,10,4,0,6,3] [] [] t156206 = true := by
  decide +kernel
def t156205 : CertTree := (.conflictDup 0 3 5 7)
theorem t156205_ok : checkTreeNode 12 85 12 [2,5,11,1,0,8,10,4,0,6,3] [] [] t156205 = true := by
  decide +kernel
def t156204 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156204_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,10,4,0,6,3] [11] [] t156204 = true := by
  decide +kernel
def t156203 : CertTree := (.branch false t185125 [(2,t185126),(6,t185127),(8,t185128)])
theorem t156203_ok : checkTreeNode 12 85 12 [2,5,0,1,10,8,0,4,0,6,3] [] [] t156203 = true := by
  dsimp only [t156203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185125_ok,t185126_ok,t185127_ok,t185128_ok]
  decide +kernel
def t156202 : CertTree := (.branch false t185121 [(2,t185122),(4,t185123),(7,t185124)])
theorem t156202_ok : checkTreeNode 12 85 12 [2,7,0,1,0,6,4,0,11,5,3] [] [] t156202 = true := by
  dsimp only [t156202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185121_ok,t185122_ok,t185123_ok,t185124_ok]
  decide +kernel
def t156201 : CertTree := (.branch false t185117 [(2,t185118),(4,t185119),(8,t185120)])
theorem t156201_ok : checkTreeNode 12 85 12 [2,7,0,1,0,6,4,11,0,5,3] [] [] t156201 = true := by
  dsimp only [t156201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185117_ok,t185118_ok,t185119_ok,t185120_ok]
  decide +kernel
def t156200 : CertTree := (.dual 9996 [(208,p 0x5d72d0712830841442083c718838c2),(625,p 0x5d72d0712830841442083c518828c2)] [])
theorem t156200_ok : checkTreeNode 12 85 12 [2,7,0,1,11,6,4,0,0,5,3] [] [] t156200 = true := by
  decide +kernel
def t156199 : CertTree := (.dual 10003 [(1429,p 0x174c941c420c3c72902946),(2857,p 0x264210)] [])
theorem t156199_ok : checkTreeNode 12 85 12 [2,7,11,1,0,6,4,0,0,5,3] [] [] t156199 = true := by
  decide +kernel
def t156198 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156198_ok : checkTreeNode 12 85 12 [2,7,0,1,0,6,4,0,0,5,3] [11] [] t156198 = true := by
  decide +kernel
def t156197 : CertTree := (.conflictDup 6 8 8 11)
theorem t156197_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,4,11,5,7,3] [] [] t156197 = true := by
  decide +kernel
def t156196 : CertTree := (.conflictDup 3 5 8 10)
theorem t156196_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,4,0,5,7,3] [] [] t156196 = true := by
  decide +kernel
def t156195 : CertTree := (.conflictDup 2 4 8 10)
theorem t156195_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,4,0,5,7,3] [] [] t156195 = true := by
  decide +kernel
def t156194 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156194_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,4,0,5,7,3] [11] [] t156194 = true := by
  decide +kernel
def t156193 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156193_ok : checkTreeNode 12 85 12 [2,5,0,1,0,10,4,8,11,6,3] [] [] t156193 = true := by
  decide +kernel
def t156192 : CertTree := (.conflictDup 3 5 6 8)
theorem t156192_ok : checkTreeNode 12 85 12 [2,5,0,1,11,10,4,8,0,6,3] [] [] t156192 = true := by
  decide +kernel
def t156191 : CertTree := (.conflictDup 2 4 6 8)
theorem t156191_ok : checkTreeNode 12 85 12 [2,5,11,1,0,10,4,8,0,6,3] [] [] t156191 = true := by
  decide +kernel
def t156190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156190_ok : checkTreeNode 12 85 12 [2,5,0,1,0,10,4,8,0,6,3] [11] [] t156190 = true := by
  decide +kernel
def t156189 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156189_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,4,11,10,6,3] [] [] t156189 = true := by
  decide +kernel
def t156188 : CertTree := (.conflictDup 4 6 8 11)
theorem t156188_ok : checkTreeNode 12 85 12 [2,5,0,1,11,8,4,0,10,6,3] [] [] t156188 = true := by
  decide +kernel
def t156187 : CertTree := (.conflictDup 0 4 8 11)
theorem t156187_ok : checkTreeNode 12 85 12 [2,5,11,1,0,8,4,0,10,6,3] [] [] t156187 = true := by
  decide +kernel
def t156186 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156186_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,4,0,10,6,3] [11] [] t156186 = true := by
  decide +kernel
def t156185 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156185_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,4,10,11,6,3] [] [] t156185 = true := by
  decide +kernel
def t156184 : CertTree := (.conflictDup 3 5 5 7)
theorem t156184_ok : checkTreeNode 12 85 12 [2,5,0,1,11,8,4,10,0,6,3] [] [] t156184 = true := by
  decide +kernel
def t156183 : CertTree := (.conflictDup 2 4 5 7)
theorem t156183_ok : checkTreeNode 12 85 12 [2,5,11,1,0,8,4,10,0,6,3] [] [] t156183 = true := by
  decide +kernel
def t156182 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156182_ok : checkTreeNode 12 85 12 [2,5,0,1,0,8,4,10,0,6,3] [11] [] t156182 = true := by
  decide +kernel
def t116297 : CertTree := (.dual 10002 [(357,p 0x1728e622414834518828c2),(1072,p 0x1320e61a314824418820c2)] [])
theorem t116297_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,0,4,10,6,3] [] [] t116297 = true := by
  decide +kernel
def t116296 : CertTree := (.branch false t156204 [(2,t156205),(4,t156206),(8,t156207)])
theorem t116296_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,10,4,0,6,3] [] [] t116296 = true := by
  dsimp only [t116296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156204_ok,t156205_ok,t156206_ok,t156207_ok]
  decide +kernel
def t116295 : CertTree := (.advance 3 5 t156203)
theorem t116295_ok : checkTreeNode 12 85 11 [2,5,0,1,10,8,0,4,0,6,3] [] [] t116295 = true := by
  dsimp only [t116295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156203_ok]
  decide +kernel
def t116294 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116294_ok : checkTreeNode 12 85 11 [2,5,10,1,0,8,0,4,0,6,3] [] [] t116294 = true := by
  decide +kernel
def t116293 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116293_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,0,4,0,6,3] [10] [] t116293 = true := by
  decide +kernel
def t116292 : CertTree := (.branch false t156198 [(2,t156199),(4,t156200),(7,t156201),(8,t156202)])
theorem t116292_ok : checkTreeNode 12 85 11 [2,7,0,1,0,6,4,0,0,5,3] [] [] t116292 = true := by
  dsimp only [t116292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156198_ok,t156199_ok,t156200_ok,t156201_ok,t156202_ok]
  decide +kernel
def t116291 : CertTree := (.branch false t156194 [(2,t156195),(4,t156196),(7,t156197)])
theorem t116291_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,4,0,5,7,3] [] [] t116291 = true := by
  dsimp only [t116291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156194_ok,t156195_ok,t156196_ok,t156197_ok]
  decide +kernel
def t116290 : CertTree := (.conflictDup 6 8 8 10)
theorem t116290_ok : checkTreeNode 12 85 11 [2,5,0,1,0,0,4,10,8,6,3] [] [] t116290 = true := by
  decide +kernel
def t116289 : CertTree := (.conflictDup 5 7 8 10)
theorem t116289_ok : checkTreeNode 12 85 11 [2,5,0,1,0,10,4,0,8,6,3] [] [] t116289 = true := by
  decide +kernel
def t116288 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c518828c2),(2,p 0x318c)] [])
theorem t116288_ok : checkTreeNode 12 85 11 [2,5,0,1,10,0,4,0,8,6,3] [] [] t116288 = true := by
  decide +kernel
def t116287 : CertTree := (.conflictDup 0 3 8 11)
theorem t116287_ok : checkTreeNode 12 85 11 [2,5,10,1,0,0,4,0,8,6,3] [] [] t116287 = true := by
  decide +kernel
def t116286 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116286_ok : checkTreeNode 12 85 11 [2,5,0,1,0,0,4,0,8,6,3] [10] [] t116286 = true := by
  decide +kernel
def t116285 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t116285_ok : checkTreeNode 12 85 11 [2,5,0,1,0,0,4,8,10,6,3] [] [] t116285 = true := by
  decide +kernel
def t116284 : CertTree := (.branch false t156190 [(2,t156191),(4,t156192),(8,t156193)])
theorem t116284_ok : checkTreeNode 12 85 11 [2,5,0,1,0,10,4,8,0,6,3] [] [] t116284 = true := by
  dsimp only [t116284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156190_ok,t156191_ok,t156192_ok,t156193_ok]
  decide +kernel
def t116283 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116283_ok : checkTreeNode 12 85 11 [2,5,0,1,10,0,4,8,0,6,3] [] [] t116283 = true := by
  decide +kernel
def t116282 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t116282_ok : checkTreeNode 12 85 11 [2,5,10,1,0,0,4,8,0,6,3] [] [] t116282 = true := by
  decide +kernel
def t116281 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116281_ok : checkTreeNode 12 85 11 [2,5,0,1,0,0,4,8,0,6,3] [10] [] t116281 = true := by
  decide +kernel
def t116280 : CertTree := (.branch false t156186 [(2,t156187),(4,t156188),(7,t156189)])
theorem t116280_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,4,0,10,6,3] [] [] t116280 = true := by
  dsimp only [t116280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156186_ok,t156187_ok,t156188_ok,t156189_ok]
  decide +kernel
def t116279 : CertTree := (.branch false t156182 [(2,t156183),(4,t156184),(8,t156185)])
theorem t116279_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,4,10,0,6,3] [] [] t116279 = true := by
  dsimp only [t116279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156182_ok,t156183_ok,t156184_ok,t156185_ok]
  decide +kernel
def t116278 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t116278_ok : checkTreeNode 12 85 11 [2,5,0,1,10,8,4,0,0,6,3] [] [] t116278 = true := by
  decide +kernel
def t116277 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t116277_ok : checkTreeNode 12 85 11 [2,5,10,1,0,8,4,0,0,6,3] [] [] t116277 = true := by
  decide +kernel
def t116276 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116276_ok : checkTreeNode 12 85 11 [2,5,0,1,0,8,4,0,0,6,3] [10] [] t116276 = true := by
  decide +kernel
def t116275 : CertTree := (.conflictDup 6 8 8 10)
theorem t116275_ok : checkTreeNode 12 85 11 [2,5,0,1,0,9,4,10,6,8,3] [] [] t116275 = true := by
  decide +kernel
def t116274 : CertTree := (.conflictDup 3 5 9 11)
theorem t116274_ok : checkTreeNode 12 85 11 [2,5,0,1,10,9,4,0,6,8,3] [] [] t116274 = true := by
  decide +kernel
def t116273 : CertTree := (.conflictDup 2 4 9 11)
theorem t116273_ok : checkTreeNode 12 85 11 [2,5,10,1,0,9,4,0,6,8,3] [] [] t116273 = true := by
  decide +kernel
def t116272 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116272_ok : checkTreeNode 12 85 11 [2,5,0,1,0,9,4,0,6,8,3] [10] [] t116272 = true := by
  decide +kernel
def t77157 : CertTree := (.branch false t116293 [(2,t116294),(4,t116295),(6,t116296),(8,t116297)])
theorem t77157_ok : checkTreeNode 12 85 10 [2,5,0,1,0,8,0,4,0,6,3] [] [] t77157 = true := by
  dsimp only [t77157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116293_ok,t116294_ok,t116295_ok,t116296_ok,t116297_ok]
  decide +kernel
def t77156 : CertTree := (.advance 5 7 t116292)
theorem t77156_ok : checkTreeNode 12 85 10 [2,7,0,1,0,6,4,0,0,5,3] [] [] t77156 = true := by
  dsimp only [t77156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116292_ok]
  decide +kernel
def t77155 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77155_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,4,9,5,7,3] [] [] t77155 = true := by
  decide +kernel
def t77154 : CertTree := (.advance 9 11 t116291)
theorem t77154_ok : checkTreeNode 12 85 10 [2,6,0,1,0,9,4,0,5,7,3] [] [] t77154 = true := by
  dsimp only [t77154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116291_ok]
  decide +kernel
def t77153 : CertTree := (.conflictDup 3 5 9 11)
theorem t77153_ok : checkTreeNode 12 85 10 [2,6,0,1,9,0,4,0,5,7,3] [] [] t77153 = true := by
  decide +kernel
def t77152 : CertTree := (.conflictDup 2 4 9 11)
theorem t77152_ok : checkTreeNode 12 85 10 [2,6,9,1,0,0,4,0,5,7,3] [] [] t77152 = true := by
  decide +kernel
def t77151 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77151_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,4,0,5,7,3] [9] [] t77151 = true := by
  decide +kernel
def t77150 : CertTree := (.branch false t116286 [(2,t116287),(4,t116288),(5,t116289),(7,t116290)])
theorem t77150_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,4,0,8,6,3] [] [] t77150 = true := by
  dsimp only [t77150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116286_ok,t116287_ok,t116288_ok,t116289_ok,t116290_ok]
  decide +kernel
def t77149 : CertTree := (.branch false t116281 [(2,t116282),(4,t116283),(5,t116284),(8,t116285)])
theorem t77149_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,4,8,0,6,3] [] [] t77149 = true := by
  dsimp only [t77149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116281_ok,t116282_ok,t116283_ok,t116284_ok,t116285_ok]
  decide +kernel
def t77148 : CertTree := (.branch false t116276 [(2,t116277),(4,t116278),(7,t116279),(8,t116280)])
theorem t77148_ok : checkTreeNode 12 85 10 [2,5,0,1,0,8,4,0,0,6,3] [] [] t77148 = true := by
  dsimp only [t77148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116276_ok,t116277_ok,t116278_ok,t116279_ok,t116280_ok]
  decide +kernel
def t77147 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t77147_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,4,9,6,8,3] [] [] t77147 = true := by
  decide +kernel
def t77146 : CertTree := (.branch false t116272 [(2,t116273),(4,t116274),(7,t116275)])
theorem t77146_ok : checkTreeNode 12 85 10 [2,5,0,1,0,9,4,0,6,8,3] [] [] t77146 = true := by
  dsimp only [t77146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116272_ok,t116273_ok,t116274_ok,t116275_ok]
  decide +kernel
def t77145 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77145_ok : checkTreeNode 12 85 10 [2,5,0,1,9,0,4,0,6,8,3] [] [] t77145 = true := by
  decide +kernel
def t77144 : CertTree := (.conflictDup 0 4 8 11)
theorem t77144_ok : checkTreeNode 12 85 10 [2,5,9,1,0,0,4,0,6,8,3] [] [] t77144 = true := by
  decide +kernel
def t77143 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77143_ok : checkTreeNode 12 85 10 [2,5,0,1,0,0,4,0,6,8,3] [9] [] t77143 = true := by
  decide +kernel
def t41737 : CertTree := (.dual 10005 [(455,p 0x2e9a2414834518828c2),(909,p 0x2689a314824418820c2),(454,p 0x6962948)] [])
theorem t41737_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,0,4,8,6,3] [] [] t41737 = true := by
  decide +kernel
def t41736 : CertTree := (.dual 9997 [(588,p 0xb96940b49c9a2414834518828c2),(588,p 0xb96940949c89a31482c418820c2),(589,p 0x318c)] [])
theorem t41736_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,8,4,0,6,3] [] [] t41736 = true := by
  decide +kernel
def t41735 : CertTree := (.advance 9 11 t77157)
theorem t41735_ok : checkTreeNode 12 85 9 [2,5,0,1,0,8,0,4,0,6,3] [] [] t41735 = true := by
  dsimp only [t41735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77157_ok]
  decide +kernel
def t41734 : CertTree := (.conflictDup 3 5 9 11)
theorem t41734_ok : checkTreeNode 12 85 9 [2,5,0,1,8,0,0,4,0,6,3] [] [] t41734 = true := by
  decide +kernel
def t41733 : CertTree := (.conflictDup 2 4 9 11)
theorem t41733_ok : checkTreeNode 12 85 9 [2,5,8,1,0,0,0,4,0,6,3] [] [] t41733 = true := by
  decide +kernel
def t41732 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41732_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,0,4,0,6,3] [8] [] t41732 = true := by
  decide +kernel
def t41731 : CertTree := (.advance 0 2 t77156)
theorem t41731_ok : checkTreeNode 12 85 9 [2,7,0,1,0,6,4,0,0,5,3] [] [] t41731 = true := by
  dsimp only [t41731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77156_ok]
  decide +kernel
def t41730 : CertTree := (.branch false t77151 [(2,t77152),(4,t77153),(5,t77154),(7,t77155)])
theorem t41730_ok : checkTreeNode 12 85 9 [2,6,0,1,0,0,4,0,5,7,3] [] [] t41730 = true := by
  dsimp only [t41730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77151_ok,t77152_ok,t77153_ok,t77154_ok,t77155_ok]
  decide +kernel
def t41729 : CertTree := (.advance 9 11 t77150)
theorem t41729_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,0,8,6,3] [] [] t41729 = true := by
  dsimp only [t41729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77150_ok]
  decide +kernel
def t41728 : CertTree := (.advance 9 11 t77149)
theorem t41728_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,8,0,6,3] [] [] t41728 = true := by
  dsimp only [t41728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77149_ok]
  decide +kernel
def t41727 : CertTree := (.advance 9 11 t77148)
theorem t41727_ok : checkTreeNode 12 85 9 [2,5,0,1,0,8,4,0,0,6,3] [] [] t41727 = true := by
  dsimp only [t41727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77148_ok]
  decide +kernel
def t41726 : CertTree := (.conflictDup 3 5 9 11)
theorem t41726_ok : checkTreeNode 12 85 9 [2,5,0,1,8,0,4,0,0,6,3] [] [] t41726 = true := by
  decide +kernel
def t41725 : CertTree := (.conflictDup 2 4 9 11)
theorem t41725_ok : checkTreeNode 12 85 9 [2,5,8,1,0,0,4,0,0,6,3] [] [] t41725 = true := by
  decide +kernel
def t41724 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41724_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,0,0,6,3] [8] [] t41724 = true := by
  decide +kernel
def t41723 : CertTree := (.branch false t77143 [(2,t77144),(4,t77145),(5,t77146),(7,t77147)])
theorem t41723_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,0,6,8,3] [] [] t41723 = true := by
  dsimp only [t41723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77143_ok,t77144_ok,t77145_ok,t77146_ok,t77147_ok]
  decide +kernel
def t41722 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41722_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,8,6,0,3] [] [] t41722 = true := by
  decide +kernel
def t41721 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41721_ok : checkTreeNode 12 85 9 [2,5,0,1,0,8,4,0,6,0,3] [] [] t41721 = true := by
  decide +kernel
def t41720 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41720_ok : checkTreeNode 12 85 9 [2,5,0,1,8,0,4,0,6,0,3] [] [] t41720 = true := by
  decide +kernel
def t41719 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41719_ok : checkTreeNode 12 85 9 [2,5,8,1,0,0,4,0,6,0,3] [] [] t41719 = true := by
  decide +kernel
def t41718 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41718_ok : checkTreeNode 12 85 9 [2,5,0,1,0,0,4,0,6,0,3] [8] [] t41718 = true := by
  decide +kernel
def t20659 : CertTree := (.branch false t41732 [(2,t41733),(4,t41734),(5,t41735),(6,t41736),(8,t41737)])
theorem t20659_ok : checkTreeNode 12 85 8 [2,5,0,1,0,0,0,4,0,6,3] [] [] t20659 = true := by
  dsimp only [t20659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41732_ok,t41733_ok,t41734_ok,t41735_ok,t41736_ok,t41737_ok]
  decide +kernel
def t20658 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20658_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,4,0,7,5,3] [] [] t20658 = true := by
  decide +kernel
def t20657 : CertTree := (.dual 9999 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906962082),(834,p 0x48a1082),(1041,p 0xa1082)] [])
theorem t20657_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,4,7,0,5,3] [] [] t20657 = true := by
  decide +kernel
def t20656 : CertTree := (.conflictDup 3 5 9 11)
theorem t20656_ok : checkTreeNode 12 85 8 [2,0,0,1,7,6,4,0,0,5,3] [] [] t20656 = true := by
  decide +kernel
def t20655 : CertTree := (.conflictDup 2 4 9 11)
theorem t20655_ok : checkTreeNode 12 85 8 [2,0,7,1,0,6,4,0,0,5,3] [] [] t20655 = true := by
  decide +kernel
def t20654 : CertTree := (.advance 9 11 t41731)
theorem t20654_ok : checkTreeNode 12 85 8 [2,7,0,1,0,6,4,0,0,5,3] [] [] t20654 = true := by
  dsimp only [t20654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41731_ok]
  decide +kernel
def t20653 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t20653_ok : checkTreeNode 12 85 8 [2,0,0,1,0,6,4,0,0,5,3] [7] [] t20653 = true := by
  decide +kernel
def t20652 : CertTree := (.advance 0 2 t41730)
theorem t20652_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,4,0,5,7,3] [] [] t20652 = true := by
  dsimp only [t20652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41730_ok]
  decide +kernel
def t20651 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20651_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,4,7,5,0,3] [] [] t20651 = true := by
  decide +kernel
def t20650 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t20650_ok : checkTreeNode 12 85 8 [2,6,0,1,0,7,4,0,5,0,3] [] [] t20650 = true := by
  decide +kernel
def t20649 : CertTree := (.conflictDup 0 2 3 5)
theorem t20649_ok : checkTreeNode 12 85 8 [2,6,0,1,7,0,4,0,5,0,3] [] [] t20649 = true := by
  decide +kernel
def t20648 : CertTree := (.conflictDup 0 2 2 4)
theorem t20648_ok : checkTreeNode 12 85 8 [2,6,7,1,0,0,4,0,5,0,3] [] [] t20648 = true := by
  decide +kernel
def t20647 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20647_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,4,0,5,0,3] [7] [] t20647 = true := by
  decide +kernel
def t20646 : CertTree := (.branch false t41724 [(2,t41725),(4,t41726),(5,t41727),(7,t41728),(8,t41729)])
theorem t20646_ok : checkTreeNode 12 85 8 [2,5,0,1,0,0,4,0,0,6,3] [] [] t20646 = true := by
  dsimp only [t20646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41724_ok,t41725_ok,t41726_ok,t41727_ok,t41728_ok,t41729_ok]
  decide +kernel
def t20645 : CertTree := (.branch false t41718 [(2,t41719),(4,t41720),(5,t41721),(7,t41722),(9,t41723)])
theorem t20645_ok : checkTreeNode 12 85 8 [2,5,0,1,0,0,4,0,6,0,3] [] [] t20645 = true := by
  dsimp only [t20645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41718_ok,t41719_ok,t41720_ok,t41721_ok,t41722_ok,t41723_ok]
  decide +kernel
def t9610 : CertTree := (.dual 10003 [(357,p 0x5d34462905922082),(1072,p 0x4d13c62905922082),(357,p 0xd18a50a1082),(357,p 0x14a50a1082)] [])
theorem t9610_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,4,6,5,3] [] [] t9610 = true := by
  decide +kernel
def t9609 : CertTree := (.dual 10002 [(764,p 0x172d281693934472906962882),(208,p 0x172d281693933c72905922082),(70,p 0xb9294112c52904922082),(243,p 0x731848a1082)] [])
theorem t9609_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,6,4,0,5,3] [] [] t9609 = true := by
  decide +kernel
def t9608 : CertTree := (.dual 9997 [(588,p 0x172d282e51cc4482906962882),(588,p 0x172d282241cc3462905922082),(1765,p 0x1084)] [])
theorem t9608_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,0,4,0,5,3] [] [] t9608 = true := by
  decide +kernel
def t9607 : CertTree := (.dual 10002 [(531,p 0x172d282e99062873106962882),(439,p 0x172d282688e62873106962882),(151,p 0x1729281e68c628631048a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t9607_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,0,4,0,5,3] [] [] t9607 = true := by
  decide +kernel
def t9606 : CertTree := (.dual 10001 [(60,p 0x172d282689e39481ca3162882),(181,p 0x172d282689e39481ca3122082),(964,p 0x172d282689e314814a3122082),(60,p 0x1729282689e314814a3122082),(181,p 0x1725282289e314814a3122082),(120,p 0x1694913cd14a4122082),(121,p 0x4a5244f14a50e1882)] [])
theorem t9606_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,0,4,0,5,3] [] [] t9606 = true := by
  decide +kernel
def t9605 : CertTree := (.conflictDup 0 2 9 11)
theorem t9605_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,0,4,0,5,3] [] [] t9605 = true := by
  decide +kernel
def t9604 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t9604_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,0,4,0,5,3] [6] [] t9604 = true := by
  decide +kernel
def t9603 : CertTree := (.advance 0 2 t20659)
theorem t9603_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,4,0,6,3] [] [] t9603 = true := by
  dsimp only [t9603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20659_ok]
  decide +kernel
def t9602 : CertTree := (.dual 17 [(1,p 0x2e5a922d482e9a2414834618828c2),(1,p 0x2e5a922d482689a314824418820c2)] [])
theorem t9602_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,4,6,0,3] [] [] t9602 = true := by
  decide +kernel
def t9601 : CertTree := (.dual 17 [(1,p 0x2eb96940b49c9a2414834618828c2),(1,p 0x2eb96940949c89a314824418820c2)] [])
theorem t9601_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,6,4,0,0,3] [] [] t9601 = true := by
  decide +kernel
def t9600 : CertTree := (.dual 10004 [(556,p 0x2eb96941728e622414834618830c2),(555,p 0x2eb96941320e61a314824418820c2),(1667,p 0x5294)] [])
theorem t9600_ok : checkTreeNode 12 85 7 [2,5,0,1,0,6,0,4,0,0,3] [] [] t9600 = true := by
  decide +kernel
def t9599 : CertTree := (.conflictDup 0 2 3 5)
theorem t9599_ok : checkTreeNode 12 85 7 [2,5,0,1,6,0,0,4,0,0,3] [] [] t9599 = true := by
  decide +kernel
def t9598 : CertTree := (.conflictDup 0 2 2 4)
theorem t9598_ok : checkTreeNode 12 85 7 [2,5,6,1,0,0,0,4,0,0,3] [] [] t9598 = true := by
  decide +kernel
def t9597 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t9597_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,0,4,0,0,3] [6] [] t9597 = true := by
  decide +kernel
def t9596 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9596_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,0,6,5,3] [] [] t9596 = true := by
  decide +kernel
def t9595 : CertTree := (.dual 10002 [(764,p 0x172d281693934472906962882),(208,p 0x172d281693933c72905922082),(70,p 0xb9294112c52904922082),(243,p 0x731848a1082)] [])
theorem t9595_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,6,0,5,3] [] [] t9595 = true := by
  decide +kernel
def t9594 : CertTree := (.branch false t20653 [(1,t20654),(2,t20655),(4,t20656),(7,t20657),(8,t20658)])
theorem t9594_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,4,0,0,5,3] [] [] t9594 = true := by
  dsimp only [t9594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20653_ok,t20654_ok,t20655_ok,t20656_ok,t20657_ok,t20658_ok]
  decide +kernel
def t9593 : CertTree := (.dual 10001 [(73,p 0x175cb41cb92628931079e3882),(752,p 0x175cb41c99062873106962882),(154,p 0x174c841c78e62873105962882),(97,p 0x26421018c60a1082),(744,p 0x25290a1082),(97,p 0xa1082)] [])
theorem t9593_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,4,0,0,5,3] [] [] t9593 = true := by
  decide +kernel
def t9592 : CertTree := (.dual 10001 [(60,p 0x175c941c89e39481ca3162882),(181,p 0x175c941c89e39481ca3122082),(964,p 0x175c941c89e314814a3122082),(60,p 0x1754941c89e314814a3122082),(181,p 0x174c841c89e314814a3122082),(120,p 0xba2420e3cd14a4122082),(121,p 0x26890838f14a50e1882)] [])
theorem t9592_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,4,0,0,5,3] [] [] t9592 = true := by
  decide +kernel
def t9591 : CertTree := (.conflictDup 0 2 9 11)
theorem t9591_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,4,0,0,5,3] [] [] t9591 = true := by
  decide +kernel
def t9590 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t9590_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,0,0,5,3] [6] [] t9590 = true := by
  decide +kernel
def t9589 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9589_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,0,5,6,3] [] [] t9589 = true := by
  decide +kernel
def t9588 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t9588_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,6,5,0,3] [] [] t9588 = true := by
  decide +kernel
def t9587 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9587_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,4,0,5,0,3] [] [] t9587 = true := by
  decide +kernel
def t9586 : CertTree := (.dual 10002 [(531,p 0x2e5a925cb41c99062873106962882),(439,p 0x2e5a925c941c88e62873106962882),(151,p 0xb96a48a42068c628631048a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t9586_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,4,0,5,0,3] [] [] t9586 = true := by
  decide +kernel
def t9585 : CertTree := (.dual 10002 [(690,p 0x2e5a925cb41c99e39481ca3162882),(172,p 0x2e5a925cb41c99e394818a3122082),(345,p 0x172d4926420e3cb14a4122082),(345,p 0x172d4910840f14a50e1882),(172,p 0xb528318c)] [])
theorem t9585_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,4,0,5,0,3] [] [] t9585 = true := by
  decide +kernel
def t9584 : CertTree := (.branch false t20647 [(2,t20648),(4,t20649),(5,t20650),(7,t20651),(9,t20652)])
theorem t9584_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,4,0,5,0,3] [] [] t9584 = true := by
  dsimp only [t9584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20647_ok,t20648_ok,t20649_ok,t20650_ok,t20651_ok,t20652_ok]
  decide +kernel
def t9583 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t9583_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,4,0,5,0,3] [6] [] t9583 = true := by
  decide +kernel
def t9582 : CertTree := (.advance 0 2 t20646)
theorem t9582_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,4,0,0,6,3] [] [] t9582 = true := by
  dsimp only [t9582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20646_ok]
  decide +kernel
def t9581 : CertTree := (.advance 0 2 t20645)
theorem t9581_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,4,0,6,0,3] [] [] t9581 = true := by
  dsimp only [t9581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20645_ok]
  decide +kernel
def t9580 : CertTree := (.dual 5002 [(61,p 0x2eb96940b49cba2414834518828c2),(366,p 0x2eb96940b49c9a2394834518828c2),(122,p 0x2eb92940949c896294824418820c2),(91,p 0xb528398c)] [])
theorem t9580_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,4,6,0,0,3] [] [] t9580 = true := by
  decide +kernel
def t9579 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394824418820c2),(1111,p 0x2eba64a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t9579_ok : checkTreeNode 12 85 7 [2,5,0,1,0,6,4,0,0,0,3] [] [] t9579 = true := by
  decide +kernel
def t9578 : CertTree := (.conflictDup 0 2 3 5)
theorem t9578_ok : checkTreeNode 12 85 7 [2,5,0,1,6,0,4,0,0,0,3] [] [] t9578 = true := by
  decide +kernel
def t9577 : CertTree := (.conflictDup 0 2 2 4)
theorem t9577_ok : checkTreeNode 12 85 7 [2,5,6,1,0,0,4,0,0,0,3] [] [] t9577 = true := by
  decide +kernel
def t9576 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t9576_ok : checkTreeNode 12 85 7 [2,5,0,1,0,0,4,0,0,0,3] [6] [] t9576 = true := by
  decide +kernel
def t3832 : CertTree := (.branch false t9604 [(1,t9605),(2,t9606),(4,t9607),(5,t9608),(6,t9609),(8,t9610)])
theorem t3832_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,4,0,5,3] [] [] t3832 = true := by
  dsimp only [t3832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9604_ok,t9605_ok,t9606_ok,t9607_ok,t9608_ok,t9609_ok,t9610_ok]
  decide +kernel
def t3831 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3831_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,4,5,0,3] [] [] t3831 = true := by
  decide +kernel
def t3830 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3830_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,5,4,0,0,3] [] [] t3830 = true := by
  decide +kernel
def t3829 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t3829_ok : checkTreeNode 12 85 6 [2,0,0,1,0,5,0,4,0,0,3] [] [] t3829 = true := by
  decide +kernel
def t3828 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t3828_ok : checkTreeNode 12 85 6 [2,0,0,1,5,0,0,4,0,0,3] [] [] t3828 = true := by
  decide +kernel
def t3827 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t3827_ok : checkTreeNode 12 85 6 [2,0,5,1,0,0,0,4,0,0,3] [] [] t3827 = true := by
  decide +kernel
def t3826 : CertTree := (.branch false t9597 [(2,t9598),(4,t9599),(5,t9600),(6,t9601),(8,t9602),(9,t9603)])
theorem t3826_ok : checkTreeNode 12 85 6 [2,5,0,1,0,0,0,4,0,0,3] [] [] t3826 = true := by
  dsimp only [t3826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9597_ok,t9598_ok,t9599_ok,t9600_ok,t9601_ok,t9602_ok,t9603_ok]
  decide +kernel
def t3825 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t3825_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,4,0,0,3] [5] [] t3825 = true := by
  decide +kernel
def t3824 : CertTree := (.branch false t9590 [(1,t9591),(2,t9592),(4,t9593),(5,t9594),(7,t9595),(8,t9596)])
theorem t3824_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,4,0,0,5,3] [] [] t3824 = true := by
  dsimp only [t3824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9590_ok,t9591_ok,t9592_ok,t9593_ok,t9594_ok,t9595_ok,t9596_ok]
  decide +kernel
def t3823 : CertTree := (.branch false t9583 [(1,t9584),(2,t9585),(4,t9586),(5,t9587),(7,t9588),(9,t9589)])
theorem t3823_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,4,0,5,0,3] [] [] t3823 = true := by
  dsimp only [t3823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9583_ok,t9584_ok,t9585_ok,t9586_ok,t9587_ok,t9588_ok,t9589_ok]
  decide +kernel
def t3822 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3822_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,4,5,0,0,3] [] [] t3822 = true := by
  decide +kernel
def t3821 : CertTree := (.dual 10003 [(714,p 0x5d75c941c4a0c3c72905922082),(715,p 0x5d754941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t3821_ok : checkTreeNode 12 85 6 [2,0,0,1,0,5,4,0,0,0,3] [] [] t3821 = true := by
  decide +kernel
def t3820 : CertTree := (.dual 10002 [(531,p 0x5d75cb41c99062873106962882),(439,p 0x5d75c941c88e62873106962882),(151,p 0x175ca42068c628631048a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t3820_ok : checkTreeNode 12 85 6 [2,0,0,1,5,0,4,0,0,0,3] [] [] t3820 = true := by
  decide +kernel
def t3819 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3819_ok : checkTreeNode 12 85 6 [2,0,5,1,0,0,4,0,0,0,3] [] [] t3819 = true := by
  decide +kernel
def t3818 : CertTree := (.branch false t9576 [(2,t9577),(4,t9578),(5,t9579),(7,t9580),(8,t9581),(9,t9582)])
theorem t3818_ok : checkTreeNode 12 85 6 [2,5,0,1,0,0,4,0,0,0,3] [] [] t3818 = true := by
  dsimp only [t3818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9576_ok,t9577_ok,t9578_ok,t9579_ok,t9580_ok,t9581_ok,t9582_ok]
  decide +kernel
def t3817 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t3817_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,4,0,0,0,3] [5] [] t3817 = true := by
  decide +kernel
def t1238 : CertTree := (.branch false t3825 [(1,t3826),(2,t3827),(4,t3828),(5,t3829),(6,t3830),(8,t3831),(9,t3832)])
theorem t1238_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,4,0,0,3] [] [] t1238 = true := by
  dsimp only [t1238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3825_ok,t3826_ok,t3827_ok,t3828_ok,t3829_ok,t3830_ok,t3831_ok,t3832_ok]
  decide +kernel
def t1237 : CertTree := (.branch false t3817 [(1,t3818),(2,t3819),(4,t3820),(5,t3821),(7,t3822),(8,t3823),(9,t3824)])
theorem t1237_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,4,0,0,0,3] [] [] t1237 = true := by
  dsimp only [t1237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3817_ok,t3818_ok,t3819_ok,t3820_ok,t3821_ok,t3822_ok,t3823_ok,t3824_ok]
  decide +kernel
end Pure12L85
