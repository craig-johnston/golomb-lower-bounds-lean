import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211210 : CertTree := (.conflictDup 0 4 7 11)
theorem t211210_ok : checkTreeNode 12 85 19 [4,1,18,6,10,3,11,12,8,7,2] [] [] t211210 = true := by
  decide +kernel
def t211209 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211209_ok : checkTreeNode 12 85 19 [4,1,0,6,10,3,11,12,8,7,2] [18] [] t211209 = true := by
  decide +kernel
def t211109 : CertTree := (.branch false t211209 [(2,t211210)])
theorem t211109_ok : checkTreeNode 12 85 18 [4,1,0,6,10,3,11,12,8,7,2] [] [] t211109 = true := by
  dsimp only [t211109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211209_ok,t211210_ok]
  decide +kernel
def t210844 : CertTree := (.advance 8 11 t211109)
theorem t210844_ok : checkTreeNode 12 85 17 [4,1,0,6,10,3,11,12,8,7,2] [] [] t210844 = true := by
  dsimp only [t210844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211109_ok]
  decide +kernel
def t210054 : CertTree := (.advance 3 5 t210844)
theorem t210054_ok : checkTreeNode 12 85 16 [4,1,0,6,10,3,11,12,8,7,2] [] [] t210054 = true := by
  dsimp only [t210054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210844_ok]
  decide +kernel
def t210053 : CertTree := (.conflictDup 2 4 8 11)
theorem t210053_ok : checkTreeNode 12 85 16 [4,1,15,6,8,3,13,10,12,7,2] [] [] t210053 = true := by
  decide +kernel
def t210052 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210052_ok : checkTreeNode 12 85 16 [4,1,0,6,8,3,13,10,12,7,2] [15] [] t210052 = true := by
  decide +kernel
def t207527 : CertTree := (.conflictDup 6 8 8 11)
theorem t207527_ok : checkTreeNode 12 85 15 [4,1,12,0,6,3,14,7,11,8,2] [] [] t207527 = true := by
  decide +kernel
def t207526 : CertTree := (.conflictDup 2 4 7 10)
theorem t207526_ok : checkTreeNode 12 85 15 [4,1,12,14,6,3,0,7,11,8,2] [] [] t207526 = true := by
  decide +kernel
def t207525 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207525_ok : checkTreeNode 12 85 15 [4,1,12,0,6,3,0,7,11,8,2] [14] [] t207525 = true := by
  decide +kernel
def t207524 : CertTree := (.conflictDup 4 7 8 11)
theorem t207524_ok : checkTreeNode 12 85 15 [4,1,11,0,6,3,14,7,13,8,2] [] [] t207524 = true := by
  decide +kernel
def t207523 : CertTree := (.conflictDup 3 6 8 11)
theorem t207523_ok : checkTreeNode 12 85 15 [4,1,11,14,6,3,0,7,13,8,2] [] [] t207523 = true := by
  decide +kernel
def t207522 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207522_ok : checkTreeNode 12 85 15 [4,1,11,0,6,3,0,7,13,8,2] [14] [] t207522 = true := by
  decide +kernel
def t207521 : CertTree := (.advance 8 10 t210054)
theorem t207521_ok : checkTreeNode 12 85 15 [4,1,0,6,10,3,11,12,8,7,2] [] [] t207521 = true := by
  dsimp only [t207521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210054_ok]
  decide +kernel
def t207520 : CertTree := (.branch false t210052 [(2,t210053)])
theorem t207520_ok : checkTreeNode 12 85 15 [4,1,0,6,8,3,13,10,12,7,2] [] [] t207520 = true := by
  dsimp only [t207520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210052_ok,t210053_ok]
  decide +kernel
def t200532 : CertTree := (.branch false t207525 [(3,t207526),(6,t207527)])
theorem t200532_ok : checkTreeNode 12 85 14 [4,1,12,0,6,3,0,7,11,8,2] [] [] t200532 = true := by
  dsimp only [t200532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207525_ok,t207526_ok,t207527_ok]
  decide +kernel
def t200531 : CertTree := (.branch false t207522 [(3,t207523),(6,t207524)])
theorem t200531_ok : checkTreeNode 12 85 14 [4,1,11,0,6,3,0,7,13,8,2] [] [] t200531 = true := by
  dsimp only [t200531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207522_ok,t207523_ok,t207524_ok]
  decide +kernel
def t200530 : CertTree := (.conflictDup 0 3 5 7)
theorem t200530_ok : checkTreeNode 12 85 14 [4,1,11,0,6,3,13,7,0,8,2] [] [] t200530 = true := by
  decide +kernel
def t200529 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t200529_ok : checkTreeNode 12 85 14 [4,1,11,13,6,3,0,7,0,8,2] [] [] t200529 = true := by
  decide +kernel
def t200528 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200528_ok : checkTreeNode 12 85 14 [4,1,11,0,6,3,0,7,0,8,2] [13] [] t200528 = true := by
  decide +kernel
def t200527 : CertTree := (.advance 5 7 t207521)
theorem t200527_ok : checkTreeNode 12 85 14 [4,1,0,6,10,3,11,12,8,7,2] [] [] t200527 = true := by
  dsimp only [t200527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207521_ok]
  decide +kernel
def t200526 : CertTree := (.conflictDup 3 5 8 11)
theorem t200526_ok : checkTreeNode 12 85 14 [4,1,0,6,13,3,8,12,10,7,2] [] [] t200526 = true := by
  decide +kernel
def t200525 : CertTree := (.conflictDup 2 4 8 11)
theorem t200525_ok : checkTreeNode 12 85 14 [4,1,13,6,0,3,8,12,10,7,2] [] [] t200525 = true := by
  decide +kernel
def t200524 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200524_ok : checkTreeNode 12 85 14 [4,1,0,6,0,3,8,12,10,7,2] [13] [] t200524 = true := by
  decide +kernel
def t200523 : CertTree := (.conflictDup 4 7 7 9)
theorem t200523_ok : checkTreeNode 12 85 14 [4,1,0,6,12,3,8,13,10,7,2] [] [] t200523 = true := by
  decide +kernel
def t200522 : CertTree := (.conflictDup 2 4 8 11)
theorem t200522_ok : checkTreeNode 12 85 14 [4,1,13,6,12,3,8,0,10,7,2] [] [] t200522 = true := by
  decide +kernel
def t200521 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200521_ok : checkTreeNode 12 85 14 [4,1,0,6,12,3,8,0,10,7,2] [13] [] t200521 = true := by
  decide +kernel
def t200520 : CertTree := (.advance 3 5 t207520)
theorem t200520_ok : checkTreeNode 12 85 14 [4,1,0,6,8,3,13,10,12,7,2] [] [] t200520 = true := by
  dsimp only [t200520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207520_ok]
  decide +kernel
def t200519 : CertTree := (.conflictDup 2 4 8 10)
theorem t200519_ok : checkTreeNode 12 85 14 [4,1,13,6,8,3,0,10,12,7,2] [] [] t200519 = true := by
  decide +kernel
def t200518 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200518_ok : checkTreeNode 12 85 14 [4,1,0,6,8,3,0,10,12,7,2] [13] [] t200518 = true := by
  decide +kernel
def t200517 : CertTree := (.conflictDup 3 6 7 9)
theorem t200517_ok : checkTreeNode 12 85 14 [4,1,0,6,12,3,7,13,8,9,2] [] [] t200517 = true := by
  decide +kernel
def t200516 : CertTree := (.conflictDup 2 4 8 11)
theorem t200516_ok : checkTreeNode 12 85 14 [4,1,13,6,12,3,7,0,8,9,2] [] [] t200516 = true := by
  decide +kernel
def t200515 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200515_ok : checkTreeNode 12 85 14 [4,1,0,6,12,3,7,0,8,9,2] [13] [] t200515 = true := by
  decide +kernel
def t184275 : CertTree := (.conflictDup 4 7 8 11)
theorem t184275_ok : checkTreeNode 12 85 13 [4,1,0,0,6,3,12,7,11,8,2] [] [] t184275 = true := by
  decide +kernel
def t184274 : CertTree := (.conflictDup 3 6 8 11)
theorem t184274_ok : checkTreeNode 12 85 13 [4,1,0,12,6,3,0,7,11,8,2] [] [] t184274 = true := by
  decide +kernel
def t184273 : CertTree := (.advance 1 3 t200532)
theorem t184273_ok : checkTreeNode 12 85 13 [4,1,12,0,6,3,0,7,11,8,2] [] [] t184273 = true := by
  dsimp only [t184273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200532_ok]
  decide +kernel
def t184272 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184272_ok : checkTreeNode 12 85 13 [4,1,0,0,6,3,0,7,11,8,2] [12] [] t184272 = true := by
  decide +kernel
def t184271 : CertTree := (.conflictDup 4 7 8 10)
theorem t184271_ok : checkTreeNode 12 85 13 [4,1,0,0,6,3,11,7,12,8,2] [] [] t184271 = true := by
  decide +kernel
def t184270 : CertTree := (.conflictDup 3 5 6 8)
theorem t184270_ok : checkTreeNode 12 85 13 [4,1,0,12,6,3,11,7,0,8,2] [] [] t184270 = true := by
  decide +kernel
def t184269 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t184269_ok : checkTreeNode 12 85 13 [4,1,12,0,6,3,11,7,0,8,2] [] [] t184269 = true := by
  decide +kernel
def t184268 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184268_ok : checkTreeNode 12 85 13 [4,1,0,0,6,3,11,7,0,8,2] [12] [] t184268 = true := by
  decide +kernel
def t184267 : CertTree := (.conflictDup 3 6 8 10)
theorem t184267_ok : checkTreeNode 12 85 13 [4,1,0,11,6,3,0,7,12,8,2] [] [] t184267 = true := by
  decide +kernel
def t184266 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t184266_ok : checkTreeNode 12 85 13 [4,1,0,11,6,3,12,7,0,8,2] [] [] t184266 = true := by
  decide +kernel
def t184265 : CertTree := (.conflictDup 0 3 3 5)
theorem t184265_ok : checkTreeNode 12 85 13 [4,1,12,11,6,3,0,7,0,8,2] [] [] t184265 = true := by
  decide +kernel
def t184264 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184264_ok : checkTreeNode 12 85 13 [4,1,0,11,6,3,0,7,0,8,2] [12] [] t184264 = true := by
  decide +kernel
def t184263 : CertTree := (.branch false t200528 [(3,t200529),(6,t200530),(8,t200531)])
theorem t184263_ok : checkTreeNode 12 85 13 [4,1,11,0,6,3,0,7,0,8,2] [] [] t184263 = true := by
  dsimp only [t184263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200528_ok,t200529_ok,t200530_ok,t200531_ok]
  decide +kernel
def t184262 : CertTree := (.conflictDup 4 6 8 10)
theorem t184262_ok : checkTreeNode 12 85 13 [4,1,0,6,12,3,11,10,8,7,2] [] [] t184262 = true := by
  decide +kernel
def t184261 : CertTree := (.conflictDup 0 3 8 11)
theorem t184261_ok : checkTreeNode 12 85 13 [4,1,12,6,0,3,11,10,8,7,2] [] [] t184261 = true := by
  decide +kernel
def t184260 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184260_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,11,10,8,7,2] [12] [] t184260 = true := by
  decide +kernel
def t184259 : CertTree := (.conflictDup 4 6 8 10)
theorem t184259_ok : checkTreeNode 12 85 13 [4,1,0,6,12,3,10,11,8,7,2] [] [] t184259 = true := by
  decide +kernel
def t184258 : CertTree := (.conflictDup 0 3 8 11)
theorem t184258_ok : checkTreeNode 12 85 13 [4,1,12,6,0,3,10,11,8,7,2] [] [] t184258 = true := by
  decide +kernel
def t184257 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184257_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,10,11,8,7,2] [12] [] t184257 = true := by
  decide +kernel
def t184256 : CertTree := (.advance 4 6 t200527)
theorem t184256_ok : checkTreeNode 12 85 13 [4,1,0,6,10,3,11,12,8,7,2] [] [] t184256 = true := by
  dsimp only [t184256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200527_ok]
  decide +kernel
def t184255 : CertTree := (.conflictDup 0 3 8 11)
theorem t184255_ok : checkTreeNode 12 85 13 [4,1,12,6,10,3,11,0,8,7,2] [] [] t184255 = true := by
  decide +kernel
def t184254 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184254_ok : checkTreeNode 12 85 13 [4,1,0,6,10,3,11,0,8,7,2] [12] [] t184254 = true := by
  decide +kernel
def t184253 : CertTree := (.conflictDup 5 8 8 11)
theorem t184253_ok : checkTreeNode 12 85 13 [4,1,0,6,11,3,10,8,12,7,2] [] [] t184253 = true := by
  decide +kernel
def t184252 : CertTree := (.conflictDup 2 4 6 8)
theorem t184252_ok : checkTreeNode 12 85 13 [4,1,12,6,11,3,10,8,0,7,2] [] [] t184252 = true := by
  decide +kernel
def t184251 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184251_ok : checkTreeNode 12 85 13 [4,1,0,6,11,3,10,8,0,7,2] [12] [] t184251 = true := by
  decide +kernel
def t184250 : CertTree := (.branch false t200524 [(2,t200525),(4,t200526)])
theorem t184250_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,8,12,10,7,2] [] [] t184250 = true := by
  dsimp only [t184250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200524_ok,t200525_ok,t200526_ok]
  decide +kernel
def t184249 : CertTree := (.branch false t200521 [(2,t200522),(7,t200523)])
theorem t184249_ok : checkTreeNode 12 85 13 [4,1,0,6,12,3,8,0,10,7,2] [] [] t184249 = true := by
  dsimp only [t184249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200521_ok,t200522_ok,t200523_ok]
  decide +kernel
def t184248 : CertTree := (.conflictDup 1 4 8 11)
theorem t184248_ok : checkTreeNode 12 85 13 [4,1,12,6,0,3,8,0,10,7,2] [] [] t184248 = true := by
  decide +kernel
def t184247 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184247_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,8,0,10,7,2] [12] [] t184247 = true := by
  decide +kernel
def t184246 : CertTree := (.conflictDup 5 8 8 11)
theorem t184246_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,8,10,12,7,2] [] [] t184246 = true := by
  decide +kernel
def t184245 : CertTree := (.conflictDup 3 5 6 8)
theorem t184245_ok : checkTreeNode 12 85 13 [4,1,0,6,12,3,8,10,0,7,2] [] [] t184245 = true := by
  decide +kernel
def t184244 : CertTree := (.conflictDup 2 4 6 8)
theorem t184244_ok : checkTreeNode 12 85 13 [4,1,12,6,0,3,8,10,0,7,2] [] [] t184244 = true := by
  decide +kernel
def t184243 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184243_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,8,10,0,7,2] [12] [] t184243 = true := by
  decide +kernel
def t184242 : CertTree := (.branch false t200518 [(2,t200519),(6,t200520)])
theorem t184242_ok : checkTreeNode 12 85 13 [4,1,0,6,8,3,0,10,12,7,2] [] [] t184242 = true := by
  dsimp only [t184242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200518_ok,t200519_ok,t200520_ok]
  decide +kernel
def t184241 : CertTree := (.dual 9998 [(833,p 0xb96940949c4a4c34618830c2),(3334,p 0x4a52)] [])
theorem t184241_ok : checkTreeNode 12 85 13 [4,1,0,6,8,3,12,10,0,7,2] [] [] t184241 = true := by
  decide +kernel
def t184240 : CertTree := (.conflictDup 0 3 3 6)
theorem t184240_ok : checkTreeNode 12 85 13 [4,1,12,6,8,3,0,10,0,7,2] [] [] t184240 = true := by
  decide +kernel
def t184239 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184239_ok : checkTreeNode 12 85 13 [4,1,0,6,8,3,0,10,0,7,2] [12] [] t184239 = true := by
  decide +kernel
def t184238 : CertTree := (.conflictDup 6 8 8 11)
theorem t184238_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,7,12,8,9,2] [] [] t184238 = true := by
  decide +kernel
def t184237 : CertTree := (.branch false t200515 [(2,t200516),(7,t200517)])
theorem t184237_ok : checkTreeNode 12 85 13 [4,1,0,6,12,3,7,0,8,9,2] [] [] t184237 = true := by
  dsimp only [t184237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200515_ok,t200516_ok,t200517_ok]
  decide +kernel
def t184236 : CertTree := (.conflictDup 1 4 8 11)
theorem t184236_ok : checkTreeNode 12 85 13 [4,1,12,6,0,3,7,0,8,9,2] [] [] t184236 = true := by
  decide +kernel
def t184235 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184235_ok : checkTreeNode 12 85 13 [4,1,0,6,0,3,7,0,8,9,2] [12] [] t184235 = true := by
  decide +kernel
def t154728 : CertTree := (.conflictDup 6 8 8 11)
theorem t154728_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,11,8,7,10,2] [] [] t154728 = true := by
  decide +kernel
def t154727 : CertTree := (.conflictDup 3 5 8 10)
theorem t154727_ok : checkTreeNode 12 85 12 [4,1,0,11,6,3,0,8,7,10,2] [] [] t154727 = true := by
  decide +kernel
def t154726 : CertTree := (.conflictDup 1 3 9 11)
theorem t154726_ok : checkTreeNode 12 85 12 [4,1,11,0,6,3,0,8,7,10,2] [] [] t154726 = true := by
  decide +kernel
def t154725 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154725_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,0,8,7,10,2] [11] [] t154725 = true := by
  decide +kernel
def t154724 : CertTree := (.branch false t184272 [(2,t184273),(3,t184274),(6,t184275)])
theorem t154724_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,0,7,11,8,2] [] [] t154724 = true := by
  dsimp only [t154724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184272_ok,t184273_ok,t184274_ok,t184275_ok]
  decide +kernel
def t154723 : CertTree := (.branch false t184268 [(2,t184269),(3,t184270),(8,t184271)])
theorem t154723_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,11,7,0,8,2] [] [] t154723 = true := by
  dsimp only [t154723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184268_ok,t184269_ok,t184270_ok,t184271_ok]
  decide +kernel
def t154722 : CertTree := (.branch false t184264 [(2,t184265),(6,t184266),(8,t184267)])
theorem t154722_ok : checkTreeNode 12 85 12 [4,1,0,11,6,3,0,7,0,8,2] [] [] t154722 = true := by
  dsimp only [t154722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184264_ok,t184265_ok,t184266_ok,t184267_ok]
  decide +kernel
def t154721 : CertTree := (.advance 1 3 t184263)
theorem t154721_ok : checkTreeNode 12 85 12 [4,1,11,0,6,3,0,7,0,8,2] [] [] t154721 = true := by
  dsimp only [t154721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184263_ok]
  decide +kernel
def t154720 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154720_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,0,7,0,8,2] [11] [] t154720 = true := by
  decide +kernel
def t154719 : CertTree := (.conflictDup 4 7 8 11)
theorem t154719_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,11,7,8,10,2] [] [] t154719 = true := by
  decide +kernel
def t154718 : CertTree := (.conflictDup 3 6 8 11)
theorem t154718_ok : checkTreeNode 12 85 12 [4,1,0,11,6,3,0,7,8,10,2] [] [] t154718 = true := by
  decide +kernel
def t154717 : CertTree := (.conflictDup 1 3 9 11)
theorem t154717_ok : checkTreeNode 12 85 12 [4,1,11,0,6,3,0,7,8,10,2] [] [] t154717 = true := by
  decide +kernel
def t154716 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154716_ok : checkTreeNode 12 85 12 [4,1,0,0,6,3,0,7,8,10,2] [11] [] t154716 = true := by
  decide +kernel
def t154715 : CertTree := (.branch false t184260 [(2,t184261),(4,t184262)])
theorem t154715_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,11,10,8,7,2] [] [] t154715 = true := by
  dsimp only [t154715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184260_ok,t184261_ok,t184262_ok]
  decide +kernel
def t154714 : CertTree := (.conflictDup 3 5 8 11)
theorem t154714_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,0,10,8,7,2] [] [] t154714 = true := by
  decide +kernel
def t154713 : CertTree := (.conflictDup 2 4 8 11)
theorem t154713_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,0,10,8,7,2] [] [] t154713 = true := by
  decide +kernel
def t154712 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154712_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,0,10,8,7,2] [11] [] t154712 = true := by
  decide +kernel
def t154711 : CertTree := (.branch false t184257 [(2,t184258),(4,t184259)])
theorem t154711_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,10,11,8,7,2] [] [] t154711 = true := by
  dsimp only [t154711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184257_ok,t184258_ok,t184259_ok]
  decide +kernel
def t154710 : CertTree := (.conflictDup 3 5 8 11)
theorem t154710_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,10,0,8,7,2] [] [] t154710 = true := by
  decide +kernel
def t154709 : CertTree := (.conflictDup 2 4 8 11)
theorem t154709_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,10,0,8,7,2] [] [] t154709 = true := by
  decide +kernel
def t154708 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154708_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,10,0,8,7,2] [11] [] t154708 = true := by
  decide +kernel
def t154707 : CertTree := (.conflictDup 3 6 7 9)
theorem t154707_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,0,11,8,7,2] [] [] t154707 = true := by
  decide +kernel
def t154706 : CertTree := (.branch false t184254 [(2,t184255),(7,t184256)])
theorem t154706_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,11,0,8,7,2] [] [] t154706 = true := by
  dsimp only [t154706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184254_ok,t184255_ok,t184256_ok]
  decide +kernel
def t154705 : CertTree := (.conflictDup 2 4 8 11)
theorem t154705_ok : checkTreeNode 12 85 12 [4,1,11,6,10,3,0,0,8,7,2] [] [] t154705 = true := by
  decide +kernel
def t154704 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t154704_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,0,0,8,7,2] [11] [] t154704 = true := by
  decide +kernel
def t154703 : CertTree := (.conflictDup 6 8 8 11)
theorem t154703_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,11,8,10,7,2] [] [] t154703 = true := by
  decide +kernel
def t154702 : CertTree := (.conflictDup 3 5 8 10)
theorem t154702_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,0,8,10,7,2] [] [] t154702 = true := by
  decide +kernel
def t154701 : CertTree := (.conflictDup 2 4 8 10)
theorem t154701_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,0,8,10,7,2] [] [] t154701 = true := by
  decide +kernel
def t154700 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154700_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,0,8,10,7,2] [11] [] t154700 = true := by
  decide +kernel
def t154699 : CertTree := (.conflictDup 6 8 8 10)
theorem t154699_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,10,8,11,7,2] [] [] t154699 = true := by
  decide +kernel
def t154698 : CertTree := (.branch false t184251 [(2,t184252),(8,t184253)])
theorem t154698_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,10,8,0,7,2] [] [] t154698 = true := by
  dsimp only [t154698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184251_ok,t184252_ok,t184253_ok]
  decide +kernel
def t154697 : CertTree := (.conflictDup 1 4 6 8)
theorem t154697_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,10,8,0,7,2] [] [] t154697 = true := by
  decide +kernel
def t154696 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154696_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,10,8,0,7,2] [11] [] t154696 = true := by
  decide +kernel
def t154695 : CertTree := (.conflictDup 3 6 7 9)
theorem t154695_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,0,8,11,7,2] [] [] t154695 = true := by
  decide +kernel
def t154694 : CertTree := (.conflictDup 3 6 6 8)
theorem t154694_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,11,8,0,7,2] [] [] t154694 = true := by
  decide +kernel
def t154693 : CertTree := (.conflictDup 0 3 3 5)
theorem t154693_ok : checkTreeNode 12 85 12 [4,1,11,6,10,3,0,8,0,7,2] [] [] t154693 = true := by
  decide +kernel
def t154692 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154692_ok : checkTreeNode 12 85 12 [4,1,0,6,10,3,0,8,0,7,2] [11] [] t154692 = true := by
  decide +kernel
def t154691 : CertTree := (.branch false t184247 [(2,t184248),(4,t184249),(7,t184250)])
theorem t154691_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,8,0,10,7,2] [] [] t154691 = true := by
  dsimp only [t154691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184247_ok,t184248_ok,t184249_ok,t184250_ok]
  decide +kernel
def t154690 : CertTree := (.branch false t184243 [(2,t184244),(4,t184245),(8,t184246)])
theorem t154690_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,8,10,0,7,2] [] [] t154690 = true := by
  dsimp only [t154690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184243_ok,t184244_ok,t184245_ok,t184246_ok]
  decide +kernel
def t154689 : CertTree := (.branch false t184239 [(2,t184240),(6,t184241),(8,t184242)])
theorem t154689_ok : checkTreeNode 12 85 12 [4,1,0,6,8,3,0,10,0,7,2] [] [] t154689 = true := by
  dsimp only [t154689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184239_ok,t184240_ok,t184241_ok,t184242_ok]
  decide +kernel
def t154688 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154688_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,11,9,7,8,2] [] [] t154688 = true := by
  decide +kernel
def t154687 : CertTree := (.conflictDup 3 5 8 11)
theorem t154687_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,0,9,7,8,2] [] [] t154687 = true := by
  decide +kernel
def t154686 : CertTree := (.conflictDup 2 4 8 11)
theorem t154686_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,0,9,7,8,2] [] [] t154686 = true := by
  decide +kernel
def t154685 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154685_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,0,9,7,8,2] [11] [] t154685 = true := by
  decide +kernel
def t154684 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t154684_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,9,11,7,8,2] [] [] t154684 = true := by
  decide +kernel
def t154683 : CertTree := (.conflictDup 3 5 8 11)
theorem t154683_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,9,0,7,8,2] [] [] t154683 = true := by
  decide +kernel
def t154682 : CertTree := (.conflictDup 2 4 8 11)
theorem t154682_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,9,0,7,8,2] [] [] t154682 = true := by
  decide +kernel
def t154681 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154681_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,9,0,7,8,2] [11] [] t154681 = true := by
  decide +kernel
def t154680 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154680_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,11,7,9,8,2] [] [] t154680 = true := by
  decide +kernel
def t154679 : CertTree := (.conflictDup 3 5 8 10)
theorem t154679_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,0,7,9,8,2] [] [] t154679 = true := by
  decide +kernel
def t154678 : CertTree := (.conflictDup 2 4 8 10)
theorem t154678_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,0,7,9,8,2] [] [] t154678 = true := by
  decide +kernel
def t154677 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154677_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,0,7,9,8,2] [11] [] t154677 = true := by
  decide +kernel
def t154676 : CertTree := (.conflictDup 5 8 8 10)
theorem t154676_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,9,7,11,8,2] [] [] t154676 = true := by
  decide +kernel
def t154675 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t154675_ok : checkTreeNode 12 85 12 [4,1,0,6,11,3,9,7,0,8,2] [] [] t154675 = true := by
  decide +kernel
def t154674 : CertTree := (.conflictDup 0 3 6 8)
theorem t154674_ok : checkTreeNode 12 85 12 [4,1,11,6,0,3,9,7,0,8,2] [] [] t154674 = true := by
  decide +kernel
def t154673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154673_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,9,7,0,8,2] [11] [] t154673 = true := by
  decide +kernel
def t154672 : CertTree := (.conflictDup 3 6 7 9)
theorem t154672_ok : checkTreeNode 12 85 12 [4,1,0,6,9,3,0,7,11,8,2] [] [] t154672 = true := by
  decide +kernel
def t154671 : CertTree := (.conflictDup 3 6 6 8)
theorem t154671_ok : checkTreeNode 12 85 12 [4,1,0,6,9,3,11,7,0,8,2] [] [] t154671 = true := by
  decide +kernel
def t154670 : CertTree := (.conflictDup 1 3 4 6)
theorem t154670_ok : checkTreeNode 12 85 12 [4,1,11,6,9,3,0,7,0,8,2] [] [] t154670 = true := by
  decide +kernel
def t154669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154669_ok : checkTreeNode 12 85 12 [4,1,0,6,9,3,0,7,0,8,2] [11] [] t154669 = true := by
  decide +kernel
def t154668 : CertTree := (.branch false t184235 [(2,t184236),(4,t184237),(7,t184238)])
theorem t154668_ok : checkTreeNode 12 85 12 [4,1,0,6,0,3,7,0,8,9,2] [] [] t154668 = true := by
  dsimp only [t154668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184235_ok,t184236_ok,t184237_ok,t184238_ok]
  decide +kernel
def t114749 : CertTree := (.branch false t154725 [(2,t154726),(3,t154727),(6,t154728)])
theorem t114749_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,0,8,7,10,2] [] [] t114749 = true := by
  dsimp only [t114749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154725_ok,t154726_ok,t154727_ok,t154728_ok]
  decide +kernel
def t114748 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t114748_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,10,8,7,0,2] [] [] t114748 = true := by
  decide +kernel
def t114747 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t114747_ok : checkTreeNode 12 85 11 [4,1,0,10,6,3,0,8,7,0,2] [] [] t114747 = true := by
  decide +kernel
def t114746 : CertTree := (.conflictDup 0 3 7 9)
theorem t114746_ok : checkTreeNode 12 85 11 [4,1,10,0,6,3,0,8,7,0,2] [] [] t114746 = true := by
  decide +kernel
def t114745 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t114745_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,0,8,7,0,2] [10] [] t114745 = true := by
  decide +kernel
def t114744 : CertTree := (.branch false t154720 [(2,t154721),(3,t154722),(6,t154723),(8,t154724)])
theorem t114744_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,0,7,0,8,2] [] [] t114744 = true := by
  dsimp only [t114744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154720_ok,t154721_ok,t154722_ok,t154723_ok,t154724_ok]
  decide +kernel
def t114743 : CertTree := (.branch false t154716 [(2,t154717),(3,t154718),(6,t154719)])
theorem t114743_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,0,7,8,10,2] [] [] t114743 = true := by
  dsimp only [t114743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154716_ok,t154717_ok,t154718_ok,t154719_ok]
  decide +kernel
def t114742 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t114742_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,10,7,8,0,2] [] [] t114742 = true := by
  decide +kernel
def t114741 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t114741_ok : checkTreeNode 12 85 11 [4,1,0,10,6,3,0,7,8,0,2] [] [] t114741 = true := by
  decide +kernel
def t114740 : CertTree := (.conflictDup 0 3 7 9)
theorem t114740_ok : checkTreeNode 12 85 11 [4,1,10,0,6,3,0,7,8,0,2] [] [] t114740 = true := by
  decide +kernel
def t114739 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t114739_ok : checkTreeNode 12 85 11 [4,1,0,0,6,3,0,7,8,0,2] [10] [] t114739 = true := by
  decide +kernel
def t114738 : CertTree := (.branch false t154712 [(2,t154713),(4,t154714),(6,t154715)])
theorem t114738_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,10,8,7,2] [] [] t114738 = true := by
  dsimp only [t114738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154712_ok,t154713_ok,t154714_ok,t154715_ok]
  decide +kernel
def t114737 : CertTree := (.branch false t154708 [(2,t154709),(4,t154710),(7,t154711)])
theorem t114737_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,10,0,8,7,2] [] [] t114737 = true := by
  dsimp only [t114737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154708_ok,t154709_ok,t154710_ok,t154711_ok]
  decide +kernel
def t114736 : CertTree := (.branch false t154704 [(2,t154705),(6,t154706),(7,t154707)])
theorem t114736_ok : checkTreeNode 12 85 11 [4,1,0,6,10,3,0,0,8,7,2] [] [] t114736 = true := by
  dsimp only [t114736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154704_ok,t154705_ok,t154706_ok,t154707_ok]
  decide +kernel
def t114735 : CertTree := (.conflictDup 1 4 8 11)
theorem t114735_ok : checkTreeNode 12 85 11 [4,1,10,6,0,3,0,0,8,7,2] [] [] t114735 = true := by
  decide +kernel
def t114734 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114734_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,0,8,7,2] [10] [] t114734 = true := by
  decide +kernel
def t114733 : CertTree := (.branch false t154700 [(2,t154701),(4,t154702),(6,t154703)])
theorem t114733_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,8,10,7,2] [] [] t114733 = true := by
  dsimp only [t114733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154700_ok,t154701_ok,t154702_ok,t154703_ok]
  decide +kernel
def t114732 : CertTree := (.branch false t154696 [(2,t154697),(4,t154698),(8,t154699)])
theorem t114732_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,10,8,0,7,2] [] [] t114732 = true := by
  dsimp only [t114732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154696_ok,t154697_ok,t154698_ok,t154699_ok]
  decide +kernel
def t114731 : CertTree := (.branch false t154692 [(2,t154693),(6,t154694),(8,t154695)])
theorem t114731_ok : checkTreeNode 12 85 11 [4,1,0,6,10,3,0,8,0,7,2] [] [] t114731 = true := by
  dsimp only [t114731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154692_ok,t154693_ok,t154694_ok,t154695_ok]
  decide +kernel
def t114730 : CertTree := (.dual 3 [(1,p 0xa9294111ce61a2948)] [])
theorem t114730_ok : checkTreeNode 12 85 11 [4,1,10,6,0,3,0,8,0,7,2] [] [] t114730 = true := by
  decide +kernel
def t114729 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114729_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,8,0,7,2] [10] [] t114729 = true := by
  decide +kernel
def t114728 : CertTree := (.advance 5 7 t154691)
theorem t114728_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,8,0,10,7,2] [] [] t114728 = true := by
  dsimp only [t114728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154691_ok]
  decide +kernel
def t114727 : CertTree := (.advance 5 7 t154690)
theorem t114727_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,8,10,0,7,2] [] [] t114727 = true := by
  dsimp only [t114727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154690_ok]
  decide +kernel
def t114726 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t114726_ok : checkTreeNode 12 85 11 [4,1,0,6,10,3,8,0,0,7,2] [] [] t114726 = true := by
  decide +kernel
def t114725 : CertTree := (.conflictDup 1 3 5 7)
theorem t114725_ok : checkTreeNode 12 85 11 [4,1,10,6,0,3,8,0,0,7,2] [] [] t114725 = true := by
  decide +kernel
def t114724 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114724_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,8,0,0,7,2] [10] [] t114724 = true := by
  decide +kernel
def t114723 : CertTree := (.conflictDup 3 6 8 10)
theorem t114723_ok : checkTreeNode 12 85 11 [4,1,0,6,8,3,0,0,10,7,2] [] [] t114723 = true := by
  decide +kernel
def t114722 : CertTree := (.advance 4 6 t154689)
theorem t114722_ok : checkTreeNode 12 85 11 [4,1,0,6,8,3,0,10,0,7,2] [] [] t114722 = true := by
  dsimp only [t114722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154689_ok]
  decide +kernel
def t114721 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t114721_ok : checkTreeNode 12 85 11 [4,1,0,6,8,3,10,0,0,7,2] [] [] t114721 = true := by
  decide +kernel
def t114720 : CertTree := (.conflictDup 1 3 4 6)
theorem t114720_ok : checkTreeNode 12 85 11 [4,1,10,6,8,3,0,0,0,7,2] [] [] t114720 = true := by
  decide +kernel
def t114719 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t114719_ok : checkTreeNode 12 85 11 [4,1,0,6,8,3,0,0,0,7,2] [10] [] t114719 = true := by
  decide +kernel
def t114718 : CertTree := (.branch false t154685 [(2,t154686),(4,t154687),(6,t154688)])
theorem t114718_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,9,7,8,2] [] [] t114718 = true := by
  dsimp only [t114718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154685_ok,t154686_ok,t154687_ok,t154688_ok]
  decide +kernel
def t114717 : CertTree := (.branch false t154681 [(2,t154682),(4,t154683),(7,t154684)])
theorem t114717_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,9,0,7,8,2] [] [] t114717 = true := by
  dsimp only [t114717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154681_ok,t154682_ok,t154683_ok,t154684_ok]
  decide +kernel
def t114716 : CertTree := (.conflictDup 6 8 8 11)
theorem t114716_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,10,8,7,9,2] [] [] t114716 = true := by
  decide +kernel
def t114715 : CertTree := (.conflictDup 3 5 8 10)
theorem t114715_ok : checkTreeNode 12 85 11 [4,1,0,6,10,3,0,8,7,9,2] [] [] t114715 = true := by
  decide +kernel
def t114714 : CertTree := (.conflictDup 1 3 9 11)
theorem t114714_ok : checkTreeNode 12 85 11 [4,1,10,6,0,3,0,8,7,9,2] [] [] t114714 = true := by
  decide +kernel
def t114713 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114713_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,8,7,9,2] [10] [] t114713 = true := by
  decide +kernel
def t114712 : CertTree := (.branch false t154677 [(2,t154678),(4,t154679),(6,t154680)])
theorem t114712_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,7,9,8,2] [] [] t114712 = true := by
  dsimp only [t114712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154677_ok,t154678_ok,t154679_ok,t154680_ok]
  decide +kernel
def t114711 : CertTree := (.branch false t154673 [(2,t154674),(4,t154675),(8,t154676)])
theorem t114711_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,9,7,0,8,2] [] [] t114711 = true := by
  dsimp only [t114711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154673_ok,t154674_ok,t154675_ok,t154676_ok]
  decide +kernel
def t114710 : CertTree := (.branch false t154669 [(2,t154670),(6,t154671),(8,t154672)])
theorem t114710_ok : checkTreeNode 12 85 11 [4,1,0,6,9,3,0,7,0,8,2] [] [] t114710 = true := by
  dsimp only [t114710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154669_ok,t154670_ok,t154671_ok,t154672_ok]
  decide +kernel
def t114709 : CertTree := (.conflictDup 6 8 8 10)
theorem t114709_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,10,7,8,9,2] [] [] t114709 = true := by
  decide +kernel
def t114708 : CertTree := (.conflictDup 3 6 8 11)
theorem t114708_ok : checkTreeNode 12 85 11 [4,1,0,6,10,3,0,7,8,9,2] [] [] t114708 = true := by
  decide +kernel
def t114707 : CertTree := (.conflictDup 1 3 9 11)
theorem t114707_ok : checkTreeNode 12 85 11 [4,1,10,6,0,3,0,7,8,9,2] [] [] t114707 = true := by
  decide +kernel
def t114706 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114706_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,0,7,8,9,2] [10] [] t114706 = true := by
  decide +kernel
def t114705 : CertTree := (.advance 9 11 t154668)
theorem t114705_ok : checkTreeNode 12 85 11 [4,1,0,6,0,3,7,0,8,9,2] [] [] t114705 = true := by
  dsimp only [t114705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154668_ok]
  decide +kernel
def t75559 : CertTree := (.branch false t114745 [(2,t114746),(3,t114747),(6,t114748),(9,t114749)])
theorem t75559_ok : checkTreeNode 12 85 10 [4,1,0,0,6,3,0,8,7,0,2] [] [] t75559 = true := by
  dsimp only [t75559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114745_ok,t114746_ok,t114747_ok,t114748_ok,t114749_ok]
  decide +kernel
def t75558 : CertTree := (.advance 9 11 t114744)
theorem t75558_ok : checkTreeNode 12 85 10 [4,1,0,0,6,3,0,7,0,8,2] [] [] t75558 = true := by
  dsimp only [t75558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114744_ok]
  decide +kernel
def t75557 : CertTree := (.branch false t114739 [(2,t114740),(3,t114741),(6,t114742),(9,t114743)])
theorem t75557_ok : checkTreeNode 12 85 10 [4,1,0,0,6,3,0,7,8,0,2] [] [] t75557 = true := by
  dsimp only [t75557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114739_ok,t114740_ok,t114741_ok,t114742_ok,t114743_ok]
  decide +kernel
def t75556 : CertTree := (.branch false t114734 [(2,t114735),(4,t114736),(6,t114737),(7,t114738)])
theorem t75556_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,0,8,7,2] [] [] t75556 = true := by
  dsimp only [t75556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114734_ok,t114735_ok,t114736_ok,t114737_ok,t114738_ok]
  decide +kernel
def t75555 : CertTree := (.branch false t114729 [(2,t114730),(4,t114731),(6,t114732),(8,t114733)])
theorem t75555_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,8,0,7,2] [] [] t75555 = true := by
  dsimp only [t75555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114729_ok,t114730_ok,t114731_ok,t114732_ok,t114733_ok]
  decide +kernel
def t75554 : CertTree := (.branch false t114724 [(2,t114725),(4,t114726),(7,t114727),(8,t114728)])
theorem t75554_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,0,0,7,2] [] [] t75554 = true := by
  dsimp only [t75554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114724_ok,t114725_ok,t114726_ok,t114727_ok,t114728_ok]
  decide +kernel
def t75553 : CertTree := (.branch false t114719 [(2,t114720),(6,t114721),(7,t114722),(8,t114723)])
theorem t75553_ok : checkTreeNode 12 85 10 [4,1,0,6,8,3,0,0,0,7,2] [] [] t75553 = true := by
  dsimp only [t75553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114719_ok,t114720_ok,t114721_ok,t114722_ok,t114723_ok]
  decide +kernel
def t75552 : CertTree := (.advance 9 11 t114718)
theorem t75552_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,9,7,8,2] [] [] t75552 = true := by
  dsimp only [t75552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114718_ok]
  decide +kernel
def t75551 : CertTree := (.advance 9 11 t114717)
theorem t75551_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,9,0,7,8,2] [] [] t75551 = true := by
  dsimp only [t75551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114717_ok]
  decide +kernel
def t75550 : CertTree := (.conflictDup 3 5 8 10)
theorem t75550_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,0,0,7,8,2] [] [] t75550 = true := by
  decide +kernel
def t75549 : CertTree := (.conflictDup 1 3 9 11)
theorem t75549_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,0,0,7,8,2] [] [] t75549 = true := by
  decide +kernel
def t75548 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75548_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,0,7,8,2] [9] [] t75548 = true := by
  decide +kernel
def t75547 : CertTree := (.branch false t114713 [(2,t114714),(4,t114715),(6,t114716)])
theorem t75547_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,8,7,9,2] [] [] t75547 = true := by
  dsimp only [t75547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114713_ok,t114714_ok,t114715_ok,t114716_ok]
  decide +kernel
def t75546 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75546_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,9,8,7,0,2] [] [] t75546 = true := by
  decide +kernel
def t75545 : CertTree := (.conflictDup 3 5 7 9)
theorem t75545_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,0,8,7,0,2] [] [] t75545 = true := by
  decide +kernel
def t75544 : CertTree := (.conflictDup 2 4 7 9)
theorem t75544_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,0,8,7,0,2] [] [] t75544 = true := by
  decide +kernel
def t75543 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75543_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,8,7,0,2] [9] [] t75543 = true := by
  decide +kernel
def t75542 : CertTree := (.conflictDup 5 7 9 11)
theorem t75542_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,0,7,9,2] [] [] t75542 = true := by
  decide +kernel
def t75541 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75541_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,9,7,0,2] [] [] t75541 = true := by
  decide +kernel
def t75540 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75540_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,8,0,7,0,2] [] [] t75540 = true := by
  decide +kernel
def t75539 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75539_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,8,0,7,0,2] [] [] t75539 = true := by
  decide +kernel
def t75538 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75538_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,0,7,0,2] [9] [] t75538 = true := by
  decide +kernel
def t75537 : CertTree := (.conflictDup 4 6 9 11)
theorem t75537_ok : checkTreeNode 12 85 10 [4,1,0,6,8,3,0,0,7,9,2] [] [] t75537 = true := by
  decide +kernel
def t75536 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75536_ok : checkTreeNode 12 85 10 [4,1,0,6,8,3,0,9,7,0,2] [] [] t75536 = true := by
  decide +kernel
def t75535 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75535_ok : checkTreeNode 12 85 10 [4,1,0,6,8,3,9,0,7,0,2] [] [] t75535 = true := by
  decide +kernel
def t75534 : CertTree := (.conflictDup 0 3 3 5)
theorem t75534_ok : checkTreeNode 12 85 10 [4,1,9,6,8,3,0,0,7,0,2] [] [] t75534 = true := by
  decide +kernel
def t75533 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75533_ok : checkTreeNode 12 85 10 [4,1,0,6,8,3,0,0,7,0,2] [9] [] t75533 = true := by
  decide +kernel
def t75532 : CertTree := (.advance 9 11 t114712)
theorem t75532_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,7,9,8,2] [] [] t75532 = true := by
  dsimp only [t75532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114712_ok]
  decide +kernel
def t75531 : CertTree := (.advance 9 11 t114711)
theorem t75531_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,9,7,0,8,2] [] [] t75531 = true := by
  dsimp only [t75531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114711_ok]
  decide +kernel
def t75530 : CertTree := (.advance 9 11 t114710)
theorem t75530_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,0,7,0,8,2] [] [] t75530 = true := by
  dsimp only [t75530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114710_ok]
  decide +kernel
def t75529 : CertTree := (.conflictDup 1 3 9 11)
theorem t75529_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,0,7,0,8,2] [] [] t75529 = true := by
  decide +kernel
def t75528 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75528_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,7,0,8,2] [9] [] t75528 = true := by
  decide +kernel
def t75527 : CertTree := (.branch false t114706 [(2,t114707),(4,t114708),(6,t114709)])
theorem t75527_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,7,8,9,2] [] [] t75527 = true := by
  dsimp only [t75527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114706_ok,t114707_ok,t114708_ok,t114709_ok]
  decide +kernel
def t75526 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75526_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,9,7,8,0,2] [] [] t75526 = true := by
  decide +kernel
def t75525 : CertTree := (.conflictDup 3 5 7 9)
theorem t75525_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,0,7,8,0,2] [] [] t75525 = true := by
  decide +kernel
def t75524 : CertTree := (.conflictDup 2 4 7 9)
theorem t75524_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,0,7,8,0,2] [] [] t75524 = true := by
  decide +kernel
def t75523 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75523_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,0,7,8,0,2] [9] [] t75523 = true := by
  decide +kernel
def t75522 : CertTree := (.conflictDup 5 7 9 11)
theorem t75522_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,7,0,9,2] [] [] t75522 = true := by
  decide +kernel
def t75521 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75521_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,7,9,0,2] [] [] t75521 = true := by
  decide +kernel
def t75520 : CertTree := (.conflictDup 3 5 6 8)
theorem t75520_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,8,7,0,0,2] [] [] t75520 = true := by
  decide +kernel
def t75519 : CertTree := (.conflictDup 2 4 6 8)
theorem t75519_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,8,7,0,0,2] [] [] t75519 = true := by
  decide +kernel
def t75518 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75518_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,8,7,0,0,2] [9] [] t75518 = true := by
  decide +kernel
def t75517 : CertTree := (.advance 5 7 t114705)
theorem t75517_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,7,0,8,9,2] [] [] t75517 = true := by
  dsimp only [t75517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114705_ok]
  decide +kernel
def t75516 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75516_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,7,9,8,0,2] [] [] t75516 = true := by
  decide +kernel
def t75515 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75515_ok : checkTreeNode 12 85 10 [4,1,0,6,9,3,7,0,8,0,2] [] [] t75515 = true := by
  decide +kernel
def t75514 : CertTree := (.conflictDup 1 3 5 7)
theorem t75514_ok : checkTreeNode 12 85 10 [4,1,9,6,0,3,7,0,8,0,2] [] [] t75514 = true := by
  decide +kernel
def t75513 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75513_ok : checkTreeNode 12 85 10 [4,1,0,6,0,3,7,0,8,0,2] [9] [] t75513 = true := by
  decide +kernel
def t40679 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t40679_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,0,7,8,2] [] [] t40679 = true := by
  decide +kernel
def t40678 : CertTree := (.advance 4 6 t75559)
theorem t40678_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,8,7,0,2] [] [] t40678 = true := by
  dsimp only [t40678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75559_ok]
  decide +kernel
def t40677 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40677_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,8,0,7,0,2] [] [] t40677 = true := by
  decide +kernel
def t40676 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40676_ok : checkTreeNode 12 85 9 [4,1,0,8,6,3,0,0,7,0,2] [] [] t40676 = true := by
  decide +kernel
def t40675 : CertTree := (.conflictDup 1 3 4 6)
theorem t40675_ok : checkTreeNode 12 85 9 [4,1,8,0,6,3,0,0,7,0,2] [] [] t40675 = true := by
  decide +kernel
def t40674 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40674_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,0,7,0,2] [8] [] t40674 = true := by
  decide +kernel
def t40673 : CertTree := (.advance 4 6 t75558)
theorem t40673_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,7,0,8,2] [] [] t40673 = true := by
  dsimp only [t40673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75558_ok]
  decide +kernel
def t40672 : CertTree := (.advance 4 6 t75557)
theorem t40672_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,7,8,0,2] [] [] t40672 = true := by
  dsimp only [t40672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75557_ok]
  decide +kernel
def t40671 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40671_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,8,7,0,0,2] [] [] t40671 = true := by
  decide +kernel
def t40670 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40670_ok : checkTreeNode 12 85 9 [4,1,0,8,6,3,0,7,0,0,2] [] [] t40670 = true := by
  decide +kernel
def t40669 : CertTree := (.conflictDup 1 3 4 6)
theorem t40669_ok : checkTreeNode 12 85 9 [4,1,8,0,6,3,0,7,0,0,2] [] [] t40669 = true := by
  decide +kernel
def t40668 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40668_ok : checkTreeNode 12 85 9 [4,1,0,0,6,3,0,7,0,0,2] [8] [] t40668 = true := by
  decide +kernel
def t40667 : CertTree := (.advance 9 11 t75556)
theorem t40667_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,0,8,7,2] [] [] t40667 = true := by
  dsimp only [t40667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75556_ok]
  decide +kernel
def t40666 : CertTree := (.advance 9 11 t75555)
theorem t40666_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,8,0,7,2] [] [] t40666 = true := by
  dsimp only [t40666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75555_ok]
  decide +kernel
def t40665 : CertTree := (.advance 9 11 t75554)
theorem t40665_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,8,0,0,7,2] [] [] t40665 = true := by
  dsimp only [t40665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75554_ok]
  decide +kernel
def t40664 : CertTree := (.advance 9 11 t75553)
theorem t40664_ok : checkTreeNode 12 85 9 [4,1,0,6,8,3,0,0,0,7,2] [] [] t40664 = true := by
  dsimp only [t40664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75553_ok]
  decide +kernel
def t40663 : CertTree := (.conflictDup 1 3 9 11)
theorem t40663_ok : checkTreeNode 12 85 9 [4,1,8,6,0,3,0,0,0,7,2] [] [] t40663 = true := by
  decide +kernel
def t40662 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t40662_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,0,0,7,2] [8] [] t40662 = true := by
  decide +kernel
def t40661 : CertTree := (.branch false t75548 [(2,t75549),(4,t75550),(6,t75551),(7,t75552)])
theorem t40661_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,0,7,8,2] [] [] t40661 = true := by
  dsimp only [t40661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75548_ok,t75549_ok,t75550_ok,t75551_ok,t75552_ok]
  decide +kernel
def t40660 : CertTree := (.branch false t75543 [(2,t75544),(4,t75545),(6,t75546),(9,t75547)])
theorem t40660_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,8,7,0,2] [] [] t40660 = true := by
  dsimp only [t40660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75543_ok,t75544_ok,t75545_ok,t75546_ok,t75547_ok]
  decide +kernel
def t40659 : CertTree := (.branch false t75538 [(2,t75539),(4,t75540),(7,t75541),(9,t75542)])
theorem t40659_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,8,0,7,0,2] [] [] t40659 = true := by
  dsimp only [t40659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75538_ok,t75539_ok,t75540_ok,t75541_ok,t75542_ok]
  decide +kernel
def t40658 : CertTree := (.branch false t75533 [(2,t75534),(6,t75535),(7,t75536),(9,t75537)])
theorem t40658_ok : checkTreeNode 12 85 9 [4,1,0,6,8,3,0,0,7,0,2] [] [] t40658 = true := by
  dsimp only [t40658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75533_ok,t75534_ok,t75535_ok,t75536_ok,t75537_ok]
  decide +kernel
def t40657 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t40657_ok : checkTreeNode 12 85 9 [4,1,8,6,0,3,0,0,7,0,2] [] [] t40657 = true := by
  decide +kernel
def t40656 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40656_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,0,7,0,2] [8] [] t40656 = true := by
  decide +kernel
def t40655 : CertTree := (.branch false t75528 [(2,t75529),(4,t75530),(6,t75531),(8,t75532)])
theorem t40655_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,7,0,8,2] [] [] t40655 = true := by
  dsimp only [t40655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75528_ok,t75529_ok,t75530_ok,t75531_ok,t75532_ok]
  decide +kernel
def t40654 : CertTree := (.branch false t75523 [(2,t75524),(4,t75525),(6,t75526),(9,t75527)])
theorem t40654_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,7,8,0,2] [] [] t40654 = true := by
  dsimp only [t40654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75523_ok,t75524_ok,t75525_ok,t75526_ok,t75527_ok]
  decide +kernel
def t40653 : CertTree := (.branch false t75518 [(2,t75519),(4,t75520),(8,t75521),(9,t75522)])
theorem t40653_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,8,7,0,0,2] [] [] t40653 = true := by
  dsimp only [t40653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75518_ok,t75519_ok,t75520_ok,t75521_ok,t75522_ok]
  decide +kernel
def t40652 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40652_ok : checkTreeNode 12 85 9 [4,1,0,6,8,3,0,7,0,0,2] [] [] t40652 = true := by
  decide +kernel
def t40651 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40651_ok : checkTreeNode 12 85 9 [4,1,8,6,0,3,0,7,0,0,2] [] [] t40651 = true := by
  decide +kernel
def t40650 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40650_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,0,7,0,0,2] [8] [] t40650 = true := by
  decide +kernel
def t40649 : CertTree := (.conflictDup 5 7 9 11)
theorem t40649_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,7,0,0,8,2] [] [] t40649 = true := by
  decide +kernel
def t40648 : CertTree := (.branch false t75513 [(2,t75514),(4,t75515),(7,t75516),(9,t75517)])
theorem t40648_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,7,0,8,0,2] [] [] t40648 = true := by
  dsimp only [t40648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75513_ok,t75514_ok,t75515_ok,t75516_ok,t75517_ok]
  decide +kernel
def t40647 : CertTree := (.dual 9997 [(208,p 0x175cb4a05a4e2d2622414834618830c2),(417,p 0x175cb4a04a4e252622394824418820c2),(833,p 0xbae4a5025271e314824418820c2)] [])
theorem t40647_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,7,8,0,0,2] [] [] t40647 = true := by
  decide +kernel
def t40646 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40646_ok : checkTreeNode 12 85 9 [4,1,0,6,8,3,7,0,0,0,2] [] [] t40646 = true := by
  decide +kernel
def t40645 : CertTree := (.dual 10000 [(714,p 0x2eba64a0e21061e3148),(715,p 0x2eba6420e21061a2948),(714,p 0x175d121071a2948),(714,p 0x174d121071a2948),(714,p 0x264210)] [])
theorem t40645_ok : checkTreeNode 12 85 9 [4,1,8,6,0,3,7,0,0,0,2] [] [] t40645 = true := by
  decide +kernel
def t40644 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40644_ok : checkTreeNode 12 85 9 [4,1,0,6,0,3,7,0,0,0,2] [8] [] t40644 = true := by
  decide +kernel
def t19991 : CertTree := (.conflictDup 4 6 9 11)
theorem t19991_ok : checkTreeNode 12 85 8 [4,1,0,0,6,3,0,0,0,7,2] [] [] t19991 = true := by
  decide +kernel
def t19990 : CertTree := (.branch false t40674 [(2,t40675),(3,t40676),(6,t40677),(7,t40678),(9,t40679)])
theorem t19990_ok : checkTreeNode 12 85 8 [4,1,0,0,6,3,0,0,7,0,2] [] [] t19990 = true := by
  dsimp only [t19990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40674_ok,t40675_ok,t40676_ok,t40677_ok,t40678_ok,t40679_ok]
  decide +kernel
def t19989 : CertTree := (.branch false t40668 [(2,t40669),(3,t40670),(6,t40671),(8,t40672),(9,t40673)])
theorem t19989_ok : checkTreeNode 12 85 8 [4,1,0,0,6,3,0,7,0,0,2] [] [] t19989 = true := by
  dsimp only [t19989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40668_ok,t40669_ok,t40670_ok,t40671_ok,t40672_ok,t40673_ok]
  decide +kernel
def t19988 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t19988_ok : checkTreeNode 12 85 8 [4,1,0,0,6,3,7,0,0,0,2] [] [] t19988 = true := by
  decide +kernel
def t19987 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19987_ok : checkTreeNode 12 85 8 [4,1,0,7,6,3,0,0,0,0,2] [] [] t19987 = true := by
  decide +kernel
def t19986 : CertTree := (.dual 10004 [(690,p 0x2ebae992730839478c41862083102),(1034,p 0x174d13c73982108),(1035,p 0x2e9a239ce),(689,p 0x2a9a239ce),(1035,p 0xaa64210)] [])
theorem t19986_ok : checkTreeNode 12 85 8 [4,1,7,0,6,3,0,0,0,0,2] [] [] t19986 = true := by
  decide +kernel
def t19985 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19985_ok : checkTreeNode 12 85 8 [4,1,0,0,6,3,0,0,0,0,2] [7] [] t19985 = true := by
  decide +kernel
def t19984 : CertTree := (.branch false t40662 [(2,t40663),(4,t40664),(6,t40665),(7,t40666),(8,t40667)])
theorem t19984_ok : checkTreeNode 12 85 8 [4,1,0,6,0,3,0,0,0,7,2] [] [] t19984 = true := by
  dsimp only [t19984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40662_ok,t40663_ok,t40664_ok,t40665_ok,t40666_ok,t40667_ok]
  decide +kernel
def t19983 : CertTree := (.branch false t40656 [(2,t40657),(4,t40658),(6,t40659),(7,t40660),(9,t40661)])
theorem t19983_ok : checkTreeNode 12 85 8 [4,1,0,6,0,3,0,0,7,0,2] [] [] t19983 = true := by
  dsimp only [t19983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40656_ok,t40657_ok,t40658_ok,t40659_ok,t40660_ok,t40661_ok]
  decide +kernel
def t19982 : CertTree := (.branch false t40650 [(2,t40651),(4,t40652),(6,t40653),(8,t40654),(9,t40655)])
theorem t19982_ok : checkTreeNode 12 85 8 [4,1,0,6,0,3,0,7,0,0,2] [] [] t19982 = true := by
  dsimp only [t19982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40650_ok,t40651_ok,t40652_ok,t40653_ok,t40654_ok,t40655_ok]
  decide +kernel
def t19981 : CertTree := (.branch false t40644 [(2,t40645),(4,t40646),(7,t40647),(8,t40648),(9,t40649)])
theorem t19981_ok : checkTreeNode 12 85 8 [4,1,0,6,0,3,7,0,0,0,2] [] [] t19981 = true := by
  dsimp only [t19981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40644_ok,t40645_ok,t40646_ok,t40647_ok,t40648_ok,t40649_ok]
  decide +kernel
def t19980 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19980_ok : checkTreeNode 12 85 8 [4,1,0,6,7,3,0,0,0,0,2] [] [] t19980 = true := by
  decide +kernel
def t19979 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19979_ok : checkTreeNode 12 85 8 [4,1,7,6,0,3,0,0,0,0,2] [] [] t19979 = true := by
  decide +kernel
def t19978 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19978_ok : checkTreeNode 12 85 8 [4,1,0,6,0,3,0,0,0,0,2] [7] [] t19978 = true := by
  decide +kernel
def t9130 : CertTree := (.branch false t19985 [(2,t19986),(3,t19987),(6,t19988),(7,t19989),(8,t19990),(9,t19991)])
theorem t9130_ok : checkTreeNode 12 85 7 [4,1,0,0,6,3,0,0,0,0,2] [] [] t9130 = true := by
  dsimp only [t9130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19985_ok,t19986_ok,t19987_ok,t19988_ok,t19989_ok,t19990_ok,t19991_ok]
  decide +kernel
def t9129 : CertTree := (.branch false t19978 [(2,t19979),(4,t19980),(6,t19981),(7,t19982),(8,t19983),(9,t19984)])
theorem t9129_ok : checkTreeNode 12 85 7 [4,1,0,6,0,3,0,0,0,0,2] [] [] t9129 = true := by
  dsimp only [t9129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19978_ok,t19979_ok,t19980_ok,t19981_ok,t19982_ok,t19983_ok,t19984_ok]
  decide +kernel
end Pure12L85
