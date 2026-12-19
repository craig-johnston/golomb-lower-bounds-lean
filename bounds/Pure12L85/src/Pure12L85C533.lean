import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203128 : CertTree := (.conflictDup 3 6 7 10)
theorem t203128_ok : checkTreeNode 12 85 15 [1,3,0,8,13,5,6,14,10,2,7] [] [] t203128 = true := by
  decide +kernel
def t203127 : CertTree := (.conflictDup 0 3 4 6)
theorem t203127_ok : checkTreeNode 12 85 15 [1,3,14,8,13,5,6,0,10,2,7] [] [] t203127 = true := by
  decide +kernel
def t203126 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203126_ok : checkTreeNode 12 85 15 [1,3,0,8,13,5,6,0,10,2,7] [14] [] t203126 = true := by
  decide +kernel
def t203125 : CertTree := (.conflictDup 4 7 7 9)
theorem t203125_ok : checkTreeNode 12 85 15 [1,3,0,6,11,5,8,14,10,2,7] [] [] t203125 = true := by
  decide +kernel
def t203124 : CertTree := (.conflictDup 0 4 4 7)
theorem t203124_ok : checkTreeNode 12 85 15 [1,3,14,6,11,5,8,0,10,2,7] [] [] t203124 = true := by
  decide +kernel
def t203123 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203123_ok : checkTreeNode 12 85 15 [1,3,0,6,11,5,8,0,10,2,7] [14] [] t203123 = true := by
  decide +kernel
def t190173 : CertTree := (.conflictDup 3 5 8 11)
theorem t190173_ok : checkTreeNode 12 85 14 [1,3,0,10,12,5,6,8,13,2,7] [] [] t190173 = true := by
  decide +kernel
def t190172 : CertTree := (.conflictDup 2 4 4 7)
theorem t190172_ok : checkTreeNode 12 85 14 [1,3,13,10,12,5,6,8,0,2,7] [] [] t190172 = true := by
  decide +kernel
def t190171 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190171_ok : checkTreeNode 12 85 14 [1,3,0,10,12,5,6,8,0,2,7] [13] [] t190171 = true := by
  decide +kernel
def t190170 : CertTree := (.conflictDup 6 8 8 11)
theorem t190170_ok : checkTreeNode 12 85 14 [1,3,0,8,0,5,6,13,10,2,7] [] [] t190170 = true := by
  decide +kernel
def t190169 : CertTree := (.branch false t203126 [(2,t203127),(7,t203128)])
theorem t190169_ok : checkTreeNode 12 85 14 [1,3,0,8,13,5,6,0,10,2,7] [] [] t190169 = true := by
  dsimp only [t190169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203126_ok,t203127_ok,t203128_ok]
  decide +kernel
def t190168 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t190168_ok : checkTreeNode 12 85 14 [1,3,13,8,0,5,6,0,10,2,7] [] [] t190168 = true := by
  decide +kernel
def t190167 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190167_ok : checkTreeNode 12 85 14 [1,3,0,8,0,5,6,0,10,2,7] [13] [] t190167 = true := by
  decide +kernel
def t190166 : CertTree := (.conflictDup 3 6 7 10)
theorem t190166_ok : checkTreeNode 12 85 14 [1,3,0,8,12,5,6,10,13,2,7] [] [] t190166 = true := by
  decide +kernel
def t190165 : CertTree := (.conflictDup 1 3 6 8)
theorem t190165_ok : checkTreeNode 12 85 14 [1,3,13,8,12,5,6,10,0,2,7] [] [] t190165 = true := by
  decide +kernel
def t190164 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190164_ok : checkTreeNode 12 85 14 [1,3,0,8,12,5,6,10,0,2,7] [13] [] t190164 = true := by
  decide +kernel
def t190163 : CertTree := (.branch false t203123 [(2,t203124),(7,t203125)])
theorem t190163_ok : checkTreeNode 12 85 14 [1,3,0,6,11,5,8,0,10,2,7] [] [] t190163 = true := by
  dsimp only [t190163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203123_ok,t203124_ok,t203125_ok]
  decide +kernel
def t164343 : CertTree := (.conflictDup 6 8 8 10)
theorem t164343_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,8,12,2,7] [] [] t164343 = true := by
  decide +kernel
def t164342 : CertTree := (.branch false t190171 [(2,t190172),(8,t190173)])
theorem t164342_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,6,8,0,2,7] [] [] t164342 = true := by
  dsimp only [t164342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190171_ok,t190172_ok,t190173_ok]
  decide +kernel
def t164341 : CertTree := (.dual 2 [(1,p 0xa4a4314a)] [])
theorem t164341_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,6,8,0,2,7] [] [] t164341 = true := by
  decide +kernel
def t164340 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t164340_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,8,0,2,7] [12] [] t164340 = true := by
  decide +kernel
def t164339 : CertTree := (.branch false t190167 [(2,t190168),(4,t190169),(7,t190170)])
theorem t164339_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,0,10,2,7] [] [] t164339 = true := by
  dsimp only [t164339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190167_ok,t190168_ok,t190169_ok,t190170_ok]
  decide +kernel
def t164338 : CertTree := (.conflictDup 5 8 8 11)
theorem t164338_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,10,12,2,7] [] [] t164338 = true := by
  decide +kernel
def t164337 : CertTree := (.branch false t190164 [(2,t190165),(8,t190166)])
theorem t164337_ok : checkTreeNode 12 85 13 [1,3,0,8,12,5,6,10,0,2,7] [] [] t164337 = true := by
  dsimp only [t164337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190164_ok,t190165_ok,t190166_ok]
  decide +kernel
def t164336 : CertTree := (.conflictDup 0 3 6 8)
theorem t164336_ok : checkTreeNode 12 85 13 [1,3,12,8,0,5,6,10,0,2,7] [] [] t164336 = true := by
  decide +kernel
def t164335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t164335_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,10,0,2,7] [12] [] t164335 = true := by
  decide +kernel
def t164334 : CertTree := (.conflictDup 4 7 8 11)
theorem t164334_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,0,12,2,7] [] [] t164334 = true := by
  decide +kernel
def t164333 : CertTree := (.conflictDup 3 5 6 8)
theorem t164333_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,12,0,2,7] [] [] t164333 = true := by
  decide +kernel
def t164332 : CertTree := (.conflictDup 1 3 4 6)
theorem t164332_ok : checkTreeNode 12 85 13 [1,3,12,8,10,5,6,0,0,2,7] [] [] t164332 = true := by
  decide +kernel
def t164331 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t164331_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,0,0,2,7] [12] [] t164331 = true := by
  decide +kernel
def t164330 : CertTree := (.conflictDup 4 7 8 11)
theorem t164330_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,10,8,12,2,7] [] [] t164330 = true := by
  decide +kernel
def t164329 : CertTree := (.conflictDup 3 5 6 8)
theorem t164329_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,10,8,0,2,7] [] [] t164329 = true := by
  decide +kernel
def t164328 : CertTree := (.conflictDup 1 3 5 7)
theorem t164328_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,10,8,0,2,7] [] [] t164328 = true := by
  decide +kernel
def t164327 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t164327_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,10,8,0,2,7] [12] [] t164327 = true := by
  decide +kernel
def t164326 : CertTree := (.conflictDup 3 6 8 11)
theorem t164326_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,8,12,2,7] [] [] t164326 = true := by
  decide +kernel
def t164325 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t164325_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,12,8,0,2,7] [] [] t164325 = true := by
  decide +kernel
def t164324 : CertTree := (.conflictDup 0 3 3 5)
theorem t164324_ok : checkTreeNode 12 85 13 [1,3,12,10,6,5,0,8,0,2,7] [] [] t164324 = true := by
  decide +kernel
def t164323 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164323_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,8,0,2,7] [12] [] t164323 = true := by
  decide +kernel
def t164322 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t164322_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,11,12,8,2,7] [] [] t164322 = true := by
  decide +kernel
def t164321 : CertTree := (.conflictDup 4 6 8 11)
theorem t164321_ok : checkTreeNode 12 85 13 [1,3,0,6,12,5,11,0,8,2,7] [] [] t164321 = true := by
  decide +kernel
def t164320 : CertTree := (.conflictDup 0 3 5 7)
theorem t164320_ok : checkTreeNode 12 85 13 [1,3,12,6,0,5,11,0,8,2,7] [] [] t164320 = true := by
  decide +kernel
def t164319 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164319_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,11,0,8,2,7] [12] [] t164319 = true := by
  decide +kernel
def t164318 : CertTree := (.conflictDup 3 6 7 10)
theorem t164318_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,10,8,12,2,7] [] [] t164318 = true := by
  decide +kernel
def t164317 : CertTree := (.conflictDup 2 4 6 8)
theorem t164317_ok : checkTreeNode 12 85 13 [1,3,12,6,11,5,10,8,0,2,7] [] [] t164317 = true := by
  decide +kernel
def t164316 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164316_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,10,8,0,2,7] [12] [] t164316 = true := by
  decide +kernel
def t164315 : CertTree := (.advance 5 7 t190163)
theorem t164315_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,8,0,10,2,7] [] [] t164315 = true := by
  dsimp only [t164315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190163_ok]
  decide +kernel
def t164314 : CertTree := (.conflictDup 4 7 7 10)
theorem t164314_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,8,10,12,2,7] [] [] t164314 = true := by
  decide +kernel
def t164313 : CertTree := (.conflictDup 2 4 6 8)
theorem t164313_ok : checkTreeNode 12 85 13 [1,3,12,6,11,5,8,10,0,2,7] [] [] t164313 = true := by
  decide +kernel
def t164312 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164312_ok : checkTreeNode 12 85 13 [1,3,0,6,11,5,8,10,0,2,7] [12] [] t164312 = true := by
  decide +kernel
def t164311 : CertTree := (.conflictDup 3 6 8 11)
theorem t164311_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,11,12,2,7] [] [] t164311 = true := by
  decide +kernel
def t164310 : CertTree := (.conflictDup 1 3 4 6)
theorem t164310_ok : checkTreeNode 12 85 13 [1,3,12,6,10,5,8,11,0,2,7] [] [] t164310 = true := by
  decide +kernel
def t164309 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164309_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,8,11,0,2,7] [12] [] t164309 = true := by
  decide +kernel
def t127097 : CertTree := (.branch false t164340 [(2,t164341),(4,t164342),(8,t164343)])
theorem t127097_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,6,8,0,2,7] [] [] t127097 = true := by
  dsimp only [t127097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164340_ok,t164341_ok,t164342_ok,t164343_ok]
  decide +kernel
def t127096 : CertTree := (.advance 8 10 t164339)
theorem t127096_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,6,0,10,2,7] [] [] t127096 = true := by
  dsimp only [t127096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164339_ok]
  decide +kernel
def t127095 : CertTree := (.branch false t164335 [(2,t164336),(4,t164337),(8,t164338)])
theorem t127095_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,6,10,0,2,7] [] [] t127095 = true := by
  dsimp only [t127095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164335_ok,t164336_ok,t164337_ok,t164338_ok]
  decide +kernel
def t127094 : CertTree := (.branch false t164331 [(2,t164332),(7,t164333),(8,t164334)])
theorem t127094_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,6,0,0,2,7] [] [] t127094 = true := by
  dsimp only [t127094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164331_ok,t164332_ok,t164333_ok,t164334_ok]
  decide +kernel
def t127093 : CertTree := (.branch false t164327 [(2,t164328),(3,t164329),(8,t164330)])
theorem t127093_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,10,8,0,2,7] [] [] t127093 = true := by
  dsimp only [t127093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164327_ok,t164328_ok,t164329_ok,t164330_ok]
  decide +kernel
def t127092 : CertTree := (.branch false t164323 [(2,t164324),(6,t164325),(8,t164326)])
theorem t127092_ok : checkTreeNode 12 85 12 [1,3,0,10,6,5,0,8,0,2,7] [] [] t127092 = true := by
  dsimp only [t127092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164323_ok,t164324_ok,t164325_ok,t164326_ok]
  decide +kernel
def t127091 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t127091_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,11,8,2,7] [] [] t127091 = true := by
  decide +kernel
def t127090 : CertTree := (.branch false t164319 [(2,t164320),(4,t164321),(7,t164322)])
theorem t127090_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,11,0,8,2,7] [] [] t127090 = true := by
  dsimp only [t127090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164319_ok,t164320_ok,t164321_ok,t164322_ok]
  decide +kernel
def t127089 : CertTree := (.conflictDup 3 5 8 11)
theorem t127089_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,0,0,8,2,7] [] [] t127089 = true := by
  decide +kernel
def t127088 : CertTree := (.conflictDup 2 4 8 11)
theorem t127088_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,0,0,8,2,7] [] [] t127088 = true := by
  decide +kernel
def t127087 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t127087_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,0,8,2,7] [11] [] t127087 = true := by
  decide +kernel
def t127086 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t127086_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,10,8,11,2,7] [] [] t127086 = true := by
  decide +kernel
def t127085 : CertTree := (.branch false t164316 [(2,t164317),(8,t164318)])
theorem t127085_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,10,8,0,2,7] [] [] t127085 = true := by
  dsimp only [t127085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164316_ok,t164317_ok,t164318_ok]
  decide +kernel
def t127084 : CertTree := (.conflictDup 0 3 5 7)
theorem t127084_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,10,8,0,2,7] [] [] t127084 = true := by
  decide +kernel
def t127083 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127083_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,10,8,0,2,7] [11] [] t127083 = true := by
  decide +kernel
def t127082 : CertTree := (.conflictDup 3 6 7 10)
theorem t127082_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,0,8,11,2,7] [] [] t127082 = true := by
  decide +kernel
def t127081 : CertTree := (.conflictDup 3 5 5 7)
theorem t127081_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,11,8,0,2,7] [] [] t127081 = true := by
  decide +kernel
def t127080 : CertTree := (.conflictDup 0 3 4 6)
theorem t127080_ok : checkTreeNode 12 85 12 [1,3,11,6,10,5,0,8,0,2,7] [] [] t127080 = true := by
  decide +kernel
def t127079 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127079_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,0,8,0,2,7] [11] [] t127079 = true := by
  decide +kernel
def t127078 : CertTree := (.conflictDup 6 8 8 11)
theorem t127078_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,11,10,2,7] [] [] t127078 = true := by
  decide +kernel
def t127077 : CertTree := (.advance 8 10 t164315)
theorem t127077_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,8,0,10,2,7] [] [] t127077 = true := by
  dsimp only [t127077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164315_ok]
  decide +kernel
def t127076 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t127076_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,8,0,10,2,7] [] [] t127076 = true := by
  decide +kernel
def t127075 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127075_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,0,10,2,7] [11] [] t127075 = true := by
  decide +kernel
def t127074 : CertTree := (.conflictDup 5 7 8 10)
theorem t127074_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,10,11,2,7] [] [] t127074 = true := by
  decide +kernel
def t127073 : CertTree := (.branch false t164312 [(2,t164313),(8,t164314)])
theorem t127073_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,8,10,0,2,7] [] [] t127073 = true := by
  dsimp only [t127073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164312_ok,t164313_ok,t164314_ok]
  decide +kernel
def t127072 : CertTree := (.dual 3 [(1,p 0x2d291a2948)] [])
theorem t127072_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,8,10,0,2,7] [] [] t127072 = true := by
  decide +kernel
def t127071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127071_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,10,0,2,7] [11] [] t127071 = true := by
  decide +kernel
def t127070 : CertTree := (.conflictDup 5 7 8 10)
theorem t127070_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,0,11,2,7] [] [] t127070 = true := by
  decide +kernel
def t127069 : CertTree := (.branch false t164309 [(2,t164310),(8,t164311)])
theorem t127069_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,11,0,2,7] [] [] t127069 = true := by
  dsimp only [t127069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164309_ok,t164310_ok,t164311_ok]
  decide +kernel
def t127068 : CertTree := (.conflictDup 0 3 4 6)
theorem t127068_ok : checkTreeNode 12 85 12 [1,3,11,6,10,5,8,0,0,2,7] [] [] t127068 = true := by
  decide +kernel
def t127067 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127067_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,8,0,0,2,7] [11] [] t127067 = true := by
  decide +kernel
def t127066 : CertTree := (.conflictDup 4 6 8 10)
theorem t127066_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,0,10,11,2,7] [] [] t127066 = true := by
  decide +kernel
def t127065 : CertTree := (.dual 9997 [(833,p 0xb96940b49c524c34618830c2),(417,p 0x5252)] [])
theorem t127065_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,11,10,0,2,7] [] [] t127065 = true := by
  decide +kernel
def t127064 : CertTree := (.conflictDup 1 3 3 5)
theorem t127064_ok : checkTreeNode 12 85 12 [1,3,11,6,8,5,0,10,0,2,7] [] [] t127064 = true := by
  decide +kernel
def t127063 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127063_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,0,10,0,2,7] [11] [] t127063 = true := by
  decide +kernel
def t127062 : CertTree := (.conflictDup 4 6 8 10)
theorem t127062_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,0,11,2,7] [] [] t127062 = true := by
  decide +kernel
def t127061 : CertTree := (.dual 9997 [(833,p 0xb96940b49c524c34618830c2),(417,p 0x5252)] [])
theorem t127061_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,11,0,2,7] [] [] t127061 = true := by
  decide +kernel
def t127060 : CertTree := (.conflictDup 0 3 5 7)
theorem t127060_ok : checkTreeNode 12 85 12 [1,3,11,6,8,5,10,0,0,2,7] [] [] t127060 = true := by
  decide +kernel
def t127059 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127059_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,0,0,2,7] [11] [] t127059 = true := by
  decide +kernel
def t90173 : CertTree := (.conflictDup 5 8 8 11)
theorem t90173_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,8,10,2,7] [] [] t90173 = true := by
  decide +kernel
def t90172 : CertTree := (.dual 10003 [(667,p 0x2e5a50292712930f24418820c2),(2000,p 0x1494891c318818c2),(3333,p 0x2108)] [])
theorem t90172_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,6,8,0,2,7] [] [] t90172 = true := by
  decide +kernel
def t90171 : CertTree := (.advance 5 7 t127097)
theorem t90171_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,6,8,0,2,7] [] [] t90171 = true := by
  dsimp only [t90171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127097_ok]
  decide +kernel
def t90170 : CertTree := (.conflictDup 0 3 6 8)
theorem t90170_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,6,8,0,2,7] [] [] t90170 = true := by
  decide +kernel
def t90169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90169_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,8,0,2,7] [10] [] t90169 = true := by
  decide +kernel
def t90168 : CertTree := (.advance 5 7 t127096)
theorem t90168_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,0,10,2,7] [] [] t90168 = true := by
  dsimp only [t90168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127096_ok]
  decide +kernel
def t90167 : CertTree := (.advance 5 7 t127095)
theorem t90167_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,10,0,2,7] [] [] t90167 = true := by
  dsimp only [t90167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127095_ok]
  decide +kernel
def t90166 : CertTree := (.advance 5 7 t127094)
theorem t90166_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,6,0,0,2,7] [] [] t90166 = true := by
  dsimp only [t90166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127094_ok]
  decide +kernel
def t90165 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t90165_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,6,0,0,2,7] [] [] t90165 = true := by
  decide +kernel
def t90164 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90164_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,0,0,2,7] [10] [] t90164 = true := by
  decide +kernel
def t90163 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t90163_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,8,10,2,7] [] [] t90163 = true := by
  decide +kernel
def t90162 : CertTree := (.advance 4 6 t127093)
theorem t90162_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,10,8,0,2,7] [] [] t90162 = true := by
  dsimp only [t90162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127093_ok]
  decide +kernel
def t90161 : CertTree := (.advance 4 6 t127092)
theorem t90161_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,0,8,0,2,7] [] [] t90161 = true := by
  dsimp only [t90161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127092_ok]
  decide +kernel
def t90160 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t90160_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,0,8,0,2,7] [] [] t90160 = true := by
  decide +kernel
def t90159 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90159_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,8,0,2,7] [10] [] t90159 = true := by
  decide +kernel
def t90158 : CertTree := (.branch false t127087 [(2,t127088),(4,t127089),(6,t127090),(7,t127091)])
theorem t90158_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,0,8,2,7] [] [] t90158 = true := by
  dsimp only [t90158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127087_ok,t127088_ok,t127089_ok,t127090_ok,t127091_ok]
  decide +kernel
def t90157 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t90157_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,8,10,2,7] [] [] t90157 = true := by
  decide +kernel
def t90156 : CertTree := (.branch false t127083 [(2,t127084),(4,t127085),(8,t127086)])
theorem t90156_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,10,8,0,2,7] [] [] t90156 = true := by
  dsimp only [t90156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127083_ok,t127084_ok,t127085_ok,t127086_ok]
  decide +kernel
def t90155 : CertTree := (.branch false t127079 [(2,t127080),(6,t127081),(8,t127082)])
theorem t90155_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,0,8,0,2,7] [] [] t90155 = true := by
  dsimp only [t90155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127079_ok,t127080_ok,t127081_ok,t127082_ok]
  decide +kernel
def t90154 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t90154_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,0,8,0,2,7] [] [] t90154 = true := by
  decide +kernel
def t90153 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90153_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,8,0,2,7] [10] [] t90153 = true := by
  decide +kernel
def t90152 : CertTree := (.branch false t127075 [(2,t127076),(4,t127077),(7,t127078)])
theorem t90152_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,0,10,2,7] [] [] t90152 = true := by
  dsimp only [t90152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127075_ok,t127076_ok,t127077_ok,t127078_ok]
  decide +kernel
def t90151 : CertTree := (.branch false t127071 [(2,t127072),(4,t127073),(8,t127074)])
theorem t90151_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,10,0,2,7] [] [] t90151 = true := by
  dsimp only [t90151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127071_ok,t127072_ok,t127073_ok,t127074_ok]
  decide +kernel
def t90150 : CertTree := (.branch false t127067 [(2,t127068),(7,t127069),(8,t127070)])
theorem t90150_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,0,0,2,7] [] [] t90150 = true := by
  dsimp only [t90150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127067_ok,t127068_ok,t127069_ok,t127070_ok]
  decide +kernel
def t90149 : CertTree := (.conflictDup 1 3 5 7)
theorem t90149_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,0,0,2,7] [] [] t90149 = true := by
  decide +kernel
def t90148 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90148_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,0,0,2,7] [10] [] t90148 = true := by
  decide +kernel
def t90147 : CertTree := (.conflictDup 3 6 8 11)
theorem t90147_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,0,10,2,7] [] [] t90147 = true := by
  decide +kernel
def t90146 : CertTree := (.branch false t127063 [(2,t127064),(6,t127065),(8,t127066)])
theorem t90146_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,10,0,2,7] [] [] t90146 = true := by
  dsimp only [t90146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127063_ok,t127064_ok,t127065_ok,t127066_ok]
  decide +kernel
def t90145 : CertTree := (.branch false t127059 [(2,t127060),(7,t127061),(8,t127062)])
theorem t90145_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,0,0,2,7] [] [] t90145 = true := by
  dsimp only [t90145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127059_ok,t127060_ok,t127061_ok,t127062_ok]
  decide +kernel
def t90144 : CertTree := (.conflictDup 1 3 4 6)
theorem t90144_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,0,0,2,7] [] [] t90144 = true := by
  decide +kernel
def t90143 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90143_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,0,0,2,7] [10] [] t90143 = true := by
  decide +kernel
def t54328 : CertTree := (.branch false t90169 [(2,t90170),(3,t90171),(4,t90172),(8,t90173)])
theorem t54328_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,8,0,2,7] [] [] t54328 = true := by
  dsimp only [t54328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90169_ok,t90170_ok,t90171_ok,t90172_ok,t90173_ok]
  decide +kernel
def t54327 : CertTree := (.branch false t90164 [(2,t90165),(4,t90166),(7,t90167),(8,t90168)])
theorem t54327_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,0,0,2,7] [] [] t54327 = true := by
  dsimp only [t54327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90164_ok,t90165_ok,t90166_ok,t90167_ok,t90168_ok]
  decide +kernel
def t54326 : CertTree := (.branch false t90159 [(2,t90160),(3,t90161),(6,t90162),(8,t90163)])
theorem t54326_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,8,0,2,7] [] [] t54326 = true := by
  dsimp only [t54326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90159_ok,t90160_ok,t90161_ok,t90162_ok,t90163_ok]
  decide +kernel
def t54325 : CertTree := (.conflictDup 4 6 8 10)
theorem t54325_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,9,2,8] [] [] t54325 = true := by
  decide +kernel
def t54324 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e29261492913c618830c2),(351,p 0xb94940b1c318818c2),(702,p 0x14948b1c318818c2)] [])
theorem t54324_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,9,7,0,2,8] [] [] t54324 = true := by
  decide +kernel
def t54323 : CertTree := (.dual 20 [(2,p 0x5cb4a0a92730839439c834518828c2),(1,p 0x5252)] [])
theorem t54323_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,0,7,0,2,8] [] [] t54323 = true := by
  decide +kernel
def t54322 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468a41852082902),(1,p 0x14948739c2108),(1,p 0x39ce)] [])
theorem t54322_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,0,7,0,2,8] [] [] t54322 = true := by
  decide +kernel
def t54321 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54321_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,0,2,8] [9] [] t54321 = true := by
  decide +kernel
def t54320 : CertTree := (.advance 8 10 t90158)
theorem t54320_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,0,8,2,7] [] [] t54320 = true := by
  dsimp only [t54320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90158_ok]
  decide +kernel
def t54319 : CertTree := (.branch false t90153 [(2,t90154),(4,t90155),(6,t90156),(8,t90157)])
theorem t54319_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,8,0,2,7] [] [] t54319 = true := by
  dsimp only [t54319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90153_ok,t90154_ok,t90155_ok,t90156_ok,t90157_ok]
  decide +kernel
def t54318 : CertTree := (.branch false t90148 [(2,t90149),(4,t90150),(7,t90151),(8,t90152)])
theorem t54318_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,0,0,2,7] [] [] t54318 = true := by
  dsimp only [t54318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90148_ok,t90149_ok,t90150_ok,t90151_ok,t90152_ok]
  decide +kernel
def t54317 : CertTree := (.branch false t90143 [(2,t90144),(6,t90145),(7,t90146),(8,t90147)])
theorem t54317_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,0,0,2,7] [] [] t54317 = true := by
  dsimp only [t54317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90143_ok,t90144_ok,t90145_ok,t90146_ok,t90147_ok]
  decide +kernel
def t28980 : CertTree := (.dual 4 [(1,p 0x4a102c91c318818c2),(1,p 0x842059218c6),(1,p 0x2108162108),(1,p 0x162108)] [])
theorem t28980_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,8,2,7] [] [] t28980 = true := by
  decide +kernel
def t28979 : CertTree := (.advance 9 11 t54328)
theorem t28979_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,8,0,2,7] [] [] t28979 = true := by
  dsimp only [t28979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54328_ok]
  decide +kernel
def t28978 : CertTree := (.dual 9998 [(444,p 0xbae5a0e2d061482913c718838c2),(223,p 0x5d5210710830d1c318818c2),(889,p 0x2e890838b1c318818c2)] [])
theorem t28978_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,6,0,0,2,7] [] [] t28978 = true := by
  decide +kernel
def t28977 : CertTree := (.advance 9 11 t54327)
theorem t28977_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,6,0,0,2,7] [] [] t28977 = true := by
  dsimp only [t28977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54327_ok]
  decide +kernel
def t28976 : CertTree := (.conflictDup 1 3 5 7)
theorem t28976_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,6,0,0,2,7] [] [] t28976 = true := by
  decide +kernel
def t28975 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t28975_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,0,2,7] [8] [] t28975 = true := by
  decide +kernel
def t28974 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28974_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,8,2,7] [] [] t28974 = true := by
  decide +kernel
def t28973 : CertTree := (.advance 9 11 t54326)
theorem t28973_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,8,0,2,7] [] [] t28973 = true := by
  dsimp only [t28973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54326_ok]
  decide +kernel
def t28972 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482913c618830c2),(454,p 0x2e890838d1c318818c2),(455,p 0x2e890838b1c318818c2),(454,p 0x2a890838b1c318818c2)] [])
theorem t28972_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,8,0,0,2,7] [] [] t28972 = true := by
  decide +kernel
def t28971 : CertTree := (.dual 9998 [(417,p 0xbaea94730839441c834618830c2),(416,p 0xbaea90730839439c834618830c2),(1250,p 0xaa239ce)] [])
theorem t28971_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,0,0,0,2,7] [] [] t28971 = true := by
  decide +kernel
def t28970 : CertTree := (.conflictDup 1 3 4 6)
theorem t28970_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,0,0,0,2,7] [] [] t28970 = true := by
  decide +kernel
def t28969 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t28969_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,0,2,7] [8] [] t28969 = true := by
  decide +kernel
def t28968 : CertTree := (.branch false t54321 [(2,t54322),(3,t54323),(6,t54324),(8,t54325)])
theorem t28968_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,0,2,8] [] [] t28968 = true := by
  dsimp only [t28968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54321_ok,t54322_ok,t54323_ok,t54324_ok,t54325_ok]
  decide +kernel
def t28967 : CertTree := (.dual 48 [(2,p 0x2e5ad42d6916b41724e610728f34518828c2),(1,p 0x2e5ad42d6916b41320e60e728d2c418820c2),(2,p 0x2e5ad42d6916b41120e60e728d24418820c2),(3,p 0xb96b50b5a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28967_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,8,2,0] [] [] t28967 = true := by
  decide +kernel
def t28966 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a502d2712930f34518828c2),(1,p 0xb96b5172d2812938d2c418820c2),(2,p 0x5cb5a8b96940d24418820c2),(3,p 0x172d6a16948b1c318818c2),(1,p 0x5cb5a82108),(15,p 0x5ad6)] [])
theorem t28966_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,8,7,0,2,0] [] [] t28966 = true := by
  decide +kernel
def t28965 : CertTree := (.dual 10000 [(833,p 0x172d6a2e5a5054839841ca2c518828c2),(417,p 0x172d6a2e5a5054839841ca24418820c2),(5000,p 0x5ad6)] [])
theorem t28965_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,0,7,0,2,0] [] [] t28965 = true := by
  decide +kernel
def t28964 : CertTree := (.conflictDup 1 3 4 6)
theorem t28964_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,0,7,0,2,0] [] [] t28964 = true := by
  decide +kernel
def t28963 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e610728f34518828c2),(1,p 0x5cb5a8b96941320e60e728d2c418820c2),(2,p 0x5cb5a8b96941120e60e728d24418820c2),(3,p 0xb96b50b4a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28963_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,0,2,0] [8] [] t28963 = true := by
  decide +kernel
def t28962 : CertTree := (.advance 9 11 t54320)
theorem t28962_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,8,2,7] [] [] t28962 = true := by
  dsimp only [t28962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54320_ok]
  decide +kernel
def t28961 : CertTree := (.advance 9 11 t54319)
theorem t28961_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,8,0,2,7] [] [] t28961 = true := by
  dsimp only [t28961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54319_ok]
  decide +kernel
def t28960 : CertTree := (.advance 9 11 t54318)
theorem t28960_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,8,0,0,2,7] [] [] t28960 = true := by
  dsimp only [t28960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54318_ok]
  decide +kernel
def t28959 : CertTree := (.advance 9 11 t54317)
theorem t28959_ok : checkTreeNode 12 85 9 [1,3,0,6,8,5,0,0,0,2,7] [] [] t28959 = true := by
  dsimp only [t28959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54317_ok]
  decide +kernel
def t28958 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t28958_ok : checkTreeNode 12 85 9 [1,3,8,6,0,5,0,0,0,2,7] [] [] t28958 = true := by
  decide +kernel
def t28957 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t28957_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,0,0,2,7] [8] [] t28957 = true := by
  decide +kernel
def t14723 : CertTree := (.branch false t28975 [(2,t28976),(3,t28977),(4,t28978),(7,t28979),(8,t28980)])
theorem t14723_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,0,2,7] [] [] t14723 = true := by
  dsimp only [t14723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28975_ok,t28976_ok,t28977_ok,t28978_ok,t28979_ok,t28980_ok]
  decide +kernel
def t14722 : CertTree := (.dual 10003 [(97,p 0x5cb5a85ad25cb41c5a0c54f34518828c2),(486,p 0x5cb5a85ad25cb41c520c44f24418820c2),(485,p 0x5cb5a85ad254841c420c3cd24418820c2),(291,p 0xb96b50b5a442103491c318818c2),(2330,p 0x5cb5a859218c6)] [])
theorem t14722_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,7,2,0] [] [] t14722 = true := by
  decide +kernel
def t14721 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14721_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,7,0,2,0] [] [] t14721 = true := by
  decide +kernel
def t14720 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14720_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,6,0,0,2,0] [] [] t14720 = true := by
  decide +kernel
def t14719 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14719_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,6,0,0,2,0] [] [] t14719 = true := by
  decide +kernel
def t14718 : CertTree := (.conflictDup 0 3 5 7)
theorem t14718_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,6,0,0,2,0] [] [] t14718 = true := by
  decide +kernel
def t14717 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t14717_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,0,2,0] [7] [] t14717 = true := by
  decide +kernel
def t14716 : CertTree := (.branch false t28969 [(2,t28970),(3,t28971),(6,t28972),(7,t28973),(8,t28974)])
theorem t14716_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,0,2,7] [] [] t14716 = true := by
  dsimp only [t14716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28969_ok,t28970_ok,t28971_ok,t28972_ok,t28973_ok,t28974_ok]
  decide +kernel
def t14715 : CertTree := (.dual 3 [(1,p 0x5cb5a85ad254f1ce60e728d1c318818c2)] [])
theorem t14715_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,7,2,0] [] [] t14715 = true := by
  decide +kernel
def t14714 : CertTree := (.branch false t28963 [(2,t28964),(3,t28965),(6,t28966),(8,t28967),(10,t28968)])
theorem t14714_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,7,0,2,0] [] [] t14714 = true := by
  dsimp only [t14714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28963_ok,t28964_ok,t28965_ok,t28966_ok,t28967_ok,t28968_ok]
  decide +kernel
def t14713 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14713_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,7,0,0,2,0] [] [] t14713 = true := by
  decide +kernel
def t14712 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14712_ok : checkTreeNode 12 85 8 [1,3,0,7,6,5,0,0,0,2,0] [] [] t14712 = true := by
  decide +kernel
def t14711 : CertTree := (.conflictDup 0 3 4 6)
theorem t14711_ok : checkTreeNode 12 85 8 [1,3,7,0,6,5,0,0,0,2,0] [] [] t14711 = true := by
  decide +kernel
def t14710 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t14710_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,0,2,0] [7] [] t14710 = true := by
  decide +kernel
def t14709 : CertTree := (.branch false t28957 [(2,t28958),(4,t28959),(6,t28960),(7,t28961),(8,t28962)])
theorem t14709_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,0,2,7] [] [] t14709 = true := by
  dsimp only [t14709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28957_ok,t28958_ok,t28959_ok,t28960_ok,t28961_ok,t28962_ok]
  decide +kernel
def t14708 : CertTree := (.dual 10002 [(1667,p 0x5cb5a85ad25d120e61e314824418820c2),(1666,p 0xb96b50739c294a)] [])
theorem t14708_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,7,2,0] [] [] t14708 = true := by
  decide +kernel
def t14707 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t14707_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,7,0,2,0] [] [] t14707 = true := by
  decide +kernel
def t14706 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14706_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,7,0,0,2,0] [] [] t14706 = true := by
  decide +kernel
def t14705 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14705_ok : checkTreeNode 12 85 8 [1,3,0,6,7,5,0,0,0,2,0] [] [] t14705 = true := by
  decide +kernel
def t14704 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14704_ok : checkTreeNode 12 85 8 [1,3,7,6,0,5,0,0,0,2,0] [] [] t14704 = true := by
  decide +kernel
def t14703 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t14703_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,0,2,0] [7] [] t14703 = true := by
  decide +kernel
def t6857 : CertTree := (.branch false t14717 [(2,t14718),(3,t14719),(4,t14720),(7,t14721),(8,t14722),(10,t14723)])
theorem t6857_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,6,0,0,2,0] [] [] t6857 = true := by
  dsimp only [t6857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14717_ok,t14718_ok,t14719_ok,t14720_ok,t14721_ok,t14722_ok,t14723_ok]
  decide +kernel
def t6856 : CertTree := (.branch false t14710 [(2,t14711),(3,t14712),(6,t14713),(7,t14714),(8,t14715),(10,t14716)])
theorem t6856_ok : checkTreeNode 12 85 7 [1,3,0,0,6,5,0,0,0,2,0] [] [] t6856 = true := by
  dsimp only [t6856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14710_ok,t14711_ok,t14712_ok,t14713_ok,t14714_ok,t14715_ok,t14716_ok]
  decide +kernel
def t6855 : CertTree := (.branch false t14703 [(2,t14704),(4,t14705),(6,t14706),(7,t14707),(8,t14708),(10,t14709)])
theorem t6855_ok : checkTreeNode 12 85 7 [1,3,0,6,0,5,0,0,0,2,0] [] [] t6855 = true := by
  dsimp only [t6855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14703_ok,t14704_ok,t14705_ok,t14706_ok,t14707_ok,t14708_ok,t14709_ok]
  decide +kernel
end Pure12L85
