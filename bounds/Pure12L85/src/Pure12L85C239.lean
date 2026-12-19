import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208766 : CertTree := (.conflictDup 1 4 8 11)
theorem t208766_ok : checkTreeNode 12 85 16 [1,8,10,3,14,11,5,7,15,2,4] [] [] t208766 = true := by
  decide +kernel
def t208765 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208765_ok : checkTreeNode 12 85 16 [1,8,10,3,14,11,5,7,0,2,4] [15] [] t208765 = true := by
  decide +kernel
def t203319 : CertTree := (.conflictDup 5 7 8 10)
theorem t203319_ok : checkTreeNode 12 85 15 [1,8,10,3,0,11,5,7,14,2,4] [] [] t203319 = true := by
  decide +kernel
def t203318 : CertTree := (.branch false t208765 [(8,t208766)])
theorem t203318_ok : checkTreeNode 12 85 15 [1,8,10,3,14,11,5,7,0,2,4] [] [] t203318 = true := by
  dsimp only [t203318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208765_ok,t208766_ok]
  decide +kernel
def t203317 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203317_ok : checkTreeNode 12 85 15 [1,8,10,3,0,11,5,7,0,2,4] [14] [] t203317 = true := by
  decide +kernel
def t203316 : CertTree := (.conflictDup 6 8 8 10)
theorem t203316_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,11,14,2,4] [] [] t203316 = true := by
  decide +kernel
def t203315 : CertTree := (.conflictDup 1 4 4 6)
theorem t203315_ok : checkTreeNode 12 85 15 [1,8,10,3,14,7,5,11,0,2,4] [] [] t203315 = true := by
  decide +kernel
def t203314 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203314_ok : checkTreeNode 12 85 15 [1,8,10,3,0,7,5,11,0,2,4] [14] [] t203314 = true := by
  decide +kernel
def t203313 : CertTree := (.conflictDup 3 6 7 10)
theorem t203313_ok : checkTreeNode 12 85 15 [1,7,0,3,10,12,5,14,9,2,4] [] [] t203313 = true := by
  decide +kernel
def t203312 : CertTree := (.conflictDup 2 4 5 7)
theorem t203312_ok : checkTreeNode 12 85 15 [1,7,14,3,10,12,5,0,9,2,4] [] [] t203312 = true := by
  decide +kernel
def t203311 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203311_ok : checkTreeNode 12 85 15 [1,7,0,3,10,12,5,0,9,2,4] [14] [] t203311 = true := by
  decide +kernel
def t203310 : CertTree := (.conflictDup 3 7 7 10)
theorem t203310_ok : checkTreeNode 12 85 15 [1,7,0,3,9,10,5,14,11,2,4] [] [] t203310 = true := by
  decide +kernel
def t203309 : CertTree := (.conflictDup 2 4 8 11)
theorem t203309_ok : checkTreeNode 12 85 15 [1,7,14,3,9,10,5,0,11,2,4] [] [] t203309 = true := by
  decide +kernel
def t203308 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203308_ok : checkTreeNode 12 85 15 [1,7,0,3,9,10,5,0,11,2,4] [14] [] t203308 = true := by
  decide +kernel
def t190563 : CertTree := (.branch false t203317 [(4,t203318),(8,t203319)])
theorem t190563_ok : checkTreeNode 12 85 14 [1,8,10,3,0,11,5,7,0,2,4] [] [] t190563 = true := by
  dsimp only [t190563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203317_ok,t203318_ok,t203319_ok]
  decide +kernel
def t190562 : CertTree := (.branch false t203314 [(4,t203315),(8,t203316)])
theorem t190562_ok : checkTreeNode 12 85 14 [1,8,10,3,0,7,5,11,0,2,4] [] [] t190562 = true := by
  dsimp only [t190562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203314_ok,t203315_ok,t203316_ok]
  decide +kernel
def t190561 : CertTree := (.branch false t203311 [(2,t203312),(7,t203313)])
theorem t190561_ok : checkTreeNode 12 85 14 [1,7,0,3,10,12,5,0,9,2,4] [] [] t190561 = true := by
  dsimp only [t190561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203311_ok,t203312_ok,t203313_ok]
  decide +kernel
def t190560 : CertTree := (.conflictDup 6 8 8 10)
theorem t190560_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,5,10,13,2,4] [] [] t190560 = true := by
  decide +kernel
def t190559 : CertTree := (.conflictDup 2 4 5 7)
theorem t190559_ok : checkTreeNode 12 85 14 [1,7,13,3,9,11,5,10,0,2,4] [] [] t190559 = true := by
  decide +kernel
def t190558 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190558_ok : checkTreeNode 12 85 14 [1,7,0,3,9,11,5,10,0,2,4] [13] [] t190558 = true := by
  decide +kernel
def t190557 : CertTree := (.branch false t203308 [(2,t203309),(7,t203310)])
theorem t190557_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,5,0,11,2,4] [] [] t190557 = true := by
  dsimp only [t190557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203308_ok,t203309_ok,t203310_ok]
  decide +kernel
def t190556 : CertTree := (.conflictDup 4 6 8 11)
theorem t190556_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,5,11,13,2,4] [] [] t190556 = true := by
  decide +kernel
def t190555 : CertTree := (.conflictDup 2 4 6 8)
theorem t190555_ok : checkTreeNode 12 85 14 [1,7,13,3,9,10,5,11,0,2,4] [] [] t190555 = true := by
  decide +kernel
def t190554 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190554_ok : checkTreeNode 12 85 14 [1,7,0,3,9,10,5,11,0,2,4] [13] [] t190554 = true := by
  decide +kernel
def t165283 : CertTree := (.advance 2 4 t190563)
theorem t165283_ok : checkTreeNode 12 85 13 [1,8,10,3,0,11,5,7,0,2,4] [] [] t165283 = true := by
  dsimp only [t165283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190563_ok]
  decide +kernel
def t165282 : CertTree := (.advance 2 4 t190562)
theorem t165282_ok : checkTreeNode 12 85 13 [1,8,10,3,0,7,5,11,0,2,4] [] [] t165282 = true := by
  dsimp only [t165282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190562_ok]
  decide +kernel
def t165281 : CertTree := (.conflictDup 6 8 8 11)
theorem t165281_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,12,11,2,4] [] [] t165281 = true := by
  decide +kernel
def t165280 : CertTree := (.conflictDup 5 7 8 11)
theorem t165280_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,5,0,11,2,4] [] [] t165280 = true := by
  decide +kernel
def t165279 : CertTree := (.dual 16 [(2,p 0x2e520e3c73143988),(1,p 0x1121071e398a)] [])
theorem t165279_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,5,0,11,2,4] [] [] t165279 = true := by
  decide +kernel
def t165278 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165278_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,5,0,11,2,4] [12] [] t165278 = true := by
  decide +kernel
def t165277 : CertTree := (.conflictDup 4 6 8 11)
theorem t165277_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,0,12,2,4] [] [] t165277 = true := by
  decide +kernel
def t165276 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t165276_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,12,0,2,4] [] [] t165276 = true := by
  decide +kernel
def t165275 : CertTree := (.conflictDup 1 4 4 7)
theorem t165275_ok : checkTreeNode 12 85 13 [1,8,12,3,7,11,5,0,0,2,4] [] [] t165275 = true := by
  decide +kernel
def t165274 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165274_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,5,0,0,2,4] [12] [] t165274 = true := by
  decide +kernel
def t165273 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t165273_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,5,12,9,2,4] [] [] t165273 = true := by
  decide +kernel
def t165272 : CertTree := (.advance 3 5 t190561)
theorem t165272_ok : checkTreeNode 12 85 13 [1,7,0,3,10,12,5,0,9,2,4] [] [] t165272 = true := by
  dsimp only [t165272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190561_ok]
  decide +kernel
def t165271 : CertTree := (.conflictDup 2 4 8 11)
theorem t165271_ok : checkTreeNode 12 85 13 [1,7,12,3,10,0,5,0,9,2,4] [] [] t165271 = true := by
  decide +kernel
def t165270 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165270_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,5,0,9,2,4] [12] [] t165270 = true := by
  decide +kernel
def t165269 : CertTree := (.conflictDup 6 8 8 10)
theorem t165269_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,5,9,12,2,4] [] [] t165269 = true := by
  decide +kernel
def t165268 : CertTree := (.conflictDup 2 5 5 8)
theorem t165268_ok : checkTreeNode 12 85 13 [1,7,12,3,10,11,5,9,0,2,4] [] [] t165268 = true := by
  decide +kernel
def t165267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165267_ok : checkTreeNode 12 85 13 [1,7,0,3,10,11,5,9,0,2,4] [12] [] t165267 = true := by
  decide +kernel
def t165266 : CertTree := (.conflictDup 0 3 8 11)
theorem t165266_ok : checkTreeNode 12 85 13 [1,7,10,3,0,11,5,9,12,2,4] [] [] t165266 = true := by
  decide +kernel
def t165265 : CertTree := (.conflictDup 2 5 5 8)
theorem t165265_ok : checkTreeNode 12 85 13 [1,7,10,3,12,11,5,9,0,2,4] [] [] t165265 = true := by
  decide +kernel
def t165264 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165264_ok : checkTreeNode 12 85 13 [1,7,10,3,0,11,5,9,0,2,4] [12] [] t165264 = true := by
  decide +kernel
def t165263 : CertTree := (.conflictDup 5 7 8 10)
theorem t165263_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,11,12,2,4] [] [] t165263 = true := by
  decide +kernel
def t165262 : CertTree := (.conflictDup 2 5 5 8)
theorem t165262_ok : checkTreeNode 12 85 13 [1,7,12,3,10,9,5,11,0,2,4] [] [] t165262 = true := by
  decide +kernel
def t165261 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165261_ok : checkTreeNode 12 85 13 [1,7,0,3,10,9,5,11,0,2,4] [12] [] t165261 = true := by
  decide +kernel
def t165260 : CertTree := (.conflictDup 0 3 8 11)
theorem t165260_ok : checkTreeNode 12 85 13 [1,7,10,3,0,9,5,11,12,2,4] [] [] t165260 = true := by
  decide +kernel
def t165259 : CertTree := (.conflictDup 2 5 5 8)
theorem t165259_ok : checkTreeNode 12 85 13 [1,7,10,3,12,9,5,11,0,2,4] [] [] t165259 = true := by
  decide +kernel
def t165258 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165258_ok : checkTreeNode 12 85 13 [1,7,10,3,0,9,5,11,0,2,4] [12] [] t165258 = true := by
  decide +kernel
def t165257 : CertTree := (.branch false t190558 [(2,t190559),(8,t190560)])
theorem t165257_ok : checkTreeNode 12 85 13 [1,7,0,3,9,11,5,10,0,2,4] [] [] t165257 = true := by
  dsimp only [t165257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190558_ok,t190559_ok,t190560_ok]
  decide +kernel
def t165256 : CertTree := (.advance 8 10 t190557)
theorem t165256_ok : checkTreeNode 12 85 13 [1,7,0,3,9,10,5,0,11,2,4] [] [] t165256 = true := by
  dsimp only [t165256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190557_ok]
  decide +kernel
def t165255 : CertTree := (.branch false t190554 [(2,t190555),(8,t190556)])
theorem t165255_ok : checkTreeNode 12 85 13 [1,7,0,3,9,10,5,11,0,2,4] [] [] t165255 = true := by
  dsimp only [t165255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190554_ok,t190555_ok,t190556_ok]
  decide +kernel
def t128627 : CertTree := (.conflictDup 5 7 8 10)
theorem t128627_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,5,7,11,2,4] [] [] t128627 = true := by
  decide +kernel
def t128626 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128626_ok : checkTreeNode 12 85 12 [1,9,0,3,11,8,5,7,0,2,4] [] [] t128626 = true := by
  decide +kernel
def t128625 : CertTree := (.conflictDup 1 3 5 8)
theorem t128625_ok : checkTreeNode 12 85 12 [1,9,11,3,0,8,5,7,0,2,4] [] [] t128625 = true := by
  decide +kernel
def t128624 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128624_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,5,7,0,2,4] [11] [] t128624 = true := by
  decide +kernel
def t128623 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t128623_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,5,7,11,2,4] [] [] t128623 = true := by
  decide +kernel
def t128622 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128622_ok : checkTreeNode 12 85 12 [1,8,0,3,11,10,5,7,0,2,4] [] [] t128622 = true := by
  decide +kernel
def t128621 : CertTree := (.conflictDup 1 4 5 8)
theorem t128621_ok : checkTreeNode 12 85 12 [1,8,11,3,0,10,5,7,0,2,4] [] [] t128621 = true := by
  decide +kernel
def t128620 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128620_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,5,7,0,2,4] [11] [] t128620 = true := by
  decide +kernel
def t128619 : CertTree := (.conflictDup 2 4 8 10)
theorem t128619_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,5,7,11,2,4] [] [] t128619 = true := by
  decide +kernel
def t128618 : CertTree := (.advance 6 8 t165283)
theorem t128618_ok : checkTreeNode 12 85 12 [1,8,10,3,0,11,5,7,0,2,4] [] [] t128618 = true := by
  dsimp only [t128618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165283_ok]
  decide +kernel
def t128617 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t128617_ok : checkTreeNode 12 85 12 [1,8,10,3,11,0,5,7,0,2,4] [] [] t128617 = true := by
  decide +kernel
def t128616 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128616_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,5,7,0,2,4] [11] [] t128616 = true := by
  decide +kernel
def t128615 : CertTree := (.conflictDup 6 8 8 10)
theorem t128615_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,5,8,11,2,4] [] [] t128615 = true := by
  decide +kernel
def t128614 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128614_ok : checkTreeNode 12 85 12 [1,9,0,3,11,7,5,8,0,2,4] [] [] t128614 = true := by
  decide +kernel
def t128613 : CertTree := (.conflictDup 1 3 5 8)
theorem t128613_ok : checkTreeNode 12 85 12 [1,9,11,3,0,7,5,8,0,2,4] [] [] t128613 = true := by
  decide +kernel
def t128612 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128612_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,5,8,0,2,4] [11] [] t128612 = true := by
  decide +kernel
def t128611 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t128611_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,10,11,2,4] [] [] t128611 = true := by
  decide +kernel
def t128610 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128610_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,5,10,0,2,4] [] [] t128610 = true := by
  decide +kernel
def t128609 : CertTree := (.conflictDup 1 4 5 8)
theorem t128609_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,5,10,0,2,4] [] [] t128609 = true := by
  decide +kernel
def t128608 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128608_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,5,10,0,2,4] [11] [] t128608 = true := by
  decide +kernel
def t128607 : CertTree := (.conflictDup 4 6 8 11)
theorem t128607_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,0,11,2,4] [] [] t128607 = true := by
  decide +kernel
def t128606 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128606_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,11,0,2,4] [] [] t128606 = true := by
  decide +kernel
def t128605 : CertTree := (.conflictDup 1 4 4 7)
theorem t128605_ok : checkTreeNode 12 85 12 [1,8,11,3,10,7,5,0,0,2,4] [] [] t128605 = true := by
  decide +kernel
def t128604 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128604_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,5,0,0,2,4] [11] [] t128604 = true := by
  decide +kernel
def t128603 : CertTree := (.conflictDup 2 4 8 10)
theorem t128603_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,0,11,2,4] [] [] t128603 = true := by
  decide +kernel
def t128602 : CertTree := (.advance 5 7 t165282)
theorem t128602_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,11,0,2,4] [] [] t128602 = true := by
  dsimp only [t128602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165282_ok]
  decide +kernel
def t128601 : CertTree := (.conflictDup 1 3 4 6)
theorem t128601_ok : checkTreeNode 12 85 12 [1,8,10,3,11,7,5,0,0,2,4] [] [] t128601 = true := by
  decide +kernel
def t128600 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t128600_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,5,0,0,2,4] [11] [] t128600 = true := by
  decide +kernel
def t128599 : CertTree := (.branch false t165278 [(2,t165279),(5,t165280),(7,t165281)])
theorem t128599_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,0,11,2,4] [] [] t128599 = true := by
  dsimp only [t128599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165278_ok,t165279_ok,t165280_ok,t165281_ok]
  decide +kernel
def t128598 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t128598_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,11,0,2,4] [] [] t128598 = true := by
  decide +kernel
def t128597 : CertTree := (.branch false t165274 [(2,t165275),(7,t165276),(8,t165277)])
theorem t128597_ok : checkTreeNode 12 85 12 [1,8,0,3,7,11,5,0,0,2,4] [] [] t128597 = true := by
  dsimp only [t128597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165274_ok,t165275_ok,t165276_ok,t165277_ok]
  decide +kernel
def t128596 : CertTree := (.dual 8 [(1,p 0xbae520e4473143988),(1,p 0x318c)] [])
theorem t128596_ok : checkTreeNode 12 85 12 [1,8,11,3,7,0,5,0,0,2,4] [] [] t128596 = true := by
  decide +kernel
def t128595 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t128595_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,5,0,0,2,4] [11] [] t128595 = true := by
  decide +kernel
def t128594 : CertTree := (.conflictDup 6 8 8 10)
theorem t128594_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,5,8,11,2,4] [] [] t128594 = true := by
  decide +kernel
def t128593 : CertTree := (.conflictDup 3 5 5 7)
theorem t128593_ok : checkTreeNode 12 85 12 [1,0,7,3,11,9,5,8,0,2,4] [] [] t128593 = true := by
  decide +kernel
def t128592 : CertTree := (.conflictDup 0 4 5 8)
theorem t128592_ok : checkTreeNode 12 85 12 [1,11,7,3,0,9,5,8,0,2,4] [] [] t128592 = true := by
  decide +kernel
def t128591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128591_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,5,8,0,2,4] [11] [] t128591 = true := by
  decide +kernel
def t128590 : CertTree := (.conflictDup 5 7 8 10)
theorem t128590_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,5,9,11,2,4] [] [] t128590 = true := by
  decide +kernel
def t128589 : CertTree := (.conflictDup 3 5 6 8)
theorem t128589_ok : checkTreeNode 12 85 12 [1,0,7,3,11,8,5,9,0,2,4] [] [] t128589 = true := by
  decide +kernel
def t128588 : CertTree := (.conflictDup 0 4 5 8)
theorem t128588_ok : checkTreeNode 12 85 12 [1,11,7,3,0,8,5,9,0,2,4] [] [] t128588 = true := by
  decide +kernel
def t128587 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128587_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,5,9,0,2,4] [11] [] t128587 = true := by
  decide +kernel
def t128586 : CertTree := (.branch false t165270 [(2,t165271),(5,t165272),(7,t165273)])
theorem t128586_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,5,0,9,2,4] [] [] t128586 = true := by
  dsimp only [t128586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165270_ok,t165271_ok,t165272_ok,t165273_ok]
  decide +kernel
def t128585 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t128585_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,5,9,11,2,4] [] [] t128585 = true := by
  decide +kernel
def t128584 : CertTree := (.conflictDup 3 5 6 8)
theorem t128584_ok : checkTreeNode 12 85 12 [1,7,0,3,11,10,5,9,0,2,4] [] [] t128584 = true := by
  decide +kernel
def t128583 : CertTree := (.conflictDup 2 4 6 8)
theorem t128583_ok : checkTreeNode 12 85 12 [1,7,11,3,0,10,5,9,0,2,4] [] [] t128583 = true := by
  decide +kernel
def t128582 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128582_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,5,9,0,2,4] [11] [] t128582 = true := by
  decide +kernel
def t128581 : CertTree := (.conflictDup 3 5 8 10)
theorem t128581_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,5,9,11,2,4] [] [] t128581 = true := by
  decide +kernel
def t128580 : CertTree := (.branch false t165267 [(2,t165268),(8,t165269)])
theorem t128580_ok : checkTreeNode 12 85 12 [1,7,0,3,10,11,5,9,0,2,4] [] [] t128580 = true := by
  dsimp only [t128580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165267_ok,t165268_ok,t165269_ok]
  decide +kernel
def t128579 : CertTree := (.conflictDup 2 4 6 8)
theorem t128579_ok : checkTreeNode 12 85 12 [1,7,11,3,10,0,5,9,0,2,4] [] [] t128579 = true := by
  decide +kernel
def t128578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128578_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,5,9,0,2,4] [11] [] t128578 = true := by
  decide +kernel
def t128577 : CertTree := (.conflictDup 1 3 8 11)
theorem t128577_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,5,9,11,2,4] [] [] t128577 = true := by
  decide +kernel
def t128576 : CertTree := (.branch false t165264 [(4,t165265),(8,t165266)])
theorem t128576_ok : checkTreeNode 12 85 12 [1,7,10,3,0,11,5,9,0,2,4] [] [] t128576 = true := by
  dsimp only [t128576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165264_ok,t165265_ok,t165266_ok]
  decide +kernel
def t128575 : CertTree := (.conflictDup 3 5 6 8)
theorem t128575_ok : checkTreeNode 12 85 12 [1,7,10,3,11,0,5,9,0,2,4] [] [] t128575 = true := by
  decide +kernel
def t128574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128574_ok : checkTreeNode 12 85 12 [1,7,10,3,0,0,5,9,0,2,4] [11] [] t128574 = true := by
  decide +kernel
def t128573 : CertTree := (.conflictDup 6 8 8 11)
theorem t128573_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,11,10,2,4] [] [] t128573 = true := by
  decide +kernel
def t128572 : CertTree := (.conflictDup 3 5 5 7)
theorem t128572_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,5,0,10,2,4] [] [] t128572 = true := by
  decide +kernel
def t128571 : CertTree := (.conflictDup 2 4 5 7)
theorem t128571_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,5,0,10,2,4] [] [] t128571 = true := by
  decide +kernel
def t128570 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128570_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,0,10,2,4] [11] [] t128570 = true := by
  decide +kernel
def t128569 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t128569_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,10,11,2,4] [] [] t128569 = true := by
  decide +kernel
def t128568 : CertTree := (.conflictDup 3 5 5 7)
theorem t128568_ok : checkTreeNode 12 85 12 [1,7,0,3,11,9,5,10,0,2,4] [] [] t128568 = true := by
  decide +kernel
def t128567 : CertTree := (.conflictDup 2 4 5 7)
theorem t128567_ok : checkTreeNode 12 85 12 [1,7,11,3,0,9,5,10,0,2,4] [] [] t128567 = true := by
  decide +kernel
def t128566 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128566_ok : checkTreeNode 12 85 12 [1,7,0,3,0,9,5,10,0,2,4] [11] [] t128566 = true := by
  decide +kernel
def t128565 : CertTree := (.conflictDup 3 5 8 10)
theorem t128565_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,0,11,2,4] [] [] t128565 = true := by
  decide +kernel
def t128564 : CertTree := (.branch false t165261 [(2,t165262),(8,t165263)])
theorem t128564_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,11,0,2,4] [] [] t128564 = true := by
  dsimp only [t128564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165261_ok,t165262_ok,t165263_ok]
  decide +kernel
def t128563 : CertTree := (.conflictDup 2 4 5 7)
theorem t128563_ok : checkTreeNode 12 85 12 [1,7,11,3,10,9,5,0,0,2,4] [] [] t128563 = true := by
  decide +kernel
def t128562 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128562_ok : checkTreeNode 12 85 12 [1,7,0,3,10,9,5,0,0,2,4] [11] [] t128562 = true := by
  decide +kernel
def t128561 : CertTree := (.conflictDup 1 3 8 11)
theorem t128561_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,0,11,2,4] [] [] t128561 = true := by
  decide +kernel
def t128560 : CertTree := (.branch false t165258 [(4,t165259),(8,t165260)])
theorem t128560_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,11,0,2,4] [] [] t128560 = true := by
  dsimp only [t128560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165258_ok,t165259_ok,t165260_ok]
  decide +kernel
def t128559 : CertTree := (.conflictDup 3 5 5 7)
theorem t128559_ok : checkTreeNode 12 85 12 [1,7,10,3,11,9,5,0,0,2,4] [] [] t128559 = true := by
  decide +kernel
def t128558 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t128558_ok : checkTreeNode 12 85 12 [1,7,10,3,0,9,5,0,0,2,4] [11] [] t128558 = true := by
  decide +kernel
def t128557 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t128557_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,10,11,2,4] [] [] t128557 = true := by
  decide +kernel
def t128556 : CertTree := (.advance 3 5 t165257)
theorem t128556_ok : checkTreeNode 12 85 12 [1,7,0,3,9,11,5,10,0,2,4] [] [] t128556 = true := by
  dsimp only [t128556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165257_ok]
  decide +kernel
def t128555 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062873103986),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t128555_ok : checkTreeNode 12 85 12 [1,7,11,3,9,0,5,10,0,2,4] [] [] t128555 = true := by
  decide +kernel
def t128554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128554_ok : checkTreeNode 12 85 12 [1,7,0,3,9,0,5,10,0,2,4] [11] [] t128554 = true := by
  decide +kernel
def t128553 : CertTree := (.advance 3 5 t165256)
theorem t128553_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,0,11,2,4] [] [] t128553 = true := by
  dsimp only [t128553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165256_ok]
  decide +kernel
def t128552 : CertTree := (.advance 3 5 t165255)
theorem t128552_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,11,0,2,4] [] [] t128552 = true := by
  dsimp only [t128552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165255_ok]
  decide +kernel
def t128551 : CertTree := (.conflictDup 0 3 4 6)
theorem t128551_ok : checkTreeNode 12 85 12 [1,7,11,3,9,10,5,0,0,2,4] [] [] t128551 = true := by
  decide +kernel
def t128550 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128550_ok : checkTreeNode 12 85 12 [1,7,0,3,9,10,5,0,0,2,4] [11] [] t128550 = true := by
  decide +kernel
def t91254 : CertTree := (.branch false t128624 [(2,t128625),(4,t128626),(8,t128627)])
theorem t91254_ok : checkTreeNode 12 85 11 [1,9,0,3,0,8,5,7,0,2,4] [] [] t91254 = true := by
  dsimp only [t91254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128624_ok,t128625_ok,t128626_ok,t128627_ok]
  decide +kernel
def t91253 : CertTree := (.conflictDup 6 8 8 10)
theorem t91253_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,7,10,2,4] [] [] t91253 = true := by
  decide +kernel
def t91252 : CertTree := (.branch false t128620 [(2,t128621),(4,t128622),(8,t128623)])
theorem t91252_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,5,7,0,2,4] [] [] t91252 = true := by
  dsimp only [t91252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128620_ok,t128621_ok,t128622_ok,t128623_ok]
  decide +kernel
def t91251 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91251_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,5,7,0,2,4] [] [] t91251 = true := by
  decide +kernel
def t91250 : CertTree := (.branch false t128616 [(4,t128617),(5,t128618),(8,t128619)])
theorem t91250_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,5,7,0,2,4] [] [] t91250 = true := by
  dsimp only [t91250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128616_ok,t128617_ok,t128618_ok,t128619_ok]
  decide +kernel
def t91249 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91249_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,5,7,0,2,4] [10] [] t91249 = true := by
  decide +kernel
def t91248 : CertTree := (.branch false t128612 [(2,t128613),(4,t128614),(8,t128615)])
theorem t91248_ok : checkTreeNode 12 85 11 [1,9,0,3,0,7,5,8,0,2,4] [] [] t91248 = true := by
  dsimp only [t91248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128612_ok,t128613_ok,t128614_ok,t128615_ok]
  decide +kernel
def t91247 : CertTree := (.conflictDup 5 7 8 10)
theorem t91247_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,0,10,2,4] [] [] t91247 = true := by
  decide +kernel
def t91246 : CertTree := (.branch false t128608 [(2,t128609),(4,t128610),(8,t128611)])
theorem t91246_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,10,0,2,4] [] [] t91246 = true := by
  dsimp only [t91246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128608_ok,t128609_ok,t128610_ok,t128611_ok]
  decide +kernel
def t91245 : CertTree := (.branch false t128604 [(2,t128605),(7,t128606),(8,t128607)])
theorem t91245_ok : checkTreeNode 12 85 11 [1,8,0,3,10,7,5,0,0,2,4] [] [] t91245 = true := by
  dsimp only [t91245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128604_ok,t128605_ok,t128606_ok,t128607_ok]
  decide +kernel
def t91244 : CertTree := (.branch false t128600 [(4,t128601),(7,t128602),(8,t128603)])
theorem t91244_ok : checkTreeNode 12 85 11 [1,8,10,3,0,7,5,0,0,2,4] [] [] t91244 = true := by
  dsimp only [t91244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128600_ok,t128601_ok,t128602_ok,t128603_ok]
  decide +kernel
def t91243 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91243_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,5,0,0,2,4] [10] [] t91243 = true := by
  decide +kernel
def t91242 : CertTree := (.branch false t128595 [(2,t128596),(5,t128597),(7,t128598),(8,t128599)])
theorem t91242_ok : checkTreeNode 12 85 11 [1,8,0,3,7,0,5,0,0,2,4] [] [] t91242 = true := by
  dsimp only [t91242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128595_ok,t128596_ok,t128597_ok,t128598_ok,t128599_ok]
  decide +kernel
def t91241 : CertTree := (.branch false t128591 [(1,t128592),(4,t128593),(8,t128594)])
theorem t91241_ok : checkTreeNode 12 85 11 [1,0,7,3,0,9,5,8,0,2,4] [] [] t91241 = true := by
  dsimp only [t91241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128591_ok,t128592_ok,t128593_ok,t128594_ok]
  decide +kernel
def t91240 : CertTree := (.branch false t128587 [(1,t128588),(4,t128589),(8,t128590)])
theorem t91240_ok : checkTreeNode 12 85 11 [1,0,7,3,0,8,5,9,0,2,4] [] [] t91240 = true := by
  dsimp only [t91240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128587_ok,t128588_ok,t128589_ok,t128590_ok]
  decide +kernel
def t91239 : CertTree := (.conflictDup 6 8 8 11)
theorem t91239_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,10,9,2,4] [] [] t91239 = true := by
  decide +kernel
def t91238 : CertTree := (.conflictDup 5 7 8 11)
theorem t91238_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,5,0,9,2,4] [] [] t91238 = true := by
  decide +kernel
def t91237 : CertTree := (.advance 8 10 t128586)
theorem t91237_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,5,0,9,2,4] [] [] t91237 = true := by
  dsimp only [t91237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128586_ok]
  decide +kernel
def t91236 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t91236_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,5,0,9,2,4] [] [] t91236 = true := by
  decide +kernel
def t91235 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t91235_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,0,9,2,4] [10] [] t91235 = true := by
  decide +kernel
def t91234 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t91234_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,9,10,2,4] [] [] t91234 = true := by
  decide +kernel
def t91233 : CertTree := (.branch false t128582 [(2,t128583),(4,t128584),(8,t128585)])
theorem t91233_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,5,9,0,2,4] [] [] t91233 = true := by
  dsimp only [t91233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128582_ok,t128583_ok,t128584_ok,t128585_ok]
  decide +kernel
def t91232 : CertTree := (.branch false t128578 [(2,t128579),(5,t128580),(8,t128581)])
theorem t91232_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,5,9,0,2,4] [] [] t91232 = true := by
  dsimp only [t91232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128578_ok,t128579_ok,t128580_ok,t128581_ok]
  decide +kernel
def t91231 : CertTree := (.branch false t128574 [(4,t128575),(5,t128576),(8,t128577)])
theorem t91231_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,5,9,0,2,4] [] [] t91231 = true := by
  dsimp only [t91231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128574_ok,t128575_ok,t128576_ok,t128577_ok]
  decide +kernel
def t91230 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91230_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,5,9,0,2,4] [10] [] t91230 = true := by
  decide +kernel
def t91229 : CertTree := (.branch false t128570 [(2,t128571),(4,t128572),(7,t128573)])
theorem t91229_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,0,10,2,4] [] [] t91229 = true := by
  dsimp only [t91229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128570_ok,t128571_ok,t128572_ok,t128573_ok]
  decide +kernel
def t91228 : CertTree := (.branch false t128566 [(2,t128567),(4,t128568),(8,t128569)])
theorem t91228_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,10,0,2,4] [] [] t91228 = true := by
  dsimp only [t91228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128566_ok,t128567_ok,t128568_ok,t128569_ok]
  decide +kernel
def t91227 : CertTree := (.branch false t128562 [(2,t128563),(7,t128564),(8,t128565)])
theorem t91227_ok : checkTreeNode 12 85 11 [1,7,0,3,10,9,5,0,0,2,4] [] [] t91227 = true := by
  dsimp only [t91227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128562_ok,t128563_ok,t128564_ok,t128565_ok]
  decide +kernel
def t91226 : CertTree := (.branch false t128558 [(4,t128559),(7,t128560),(8,t128561)])
theorem t91226_ok : checkTreeNode 12 85 11 [1,7,10,3,0,9,5,0,0,2,4] [] [] t91226 = true := by
  dsimp only [t91226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128558_ok,t128559_ok,t128560_ok,t128561_ok]
  decide +kernel
def t91225 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91225_ok : checkTreeNode 12 85 11 [1,7,0,3,0,9,5,0,0,2,4] [10] [] t91225 = true := by
  decide +kernel
def t91224 : CertTree := (.conflictDup 3 5 8 10)
theorem t91224_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,0,10,2,4] [] [] t91224 = true := by
  decide +kernel
def t91223 : CertTree := (.branch false t128554 [(2,t128555),(5,t128556),(8,t128557)])
theorem t91223_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,10,0,2,4] [] [] t91223 = true := by
  dsimp only [t91223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128554_ok,t128555_ok,t128556_ok,t128557_ok]
  decide +kernel
def t91222 : CertTree := (.branch false t128550 [(2,t128551),(7,t128552),(8,t128553)])
theorem t91222_ok : checkTreeNode 12 85 11 [1,7,0,3,9,10,5,0,0,2,4] [] [] t91222 = true := by
  dsimp only [t91222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128550_ok,t128551_ok,t128552_ok,t128553_ok]
  decide +kernel
def t91221 : CertTree := (.dual 6 [(1,p 0xbaa4a0e4473143188)] [])
theorem t91221_ok : checkTreeNode 12 85 11 [1,7,10,3,9,0,5,0,0,2,4] [] [] t91221 = true := by
  decide +kernel
def t91220 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91220_ok : checkTreeNode 12 85 11 [1,7,0,3,9,0,5,0,0,2,4] [10] [] t91220 = true := by
  decide +kernel
def t54926 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t54926_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,5,7,9,2,4] [] [] t54926 = true := by
  decide +kernel
def t54925 : CertTree := (.conflictDup 3 5 6 8)
theorem t54925_ok : checkTreeNode 12 85 10 [1,0,0,3,9,8,5,7,0,2,4] [] [] t54925 = true := by
  decide +kernel
def t54924 : CertTree := (.conflictDup 2 4 6 8)
theorem t54924_ok : checkTreeNode 12 85 10 [1,0,9,3,0,8,5,7,0,2,4] [] [] t54924 = true := by
  decide +kernel
def t54923 : CertTree := (.advance 0 2 t91254)
theorem t54923_ok : checkTreeNode 12 85 10 [1,9,0,3,0,8,5,7,0,2,4] [] [] t54923 = true := by
  dsimp only [t54923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91254_ok]
  decide +kernel
def t54922 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54922_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,5,7,0,2,4] [9] [] t54922 = true := by
  decide +kernel
def t54921 : CertTree := (.conflictDup 2 4 8 10)
theorem t54921_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,5,7,9,2,4] [] [] t54921 = true := by
  decide +kernel
def t54920 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x2e5a5029271e394814a3122082),(3,p 0xa1082)] [])
theorem t54920_ok : checkTreeNode 12 85 10 [1,0,8,3,0,9,5,7,0,2,4] [] [] t54920 = true := by
  decide +kernel
def t54919 : CertTree := (.conflictDup 3 5 6 8)
theorem t54919_ok : checkTreeNode 12 85 10 [1,0,8,3,9,0,5,7,0,2,4] [] [] t54919 = true := by
  decide +kernel
def t54918 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44f1ca40a51852882942),(2,p 0x318c)] [])
theorem t54918_ok : checkTreeNode 12 85 10 [1,9,8,3,0,0,5,7,0,2,4] [] [] t54918 = true := by
  decide +kernel
def t54917 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54917_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,5,7,0,2,4] [9] [] t54917 = true := by
  decide +kernel
def t54916 : CertTree := (.branch false t91249 [(2,t91250),(4,t91251),(5,t91252),(8,t91253)])
theorem t54916_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,5,7,0,2,4] [] [] t54916 = true := by
  dsimp only [t54916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91249_ok,t91250_ok,t91251_ok,t91252_ok,t91253_ok]
  decide +kernel
def t54915 : CertTree := (.conflictDup 6 8 8 11)
theorem t54915_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,9,8,2,4] [] [] t54915 = true := by
  decide +kernel
def t54914 : CertTree := (.conflictDup 3 5 5 7)
theorem t54914_ok : checkTreeNode 12 85 10 [1,0,0,3,9,7,5,0,8,2,4] [] [] t54914 = true := by
  decide +kernel
def t54913 : CertTree := (.conflictDup 2 4 5 7)
theorem t54913_ok : checkTreeNode 12 85 10 [1,0,9,3,0,7,5,0,8,2,4] [] [] t54913 = true := by
  decide +kernel
def t54912 : CertTree := (.conflictDup 0 2 8 10)
theorem t54912_ok : checkTreeNode 12 85 10 [1,9,0,3,0,7,5,0,8,2,4] [] [] t54912 = true := by
  decide +kernel
def t54911 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t54911_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,0,8,2,4] [9] [] t54911 = true := by
  decide +kernel
def t54910 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t54910_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,8,9,2,4] [] [] t54910 = true := by
  decide +kernel
def t54909 : CertTree := (.conflictDup 3 5 5 7)
theorem t54909_ok : checkTreeNode 12 85 10 [1,0,0,3,9,7,5,8,0,2,4] [] [] t54909 = true := by
  decide +kernel
def t54908 : CertTree := (.conflictDup 2 4 5 7)
theorem t54908_ok : checkTreeNode 12 85 10 [1,0,9,3,0,7,5,8,0,2,4] [] [] t54908 = true := by
  decide +kernel
def t54907 : CertTree := (.advance 0 2 t91248)
theorem t54907_ok : checkTreeNode 12 85 10 [1,9,0,3,0,7,5,8,0,2,4] [] [] t54907 = true := by
  dsimp only [t54907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91248_ok]
  decide +kernel
def t54906 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t54906_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,5,8,0,2,4] [9] [] t54906 = true := by
  decide +kernel
def t54905 : CertTree := (.conflictDup 2 4 8 10)
theorem t54905_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,0,9,2,4] [] [] t54905 = true := by
  decide +kernel
def t54904 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x2e5a5029271e394814a3122082),(3,p 0xa1082)] [])
theorem t54904_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,9,0,2,4] [] [] t54904 = true := by
  decide +kernel
def t54903 : CertTree := (.conflictDup 3 5 5 7)
theorem t54903_ok : checkTreeNode 12 85 10 [1,0,8,3,9,7,5,0,0,2,4] [] [] t54903 = true := by
  decide +kernel
def t54902 : CertTree := (.dual 10000 [(3333,p 0x5d121071a2948),(3334,p 0x4210)] [])
theorem t54902_ok : checkTreeNode 12 85 10 [1,9,8,3,0,7,5,0,0,2,4] [] [] t54902 = true := by
  decide +kernel
def t54901 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54901_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,5,0,0,2,4] [9] [] t54901 = true := by
  decide +kernel
def t54900 : CertTree := (.branch false t91243 [(2,t91244),(4,t91245),(7,t91246),(8,t91247)])
theorem t54900_ok : checkTreeNode 12 85 10 [1,8,0,3,0,7,5,0,0,2,4] [] [] t54900 = true := by
  dsimp only [t54900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91243_ok,t91244_ok,t91245_ok,t91246_ok,t91247_ok]
  decide +kernel
def t54899 : CertTree := (.advance 3 5 t91242)
theorem t54899_ok : checkTreeNode 12 85 10 [1,8,0,3,7,0,5,0,0,2,4] [] [] t54899 = true := by
  dsimp only [t54899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91242_ok]
  decide +kernel
def t54898 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54898_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,8,9,2,4] [] [] t54898 = true := by
  decide +kernel
def t54897 : CertTree := (.advance 2 4 t91241)
theorem t54897_ok : checkTreeNode 12 85 10 [1,0,7,3,0,9,5,8,0,2,4] [] [] t54897 = true := by
  dsimp only [t54897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91241_ok]
  decide +kernel
def t54896 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t54896_ok : checkTreeNode 12 85 10 [1,0,7,3,9,0,5,8,0,2,4] [] [] t54896 = true := by
  decide +kernel
def t54895 : CertTree := (.conflictDup 0 2 2 4)
theorem t54895_ok : checkTreeNode 12 85 10 [1,9,7,3,0,0,5,8,0,2,4] [] [] t54895 = true := by
  decide +kernel
def t54894 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54894_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,5,8,0,2,4] [9] [] t54894 = true := by
  decide +kernel
def t54893 : CertTree := (.dual 10000 [(909,p 0x2e5a0e29061e39481ca3162882),(1364,p 0xa1082)] [])
theorem t54893_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,0,9,2,4] [] [] t54893 = true := by
  decide +kernel
def t54892 : CertTree := (.advance 2 4 t91240)
theorem t54892_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,9,0,2,4] [] [] t54892 = true := by
  dsimp only [t54892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91240_ok]
  decide +kernel
def t54891 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54891_ok : checkTreeNode 12 85 10 [1,0,7,3,9,8,5,0,0,2,4] [] [] t54891 = true := by
  decide +kernel
def t54890 : CertTree := (.conflictDup 0 2 2 4)
theorem t54890_ok : checkTreeNode 12 85 10 [1,9,7,3,0,8,5,0,0,2,4] [] [] t54890 = true := by
  decide +kernel
def t54889 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54889_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,5,0,0,2,4] [9] [] t54889 = true := by
  decide +kernel
def t54888 : CertTree := (.branch false t91235 [(2,t91236),(4,t91237),(5,t91238),(7,t91239)])
theorem t54888_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,0,9,2,4] [] [] t54888 = true := by
  dsimp only [t54888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91235_ok,t91236_ok,t91237_ok,t91238_ok,t91239_ok]
  decide +kernel
def t54887 : CertTree := (.branch false t91230 [(2,t91231),(4,t91232),(5,t91233),(8,t91234)])
theorem t54887_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,9,0,2,4] [] [] t54887 = true := by
  dsimp only [t54887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91230_ok,t91231_ok,t91232_ok,t91233_ok,t91234_ok]
  decide +kernel
def t54886 : CertTree := (.branch false t91225 [(2,t91226),(4,t91227),(7,t91228),(8,t91229)])
theorem t54886_ok : checkTreeNode 12 85 10 [1,7,0,3,0,9,5,0,0,2,4] [] [] t54886 = true := by
  dsimp only [t54886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91225_ok,t91226_ok,t91227_ok,t91228_ok,t91229_ok]
  decide +kernel
def t54885 : CertTree := (.branch false t91220 [(2,t91221),(5,t91222),(7,t91223),(8,t91224)])
theorem t54885_ok : checkTreeNode 12 85 10 [1,7,0,3,9,0,5,0,0,2,4] [] [] t54885 = true := by
  dsimp only [t54885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91220_ok,t91221_ok,t91222_ok,t91223_ok,t91224_ok]
  decide +kernel
def t54884 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t54884_ok : checkTreeNode 12 85 10 [1,7,9,3,0,0,5,0,0,2,4] [] [] t54884 = true := by
  decide +kernel
def t54883 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54883_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,5,0,0,2,4] [9] [] t54883 = true := by
  decide +kernel
def t29303 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29303_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,7,8,2,4] [] [] t29303 = true := by
  decide +kernel
def t29302 : CertTree := (.branch false t54922 [(1,t54923),(2,t54924),(4,t54925),(8,t54926)])
theorem t29302_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,5,7,0,2,4] [] [] t29302 = true := by
  dsimp only [t29302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54922_ok,t54923_ok,t54924_ok,t54925_ok,t54926_ok]
  decide +kernel
def t29301 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29301_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,5,7,0,2,4] [] [] t29301 = true := by
  decide +kernel
def t29300 : CertTree := (.branch false t54917 [(1,t54918),(4,t54919),(5,t54920),(8,t54921)])
theorem t29300_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,5,7,0,2,4] [] [] t29300 = true := by
  dsimp only [t29300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54917_ok,t54918_ok,t54919_ok,t54920_ok,t54921_ok]
  decide +kernel
def t29299 : CertTree := (.advance 0 2 t54916)
theorem t29299_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,5,7,0,2,4] [] [] t29299 = true := by
  dsimp only [t29299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54916_ok]
  decide +kernel
def t29298 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29298_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,5,7,0,2,4] [8] [] t29298 = true := by
  decide +kernel
def t29297 : CertTree := (.branch false t54911 [(1,t54912),(2,t54913),(4,t54914),(7,t54915)])
theorem t29297_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,0,8,2,4] [] [] t29297 = true := by
  dsimp only [t29297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54911_ok,t54912_ok,t54913_ok,t54914_ok,t54915_ok]
  decide +kernel
def t29296 : CertTree := (.branch false t54906 [(1,t54907),(2,t54908),(4,t54909),(8,t54910)])
theorem t29296_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,8,0,2,4] [] [] t29296 = true := by
  dsimp only [t29296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54906_ok,t54907_ok,t54908_ok,t54909_ok,t54910_ok]
  decide +kernel
def t29295 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29295_ok : checkTreeNode 12 85 9 [1,0,0,3,8,7,5,0,0,2,4] [] [] t29295 = true := by
  decide +kernel
def t29294 : CertTree := (.branch false t54901 [(1,t54902),(4,t54903),(7,t54904),(8,t54905)])
theorem t29294_ok : checkTreeNode 12 85 9 [1,0,8,3,0,7,5,0,0,2,4] [] [] t29294 = true := by
  dsimp only [t29294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54901_ok,t54902_ok,t54903_ok,t54904_ok,t54905_ok]
  decide +kernel
def t29293 : CertTree := (.advance 0 2 t54900)
theorem t29293_ok : checkTreeNode 12 85 9 [1,8,0,3,0,7,5,0,0,2,4] [] [] t29293 = true := by
  dsimp only [t29293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54900_ok]
  decide +kernel
def t29292 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29292_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,5,0,0,2,4] [8] [] t29292 = true := by
  decide +kernel
def t29291 : CertTree := (.conflictDup 3 5 8 10)
theorem t29291_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,0,8,2,4] [] [] t29291 = true := by
  decide +kernel
def t29290 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29290_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,8,0,2,4] [] [] t29290 = true := by
  decide +kernel
def t29289 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29289_ok : checkTreeNode 12 85 9 [1,0,0,3,7,8,5,0,0,2,4] [] [] t29289 = true := by
  decide +kernel
def t29288 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29288_ok : checkTreeNode 12 85 9 [1,0,8,3,7,0,5,0,0,2,4] [] [] t29288 = true := by
  decide +kernel
def t29287 : CertTree := (.advance 0 2 t54899)
theorem t29287_ok : checkTreeNode 12 85 9 [1,8,0,3,7,0,5,0,0,2,4] [] [] t29287 = true := by
  dsimp only [t29287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54899_ok]
  decide +kernel
def t29286 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t29286_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,5,0,0,2,4] [8] [] t29286 = true := by
  decide +kernel
def t29285 : CertTree := (.conflictDup 2 4 8 10)
theorem t29285_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,0,8,2,4] [] [] t29285 = true := by
  decide +kernel
def t29284 : CertTree := (.branch false t54894 [(1,t54895),(4,t54896),(5,t54897),(8,t54898)])
theorem t29284_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,8,0,2,4] [] [] t29284 = true := by
  dsimp only [t29284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54894_ok,t54895_ok,t54896_ok,t54897_ok,t54898_ok]
  decide +kernel
def t29283 : CertTree := (.branch false t54889 [(1,t54890),(4,t54891),(7,t54892),(8,t54893)])
theorem t29283_ok : checkTreeNode 12 85 9 [1,0,7,3,0,8,5,0,0,2,4] [] [] t29283 = true := by
  dsimp only [t29283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54889_ok,t54890_ok,t54891_ok,t54892_ok,t54893_ok]
  decide +kernel
def t29282 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29282_ok : checkTreeNode 12 85 9 [1,0,7,3,8,0,5,0,0,2,4] [] [] t29282 = true := by
  decide +kernel
def t29281 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t29281_ok : checkTreeNode 12 85 9 [1,8,7,3,0,0,5,0,0,2,4] [] [] t29281 = true := by
  decide +kernel
def t29280 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29280_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,5,0,0,2,4] [8] [] t29280 = true := by
  decide +kernel
def t29279 : CertTree := (.branch false t54883 [(2,t54884),(4,t54885),(5,t54886),(7,t54887),(8,t54888)])
theorem t29279_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,5,0,0,2,4] [] [] t29279 = true := by
  dsimp only [t29279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54883_ok,t54884_ok,t54885_ok,t54886_ok,t54887_ok,t54888_ok]
  decide +kernel
def t14885 : CertTree := (.dual 11 [(1,p 0xb9683913c72905922082),(2,p 0x10840f2c529048a1082)] [])
theorem t14885_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,0,7,2,4] [] [] t14885 = true := by
  decide +kernel
def t14884 : CertTree := (.branch false t29298 [(1,t29299),(2,t29300),(4,t29301),(5,t29302),(8,t29303)])
theorem t14884_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,7,0,2,4] [] [] t14884 = true := by
  dsimp only [t14884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29298_ok,t29299_ok,t29300_ok,t29301_ok,t29302_ok,t29303_ok]
  decide +kernel
def t14883 : CertTree := (.branch false t29292 [(1,t29293),(2,t29294),(4,t29295),(7,t29296),(8,t29297)])
theorem t14883_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,5,0,0,2,4] [] [] t14883 = true := by
  dsimp only [t14883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29292_ok,t29293_ok,t29294_ok,t29295_ok,t29296_ok,t29297_ok]
  decide +kernel
def t14882 : CertTree := (.branch false t29286 [(1,t29287),(2,t29288),(5,t29289),(7,t29290),(8,t29291)])
theorem t14882_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,5,0,0,2,4] [] [] t14882 = true := by
  dsimp only [t14882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29286_ok,t29287_ok,t29288_ok,t29289_ok,t29290_ok,t29291_ok]
  decide +kernel
def t14881 : CertTree := (.branch false t29280 [(1,t29281),(4,t29282),(5,t29283),(7,t29284),(8,t29285)])
theorem t14881_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,5,0,0,2,4] [] [] t14881 = true := by
  dsimp only [t14881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29280_ok,t29281_ok,t29282_ok,t29283_ok,t29284_ok,t29285_ok]
  decide +kernel
def t14880 : CertTree := (.advance 0 2 t29279)
theorem t14880_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,5,0,0,2,4] [] [] t14880 = true := by
  dsimp only [t14880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29279_ok]
  decide +kernel
def t14879 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t14879_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,0,0,2,4] [7] [] t14879 = true := by
  decide +kernel
def t6968 : CertTree := (.branch false t14879 [(1,t14880),(2,t14881),(4,t14882),(5,t14883),(7,t14884),(8,t14885)])
theorem t6968_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,0,0,2,4] [] [] t6968 = true := by
  dsimp only [t6968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14879_ok,t14880_ok,t14881_ok,t14882_ok,t14883_ok,t14884_ok,t14885_ok]
  decide +kernel
def t2650 : CertTree := (.advance 9 11 t6968)
theorem t2650_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,0,0,2,4] [] [] t2650 = true := by
  dsimp only [t2650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6968_ok]
  decide +kernel
end Pure12L85
