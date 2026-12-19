import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210000 : CertTree := (.conflictDup 1 3 8 10)
theorem t210000_ok : checkTreeNode 12 85 16 [6,1,15,10,8,4,9,11,14,2,3] [] [] t210000 = true := by
  decide +kernel
def t209999 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209999_ok : checkTreeNode 12 85 16 [6,1,0,10,8,4,9,11,14,2,3] [15] [] t209999 = true := by
  decide +kernel
def t207202 : CertTree := (.conflictDup 3 6 7 9)
theorem t207202_ok : checkTreeNode 12 85 15 [6,1,0,11,9,4,8,10,14,2,3] [] [] t207202 = true := by
  decide +kernel
def t207201 : CertTree := (.conflictDup 0 3 4 7)
theorem t207201_ok : checkTreeNode 12 85 15 [6,1,14,11,9,4,8,10,0,2,3] [] [] t207201 = true := by
  decide +kernel
def t207200 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207200_ok : checkTreeNode 12 85 15 [6,1,0,11,9,4,8,10,0,2,3] [14] [] t207200 = true := by
  decide +kernel
def t207199 : CertTree := (.branch false t209999 [(2,t210000)])
theorem t207199_ok : checkTreeNode 12 85 15 [6,1,0,10,8,4,9,11,14,2,3] [] [] t207199 = true := by
  dsimp only [t207199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209999_ok,t210000_ok]
  decide +kernel
def t207198 : CertTree := (.conflictDup 2 4 5 8)
theorem t207198_ok : checkTreeNode 12 85 15 [6,1,14,10,8,4,9,11,0,2,3] [] [] t207198 = true := by
  decide +kernel
def t207197 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207197_ok : checkTreeNode 12 85 15 [6,1,0,10,8,4,9,11,0,2,3] [14] [] t207197 = true := by
  decide +kernel
def t199346 : CertTree := (.branch false t207200 [(2,t207201),(8,t207202)])
theorem t199346_ok : checkTreeNode 12 85 14 [6,1,0,11,9,4,8,10,0,2,3] [] [] t199346 = true := by
  dsimp only [t199346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207200_ok,t207201_ok,t207202_ok]
  decide +kernel
def t199345 : CertTree := (.conflictDup 6 8 8 11)
theorem t199345_ok : checkTreeNode 12 85 14 [6,1,0,9,11,4,8,10,13,2,3] [] [] t199345 = true := by
  decide +kernel
def t199344 : CertTree := (.conflictDup 2 4 5 8)
theorem t199344_ok : checkTreeNode 12 85 14 [6,1,13,9,11,4,8,10,0,2,3] [] [] t199344 = true := by
  decide +kernel
def t199343 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199343_ok : checkTreeNode 12 85 14 [6,1,0,9,11,4,8,10,0,2,3] [13] [] t199343 = true := by
  decide +kernel
def t199342 : CertTree := (.conflictDup 3 5 8 11)
theorem t199342_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,11,9,13,2,3] [] [] t199342 = true := by
  decide +kernel
def t199341 : CertTree := (.conflictDup 0 3 6 8)
theorem t199341_ok : checkTreeNode 12 85 14 [6,1,13,10,8,4,11,9,0,2,3] [] [] t199341 = true := by
  decide +kernel
def t199340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199340_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,11,9,0,2,3] [13] [] t199340 = true := by
  decide +kernel
def t199339 : CertTree := (.branch false t207197 [(2,t207198),(8,t207199)])
theorem t199339_ok : checkTreeNode 12 85 14 [6,1,0,10,8,4,9,11,0,2,3] [] [] t199339 = true := by
  dsimp only [t199339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207197_ok,t207198_ok,t207199_ok]
  decide +kernel
def t181769 : CertTree := (.conflictDup 5 7 8 10)
theorem t181769_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,10,8,12,2,3] [] [] t181769 = true := by
  decide +kernel
def t181768 : CertTree := (.conflictDup 2 4 4 7)
theorem t181768_ok : checkTreeNode 12 85 13 [6,1,12,11,9,4,10,8,0,2,3] [] [] t181768 = true := by
  decide +kernel
def t181767 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181767_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,10,8,0,2,3] [12] [] t181767 = true := by
  decide +kernel
def t181766 : CertTree := (.conflictDup 5 7 8 10)
theorem t181766_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,10,8,12,2,3] [] [] t181766 = true := by
  decide +kernel
def t181765 : CertTree := (.conflictDup 1 4 5 8)
theorem t181765_ok : checkTreeNode 12 85 13 [6,1,12,9,11,4,10,8,0,2,3] [] [] t181765 = true := by
  decide +kernel
def t181764 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181764_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,10,8,0,2,3] [12] [] t181764 = true := by
  decide +kernel
def t181763 : CertTree := (.advance 4 6 t199346)
theorem t181763_ok : checkTreeNode 12 85 13 [6,1,0,11,9,4,8,10,0,2,3] [] [] t181763 = true := by
  dsimp only [t181763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199346_ok]
  decide +kernel
def t181762 : CertTree := (.branch false t199343 [(2,t199344),(8,t199345)])
theorem t181762_ok : checkTreeNode 12 85 13 [6,1,0,9,11,4,8,10,0,2,3] [] [] t181762 = true := by
  dsimp only [t181762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199343_ok,t199344_ok,t199345_ok]
  decide +kernel
def t181761 : CertTree := (.branch false t199340 [(2,t199341),(8,t199342)])
theorem t181761_ok : checkTreeNode 12 85 13 [6,1,0,10,8,4,11,9,0,2,3] [] [] t181761 = true := by
  dsimp only [t181761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199340_ok,t199341_ok,t199342_ok]
  decide +kernel
def t181760 : CertTree := (.advance 5 7 t199339)
theorem t181760_ok : checkTreeNode 12 85 13 [6,1,0,10,8,4,9,11,0,2,3] [] [] t181760 = true := by
  dsimp only [t181760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199339_ok]
  decide +kernel
def t181759 : CertTree := (.conflictDup 4 6 8 10)
theorem t181759_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,11,9,12,2,3] [] [] t181759 = true := by
  decide +kernel
def t181758 : CertTree := (.conflictDup 2 4 6 8)
theorem t181758_ok : checkTreeNode 12 85 13 [6,1,12,8,10,4,11,9,0,2,3] [] [] t181758 = true := by
  decide +kernel
def t181757 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181757_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,11,9,0,2,3] [12] [] t181757 = true := by
  decide +kernel
def t181756 : CertTree := (.conflictDup 4 6 8 10)
theorem t181756_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,9,11,12,2,3] [] [] t181756 = true := by
  decide +kernel
def t181755 : CertTree := (.conflictDup 2 4 6 8)
theorem t181755_ok : checkTreeNode 12 85 13 [6,1,12,8,10,4,9,11,0,2,3] [] [] t181755 = true := by
  decide +kernel
def t181754 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181754_ok : checkTreeNode 12 85 13 [6,1,0,8,10,4,9,11,0,2,3] [12] [] t181754 = true := by
  decide +kernel
def t151269 : CertTree := (.conflictDup 5 7 8 10)
theorem t151269_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,9,8,11,2,3] [] [] t151269 = true := by
  decide +kernel
def t151268 : CertTree := (.conflictDup 3 5 5 8)
theorem t151268_ok : checkTreeNode 12 85 12 [6,1,0,11,10,4,9,8,0,2,3] [] [] t151268 = true := by
  decide +kernel
def t151267 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t151267_ok : checkTreeNode 12 85 12 [6,1,11,0,10,4,9,8,0,2,3] [] [] t151267 = true := by
  decide +kernel
def t151266 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151266_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,9,8,0,2,3] [11] [] t151266 = true := by
  decide +kernel
def t151265 : CertTree := (.conflictDup 5 7 8 10)
theorem t151265_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,9,8,11,2,3] [] [] t151265 = true := by
  decide +kernel
def t151264 : CertTree := (.conflictDup 3 5 5 8)
theorem t151264_ok : checkTreeNode 12 85 12 [6,1,0,10,11,4,9,8,0,2,3] [] [] t151264 = true := by
  decide +kernel
def t151263 : CertTree := (.conflictDup 2 4 5 8)
theorem t151263_ok : checkTreeNode 12 85 12 [6,1,11,10,0,4,9,8,0,2,3] [] [] t151263 = true := by
  decide +kernel
def t151262 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151262_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,9,8,0,2,3] [11] [] t151262 = true := by
  decide +kernel
def t151261 : CertTree := (.conflictDup 4 6 8 10)
theorem t151261_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,10,8,11,2,3] [] [] t151261 = true := by
  decide +kernel
def t151260 : CertTree := (.branch false t181767 [(2,t181768),(8,t181769)])
theorem t151260_ok : checkTreeNode 12 85 12 [6,1,0,11,9,4,10,8,0,2,3] [] [] t151260 = true := by
  dsimp only [t151260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181767_ok,t181768_ok,t181769_ok]
  decide +kernel
def t151259 : CertTree := (.conflictDup 0 3 6 8)
theorem t151259_ok : checkTreeNode 12 85 12 [6,1,11,0,9,4,10,8,0,2,3] [] [] t151259 = true := by
  decide +kernel
def t151258 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151258_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,10,8,0,2,3] [11] [] t151258 = true := by
  decide +kernel
def t151257 : CertTree := (.conflictDup 4 6 8 10)
theorem t151257_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,0,8,11,2,3] [] [] t151257 = true := by
  decide +kernel
def t151256 : CertTree := (.conflictDup 3 5 6 8)
theorem t151256_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,11,8,0,2,3] [] [] t151256 = true := by
  decide +kernel
def t151255 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t151255_ok : checkTreeNode 12 85 12 [6,1,11,10,9,4,0,8,0,2,3] [] [] t151255 = true := by
  decide +kernel
def t151254 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151254_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,0,8,0,2,3] [11] [] t151254 = true := by
  decide +kernel
def t151253 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151253_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,10,8,11,2,3] [] [] t151253 = true := by
  decide +kernel
def t151252 : CertTree := (.branch false t181764 [(2,t181765),(8,t181766)])
theorem t151252_ok : checkTreeNode 12 85 12 [6,1,0,9,11,4,10,8,0,2,3] [] [] t151252 = true := by
  dsimp only [t151252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181764_ok,t181765_ok,t181766_ok]
  decide +kernel
def t151251 : CertTree := (.conflictDup 0 3 6 8)
theorem t151251_ok : checkTreeNode 12 85 12 [6,1,11,9,0,4,10,8,0,2,3] [] [] t151251 = true := by
  decide +kernel
def t151250 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151250_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,10,8,0,2,3] [11] [] t151250 = true := by
  decide +kernel
def t151249 : CertTree := (.conflictDup 3 5 7 9)
theorem t151249_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,0,8,11,2,3] [] [] t151249 = true := by
  decide +kernel
def t151248 : CertTree := (.conflictDup 3 5 6 8)
theorem t151248_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,11,8,0,2,3] [] [] t151248 = true := by
  decide +kernel
def t151247 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t151247_ok : checkTreeNode 12 85 12 [6,1,11,9,10,4,0,8,0,2,3] [] [] t151247 = true := by
  decide +kernel
def t151246 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151246_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,0,8,0,2,3] [11] [] t151246 = true := by
  decide +kernel
def t151245 : CertTree := (.conflictDup 4 7 7 10)
theorem t151245_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,8,9,11,2,3] [] [] t151245 = true := by
  decide +kernel
def t151244 : CertTree := (.conflictDup 3 5 5 8)
theorem t151244_ok : checkTreeNode 12 85 12 [6,1,0,11,10,4,8,9,0,2,3] [] [] t151244 = true := by
  decide +kernel
def t151243 : CertTree := (.conflictDup 1 3 5 7)
theorem t151243_ok : checkTreeNode 12 85 12 [6,1,11,0,10,4,8,9,0,2,3] [] [] t151243 = true := by
  decide +kernel
def t151242 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151242_ok : checkTreeNode 12 85 12 [6,1,0,0,10,4,8,9,0,2,3] [11] [] t151242 = true := by
  decide +kernel
def t151241 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151241_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,8,9,11,2,3] [] [] t151241 = true := by
  decide +kernel
def t151240 : CertTree := (.conflictDup 3 5 5 8)
theorem t151240_ok : checkTreeNode 12 85 12 [6,1,0,10,11,4,8,9,0,2,3] [] [] t151240 = true := by
  decide +kernel
def t151239 : CertTree := (.conflictDup 2 4 5 8)
theorem t151239_ok : checkTreeNode 12 85 12 [6,1,11,10,0,4,8,9,0,2,3] [] [] t151239 = true := by
  decide +kernel
def t151238 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151238_ok : checkTreeNode 12 85 12 [6,1,0,10,0,4,8,9,0,2,3] [11] [] t151238 = true := by
  decide +kernel
def t151237 : CertTree := (.conflictDup 4 6 8 10)
theorem t151237_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,8,10,11,2,3] [] [] t151237 = true := by
  decide +kernel
def t151236 : CertTree := (.advance 5 7 t181763)
theorem t151236_ok : checkTreeNode 12 85 12 [6,1,0,11,9,4,8,10,0,2,3] [] [] t151236 = true := by
  dsimp only [t151236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181763_ok]
  decide +kernel
def t151235 : CertTree := (.conflictDup 0 3 6 8)
theorem t151235_ok : checkTreeNode 12 85 12 [6,1,11,0,9,4,8,10,0,2,3] [] [] t151235 = true := by
  decide +kernel
def t151234 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151234_ok : checkTreeNode 12 85 12 [6,1,0,0,9,4,8,10,0,2,3] [11] [] t151234 = true := by
  decide +kernel
def t151233 : CertTree := (.conflictDup 4 6 8 10)
theorem t151233_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,0,11,2,3] [] [] t151233 = true := by
  decide +kernel
def t151232 : CertTree := (.conflictDup 3 5 6 8)
theorem t151232_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,11,0,2,3] [] [] t151232 = true := by
  decide +kernel
def t151231 : CertTree := (.conflictDup 1 3 5 7)
theorem t151231_ok : checkTreeNode 12 85 12 [6,1,11,10,9,4,8,0,0,2,3] [] [] t151231 = true := by
  decide +kernel
def t151230 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151230_ok : checkTreeNode 12 85 12 [6,1,0,10,9,4,8,0,0,2,3] [11] [] t151230 = true := by
  decide +kernel
def t151229 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151229_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,8,10,11,2,3] [] [] t151229 = true := by
  decide +kernel
def t151228 : CertTree := (.advance 5 7 t181762)
theorem t151228_ok : checkTreeNode 12 85 12 [6,1,0,9,11,4,8,10,0,2,3] [] [] t151228 = true := by
  dsimp only [t151228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181762_ok]
  decide +kernel
def t151227 : CertTree := (.conflictDup 0 3 6 8)
theorem t151227_ok : checkTreeNode 12 85 12 [6,1,11,9,0,4,8,10,0,2,3] [] [] t151227 = true := by
  decide +kernel
def t151226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151226_ok : checkTreeNode 12 85 12 [6,1,0,9,0,4,8,10,0,2,3] [11] [] t151226 = true := by
  decide +kernel
def t151225 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t151225_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,0,11,2,3] [] [] t151225 = true := by
  decide +kernel
def t151224 : CertTree := (.conflictDup 3 5 6 8)
theorem t151224_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,11,0,2,3] [] [] t151224 = true := by
  decide +kernel
def t151223 : CertTree := (.conflictDup 1 3 5 7)
theorem t151223_ok : checkTreeNode 12 85 12 [6,1,11,9,10,4,8,0,0,2,3] [] [] t151223 = true := by
  decide +kernel
def t151222 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151222_ok : checkTreeNode 12 85 12 [6,1,0,9,10,4,8,0,0,2,3] [11] [] t151222 = true := by
  decide +kernel
def t151221 : CertTree := (.conflictDup 4 7 7 10)
theorem t151221_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,10,9,11,2,3] [] [] t151221 = true := by
  decide +kernel
def t151220 : CertTree := (.conflictDup 3 5 6 8)
theorem t151220_ok : checkTreeNode 12 85 12 [6,1,0,11,8,4,10,9,0,2,3] [] [] t151220 = true := by
  decide +kernel
def t151219 : CertTree := (.conflictDup 1 3 4 6)
theorem t151219_ok : checkTreeNode 12 85 12 [6,1,11,0,8,4,10,9,0,2,3] [] [] t151219 = true := by
  decide +kernel
def t151218 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151218_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,10,9,0,2,3] [11] [] t151218 = true := by
  decide +kernel
def t151217 : CertTree := (.conflictDup 3 6 7 10)
theorem t151217_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,0,9,11,2,3] [] [] t151217 = true := by
  decide +kernel
def t151216 : CertTree := (.advance 4 6 t181761)
theorem t151216_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,11,9,0,2,3] [] [] t151216 = true := by
  dsimp only [t151216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181761_ok]
  decide +kernel
def t151215 : CertTree := (.conflictDup 1 3 4 6)
theorem t151215_ok : checkTreeNode 12 85 12 [6,1,11,10,8,4,0,9,0,2,3] [] [] t151215 = true := by
  decide +kernel
def t151214 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151214_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,0,9,0,2,3] [11] [] t151214 = true := by
  decide +kernel
def t151213 : CertTree := (.conflictDup 5 7 8 10)
theorem t151213_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,9,10,11,2,3] [] [] t151213 = true := by
  decide +kernel
def t151212 : CertTree := (.conflictDup 3 5 6 8)
theorem t151212_ok : checkTreeNode 12 85 12 [6,1,0,11,8,4,9,10,0,2,3] [] [] t151212 = true := by
  decide +kernel
def t151211 : CertTree := (.conflictDup 1 3 4 6)
theorem t151211_ok : checkTreeNode 12 85 12 [6,1,11,0,8,4,9,10,0,2,3] [] [] t151211 = true := by
  decide +kernel
def t151210 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151210_ok : checkTreeNode 12 85 12 [6,1,0,0,8,4,9,10,0,2,3] [11] [] t151210 = true := by
  decide +kernel
def t151209 : CertTree := (.conflictDup 5 7 8 10)
theorem t151209_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,0,11,2,3] [] [] t151209 = true := by
  decide +kernel
def t151208 : CertTree := (.advance 4 6 t181760)
theorem t151208_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,11,0,2,3] [] [] t151208 = true := by
  dsimp only [t151208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181760_ok]
  decide +kernel
def t151207 : CertTree := (.conflictDup 2 4 4 7)
theorem t151207_ok : checkTreeNode 12 85 12 [6,1,11,10,8,4,9,0,0,2,3] [] [] t151207 = true := by
  decide +kernel
def t151206 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151206_ok : checkTreeNode 12 85 12 [6,1,0,10,8,4,9,0,0,2,3] [11] [] t151206 = true := by
  decide +kernel
def t151205 : CertTree := (.conflictDup 3 6 7 9)
theorem t151205_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,0,10,11,2,3] [] [] t151205 = true := by
  decide +kernel
def t151204 : CertTree := (.conflictDup 3 6 6 8)
theorem t151204_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,11,10,0,2,3] [] [] t151204 = true := by
  decide +kernel
def t151203 : CertTree := (.conflictDup 1 3 4 6)
theorem t151203_ok : checkTreeNode 12 85 12 [6,1,11,9,8,4,0,10,0,2,3] [] [] t151203 = true := by
  decide +kernel
def t151202 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151202_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,0,10,0,2,3] [11] [] t151202 = true := by
  decide +kernel
def t151201 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t151201_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,0,11,2,3] [] [] t151201 = true := by
  decide +kernel
def t151200 : CertTree := (.conflictDup 3 6 6 8)
theorem t151200_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,11,0,2,3] [] [] t151200 = true := by
  decide +kernel
def t151199 : CertTree := (.conflictDup 1 3 4 6)
theorem t151199_ok : checkTreeNode 12 85 12 [6,1,11,9,8,4,10,0,0,2,3] [] [] t151199 = true := by
  decide +kernel
def t151198 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151198_ok : checkTreeNode 12 85 12 [6,1,0,9,8,4,10,0,0,2,3] [11] [] t151198 = true := by
  decide +kernel
def t151197 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t151197_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,10,9,11,2,3] [] [] t151197 = true := by
  decide +kernel
def t151196 : CertTree := (.conflictDup 3 5 6 8)
theorem t151196_ok : checkTreeNode 12 85 12 [6,1,0,8,11,4,10,9,0,2,3] [] [] t151196 = true := by
  decide +kernel
def t151195 : CertTree := (.conflictDup 2 4 6 8)
theorem t151195_ok : checkTreeNode 12 85 12 [6,1,11,8,0,4,10,9,0,2,3] [] [] t151195 = true := by
  decide +kernel
def t151194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151194_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,10,9,0,2,3] [11] [] t151194 = true := by
  decide +kernel
def t151193 : CertTree := (.conflictDup 3 6 7 10)
theorem t151193_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,0,9,11,2,3] [] [] t151193 = true := by
  decide +kernel
def t151192 : CertTree := (.branch false t181757 [(2,t181758),(8,t181759)])
theorem t151192_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,11,9,0,2,3] [] [] t151192 = true := by
  dsimp only [t151192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181757_ok,t181758_ok,t181759_ok]
  decide +kernel
def t151191 : CertTree := (.conflictDup 0 3 3 5)
theorem t151191_ok : checkTreeNode 12 85 12 [6,1,11,8,10,4,0,9,0,2,3] [] [] t151191 = true := by
  decide +kernel
def t151190 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151190_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,0,9,0,2,3] [11] [] t151190 = true := by
  decide +kernel
def t151189 : CertTree := (.conflictDup 5 7 8 10)
theorem t151189_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,9,10,11,2,3] [] [] t151189 = true := by
  decide +kernel
def t151188 : CertTree := (.conflictDup 3 5 6 8)
theorem t151188_ok : checkTreeNode 12 85 12 [6,1,0,8,11,4,9,10,0,2,3] [] [] t151188 = true := by
  decide +kernel
def t151187 : CertTree := (.conflictDup 2 4 6 8)
theorem t151187_ok : checkTreeNode 12 85 12 [6,1,11,8,0,4,9,10,0,2,3] [] [] t151187 = true := by
  decide +kernel
def t151186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151186_ok : checkTreeNode 12 85 12 [6,1,0,8,0,4,9,10,0,2,3] [11] [] t151186 = true := by
  decide +kernel
def t151185 : CertTree := (.conflictDup 5 7 8 10)
theorem t151185_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,0,11,2,3] [] [] t151185 = true := by
  decide +kernel
def t151184 : CertTree := (.branch false t181754 [(2,t181755),(8,t181756)])
theorem t151184_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,11,0,2,3] [] [] t151184 = true := by
  dsimp only [t151184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181754_ok,t181755_ok,t181756_ok]
  decide +kernel
def t151183 : CertTree := (.conflictDup 0 3 3 5)
theorem t151183_ok : checkTreeNode 12 85 12 [6,1,11,8,10,4,9,0,0,2,3] [] [] t151183 = true := by
  decide +kernel
def t151182 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151182_ok : checkTreeNode 12 85 12 [6,1,0,8,10,4,9,0,0,2,3] [11] [] t151182 = true := by
  decide +kernel
def t151181 : CertTree := (.conflictDup 4 6 8 10)
theorem t151181_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,0,10,11,2,3] [] [] t151181 = true := by
  decide +kernel
def t151180 : CertTree := (.conflictDup 3 6 6 8)
theorem t151180_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,11,10,0,2,3] [] [] t151180 = true := by
  decide +kernel
def t151179 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151179_ok : checkTreeNode 12 85 12 [6,1,11,8,9,4,0,10,0,2,3] [] [] t151179 = true := by
  decide +kernel
def t151178 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151178_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,0,10,0,2,3] [11] [] t151178 = true := by
  decide +kernel
def t151177 : CertTree := (.conflictDup 4 6 8 10)
theorem t151177_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,0,11,2,3] [] [] t151177 = true := by
  decide +kernel
def t151176 : CertTree := (.conflictDup 3 6 6 8)
theorem t151176_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,11,0,2,3] [] [] t151176 = true := by
  decide +kernel
def t151175 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t151175_ok : checkTreeNode 12 85 12 [6,1,11,8,9,4,10,0,0,2,3] [] [] t151175 = true := by
  decide +kernel
def t151174 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151174_ok : checkTreeNode 12 85 12 [6,1,0,8,9,4,10,0,0,2,3] [11] [] t151174 = true := by
  decide +kernel
def t111528 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t111528_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,9,8,10,2,3] [] [] t111528 = true := by
  decide +kernel
def t111527 : CertTree := (.branch false t151266 [(2,t151267),(3,t151268),(8,t151269)])
theorem t111527_ok : checkTreeNode 12 85 11 [6,1,0,0,10,4,9,8,0,2,3] [] [] t111527 = true := by
  dsimp only [t111527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151266_ok,t151267_ok,t151268_ok,t151269_ok]
  decide +kernel
def t111526 : CertTree := (.branch false t151262 [(2,t151263),(4,t151264),(8,t151265)])
theorem t111526_ok : checkTreeNode 12 85 11 [6,1,0,10,0,4,9,8,0,2,3] [] [] t111526 = true := by
  dsimp only [t111526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151262_ok,t151263_ok,t151264_ok,t151265_ok]
  decide +kernel
def t111525 : CertTree := (.conflictDup 0 3 6 8)
theorem t111525_ok : checkTreeNode 12 85 11 [6,1,10,0,0,4,9,8,0,2,3] [] [] t111525 = true := by
  decide +kernel
def t111524 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111524_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,9,8,0,2,3] [10] [] t111524 = true := by
  decide +kernel
def t111523 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t111523_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,0,8,10,2,3] [] [] t111523 = true := by
  decide +kernel
def t111522 : CertTree := (.branch false t151258 [(2,t151259),(3,t151260),(8,t151261)])
theorem t111522_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,10,8,0,2,3] [] [] t111522 = true := by
  dsimp only [t111522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151258_ok,t151259_ok,t151260_ok,t151261_ok]
  decide +kernel
def t111521 : CertTree := (.branch false t151254 [(2,t151255),(6,t151256),(8,t151257)])
theorem t111521_ok : checkTreeNode 12 85 11 [6,1,0,10,9,4,0,8,0,2,3] [] [] t111521 = true := by
  dsimp only [t111521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151254_ok,t151255_ok,t151256_ok,t151257_ok]
  decide +kernel
def t111520 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca34420c2104),(1666,p 0x739c2108)] [])
theorem t111520_ok : checkTreeNode 12 85 11 [6,1,10,0,9,4,0,8,0,2,3] [] [] t111520 = true := by
  decide +kernel
def t111519 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111519_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,0,8,0,2,3] [10] [] t111519 = true := by
  decide +kernel
def t111518 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t111518_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,0,8,10,2,3] [] [] t111518 = true := by
  decide +kernel
def t111517 : CertTree := (.branch false t151250 [(2,t151251),(4,t151252),(8,t151253)])
theorem t111517_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,10,8,0,2,3] [] [] t111517 = true := by
  dsimp only [t111517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151250_ok,t151251_ok,t151252_ok,t151253_ok]
  decide +kernel
def t111516 : CertTree := (.branch false t151246 [(2,t151247),(6,t151248),(8,t151249)])
theorem t111516_ok : checkTreeNode 12 85 11 [6,1,0,9,10,4,0,8,0,2,3] [] [] t111516 = true := by
  dsimp only [t111516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151246_ok,t151247_ok,t151248_ok,t151249_ok]
  decide +kernel
def t111515 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t111515_ok : checkTreeNode 12 85 11 [6,1,10,9,0,4,0,8,0,2,3] [] [] t111515 = true := by
  decide +kernel
def t111514 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111514_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,0,8,0,2,3] [10] [] t111514 = true := by
  decide +kernel
def t111513 : CertTree := (.conflictDup 5 7 8 10)
theorem t111513_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,8,9,10,2,3] [] [] t111513 = true := by
  decide +kernel
def t111512 : CertTree := (.branch false t151242 [(2,t151243),(3,t151244),(8,t151245)])
theorem t111512_ok : checkTreeNode 12 85 11 [6,1,0,0,10,4,8,9,0,2,3] [] [] t111512 = true := by
  dsimp only [t111512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151242_ok,t151243_ok,t151244_ok,t151245_ok]
  decide +kernel
def t111511 : CertTree := (.branch false t151238 [(2,t151239),(4,t151240),(8,t151241)])
theorem t111511_ok : checkTreeNode 12 85 11 [6,1,0,10,0,4,8,9,0,2,3] [] [] t111511 = true := by
  dsimp only [t111511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151238_ok,t151239_ok,t151240_ok,t151241_ok]
  decide +kernel
def t111510 : CertTree := (.conflictDup 0 3 6 8)
theorem t111510_ok : checkTreeNode 12 85 11 [6,1,10,0,0,4,8,9,0,2,3] [] [] t111510 = true := by
  decide +kernel
def t111509 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111509_ok : checkTreeNode 12 85 11 [6,1,0,0,0,4,8,9,0,2,3] [10] [] t111509 = true := by
  decide +kernel
def t111508 : CertTree := (.conflictDup 5 7 8 10)
theorem t111508_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,0,10,2,3] [] [] t111508 = true := by
  decide +kernel
def t111507 : CertTree := (.branch false t151234 [(2,t151235),(3,t151236),(8,t151237)])
theorem t111507_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,10,0,2,3] [] [] t111507 = true := by
  dsimp only [t111507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151234_ok,t151235_ok,t151236_ok,t151237_ok]
  decide +kernel
def t111506 : CertTree := (.branch false t151230 [(2,t151231),(7,t151232),(8,t151233)])
theorem t111506_ok : checkTreeNode 12 85 11 [6,1,0,10,9,4,8,0,0,2,3] [] [] t111506 = true := by
  dsimp only [t111506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151230_ok,t151231_ok,t151232_ok,t151233_ok]
  decide +kernel
def t111505 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t111505_ok : checkTreeNode 12 85 11 [6,1,10,0,9,4,8,0,0,2,3] [] [] t111505 = true := by
  decide +kernel
def t111504 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111504_ok : checkTreeNode 12 85 11 [6,1,0,0,9,4,8,0,0,2,3] [10] [] t111504 = true := by
  decide +kernel
def t111503 : CertTree := (.conflictDup 5 7 8 10)
theorem t111503_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,0,10,2,3] [] [] t111503 = true := by
  decide +kernel
def t111502 : CertTree := (.branch false t151226 [(2,t151227),(4,t151228),(8,t151229)])
theorem t111502_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,10,0,2,3] [] [] t111502 = true := by
  dsimp only [t111502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151226_ok,t151227_ok,t151228_ok,t151229_ok]
  decide +kernel
def t111501 : CertTree := (.branch false t151222 [(2,t151223),(7,t151224),(8,t151225)])
theorem t111501_ok : checkTreeNode 12 85 11 [6,1,0,9,10,4,8,0,0,2,3] [] [] t111501 = true := by
  dsimp only [t111501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151222_ok,t151223_ok,t151224_ok,t151225_ok]
  decide +kernel
def t111500 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111500_ok : checkTreeNode 12 85 11 [6,1,10,9,0,4,8,0,0,2,3] [] [] t111500 = true := by
  decide +kernel
def t111499 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111499_ok : checkTreeNode 12 85 11 [6,1,0,9,0,4,8,0,0,2,3] [10] [] t111499 = true := by
  decide +kernel
def t111498 : CertTree := (.conflictDup 4 6 8 10)
theorem t111498_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,0,9,10,2,3] [] [] t111498 = true := by
  decide +kernel
def t111497 : CertTree := (.branch false t151218 [(2,t151219),(3,t151220),(8,t151221)])
theorem t111497_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,10,9,0,2,3] [] [] t111497 = true := by
  dsimp only [t111497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151218_ok,t151219_ok,t151220_ok,t151221_ok]
  decide +kernel
def t111496 : CertTree := (.branch false t151214 [(2,t151215),(6,t151216),(8,t151217)])
theorem t111496_ok : checkTreeNode 12 85 11 [6,1,0,10,8,4,0,9,0,2,3] [] [] t111496 = true := by
  dsimp only [t111496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151214_ok,t151215_ok,t151216_ok,t151217_ok]
  decide +kernel
def t111495 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t111495_ok : checkTreeNode 12 85 11 [6,1,10,0,8,4,0,9,0,2,3] [] [] t111495 = true := by
  decide +kernel
def t111494 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111494_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,0,9,0,2,3] [10] [] t111494 = true := by
  decide +kernel
def t111493 : CertTree := (.conflictDup 4 6 8 10)
theorem t111493_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,0,10,2,3] [] [] t111493 = true := by
  decide +kernel
def t111492 : CertTree := (.branch false t151210 [(2,t151211),(3,t151212),(8,t151213)])
theorem t111492_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,10,0,2,3] [] [] t111492 = true := by
  dsimp only [t111492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151210_ok,t151211_ok,t151212_ok,t151213_ok]
  decide +kernel
def t111491 : CertTree := (.branch false t151206 [(2,t151207),(7,t151208),(8,t151209)])
theorem t111491_ok : checkTreeNode 12 85 11 [6,1,0,10,8,4,9,0,0,2,3] [] [] t111491 = true := by
  dsimp only [t111491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151206_ok,t151207_ok,t151208_ok,t151209_ok]
  decide +kernel
def t111490 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t111490_ok : checkTreeNode 12 85 11 [6,1,10,0,8,4,9,0,0,2,3] [] [] t111490 = true := by
  decide +kernel
def t111489 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111489_ok : checkTreeNode 12 85 11 [6,1,0,0,8,4,9,0,0,2,3] [10] [] t111489 = true := by
  decide +kernel
def t111488 : CertTree := (.conflictDup 4 6 8 10)
theorem t111488_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,0,10,2,3] [] [] t111488 = true := by
  decide +kernel
def t111487 : CertTree := (.branch false t151202 [(2,t151203),(6,t151204),(8,t151205)])
theorem t111487_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,10,0,2,3] [] [] t111487 = true := by
  dsimp only [t111487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151202_ok,t151203_ok,t151204_ok,t151205_ok]
  decide +kernel
def t111486 : CertTree := (.branch false t151198 [(2,t151199),(7,t151200),(8,t151201)])
theorem t111486_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,10,0,0,2,3] [] [] t111486 = true := by
  dsimp only [t111486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151198_ok,t151199_ok,t151200_ok,t151201_ok]
  decide +kernel
def t111485 : CertTree := (.conflictDup 0 3 3 5)
theorem t111485_ok : checkTreeNode 12 85 11 [6,1,10,9,8,4,0,0,0,2,3] [] [] t111485 = true := by
  decide +kernel
def t111484 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111484_ok : checkTreeNode 12 85 11 [6,1,0,9,8,4,0,0,0,2,3] [10] [] t111484 = true := by
  decide +kernel
def t111483 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t111483_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,0,9,10,2,3] [] [] t111483 = true := by
  decide +kernel
def t111482 : CertTree := (.branch false t151194 [(2,t151195),(4,t151196),(8,t151197)])
theorem t111482_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,10,9,0,2,3] [] [] t111482 = true := by
  dsimp only [t111482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151194_ok,t151195_ok,t151196_ok,t151197_ok]
  decide +kernel
def t111481 : CertTree := (.branch false t151190 [(2,t151191),(6,t151192),(8,t151193)])
theorem t111481_ok : checkTreeNode 12 85 11 [6,1,0,8,10,4,0,9,0,2,3] [] [] t111481 = true := by
  dsimp only [t111481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151190_ok,t151191_ok,t151192_ok,t151193_ok]
  decide +kernel
def t111480 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t111480_ok : checkTreeNode 12 85 11 [6,1,10,8,0,4,0,9,0,2,3] [] [] t111480 = true := by
  decide +kernel
def t111479 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111479_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,0,9,0,2,3] [10] [] t111479 = true := by
  decide +kernel
def t111478 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e314824418818c2),(1428,p 0x421018a50e18c4)] [])
theorem t111478_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,0,10,2,3] [] [] t111478 = true := by
  decide +kernel
def t111477 : CertTree := (.branch false t151186 [(2,t151187),(4,t151188),(8,t151189)])
theorem t111477_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,10,0,2,3] [] [] t111477 = true := by
  dsimp only [t111477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151186_ok,t151187_ok,t151188_ok,t151189_ok]
  decide +kernel
def t111476 : CertTree := (.branch false t151182 [(2,t151183),(7,t151184),(8,t151185)])
theorem t111476_ok : checkTreeNode 12 85 11 [6,1,0,8,10,4,9,0,0,2,3] [] [] t111476 = true := by
  dsimp only [t111476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151182_ok,t151183_ok,t151184_ok,t151185_ok]
  decide +kernel
def t111475 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111475_ok : checkTreeNode 12 85 11 [6,1,10,8,0,4,9,0,0,2,3] [] [] t111475 = true := by
  decide +kernel
def t111474 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111474_ok : checkTreeNode 12 85 11 [6,1,0,8,0,4,9,0,0,2,3] [10] [] t111474 = true := by
  decide +kernel
def t111473 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t111473_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,0,10,2,3] [] [] t111473 = true := by
  decide +kernel
def t111472 : CertTree := (.branch false t151178 [(2,t151179),(6,t151180),(8,t151181)])
theorem t111472_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,10,0,2,3] [] [] t111472 = true := by
  dsimp only [t111472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151178_ok,t151179_ok,t151180_ok,t151181_ok]
  decide +kernel
def t111471 : CertTree := (.branch false t151174 [(2,t151175),(7,t151176),(8,t151177)])
theorem t111471_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,10,0,0,2,3] [] [] t111471 = true := by
  dsimp only [t111471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151174_ok,t151175_ok,t151176_ok,t151177_ok]
  decide +kernel
def t111470 : CertTree := (.conflictDup 0 3 3 5)
theorem t111470_ok : checkTreeNode 12 85 11 [6,1,10,8,9,4,0,0,0,2,3] [] [] t111470 = true := by
  decide +kernel
def t111469 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111469_ok : checkTreeNode 12 85 11 [6,1,0,8,9,4,0,0,0,2,3] [10] [] t111469 = true := by
  decide +kernel
def t73142 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t73142_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,0,8,9,2,3] [] [] t73142 = true := by
  decide +kernel
def t73141 : CertTree := (.branch false t111524 [(2,t111525),(3,t111526),(4,t111527),(8,t111528)])
theorem t73141_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,9,8,0,2,3] [] [] t73141 = true := by
  dsimp only [t73141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111524_ok,t111525_ok,t111526_ok,t111527_ok,t111528_ok]
  decide +kernel
def t73140 : CertTree := (.branch false t111519 [(2,t111520),(3,t111521),(6,t111522),(8,t111523)])
theorem t73140_ok : checkTreeNode 12 85 10 [6,1,0,0,9,4,0,8,0,2,3] [] [] t73140 = true := by
  dsimp only [t73140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111519_ok,t111520_ok,t111521_ok,t111522_ok,t111523_ok]
  decide +kernel
def t73139 : CertTree := (.branch false t111514 [(2,t111515),(4,t111516),(6,t111517),(8,t111518)])
theorem t73139_ok : checkTreeNode 12 85 10 [6,1,0,9,0,4,0,8,0,2,3] [] [] t73139 = true := by
  dsimp only [t73139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111514_ok,t111515_ok,t111516_ok,t111517_ok,t111518_ok]
  decide +kernel
def t73138 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(714,p 0x1494911ce61a2108),(714,p 0x1ce7162108)] [])
theorem t73138_ok : checkTreeNode 12 85 10 [6,1,9,0,0,4,0,8,0,2,3] [] [] t73138 = true := by
  decide +kernel
def t73137 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t73137_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,0,8,0,2,3] [9] [] t73137 = true := by
  decide +kernel
def t73136 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t73136_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,0,9,2,3] [] [] t73136 = true := by
  decide +kernel
def t73135 : CertTree := (.branch false t111509 [(2,t111510),(3,t111511),(4,t111512),(8,t111513)])
theorem t73135_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,9,0,2,3] [] [] t73135 = true := by
  dsimp only [t73135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111509_ok,t111510_ok,t111511_ok,t111512_ok,t111513_ok]
  decide +kernel
def t73134 : CertTree := (.branch false t111504 [(2,t111505),(3,t111506),(7,t111507),(8,t111508)])
theorem t73134_ok : checkTreeNode 12 85 10 [6,1,0,0,9,4,8,0,0,2,3] [] [] t73134 = true := by
  dsimp only [t73134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111504_ok,t111505_ok,t111506_ok,t111507_ok,t111508_ok]
  decide +kernel
def t73133 : CertTree := (.branch false t111499 [(2,t111500),(4,t111501),(7,t111502),(8,t111503)])
theorem t73133_ok : checkTreeNode 12 85 10 [6,1,0,9,0,4,8,0,0,2,3] [] [] t73133 = true := by
  dsimp only [t73133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111499_ok,t111500_ok,t111501_ok,t111502_ok,t111503_ok]
  decide +kernel
def t73132 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t73132_ok : checkTreeNode 12 85 10 [6,1,9,0,0,4,8,0,0,2,3] [] [] t73132 = true := by
  decide +kernel
def t73131 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t73131_ok : checkTreeNode 12 85 10 [6,1,0,0,0,4,8,0,0,2,3] [9] [] t73131 = true := by
  decide +kernel
def t73130 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t73130_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,0,9,2,3] [] [] t73130 = true := by
  decide +kernel
def t73129 : CertTree := (.branch false t111494 [(2,t111495),(3,t111496),(6,t111497),(8,t111498)])
theorem t73129_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,9,0,2,3] [] [] t73129 = true := by
  dsimp only [t73129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111494_ok,t111495_ok,t111496_ok,t111497_ok,t111498_ok]
  decide +kernel
def t73128 : CertTree := (.branch false t111489 [(2,t111490),(3,t111491),(7,t111492),(8,t111493)])
theorem t73128_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,9,0,0,2,3] [] [] t73128 = true := by
  dsimp only [t73128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111489_ok,t111490_ok,t111491_ok,t111492_ok,t111493_ok]
  decide +kernel
def t73127 : CertTree := (.branch false t111484 [(2,t111485),(6,t111486),(7,t111487),(8,t111488)])
theorem t73127_ok : checkTreeNode 12 85 10 [6,1,0,9,8,4,0,0,0,2,3] [] [] t73127 = true := by
  dsimp only [t73127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111484_ok,t111485_ok,t111486_ok,t111487_ok,t111488_ok]
  decide +kernel
def t73126 : CertTree := (.dual 10001 [(1667,p 0x5d14473982908),(1666,p 0x1744739c2908),(3334,p 0x44739c2108)] [])
theorem t73126_ok : checkTreeNode 12 85 10 [6,1,9,0,8,4,0,0,0,2,3] [] [] t73126 = true := by
  decide +kernel
def t73125 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73125_ok : checkTreeNode 12 85 10 [6,1,0,0,8,4,0,0,0,2,3] [9] [] t73125 = true := by
  decide +kernel
def t73124 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e314824418818c2),(1428,p 0x89e39cc18a50e18c4)] [])
theorem t73124_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,0,9,2,3] [] [] t73124 = true := by
  decide +kernel
def t73123 : CertTree := (.branch false t111479 [(2,t111480),(4,t111481),(6,t111482),(8,t111483)])
theorem t73123_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,9,0,2,3] [] [] t73123 = true := by
  dsimp only [t73123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111479_ok,t111480_ok,t111481_ok,t111482_ok,t111483_ok]
  decide +kernel
def t73122 : CertTree := (.branch false t111474 [(2,t111475),(4,t111476),(7,t111477),(8,t111478)])
theorem t73122_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,9,0,0,2,3] [] [] t73122 = true := by
  dsimp only [t73122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111474_ok,t111475_ok,t111476_ok,t111477_ok,t111478_ok]
  decide +kernel
def t73121 : CertTree := (.branch false t111469 [(2,t111470),(6,t111471),(7,t111472),(8,t111473)])
theorem t73121_ok : checkTreeNode 12 85 10 [6,1,0,8,9,4,0,0,0,2,3] [] [] t73121 = true := by
  dsimp only [t73121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111469_ok,t111470_ok,t111471_ok,t111472_ok,t111473_ok]
  decide +kernel
def t73120 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t73120_ok : checkTreeNode 12 85 10 [6,1,9,8,0,4,0,0,0,2,3] [] [] t73120 = true := by
  decide +kernel
def t73119 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73119_ok : checkTreeNode 12 85 10 [6,1,0,8,0,4,0,0,0,2,3] [9] [] t73119 = true := by
  decide +kernel
def t39487 : CertTree := (.dual 10000 [(3333,p 0x99e39cc3491c318818c2),(3334,p 0x111ce7162108)] [])
theorem t39487_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,0,8,2,3] [] [] t39487 = true := by
  decide +kernel
def t39486 : CertTree := (.branch false t73137 [(2,t73138),(3,t73139),(4,t73140),(6,t73141),(8,t73142)])
theorem t39486_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,8,0,2,3] [] [] t39486 = true := by
  dsimp only [t39486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73137_ok,t73138_ok,t73139_ok,t73140_ok,t73141_ok,t73142_ok]
  decide +kernel
def t39485 : CertTree := (.branch false t73131 [(2,t73132),(3,t73133),(4,t73134),(7,t73135),(8,t73136)])
theorem t39485_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,8,0,0,2,3] [] [] t39485 = true := by
  dsimp only [t39485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73131_ok,t73132_ok,t73133_ok,t73134_ok,t73135_ok,t73136_ok]
  decide +kernel
def t39484 : CertTree := (.branch false t73125 [(2,t73126),(3,t73127),(6,t73128),(7,t73129),(8,t73130)])
theorem t39484_ok : checkTreeNode 12 85 9 [6,1,0,0,8,4,0,0,0,2,3] [] [] t39484 = true := by
  dsimp only [t39484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73125_ok,t73126_ok,t73127_ok,t73128_ok,t73129_ok,t73130_ok]
  decide +kernel
def t39483 : CertTree := (.branch false t73119 [(2,t73120),(4,t73121),(6,t73122),(7,t73123),(8,t73124)])
theorem t39483_ok : checkTreeNode 12 85 9 [6,1,0,8,0,4,0,0,0,2,3] [] [] t39483 = true := by
  dsimp only [t39483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73119_ok,t73120_ok,t73121_ok,t73122_ok,t73123_ok,t73124_ok]
  decide +kernel
def t39482 : CertTree := (.dual 9 [(1,p 0x175d120e61e68841842082102),(1,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t39482_ok : checkTreeNode 12 85 9 [6,1,8,0,0,4,0,0,0,2,3] [] [] t39482 = true := by
  decide +kernel
def t39481 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39481_ok : checkTreeNode 12 85 9 [6,1,0,0,0,4,0,0,0,2,3] [8] [] t39481 = true := by
  decide +kernel
def t19607 : CertTree := (.branch false t39481 [(2,t39482),(3,t39483),(4,t39484),(6,t39485),(7,t39486),(8,t39487)])
theorem t19607_ok : checkTreeNode 12 85 8 [6,1,0,0,0,4,0,0,0,2,3] [] [] t19607 = true := by
  dsimp only [t19607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39481_ok,t39482_ok,t39483_ok,t39484_ok,t39485_ok,t39486_ok,t39487_ok]
  decide +kernel
def t9040 : CertTree := (.dual 5 [(1,p 0x1544839879a4883107),(2,p 0x3)] [])
theorem t9040_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,0,6,2,3] [] [] t9040 = true := by
  decide +kernel
def t9039 : CertTree := (.dual 5 [(1,p 0x2e525044839879a4883107),(2,p 0x3)] [])
theorem t9039_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,6,0,2,3] [] [] t9039 = true := by
  decide +kernel
def t9038 : CertTree := (.dual 5 [(1,p 0x2ea90838841879a4883107),(2,p 0x3)] [])
theorem t9038_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,6,0,0,2,3] [] [] t9038 = true := by
  decide +kernel
def t9037 : CertTree := (.dual 9997 [(161,p 0x2ebae59cc28e52278e310d),(645,p 0x2eba241cc20e51a58a3107),(323,p 0x2eba241cc1ce51a4883107),(323,p 0x174511ce6163863107),(322,p 0x1744f1ce6163863105)] [])
theorem t9037_ok : checkTreeNode 12 85 7 [0,1,0,0,6,4,0,0,0,2,3] [] [] t9037 = true := by
  decide +kernel
def t9036 : CertTree := (.dual 5 [(1,p 0x2eaa241cc3c62904883107),(2,p 0x3)] [])
theorem t9036_ok : checkTreeNode 12 85 7 [0,1,0,6,0,4,0,0,0,2,3] [] [] t9036 = true := by
  decide +kernel
def t9035 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f18830a410b),(1,p 0x2eba641cc3cd1483084109),(2,p 0x2eba241cc3cd1083084109),(3,p 0x5d144739868a4207),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t9035_ok : checkTreeNode 12 85 7 [0,1,6,0,0,4,0,0,0,2,3] [] [] t9035 = true := by
  decide +kernel
def t9034 : CertTree := (.advance 0 2 t19607)
theorem t9034_ok : checkTreeNode 12 85 7 [6,1,0,0,0,4,0,0,0,2,3] [] [] t9034 = true := by
  dsimp only [t9034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19607_ok]
  decide +kernel
def t9033 : CertTree := (.dual 48 [(2,p 0x5d75c939889e68a310b),(1,p 0x5d74c839879a5883109),(2,p 0x5d744839879a4883109),(3,p 0x5d14473986963863107),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t9033_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,0,0,2,3] [6] [] t9033 = true := by
  decide +kernel
def t3416 : CertTree := (.branch false t9033 [(0,t9034),(2,t9035),(3,t9036),(4,t9037),(6,t9038),(7,t9039),(8,t9040)])
theorem t3416_ok : checkTreeNode 12 85 6 [0,1,0,0,0,4,0,0,0,2,3] [] [] t3416 = true := by
  dsimp only [t3416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9033_ok,t9034_ok,t9035_ok,t9036_ok,t9037_ok,t9038_ok,t9039_ok,t9040_ok]
  decide +kernel
def t1038 : CertTree := (.advance 9 11 t3416)
theorem t1038_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,0,0,2,3] [] [] t1038 = true := by
  dsimp only [t1038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3416_ok]
  decide +kernel
end Pure12L85
