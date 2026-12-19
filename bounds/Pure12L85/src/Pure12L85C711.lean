import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207530 : CertTree := (.conflictDup 3 6 8 11)
theorem t207530_ok : checkTreeNode 12 85 15 [4,1,0,12,8,3,10,6,14,7,2] [] [] t207530 = true := by
  decide +kernel
def t207529 : CertTree := (.conflictDup 0 3 5 8)
theorem t207529_ok : checkTreeNode 12 85 15 [4,1,14,12,8,3,10,6,0,7,2] [] [] t207529 = true := by
  decide +kernel
def t207528 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207528_ok : checkTreeNode 12 85 15 [4,1,0,12,8,3,10,6,0,7,2] [14] [] t207528 = true := by
  decide +kernel
def t200536 : CertTree := (.conflictDup 3 5 8 11)
theorem t200536_ok : checkTreeNode 12 85 14 [4,1,0,10,12,3,8,6,13,7,2] [] [] t200536 = true := by
  decide +kernel
def t200535 : CertTree := (.conflictDup 1 3 6 8)
theorem t200535_ok : checkTreeNode 12 85 14 [4,1,13,10,12,3,8,6,0,7,2] [] [] t200535 = true := by
  decide +kernel
def t200534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200534_ok : checkTreeNode 12 85 14 [4,1,0,10,12,3,8,6,0,7,2] [13] [] t200534 = true := by
  decide +kernel
def t200533 : CertTree := (.branch false t207528 [(2,t207529),(8,t207530)])
theorem t200533_ok : checkTreeNode 12 85 14 [4,1,0,12,8,3,10,6,0,7,2] [] [] t200533 = true := by
  dsimp only [t200533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207528_ok,t207529_ok,t207530_ok]
  decide +kernel
def t184313 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t184313_ok : checkTreeNode 12 85 13 [4,1,0,10,0,3,8,6,12,7,2] [] [] t184313 = true := by
  decide +kernel
def t184312 : CertTree := (.branch false t200534 [(2,t200535),(8,t200536)])
theorem t184312_ok : checkTreeNode 12 85 13 [4,1,0,10,12,3,8,6,0,7,2] [] [] t184312 = true := by
  dsimp only [t184312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200534_ok,t200535_ok,t200536_ok]
  decide +kernel
def t184311 : CertTree := (.conflictDup 0 3 5 8)
theorem t184311_ok : checkTreeNode 12 85 13 [4,1,12,10,0,3,8,6,0,7,2] [] [] t184311 = true := by
  decide +kernel
def t184310 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184310_ok : checkTreeNode 12 85 13 [4,1,0,10,0,3,8,6,0,7,2] [12] [] t184310 = true := by
  decide +kernel
def t184309 : CertTree := (.conflictDup 4 7 7 10)
theorem t184309_ok : checkTreeNode 12 85 13 [4,1,0,0,8,3,12,6,10,7,2] [] [] t184309 = true := by
  decide +kernel
def t184308 : CertTree := (.conflictDup 3 6 7 10)
theorem t184308_ok : checkTreeNode 12 85 13 [4,1,0,12,8,3,0,6,10,7,2] [] [] t184308 = true := by
  decide +kernel
def t184307 : CertTree := (.conflictDup 0 3 8 10)
theorem t184307_ok : checkTreeNode 12 85 13 [4,1,12,0,8,3,0,6,10,7,2] [] [] t184307 = true := by
  decide +kernel
def t184306 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184306_ok : checkTreeNode 12 85 13 [4,1,0,0,8,3,0,6,10,7,2] [12] [] t184306 = true := by
  decide +kernel
def t184305 : CertTree := (.conflictDup 4 7 8 11)
theorem t184305_ok : checkTreeNode 12 85 13 [4,1,0,0,8,3,10,6,12,7,2] [] [] t184305 = true := by
  decide +kernel
def t184304 : CertTree := (.advance 5 7 t200533)
theorem t184304_ok : checkTreeNode 12 85 13 [4,1,0,12,8,3,10,6,0,7,2] [] [] t184304 = true := by
  dsimp only [t184304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200533_ok]
  decide +kernel
def t184303 : CertTree := (.conflictDup 1 3 5 7)
theorem t184303_ok : checkTreeNode 12 85 13 [4,1,12,0,8,3,10,6,0,7,2] [] [] t184303 = true := by
  decide +kernel
def t184302 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184302_ok : checkTreeNode 12 85 13 [4,1,0,0,8,3,10,6,0,7,2] [12] [] t184302 = true := by
  decide +kernel
def t184301 : CertTree := (.conflictDup 3 6 8 11)
theorem t184301_ok : checkTreeNode 12 85 13 [4,1,0,10,8,3,0,6,12,7,2] [] [] t184301 = true := by
  decide +kernel
def t184300 : CertTree := (.conflictDup 3 5 6 8)
theorem t184300_ok : checkTreeNode 12 85 13 [4,1,0,10,8,3,12,6,0,7,2] [] [] t184300 = true := by
  decide +kernel
def t184299 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t184299_ok : checkTreeNode 12 85 13 [4,1,12,10,8,3,0,6,0,7,2] [] [] t184299 = true := by
  decide +kernel
def t184298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184298_ok : checkTreeNode 12 85 13 [4,1,0,10,8,3,0,6,0,7,2] [12] [] t184298 = true := by
  decide +kernel
def t184297 : CertTree := (.conflictDup 3 6 8 11)
theorem t184297_ok : checkTreeNode 12 85 13 [4,1,0,8,10,3,11,6,12,7,2] [] [] t184297 = true := by
  decide +kernel
def t184296 : CertTree := (.conflictDup 0 3 6 8)
theorem t184296_ok : checkTreeNode 12 85 13 [4,1,12,8,10,3,11,6,0,7,2] [] [] t184296 = true := by
  decide +kernel
def t184295 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184295_ok : checkTreeNode 12 85 13 [4,1,0,8,10,3,11,6,0,7,2] [12] [] t184295 = true := by
  decide +kernel
def t184294 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t184294_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,12,6,8,9,2] [] [] t184294 = true := by
  decide +kernel
def t184293 : CertTree := (.conflictDup 3 5 8 11)
theorem t184293_ok : checkTreeNode 12 85 13 [4,1,0,12,7,3,0,6,8,9,2] [] [] t184293 = true := by
  decide +kernel
def t184292 : CertTree := (.conflictDup 0 3 8 10)
theorem t184292_ok : checkTreeNode 12 85 13 [4,1,12,0,7,3,0,6,8,9,2] [] [] t184292 = true := by
  decide +kernel
def t184291 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184291_ok : checkTreeNode 12 85 13 [4,1,0,0,7,3,0,6,8,9,2] [12] [] t184291 = true := by
  decide +kernel
def t184290 : CertTree := (.conflictDup 5 7 7 9)
theorem t184290_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,12,6,9,8,2] [] [] t184290 = true := by
  decide +kernel
def t184289 : CertTree := (.conflictDup 2 4 8 11)
theorem t184289_ok : checkTreeNode 12 85 13 [4,1,12,7,11,3,0,6,9,8,2] [] [] t184289 = true := by
  decide +kernel
def t184288 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184288_ok : checkTreeNode 12 85 13 [4,1,0,7,11,3,0,6,9,8,2] [12] [] t184288 = true := by
  decide +kernel
def t184287 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t184287_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,6,12,7,8,2] [] [] t184287 = true := by
  decide +kernel
def t184286 : CertTree := (.conflictDup 4 6 8 10)
theorem t184286_ok : checkTreeNode 12 85 13 [4,1,0,11,12,3,6,0,7,8,2] [] [] t184286 = true := by
  decide +kernel
def t184285 : CertTree := (.conflictDup 0 3 8 11)
theorem t184285_ok : checkTreeNode 12 85 13 [4,1,12,11,0,3,6,0,7,8,2] [] [] t184285 = true := by
  decide +kernel
def t184284 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184284_ok : checkTreeNode 12 85 13 [4,1,0,11,0,3,6,0,7,8,2] [12] [] t184284 = true := by
  decide +kernel
def t184283 : CertTree := (.conflictDup 5 8 8 11)
theorem t184283_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,6,12,11,8,2] [] [] t184283 = true := by
  decide +kernel
def t184282 : CertTree := (.conflictDup 4 7 8 11)
theorem t184282_ok : checkTreeNode 12 85 13 [4,1,0,7,12,3,6,0,11,8,2] [] [] t184282 = true := by
  decide +kernel
def t184281 : CertTree := (.conflictDup 2 4 8 10)
theorem t184281_ok : checkTreeNode 12 85 13 [4,1,12,7,0,3,6,0,11,8,2] [] [] t184281 = true := by
  decide +kernel
def t184280 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184280_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,6,0,11,8,2] [12] [] t184280 = true := by
  decide +kernel
def t184279 : CertTree := (.conflictDup 5 8 8 10)
theorem t184279_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,6,11,12,8,2] [] [] t184279 = true := by
  decide +kernel
def t184278 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c718828c2)] [])
theorem t184278_ok : checkTreeNode 12 85 13 [4,1,0,7,12,3,6,11,0,8,2] [] [] t184278 = true := by
  decide +kernel
def t184277 : CertTree := (.conflictDup 0 3 6 8)
theorem t184277_ok : checkTreeNode 12 85 13 [4,1,12,7,0,3,6,11,0,8,2] [] [] t184277 = true := by
  decide +kernel
def t184276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t184276_ok : checkTreeNode 12 85 13 [4,1,0,7,0,3,6,11,0,8,2] [12] [] t184276 = true := by
  decide +kernel
def t154771 : CertTree := (.branch false t184310 [(2,t184311),(4,t184312),(8,t184313)])
theorem t154771_ok : checkTreeNode 12 85 12 [4,1,0,10,0,3,8,6,0,7,2] [] [] t154771 = true := by
  dsimp only [t154771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184310_ok,t184311_ok,t184312_ok,t184313_ok]
  decide +kernel
def t154770 : CertTree := (.branch false t184306 [(2,t184307),(3,t184308),(6,t184309)])
theorem t154770_ok : checkTreeNode 12 85 12 [4,1,0,0,8,3,0,6,10,7,2] [] [] t154770 = true := by
  dsimp only [t154770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184306_ok,t184307_ok,t184308_ok,t184309_ok]
  decide +kernel
def t154769 : CertTree := (.branch false t184302 [(2,t184303),(3,t184304),(8,t184305)])
theorem t154769_ok : checkTreeNode 12 85 12 [4,1,0,0,8,3,10,6,0,7,2] [] [] t154769 = true := by
  dsimp only [t154769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184302_ok,t184303_ok,t184304_ok,t184305_ok]
  decide +kernel
def t154768 : CertTree := (.branch false t184298 [(2,t184299),(6,t184300),(8,t184301)])
theorem t154768_ok : checkTreeNode 12 85 12 [4,1,0,10,8,3,0,6,0,7,2] [] [] t154768 = true := by
  dsimp only [t154768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184298_ok,t184299_ok,t184300_ok,t184301_ok]
  decide +kernel
def t154767 : CertTree := (.conflictDup 6 8 8 10)
theorem t154767_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,11,6,10,7,2] [] [] t154767 = true := by
  decide +kernel
def t154766 : CertTree := (.conflictDup 3 5 8 11)
theorem t154766_ok : checkTreeNode 12 85 12 [4,1,0,8,11,3,0,6,10,7,2] [] [] t154766 = true := by
  decide +kernel
def t154765 : CertTree := (.conflictDup 2 4 8 11)
theorem t154765_ok : checkTreeNode 12 85 12 [4,1,11,8,0,3,0,6,10,7,2] [] [] t154765 = true := by
  decide +kernel
def t154764 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154764_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,0,6,10,7,2] [11] [] t154764 = true := by
  decide +kernel
def t154763 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154763_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,10,6,11,7,2] [] [] t154763 = true := by
  decide +kernel
def t154762 : CertTree := (.conflictDup 3 5 5 8)
theorem t154762_ok : checkTreeNode 12 85 12 [4,1,0,8,11,3,10,6,0,7,2] [] [] t154762 = true := by
  decide +kernel
def t154761 : CertTree := (.conflictDup 0 3 6 8)
theorem t154761_ok : checkTreeNode 12 85 12 [4,1,11,8,0,3,10,6,0,7,2] [] [] t154761 = true := by
  decide +kernel
def t154760 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154760_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,10,6,0,7,2] [11] [] t154760 = true := by
  decide +kernel
def t154759 : CertTree := (.conflictDup 3 5 8 10)
theorem t154759_ok : checkTreeNode 12 85 12 [4,1,0,8,10,3,0,6,11,7,2] [] [] t154759 = true := by
  decide +kernel
def t154758 : CertTree := (.branch false t184295 [(2,t184296),(8,t184297)])
theorem t154758_ok : checkTreeNode 12 85 12 [4,1,0,8,10,3,11,6,0,7,2] [] [] t154758 = true := by
  dsimp only [t154758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184295_ok,t184296_ok,t184297_ok]
  decide +kernel
def t154757 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t154757_ok : checkTreeNode 12 85 12 [4,1,11,8,10,3,0,6,0,7,2] [] [] t154757 = true := by
  decide +kernel
def t154756 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154756_ok : checkTreeNode 12 85 12 [4,1,0,8,10,3,0,6,0,7,2] [11] [] t154756 = true := by
  decide +kernel
def t154755 : CertTree := (.branch false t184291 [(2,t184292),(3,t184293),(6,t184294)])
theorem t154755_ok : checkTreeNode 12 85 12 [4,1,0,0,7,3,0,6,8,9,2] [] [] t154755 = true := by
  dsimp only [t154755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184291_ok,t184292_ok,t184293_ok,t184294_ok]
  decide +kernel
def t154754 : CertTree := (.conflictDup 6 8 8 10)
theorem t154754_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,11,6,9,8,2] [] [] t154754 = true := by
  decide +kernel
def t154753 : CertTree := (.branch false t184288 [(2,t184289),(6,t184290)])
theorem t154753_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,0,6,9,8,2] [] [] t154753 = true := by
  dsimp only [t154753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184288_ok,t184289_ok,t184290_ok]
  decide +kernel
def t154752 : CertTree := (.conflictDup 1 4 8 11)
theorem t154752_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,0,6,9,8,2] [] [] t154752 = true := by
  decide +kernel
def t154751 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154751_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,0,6,9,8,2] [11] [] t154751 = true := by
  decide +kernel
def t154750 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t154750_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,6,11,8,2] [] [] t154750 = true := by
  decide +kernel
def t154749 : CertTree := (.conflictDup 3 5 5 8)
theorem t154749_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,9,6,0,8,2] [] [] t154749 = true := by
  decide +kernel
def t154748 : CertTree := (.conflictDup 2 4 5 8)
theorem t154748_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,9,6,0,8,2] [] [] t154748 = true := by
  decide +kernel
def t154747 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154747_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,9,6,0,8,2] [11] [] t154747 = true := by
  decide +kernel
def t154746 : CertTree := (.conflictDup 3 6 8 10)
theorem t154746_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,0,6,11,8,2] [] [] t154746 = true := by
  decide +kernel
def t154745 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t154745_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,11,6,0,8,2] [] [] t154745 = true := by
  decide +kernel
def t154744 : CertTree := (.conflictDup 1 3 4 6)
theorem t154744_ok : checkTreeNode 12 85 12 [4,1,11,7,9,3,0,6,0,8,2] [] [] t154744 = true := by
  decide +kernel
def t154743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154743_ok : checkTreeNode 12 85 12 [4,1,0,7,9,3,0,6,0,8,2] [11] [] t154743 = true := by
  decide +kernel
def t154742 : CertTree := (.conflictDup 6 8 8 11)
theorem t154742_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,6,11,7,8,2] [] [] t154742 = true := by
  decide +kernel
def t154741 : CertTree := (.dual 5 [(1,p 0x13210710830b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t154741_ok : checkTreeNode 12 85 12 [4,1,0,0,11,3,6,0,7,8,2] [] [] t154741 = true := by
  decide +kernel
def t154740 : CertTree := (.branch false t184284 [(2,t184285),(4,t184286),(7,t184287)])
theorem t154740_ok : checkTreeNode 12 85 12 [4,1,0,11,0,3,6,0,7,8,2] [] [] t154740 = true := by
  dsimp only [t154740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184284_ok,t184285_ok,t184286_ok,t184287_ok]
  decide +kernel
def t154739 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t154739_ok : checkTreeNode 12 85 12 [4,1,11,0,0,3,6,0,7,8,2] [] [] t154739 = true := by
  decide +kernel
def t154738 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t154738_ok : checkTreeNode 12 85 12 [4,1,0,0,0,3,6,0,7,8,2] [11] [] t154738 = true := by
  decide +kernel
def t154737 : CertTree := (.conflictDup 6 8 8 10)
theorem t154737_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,6,11,7,10,2] [] [] t154737 = true := by
  decide +kernel
def t154736 : CertTree := (.conflictDup 3 5 8 11)
theorem t154736_ok : checkTreeNode 12 85 12 [4,1,0,8,11,3,6,0,7,10,2] [] [] t154736 = true := by
  decide +kernel
def t154735 : CertTree := (.conflictDup 1 3 9 11)
theorem t154735_ok : checkTreeNode 12 85 12 [4,1,11,8,0,3,6,0,7,10,2] [] [] t154735 = true := by
  decide +kernel
def t154734 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154734_ok : checkTreeNode 12 85 12 [4,1,0,8,0,3,6,0,7,10,2] [11] [] t154734 = true := by
  decide +kernel
def t154733 : CertTree := (.branch false t184280 [(2,t184281),(4,t184282),(7,t184283)])
theorem t154733_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,6,0,11,8,2] [] [] t154733 = true := by
  dsimp only [t154733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184280_ok,t184281_ok,t184282_ok,t184283_ok]
  decide +kernel
def t154732 : CertTree := (.branch false t184276 [(2,t184277),(4,t184278),(8,t184279)])
theorem t154732_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,6,11,0,8,2] [] [] t154732 = true := by
  dsimp only [t154732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184276_ok,t184277_ok,t184278_ok,t184279_ok]
  decide +kernel
def t154731 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t154731_ok : checkTreeNode 12 85 12 [4,1,0,7,11,3,6,0,0,8,2] [] [] t154731 = true := by
  decide +kernel
def t154730 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c3c62902946),(3333,p 0x264210)] [])
theorem t154730_ok : checkTreeNode 12 85 12 [4,1,11,7,0,3,6,0,0,8,2] [] [] t154730 = true := by
  decide +kernel
def t154729 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154729_ok : checkTreeNode 12 85 12 [4,1,0,7,0,3,6,0,0,8,2] [11] [] t154729 = true := by
  decide +kernel
def t114787 : CertTree := (.conflictDup 5 8 8 10)
theorem t114787_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,8,6,10,7,2] [] [] t114787 = true := by
  decide +kernel
def t114786 : CertTree := (.dual 10002 [(556,p 0x5cb4a05a4e2d2612929134618830c2),(277,p 0x2e5a50252712930d24418820c2),(556,p 0x1294891c318818c2)] [])
theorem t114786_ok : checkTreeNode 12 85 11 [4,1,0,0,10,3,8,6,0,7,2] [] [] t114786 = true := by
  decide +kernel
def t114785 : CertTree := (.advance 5 7 t154771)
theorem t114785_ok : checkTreeNode 12 85 11 [4,1,0,10,0,3,8,6,0,7,2] [] [] t114785 = true := by
  dsimp only [t114785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154771_ok]
  decide +kernel
def t114784 : CertTree := (.conflictDup 1 3 5 7)
theorem t114784_ok : checkTreeNode 12 85 11 [4,1,10,0,0,3,8,6,0,7,2] [] [] t114784 = true := by
  decide +kernel
def t114783 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114783_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,8,6,0,7,2] [10] [] t114783 = true := by
  decide +kernel
def t114782 : CertTree := (.advance 4 6 t154770)
theorem t114782_ok : checkTreeNode 12 85 11 [4,1,0,0,8,3,0,6,10,7,2] [] [] t114782 = true := by
  dsimp only [t114782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154770_ok]
  decide +kernel
def t114781 : CertTree := (.advance 4 6 t154769)
theorem t114781_ok : checkTreeNode 12 85 11 [4,1,0,0,8,3,10,6,0,7,2] [] [] t114781 = true := by
  dsimp only [t114781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154769_ok]
  decide +kernel
def t114780 : CertTree := (.advance 4 6 t154768)
theorem t114780_ok : checkTreeNode 12 85 11 [4,1,0,10,8,3,0,6,0,7,2] [] [] t114780 = true := by
  dsimp only [t114780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154768_ok]
  decide +kernel
def t114779 : CertTree := (.conflictDup 1 3 4 6)
theorem t114779_ok : checkTreeNode 12 85 11 [4,1,10,0,8,3,0,6,0,7,2] [] [] t114779 = true := by
  decide +kernel
def t114778 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114778_ok : checkTreeNode 12 85 11 [4,1,0,0,8,3,0,6,0,7,2] [10] [] t114778 = true := by
  decide +kernel
def t114777 : CertTree := (.branch false t154764 [(2,t154765),(4,t154766),(6,t154767)])
theorem t114777_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,0,6,10,7,2] [] [] t114777 = true := by
  dsimp only [t114777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154764_ok,t154765_ok,t154766_ok,t154767_ok]
  decide +kernel
def t114776 : CertTree := (.branch false t154760 [(2,t154761),(4,t154762),(8,t154763)])
theorem t114776_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,10,6,0,7,2] [] [] t114776 = true := by
  dsimp only [t114776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154760_ok,t154761_ok,t154762_ok,t154763_ok]
  decide +kernel
def t114775 : CertTree := (.branch false t154756 [(2,t154757),(6,t154758),(8,t154759)])
theorem t114775_ok : checkTreeNode 12 85 11 [4,1,0,8,10,3,0,6,0,7,2] [] [] t114775 = true := by
  dsimp only [t114775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154756_ok,t154757_ok,t154758_ok,t154759_ok]
  decide +kernel
def t114774 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t114774_ok : checkTreeNode 12 85 11 [4,1,10,8,0,3,0,6,0,7,2] [] [] t114774 = true := by
  decide +kernel
def t114773 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114773_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,0,6,0,7,2] [10] [] t114773 = true := by
  decide +kernel
def t114772 : CertTree := (.conflictDup 3 5 8 10)
theorem t114772_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,0,6,7,10,2] [] [] t114772 = true := by
  decide +kernel
def t114771 : CertTree := (.conflictDup 5 7 7 9)
theorem t114771_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,10,6,7,0,2] [] [] t114771 = true := by
  decide +kernel
def t114770 : CertTree := (.conflictDup 1 3 4 6)
theorem t114770_ok : checkTreeNode 12 85 11 [4,1,10,9,8,3,0,6,7,0,2] [] [] t114770 = true := by
  decide +kernel
def t114769 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114769_ok : checkTreeNode 12 85 11 [4,1,0,9,8,3,0,6,7,0,2] [10] [] t114769 = true := by
  decide +kernel
def t114768 : CertTree := (.conflictDup 4 6 9 11)
theorem t114768_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,0,6,7,10,2] [] [] t114768 = true := by
  decide +kernel
def t114767 : CertTree := (.conflictDup 5 7 7 9)
theorem t114767_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,10,6,7,0,2] [] [] t114767 = true := by
  decide +kernel
def t114766 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t114766_ok : checkTreeNode 12 85 11 [4,1,10,8,9,3,0,6,7,0,2] [] [] t114766 = true := by
  decide +kernel
def t114765 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114765_ok : checkTreeNode 12 85 11 [4,1,0,8,9,3,0,6,7,0,2] [10] [] t114765 = true := by
  decide +kernel
def t114764 : CertTree := (.advance 9 11 t154755)
theorem t114764_ok : checkTreeNode 12 85 11 [4,1,0,0,7,3,0,6,8,9,2] [] [] t114764 = true := by
  dsimp only [t114764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154755_ok]
  decide +kernel
def t114763 : CertTree := (.branch false t154751 [(2,t154752),(4,t154753),(6,t154754)])
theorem t114763_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,6,9,8,2] [] [] t114763 = true := by
  dsimp only [t114763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154751_ok,t154752_ok,t154753_ok,t154754_ok]
  decide +kernel
def t114762 : CertTree := (.branch false t154747 [(2,t154748),(4,t154749),(8,t154750)])
theorem t114762_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,9,6,0,8,2] [] [] t114762 = true := by
  dsimp only [t114762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154747_ok,t154748_ok,t154749_ok,t154750_ok]
  decide +kernel
def t114761 : CertTree := (.branch false t154743 [(2,t154744),(6,t154745),(8,t154746)])
theorem t114761_ok : checkTreeNode 12 85 11 [4,1,0,7,9,3,0,6,0,8,2] [] [] t114761 = true := by
  dsimp only [t114761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154743_ok,t154744_ok,t154745_ok,t154746_ok]
  decide +kernel
def t114760 : CertTree := (.conflictDup 5 8 8 11)
theorem t114760_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,10,6,8,9,2] [] [] t114760 = true := by
  decide +kernel
def t114759 : CertTree := (.conflictDup 3 5 8 10)
theorem t114759_ok : checkTreeNode 12 85 11 [4,1,0,7,10,3,0,6,8,9,2] [] [] t114759 = true := by
  decide +kernel
def t114758 : CertTree := (.conflictDup 1 3 9 11)
theorem t114758_ok : checkTreeNode 12 85 11 [4,1,10,7,0,3,0,6,8,9,2] [] [] t114758 = true := by
  decide +kernel
def t114757 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114757_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,0,6,8,9,2] [10] [] t114757 = true := by
  decide +kernel
def t114756 : CertTree := (.branch false t154738 [(2,t154739),(3,t154740),(4,t154741),(7,t154742)])
theorem t114756_ok : checkTreeNode 12 85 11 [4,1,0,0,0,3,6,0,7,8,2] [] [] t114756 = true := by
  dsimp only [t114756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154738_ok,t154739_ok,t154740_ok,t154741_ok,t154742_ok]
  decide +kernel
def t114755 : CertTree := (.branch false t154734 [(2,t154735),(4,t154736),(7,t154737)])
theorem t114755_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,6,0,7,10,2] [] [] t114755 = true := by
  dsimp only [t114755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154734_ok,t154735_ok,t154736_ok,t154737_ok]
  decide +kernel
def t114754 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t114754_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,6,10,7,0,2] [] [] t114754 = true := by
  decide +kernel
def t114753 : CertTree := (.dual 10006 [(541,p 0xb96a4972d071683094144a083c718838c2),(270,p 0x2e5a924c941c420c2c418820c2)] [])
theorem t114753_ok : checkTreeNode 12 85 11 [4,1,0,8,10,3,6,0,7,0,2] [] [] t114753 = true := by
  decide +kernel
def t114752 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t114752_ok : checkTreeNode 12 85 11 [4,1,10,8,0,3,6,0,7,0,2] [] [] t114752 = true := by
  decide +kernel
def t114751 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t114751_ok : checkTreeNode 12 85 11 [4,1,0,8,0,3,6,0,7,0,2] [10] [] t114751 = true := by
  decide +kernel
def t114750 : CertTree := (.branch false t154729 [(2,t154730),(4,t154731),(7,t154732),(8,t154733)])
theorem t114750_ok : checkTreeNode 12 85 11 [4,1,0,7,0,3,6,0,0,8,2] [] [] t114750 = true := by
  dsimp only [t114750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154729_ok,t154730_ok,t154731_ok,t154732_ok,t154733_ok]
  decide +kernel
def t75601 : CertTree := (.branch false t114783 [(2,t114784),(3,t114785),(4,t114786),(8,t114787)])
theorem t75601_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,8,6,0,7,2] [] [] t75601 = true := by
  dsimp only [t75601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114783_ok,t114784_ok,t114785_ok,t114786_ok,t114787_ok]
  decide +kernel
def t75600 : CertTree := (.branch false t114778 [(2,t114779),(3,t114780),(6,t114781),(8,t114782)])
theorem t75600_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,0,6,0,7,2] [] [] t75600 = true := by
  dsimp only [t75600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114778_ok,t114779_ok,t114780_ok,t114781_ok,t114782_ok]
  decide +kernel
def t75599 : CertTree := (.branch false t114773 [(2,t114774),(4,t114775),(6,t114776),(8,t114777)])
theorem t75599_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,6,0,7,2] [] [] t75599 = true := by
  dsimp only [t75599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114773_ok,t114774_ok,t114775_ok,t114776_ok,t114777_ok]
  decide +kernel
def t75598 : CertTree := (.conflictDup 4 6 9 11)
theorem t75598_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,0,6,7,9,2] [] [] t75598 = true := by
  decide +kernel
def t75597 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75597_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,9,6,7,0,2] [] [] t75597 = true := by
  decide +kernel
def t75596 : CertTree := (.branch false t114769 [(2,t114770),(6,t114771),(9,t114772)])
theorem t75596_ok : checkTreeNode 12 85 10 [4,1,0,9,8,3,0,6,7,0,2] [] [] t75596 = true := by
  dsimp only [t75596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114769_ok,t114770_ok,t114771_ok,t114772_ok]
  decide +kernel
def t75595 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t75595_ok : checkTreeNode 12 85 10 [4,1,9,0,8,3,0,6,7,0,2] [] [] t75595 = true := by
  decide +kernel
def t75594 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75594_ok : checkTreeNode 12 85 10 [4,1,0,0,8,3,0,6,7,0,2] [9] [] t75594 = true := by
  decide +kernel
def t75593 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75593_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,6,7,9,2] [] [] t75593 = true := by
  decide +kernel
def t75592 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75592_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,9,6,7,0,2] [] [] t75592 = true := by
  decide +kernel
def t75591 : CertTree := (.branch false t114765 [(2,t114766),(6,t114767),(9,t114768)])
theorem t75591_ok : checkTreeNode 12 85 10 [4,1,0,8,9,3,0,6,7,0,2] [] [] t75591 = true := by
  dsimp only [t75591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114765_ok,t114766_ok,t114767_ok,t114768_ok]
  decide +kernel
def t75590 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t75590_ok : checkTreeNode 12 85 10 [4,1,9,8,0,3,0,6,7,0,2] [] [] t75590 = true := by
  decide +kernel
def t75589 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75589_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,0,6,7,0,2] [9] [] t75589 = true := by
  decide +kernel
def t75588 : CertTree := (.advance 4 6 t114764)
theorem t75588_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,6,8,9,2] [] [] t75588 = true := by
  dsimp only [t75588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114764_ok]
  decide +kernel
def t75587 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75587_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,9,6,8,0,2] [] [] t75587 = true := by
  decide +kernel
def t75586 : CertTree := (.dual 23 [(1,p 0xb96a48b520b94730939441c834618830c2),(1,p 0xb96a48b520992730839439c834618828c2)] [])
theorem t75586_ok : checkTreeNode 12 85 10 [4,1,0,9,7,3,0,6,8,0,2] [] [] t75586 = true := by
  decide +kernel
def t75585 : CertTree := (.conflictDup 0 3 7 9)
theorem t75585_ok : checkTreeNode 12 85 10 [4,1,9,0,7,3,0,6,8,0,2] [] [] t75585 = true := by
  decide +kernel
def t75584 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75584_ok : checkTreeNode 12 85 10 [4,1,0,0,7,3,0,6,8,0,2] [9] [] t75584 = true := by
  decide +kernel
def t75583 : CertTree := (.advance 9 11 t114763)
theorem t75583_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,6,9,8,2] [] [] t75583 = true := by
  dsimp only [t75583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114763_ok]
  decide +kernel
def t75582 : CertTree := (.advance 9 11 t114762)
theorem t75582_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,9,6,0,8,2] [] [] t75582 = true := by
  dsimp only [t75582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114762_ok]
  decide +kernel
def t75581 : CertTree := (.advance 9 11 t114761)
theorem t75581_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,0,6,0,8,2] [] [] t75581 = true := by
  dsimp only [t75581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114761_ok]
  decide +kernel
def t75580 : CertTree := (.conflictDup 1 3 9 11)
theorem t75580_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,0,6,0,8,2] [] [] t75580 = true := by
  decide +kernel
def t75579 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t75579_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,6,0,8,2] [9] [] t75579 = true := by
  decide +kernel
def t75578 : CertTree := (.branch false t114757 [(2,t114758),(4,t114759),(6,t114760)])
theorem t75578_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,6,8,9,2] [] [] t75578 = true := by
  dsimp only [t75578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114757_ok,t114758_ok,t114759_ok,t114760_ok]
  decide +kernel
def t75577 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75577_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,9,6,8,0,2] [] [] t75577 = true := by
  decide +kernel
def t75576 : CertTree := (.dual 23 [(1,p 0xb96a48b520b94730939441c834618830c2),(1,p 0xb96a48b520992730839439c834618828c2)] [])
theorem t75576_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,0,6,8,0,2] [] [] t75576 = true := by
  decide +kernel
def t75575 : CertTree := (.conflictDup 0 3 7 9)
theorem t75575_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,0,6,8,0,2] [] [] t75575 = true := by
  decide +kernel
def t75574 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75574_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,0,6,8,0,2] [9] [] t75574 = true := by
  decide +kernel
def t75573 : CertTree := (.conflictDup 5 7 9 11)
theorem t75573_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,6,0,9,2] [] [] t75573 = true := by
  decide +kernel
def t75572 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75572_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,6,9,0,2] [] [] t75572 = true := by
  decide +kernel
def t75571 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t75571_ok : checkTreeNode 12 85 10 [4,1,0,7,9,3,8,6,0,0,2] [] [] t75571 = true := by
  decide +kernel
def t75570 : CertTree := (.conflictDup 0 3 6 8)
theorem t75570_ok : checkTreeNode 12 85 10 [4,1,9,7,0,3,8,6,0,0,2] [] [] t75570 = true := by
  decide +kernel
def t75569 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75569_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,8,6,0,0,2] [9] [] t75569 = true := by
  decide +kernel
def t75568 : CertTree := (.dual 11 [(1,p 0xb92941120e61a58841842082102),(1,p 0x5c94a0890730d24420c2104),(3,p 0x4a521ce71a2108)] [])
theorem t75568_ok : checkTreeNode 12 85 10 [4,1,7,0,0,3,0,6,0,9,2] [] [] t75568 = true := by
  decide +kernel
def t75567 : CertTree := (.dual 8 [(1,p 0x172d4916a41320e61e68a41842082102),(1,p 0x16a50f1ce61a2108)] [])
theorem t75567_ok : checkTreeNode 12 85 10 [4,1,7,0,0,3,0,6,9,0,2] [] [] t75567 = true := by
  decide +kernel
def t75566 : CertTree := (.conflictDup 0 3 5 7)
theorem t75566_ok : checkTreeNode 12 85 10 [4,1,7,0,0,3,9,6,0,0,2] [] [] t75566 = true := by
  decide +kernel
def t75565 : CertTree := (.conflictDup 0 3 4 6)
theorem t75565_ok : checkTreeNode 12 85 10 [4,1,7,0,9,3,0,6,0,0,2] [] [] t75565 = true := by
  decide +kernel
def t75564 : CertTree := (.dual 10003 [(426,p 0x175cb4a0990730f18a40c51862882942),(106,p 0x2eb92941120e61a3148),(1596,p 0x2eb92941120e61a2948),(106,p 0x2e992941120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t75564_ok : checkTreeNode 12 85 10 [4,1,7,9,0,3,0,6,0,0,2] [] [] t75564 = true := by
  decide +kernel
def t75563 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t75563_ok : checkTreeNode 12 85 10 [4,1,7,0,0,3,0,6,0,0,2] [9] [] t75563 = true := by
  decide +kernel
def t75562 : CertTree := (.advance 9 11 t114756)
theorem t75562_ok : checkTreeNode 12 85 10 [4,1,0,0,0,3,6,0,7,8,2] [] [] t75562 = true := by
  dsimp only [t75562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114756_ok]
  decide +kernel
def t75561 : CertTree := (.branch false t114751 [(2,t114752),(4,t114753),(7,t114754),(9,t114755)])
theorem t75561_ok : checkTreeNode 12 85 10 [4,1,0,8,0,3,6,0,7,0,2] [] [] t75561 = true := by
  dsimp only [t75561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114751_ok,t114752_ok,t114753_ok,t114754_ok,t114755_ok]
  decide +kernel
def t75560 : CertTree := (.advance 9 11 t114750)
theorem t75560_ok : checkTreeNode 12 85 10 [4,1,0,7,0,3,6,0,0,8,2] [] [] t75560 = true := by
  dsimp only [t75560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114750_ok]
  decide +kernel
def t40716 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t40716_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,6,8,7,2] [] [] t40716 = true := by
  decide +kernel
def t40715 : CertTree := (.advance 9 11 t75601)
theorem t40715_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,8,6,0,7,2] [] [] t40715 = true := by
  dsimp only [t40715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75601_ok]
  decide +kernel
def t40714 : CertTree := (.advance 9 11 t75600)
theorem t40714_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,0,6,0,7,2] [] [] t40714 = true := by
  dsimp only [t40714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75600_ok]
  decide +kernel
def t40713 : CertTree := (.advance 9 11 t75599)
theorem t40713_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,0,6,0,7,2] [] [] t40713 = true := by
  dsimp only [t40713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75599_ok]
  decide +kernel
def t40712 : CertTree := (.conflictDup 1 3 9 11)
theorem t40712_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,0,6,0,7,2] [] [] t40712 = true := by
  decide +kernel
def t40711 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40711_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,6,0,7,2] [8] [] t40711 = true := by
  decide +kernel
def t40710 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t40710_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,6,7,8,2] [] [] t40710 = true := by
  decide +kernel
def t40709 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40709_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,8,6,7,0,2] [] [] t40709 = true := by
  decide +kernel
def t40708 : CertTree := (.branch false t75594 [(2,t75595),(3,t75596),(6,t75597),(9,t75598)])
theorem t40708_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,0,6,7,0,2] [] [] t40708 = true := by
  dsimp only [t40708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75594_ok,t75595_ok,t75596_ok,t75597_ok,t75598_ok]
  decide +kernel
def t40707 : CertTree := (.branch false t75589 [(2,t75590),(4,t75591),(6,t75592),(9,t75593)])
theorem t40707_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,0,6,7,0,2] [] [] t40707 = true := by
  dsimp only [t40707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75589_ok,t75590_ok,t75591_ok,t75592_ok,t75593_ok]
  decide +kernel
def t40706 : CertTree := (.conflictDup 0 3 7 9)
theorem t40706_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,0,6,7,0,2] [] [] t40706 = true := by
  decide +kernel
def t40705 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40705_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,0,6,7,0,2] [8] [] t40705 = true := by
  decide +kernel
def t40704 : CertTree := (.conflictDup 4 6 9 11)
theorem t40704_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,6,0,8,2] [] [] t40704 = true := by
  decide +kernel
def t40703 : CertTree := (.branch false t75584 [(2,t75585),(3,t75586),(6,t75587),(9,t75588)])
theorem t40703_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,6,8,0,2] [] [] t40703 = true := by
  dsimp only [t40703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75584_ok,t75585_ok,t75586_ok,t75587_ok,t75588_ok]
  decide +kernel
def t40702 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40702_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,8,6,0,0,2] [] [] t40702 = true := by
  decide +kernel
def t40701 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40701_ok : checkTreeNode 12 85 9 [4,1,0,8,7,3,0,6,0,0,2] [] [] t40701 = true := by
  decide +kernel
def t40700 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40700_ok : checkTreeNode 12 85 9 [4,1,8,0,7,3,0,6,0,0,2] [] [] t40700 = true := by
  decide +kernel
def t40699 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40699_ok : checkTreeNode 12 85 9 [4,1,0,0,7,3,0,6,0,0,2] [8] [] t40699 = true := by
  decide +kernel
def t40698 : CertTree := (.branch false t75579 [(2,t75580),(4,t75581),(6,t75582),(8,t75583)])
theorem t40698_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,6,0,8,2] [] [] t40698 = true := by
  dsimp only [t40698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75579_ok,t75580_ok,t75581_ok,t75582_ok,t75583_ok]
  decide +kernel
def t40697 : CertTree := (.branch false t75574 [(2,t75575),(4,t75576),(6,t75577),(9,t75578)])
theorem t40697_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,6,8,0,2] [] [] t40697 = true := by
  dsimp only [t40697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75574_ok,t75575_ok,t75576_ok,t75577_ok,t75578_ok]
  decide +kernel
def t40696 : CertTree := (.branch false t75569 [(2,t75570),(4,t75571),(8,t75572),(9,t75573)])
theorem t40696_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,8,6,0,0,2] [] [] t40696 = true := by
  dsimp only [t40696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75569_ok,t75570_ok,t75571_ok,t75572_ok,t75573_ok]
  decide +kernel
def t40695 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t40695_ok : checkTreeNode 12 85 9 [4,1,0,7,8,3,0,6,0,0,2] [] [] t40695 = true := by
  decide +kernel
def t40694 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40694_ok : checkTreeNode 12 85 9 [4,1,8,7,0,3,0,6,0,0,2] [] [] t40694 = true := by
  decide +kernel
def t40693 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40693_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,0,6,0,0,2] [8] [] t40693 = true := by
  decide +kernel
def t40692 : CertTree := (.branch false t75563 [(3,t75564),(4,t75565),(6,t75566),(8,t75567),(9,t75568)])
theorem t40692_ok : checkTreeNode 12 85 9 [4,1,7,0,0,3,0,6,0,0,2] [] [] t40692 = true := by
  dsimp only [t40692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75563_ok,t75564_ok,t75565_ok,t75566_ok,t75567_ok,t75568_ok]
  decide +kernel
def t40691 : CertTree := (.advance 5 7 t75562)
theorem t40691_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,6,0,7,8,2] [] [] t40691 = true := by
  dsimp only [t40691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75562_ok]
  decide +kernel
def t40690 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40690_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,6,8,7,0,2] [] [] t40690 = true := by
  decide +kernel
def t40689 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40689_ok : checkTreeNode 12 85 9 [4,1,0,0,8,3,6,0,7,0,2] [] [] t40689 = true := by
  decide +kernel
def t40688 : CertTree := (.advance 5 7 t75561)
theorem t40688_ok : checkTreeNode 12 85 9 [4,1,0,8,0,3,6,0,7,0,2] [] [] t40688 = true := by
  dsimp only [t40688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75561_ok]
  decide +kernel
def t40687 : CertTree := (.conflictDup 1 3 5 7)
theorem t40687_ok : checkTreeNode 12 85 9 [4,1,8,0,0,3,6,0,7,0,2] [] [] t40687 = true := by
  decide +kernel
def t40686 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40686_ok : checkTreeNode 12 85 9 [4,1,0,0,0,3,6,0,7,0,2] [8] [] t40686 = true := by
  decide +kernel
def t40685 : CertTree := (.advance 5 7 t75560)
theorem t40685_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,6,0,0,8,2] [] [] t40685 = true := by
  dsimp only [t40685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75560_ok]
  decide +kernel
def t40684 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t40684_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,6,0,8,0,2] [] [] t40684 = true := by
  decide +kernel
def t40683 : CertTree := (.dual 9997 [(208,p 0x175cb4a05a4e2d2622414834618830c2),(417,p 0x175cb4a04a4e252622394824418820c2),(833,p 0xbae4a5025271e314824418820c2)] [])
theorem t40683_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,6,8,0,0,2] [] [] t40683 = true := by
  decide +kernel
def t40682 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t40682_ok : checkTreeNode 12 85 9 [4,1,0,7,8,3,6,0,0,0,2] [] [] t40682 = true := by
  decide +kernel
def t40681 : CertTree := (.conflictDup 1 3 5 7)
theorem t40681_ok : checkTreeNode 12 85 9 [4,1,8,7,0,3,6,0,0,0,2] [] [] t40681 = true := by
  decide +kernel
def t40680 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40680_ok : checkTreeNode 12 85 9 [4,1,0,7,0,3,6,0,0,0,2] [8] [] t40680 = true := by
  decide +kernel
def t20005 : CertTree := (.branch false t40711 [(2,t40712),(3,t40713),(4,t40714),(6,t40715),(8,t40716)])
theorem t20005_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,6,0,7,2] [] [] t20005 = true := by
  dsimp only [t20005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40711_ok,t40712_ok,t40713_ok,t40714_ok,t40715_ok,t40716_ok]
  decide +kernel
def t20004 : CertTree := (.branch false t40705 [(2,t40706),(3,t40707),(4,t40708),(6,t40709),(9,t40710)])
theorem t20004_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,6,7,0,2] [] [] t20004 = true := by
  dsimp only [t20004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40705_ok,t40706_ok,t40707_ok,t40708_ok,t40709_ok,t40710_ok]
  decide +kernel
def t20003 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c4a4c44f24418820c2),(1111,p 0x2e4a523491c318818c2),(556,p 0xb5282108)] [])
theorem t20003_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,7,6,0,0,2] [] [] t20003 = true := by
  decide +kernel
def t20002 : CertTree := (.branch false t40699 [(2,t40700),(3,t40701),(6,t40702),(8,t40703),(9,t40704)])
theorem t20002_ok : checkTreeNode 12 85 8 [4,1,0,0,7,3,0,6,0,0,2] [] [] t20002 = true := by
  dsimp only [t20002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40699_ok,t40700_ok,t40701_ok,t40702_ok,t40703_ok,t40704_ok]
  decide +kernel
def t20001 : CertTree := (.branch false t40693 [(2,t40694),(4,t40695),(6,t40696),(8,t40697),(9,t40698)])
theorem t20001_ok : checkTreeNode 12 85 8 [4,1,0,7,0,3,0,6,0,0,2] [] [] t20001 = true := by
  dsimp only [t20001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40693_ok,t40694_ok,t40695_ok,t40696_ok,t40697_ok,t40698_ok]
  decide +kernel
def t20000 : CertTree := (.advance 1 3 t40692)
theorem t20000_ok : checkTreeNode 12 85 8 [4,1,7,0,0,3,0,6,0,0,2] [] [] t20000 = true := by
  dsimp only [t20000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40692_ok]
  decide +kernel
def t19999 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19999_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,0,6,0,0,2] [7] [] t19999 = true := by
  decide +kernel
def t19998 : CertTree := (.conflictDup 5 7 9 11)
theorem t19998_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,6,0,0,7,2] [] [] t19998 = true := by
  decide +kernel
def t19997 : CertTree := (.branch false t40686 [(2,t40687),(3,t40688),(4,t40689),(7,t40690),(9,t40691)])
theorem t19997_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,6,0,7,0,2] [] [] t19997 = true := by
  dsimp only [t19997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40686_ok,t40687_ok,t40688_ok,t40689_ok,t40690_ok,t40691_ok]
  decide +kernel
def t19996 : CertTree := (.dual 10000 [(1111,p 0x2eb96940949c4a4c44f24418820c2),(1111,p 0x2e4a523491c318818c2),(556,p 0xb5282108)] [])
theorem t19996_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,6,7,0,0,2] [] [] t19996 = true := by
  decide +kernel
def t19995 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t19995_ok : checkTreeNode 12 85 8 [4,1,0,0,7,3,6,0,0,0,2] [] [] t19995 = true := by
  decide +kernel
def t19994 : CertTree := (.branch false t40680 [(2,t40681),(4,t40682),(7,t40683),(8,t40684),(9,t40685)])
theorem t19994_ok : checkTreeNode 12 85 8 [4,1,0,7,0,3,6,0,0,0,2] [] [] t19994 = true := by
  dsimp only [t19994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40680_ok,t40681_ok,t40682_ok,t40683_ok,t40684_ok,t40685_ok]
  decide +kernel
def t19993 : CertTree := (.dual 10001 [(1667,p 0x2eba6420e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t19993_ok : checkTreeNode 12 85 8 [4,1,7,0,0,3,6,0,0,0,2] [] [] t19993 = true := by
  decide +kernel
def t19992 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19992_ok : checkTreeNode 12 85 8 [4,1,0,0,0,3,6,0,0,0,2] [7] [] t19992 = true := by
  decide +kernel
def t9132 : CertTree := (.branch false t19999 [(2,t20000),(3,t20001),(4,t20002),(6,t20003),(8,t20004),(9,t20005)])
theorem t9132_ok : checkTreeNode 12 85 7 [4,1,0,0,0,3,0,6,0,0,2] [] [] t9132 = true := by
  dsimp only [t9132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19999_ok,t20000_ok,t20001_ok,t20002_ok,t20003_ok,t20004_ok,t20005_ok]
  decide +kernel
def t9131 : CertTree := (.branch false t19992 [(2,t19993),(3,t19994),(4,t19995),(7,t19996),(8,t19997),(9,t19998)])
theorem t9131_ok : checkTreeNode 12 85 7 [4,1,0,0,0,3,6,0,0,0,2] [] [] t9131 = true := by
  dsimp only [t9131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19992_ok,t19993_ok,t19994_ok,t19995_ok,t19996_ok,t19997_ok,t19998_ok]
  decide +kernel
end Pure12L85
