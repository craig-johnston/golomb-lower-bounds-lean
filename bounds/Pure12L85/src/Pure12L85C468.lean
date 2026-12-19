import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187031 : CertTree := (.conflictDup 1 4 8 11)
theorem t187031_ok : checkTreeNode 12 85 14 [1,2,13,8,9,5,10,6,12,7,4] [] [] t187031 = true := by
  decide +kernel
def t187030 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187030_ok : checkTreeNode 12 85 14 [1,2,0,8,9,5,10,6,12,7,4] [13] [] t187030 = true := by
  decide +kernel
def t158945 : CertTree := (.conflictDup 3 5 6 8)
theorem t158945_ok : checkTreeNode 12 85 13 [1,2,0,10,8,5,12,6,9,7,4] [] [] t158945 = true := by
  decide +kernel
def t158944 : CertTree := (.conflictDup 2 4 7 10)
theorem t158944_ok : checkTreeNode 12 85 13 [1,2,12,10,8,5,0,6,9,7,4] [] [] t158944 = true := by
  decide +kernel
def t158943 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158943_ok : checkTreeNode 12 85 13 [1,2,0,10,8,5,0,6,9,7,4] [12] [] t158943 = true := by
  decide +kernel
def t158942 : CertTree := (.conflictDup 3 6 8 11)
theorem t158942_ok : checkTreeNode 12 85 13 [1,2,0,10,8,5,9,6,12,7,4] [] [] t158942 = true := by
  decide +kernel
def t158941 : CertTree := (.conflictDup 0 3 6 8)
theorem t158941_ok : checkTreeNode 12 85 13 [1,2,12,10,8,5,9,6,0,7,4] [] [] t158941 = true := by
  decide +kernel
def t158940 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158940_ok : checkTreeNode 12 85 13 [1,2,0,10,8,5,9,6,0,7,4] [12] [] t158940 = true := by
  decide +kernel
def t158939 : CertTree := (.conflictDup 4 7 8 11)
theorem t158939_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,10,6,12,7,4] [] [] t158939 = true := by
  decide +kernel
def t158938 : CertTree := (.conflictDup 2 4 5 8)
theorem t158938_ok : checkTreeNode 12 85 13 [1,2,12,9,8,5,10,6,0,7,4] [] [] t158938 = true := by
  decide +kernel
def t158937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158937_ok : checkTreeNode 12 85 13 [1,2,0,9,8,5,10,6,0,7,4] [12] [] t158937 = true := by
  decide +kernel
def t158936 : CertTree := (.branch false t187030 [(2,t187031)])
theorem t158936_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,10,6,12,7,4] [] [] t158936 = true := by
  dsimp only [t158936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187030_ok,t187031_ok]
  decide +kernel
def t158935 : CertTree := (.conflictDup 0 3 5 7)
theorem t158935_ok : checkTreeNode 12 85 13 [1,2,12,8,9,5,10,6,0,7,4] [] [] t158935 = true := by
  decide +kernel
def t158934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158934_ok : checkTreeNode 12 85 13 [1,2,0,8,9,5,10,6,0,7,4] [12] [] t158934 = true := by
  decide +kernel
def t119791 : CertTree := (.branch false t158943 [(2,t158944),(6,t158945)])
theorem t119791_ok : checkTreeNode 12 85 12 [1,2,0,10,8,5,0,6,9,7,4] [] [] t119791 = true := by
  dsimp only [t119791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158943_ok,t158944_ok,t158945_ok]
  decide +kernel
def t119790 : CertTree := (.branch false t158940 [(2,t158941),(8,t158942)])
theorem t119790_ok : checkTreeNode 12 85 12 [1,2,0,10,8,5,9,6,0,7,4] [] [] t119790 = true := by
  dsimp only [t119790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158940_ok,t158941_ok,t158942_ok]
  decide +kernel
def t119789 : CertTree := (.branch false t158937 [(2,t158938),(8,t158939)])
theorem t119789_ok : checkTreeNode 12 85 12 [1,2,0,9,8,5,10,6,0,7,4] [] [] t119789 = true := by
  dsimp only [t119789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158937_ok,t158938_ok,t158939_ok]
  decide +kernel
def t119788 : CertTree := (.branch false t158934 [(2,t158935),(8,t158936)])
theorem t119788_ok : checkTreeNode 12 85 12 [1,2,0,8,9,5,10,6,0,7,4] [] [] t119788 = true := by
  dsimp only [t119788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158934_ok,t158935_ok,t158936_ok]
  decide +kernel
def t119787 : CertTree := (.conflictDup 4 7 8 11)
theorem t119787_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,11,6,10,9,4] [] [] t119787 = true := by
  decide +kernel
def t119786 : CertTree := (.conflictDup 1 3 9 11)
theorem t119786_ok : checkTreeNode 12 85 12 [1,2,11,8,7,5,0,6,10,9,4] [] [] t119786 = true := by
  decide +kernel
def t119785 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119785_ok : checkTreeNode 12 85 12 [1,2,0,8,7,5,0,6,10,9,4] [11] [] t119785 = true := by
  decide +kernel
def t119784 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t119784_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,0,6,8,11,4] [] [] t119784 = true := by
  decide +kernel
def t119783 : CertTree := (.dual 8 [(1,p 0x2e5a922d481e68a41842082102),(1,p 0x2d4a162108)] [])
theorem t119783_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,11,6,8,0,4] [] [] t119783 = true := by
  decide +kernel
def t119782 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(417,p 0x5a944473982108),(2083,p 0x16a50739c2108)] [])
theorem t119782_ok : checkTreeNode 12 85 12 [1,2,7,0,11,5,0,6,8,0,4] [] [] t119782 = true := by
  decide +kernel
def t119781 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t119781_ok : checkTreeNode 12 85 12 [1,2,7,11,0,5,0,6,8,0,4] [] [] t119781 = true := by
  decide +kernel
def t119780 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t119780_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,0,6,8,0,4] [11] [] t119780 = true := by
  decide +kernel
def t82289 : CertTree := (.conflictDup 5 7 8 10)
theorem t82289_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,10,6,8,7,4] [] [] t82289 = true := by
  decide +kernel
def t82288 : CertTree := (.conflictDup 3 5 8 11)
theorem t82288_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,0,6,8,7,4] [] [] t82288 = true := by
  decide +kernel
def t82287 : CertTree := (.conflictDup 2 4 8 11)
theorem t82287_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,0,6,8,7,4] [] [] t82287 = true := by
  decide +kernel
def t82286 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82286_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,6,8,7,4] [10] [] t82286 = true := by
  decide +kernel
def t82285 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82285_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,6,10,7,4] [] [] t82285 = true := by
  decide +kernel
def t82284 : CertTree := (.conflictDup 3 5 5 8)
theorem t82284_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,8,6,0,7,4] [] [] t82284 = true := by
  decide +kernel
def t82283 : CertTree := (.conflictDup 2 4 5 8)
theorem t82283_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,8,6,0,7,4] [] [] t82283 = true := by
  decide +kernel
def t82282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82282_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,8,6,0,7,4] [10] [] t82282 = true := by
  decide +kernel
def t82281 : CertTree := (.conflictDup 6 8 8 10)
theorem t82281_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,10,6,9,7,4] [] [] t82281 = true := by
  decide +kernel
def t82280 : CertTree := (.advance 9 11 t119791)
theorem t82280_ok : checkTreeNode 12 85 11 [1,2,0,10,8,5,0,6,9,7,4] [] [] t82280 = true := by
  dsimp only [t82280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119791_ok]
  decide +kernel
def t82279 : CertTree := (.conflictDup 0 3 4 6)
theorem t82279_ok : checkTreeNode 12 85 11 [1,2,10,0,8,5,0,6,9,7,4] [] [] t82279 = true := by
  decide +kernel
def t82278 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82278_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,0,6,9,7,4] [10] [] t82278 = true := by
  decide +kernel
def t82277 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82277_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,9,6,10,7,4] [] [] t82277 = true := by
  decide +kernel
def t82276 : CertTree := (.advance 9 11 t119790)
theorem t82276_ok : checkTreeNode 12 85 11 [1,2,0,10,8,5,9,6,0,7,4] [] [] t82276 = true := by
  dsimp only [t82276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119790_ok]
  decide +kernel
def t82275 : CertTree := (.conflictDup 0 3 4 6)
theorem t82275_ok : checkTreeNode 12 85 11 [1,2,10,0,8,5,9,6,0,7,4] [] [] t82275 = true := by
  decide +kernel
def t82274 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82274_ok : checkTreeNode 12 85 11 [1,2,0,0,8,5,9,6,0,7,4] [10] [] t82274 = true := by
  decide +kernel
def t82273 : CertTree := (.conflictDup 3 5 8 10)
theorem t82273_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,6,10,7,4] [] [] t82273 = true := by
  decide +kernel
def t82272 : CertTree := (.advance 9 11 t119789)
theorem t82272_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,10,6,0,7,4] [] [] t82272 = true := by
  dsimp only [t82272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119789_ok]
  decide +kernel
def t82271 : CertTree := (.conflictDup 0 3 4 6)
theorem t82271_ok : checkTreeNode 12 85 11 [1,2,10,9,8,5,0,6,0,7,4] [] [] t82271 = true := by
  decide +kernel
def t82270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82270_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,0,6,0,7,4] [10] [] t82270 = true := by
  decide +kernel
def t82269 : CertTree := (.conflictDup 6 8 8 10)
theorem t82269_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,10,6,9,7,4] [] [] t82269 = true := by
  decide +kernel
def t82268 : CertTree := (.conflictDup 4 6 7 9)
theorem t82268_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,0,6,9,7,4] [] [] t82268 = true := by
  decide +kernel
def t82267 : CertTree := (.conflictDup 1 4 8 11)
theorem t82267_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,0,6,9,7,4] [] [] t82267 = true := by
  decide +kernel
def t82266 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82266_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,0,6,9,7,4] [10] [] t82266 = true := by
  decide +kernel
def t82265 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82265_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,6,10,7,4] [] [] t82265 = true := by
  decide +kernel
def t82264 : CertTree := (.conflictDup 4 6 6 8)
theorem t82264_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,9,6,0,7,4] [] [] t82264 = true := by
  decide +kernel
def t82263 : CertTree := (.conflictDup 1 4 5 8)
theorem t82263_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,9,6,0,7,4] [] [] t82263 = true := by
  decide +kernel
def t82262 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82262_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,6,0,7,4] [10] [] t82262 = true := by
  decide +kernel
def t82261 : CertTree := (.conflictDup 3 5 8 10)
theorem t82261_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,10,7,4] [] [] t82261 = true := by
  decide +kernel
def t82260 : CertTree := (.advance 9 11 t119788)
theorem t82260_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,10,6,0,7,4] [] [] t82260 = true := by
  dsimp only [t82260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119788_ok]
  decide +kernel
def t82259 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t82259_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,0,6,0,7,4] [] [] t82259 = true := by
  decide +kernel
def t82258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82258_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,0,7,4] [10] [] t82258 = true := by
  decide +kernel
def t82257 : CertTree := (.conflictDup 5 7 8 10)
theorem t82257_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,10,6,7,8,4] [] [] t82257 = true := by
  decide +kernel
def t82256 : CertTree := (.conflictDup 3 5 8 11)
theorem t82256_ok : checkTreeNode 12 85 11 [1,2,0,10,9,5,0,6,7,8,4] [] [] t82256 = true := by
  decide +kernel
def t82255 : CertTree := (.conflictDup 1 3 9 11)
theorem t82255_ok : checkTreeNode 12 85 11 [1,2,10,0,9,5,0,6,7,8,4] [] [] t82255 = true := by
  decide +kernel
def t82254 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82254_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,0,6,7,8,4] [10] [] t82254 = true := by
  decide +kernel
def t82253 : CertTree := (.conflictDup 5 7 8 10)
theorem t82253_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,10,6,7,8,4] [] [] t82253 = true := by
  decide +kernel
def t82252 : CertTree := (.conflictDup 3 5 8 11)
theorem t82252_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,0,6,7,8,4] [] [] t82252 = true := by
  decide +kernel
def t82251 : CertTree := (.conflictDup 1 3 9 11)
theorem t82251_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,0,6,7,8,4] [] [] t82251 = true := by
  decide +kernel
def t82250 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82250_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,6,7,8,4] [10] [] t82250 = true := by
  decide +kernel
def t82249 : CertTree := (.conflictDup 4 6 9 11)
theorem t82249_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,7,10,4] [] [] t82249 = true := by
  decide +kernel
def t82248 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t82248_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,10,6,7,0,4] [] [] t82248 = true := by
  decide +kernel
def t82247 : CertTree := (.conflictDup 0 3 7 9)
theorem t82247_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,0,6,7,0,4] [] [] t82247 = true := by
  decide +kernel
def t82246 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82246_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,6,7,0,4] [10] [] t82246 = true := by
  decide +kernel
def t82245 : CertTree := (.conflictDup 5 8 8 11)
theorem t82245_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,10,6,8,9,4] [] [] t82245 = true := by
  decide +kernel
def t82244 : CertTree := (.conflictDup 3 5 8 10)
theorem t82244_ok : checkTreeNode 12 85 11 [1,2,0,10,7,5,0,6,8,9,4] [] [] t82244 = true := by
  decide +kernel
def t82243 : CertTree := (.conflictDup 0 3 9 11)
theorem t82243_ok : checkTreeNode 12 85 11 [1,2,10,0,7,5,0,6,8,9,4] [] [] t82243 = true := by
  decide +kernel
def t82242 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82242_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,6,8,9,4] [10] [] t82242 = true := by
  decide +kernel
def t82241 : CertTree := (.conflictDup 7 9 9 11)
theorem t82241_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,6,8,10,4] [] [] t82241 = true := by
  decide +kernel
def t82240 : CertTree := (.conflictDup 3 5 6 8)
theorem t82240_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,10,6,8,0,4] [] [] t82240 = true := by
  decide +kernel
def t82239 : CertTree := (.conflictDup 1 3 4 6)
theorem t82239_ok : checkTreeNode 12 85 11 [1,2,10,9,7,5,0,6,8,0,4] [] [] t82239 = true := by
  decide +kernel
def t82238 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82238_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,6,8,0,4] [10] [] t82238 = true := by
  decide +kernel
def t82237 : CertTree := (.branch false t119785 [(2,t119786),(6,t119787)])
theorem t82237_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,0,6,10,9,4] [] [] t82237 = true := by
  dsimp only [t82237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119785_ok,t119786_ok,t119787_ok]
  decide +kernel
def t82236 : CertTree := (.conflictDup 3 5 5 7)
theorem t82236_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,10,6,0,9,4] [] [] t82236 = true := by
  decide +kernel
def t82235 : CertTree := (.conflictDup 0 3 9 11)
theorem t82235_ok : checkTreeNode 12 85 11 [1,2,10,8,7,5,0,6,0,9,4] [] [] t82235 = true := by
  decide +kernel
def t82234 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82234_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,0,6,0,9,4] [10] [] t82234 = true := by
  decide +kernel
def t82233 : CertTree := (.conflictDup 5 8 8 11)
theorem t82233_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,10,6,9,8,4] [] [] t82233 = true := by
  decide +kernel
def t82232 : CertTree := (.conflictDup 3 5 8 10)
theorem t82232_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,0,6,9,8,4] [] [] t82232 = true := by
  decide +kernel
def t82231 : CertTree := (.conflictDup 1 3 9 11)
theorem t82231_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,0,6,9,8,4] [] [] t82231 = true := by
  decide +kernel
def t82230 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82230_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,6,9,8,4] [10] [] t82230 = true := by
  decide +kernel
def t82229 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82229_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,9,6,10,8,4] [] [] t82229 = true := by
  decide +kernel
def t82228 : CertTree := (.conflictDup 4 6 6 8)
theorem t82228_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,9,6,0,8,4] [] [] t82228 = true := by
  decide +kernel
def t82227 : CertTree := (.conflictDup 1 3 9 11)
theorem t82227_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,9,6,0,8,4] [] [] t82227 = true := by
  decide +kernel
def t82226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82226_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,9,6,0,8,4] [10] [] t82226 = true := by
  decide +kernel
def t82225 : CertTree := (.conflictDup 3 5 7 9)
theorem t82225_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,0,6,10,8,4] [] [] t82225 = true := by
  decide +kernel
def t82224 : CertTree := (.conflictDup 3 5 6 8)
theorem t82224_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,10,6,0,8,4] [] [] t82224 = true := by
  decide +kernel
def t82223 : CertTree := (.conflictDup 1 3 9 11)
theorem t82223_ok : checkTreeNode 12 85 11 [1,2,10,7,9,5,0,6,0,8,4] [] [] t82223 = true := by
  decide +kernel
def t82222 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82222_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,0,6,0,8,4] [10] [] t82222 = true := by
  decide +kernel
def t82221 : CertTree := (.conflictDup 5 8 8 11)
theorem t82221_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,10,6,8,9,4] [] [] t82221 = true := by
  decide +kernel
def t82220 : CertTree := (.conflictDup 3 5 8 10)
theorem t82220_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,0,6,8,9,4] [] [] t82220 = true := by
  decide +kernel
def t82219 : CertTree := (.conflictDup 0 3 9 11)
theorem t82219_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,0,6,8,9,4] [] [] t82219 = true := by
  decide +kernel
def t82218 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82218_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,6,8,9,4] [10] [] t82218 = true := by
  decide +kernel
def t82217 : CertTree := (.branch false t119780 [(3,t119781),(4,t119782),(6,t119783),(9,t119784)])
theorem t82217_ok : checkTreeNode 12 85 11 [1,2,7,0,0,5,0,6,8,0,4] [] [] t82217 = true := by
  dsimp only [t82217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119780_ok,t119781_ok,t119782_ok,t119783_ok,t119784_ok]
  decide +kernel
def t46484 : CertTree := (.conflictDup 6 8 8 10)
theorem t46484_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,6,8,7,4] [] [] t46484 = true := by
  decide +kernel
def t46483 : CertTree := (.conflictDup 4 6 7 9)
theorem t46483_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,6,8,7,4] [] [] t46483 = true := by
  decide +kernel
def t46482 : CertTree := (.branch false t82286 [(2,t82287),(4,t82288),(6,t82289)])
theorem t46482_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,6,8,7,4] [] [] t46482 = true := by
  dsimp only [t46482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82286_ok,t82287_ok,t82288_ok,t82289_ok]
  decide +kernel
def t46481 : CertTree := (.conflictDup 1 3 9 11)
theorem t46481_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,6,8,7,4] [] [] t46481 = true := by
  decide +kernel
def t46480 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46480_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,6,8,7,4] [9] [] t46480 = true := by
  decide +kernel
def t46479 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t46479_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,6,9,7,4] [] [] t46479 = true := by
  decide +kernel
def t46478 : CertTree := (.conflictDup 4 6 6 8)
theorem t46478_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,8,6,0,7,4] [] [] t46478 = true := by
  decide +kernel
def t46477 : CertTree := (.branch false t82282 [(2,t82283),(4,t82284),(8,t82285)])
theorem t46477_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,8,6,0,7,4] [] [] t46477 = true := by
  dsimp only [t46477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82282_ok,t82283_ok,t82284_ok,t82285_ok]
  decide +kernel
def t46476 : CertTree := (.conflictDup 1 3 9 11)
theorem t46476_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,8,6,0,7,4] [] [] t46476 = true := by
  decide +kernel
def t46475 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46475_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,8,6,0,7,4] [9] [] t46475 = true := by
  decide +kernel
def t46474 : CertTree := (.branch false t82278 [(2,t82279),(3,t82280),(6,t82281)])
theorem t46474_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,6,9,7,4] [] [] t46474 = true := by
  dsimp only [t46474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82278_ok,t82279_ok,t82280_ok,t82281_ok]
  decide +kernel
def t46473 : CertTree := (.branch false t82274 [(2,t82275),(3,t82276),(8,t82277)])
theorem t46473_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,9,6,0,7,4] [] [] t46473 = true := by
  dsimp only [t46473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82274_ok,t82275_ok,t82276_ok,t82277_ok]
  decide +kernel
def t46472 : CertTree := (.branch false t82270 [(2,t82271),(6,t82272),(8,t82273)])
theorem t46472_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,0,6,0,7,4] [] [] t46472 = true := by
  dsimp only [t46472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82270_ok,t82271_ok,t82272_ok,t82273_ok]
  decide +kernel
def t46471 : CertTree := (.conflictDup 1 3 9 11)
theorem t46471_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,0,6,0,7,4] [] [] t46471 = true := by
  decide +kernel
def t46470 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46470_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,0,6,0,7,4] [9] [] t46470 = true := by
  decide +kernel
def t46469 : CertTree := (.branch false t82266 [(2,t82267),(4,t82268),(6,t82269)])
theorem t46469_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,9,7,4] [] [] t46469 = true := by
  dsimp only [t46469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82266_ok,t82267_ok,t82268_ok,t82269_ok]
  decide +kernel
def t46468 : CertTree := (.branch false t82262 [(2,t82263),(4,t82264),(8,t82265)])
theorem t46468_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,6,0,7,4] [] [] t46468 = true := by
  dsimp only [t46468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82262_ok,t82263_ok,t82264_ok,t82265_ok]
  decide +kernel
def t46467 : CertTree := (.branch false t82258 [(2,t82259),(6,t82260),(8,t82261)])
theorem t46467_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,6,0,7,4] [] [] t46467 = true := by
  dsimp only [t46467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82258_ok,t82259_ok,t82260_ok,t82261_ok]
  decide +kernel
def t46466 : CertTree := (.conflictDup 1 3 9 11)
theorem t46466_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,6,0,7,4] [] [] t46466 = true := by
  decide +kernel
def t46465 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46465_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,0,7,4] [9] [] t46465 = true := by
  decide +kernel
def t46464 : CertTree := (.conflictDup 6 8 8 10)
theorem t46464_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,6,7,8,4] [] [] t46464 = true := by
  decide +kernel
def t46463 : CertTree := (.branch false t82254 [(2,t82255),(3,t82256),(6,t82257)])
theorem t46463_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,6,7,8,4] [] [] t46463 = true := by
  dsimp only [t46463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82254_ok,t82255_ok,t82256_ok,t82257_ok]
  decide +kernel
def t46462 : CertTree := (.branch false t82250 [(2,t82251),(4,t82252),(6,t82253)])
theorem t46462_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,6,7,8,4] [] [] t46462 = true := by
  dsimp only [t46462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82250_ok,t82251_ok,t82252_ok,t82253_ok]
  decide +kernel
def t46461 : CertTree := (.conflictDup 0 3 9 11)
theorem t46461_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,6,7,8,4] [] [] t46461 = true := by
  decide +kernel
def t46460 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46460_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,6,7,8,4] [9] [] t46460 = true := by
  decide +kernel
def t46459 : CertTree := (.conflictDup 7 9 9 11)
theorem t46459_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,7,9,4] [] [] t46459 = true := by
  decide +kernel
def t46458 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46458_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,6,7,0,4] [] [] t46458 = true := by
  decide +kernel
def t46457 : CertTree := (.branch false t82246 [(2,t82247),(6,t82248),(9,t82249)])
theorem t46457_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,6,7,0,4] [] [] t46457 = true := by
  dsimp only [t46457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82246_ok,t82247_ok,t82248_ok,t82249_ok]
  decide +kernel
def t46456 : CertTree := (.dual 10001 [(95,p 0xb96a48b520992730f1ca40c51862883142),(1048,p 0x2e5a922d482641cc3c62902946),(95,p 0x2e5a9229482641cc3c62902946),(667,p 0xb96a4911ce61a2948)] [])
theorem t46456_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,6,7,0,4] [] [] t46456 = true := by
  decide +kernel
def t46455 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46455_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,6,7,0,4] [9] [] t46455 = true := by
  decide +kernel
def t46454 : CertTree := (.conflictDup 7 9 9 11)
theorem t46454_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,6,7,9,4] [] [] t46454 = true := by
  decide +kernel
def t46453 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t46453_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,9,6,7,0,4] [] [] t46453 = true := by
  decide +kernel
def t46452 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(417,p 0x5a944473982108),(2083,p 0x16a50739c2108)] [])
theorem t46452_ok : checkTreeNode 12 85 10 [1,2,8,0,9,5,0,6,7,0,4] [] [] t46452 = true := by
  decide +kernel
def t46451 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482641cc3c62902946),(834,p 0xb96a49120e61e3148),(416,p 0x2e5a923c7398314a)] [])
theorem t46451_ok : checkTreeNode 12 85 10 [1,2,8,9,0,5,0,6,7,0,4] [] [] t46451 = true := by
  decide +kernel
def t46450 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t46450_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,6,7,0,4] [9] [] t46450 = true := by
  decide +kernel
def t46449 : CertTree := (.conflictDup 6 8 9 11)
theorem t46449_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,6,0,9,4] [] [] t46449 = true := by
  decide +kernel
def t46448 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46448_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,6,9,0,4] [] [] t46448 = true := by
  decide +kernel
def t46447 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46447_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,7,6,0,0,4] [] [] t46447 = true := by
  decide +kernel
def t46446 : CertTree := (.conflictDup 0 3 5 7)
theorem t46446_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,7,6,0,0,4] [] [] t46446 = true := by
  decide +kernel
def t46445 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46445_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,6,0,0,4] [9] [] t46445 = true := by
  decide +kernel
def t46444 : CertTree := (.branch false t82242 [(2,t82243),(3,t82244),(6,t82245)])
theorem t46444_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,6,8,9,4] [] [] t46444 = true := by
  dsimp only [t46444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82242_ok,t82243_ok,t82244_ok,t82245_ok]
  decide +kernel
def t46443 : CertTree := (.conflictDup 5 7 7 9)
theorem t46443_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,6,8,0,4] [] [] t46443 = true := by
  decide +kernel
def t46442 : CertTree := (.branch false t82238 [(2,t82239),(6,t82240),(9,t82241)])
theorem t46442_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,6,8,0,4] [] [] t46442 = true := by
  dsimp only [t46442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82238_ok,t82239_ok,t82240_ok,t82241_ok]
  decide +kernel
def t46441 : CertTree := (.conflictDup 0 3 4 6)
theorem t46441_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,6,8,0,4] [] [] t46441 = true := by
  decide +kernel
def t46440 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46440_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,6,8,0,4] [9] [] t46440 = true := by
  decide +kernel
def t46439 : CertTree := (.branch false t82234 [(2,t82235),(6,t82236),(8,t82237)])
theorem t46439_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,6,0,9,4] [] [] t46439 = true := by
  dsimp only [t46439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82234_ok,t82235_ok,t82236_ok,t82237_ok]
  decide +kernel
def t46438 : CertTree := (.conflictDup 3 5 7 9)
theorem t46438_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,6,9,0,4] [] [] t46438 = true := by
  decide +kernel
def t46437 : CertTree := (.conflictDup 3 5 6 8)
theorem t46437_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,9,6,0,0,4] [] [] t46437 = true := by
  decide +kernel
def t46436 : CertTree := (.conflictDup 0 3 4 6)
theorem t46436_ok : checkTreeNode 12 85 10 [1,2,9,8,7,5,0,6,0,0,4] [] [] t46436 = true := by
  decide +kernel
def t46435 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46435_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,6,0,0,4] [9] [] t46435 = true := by
  decide +kernel
def t46434 : CertTree := (.branch false t82230 [(2,t82231),(4,t82232),(6,t82233)])
theorem t46434_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,6,9,8,4] [] [] t46434 = true := by
  dsimp only [t46434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82230_ok,t82231_ok,t82232_ok,t82233_ok]
  decide +kernel
def t46433 : CertTree := (.branch false t82226 [(2,t82227),(4,t82228),(8,t82229)])
theorem t46433_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,6,0,8,4] [] [] t46433 = true := by
  dsimp only [t46433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82226_ok,t82227_ok,t82228_ok,t82229_ok]
  decide +kernel
def t46432 : CertTree := (.branch false t82222 [(2,t82223),(6,t82224),(8,t82225)])
theorem t46432_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,6,0,8,4] [] [] t46432 = true := by
  dsimp only [t46432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82222_ok,t82223_ok,t82224_ok,t82225_ok]
  decide +kernel
def t46431 : CertTree := (.conflictDup 0 3 9 11)
theorem t46431_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,6,0,8,4] [] [] t46431 = true := by
  decide +kernel
def t46430 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46430_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,6,0,8,4] [9] [] t46430 = true := by
  decide +kernel
def t46429 : CertTree := (.branch false t82218 [(2,t82219),(4,t82220),(6,t82221)])
theorem t46429_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,6,8,9,4] [] [] t46429 = true := by
  dsimp only [t46429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82218_ok,t82219_ok,t82220_ok,t82221_ok]
  decide +kernel
def t46428 : CertTree := (.conflictDup 5 7 7 9)
theorem t46428_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,6,8,0,4] [] [] t46428 = true := by
  decide +kernel
def t46427 : CertTree := (.conflictDup 4 6 7 9)
theorem t46427_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,6,8,0,4] [] [] t46427 = true := by
  decide +kernel
def t46426 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482641cc3c62902946),(834,p 0xb96a49120e61e3148),(416,p 0x2e5a923c7398314a)] [])
theorem t46426_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,6,8,0,4] [] [] t46426 = true := by
  decide +kernel
def t46425 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46425_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,6,8,0,4] [9] [] t46425 = true := by
  decide +kernel
def t46424 : CertTree := (.conflictDup 5 7 9 11)
theorem t46424_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,6,0,9,4] [] [] t46424 = true := by
  decide +kernel
def t46423 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46423_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,6,9,0,4] [] [] t46423 = true := by
  decide +kernel
def t46422 : CertTree := (.conflictDup 4 6 6 8)
theorem t46422_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,8,6,0,0,4] [] [] t46422 = true := by
  decide +kernel
def t46421 : CertTree := (.conflictDup 0 4 5 8)
theorem t46421_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,8,6,0,0,4] [] [] t46421 = true := by
  decide +kernel
def t46420 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46420_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,6,0,0,4] [9] [] t46420 = true := by
  decide +kernel
def t46419 : CertTree := (.conflictDup 4 6 9 11)
theorem t46419_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,6,0,9,4] [] [] t46419 = true := by
  decide +kernel
def t46418 : CertTree := (.conflictDup 3 5 7 9)
theorem t46418_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,6,9,0,4] [] [] t46418 = true := by
  decide +kernel
def t46417 : CertTree := (.conflictDup 3 5 6 8)
theorem t46417_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,9,6,0,0,4] [] [] t46417 = true := by
  decide +kernel
def t46416 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t46416_ok : checkTreeNode 12 85 10 [1,2,9,7,8,5,0,6,0,0,4] [] [] t46416 = true := by
  decide +kernel
def t46415 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t46415_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,6,0,0,4] [9] [] t46415 = true := by
  decide +kernel
def t46414 : CertTree := (.advance 0 3 t82217)
theorem t46414_ok : checkTreeNode 12 85 10 [1,2,7,0,0,5,0,6,8,0,4] [] [] t46414 = true := by
  dsimp only [t46414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82217_ok]
  decide +kernel
def t23624 : CertTree := (.branch false t46480 [(2,t46481),(3,t46482),(4,t46483),(6,t46484)])
theorem t23624_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,8,7,4] [] [] t23624 = true := by
  dsimp only [t23624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46480_ok,t46481_ok,t46482_ok,t46483_ok,t46484_ok]
  decide +kernel
def t23623 : CertTree := (.branch false t46475 [(2,t46476),(3,t46477),(4,t46478),(8,t46479)])
theorem t23623_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,6,0,7,4] [] [] t23623 = true := by
  dsimp only [t23623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46475_ok,t46476_ok,t46477_ok,t46478_ok,t46479_ok]
  decide +kernel
def t23622 : CertTree := (.branch false t46470 [(2,t46471),(3,t46472),(6,t46473),(8,t46474)])
theorem t23622_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,6,0,7,4] [] [] t23622 = true := by
  dsimp only [t23622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46470_ok,t46471_ok,t46472_ok,t46473_ok,t46474_ok]
  decide +kernel
def t23621 : CertTree := (.branch false t46465 [(2,t46466),(4,t46467),(6,t46468),(8,t46469)])
theorem t23621_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,6,0,7,4] [] [] t23621 = true := by
  dsimp only [t23621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46465_ok,t46466_ok,t46467_ok,t46468_ok,t46469_ok]
  decide +kernel
def t23620 : CertTree := (.conflictDup 0 3 9 11)
theorem t23620_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,6,0,7,4] [] [] t23620 = true := by
  decide +kernel
def t23619 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23619_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,0,7,4] [8] [] t23619 = true := by
  decide +kernel
def t23618 : CertTree := (.branch false t46460 [(2,t46461),(3,t46462),(4,t46463),(6,t46464)])
theorem t23618_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,7,8,4] [] [] t23618 = true := by
  dsimp only [t23618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46460_ok,t46461_ok,t46462_ok,t46463_ok,t46464_ok]
  decide +kernel
def t23617 : CertTree := (.conflictDup 5 7 7 9)
theorem t23617_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,6,7,0,4] [] [] t23617 = true := by
  decide +kernel
def t23616 : CertTree := (.conflictDup 4 6 7 9)
theorem t23616_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,6,7,0,4] [] [] t23616 = true := by
  decide +kernel
def t23615 : CertTree := (.branch false t46455 [(2,t46456),(4,t46457),(6,t46458),(9,t46459)])
theorem t23615_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,6,7,0,4] [] [] t23615 = true := by
  dsimp only [t23615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46455_ok,t46456_ok,t46457_ok,t46458_ok,t46459_ok]
  decide +kernel
def t23614 : CertTree := (.branch false t46450 [(3,t46451),(4,t46452),(6,t46453),(9,t46454)])
theorem t23614_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,6,7,0,4] [] [] t23614 = true := by
  dsimp only [t23614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46450_ok,t46451_ok,t46452_ok,t46453_ok,t46454_ok]
  decide +kernel
def t23613 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t23613_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,6,7,0,4] [8] [] t23613 = true := by
  decide +kernel
def t23612 : CertTree := (.conflictDup 5 7 9 11)
theorem t23612_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,6,0,8,4] [] [] t23612 = true := by
  decide +kernel
def t23611 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23611_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,6,8,0,4] [] [] t23611 = true := by
  decide +kernel
def t23610 : CertTree := (.conflictDup 4 6 6 8)
theorem t23610_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,7,6,0,0,4] [] [] t23610 = true := by
  decide +kernel
def t23609 : CertTree := (.branch false t46445 [(2,t46446),(4,t46447),(8,t46448),(9,t46449)])
theorem t23609_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,7,6,0,0,4] [] [] t23609 = true := by
  dsimp only [t23609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46445_ok,t46446_ok,t46447_ok,t46448_ok,t46449_ok]
  decide +kernel
def t23608 : CertTree := (.dual 5000 [(769,p 0xbaa4a5025271e58841842082102),(385,p 0x5d525281a2108),(769,p 0x172529162108)] [])
theorem t23608_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,7,6,0,0,4] [] [] t23608 = true := by
  decide +kernel
def t23607 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23607_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,6,0,0,4] [8] [] t23607 = true := by
  decide +kernel
def t23606 : CertTree := (.conflictDup 4 6 9 11)
theorem t23606_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,6,0,8,4] [] [] t23606 = true := by
  decide +kernel
def t23605 : CertTree := (.branch false t46440 [(2,t46441),(3,t46442),(6,t46443),(9,t46444)])
theorem t23605_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,6,8,0,4] [] [] t23605 = true := by
  dsimp only [t23605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46440_ok,t46441_ok,t46442_ok,t46443_ok,t46444_ok]
  decide +kernel
def t23604 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23604_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,6,0,0,4] [] [] t23604 = true := by
  decide +kernel
def t23603 : CertTree := (.branch false t46435 [(2,t46436),(6,t46437),(8,t46438),(9,t46439)])
theorem t23603_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,6,0,0,4] [] [] t23603 = true := by
  dsimp only [t23603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46435_ok,t46436_ok,t46437_ok,t46438_ok,t46439_ok]
  decide +kernel
def t23602 : CertTree := (.dual 9999 [(833,p 0x175cb4a0992730839468c41852082902),(1667,p 0xb92948739c2108),(1667,p 0x5494a439ce)] [])
theorem t23602_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,6,0,0,4] [] [] t23602 = true := by
  decide +kernel
def t23601 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23601_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,6,0,0,4] [8] [] t23601 = true := by
  decide +kernel
def t23600 : CertTree := (.branch false t46430 [(2,t46431),(4,t46432),(6,t46433),(8,t46434)])
theorem t23600_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,6,0,8,4] [] [] t23600 = true := by
  dsimp only [t23600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46430_ok,t46431_ok,t46432_ok,t46433_ok,t46434_ok]
  decide +kernel
def t23599 : CertTree := (.branch false t46425 [(2,t46426),(4,t46427),(6,t46428),(9,t46429)])
theorem t23599_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,6,8,0,4] [] [] t23599 = true := by
  dsimp only [t23599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46425_ok,t46426_ok,t46427_ok,t46428_ok,t46429_ok]
  decide +kernel
def t23598 : CertTree := (.branch false t46420 [(2,t46421),(4,t46422),(8,t46423),(9,t46424)])
theorem t23598_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,8,6,0,0,4] [] [] t23598 = true := by
  dsimp only [t23598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46420_ok,t46421_ok,t46422_ok,t46423_ok,t46424_ok]
  decide +kernel
def t23597 : CertTree := (.branch false t46415 [(2,t46416),(6,t46417),(8,t46418),(9,t46419)])
theorem t23597_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,0,6,0,0,4] [] [] t23597 = true := by
  dsimp only [t23597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46415_ok,t46416_ok,t46417_ok,t46418_ok,t46419_ok]
  decide +kernel
def t23596 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23596_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,0,6,0,0,4] [] [] t23596 = true := by
  decide +kernel
def t23595 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23595_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,6,0,0,4] [8] [] t23595 = true := by
  decide +kernel
def t23594 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t23594_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,6,0,8,4] [] [] t23594 = true := by
  decide +kernel
def t23593 : CertTree := (.advance 1 3 t46414)
theorem t23593_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,6,8,0,4] [] [] t23593 = true := by
  dsimp only [t23593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46414_ok]
  decide +kernel
def t23592 : CertTree := (.dual 5000 [(769,p 0xbaa4a5025271e58841842082102),(385,p 0x5d525281a2108),(769,p 0x172529162108)] [])
theorem t23592_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,8,6,0,0,4] [] [] t23592 = true := by
  decide +kernel
def t23591 : CertTree := (.dual 9999 [(833,p 0x175cb4a0992730839468c41852082902),(1667,p 0xb92948739c2108),(1667,p 0x5494a439ce)] [])
theorem t23591_ok : checkTreeNode 12 85 9 [1,2,7,0,8,5,0,6,0,0,4] [] [] t23591 = true := by
  decide +kernel
def t23590 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23590_ok : checkTreeNode 12 85 9 [1,2,7,8,0,5,0,6,0,0,4] [] [] t23590 = true := by
  decide +kernel
def t23589 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t23589_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,6,0,0,4] [8] [] t23589 = true := by
  decide +kernel
def t11322 : CertTree := (.branch false t23619 [(2,t23620),(3,t23621),(4,t23622),(6,t23623),(8,t23624)])
theorem t11322_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,0,7,4] [] [] t11322 = true := by
  dsimp only [t11322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23619_ok,t23620_ok,t23621_ok,t23622_ok,t23623_ok,t23624_ok]
  decide +kernel
def t11321 : CertTree := (.branch false t23613 [(2,t23614),(3,t23615),(4,t23616),(6,t23617),(9,t23618)])
theorem t11321_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,7,0,4] [] [] t11321 = true := by
  dsimp only [t11321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23613_ok,t23614_ok,t23615_ok,t23616_ok,t23617_ok,t23618_ok]
  decide +kernel
def t11320 : CertTree := (.branch false t23607 [(2,t23608),(3,t23609),(4,t23610),(8,t23611),(9,t23612)])
theorem t11320_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,6,0,0,4] [] [] t11320 = true := by
  dsimp only [t11320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23607_ok,t23608_ok,t23609_ok,t23610_ok,t23611_ok,t23612_ok]
  decide +kernel
def t11319 : CertTree := (.branch false t23601 [(2,t23602),(3,t23603),(6,t23604),(8,t23605),(9,t23606)])
theorem t11319_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,6,0,0,4] [] [] t11319 = true := by
  dsimp only [t11319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23601_ok,t23602_ok,t23603_ok,t23604_ok,t23605_ok,t23606_ok]
  decide +kernel
def t11318 : CertTree := (.branch false t23595 [(2,t23596),(4,t23597),(6,t23598),(8,t23599),(9,t23600)])
theorem t11318_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,6,0,0,4] [] [] t11318 = true := by
  dsimp only [t11318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23595_ok,t23596_ok,t23597_ok,t23598_ok,t23599_ok,t23600_ok]
  decide +kernel
def t11317 : CertTree := (.branch false t23589 [(3,t23590),(4,t23591),(6,t23592),(8,t23593),(9,t23594)])
theorem t11317_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,6,0,0,4] [] [] t11317 = true := by
  dsimp only [t11317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23589_ok,t23590_ok,t23591_ok,t23592_ok,t23593_ok,t23594_ok]
  decide +kernel
def t11316 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t11316_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,6,0,0,4] [7] [] t11316 = true := by
  decide +kernel
def t4569 : CertTree := (.branch false t11316 [(2,t11317),(3,t11318),(4,t11319),(6,t11320),(8,t11321),(9,t11322)])
theorem t4569_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,6,0,0,4] [] [] t4569 = true := by
  dsimp only [t4569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11316_ok,t11317_ok,t11318_ok,t11319_ok,t11320_ok,t11321_ok,t11322_ok]
  decide +kernel
end Pure12L85
