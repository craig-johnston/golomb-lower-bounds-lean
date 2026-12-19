import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199352 : CertTree := (.conflictDup 6 8 8 10)
theorem t199352_ok : checkTreeNode 12 85 14 [6,1,0,10,9,8,4,11,13,2,3] [] [] t199352 = true := by
  decide +kernel
def t199351 : CertTree := (.conflictDup 2 4 5 8)
theorem t199351_ok : checkTreeNode 12 85 14 [6,1,13,10,9,8,4,11,0,2,3] [] [] t199351 = true := by
  decide +kernel
def t199350 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199350_ok : checkTreeNode 12 85 14 [6,1,0,10,9,8,4,11,0,2,3] [13] [] t199350 = true := by
  decide +kernel
def t199349 : CertTree := (.conflictDup 4 6 8 11)
theorem t199349_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,11,13,2,3] [] [] t199349 = true := by
  decide +kernel
def t199348 : CertTree := (.conflictDup 1 4 5 8)
theorem t199348_ok : checkTreeNode 12 85 14 [6,1,13,9,10,8,4,11,0,2,3] [] [] t199348 = true := by
  decide +kernel
def t199347 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199347_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,11,0,2,3] [13] [] t199347 = true := by
  decide +kernel
def t181780 : CertTree := (.branch false t199350 [(2,t199351),(8,t199352)])
theorem t181780_ok : checkTreeNode 12 85 13 [6,1,0,10,9,8,4,11,0,2,3] [] [] t181780 = true := by
  dsimp only [t181780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199350_ok,t199351_ok,t199352_ok]
  decide +kernel
def t181779 : CertTree := (.branch false t199347 [(2,t199348),(8,t199349)])
theorem t181779_ok : checkTreeNode 12 85 13 [6,1,0,9,10,8,4,11,0,2,3] [] [] t181779 = true := by
  dsimp only [t181779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199347_ok,t199348_ok,t199349_ok]
  decide +kernel
def t181778 : CertTree := (.conflictDup 4 6 8 11)
theorem t181778_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,4,11,12,2,3] [] [] t181778 = true := by
  decide +kernel
def t181777 : CertTree := (.conflictDup 1 3 5 7)
theorem t181777_ok : checkTreeNode 12 85 13 [6,1,12,10,8,9,4,11,0,2,3] [] [] t181777 = true := by
  decide +kernel
def t181776 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181776_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,4,11,0,2,3] [12] [] t181776 = true := by
  decide +kernel
def t181775 : CertTree := (.conflictDup 4 7 7 9)
theorem t181775_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,11,12,2,3] [] [] t181775 = true := by
  decide +kernel
def t181774 : CertTree := (.conflictDup 1 3 5 7)
theorem t181774_ok : checkTreeNode 12 85 13 [6,1,12,8,10,9,4,11,0,2,3] [] [] t181774 = true := by
  decide +kernel
def t181773 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181773_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,11,0,2,3] [12] [] t181773 = true := by
  decide +kernel
def t181772 : CertTree := (.conflictDup 6 8 8 11)
theorem t181772_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,4,12,11,2,3] [] [] t181772 = true := by
  decide +kernel
def t181771 : CertTree := (.conflictDup 1 3 8 10)
theorem t181771_ok : checkTreeNode 12 85 13 [6,1,12,8,9,10,4,0,11,2,3] [] [] t181771 = true := by
  decide +kernel
def t181770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181770_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,4,0,11,2,3] [12] [] t181770 = true := by
  decide +kernel
def t151309 : CertTree := (.conflictDup 4 7 7 9)
theorem t151309_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,4,10,11,2,3] [] [] t151309 = true := by
  decide +kernel
def t151308 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e2c518820c2),(556,p 0xe18c4)] [])
theorem t151308_ok : checkTreeNode 12 85 12 [6,1,0,11,9,8,4,10,0,2,3] [] [] t151308 = true := by
  decide +kernel
def t151307 : CertTree := (.conflictDup 1 3 5 7)
theorem t151307_ok : checkTreeNode 12 85 12 [6,1,11,0,9,8,4,10,0,2,3] [] [] t151307 = true := by
  decide +kernel
def t151306 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151306_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,4,10,0,2,3] [11] [] t151306 = true := by
  decide +kernel
def t151305 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t151305_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,0,11,2,3] [] [] t151305 = true := by
  decide +kernel
def t151304 : CertTree := (.advance 5 7 t181780)
theorem t151304_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,11,0,2,3] [] [] t151304 = true := by
  dsimp only [t151304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181780_ok]
  decide +kernel
def t151303 : CertTree := (.conflictDup 1 3 5 7)
theorem t151303_ok : checkTreeNode 12 85 12 [6,1,11,10,9,8,4,0,0,2,3] [] [] t151303 = true := by
  decide +kernel
def t151302 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151302_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,0,0,2,3] [11] [] t151302 = true := by
  decide +kernel
def t151301 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151301_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,10,11,2,3] [] [] t151301 = true := by
  decide +kernel
def t151300 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e2c518820c2),(556,p 0xe18c4)] [])
theorem t151300_ok : checkTreeNode 12 85 12 [6,1,0,9,11,8,4,10,0,2,3] [] [] t151300 = true := by
  decide +kernel
def t151299 : CertTree := (.conflictDup 1 3 5 7)
theorem t151299_ok : checkTreeNode 12 85 12 [6,1,11,9,0,8,4,10,0,2,3] [] [] t151299 = true := by
  decide +kernel
def t151298 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151298_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,10,0,2,3] [11] [] t151298 = true := by
  decide +kernel
def t151297 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t151297_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,0,11,2,3] [] [] t151297 = true := by
  decide +kernel
def t151296 : CertTree := (.advance 5 7 t181779)
theorem t151296_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,11,0,2,3] [] [] t151296 = true := by
  dsimp only [t151296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181779_ok]
  decide +kernel
def t151295 : CertTree := (.conflictDup 1 3 5 7)
theorem t151295_ok : checkTreeNode 12 85 12 [6,1,11,9,10,8,4,0,0,2,3] [] [] t151295 = true := by
  decide +kernel
def t151294 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151294_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,0,0,2,3] [11] [] t151294 = true := by
  decide +kernel
def t151293 : CertTree := (.conflictDup 5 7 8 10)
theorem t151293_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,4,10,11,2,3] [] [] t151293 = true := by
  decide +kernel
def t151292 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e2c518820c2),(556,p 0xe18c4)] [])
theorem t151292_ok : checkTreeNode 12 85 12 [6,1,0,11,8,9,4,10,0,2,3] [] [] t151292 = true := by
  decide +kernel
def t151291 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t151291_ok : checkTreeNode 12 85 12 [6,1,11,0,8,9,4,10,0,2,3] [] [] t151291 = true := by
  decide +kernel
def t151290 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151290_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,4,10,0,2,3] [11] [] t151290 = true := by
  decide +kernel
def t151289 : CertTree := (.conflictDup 5 7 8 10)
theorem t151289_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,0,11,2,3] [] [] t151289 = true := by
  decide +kernel
def t151288 : CertTree := (.branch false t181776 [(2,t181777),(8,t181778)])
theorem t151288_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,11,0,2,3] [] [] t151288 = true := by
  dsimp only [t151288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181776_ok,t181777_ok,t181778_ok]
  decide +kernel
def t151287 : CertTree := (.conflictDup 2 4 4 7)
theorem t151287_ok : checkTreeNode 12 85 12 [6,1,11,10,8,9,4,0,0,2,3] [] [] t151287 = true := by
  decide +kernel
def t151286 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151286_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,0,0,2,3] [11] [] t151286 = true := by
  decide +kernel
def t151285 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t151285_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,0,11,2,3] [] [] t151285 = true := by
  decide +kernel
def t151284 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t151284_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,11,0,2,3] [] [] t151284 = true := by
  decide +kernel
def t151283 : CertTree := (.conflictDup 0 3 4 6)
theorem t151283_ok : checkTreeNode 12 85 12 [6,1,11,9,8,10,4,0,0,2,3] [] [] t151283 = true := by
  decide +kernel
def t151282 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151282_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,0,0,2,3] [11] [] t151282 = true := by
  decide +kernel
def t151281 : CertTree := (.conflictDup 5 7 8 10)
theorem t151281_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,4,10,11,2,3] [] [] t151281 = true := by
  decide +kernel
def t151280 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e2c518820c2),(556,p 0xe18c4)] [])
theorem t151280_ok : checkTreeNode 12 85 12 [6,1,0,8,11,9,4,10,0,2,3] [] [] t151280 = true := by
  decide +kernel
def t151279 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t151279_ok : checkTreeNode 12 85 12 [6,1,11,8,0,9,4,10,0,2,3] [] [] t151279 = true := by
  decide +kernel
def t151278 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151278_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,4,10,0,2,3] [11] [] t151278 = true := by
  decide +kernel
def t151277 : CertTree := (.conflictDup 5 7 8 10)
theorem t151277_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,0,11,2,3] [] [] t151277 = true := by
  decide +kernel
def t151276 : CertTree := (.branch false t181773 [(2,t181774),(8,t181775)])
theorem t151276_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,11,0,2,3] [] [] t151276 = true := by
  dsimp only [t151276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181773_ok,t181774_ok,t181775_ok]
  decide +kernel
def t151275 : CertTree := (.conflictDup 2 4 4 6)
theorem t151275_ok : checkTreeNode 12 85 12 [6,1,11,8,10,9,4,0,0,2,3] [] [] t151275 = true := by
  decide +kernel
def t151274 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151274_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,0,0,2,3] [11] [] t151274 = true := by
  decide +kernel
def t151273 : CertTree := (.branch false t181770 [(2,t181771),(7,t181772)])
theorem t151273_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,0,11,2,3] [] [] t151273 = true := by
  dsimp only [t151273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181770_ok,t181771_ok,t181772_ok]
  decide +kernel
def t151272 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t151272_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,11,0,2,3] [] [] t151272 = true := by
  decide +kernel
def t151271 : CertTree := (.conflictDup 2 4 4 6)
theorem t151271_ok : checkTreeNode 12 85 12 [6,1,11,8,9,10,4,0,0,2,3] [] [] t151271 = true := by
  decide +kernel
def t151270 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151270_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,0,0,2,3] [11] [] t151270 = true := by
  decide +kernel
def t111558 : CertTree := (.conflictDup 5 7 8 10)
theorem t111558_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,0,10,2,3] [] [] t111558 = true := by
  decide +kernel
def t111557 : CertTree := (.branch false t151306 [(2,t151307),(3,t151308),(8,t151309)])
theorem t111557_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,10,0,2,3] [] [] t111557 = true := by
  dsimp only [t111557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151306_ok,t151307_ok,t151308_ok,t151309_ok]
  decide +kernel
def t111556 : CertTree := (.branch false t151302 [(2,t151303),(7,t151304),(8,t151305)])
theorem t111556_ok : checkTreeNode 12 85 11 [6,1,0,10,9,8,4,0,0,2,3] [] [] t111556 = true := by
  dsimp only [t111556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151302_ok,t151303_ok,t151304_ok,t151305_ok]
  decide +kernel
def t111555 : CertTree := (.conflictDup 0 3 4 6)
theorem t111555_ok : checkTreeNode 12 85 11 [6,1,10,0,9,8,4,0,0,2,3] [] [] t111555 = true := by
  decide +kernel
def t111554 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111554_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,0,0,2,3] [10] [] t111554 = true := by
  decide +kernel
def t111553 : CertTree := (.conflictDup 5 7 8 10)
theorem t111553_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,0,10,2,3] [] [] t111553 = true := by
  decide +kernel
def t111552 : CertTree := (.branch false t151298 [(2,t151299),(4,t151300),(8,t151301)])
theorem t111552_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,10,0,2,3] [] [] t111552 = true := by
  dsimp only [t111552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151298_ok,t151299_ok,t151300_ok,t151301_ok]
  decide +kernel
def t111551 : CertTree := (.branch false t151294 [(2,t151295),(7,t151296),(8,t151297)])
theorem t111551_ok : checkTreeNode 12 85 11 [6,1,0,9,10,8,4,0,0,2,3] [] [] t111551 = true := by
  dsimp only [t111551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151294_ok,t151295_ok,t151296_ok,t151297_ok]
  decide +kernel
def t111550 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t111550_ok : checkTreeNode 12 85 11 [6,1,10,9,0,8,4,0,0,2,3] [] [] t111550 = true := by
  decide +kernel
def t111549 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111549_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,0,0,2,3] [10] [] t111549 = true := by
  decide +kernel
def t111548 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t111548_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,0,10,2,3] [] [] t111548 = true := by
  decide +kernel
def t111547 : CertTree := (.branch false t151290 [(2,t151291),(3,t151292),(8,t151293)])
theorem t111547_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,10,0,2,3] [] [] t111547 = true := by
  dsimp only [t111547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151290_ok,t151291_ok,t151292_ok,t151293_ok]
  decide +kernel
def t111546 : CertTree := (.branch false t151286 [(2,t151287),(7,t151288),(8,t151289)])
theorem t111546_ok : checkTreeNode 12 85 11 [6,1,0,10,8,9,4,0,0,2,3] [] [] t111546 = true := by
  dsimp only [t111546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151286_ok,t151287_ok,t151288_ok,t151289_ok]
  decide +kernel
def t111545 : CertTree := (.conflictDup 0 3 4 6)
theorem t111545_ok : checkTreeNode 12 85 11 [6,1,10,0,8,9,4,0,0,2,3] [] [] t111545 = true := by
  decide +kernel
def t111544 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111544_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,0,0,2,3] [10] [] t111544 = true := by
  decide +kernel
def t111543 : CertTree := (.dual 11 [(1,p 0x2e5a0e44731439882c518820c2),(1,p 0x1121071e318a1c318818c2)] [])
theorem t111543_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,0,10,2,3] [] [] t111543 = true := by
  decide +kernel
def t111542 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111542_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,10,0,2,3] [] [] t111542 = true := by
  decide +kernel
def t111541 : CertTree := (.branch false t151282 [(2,t151283),(7,t151284),(8,t151285)])
theorem t111541_ok : checkTreeNode 12 85 11 [6,1,0,9,8,10,4,0,0,2,3] [] [] t111541 = true := by
  dsimp only [t111541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151282_ok,t151283_ok,t151284_ok,t151285_ok]
  decide +kernel
def t111540 : CertTree := (.conflictDup 0 3 3 5)
theorem t111540_ok : checkTreeNode 12 85 11 [6,1,10,9,8,0,4,0,0,2,3] [] [] t111540 = true := by
  decide +kernel
def t111539 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111539_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,0,0,2,3] [10] [] t111539 = true := by
  decide +kernel
def t111538 : CertTree := (.dual 10 [(1,p 0x2e5a0e21061e39482c518820c2),(1,p 0x421014a50e18c4)] [])
theorem t111538_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,0,10,2,3] [] [] t111538 = true := by
  decide +kernel
def t111537 : CertTree := (.branch false t151278 [(2,t151279),(4,t151280),(8,t151281)])
theorem t111537_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,10,0,2,3] [] [] t111537 = true := by
  dsimp only [t111537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151278_ok,t151279_ok,t151280_ok,t151281_ok]
  decide +kernel
def t111536 : CertTree := (.branch false t151274 [(2,t151275),(7,t151276),(8,t151277)])
theorem t111536_ok : checkTreeNode 12 85 11 [6,1,0,8,10,9,4,0,0,2,3] [] [] t111536 = true := by
  dsimp only [t111536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151274_ok,t151275_ok,t151276_ok,t151277_ok]
  decide +kernel
def t111535 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t111535_ok : checkTreeNode 12 85 11 [6,1,10,8,0,9,4,0,0,2,3] [] [] t111535 = true := by
  decide +kernel
def t111534 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111534_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,0,0,2,3] [10] [] t111534 = true := by
  decide +kernel
def t111533 : CertTree := (.dual 11 [(1,p 0x2e5a0e44731439882c518820c2),(1,p 0x1121071e318a1c318818c2)] [])
theorem t111533_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,0,10,2,3] [] [] t111533 = true := by
  decide +kernel
def t111532 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111532_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,10,0,2,3] [] [] t111532 = true := by
  decide +kernel
def t111531 : CertTree := (.branch false t151270 [(2,t151271),(7,t151272),(8,t151273)])
theorem t111531_ok : checkTreeNode 12 85 11 [6,1,0,8,9,10,4,0,0,2,3] [] [] t111531 = true := by
  dsimp only [t111531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151270_ok,t151271_ok,t151272_ok,t151273_ok]
  decide +kernel
def t111530 : CertTree := (.conflictDup 0 3 3 5)
theorem t111530_ok : checkTreeNode 12 85 11 [6,1,10,8,9,0,4,0,0,2,3] [] [] t111530 = true := by
  decide +kernel
def t111529 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111529_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,0,0,2,3] [10] [] t111529 = true := by
  decide +kernel
def t73160 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t73160_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,0,9,2,3] [] [] t73160 = true := by
  decide +kernel
def t73159 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c44f2c518820c2),(1,p 0x1648e18c4)] [])
theorem t73159_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,9,0,2,3] [] [] t73159 = true := by
  decide +kernel
def t73158 : CertTree := (.branch false t111554 [(2,t111555),(3,t111556),(7,t111557),(8,t111558)])
theorem t73158_ok : checkTreeNode 12 85 10 [6,1,0,0,9,8,4,0,0,2,3] [] [] t73158 = true := by
  dsimp only [t73158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111554_ok,t111555_ok,t111556_ok,t111557_ok,t111558_ok]
  decide +kernel
def t73157 : CertTree := (.branch false t111549 [(2,t111550),(4,t111551),(7,t111552),(8,t111553)])
theorem t73157_ok : checkTreeNode 12 85 10 [6,1,0,9,0,8,4,0,0,2,3] [] [] t73157 = true := by
  dsimp only [t73157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111549_ok,t111550_ok,t111551_ok,t111552_ok,t111553_ok]
  decide +kernel
def t73156 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t73156_ok : checkTreeNode 12 85 10 [6,1,9,0,0,8,4,0,0,2,3] [] [] t73156 = true := by
  decide +kernel
def t73155 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t73155_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,0,0,2,3] [9] [] t73155 = true := by
  decide +kernel
def t73154 : CertTree := (.dual 10000 [(769,p 0x5cb41c88e628f2c518820c2),(769,p 0x44841c78c628b1c318818c2),(770,p 0x22420e3c631458e18c4)] [])
theorem t73154_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,0,9,2,3] [] [] t73154 = true := by
  decide +kernel
def t73153 : CertTree := (.dual 9998 [(476,p 0xb96940b49c990628f2c518828c2),(476,p 0xb96940b49c890628f2c518820c2),(953,p 0x12948731848e18c4)] [])
theorem t73153_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,9,0,2,3] [] [] t73153 = true := by
  decide +kernel
def t73152 : CertTree := (.branch false t111544 [(2,t111545),(3,t111546),(7,t111547),(8,t111548)])
theorem t73152_ok : checkTreeNode 12 85 10 [6,1,0,0,8,9,4,0,0,2,3] [] [] t73152 = true := by
  dsimp only [t73152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111544_ok,t111545_ok,t111546_ok,t111547_ok,t111548_ok]
  decide +kernel
def t73151 : CertTree := (.branch false t111539 [(2,t111540),(5,t111541),(7,t111542),(8,t111543)])
theorem t73151_ok : checkTreeNode 12 85 10 [6,1,0,9,8,0,4,0,0,2,3] [] [] t73151 = true := by
  dsimp only [t73151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111539_ok,t111540_ok,t111541_ok,t111542_ok,t111543_ok]
  decide +kernel
def t73150 : CertTree := (.dual 16 [(1,p 0xbae5a0e44831478a41852082902),(1,p 0x5d121071e398a2c420c2104),(2,p 0x2a89083873182108)] [])
theorem t73150_ok : checkTreeNode 12 85 10 [6,1,9,0,8,0,4,0,0,2,3] [] [] t73150 = true := by
  decide +kernel
def t73149 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73149_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,0,0,2,3] [9] [] t73149 = true := by
  decide +kernel
def t73148 : CertTree := (.dual 10000 [(1111,p 0x5cb41c89e39482c518820c2),(556,p 0xf14a50e18c4)] [])
theorem t73148_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,0,9,2,3] [] [] t73148 = true := by
  decide +kernel
def t73147 : CertTree := (.dual 10 [(1,p 0xb96940b49c8a239482c518820c2),(1,p 0x12948f14a50e18c4)] [])
theorem t73147_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,9,0,2,3] [] [] t73147 = true := by
  decide +kernel
def t73146 : CertTree := (.branch false t111534 [(2,t111535),(4,t111536),(7,t111537),(8,t111538)])
theorem t73146_ok : checkTreeNode 12 85 10 [6,1,0,8,0,9,4,0,0,2,3] [] [] t73146 = true := by
  dsimp only [t73146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111534_ok,t111535_ok,t111536_ok,t111537_ok,t111538_ok]
  decide +kernel
def t73145 : CertTree := (.branch false t111529 [(2,t111530),(5,t111531),(7,t111532),(8,t111533)])
theorem t73145_ok : checkTreeNode 12 85 10 [6,1,0,8,9,0,4,0,0,2,3] [] [] t73145 = true := by
  dsimp only [t73145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111529_ok,t111530_ok,t111531_ok,t111532_ok,t111533_ok]
  decide +kernel
def t73144 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t73144_ok : checkTreeNode 12 85 10 [6,1,9,8,0,0,4,0,0,2,3] [] [] t73144 = true := by
  decide +kernel
def t73143 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t73143_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,0,0,2,3] [9] [] t73143 = true := by
  decide +kernel
def t39494 : CertTree := (.dual 2 [(1,p 0x842069648e18c4),(1,p 0x84206962108)] [])
theorem t39494_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,0,8,2,3] [] [] t39494 = true := by
  decide +kernel
def t39493 : CertTree := (.dual 9998 [(357,p 0x172d2816939344f2c518820c2),(357,p 0x172d2816939144f2c518820c2),(357,p 0x172d2816939144d2c518820c2),(715,p 0x79648e18c4)] [])
theorem t39493_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,8,0,2,3] [] [] t39493 = true := by
  decide +kernel
def t39492 : CertTree := (.branch false t73155 [(2,t73156),(3,t73157),(4,t73158),(7,t73159),(8,t73160)])
theorem t39492_ok : checkTreeNode 12 85 9 [6,1,0,0,0,8,4,0,0,2,3] [] [] t39492 = true := by
  dsimp only [t39492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73155_ok,t73156_ok,t73157_ok,t73158_ok,t73159_ok,t73160_ok]
  decide +kernel
def t39491 : CertTree := (.branch false t73149 [(2,t73150),(3,t73151),(5,t73152),(7,t73153),(8,t73154)])
theorem t39491_ok : checkTreeNode 12 85 9 [6,1,0,0,8,0,4,0,0,2,3] [] [] t39491 = true := by
  dsimp only [t39491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73149_ok,t73150_ok,t73151_ok,t73152_ok,t73153_ok,t73154_ok]
  decide +kernel
def t39490 : CertTree := (.branch false t73143 [(2,t73144),(4,t73145),(5,t73146),(7,t73147),(8,t73148)])
theorem t39490_ok : checkTreeNode 12 85 9 [6,1,0,8,0,0,4,0,0,2,3] [] [] t39490 = true := by
  dsimp only [t39490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73143_ok,t73144_ok,t73145_ok,t73146_ok,t73147_ok,t73148_ok]
  decide +kernel
def t39489 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t39489_ok : checkTreeNode 12 85 9 [6,1,8,0,0,0,4,0,0,2,3] [] [] t39489 = true := by
  decide +kernel
def t39488 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t39488_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,0,0,2,3] [8] [] t39488 = true := by
  decide +kernel
def t19608 : CertTree := (.branch false t39488 [(2,t39489),(3,t39490),(4,t39491),(5,t39492),(7,t39493),(8,t39494)])
theorem t19608_ok : checkTreeNode 12 85 8 [6,1,0,0,0,0,4,0,0,2,3] [] [] t19608 = true := by
  dsimp only [t19608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39488_ok,t39489_ok,t39490_ok,t39491_ok,t39492_ok,t39493_ok,t39494_ok]
  decide +kernel
def t9048 : CertTree := (.dual 10 [(1,p 0x1725072279a5883109),(1,p 0x1121071e6963863107),(1,p 0x21081a5884205)] [])
theorem t9048_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,0,6,2,3] [] [] t9048 = true := by
  decide +kernel
def t9047 : CertTree := (.dual 10003 [(455,p 0x2e5a5029272289a58a3109),(454,p 0x2e5a5025272289a58a3109),(455,p 0x2e5a5025272289a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t9047_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,6,0,2,3] [] [] t9047 = true := by
  decide +kernel
def t9046 : CertTree := (.dual 99 [(2,p 0x2eb96838b4188a278e310b),(3,p 0x2eb96838a41889e58a3109),(7,p 0x2e89083884187964883107),(7,p 0x1744841c6923863105),(7,p 0x84205)] [])
theorem t9046_ok : checkTreeNode 12 85 7 [0,1,0,0,0,6,4,0,0,2,3] [] [] t9046 = true := by
  decide +kernel
def t9045 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t9045_ok : checkTreeNode 12 85 7 [0,1,0,0,6,0,4,0,0,2,3] [] [] t9045 = true := by
  decide +kernel
def t9044 : CertTree := (.dual 8 [(1,p 0x2eb9483913c729058a3109),(1,p 0xc6305)] [])
theorem t9044_ok : checkTreeNode 12 85 7 [0,1,0,6,0,0,4,0,0,2,3] [] [] t9044 = true := by
  decide +kernel
def t9043 : CertTree := (.dual 48 [(2,p 0x2eb96839344f18830a410b),(1,p 0x2eb9283913cd1483084109),(2,p 0x2eb9083913cd1083084109),(3,p 0x5d121071e68a4207),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t9043_ok : checkTreeNode 12 85 7 [0,1,6,0,0,0,4,0,0,2,3] [] [] t9043 = true := by
  decide +kernel
def t9042 : CertTree := (.advance 0 2 t19608)
theorem t9042_ok : checkTreeNode 12 85 7 [6,1,0,0,0,0,4,0,0,2,3] [] [] t9042 = true := by
  dsimp only [t9042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19608_ok]
  decide +kernel
def t9041 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t9041_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,0,0,2,3] [6] [] t9041 = true := by
  decide +kernel
def t3417 : CertTree := (.branch false t9041 [(0,t9042),(2,t9043),(3,t9044),(4,t9045),(5,t9046),(7,t9047),(8,t9048)])
theorem t3417_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,4,0,0,2,3] [] [] t3417 = true := by
  dsimp only [t3417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9041_ok,t9042_ok,t9043_ok,t9044_ok,t9045_ok,t9046_ok,t9047_ok,t9048_ok]
  decide +kernel
def t1046 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1046_ok : checkTreeNode 12 85 5 [0,1,0,3,4,0,0,0,0,0,2] [] [] t1046 = true := by
  decide +kernel
def t1045 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a30a510b),(1,p 0x5d75d344f18a40a5189),(2,p 0x2ebae8a278c5209),(3,p 0x2eba289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1045_ok : checkTreeNode 12 85 5 [0,1,4,3,0,0,0,0,0,0,2] [] [] t1045 = true := by
  decide +kernel
def t1043 : CertTree := (.dual 48 [(2,p 0x175d75d344729068a310b),(1,p 0x175d74d13c62905883109),(2,p 0x175d74513c62904883109),(3,p 0x175d144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t1043_ok : checkTreeNode 12 85 5 [0,1,0,3,0,0,0,0,0,0,2] [4] [] t1043 = true := by
  decide +kernel
def t1041 : CertTree := (.dual 10 [(1,p 0x2e9a279a5883109),(1,p 0x2289e6963863107),(1,p 0x2279a5884205),(1,p 0x3)] [])
theorem t1041_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,4,2,3] [] [] t1041 = true := by
  decide +kernel
def t1040 : CertTree := (.dual 8 [(1,p 0x5cb4a0aa289a58a3109),(1,p 0xc6305),(2,p 0x3)] [])
theorem t1040_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,4,0,2,3] [] [] t1040 = true := by
  decide +kernel
def t1039 : CertTree := (.advance 9 11 t3417)
theorem t1039_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,0,0,2,3] [] [] t1039 = true := by
  dsimp only [t1039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3417_ok]
  decide +kernel
end Pure12L85
