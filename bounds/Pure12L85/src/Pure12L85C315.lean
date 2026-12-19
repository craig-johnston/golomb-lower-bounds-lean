import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t140110 : CertTree := (.conflictDup 6 8 8 11)
theorem t140110_ok : checkTreeNode 12 85 12 [1,7,0,4,0,3,6,11,5,10,2] [] [] t140110 = true := by
  decide +kernel
def t140109 : CertTree := (.conflictDup 3 5 8 10)
theorem t140109_ok : checkTreeNode 12 85 12 [1,7,0,4,11,3,6,0,5,10,2] [] [] t140109 = true := by
  decide +kernel
def t140108 : CertTree := (.conflictDup 2 4 8 10)
theorem t140108_ok : checkTreeNode 12 85 12 [1,7,11,4,0,3,6,0,5,10,2] [] [] t140108 = true := by
  decide +kernel
def t140107 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140107_ok : checkTreeNode 12 85 12 [1,7,0,4,0,3,6,0,5,10,2] [11] [] t140107 = true := by
  decide +kernel
def t140106 : CertTree := (.conflictDup 5 7 7 9)
theorem t140106_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,11,9,5,8,2] [] [] t140106 = true := by
  decide +kernel
def t140105 : CertTree := (.conflictDup 3 5 8 11)
theorem t140105_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,0,9,5,8,2] [] [] t140105 = true := by
  decide +kernel
def t140104 : CertTree := (.conflictDup 2 4 8 11)
theorem t140104_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,0,9,5,8,2] [] [] t140104 = true := by
  decide +kernel
def t140103 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140103_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,0,9,5,8,2] [11] [] t140103 = true := by
  decide +kernel
def t140102 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t140102_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,9,11,5,8,2] [] [] t140102 = true := by
  decide +kernel
def t140101 : CertTree := (.conflictDup 3 5 8 11)
theorem t140101_ok : checkTreeNode 12 85 12 [1,6,0,4,11,3,9,0,5,8,2] [] [] t140101 = true := by
  decide +kernel
def t140100 : CertTree := (.conflictDup 2 4 8 11)
theorem t140100_ok : checkTreeNode 12 85 12 [1,6,11,4,0,3,9,0,5,8,2] [] [] t140100 = true := by
  decide +kernel
def t140099 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140099_ok : checkTreeNode 12 85 12 [1,6,0,4,0,3,9,0,5,8,2] [11] [] t140099 = true := by
  decide +kernel
def t101273 : CertTree := (.conflictDup 4 6 9 11)
theorem t101273_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,0,6,5,10,2] [] [] t101273 = true := by
  decide +kernel
def t101272 : CertTree := (.conflictDup 3 6 6 8)
theorem t101272_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,10,6,5,0,2] [] [] t101272 = true := by
  decide +kernel
def t101271 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101271_ok : checkTreeNode 12 85 11 [1,7,10,4,9,3,0,6,5,0,2] [] [] t101271 = true := by
  decide +kernel
def t101270 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101270_ok : checkTreeNode 12 85 11 [1,7,0,4,9,3,0,6,5,0,2] [10] [] t101270 = true := by
  decide +kernel
def t101269 : CertTree := (.branch false t140107 [(2,t140108),(4,t140109),(7,t140110)])
theorem t101269_ok : checkTreeNode 12 85 11 [1,7,0,4,0,3,6,0,5,10,2] [] [] t101269 = true := by
  dsimp only [t101269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140107_ok,t140108_ok,t140109_ok,t140110_ok]
  decide +kernel
def t101268 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101268_ok : checkTreeNode 12 85 11 [1,7,0,4,0,3,6,10,5,0,2] [] [] t101268 = true := by
  decide +kernel
def t101267 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101267_ok : checkTreeNode 12 85 11 [1,7,0,4,10,3,6,0,5,0,2] [] [] t101267 = true := by
  decide +kernel
def t101266 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t101266_ok : checkTreeNode 12 85 11 [1,7,10,4,0,3,6,0,5,0,2] [] [] t101266 = true := by
  decide +kernel
def t101265 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101265_ok : checkTreeNode 12 85 11 [1,7,0,4,0,3,6,0,5,0,2] [10] [] t101265 = true := by
  decide +kernel
def t101264 : CertTree := (.branch false t140103 [(2,t140104),(4,t140105),(6,t140106)])
theorem t101264_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,0,9,5,8,2] [] [] t101264 = true := by
  dsimp only [t101264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140103_ok,t140104_ok,t140105_ok,t140106_ok]
  decide +kernel
def t101263 : CertTree := (.branch false t140099 [(2,t140100),(4,t140101),(7,t140102)])
theorem t101263_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,9,0,5,8,2] [] [] t101263 = true := by
  dsimp only [t101263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140099_ok,t140100_ok,t140101_ok,t140102_ok]
  decide +kernel
def t101262 : CertTree := (.conflictDup 5 7 7 9)
theorem t101262_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,10,8,5,9,2] [] [] t101262 = true := by
  decide +kernel
def t101261 : CertTree := (.conflictDup 3 5 8 10)
theorem t101261_ok : checkTreeNode 12 85 11 [1,6,0,4,10,3,0,8,5,9,2] [] [] t101261 = true := by
  decide +kernel
def t101260 : CertTree := (.conflictDup 1 3 8 11)
theorem t101260_ok : checkTreeNode 12 85 11 [1,6,10,4,0,3,0,8,5,9,2] [] [] t101260 = true := by
  decide +kernel
def t101259 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101259_ok : checkTreeNode 12 85 11 [1,6,0,4,0,3,0,8,5,9,2] [10] [] t101259 = true := by
  decide +kernel
def t101258 : CertTree := (.conflictDup 3 5 9 11)
theorem t101258_ok : checkTreeNode 12 85 11 [1,6,0,4,8,3,0,9,5,10,2] [] [] t101258 = true := by
  decide +kernel
def t101257 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t101257_ok : checkTreeNode 12 85 11 [1,6,0,4,8,3,10,9,5,0,2] [] [] t101257 = true := by
  decide +kernel
def t101256 : CertTree := (.conflictDup 2 4 7 9)
theorem t101256_ok : checkTreeNode 12 85 11 [1,6,10,4,8,3,0,9,5,0,2] [] [] t101256 = true := by
  decide +kernel
def t101255 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101255_ok : checkTreeNode 12 85 11 [1,6,0,4,8,3,0,9,5,0,2] [10] [] t101255 = true := by
  decide +kernel
def t63315 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t63315_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,7,9,5,6,2] [] [] t63315 = true := by
  decide +kernel
def t63314 : CertTree := (.conflictDup 3 5 8 11)
theorem t63314_ok : checkTreeNode 12 85 10 [1,0,0,4,9,3,7,0,5,6,2] [] [] t63314 = true := by
  decide +kernel
def t63313 : CertTree := (.conflictDup 2 4 8 11)
theorem t63313_ok : checkTreeNode 12 85 10 [1,0,9,4,0,3,7,0,5,6,2] [] [] t63313 = true := by
  decide +kernel
def t63312 : CertTree := (.conflictDup 0 2 5 7)
theorem t63312_ok : checkTreeNode 12 85 10 [1,9,0,4,0,3,7,0,5,6,2] [] [] t63312 = true := by
  decide +kernel
def t63311 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t63311_ok : checkTreeNode 12 85 10 [1,0,0,4,0,3,7,0,5,6,2] [9] [] t63311 = true := by
  decide +kernel
def t63310 : CertTree := (.conflictDup 7 9 9 11)
theorem t63310_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,0,6,5,9,2] [] [] t63310 = true := by
  decide +kernel
def t63309 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63309_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,9,6,5,0,2] [] [] t63309 = true := by
  decide +kernel
def t63308 : CertTree := (.branch false t101270 [(2,t101271),(6,t101272),(9,t101273)])
theorem t63308_ok : checkTreeNode 12 85 10 [1,7,0,4,9,3,0,6,5,0,2] [] [] t63308 = true := by
  dsimp only [t63308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101270_ok,t101271_ok,t101272_ok,t101273_ok]
  decide +kernel
def t63307 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63307_ok : checkTreeNode 12 85 10 [1,7,9,4,0,3,0,6,5,0,2] [] [] t63307 = true := by
  decide +kernel
def t63306 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63306_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,0,6,5,0,2] [9] [] t63306 = true := by
  decide +kernel
def t63305 : CertTree := (.branch false t101265 [(2,t101266),(4,t101267),(7,t101268),(9,t101269)])
theorem t63305_ok : checkTreeNode 12 85 10 [1,7,0,4,0,3,6,0,5,0,2] [] [] t63305 = true := by
  dsimp only [t63305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101265_ok,t101266_ok,t101267_ok,t101268_ok,t101269_ok]
  decide +kernel
def t63304 : CertTree := (.advance 9 11 t101264)
theorem t63304_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,9,5,8,2] [] [] t63304 = true := by
  dsimp only [t63304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101264_ok]
  decide +kernel
def t63303 : CertTree := (.advance 9 11 t101263)
theorem t63303_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,9,0,5,8,2] [] [] t63303 = true := by
  dsimp only [t63303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101263_ok]
  decide +kernel
def t63302 : CertTree := (.conflictDup 3 5 8 10)
theorem t63302_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,0,0,5,8,2] [] [] t63302 = true := by
  decide +kernel
def t63301 : CertTree := (.conflictDup 1 3 8 11)
theorem t63301_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,0,0,5,8,2] [] [] t63301 = true := by
  decide +kernel
def t63300 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63300_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,0,5,8,2] [9] [] t63300 = true := by
  decide +kernel
def t63299 : CertTree := (.branch false t101259 [(2,t101260),(4,t101261),(6,t101262)])
theorem t63299_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,8,5,9,2] [] [] t63299 = true := by
  dsimp only [t63299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101259_ok,t101260_ok,t101261_ok,t101262_ok]
  decide +kernel
def t63298 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63298_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,9,8,5,0,2] [] [] t63298 = true := by
  decide +kernel
def t63297 : CertTree := (.conflictDup 3 5 7 9)
theorem t63297_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,0,8,5,0,2] [] [] t63297 = true := by
  decide +kernel
def t63296 : CertTree := (.conflictDup 2 4 7 9)
theorem t63296_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,0,8,5,0,2] [] [] t63296 = true := by
  decide +kernel
def t63295 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63295_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,0,8,5,0,2] [9] [] t63295 = true := by
  decide +kernel
def t63294 : CertTree := (.conflictDup 5 7 9 11)
theorem t63294_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,0,5,9,2] [] [] t63294 = true := by
  decide +kernel
def t63293 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t63293_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,9,5,0,2] [] [] t63293 = true := by
  decide +kernel
def t63292 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t63292_ok : checkTreeNode 12 85 10 [1,6,0,4,9,3,8,0,5,0,2] [] [] t63292 = true := by
  decide +kernel
def t63291 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63291_ok : checkTreeNode 12 85 10 [1,6,9,4,0,3,8,0,5,0,2] [] [] t63291 = true := by
  decide +kernel
def t63290 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63290_ok : checkTreeNode 12 85 10 [1,6,0,4,0,3,8,0,5,0,2] [9] [] t63290 = true := by
  decide +kernel
def t63289 : CertTree := (.conflictDup 4 6 9 11)
theorem t63289_ok : checkTreeNode 12 85 10 [1,6,0,4,8,3,0,0,5,9,2] [] [] t63289 = true := by
  decide +kernel
def t63288 : CertTree := (.branch false t101255 [(2,t101256),(6,t101257),(9,t101258)])
theorem t63288_ok : checkTreeNode 12 85 10 [1,6,0,4,8,3,0,9,5,0,2] [] [] t63288 = true := by
  dsimp only [t63288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101255_ok,t101256_ok,t101257_ok,t101258_ok]
  decide +kernel
def t63287 : CertTree := (.conflictDup 3 5 5 7)
theorem t63287_ok : checkTreeNode 12 85 10 [1,6,0,4,8,3,9,0,5,0,2] [] [] t63287 = true := by
  decide +kernel
def t63286 : CertTree := (.conflictDup 1 3 3 6)
theorem t63286_ok : checkTreeNode 12 85 10 [1,6,9,4,8,3,0,0,5,0,2] [] [] t63286 = true := by
  decide +kernel
def t63285 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63285_ok : checkTreeNode 12 85 10 [1,6,0,4,8,3,0,0,5,0,2] [9] [] t63285 = true := by
  decide +kernel
def t33786 : CertTree := (.branch false t63311 [(1,t63312),(2,t63313),(4,t63314),(7,t63315)])
theorem t33786_ok : checkTreeNode 12 85 9 [1,0,0,4,0,3,7,0,5,6,2] [] [] t33786 = true := by
  dsimp only [t33786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63311_ok,t63312_ok,t63313_ok,t63314_ok,t63315_ok]
  decide +kernel
def t33785 : CertTree := (.branch false t63306 [(2,t63307),(4,t63308),(6,t63309),(9,t63310)])
theorem t33785_ok : checkTreeNode 12 85 9 [1,7,0,4,0,3,0,6,5,0,2] [] [] t33785 = true := by
  dsimp only [t33785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63306_ok,t63307_ok,t63308_ok,t63309_ok,t63310_ok]
  decide +kernel
def t33784 : CertTree := (.advance 5 7 t63305)
theorem t33784_ok : checkTreeNode 12 85 9 [1,7,0,4,0,3,6,0,5,0,2] [] [] t33784 = true := by
  dsimp only [t33784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63305_ok]
  decide +kernel
def t33783 : CertTree := (.branch false t63300 [(2,t63301),(4,t63302),(6,t63303),(7,t63304)])
theorem t33783_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,0,5,8,2] [] [] t33783 = true := by
  dsimp only [t33783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63300_ok,t63301_ok,t63302_ok,t63303_ok,t63304_ok]
  decide +kernel
def t33782 : CertTree := (.branch false t63295 [(2,t63296),(4,t63297),(6,t63298),(9,t63299)])
theorem t33782_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,8,5,0,2] [] [] t33782 = true := by
  dsimp only [t33782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63295_ok,t63296_ok,t63297_ok,t63298_ok,t63299_ok]
  decide +kernel
def t33781 : CertTree := (.branch false t63290 [(2,t63291),(4,t63292),(7,t63293),(9,t63294)])
theorem t33781_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,8,0,5,0,2] [] [] t33781 = true := by
  dsimp only [t33781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63290_ok,t63291_ok,t63292_ok,t63293_ok,t63294_ok]
  decide +kernel
def t33780 : CertTree := (.branch false t63285 [(2,t63286),(6,t63287),(7,t63288),(9,t63289)])
theorem t33780_ok : checkTreeNode 12 85 9 [1,6,0,4,8,3,0,0,5,0,2] [] [] t33780 = true := by
  dsimp only [t33780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63285_ok,t63286_ok,t63287_ok,t63288_ok,t63289_ok]
  decide +kernel
def t33779 : CertTree := (.dual 10000 [(476,p 0x172d492e992730f18a40c51852882942),(476,p 0x2e5a924d320e61e3148),(596,p 0x2e5a924d120e61a2948),(119,p 0x2e5a924cf1ce61a2948),(595,p 0xb96a4933c7398314a)] [])
theorem t33779_ok : checkTreeNode 12 85 9 [1,6,8,4,0,3,0,0,5,0,2] [] [] t33779 = true := by
  decide +kernel
def t33778 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t33778_ok : checkTreeNode 12 85 9 [1,6,0,4,0,3,0,0,5,0,2] [8] [] t33778 = true := by
  decide +kernel
def t17035 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17035_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,7,5,6,2] [] [] t17035 = true := by
  decide +kernel
def t17034 : CertTree := (.advance 9 11 t33786)
theorem t17034_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,7,0,5,6,2] [] [] t17034 = true := by
  dsimp only [t17034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33786_ok]
  decide +kernel
def t17033 : CertTree := (.conflictDup 3 5 8 10)
theorem t17033_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,0,0,5,6,2] [] [] t17033 = true := by
  decide +kernel
def t17032 : CertTree := (.conflictDup 2 4 8 10)
theorem t17032_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,0,0,5,6,2] [] [] t17032 = true := by
  decide +kernel
def t17031 : CertTree := (.conflictDup 0 2 9 11)
theorem t17031_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,0,0,5,6,2] [] [] t17031 = true := by
  decide +kernel
def t17030 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t17030_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,0,5,6,2] [7] [] t17030 = true := by
  decide +kernel
def t17029 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17029_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,6,5,7,2] [] [] t17029 = true := by
  decide +kernel
def t17028 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17028_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,7,6,5,0,2] [] [] t17028 = true := by
  decide +kernel
def t17027 : CertTree := (.conflictDup 3 5 7 9)
theorem t17027_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,0,6,5,0,2] [] [] t17027 = true := by
  decide +kernel
def t17026 : CertTree := (.conflictDup 2 4 7 9)
theorem t17026_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,0,6,5,0,2] [] [] t17026 = true := by
  decide +kernel
def t17025 : CertTree := (.advance 0 2 t33785)
theorem t17025_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,0,6,5,0,2] [] [] t17025 = true := by
  dsimp only [t17025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33785_ok]
  decide +kernel
def t17024 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17024_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,0,6,5,0,2] [7] [] t17024 = true := by
  decide +kernel
def t17023 : CertTree := (.conflictDup 5 7 9 11)
theorem t17023_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,6,0,5,7,2] [] [] t17023 = true := by
  decide +kernel
def t17022 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17022_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,6,7,5,0,2] [] [] t17022 = true := by
  decide +kernel
def t17021 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17021_ok : checkTreeNode 12 85 8 [1,0,0,4,7,3,6,0,5,0,2] [] [] t17021 = true := by
  decide +kernel
def t17020 : CertTree := (.dual 10002 [(1087,p 0x172d492e4a0e25061e394818a3122082),(435,p 0x5cb524990838d14a4122082),(435,p 0x172d490a1082)] [])
theorem t17020_ok : checkTreeNode 12 85 8 [1,0,7,4,0,3,6,0,5,0,2] [] [] t17020 = true := by
  decide +kernel
def t17019 : CertTree := (.advance 0 2 t33784)
theorem t17019_ok : checkTreeNode 12 85 8 [1,7,0,4,0,3,6,0,5,0,2] [] [] t17019 = true := by
  dsimp only [t17019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33784_ok]
  decide +kernel
def t17018 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17018_ok : checkTreeNode 12 85 8 [1,0,0,4,0,3,6,0,5,0,2] [7] [] t17018 = true := by
  decide +kernel
def t17017 : CertTree := (.branch false t33778 [(2,t33779),(4,t33780),(6,t33781),(7,t33782),(9,t33783)])
theorem t17017_ok : checkTreeNode 12 85 8 [1,6,0,4,0,3,0,0,5,0,2] [] [] t17017 = true := by
  dsimp only [t17017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33778_ok,t33779_ok,t33780_ok,t33781_ok,t33782_ok,t33783_ok]
  decide +kernel
def t7898 : CertTree := (.branch false t17030 [(1,t17031),(2,t17032),(4,t17033),(6,t17034),(7,t17035)])
theorem t7898_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,5,6,2] [] [] t7898 = true := by
  dsimp only [t7898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17030_ok,t17031_ok,t17032_ok,t17033_ok,t17034_ok,t17035_ok]
  decide +kernel
def t7897 : CertTree := (.branch false t17024 [(1,t17025),(2,t17026),(4,t17027),(6,t17028),(9,t17029)])
theorem t7897_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,6,5,0,2] [] [] t7897 = true := by
  dsimp only [t7897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17024_ok,t17025_ok,t17026_ok,t17027_ok,t17028_ok,t17029_ok]
  decide +kernel
def t7896 : CertTree := (.branch false t17018 [(1,t17019),(2,t17020),(4,t17021),(7,t17022),(9,t17023)])
theorem t7896_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,6,0,5,0,2] [] [] t7896 = true := by
  dsimp only [t7896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17018_ok,t17019_ok,t17020_ok,t17021_ok,t17022_ok,t17023_ok]
  decide +kernel
def t7895 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7895_ok : checkTreeNode 12 85 7 [1,0,0,4,6,3,0,0,5,0,2] [] [] t7895 = true := by
  decide +kernel
def t7894 : CertTree := (.dual 10000 [(682,p 0x2e5a925d324e61e394818a3122082),(454,p 0x2e5a925d324e61e314818a3122082),(455,p 0x172d492678e730d14a4122082),(227,p 0xb96a48f1ce60a1082)] [])
theorem t7894_ok : checkTreeNode 12 85 7 [1,0,6,4,0,3,0,0,5,0,2] [] [] t7894 = true := by
  decide +kernel
def t7893 : CertTree := (.advance 0 2 t17017)
theorem t7893_ok : checkTreeNode 12 85 7 [1,6,0,4,0,3,0,0,5,0,2] [] [] t7893 = true := by
  dsimp only [t7893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17017_ok]
  decide +kernel
def t7892 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7892_ok : checkTreeNode 12 85 7 [1,0,0,4,0,3,0,0,5,0,2] [6] [] t7892 = true := by
  decide +kernel
def t3025 : CertTree := (.branch false t7892 [(1,t7893),(2,t7894),(4,t7895),(6,t7896),(7,t7897),(9,t7898)])
theorem t3025_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,5,0,2] [] [] t3025 = true := by
  dsimp only [t3025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7892_ok,t7893_ok,t7894_ok,t7895_ok,t7896_ok,t7897_ok,t7898_ok]
  decide +kernel
end Pure12L85
