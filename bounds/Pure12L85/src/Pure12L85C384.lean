import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t107378 : CertTree := (.conflictDup 6 8 8 11)
theorem t107378_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,8,10,7,5,6] [] [] t107378 = true := by
  decide +kernel
def t107377 : CertTree := (.conflictDup 5 7 8 11)
theorem t107377_ok : checkTreeNode 12 85 11 [2,1,0,9,4,10,8,0,7,5,6] [] [] t107377 = true := by
  decide +kernel
def t107376 : CertTree := (.conflictDup 1 3 9 11)
theorem t107376_ok : checkTreeNode 12 85 11 [2,1,10,9,4,0,8,0,7,5,6] [] [] t107376 = true := by
  decide +kernel
def t107375 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107375_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,8,0,7,5,6] [10] [] t107375 = true := by
  decide +kernel
def t107374 : CertTree := (.conflictDup 4 7 8 11)
theorem t107374_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,7,10,5,6] [] [] t107374 = true := by
  decide +kernel
def t107373 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e2c518820c2),(454,p 0x5cb4a04a4e2c518820c2),(455,p 0x5cb4a04a4e24418820c2)] [])
theorem t107373_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,8,7,0,5,6] [] [] t107373 = true := by
  decide +kernel
def t107372 : CertTree := (.conflictDup 1 3 9 11)
theorem t107372_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,8,7,0,5,6] [] [] t107372 = true := by
  decide +kernel
def t107371 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107371_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,7,0,5,6] [10] [] t107371 = true := by
  decide +kernel
def t107370 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107370_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,10,7,9,5,6] [] [] t107370 = true := by
  decide +kernel
def t107369 : CertTree := (.conflictDup 3 5 8 10)
theorem t107369_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,0,7,9,5,6] [] [] t107369 = true := by
  decide +kernel
def t107368 : CertTree := (.conflictDup 1 3 9 11)
theorem t107368_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,0,7,9,5,6] [] [] t107368 = true := by
  decide +kernel
def t107367 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107367_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,0,7,9,5,6] [10] [] t107367 = true := by
  decide +kernel
def t107366 : CertTree := (.conflictDup 4 7 8 11)
theorem t107366_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,9,7,10,5,6] [] [] t107366 = true := by
  decide +kernel
def t107365 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e2c518828c2),(417,p 0x5cb4a0524e24418820c2)] [])
theorem t107365_ok : checkTreeNode 12 85 11 [2,1,0,10,4,8,9,7,0,5,6] [] [] t107365 = true := by
  decide +kernel
def t107364 : CertTree := (.conflictDup 1 3 9 11)
theorem t107364_ok : checkTreeNode 12 85 11 [2,1,10,0,4,8,9,7,0,5,6] [] [] t107364 = true := by
  decide +kernel
def t107363 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107363_ok : checkTreeNode 12 85 11 [2,1,0,0,4,8,9,7,0,5,6] [10] [] t107363 = true := by
  decide +kernel
def t69440 : CertTree := (.dual 10002 [(333,p 0x1524e622394824418820c2),(1334,p 0x1120e61e314824418820c2)] [])
theorem t69440_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,9,5,7,6] [] [] t69440 = true := by
  decide +kernel
def t69439 : CertTree := (.conflictDup 5 7 9 11)
theorem t69439_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,0,5,7,6] [] [] t69439 = true := by
  decide +kernel
def t69438 : CertTree := (.conflictDup 4 6 9 11)
theorem t69438_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,0,5,7,6] [] [] t69438 = true := by
  decide +kernel
def t69437 : CertTree := (.conflictDup 1 4 8 11)
theorem t69437_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,0,5,7,6] [] [] t69437 = true := by
  decide +kernel
def t69436 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69436_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,0,5,7,6] [9] [] t69436 = true := by
  decide +kernel
def t69290 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69290_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,9,7,5,6] [] [] t69290 = true := by
  decide +kernel
def t69289 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t69289_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,0,7,5,6] [] [] t69289 = true := by
  decide +kernel
def t69288 : CertTree := (.branch false t107375 [(2,t107376),(5,t107377),(7,t107378)])
theorem t69288_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,0,7,5,6] [] [] t69288 = true := by
  dsimp only [t69288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107375_ok,t107376_ok,t107377_ok,t107378_ok]
  decide +kernel
def t69287 : CertTree := (.conflictDup 0 3 8 10)
theorem t69287_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,0,7,5,6] [] [] t69287 = true := by
  decide +kernel
def t69286 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69286_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,0,7,5,6] [9] [] t69286 = true := by
  decide +kernel
def t69285 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69285_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,9,7,8,5,6] [] [] t69285 = true := by
  decide +kernel
def t69284 : CertTree := (.conflictDup 4 6 8 10)
theorem t69284_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,0,7,8,5,6] [] [] t69284 = true := by
  decide +kernel
def t69283 : CertTree := (.conflictDup 3 5 8 10)
theorem t69283_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,0,7,8,5,6] [] [] t69283 = true := by
  decide +kernel
def t69282 : CertTree := (.dual 10000 [(833,p 0x1544831468a41852082902),(417,p 0x1544831468841842082102),(1250,p 0x318c)] [])
theorem t69282_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,0,7,8,5,6] [] [] t69282 = true := by
  decide +kernel
def t69281 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69281_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,0,7,8,5,6] [9] [] t69281 = true := by
  decide +kernel
def t69280 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69280_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,7,9,5,6] [] [] t69280 = true := by
  decide +kernel
def t69279 : CertTree := (.branch false t107371 [(2,t107372),(3,t107373),(8,t107374)])
theorem t69279_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,7,0,5,6] [] [] t69279 = true := by
  dsimp only [t69279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107371_ok,t107372_ok,t107373_ok,t107374_ok]
  decide +kernel
def t69278 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69278_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,7,0,5,6] [] [] t69278 = true := by
  decide +kernel
def t69277 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831468a41852082902),(417,p 0x5cb4a0524e44831468841842082102),(1250,p 0x318c)] [])
theorem t69277_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,7,0,5,6] [] [] t69277 = true := by
  decide +kernel
def t69276 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69276_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,7,0,5,6] [9] [] t69276 = true := by
  decide +kernel
def t69275 : CertTree := (.branch false t107367 [(2,t107368),(3,t107369),(6,t107370)])
theorem t69275_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,9,5,6] [] [] t69275 = true := by
  dsimp only [t69275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107367_ok,t107368_ok,t107369_ok,t107370_ok]
  decide +kernel
def t69274 : CertTree := (.branch false t107363 [(2,t107364),(3,t107365),(8,t107366)])
theorem t69274_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,9,7,0,5,6] [] [] t69274 = true := by
  dsimp only [t69274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107363_ok,t107364_ok,t107365_ok,t107366_ok]
  decide +kernel
def t69273 : CertTree := (.dual 9 [(1,p 0x5cb4a0a90730839439c82c518828c2)] [])
theorem t69273_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,0,7,0,5,6] [] [] t69273 = true := by
  decide +kernel
def t69272 : CertTree := (.conflictDup 0 3 4 6)
theorem t69272_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,0,7,0,5,6] [] [] t69272 = true := by
  decide +kernel
def t69271 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69271_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,0,7,0,5,6] [9] [] t69271 = true := by
  decide +kernel
def t69270 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69270_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,9,8,5,6] [] [] t69270 = true := by
  decide +kernel
def t69269 : CertTree := (.conflictDup 4 6 8 10)
theorem t69269_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,7,0,8,5,6] [] [] t69269 = true := by
  decide +kernel
def t69268 : CertTree := (.conflictDup 3 5 8 10)
theorem t69268_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,7,0,8,5,6] [] [] t69268 = true := by
  decide +kernel
def t69267 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t69267_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,7,0,8,5,6] [] [] t69267 = true := by
  decide +kernel
def t69266 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69266_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,0,8,5,6] [9] [] t69266 = true := by
  decide +kernel
def t69265 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69265_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,8,9,5,6] [] [] t69265 = true := by
  decide +kernel
def t69264 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t69264_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,7,8,0,5,6] [] [] t69264 = true := by
  decide +kernel
def t69263 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69263_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,7,8,0,5,6] [] [] t69263 = true := by
  decide +kernel
def t69262 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831468a41852082902),(417,p 0x5cb4a0524e44831468841842082102),(1250,p 0x318c)] [])
theorem t69262_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,7,8,0,5,6] [] [] t69262 = true := by
  decide +kernel
def t69261 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69261_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,7,8,0,5,6] [9] [] t69261 = true := by
  decide +kernel
def t69260 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t69260_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,0,9,5,6] [] [] t69260 = true := by
  decide +kernel
def t69259 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69259_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,9,0,5,6] [] [] t69259 = true := by
  decide +kernel
def t69258 : CertTree := (.dual 10006 [(556,p 0x5d72d07148309414420834618830c2),(1111,p 0xba2420e1c318818c2)] [])
theorem t69258_ok : checkTreeNode 12 85 10 [2,1,0,9,4,8,7,0,0,5,6] [] [] t69258 = true := by
  decide +kernel
def t69257 : CertTree := (.conflictDup 0 3 4 6)
theorem t69257_ok : checkTreeNode 12 85 10 [2,1,9,0,4,8,7,0,0,5,6] [] [] t69257 = true := by
  decide +kernel
def t69256 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t69256_ok : checkTreeNode 12 85 10 [2,1,0,0,4,8,7,0,0,5,6] [9] [] t69256 = true := by
  decide +kernel
def t69255 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69255_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,9,5,7,6] [] [] t69255 = true := by
  decide +kernel
def t69254 : CertTree := (.conflictDup 4 6 9 11)
theorem t69254_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,0,5,7,6] [] [] t69254 = true := by
  decide +kernel
def t69253 : CertTree := (.conflictDup 3 5 9 11)
theorem t69253_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,0,5,7,6] [] [] t69253 = true := by
  decide +kernel
def t69252 : CertTree := (.conflictDup 0 3 8 10)
theorem t69252_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,0,5,7,6] [] [] t69252 = true := by
  decide +kernel
def t69251 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69251_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,0,5,7,6] [9] [] t69251 = true := by
  decide +kernel
def t37179 : CertTree := (.conflictDup 7 9 9 11)
theorem t37179_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,8,5,7,6] [] [] t37179 = true := by
  decide +kernel
def t37178 : CertTree := (.conflictDup 5 7 8 10)
theorem t37178_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,0,5,7,6] [] [] t37178 = true := by
  decide +kernel
def t37177 : CertTree := (.conflictDup 4 6 8 10)
theorem t37177_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,0,5,7,6] [] [] t37177 = true := by
  decide +kernel
def t37176 : CertTree := (.branch false t69436 [(2,t69437),(4,t69438),(6,t69439),(7,t69440)])
theorem t37176_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,0,5,7,6] [] [] t37176 = true := by
  dsimp only [t37176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69436_ok,t69437_ok,t69438_ok,t69439_ok,t69440_ok]
  decide +kernel
def t37175 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t37175_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,0,5,7,6] [] [] t37175 = true := by
  decide +kernel
def t37174 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37174_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,0,5,7,6] [8] [] t37174 = true := by
  decide +kernel
def t37083 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t37083_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,8,7,5,6] [] [] t37083 = true := by
  decide +kernel
def t37082 : CertTree := (.branch false t69286 [(2,t69287),(3,t69288),(5,t69289),(7,t69290)])
theorem t37082_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,0,7,5,6] [] [] t37082 = true := by
  dsimp only [t37082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69286_ok,t69287_ok,t69288_ok,t69289_ok,t69290_ok]
  decide +kernel
def t37081 : CertTree := (.conflictDup 4 6 8 10)
theorem t37081_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,0,7,5,6] [] [] t37081 = true := by
  decide +kernel
def t37080 : CertTree := (.conflictDup 3 5 8 10)
theorem t37080_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,0,7,5,6] [] [] t37080 = true := by
  decide +kernel
def t37079 : CertTree := (.conflictDup 0 3 9 11)
theorem t37079_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,0,7,5,6] [] [] t37079 = true := by
  decide +kernel
def t37078 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37078_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,0,7,5,6] [8] [] t37078 = true := by
  decide +kernel
def t37077 : CertTree := (.branch false t69281 [(2,t69282),(3,t69283),(5,t69284),(6,t69285)])
theorem t37077_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,8,5,6] [] [] t37077 = true := by
  dsimp only [t37077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69281_ok,t69282_ok,t69283_ok,t69284_ok,t69285_ok]
  decide +kernel
def t37076 : CertTree := (.branch false t69276 [(2,t69277),(3,t69278),(5,t69279),(8,t69280)])
theorem t37076_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,7,0,5,6] [] [] t37076 = true := by
  dsimp only [t37076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69276_ok,t69277_ok,t69278_ok,t69279_ok,t69280_ok]
  decide +kernel
def t37075 : CertTree := (.branch false t69271 [(2,t69272),(3,t69273),(6,t69274),(8,t69275)])
theorem t37075_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,7,0,5,6] [] [] t37075 = true := by
  dsimp only [t37075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69271_ok,t69272_ok,t69273_ok,t69274_ok,t69275_ok]
  decide +kernel
def t37074 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37074_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,7,0,5,6] [] [] t37074 = true := by
  decide +kernel
def t37073 : CertTree := (.conflictDup 0 3 9 11)
theorem t37073_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,7,0,5,6] [] [] t37073 = true := by
  decide +kernel
def t37072 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37072_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,7,0,5,6] [8] [] t37072 = true := by
  decide +kernel
def t37071 : CertTree := (.branch false t69266 [(2,t69267),(3,t69268),(5,t69269),(7,t69270)])
theorem t37071_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,8,5,6] [] [] t37071 = true := by
  dsimp only [t37071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69266_ok,t69267_ok,t69268_ok,t69269_ok,t69270_ok]
  decide +kernel
def t37070 : CertTree := (.branch false t69261 [(2,t69262),(3,t69263),(5,t69264),(8,t69265)])
theorem t37070_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,8,0,5,6] [] [] t37070 = true := by
  dsimp only [t37070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69261_ok,t69262_ok,t69263_ok,t69264_ok,t69265_ok]
  decide +kernel
def t37069 : CertTree := (.branch false t69256 [(2,t69257),(3,t69258),(7,t69259),(8,t69260)])
theorem t37069_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,7,0,0,5,6] [] [] t37069 = true := by
  dsimp only [t37069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69256_ok,t69257_ok,t69258_ok,t69259_ok,t69260_ok]
  decide +kernel
def t37068 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37068_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,7,0,0,5,6] [] [] t37068 = true := by
  decide +kernel
def t37067 : CertTree := (.conflictDup 0 3 9 11)
theorem t37067_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,7,0,0,5,6] [] [] t37067 = true := by
  decide +kernel
def t37066 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37066_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,7,0,0,5,6] [8] [] t37066 = true := by
  decide +kernel
def t37065 : CertTree := (.conflictDup 7 9 9 11)
theorem t37065_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,8,5,7,6] [] [] t37065 = true := by
  decide +kernel
def t37064 : CertTree := (.branch false t69251 [(2,t69252),(3,t69253),(5,t69254),(7,t69255)])
theorem t37064_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,0,5,7,6] [] [] t37064 = true := by
  dsimp only [t37064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69251_ok,t69252_ok,t69253_ok,t69254_ok,t69255_ok]
  decide +kernel
def t37063 : CertTree := (.conflictDup 4 6 8 10)
theorem t37063_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,0,5,7,6] [] [] t37063 = true := by
  decide +kernel
def t37062 : CertTree := (.conflictDup 3 5 8 10)
theorem t37062_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,0,5,7,6] [] [] t37062 = true := by
  decide +kernel
def t37061 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t37061_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,0,5,7,6] [] [] t37061 = true := by
  decide +kernel
def t37060 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37060_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,0,5,7,6] [8] [] t37060 = true := by
  decide +kernel
def t18713 : CertTree := (.branch false t37174 [(2,t37175),(3,t37176),(4,t37177),(6,t37178),(7,t37179)])
theorem t18713_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,5,7,6] [] [] t18713 = true := by
  dsimp only [t18713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37174_ok,t37175_ok,t37176_ok,t37177_ok,t37178_ok,t37179_ok]
  decide +kernel
def t18712 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t18712_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,7,5,0,6] [] [] t18712 = true := by
  decide +kernel
def t18711 : CertTree := (.dual 33 [(1,p 0x2e5a925cb41c520c4cf34618830c2),(3,p 0x2e5a9254941c420c3cd24418820c2),(1,p 0x5cb5244a103cb1c318818c2)] [])
theorem t18711_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,7,0,5,0,6] [] [] t18711 = true := by
  decide +kernel
def t18710 : CertTree := (.dual 10003 [(233,p 0x2e5a925d728e612728f34618830c2),(232,p 0x2e5a925d728e612728f34618828c2),(233,p 0x2e5a925d524e612728f34618828c2),(697,p 0x172d492678e730b1c318818c2)] [])
theorem t18710_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,0,0,5,0,6] [] [] t18710 = true := by
  decide +kernel
def t18709 : CertTree := (.dual 84 [(1,p 0x2e5a925d72ce626414834618830c2),(3,p 0x2e5a925d528e622394834618830c2),(6,p 0x2e5a9255320e61e314824418820c2)] [])
theorem t18709_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,0,0,5,0,6] [] [] t18709 = true := by
  decide +kernel
def t18708 : CertTree := (.dual 10001 [(1667,p 0x2e5a924d11ce61a58841842082102),(833,p 0xb96a4933c73986922106),(3333,p 0x44739c294a)] [])
theorem t18708_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,0,0,5,0,6] [] [] t18708 = true := by
  decide +kernel
def t18707 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t18707_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,5,0,6] [7] [] t18707 = true := by
  decide +kernel
def t18671 : CertTree := (.branch false t37078 [(2,t37079),(3,t37080),(5,t37081),(6,t37082),(7,t37083)])
theorem t18671_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,7,5,6] [] [] t18671 = true := by
  dsimp only [t18671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37078_ok,t37079_ok,t37080_ok,t37081_ok,t37082_ok,t37083_ok]
  decide +kernel
def t18670 : CertTree := (.branch false t37072 [(2,t37073),(3,t37074),(5,t37075),(6,t37076),(8,t37077)])
theorem t18670_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,7,0,5,6] [] [] t18670 = true := by
  dsimp only [t18670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37072_ok,t37073_ok,t37074_ok,t37075_ok,t37076_ok,t37077_ok]
  decide +kernel
def t18669 : CertTree := (.branch false t37066 [(2,t37067),(3,t37068),(5,t37069),(7,t37070),(8,t37071)])
theorem t18669_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,7,0,0,5,6] [] [] t18669 = true := by
  dsimp only [t18669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37066_ok,t37067_ok,t37068_ok,t37069_ok,t37070_ok,t37071_ok]
  decide +kernel
def t18668 : CertTree := (.conflictDup 4 6 9 11)
theorem t18668_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,0,0,0,5,6] [] [] t18668 = true := by
  decide +kernel
def t18667 : CertTree := (.conflictDup 3 5 9 11)
theorem t18667_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,0,0,0,5,6] [] [] t18667 = true := by
  decide +kernel
def t18666 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t18666_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,0,0,0,5,6] [] [] t18666 = true := by
  decide +kernel
def t18665 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t18665_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,0,5,6] [7] [] t18665 = true := by
  decide +kernel
def t18664 : CertTree := (.branch false t37060 [(2,t37061),(3,t37062),(5,t37063),(6,t37064),(7,t37065)])
theorem t18664_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,5,7,6] [] [] t18664 = true := by
  dsimp only [t18664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37060_ok,t37061_ok,t37062_ok,t37063_ok,t37064_ok,t37065_ok]
  decide +kernel
def t18663 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482a890628d2c518828c2),(417,p 0x2e5a922d482a890628d24418820c2),(1250,p 0xa528318c)] [])
theorem t18663_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,7,5,0,6] [] [] t18663 = true := by
  decide +kernel
def t18662 : CertTree := (.dual 10001 [(702,p 0x2e5a925ca41c990628f2c518828c2),(175,p 0x2e5a9254941c78e628d2c518828c2),(702,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t18662_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,7,0,5,0,6] [] [] t18662 = true := by
  decide +kernel
def t18661 : CertTree := (.dual 10003 [(233,p 0x2e5a925d728e612728f34618830c2),(232,p 0x2e5a925d728e612728f34618828c2),(233,p 0x2e5a925d524e612728f34618828c2),(697,p 0x172d492678e730b1c318818c2)] [])
theorem t18661_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,0,0,5,0,6] [] [] t18661 = true := by
  decide +kernel
def t18660 : CertTree := (.dual 9999 [(270,p 0x2e5a925d74c8314398834518828c2),(811,p 0x2e5a925d344731439882c518828c2),(1351,p 0xb52889e318c),(271,p 0xa528318c)] [])
theorem t18660_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,0,0,5,0,6] [] [] t18660 = true := by
  decide +kernel
def t18659 : CertTree := (.dual 20 [(1,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e529244f3463142108)] [])
theorem t18659_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,0,0,5,0,6] [] [] t18659 = true := by
  decide +kernel
def t18658 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t18658_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,0,5,0,6] [7] [] t18658 = true := by
  decide +kernel
def t8707 : CertTree := (.branch false t18707 [(2,t18708),(3,t18709),(4,t18710),(6,t18711),(7,t18712),(9,t18713)])
theorem t8707_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,5,0,6] [] [] t8707 = true := by
  dsimp only [t8707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18707_ok,t18708_ok,t18709_ok,t18710_ok,t18711_ok,t18712_ok,t18713_ok]
  decide +kernel
def t8706 : CertTree := (.dual 9997 [(444,p 0xb96b50b5a4bae51cc4cf34618830c2),(223,p 0xb96b50b5a4ba641cc3cd24418820c2),(222,p 0xb96b50b5a4aa641cc3cd24418820c2),(222,p 0xb96b50b5a4aa241cc3cd24418820c2),(222,p 0xb96b50b5a489e39cc3491c318818c2)] [])
theorem t8706_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,5,6,0] [] [] t8706 = true := by
  decide +kernel
def t8705 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e49cc44f34518828c2),(1,p 0xbae5a922d482641cc3cd2c418820c2),(2,p 0xbae5a922d482241cc3cd24418820c2),(3,p 0x5d72d492239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t8705_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,6,5,0,0] [] [] t8705 = true := by
  decide +kernel
def t8704 : CertTree := (.dual 10002 [(465,p 0xbae5a925cb41c5a0c4cf34618828c2),(233,p 0xbae5a925ca41c4a0c3cd24418820c2),(465,p 0x5d72d4926420e3cd24418820c2),(232,p 0xbae52923491c318818c2),(1163,p 0x2e5294)] [])
theorem t8704_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,6,0,5,0,0] [] [] t8704 = true := by
  decide +kernel
def t8703 : CertTree := (.dual 10003 [(370,p 0xbae5a925d72ce614728f34618830c2),(371,p 0xbae5a925d524e610728f34618830c2),(370,p 0x5d72d492678e73091c318818c2),(1852,p 0x2e5294)] [])
theorem t8703_ok : checkTreeNode 12 85 7 [2,1,0,0,6,4,0,0,5,0,0] [] [] t8703 = true := by
  decide +kernel
def t8702 : CertTree := (.dual 8 [(1,p 0xbae5a925d520e61e39482c518820c2),(1,p 0x2e5294),(3,p 0x5ad6)] [])
theorem t8702_ok : checkTreeNode 12 85 7 [2,1,0,6,0,4,0,0,5,0,0] [] [] t8702 = true := by
  decide +kernel
def t8701 : CertTree := (.dual 48 [(2,p 0xbae5a925d724e62278c41852082902),(1,p 0xbae5a925d320e61e68a41842082102),(2,p 0xbae5a925d120e61e68841842082102),(3,p 0xbae5a924511ce61a2908),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t8701_ok : checkTreeNode 12 85 7 [2,1,6,0,0,4,0,0,5,0,0] [] [] t8701 = true := by
  decide +kernel
def t8700 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t8700_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,5,0,0] [6] [] t8700 = true := by
  decide +kernel
def t8691 : CertTree := (.branch false t18665 [(2,t18666),(3,t18667),(5,t18668),(6,t18669),(7,t18670),(8,t18671)])
theorem t8691_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,0,5,6] [] [] t8691 = true := by
  dsimp only [t8691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18665_ok,t18666_ok,t18667_ok,t18668_ok,t18669_ok,t18670_ok,t18671_ok]
  decide +kernel
def t8690 : CertTree := (.dual 9996 [(256,p 0xb96b50b5a4baea92628f34618830c2),(513,p 0xb96b50b5a4baa890628f2c518828c2),(513,p 0xb96b50b5a49a278c628b1c318818c2),(256,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t8690_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,6,5,0] [] [] t8690 = true := by
  decide +kernel
def t8689 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t8689_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,6,0,5,0] [] [] t8689 = true := by
  decide +kernel
def t8688 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t8688_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,6,0,0,5,0] [] [] t8688 = true := by
  decide +kernel
def t8687 : CertTree := (.dual 10003 [(167,p 0xb96b5175d728e614728f34618830c2),(500,p 0xb96b5175d524e610728f34618830c2),(666,p 0xb96b5175511ce60e728b1c318818c2)] [])
theorem t8687_ok : checkTreeNode 12 85 7 [2,1,0,0,4,6,0,0,0,5,0] [] [] t8687 = true := by
  decide +kernel
def t8686 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t8686_ok : checkTreeNode 12 85 7 [2,1,0,6,4,0,0,0,0,5,0] [] [] t8686 = true := by
  decide +kernel
def t8685 : CertTree := (.dual 10003 [(213,p 0xb96b5175d74c831478c41852082902),(532,p 0xb96b5175d544731468a41852082902),(1808,p 0xb96b51544f3463142108),(1064,p 0xb96b5113c63182108),(532,p 0x172d6a2239ce)] [])
theorem t8685_ok : checkTreeNode 12 85 7 [2,1,6,0,4,0,0,0,0,5,0] [] [] t8685 = true := by
  decide +kernel
def t8684 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t8684_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,0,5,0] [6] [] t8684 = true := by
  decide +kernel
def t8683 : CertTree := (.branch false t18658 [(2,t18659),(3,t18660),(5,t18661),(6,t18662),(7,t18663),(9,t18664)])
theorem t8683_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,5,0,6] [] [] t8683 = true := by
  dsimp only [t8683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18658_ok,t18659_ok,t18660_ok,t18661_ok,t18662_ok,t18663_ok,t18664_ok]
  decide +kernel
def t8682 : CertTree := (.dual 13 [(1,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t8682_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,5,6,0] [] [] t8682 = true := by
  decide +kernel
def t8681 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e990628f34518828c2),(1,p 0xbae5a922d482688e628d2c418820c2),(2,p 0xbae5a922d482288e628d24418820c2),(3,p 0x5d72d492278c628b1c318818c2),(1,p 0x2e5a943c63182108),(15,p 0x5ad6)] [])
theorem t8681_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,6,5,0,0] [] [] t8681 = true := by
  decide +kernel
def t8680 : CertTree := (.dual 13 [(1,p 0xbae5a925cb41c990628f34518828c2),(1,p 0xbae5a9244841c78c628b1c318818c2)] [])
theorem t8680_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,6,0,5,0,0] [] [] t8680 = true := by
  decide +kernel
def t8679 : CertTree := (.dual 9998 [(769,p 0xbae5a925d724e610728f34518828c2),(769,p 0x5d72d492678e730b1c318818c2),(770,p 0x2e5294)] [])
theorem t8679_ok : checkTreeNode 12 85 7 [2,1,0,0,4,6,0,0,5,0,0] [] [] t8679 = true := by
  decide +kernel
def t8678 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t8678_ok : checkTreeNode 12 85 7 [2,1,0,6,4,0,0,0,5,0,0] [] [] t8678 = true := by
  decide +kernel
def t8677 : CertTree := (.dual 48 [(2,p 0xbae5a925d74c831478c41852082902),(1,p 0xbae5a925d344731468a41842082102),(2,p 0xbae5a925d144731468841842082102),(3,p 0xbae5a924513c63142908),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t8677_ok : checkTreeNode 12 85 7 [2,1,6,0,4,0,0,0,5,0,0] [] [] t8677 = true := by
  decide +kernel
def t8676 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t8676_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,5,0,0] [6] [] t8676 = true := by
  decide +kernel
def t3269 : CertTree := (.branch false t8700 [(2,t8701),(3,t8702),(4,t8703),(6,t8704),(7,t8705),(9,t8706),(10,t8707)])
theorem t3269_ok : checkTreeNode 12 85 6 [2,1,0,0,0,4,0,0,5,0,0] [] [] t3269 = true := by
  dsimp only [t3269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8700_ok,t8701_ok,t8702_ok,t8703_ok,t8704_ok,t8705_ok,t8706_ok,t8707_ok]
  decide +kernel
def t3268 : CertTree := (.dual 9999 [(435,p 0x175d72d282a49cc44d34618828c2),(869,p 0x175d72d282641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t3268_ok : checkTreeNode 12 85 6 [2,1,0,0,0,4,0,5,0,0,0] [] [] t3268 = true := by
  decide +kernel
def t3267 : CertTree := (.dual 10000 [(294,p 0x175d75cb41c5a0c4d13c718838c2),(784,p 0x175d754941c420c3cd24418820c2),(197,p 0x175d74c841c420c3c91c318818c2),(98,p 0x2ebaa42103491c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t3267_ok : checkTreeNode 12 85 6 [2,1,0,0,0,4,5,0,0,0,0] [] [] t3267 = true := by
  decide +kernel
def t3266 : CertTree := (.dual 10003 [(667,p 0x175d75d728e612728f34618830c2),(666,p 0xbaeaa678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t3266_ok : checkTreeNode 12 85 6 [2,1,0,0,5,4,0,0,0,0,0] [] [] t3266 = true := by
  decide +kernel
def t3265 : CertTree := (.dual 10003 [(417,p 0x175d75d72ce622414834618830c2),(833,p 0x175d755120e61e314824418820c2),(833,p 0xbaa4a52),(834,p 0x2e5294)] [])
theorem t3265_ok : checkTreeNode 12 85 6 [2,1,0,5,0,4,0,0,0,0,0] [] [] t3265 = true := by
  decide +kernel
def t3264 : CertTree := (.dual 10000 [(64,p 0x175d75d320e61e68c41852082902),(1019,p 0x175d75d320e61e68a41842082102),(63,p 0x175d74d320e61e68a41842082102),(128,p 0x175d74d120e61e58841842082102),(382,p 0x175d74511ce61a2908),(382,p 0x5d74d11ce71a2108),(64,p 0x1755344739c314a),(382,p 0x2e529444739c294a),(2739,p 0x5ad6)] [])
theorem t3264_ok : checkTreeNode 12 85 6 [2,1,5,0,0,4,0,0,0,0,0] [] [] t3264 = true := by
  decide +kernel
def t3263 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t3263_ok : checkTreeNode 12 85 6 [2,1,0,0,0,4,0,0,0,0,0] [5] [] t3263 = true := by
  decide +kernel
def t3261 : CertTree := (.branch false t8684 [(2,t8685),(3,t8686),(5,t8687),(6,t8688),(7,t8689),(8,t8690),(10,t8691)])
theorem t3261_ok : checkTreeNode 12 85 6 [2,1,0,0,4,0,0,0,0,5,0] [] [] t3261 = true := by
  dsimp only [t3261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8684_ok,t8685_ok,t8686_ok,t8687_ok,t8688_ok,t8689_ok,t8690_ok,t8691_ok]
  decide +kernel
def t3260 : CertTree := (.branch false t8676 [(2,t8677),(3,t8678),(5,t8679),(6,t8680),(7,t8681),(9,t8682),(10,t8683)])
theorem t3260_ok : checkTreeNode 12 85 6 [2,1,0,0,4,0,0,0,5,0,0] [] [] t3260 = true := by
  dsimp only [t3260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8676_ok,t8677_ok,t8678_ok,t8679_ok,t8680_ok,t8681_ok,t8682_ok,t8683_ok]
  decide +kernel
end Pure12L85
