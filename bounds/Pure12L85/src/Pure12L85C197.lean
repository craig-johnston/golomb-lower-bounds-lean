import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202515 : CertTree := (.conflictDup 4 6 7 9)
theorem t202515_ok : checkTreeNode 12 85 15 [1,3,0,9,11,8,2,14,5,7,6] [] [] t202515 = true := by
  decide +kernel
def t202514 : CertTree := (.conflictDup 0 3 8 11)
theorem t202514_ok : checkTreeNode 12 85 15 [1,3,14,9,11,8,2,0,5,7,6] [] [] t202514 = true := by
  decide +kernel
def t202513 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202513_ok : checkTreeNode 12 85 15 [1,3,0,9,11,8,2,0,5,7,6] [14] [] t202513 = true := by
  decide +kernel
def t188957 : CertTree := (.branch false t202513 [(2,t202514),(7,t202515)])
theorem t188957_ok : checkTreeNode 12 85 14 [1,3,0,9,11,8,2,0,5,7,6] [] [] t188957 = true := by
  dsimp only [t188957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202513_ok,t202514_ok,t202515_ok]
  decide +kernel
def t162309 : CertTree := (.advance 9 11 t188957)
theorem t162309_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,2,0,5,7,6] [] [] t162309 = true := by
  dsimp only [t162309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188957_ok]
  decide +kernel
def t124363 : CertTree := (.conflictDup 6 8 9 11)
theorem t124363_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,11,5,7,6] [] [] t124363 = true := by
  decide +kernel
def t124362 : CertTree := (.advance 8 10 t162309)
theorem t124362_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,2,0,5,7,6] [] [] t124362 = true := by
  dsimp only [t124362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162309_ok]
  decide +kernel
def t124361 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t124361_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,2,0,5,7,6] [] [] t124361 = true := by
  decide +kernel
def t124360 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124360_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,0,5,7,6] [11] [] t124360 = true := by
  decide +kernel
def t87265 : CertTree := (.branch false t124360 [(2,t124361),(4,t124362),(7,t124363)])
theorem t87265_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,2,0,5,7,6] [] [] t87265 = true := by
  dsimp only [t87265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124360_ok,t124361_ok,t124362_ok,t124363_ok]
  decide +kernel
def t87264 : CertTree := (.conflictDup 6 8 8 10)
theorem t87264_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,2,10,5,7,6] [] [] t87264 = true := by
  decide +kernel
def t87263 : CertTree := (.conflictDup 3 5 8 11)
theorem t87263_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,2,0,5,7,6] [] [] t87263 = true := by
  decide +kernel
def t87262 : CertTree := (.conflictDup 1 3 9 11)
theorem t87262_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,2,0,5,7,6] [] [] t87262 = true := by
  decide +kernel
def t87261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t87261_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,2,0,5,7,6] [10] [] t87261 = true := by
  decide +kernel
def t87260 : CertTree := (.conflictDup 6 8 8 10)
theorem t87260_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,10,5,7,6] [] [] t87260 = true := by
  decide +kernel
def t87259 : CertTree := (.conflictDup 4 6 8 11)
theorem t87259_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,2,0,5,7,6] [] [] t87259 = true := by
  decide +kernel
def t87258 : CertTree := (.conflictDup 1 3 9 11)
theorem t87258_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,2,0,5,7,6] [] [] t87258 = true := by
  decide +kernel
def t87257 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87257_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,0,5,7,6] [10] [] t87257 = true := by
  decide +kernel
def t87256 : CertTree := (.conflictDup 6 8 8 10)
theorem t87256_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,2,10,5,7,6] [] [] t87256 = true := by
  decide +kernel
def t87255 : CertTree := (.conflictDup 3 5 8 11)
theorem t87255_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,2,0,5,7,6] [] [] t87255 = true := by
  decide +kernel
def t87254 : CertTree := (.conflictDup 1 3 9 11)
theorem t87254_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,2,0,5,7,6] [] [] t87254 = true := by
  decide +kernel
def t87253 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87253_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,2,0,5,7,6] [10] [] t87253 = true := by
  decide +kernel
def t87252 : CertTree := (.conflictDup 6 8 8 10)
theorem t87252_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,10,5,7,6] [] [] t87252 = true := by
  decide +kernel
def t87251 : CertTree := (.conflictDup 5 7 8 10)
theorem t87251_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,2,0,5,7,6] [] [] t87251 = true := by
  decide +kernel
def t87250 : CertTree := (.conflictDup 1 3 9 11)
theorem t87250_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,2,0,5,7,6] [] [] t87250 = true := by
  decide +kernel
def t87249 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87249_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,0,5,7,6] [10] [] t87249 = true := by
  decide +kernel
def t87248 : CertTree := (.conflictDup 5 8 8 11)
theorem t87248_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,10,5,8,6] [] [] t87248 = true := by
  decide +kernel
def t87247 : CertTree := (.conflictDup 4 7 8 11)
theorem t87247_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,2,0,5,8,6] [] [] t87247 = true := by
  decide +kernel
def t87246 : CertTree := (.dual 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] [])
theorem t87246_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,2,0,5,8,6] [] [] t87246 = true := by
  decide +kernel
def t87245 : CertTree := (.conflictDup 0 3 9 11)
theorem t87245_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,2,0,5,8,6] [] [] t87245 = true := by
  decide +kernel
def t87244 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87244_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,0,5,8,6] [10] [] t87244 = true := by
  decide +kernel
def t51328 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t51328_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,9,5,7,6] [] [] t51328 = true := by
  decide +kernel
def t51327 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t51327_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,2,0,5,7,6] [] [] t51327 = true := by
  decide +kernel
def t51326 : CertTree := (.advance 5 7 t87265)
theorem t51326_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,2,0,5,7,6] [] [] t51326 = true := by
  dsimp only [t51326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87265_ok]
  decide +kernel
def t51325 : CertTree := (.conflictDup 0 3 9 11)
theorem t51325_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,2,0,5,7,6] [] [] t51325 = true := by
  decide +kernel
def t51324 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51324_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,0,5,7,6] [9] [] t51324 = true := by
  decide +kernel
def t51323 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51323_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,9,5,7,6] [] [] t51323 = true := by
  decide +kernel
def t51322 : CertTree := (.branch false t87261 [(2,t87262),(3,t87263),(7,t87264)])
theorem t51322_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,2,0,5,7,6] [] [] t51322 = true := by
  dsimp only [t51322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87261_ok,t87262_ok,t87263_ok,t87264_ok]
  decide +kernel
def t51321 : CertTree := (.branch false t87257 [(2,t87258),(5,t87259),(7,t87260)])
theorem t51321_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,2,0,5,7,6] [] [] t51321 = true := by
  dsimp only [t51321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87257_ok,t87258_ok,t87259_ok,t87260_ok]
  decide +kernel
def t51320 : CertTree := (.conflictDup 0 3 9 11)
theorem t51320_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,2,0,5,7,6] [] [] t51320 = true := by
  decide +kernel
def t51319 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51319_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,0,5,7,6] [9] [] t51319 = true := by
  decide +kernel
def t51318 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51318_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,9,5,7,6] [] [] t51318 = true := by
  decide +kernel
def t51317 : CertTree := (.branch false t87253 [(2,t87254),(4,t87255),(7,t87256)])
theorem t51317_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,2,0,5,7,6] [] [] t51317 = true := by
  dsimp only [t51317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87253_ok,t87254_ok,t87255_ok,t87256_ok]
  decide +kernel
def t51316 : CertTree := (.branch false t87249 [(2,t87250),(5,t87251),(7,t87252)])
theorem t51316_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,2,0,5,7,6] [] [] t51316 = true := by
  dsimp only [t51316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87249_ok,t87250_ok,t87251_ok,t87252_ok]
  decide +kernel
def t51315 : CertTree := (.conflictDup 0 3 9 11)
theorem t51315_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,2,0,5,7,6] [] [] t51315 = true := by
  decide +kernel
def t51314 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51314_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,0,5,7,6] [9] [] t51314 = true := by
  decide +kernel
def t51313 : CertTree := (.branch false t87244 [(2,t87245),(3,t87246),(4,t87247),(7,t87248)])
theorem t51313_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,2,0,5,8,6] [] [] t51313 = true := by
  dsimp only [t51313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87244_ok,t87245_ok,t87246_ok,t87247_ok,t87248_ok]
  decide +kernel
def t51312 : CertTree := (.conflictDup 7 9 9 11)
theorem t51312_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,9,5,8,6] [] [] t51312 = true := by
  decide +kernel
def t51311 : CertTree := (.dual 33 [(1,p 0x2e5a0e2d061482913c718838c2),(1,p 0x2e5a0e250610828f2c518828c2),(3,p 0x890838b1c318818c2)] [])
theorem t51311_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,2,0,5,8,6] [] [] t51311 = true := by
  decide +kernel
def t51310 : CertTree := (.dual 137 [(2,p 0x2e5a0e54931441883c718838c2),(8,p 0x2e5a0e4c8314398834518828c2),(3,p 0x2a520e44731439882c518828c2)] [])
theorem t51310_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,2,0,5,8,6] [] [] t51310 = true := by
  decide +kernel
def t51309 : CertTree := (.conflictDup 0 3 8 10)
theorem t51309_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,2,0,5,8,6] [] [] t51309 = true := by
  decide +kernel
def t51308 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51308_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,0,5,8,6] [9] [] t51308 = true := by
  decide +kernel
def t26893 : CertTree := (.conflictDup 7 9 9 11)
theorem t26893_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,8,5,7,6] [] [] t26893 = true := by
  decide +kernel
def t26892 : CertTree := (.branch false t51324 [(2,t51325),(3,t51326),(4,t51327),(7,t51328)])
theorem t26892_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,2,0,5,7,6] [] [] t26892 = true := by
  dsimp only [t26892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51324_ok,t51325_ok,t51326_ok,t51327_ok,t51328_ok]
  decide +kernel
def t26891 : CertTree := (.branch false t51319 [(2,t51320),(3,t51321),(5,t51322),(7,t51323)])
theorem t26891_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,2,0,5,7,6] [] [] t26891 = true := by
  dsimp only [t26891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51319_ok,t51320_ok,t51321_ok,t51322_ok,t51323_ok]
  decide +kernel
def t26890 : CertTree := (.branch false t51314 [(2,t51315),(4,t51316),(5,t51317),(7,t51318)])
theorem t26890_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,2,0,5,7,6] [] [] t26890 = true := by
  dsimp only [t26890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51314_ok,t51315_ok,t51316_ok,t51317_ok,t51318_ok]
  decide +kernel
def t26889 : CertTree := (.conflictDup 0 3 8 10)
theorem t26889_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,2,0,5,7,6] [] [] t26889 = true := by
  decide +kernel
def t26888 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t26888_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,0,5,7,6] [8] [] t26888 = true := by
  decide +kernel
def t26887 : CertTree := (.advance 5 7 t51313)
theorem t26887_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,5,8,6] [] [] t26887 = true := by
  dsimp only [t26887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51313_ok]
  decide +kernel
def t26886 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26886_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,8,5,0,6] [] [] t26886 = true := by
  decide +kernel
def t26885 : CertTree := (.dual 13 [(1,p 0x172d492e5a0e250610828f34518828c2),(1,p 0x5cb524890838b1c318818c2)] [])
theorem t26885_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,2,0,5,0,6] [] [] t26885 = true := by
  decide +kernel
def t26884 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t26884_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,2,0,5,0,6] [] [] t26884 = true := by
  decide +kernel
def t26883 : CertTree := (.dual 9998 [(135,p 0x172d492e5a0e2d062678e41862083102),(946,p 0x172d49264a0e25061e68841842082102),(405,p 0x5cb52499083884187922106),(406,p 0xb96a4884207922106),(405,p 0xb96a4884206922106)] [])
theorem t26883_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,2,0,5,0,6] [] [] t26883 = true := by
  decide +kernel
def t26882 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26882_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,5,0,6] [8] [] t26882 = true := by
  decide +kernel
def t26881 : CertTree := (.branch false t51308 [(2,t51309),(3,t51310),(5,t51311),(7,t51312)])
theorem t26881_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,5,8,6] [] [] t26881 = true := by
  dsimp only [t26881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51308_ok,t51309_ok,t51310_ok,t51311_ok,t51312_ok]
  decide +kernel
def t26880 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t26880_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,8,5,0,6] [] [] t26880 = true := by
  decide +kernel
def t26879 : CertTree := (.dual 13 [(1,p 0x172d492e5a0e250610828f34518828c2),(1,p 0x5cb524890838b1c318818c2)] [])
theorem t26879_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,2,0,5,0,6] [] [] t26879 = true := by
  decide +kernel
def t26878 : CertTree := (.dual 4999 [(98,p 0x172d492e5a0e4c931441883c618830c2),(196,p 0x172d492e5a0e4c8314398834518828c2),(196,p 0x172d492e4a0e44831439882c518828c2),(1471,p 0x5294)] [])
theorem t26878_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,2,0,5,0,6] [] [] t26878 = true := by
  decide +kernel
def t26877 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t26877_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,2,0,5,0,6] [] [] t26877 = true := by
  decide +kernel
def t26876 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t26876_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,5,0,6] [8] [] t26876 = true := by
  decide +kernel
def t13377 : CertTree := (.branch false t26888 [(2,t26889),(3,t26890),(4,t26891),(5,t26892),(7,t26893)])
theorem t13377_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,5,7,6] [] [] t13377 = true := by
  dsimp only [t13377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26888_ok,t26889_ok,t26890_ok,t26891_ok,t26892_ok,t26893_ok]
  decide +kernel
def t13376 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t13376_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,7,5,0,6] [] [] t13376 = true := by
  decide +kernel
def t13375 : CertTree := (.branch false t26882 [(2,t26883),(3,t26884),(4,t26885),(7,t26886),(9,t26887)])
theorem t13375_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,2,0,5,0,6] [] [] t13375 = true := by
  dsimp only [t13375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26882_ok,t26883_ok,t26884_ok,t26885_ok,t26886_ok,t26887_ok]
  decide +kernel
def t13374 : CertTree := (.branch false t26876 [(2,t26877),(3,t26878),(5,t26879),(7,t26880),(9,t26881)])
theorem t13374_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,2,0,5,0,6] [] [] t13374 = true := by
  dsimp only [t13374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26876_ok,t26877_ok,t26878_ok,t26879_ok,t26880_ok,t26881_ok]
  decide +kernel
def t13373 : CertTree := (.dual 9999 [(270,p 0x2e5a925cb41c99e39482c518828c2),(271,p 0x2e5a925ca41c99e39482c418820c2),(810,p 0x2e5a9254941c89e39482c418820c2)] [])
theorem t13373_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,2,0,5,0,6] [] [] t13373 = true := by
  decide +kernel
def t13372 : CertTree := (.dual 10002 [(1250,p 0x2e5a9254941c89e58841842082102),(313,p 0x2e5a924c941c79e58841842082102),(312,p 0x2e5a9244841c79e58841842082102),(313,p 0xb96a49121071e7922106)] [])
theorem t13372_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,2,0,5,0,6] [] [] t13372 = true := by
  decide +kernel
def t13371 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t13371_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,5,0,6] [7] [] t13371 = true := by
  decide +kernel
def t5954 : CertTree := (.branch false t13371 [(2,t13372),(3,t13373),(4,t13374),(5,t13375),(7,t13376),(9,t13377)])
theorem t5954_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,5,0,6] [] [] t5954 = true := by
  dsimp only [t5954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13371_ok,t13372_ok,t13373_ok,t13374_ok,t13375_ok,t13376_ok,t13377_ok]
  decide +kernel
def t5953 : CertTree := (.dual 10001 [(417,p 0xb96b50b5a4b9683933cf2c518828c2),(416,p 0xb96b50b5a4a9483933cf2c418820c2),(834,p 0xb96b50b5a4990838f3cb24318818c2)] [])
theorem t5953_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,5,6,0] [] [] t5953 = true := by
  decide +kernel
def t5952 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t5952_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,6,5,0,0] [] [] t5952 = true := by
  decide +kernel
def t5951 : CertTree := (.dual 9999 [(161,p 0xbae5a925cb41c5a0c5513c718838c2),(430,p 0xbae5a9254a41c4a0c3cf24418820c2),(646,p 0xbae5a924c941c420c3cd24418820c2),(376,p 0x5d72d4922420e3c91c318818c2),(1559,p 0x2e5294)] [])
theorem t5951_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,2,0,5,0,0] [] [] t5951 = true := by
  decide +kernel
def t5950 : CertTree := (.dual 13 [(1,p 0xbae5a925cb41c990628f34518828c2),(1,p 0xbae5a9244841c78c628b1c318818c2)] [])
theorem t5950_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,2,0,5,0,0] [] [] t5950 = true := by
  decide +kernel
def t5949 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t5949_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,2,0,5,0,0] [] [] t5949 = true := by
  decide +kernel
def t5948 : CertTree := (.dual 5 [(1,p 0xbae5a924c941c89e58841842082102)] [])
theorem t5948_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,2,0,5,0,0] [] [] t5948 = true := by
  decide +kernel
def t5947 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t5947_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,5,0,0] [6] [] t5947 = true := by
  decide +kernel
def t2191 : CertTree := (.branch false t5947 [(2,t5948),(3,t5949),(4,t5950),(5,t5951),(7,t5952),(9,t5953),(10,t5954)])
theorem t2191_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,2,0,5,0,0] [] [] t2191 = true := by
  dsimp only [t2191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5947_ok,t5948_ok,t5949_ok,t5950_ok,t5951_ok,t5952_ok,t5953_ok,t5954_ok]
  decide +kernel
end Pure12L85
