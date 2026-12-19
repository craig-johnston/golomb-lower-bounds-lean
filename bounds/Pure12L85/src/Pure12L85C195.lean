import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208530 : CertTree := (.conflictDup 4 6 7 9)
theorem t208530_ok : checkTreeNode 12 85 16 [1,8,0,5,15,2,12,11,6,4,3] [] [] t208530 = true := by
  decide +kernel
def t208529 : CertTree := (.conflictDup 0 3 7 11)
theorem t208529_ok : checkTreeNode 12 85 16 [1,8,15,5,0,2,12,11,6,4,3] [] [] t208529 = true := by
  decide +kernel
def t208528 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208528_ok : checkTreeNode 12 85 16 [1,8,0,5,0,2,12,11,6,4,3] [15] [] t208528 = true := by
  decide +kernel
def t208527 : CertTree := (.conflictDup 0 4 7 10)
theorem t208527_ok : checkTreeNode 12 85 16 [1,8,11,5,0,2,12,15,6,4,3] [] [] t208527 = true := by
  decide +kernel
def t208526 : CertTree := (.conflictDup 0 3 3 5)
theorem t208526_ok : checkTreeNode 12 85 16 [1,8,11,5,15,2,12,0,6,4,3] [] [] t208526 = true := by
  decide +kernel
def t208525 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208525_ok : checkTreeNode 12 85 16 [1,8,11,5,0,2,12,0,6,4,3] [15] [] t208525 = true := by
  decide +kernel
def t202512 : CertTree := (.branch false t208528 [(2,t208529),(4,t208530)])
theorem t202512_ok : checkTreeNode 12 85 15 [1,8,0,5,0,2,12,11,6,4,3] [] [] t202512 = true := by
  dsimp only [t202512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208528_ok,t208529_ok,t208530_ok]
  decide +kernel
def t202511 : CertTree := (.branch false t208525 [(4,t208526),(7,t208527)])
theorem t202511_ok : checkTreeNode 12 85 15 [1,8,11,5,0,2,12,0,6,4,3] [] [] t202511 = true := by
  dsimp only [t202511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208525_ok,t208526_ok,t208527_ok]
  decide +kernel
def t202510 : CertTree := (.conflictDup 0 4 7 10)
theorem t202510_ok : checkTreeNode 12 85 15 [1,11,10,5,0,2,6,14,9,4,3] [] [] t202510 = true := by
  decide +kernel
def t202509 : CertTree := (.conflictDup 4 6 8 11)
theorem t202509_ok : checkTreeNode 12 85 15 [1,11,10,5,14,2,6,0,9,4,3] [] [] t202509 = true := by
  decide +kernel
def t202508 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202508_ok : checkTreeNode 12 85 15 [1,11,10,5,0,2,6,0,9,4,3] [14] [] t202508 = true := by
  decide +kernel
def t202507 : CertTree := (.conflictDup 1 4 7 10)
theorem t202507_ok : checkTreeNode 12 85 15 [1,10,12,5,0,2,6,14,9,4,3] [] [] t202507 = true := by
  decide +kernel
def t202506 : CertTree := (.conflictDup 4 6 8 11)
theorem t202506_ok : checkTreeNode 12 85 15 [1,10,12,5,14,2,6,0,9,4,3] [] [] t202506 = true := by
  decide +kernel
def t202505 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202505_ok : checkTreeNode 12 85 15 [1,10,12,5,0,2,6,0,9,4,3] [14] [] t202505 = true := by
  decide +kernel
def t188953 : CertTree := (.advance 5 7 t202512)
theorem t188953_ok : checkTreeNode 12 85 14 [1,8,0,5,0,2,12,11,6,4,3] [] [] t188953 = true := by
  dsimp only [t188953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202512_ok]
  decide +kernel
def t188952 : CertTree := (.advance 5 7 t202511)
theorem t188952_ok : checkTreeNode 12 85 14 [1,8,11,5,0,2,12,0,6,4,3] [] [] t188952 = true := by
  dsimp only [t188952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202511_ok]
  decide +kernel
def t188951 : CertTree := (.branch false t202508 [(4,t202509),(7,t202510)])
theorem t188951_ok : checkTreeNode 12 85 14 [1,11,10,5,0,2,6,0,9,4,3] [] [] t188951 = true := by
  dsimp only [t188951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202508_ok,t202509_ok,t202510_ok]
  decide +kernel
def t188950 : CertTree := (.branch false t202505 [(4,t202506),(7,t202507)])
theorem t188950_ok : checkTreeNode 12 85 14 [1,10,12,5,0,2,6,0,9,4,3] [] [] t188950 = true := by
  dsimp only [t188950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202505_ok,t202506_ok,t202507_ok]
  decide +kernel
def t188949 : CertTree := (.conflictDup 3 6 6 8)
theorem t188949_ok : checkTreeNode 12 85 14 [1,9,0,5,12,2,6,13,11,4,3] [] [] t188949 = true := by
  decide +kernel
def t188948 : CertTree := (.conflictDup 2 4 8 11)
theorem t188948_ok : checkTreeNode 12 85 14 [1,9,13,5,12,2,6,0,11,4,3] [] [] t188948 = true := by
  decide +kernel
def t188947 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188947_ok : checkTreeNode 12 85 14 [1,9,0,5,12,2,6,0,11,4,3] [13] [] t188947 = true := by
  decide +kernel
def t188946 : CertTree := (.conflictDup 1 3 5 8)
theorem t188946_ok : checkTreeNode 12 85 14 [1,9,12,5,0,2,6,13,11,4,3] [] [] t188946 = true := by
  decide +kernel
def t188945 : CertTree := (.conflictDup 3 5 8 11)
theorem t188945_ok : checkTreeNode 12 85 14 [1,9,12,5,13,2,6,0,11,4,3] [] [] t188945 = true := by
  decide +kernel
def t188944 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188944_ok : checkTreeNode 12 85 14 [1,9,12,5,0,2,6,0,11,4,3] [13] [] t188944 = true := by
  decide +kernel
def t162292 : CertTree := (.advance 8 11 t188953)
theorem t162292_ok : checkTreeNode 12 85 13 [1,8,0,5,0,2,12,11,6,4,3] [] [] t162292 = true := by
  dsimp only [t162292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188953_ok]
  decide +kernel
def t162291 : CertTree := (.conflictDup 3 5 7 9)
theorem t162291_ok : checkTreeNode 12 85 13 [1,8,0,5,12,2,0,11,6,4,3] [] [] t162291 = true := by
  decide +kernel
def t162290 : CertTree := (.conflictDup 0 3 7 10)
theorem t162290_ok : checkTreeNode 12 85 13 [1,8,12,5,0,2,0,11,6,4,3] [] [] t162290 = true := by
  decide +kernel
def t162289 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t162289_ok : checkTreeNode 12 85 13 [1,8,0,5,0,2,0,11,6,4,3] [12] [] t162289 = true := by
  decide +kernel
def t162288 : CertTree := (.conflictDup 0 4 7 11)
theorem t162288_ok : checkTreeNode 12 85 13 [1,8,11,5,0,2,0,12,6,4,3] [] [] t162288 = true := by
  decide +kernel
def t162287 : CertTree := (.advance 8 11 t188952)
theorem t162287_ok : checkTreeNode 12 85 13 [1,8,11,5,0,2,12,0,6,4,3] [] [] t162287 = true := by
  dsimp only [t162287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188952_ok]
  decide +kernel
def t162286 : CertTree := (.conflictDup 1 3 3 6)
theorem t162286_ok : checkTreeNode 12 85 13 [1,8,11,5,12,2,0,0,6,4,3] [] [] t162286 = true := by
  decide +kernel
def t162285 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t162285_ok : checkTreeNode 12 85 13 [1,8,11,5,0,2,0,0,6,4,3] [12] [] t162285 = true := by
  decide +kernel
def t162284 : CertTree := (.advance 8 10 t188951)
theorem t162284_ok : checkTreeNode 12 85 13 [1,11,10,5,0,2,6,0,9,4,3] [] [] t162284 = true := by
  dsimp only [t162284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188951_ok]
  decide +kernel
def t162283 : CertTree := (.dual 25 [(1,p 0x2641483c618830c2),(1,p 0x22394834418820c2)] [])
theorem t162283_ok : checkTreeNode 12 85 13 [1,10,0,5,0,2,6,12,9,4,3] [] [] t162283 = true := by
  decide +kernel
def t162282 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t162282_ok : checkTreeNode 12 85 13 [1,10,0,5,12,2,6,0,9,4,3] [] [] t162282 = true := by
  decide +kernel
def t162281 : CertTree := (.advance 8 10 t188950)
theorem t162281_ok : checkTreeNode 12 85 13 [1,10,12,5,0,2,6,0,9,4,3] [] [] t162281 = true := by
  dsimp only [t162281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188950_ok]
  decide +kernel
def t162280 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162280_ok : checkTreeNode 12 85 13 [1,10,0,5,0,2,6,0,9,4,3] [12] [] t162280 = true := by
  decide +kernel
def t162279 : CertTree := (.conflictDup 1 3 8 11)
theorem t162279_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,0,12,4,3] [] [] t162279 = true := by
  decide +kernel
def t162278 : CertTree := (.conflictDup 0 3 5 8)
theorem t162278_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,12,0,4,3] [] [] t162278 = true := by
  decide +kernel
def t162277 : CertTree := (.conflictDup 0 3 4 7)
theorem t162277_ok : checkTreeNode 12 85 13 [1,10,9,5,12,2,6,0,0,4,3] [] [] t162277 = true := by
  decide +kernel
def t162276 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162276_ok : checkTreeNode 12 85 13 [1,10,9,5,0,2,6,0,0,4,3] [12] [] t162276 = true := by
  decide +kernel
def t162275 : CertTree := (.conflictDup 6 8 8 11)
theorem t162275_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,12,11,4,3] [] [] t162275 = true := by
  decide +kernel
def t162274 : CertTree := (.branch false t188947 [(2,t188948),(7,t188949)])
theorem t162274_ok : checkTreeNode 12 85 13 [1,9,0,5,12,2,6,0,11,4,3] [] [] t162274 = true := by
  dsimp only [t162274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188947_ok,t188948_ok,t188949_ok]
  decide +kernel
def t162273 : CertTree := (.branch false t188944 [(4,t188945),(7,t188946)])
theorem t162273_ok : checkTreeNode 12 85 13 [1,9,12,5,0,2,6,0,11,4,3] [] [] t162273 = true := by
  dsimp only [t162273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188944_ok,t188945_ok,t188946_ok]
  decide +kernel
def t162272 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162272_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,0,11,4,3] [12] [] t162272 = true := by
  decide +kernel
def t162271 : CertTree := (.conflictDup 5 8 8 11)
theorem t162271_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,11,12,4,3] [] [] t162271 = true := by
  decide +kernel
def t162270 : CertTree := (.conflictDup 3 5 6 8)
theorem t162270_ok : checkTreeNode 12 85 13 [1,9,0,5,12,2,6,11,0,4,3] [] [] t162270 = true := by
  decide +kernel
def t162269 : CertTree := (.conflictDup 2 4 6 8)
theorem t162269_ok : checkTreeNode 12 85 13 [1,9,12,5,0,2,6,11,0,4,3] [] [] t162269 = true := by
  decide +kernel
def t162268 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162268_ok : checkTreeNode 12 85 13 [1,9,0,5,0,2,6,11,0,4,3] [12] [] t162268 = true := by
  decide +kernel
def t162267 : CertTree := (.conflictDup 2 4 8 10)
theorem t162267_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,0,12,4,3] [] [] t162267 = true := by
  decide +kernel
def t162266 : CertTree := (.conflictDup 1 3 5 8)
theorem t162266_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,12,0,4,3] [] [] t162266 = true := by
  decide +kernel
def t162265 : CertTree := (.conflictDup 1 3 4 7)
theorem t162265_ok : checkTreeNode 12 85 13 [1,9,11,5,12,2,6,0,0,4,3] [] [] t162265 = true := by
  decide +kernel
def t162264 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162264_ok : checkTreeNode 12 85 13 [1,9,11,5,0,2,6,0,0,4,3] [12] [] t162264 = true := by
  decide +kernel
def t162263 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t162263_ok : checkTreeNode 12 85 13 [1,0,6,5,0,2,8,12,9,4,3] [] [] t162263 = true := by
  decide +kernel
def t162262 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t162262_ok : checkTreeNode 12 85 13 [1,0,6,5,12,2,8,0,9,4,3] [] [] t162262 = true := by
  decide +kernel
def t162261 : CertTree := (.conflictDup 0 2 8 10)
theorem t162261_ok : checkTreeNode 12 85 13 [1,12,6,5,0,2,8,0,9,4,3] [] [] t162261 = true := by
  decide +kernel
def t162260 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t162260_ok : checkTreeNode 12 85 13 [1,0,6,5,0,2,8,0,9,4,3] [12] [] t162260 = true := by
  decide +kernel
def t162259 : CertTree := (.conflictDup 5 8 8 11)
theorem t162259_ok : checkTreeNode 12 85 13 [1,0,6,5,0,2,8,9,12,4,3] [] [] t162259 = true := by
  decide +kernel
def t162258 : CertTree := (.conflictDup 3 5 6 8)
theorem t162258_ok : checkTreeNode 12 85 13 [1,0,6,5,12,2,8,9,0,4,3] [] [] t162258 = true := by
  decide +kernel
def t162257 : CertTree := (.conflictDup 0 3 5 8)
theorem t162257_ok : checkTreeNode 12 85 13 [1,12,6,5,0,2,8,9,0,4,3] [] [] t162257 = true := by
  decide +kernel
def t162256 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t162256_ok : checkTreeNode 12 85 13 [1,0,6,5,0,2,8,9,0,4,3] [12] [] t162256 = true := by
  decide +kernel
def t124324 : CertTree := (.branch false t162289 [(2,t162290),(4,t162291),(6,t162292)])
theorem t124324_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,0,11,6,4,3] [] [] t124324 = true := by
  dsimp only [t124324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162289_ok,t162290_ok,t162291_ok,t162292_ok]
  decide +kernel
def t124323 : CertTree := (.conflictDup 5 7 8 11)
theorem t124323_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,11,0,6,4,3] [] [] t124323 = true := by
  decide +kernel
def t124322 : CertTree := (.conflictDup 4 6 8 11)
theorem t124322_ok : checkTreeNode 12 85 12 [1,8,0,5,11,2,0,0,6,4,3] [] [] t124322 = true := by
  decide +kernel
def t124321 : CertTree := (.branch false t162285 [(4,t162286),(6,t162287),(7,t162288)])
theorem t124321_ok : checkTreeNode 12 85 12 [1,8,11,5,0,2,0,0,6,4,3] [] [] t124321 = true := by
  dsimp only [t124321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162285_ok,t162286_ok,t162287_ok,t162288_ok]
  decide +kernel
def t124320 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t124320_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,0,0,6,4,3] [11] [] t124320 = true := by
  decide +kernel
def t124319 : CertTree := (.conflictDup 0 3 8 11)
theorem t124319_ok : checkTreeNode 12 85 12 [1,9,8,5,0,2,0,6,11,4,3] [] [] t124319 = true := by
  decide +kernel
def t124318 : CertTree := (.conflictDup 1 3 6 8)
theorem t124318_ok : checkTreeNode 12 85 12 [1,9,8,5,0,2,11,6,0,4,3] [] [] t124318 = true := by
  decide +kernel
def t124317 : CertTree := (.conflictDup 2 4 4 6)
theorem t124317_ok : checkTreeNode 12 85 12 [1,9,8,5,11,2,0,6,0,4,3] [] [] t124317 = true := by
  decide +kernel
def t124316 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124316_ok : checkTreeNode 12 85 12 [1,9,8,5,0,2,0,6,0,4,3] [11] [] t124316 = true := by
  decide +kernel
def t124315 : CertTree := (.conflictDup 5 8 8 11)
theorem t124315_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,10,6,11,4,3] [] [] t124315 = true := by
  decide +kernel
def t124314 : CertTree := (.conflictDup 3 5 6 8)
theorem t124314_ok : checkTreeNode 12 85 12 [1,8,0,5,11,2,10,6,0,4,3] [] [] t124314 = true := by
  decide +kernel
def t124313 : CertTree := (.conflictDup 2 4 6 8)
theorem t124313_ok : checkTreeNode 12 85 12 [1,8,11,5,0,2,10,6,0,4,3] [] [] t124313 = true := by
  decide +kernel
def t124312 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124312_ok : checkTreeNode 12 85 12 [1,8,0,5,0,2,10,6,0,4,3] [11] [] t124312 = true := by
  decide +kernel
def t124311 : CertTree := (.conflictDup 3 5 8 10)
theorem t124311_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,0,6,11,4,3] [] [] t124311 = true := by
  decide +kernel
def t124310 : CertTree := (.conflictDup 3 6 6 8)
theorem t124310_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,11,6,0,4,3] [] [] t124310 = true := by
  decide +kernel
def t124309 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124309_ok : checkTreeNode 12 85 12 [1,8,11,5,10,2,0,6,0,4,3] [] [] t124309 = true := by
  decide +kernel
def t124308 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124308_ok : checkTreeNode 12 85 12 [1,8,0,5,10,2,0,6,0,4,3] [11] [] t124308 = true := by
  decide +kernel
def t124307 : CertTree := (.conflictDup 1 3 8 11)
theorem t124307_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,0,6,11,4,3] [] [] t124307 = true := by
  decide +kernel
def t124306 : CertTree := (.conflictDup 0 3 5 8)
theorem t124306_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,11,6,0,4,3] [] [] t124306 = true := by
  decide +kernel
def t124305 : CertTree := (.conflictDup 1 3 3 6)
theorem t124305_ok : checkTreeNode 12 85 12 [1,8,10,5,11,2,0,6,0,4,3] [] [] t124305 = true := by
  decide +kernel
def t124304 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124304_ok : checkTreeNode 12 85 12 [1,8,10,5,0,2,0,6,0,4,3] [11] [] t124304 = true := by
  decide +kernel
def t124303 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124303_ok : checkTreeNode 12 85 12 [1,0,10,5,0,2,6,11,9,4,3] [] [] t124303 = true := by
  decide +kernel
def t124302 : CertTree := (.conflictDup 3 5 8 11)
theorem t124302_ok : checkTreeNode 12 85 12 [1,0,10,5,11,2,6,0,9,4,3] [] [] t124302 = true := by
  decide +kernel
def t124301 : CertTree := (.advance 0 2 t162284)
theorem t124301_ok : checkTreeNode 12 85 12 [1,11,10,5,0,2,6,0,9,4,3] [] [] t124301 = true := by
  dsimp only [t124301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162284_ok]
  decide +kernel
def t124300 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124300_ok : checkTreeNode 12 85 12 [1,0,10,5,0,2,6,0,9,4,3] [11] [] t124300 = true := by
  decide +kernel
def t124299 : CertTree := (.branch false t162280 [(2,t162281),(4,t162282),(7,t162283)])
theorem t124299_ok : checkTreeNode 12 85 12 [1,10,0,5,0,2,6,0,9,4,3] [] [] t124299 = true := by
  dsimp only [t124299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162280_ok,t162281_ok,t162282_ok,t162283_ok]
  decide +kernel
def t124298 : CertTree := (.branch false t162276 [(4,t162277),(7,t162278),(8,t162279)])
theorem t124298_ok : checkTreeNode 12 85 12 [1,10,9,5,0,2,6,0,0,4,3] [] [] t124298 = true := by
  dsimp only [t124298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162276_ok,t162277_ok,t162278_ok,t162279_ok]
  decide +kernel
def t124297 : CertTree := (.branch false t162272 [(2,t162273),(4,t162274),(7,t162275)])
theorem t124297_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,0,11,4,3] [] [] t124297 = true := by
  dsimp only [t124297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162272_ok,t162273_ok,t162274_ok,t162275_ok]
  decide +kernel
def t124296 : CertTree := (.branch false t162268 [(2,t162269),(4,t162270),(8,t162271)])
theorem t124296_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,11,0,4,3] [] [] t124296 = true := by
  dsimp only [t124296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162268_ok,t162269_ok,t162270_ok,t162271_ok]
  decide +kernel
def t124295 : CertTree := (.dual 3 [(1,p 0xba2420e21061218c4)] [])
theorem t124295_ok : checkTreeNode 12 85 12 [1,9,0,5,11,2,6,0,0,4,3] [] [] t124295 = true := by
  decide +kernel
def t124294 : CertTree := (.branch false t162264 [(4,t162265),(7,t162266),(8,t162267)])
theorem t124294_ok : checkTreeNode 12 85 12 [1,9,11,5,0,2,6,0,0,4,3] [] [] t124294 = true := by
  dsimp only [t124294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162264_ok,t162265_ok,t162266_ok,t162267_ok]
  decide +kernel
def t124293 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124293_ok : checkTreeNode 12 85 12 [1,9,0,5,0,2,6,0,0,4,3] [11] [] t124293 = true := by
  decide +kernel
def t124292 : CertTree := (.branch false t162260 [(1,t162261),(4,t162262),(7,t162263)])
theorem t124292_ok : checkTreeNode 12 85 12 [1,0,6,5,0,2,8,0,9,4,3] [] [] t124292 = true := by
  dsimp only [t124292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162260_ok,t162261_ok,t162262_ok,t162263_ok]
  decide +kernel
def t124291 : CertTree := (.branch false t162256 [(1,t162257),(4,t162258),(8,t162259)])
theorem t124291_ok : checkTreeNode 12 85 12 [1,0,6,5,0,2,8,9,0,4,3] [] [] t124291 = true := by
  dsimp only [t124291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162256_ok,t162257_ok,t162258_ok,t162259_ok]
  decide +kernel
def t87215 : CertTree := (.branch false t124320 [(2,t124321),(4,t124322),(6,t124323),(7,t124324)])
theorem t87215_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,0,0,6,4,3] [] [] t87215 = true := by
  dsimp only [t87215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124320_ok,t124321_ok,t124322_ok,t124323_ok,t124324_ok]
  decide +kernel
def t87214 : CertTree := (.conflictDup 5 8 8 11)
theorem t87214_ok : checkTreeNode 12 85 11 [1,0,8,5,0,2,9,6,10,4,3] [] [] t87214 = true := by
  decide +kernel
def t87213 : CertTree := (.conflictDup 3 5 6 8)
theorem t87213_ok : checkTreeNode 12 85 11 [1,0,8,5,10,2,9,6,0,4,3] [] [] t87213 = true := by
  decide +kernel
def t87212 : CertTree := (.conflictDup 0 2 5 7)
theorem t87212_ok : checkTreeNode 12 85 11 [1,10,8,5,0,2,9,6,0,4,3] [] [] t87212 = true := by
  decide +kernel
def t87211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t87211_ok : checkTreeNode 12 85 11 [1,0,8,5,0,2,9,6,0,4,3] [10] [] t87211 = true := by
  decide +kernel
def t87210 : CertTree := (.branch false t124316 [(4,t124317),(6,t124318),(8,t124319)])
theorem t87210_ok : checkTreeNode 12 85 11 [1,9,8,5,0,2,0,6,0,4,3] [] [] t87210 = true := by
  dsimp only [t87210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124316_ok,t124317_ok,t124318_ok,t124319_ok]
  decide +kernel
def t87209 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t87209_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,0,6,10,4,3] [] [] t87209 = true := by
  decide +kernel
def t87208 : CertTree := (.branch false t124312 [(2,t124313),(4,t124314),(8,t124315)])
theorem t87208_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,10,6,0,4,3] [] [] t87208 = true := by
  dsimp only [t87208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124312_ok,t124313_ok,t124314_ok,t124315_ok]
  decide +kernel
def t87207 : CertTree := (.branch false t124308 [(2,t124309),(6,t124310),(8,t124311)])
theorem t87207_ok : checkTreeNode 12 85 11 [1,8,0,5,10,2,0,6,0,4,3] [] [] t87207 = true := by
  dsimp only [t87207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124308_ok,t124309_ok,t124310_ok,t124311_ok]
  decide +kernel
def t87206 : CertTree := (.branch false t124304 [(4,t124305),(6,t124306),(8,t124307)])
theorem t87206_ok : checkTreeNode 12 85 11 [1,8,10,5,0,2,0,6,0,4,3] [] [] t87206 = true := by
  dsimp only [t87206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124304_ok,t124305_ok,t124306_ok,t124307_ok]
  decide +kernel
def t87205 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87205_ok : checkTreeNode 12 85 11 [1,8,0,5,0,2,0,6,0,4,3] [10] [] t87205 = true := by
  decide +kernel
def t87204 : CertTree := (.conflictDup 6 8 8 11)
theorem t87204_ok : checkTreeNode 12 85 11 [1,0,0,5,0,2,6,10,9,4,3] [] [] t87204 = true := by
  decide +kernel
def t87203 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0612828841079e3882),(833,p 0x842048a1082),(833,p 0x21080a1082)] [])
theorem t87203_ok : checkTreeNode 12 85 11 [1,0,0,5,10,2,6,0,9,4,3] [] [] t87203 = true := by
  decide +kernel
def t87202 : CertTree := (.branch false t124300 [(1,t124301),(4,t124302),(7,t124303)])
theorem t87202_ok : checkTreeNode 12 85 11 [1,0,10,5,0,2,6,0,9,4,3] [] [] t87202 = true := by
  dsimp only [t87202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124300_ok,t124301_ok,t124302_ok,t124303_ok]
  decide +kernel
def t87201 : CertTree := (.advance 0 2 t124299)
theorem t87201_ok : checkTreeNode 12 85 11 [1,10,0,5,0,2,6,0,9,4,3] [] [] t87201 = true := by
  dsimp only [t87201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124299_ok]
  decide +kernel
def t87200 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t87200_ok : checkTreeNode 12 85 11 [1,0,0,5,0,2,6,0,9,4,3] [10] [] t87200 = true := by
  decide +kernel
def t87199 : CertTree := (.conflictDup 2 4 8 10)
theorem t87199_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,0,10,4,3] [] [] t87199 = true := by
  decide +kernel
def t87198 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t87198_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,10,0,4,3] [] [] t87198 = true := by
  decide +kernel
def t87197 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87197_ok : checkTreeNode 12 85 11 [1,0,9,5,10,2,6,0,0,4,3] [] [] t87197 = true := by
  decide +kernel
def t87196 : CertTree := (.advance 0 2 t124298)
theorem t87196_ok : checkTreeNode 12 85 11 [1,10,9,5,0,2,6,0,0,4,3] [] [] t87196 = true := by
  dsimp only [t87196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124298_ok]
  decide +kernel
def t87195 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t87195_ok : checkTreeNode 12 85 11 [1,0,9,5,0,2,6,0,0,4,3] [10] [] t87195 = true := by
  decide +kernel
def t87194 : CertTree := (.branch false t124293 [(2,t124294),(4,t124295),(7,t124296),(8,t124297)])
theorem t87194_ok : checkTreeNode 12 85 11 [1,9,0,5,0,2,6,0,0,4,3] [] [] t87194 = true := by
  dsimp only [t87194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124293_ok,t124294_ok,t124295_ok,t124296_ok,t124297_ok]
  decide +kernel
def t87193 : CertTree := (.advance 2 4 t124292)
theorem t87193_ok : checkTreeNode 12 85 11 [1,0,6,5,0,2,8,0,9,4,3] [] [] t87193 = true := by
  dsimp only [t87193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124292_ok]
  decide +kernel
def t87192 : CertTree := (.advance 2 4 t124291)
theorem t87192_ok : checkTreeNode 12 85 11 [1,0,6,5,0,2,8,9,0,4,3] [] [] t87192 = true := by
  dsimp only [t87192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124291_ok]
  decide +kernel
def t51278 : CertTree := (.advance 8 10 t87215)
theorem t51278_ok : checkTreeNode 12 85 10 [1,8,0,5,0,2,0,0,6,4,3] [] [] t51278 = true := by
  dsimp only [t51278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87215_ok]
  decide +kernel
def t51277 : CertTree := (.conflictDup 3 5 8 10)
theorem t51277_ok : checkTreeNode 12 85 10 [1,0,0,5,8,2,0,6,9,4,3] [] [] t51277 = true := by
  decide +kernel
def t51276 : CertTree := (.conflictDup 3 6 6 8)
theorem t51276_ok : checkTreeNode 12 85 10 [1,0,0,5,8,2,9,6,0,4,3] [] [] t51276 = true := by
  decide +kernel
def t51275 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51275_ok : checkTreeNode 12 85 10 [1,0,9,5,8,2,0,6,0,4,3] [] [] t51275 = true := by
  decide +kernel
def t51274 : CertTree := (.conflictDup 0 2 4 6)
theorem t51274_ok : checkTreeNode 12 85 10 [1,9,0,5,8,2,0,6,0,4,3] [] [] t51274 = true := by
  decide +kernel
def t51273 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t51273_ok : checkTreeNode 12 85 10 [1,0,0,5,8,2,0,6,0,4,3] [9] [] t51273 = true := by
  decide +kernel
def t51272 : CertTree := (.conflictDup 2 4 8 10)
theorem t51272_ok : checkTreeNode 12 85 10 [1,0,8,5,0,2,0,6,9,4,3] [] [] t51272 = true := by
  decide +kernel
def t51271 : CertTree := (.branch false t87211 [(1,t87212),(4,t87213),(8,t87214)])
theorem t51271_ok : checkTreeNode 12 85 10 [1,0,8,5,0,2,9,6,0,4,3] [] [] t51271 = true := by
  dsimp only [t51271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87211_ok,t87212_ok,t87213_ok,t87214_ok]
  decide +kernel
def t51270 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51270_ok : checkTreeNode 12 85 10 [1,0,8,5,9,2,0,6,0,4,3] [] [] t51270 = true := by
  decide +kernel
def t51269 : CertTree := (.advance 0 2 t87210)
theorem t51269_ok : checkTreeNode 12 85 10 [1,9,8,5,0,2,0,6,0,4,3] [] [] t51269 = true := by
  dsimp only [t51269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87210_ok]
  decide +kernel
def t51268 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51268_ok : checkTreeNode 12 85 10 [1,0,8,5,0,2,0,6,0,4,3] [9] [] t51268 = true := by
  decide +kernel
def t51267 : CertTree := (.branch false t87205 [(2,t87206),(4,t87207),(6,t87208),(8,t87209)])
theorem t51267_ok : checkTreeNode 12 85 10 [1,8,0,5,0,2,0,6,0,4,3] [] [] t51267 = true := by
  dsimp only [t51267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87205_ok,t87206_ok,t87207_ok,t87208_ok,t87209_ok]
  decide +kernel
def t51266 : CertTree := (.branch false t87200 [(1,t87201),(2,t87202),(4,t87203),(7,t87204)])
theorem t51266_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,0,9,4,3] [] [] t51266 = true := by
  dsimp only [t51266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87200_ok,t87201_ok,t87202_ok,t87203_ok,t87204_ok]
  decide +kernel
def t51265 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t51265_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,9,0,4,3] [] [] t51265 = true := by
  decide +kernel
def t51264 : CertTree := (.dual 10001 [(1667,p 0x2e990838841848a1082),(3333,p 0x4c842048a1082)] [])
theorem t51264_ok : checkTreeNode 12 85 10 [1,0,0,5,9,2,6,0,0,4,3] [] [] t51264 = true := by
  decide +kernel
def t51263 : CertTree := (.branch false t87195 [(1,t87196),(4,t87197),(7,t87198),(8,t87199)])
theorem t51263_ok : checkTreeNode 12 85 10 [1,0,9,5,0,2,6,0,0,4,3] [] [] t51263 = true := by
  dsimp only [t51263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87195_ok,t87196_ok,t87197_ok,t87198_ok,t87199_ok]
  decide +kernel
def t51262 : CertTree := (.advance 0 2 t87194)
theorem t51262_ok : checkTreeNode 12 85 10 [1,9,0,5,0,2,6,0,0,4,3] [] [] t51262 = true := by
  dsimp only [t51262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87194_ok]
  decide +kernel
def t51261 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t51261_ok : checkTreeNode 12 85 10 [1,0,0,5,0,2,6,0,0,4,3] [9] [] t51261 = true := by
  decide +kernel
def t51260 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t51260_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,0,9,8,4,3] [] [] t51260 = true := by
  decide +kernel
def t51259 : CertTree := (.conflictDup 2 4 5 7)
theorem t51259_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,9,0,8,4,3] [] [] t51259 = true := by
  decide +kernel
def t51258 : CertTree := (.conflictDup 2 4 4 6)
theorem t51258_ok : checkTreeNode 12 85 10 [1,0,6,5,9,2,0,0,8,4,3] [] [] t51258 = true := by
  decide +kernel
def t51257 : CertTree := (.conflictDup 1 3 8 11)
theorem t51257_ok : checkTreeNode 12 85 10 [1,9,6,5,0,2,0,0,8,4,3] [] [] t51257 = true := by
  decide +kernel
def t51256 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t51256_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,0,0,8,4,3] [9] [] t51256 = true := by
  decide +kernel
def t51255 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t51255_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,0,8,9,4,3] [] [] t51255 = true := by
  decide +kernel
def t51254 : CertTree := (.conflictDup 2 4 5 7)
theorem t51254_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,9,8,0,4,3] [] [] t51254 = true := by
  decide +kernel
def t51253 : CertTree := (.conflictDup 2 4 4 6)
theorem t51253_ok : checkTreeNode 12 85 10 [1,0,6,5,9,2,0,8,0,4,3] [] [] t51253 = true := by
  decide +kernel
def t51252 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t51252_ok : checkTreeNode 12 85 10 [1,9,6,5,0,2,0,8,0,4,3] [] [] t51252 = true := by
  decide +kernel
def t51251 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51251_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,0,8,0,4,3] [9] [] t51251 = true := by
  decide +kernel
def t51250 : CertTree := (.advance 5 7 t87193)
theorem t51250_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,0,9,4,3] [] [] t51250 = true := by
  dsimp only [t51250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87193_ok]
  decide +kernel
def t51249 : CertTree := (.advance 5 7 t87192)
theorem t51249_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,9,0,4,3] [] [] t51249 = true := by
  dsimp only [t51249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87192_ok]
  decide +kernel
def t51248 : CertTree := (.conflictDup 2 4 4 6)
theorem t51248_ok : checkTreeNode 12 85 10 [1,0,6,5,9,2,8,0,0,4,3] [] [] t51248 = true := by
  decide +kernel
def t51247 : CertTree := (.conflictDup 0 2 5 7)
theorem t51247_ok : checkTreeNode 12 85 10 [1,9,6,5,0,2,8,0,0,4,3] [] [] t51247 = true := by
  decide +kernel
def t51246 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t51246_ok : checkTreeNode 12 85 10 [1,0,6,5,0,2,8,0,0,4,3] [9] [] t51246 = true := by
  decide +kernel
def t26850 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t26850_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,8,6,4,3] [] [] t26850 = true := by
  decide +kernel
def t26849 : CertTree := (.conflictDup 5 7 8 10)
theorem t26849_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,8,0,6,4,3] [] [] t26849 = true := by
  decide +kernel
def t26848 : CertTree := (.conflictDup 3 5 8 11)
theorem t26848_ok : checkTreeNode 12 85 9 [1,0,0,5,8,2,0,0,6,4,3] [] [] t26848 = true := by
  decide +kernel
def t26847 : CertTree := (.conflictDup 2 4 8 11)
theorem t26847_ok : checkTreeNode 12 85 9 [1,0,8,5,0,2,0,0,6,4,3] [] [] t26847 = true := by
  decide +kernel
def t26846 : CertTree := (.advance 0 2 t51278)
theorem t26846_ok : checkTreeNode 12 85 9 [1,8,0,5,0,2,0,0,6,4,3] [] [] t26846 = true := by
  dsimp only [t26846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51278_ok]
  decide +kernel
def t26845 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26845_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,0,6,4,3] [8] [] t26845 = true := by
  decide +kernel
def t26844 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t26844_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,6,8,4,3] [] [] t26844 = true := by
  decide +kernel
def t26843 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t26843_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,8,6,0,4,3] [] [] t26843 = true := by
  decide +kernel
def t26842 : CertTree := (.branch false t51273 [(1,t51274),(2,t51275),(6,t51276),(8,t51277)])
theorem t26842_ok : checkTreeNode 12 85 9 [1,0,0,5,8,2,0,6,0,4,3] [] [] t26842 = true := by
  dsimp only [t26842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51273_ok,t51274_ok,t51275_ok,t51276_ok,t51277_ok]
  decide +kernel
def t26841 : CertTree := (.branch false t51268 [(1,t51269),(4,t51270),(6,t51271),(8,t51272)])
theorem t26841_ok : checkTreeNode 12 85 9 [1,0,8,5,0,2,0,6,0,4,3] [] [] t26841 = true := by
  dsimp only [t26841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51268_ok,t51269_ok,t51270_ok,t51271_ok,t51272_ok]
  decide +kernel
def t26840 : CertTree := (.advance 0 2 t51267)
theorem t26840_ok : checkTreeNode 12 85 9 [1,8,0,5,0,2,0,6,0,4,3] [] [] t26840 = true := by
  dsimp only [t26840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51267_ok]
  decide +kernel
def t26839 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26839_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,0,6,0,4,3] [8] [] t26839 = true := by
  decide +kernel
def t26838 : CertTree := (.branch false t51261 [(1,t51262),(2,t51263),(4,t51264),(7,t51265),(8,t51266)])
theorem t26838_ok : checkTreeNode 12 85 9 [1,0,0,5,0,2,6,0,0,4,3] [] [] t26838 = true := by
  dsimp only [t26838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51261_ok,t51262_ok,t51263_ok,t51264_ok,t51265_ok,t51266_ok]
  decide +kernel
def t26837 : CertTree := (.branch false t51256 [(1,t51257),(4,t51258),(6,t51259),(7,t51260)])
theorem t26837_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,0,8,4,3] [] [] t26837 = true := by
  dsimp only [t26837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51256_ok,t51257_ok,t51258_ok,t51259_ok,t51260_ok]
  decide +kernel
def t26836 : CertTree := (.branch false t51251 [(1,t51252),(4,t51253),(6,t51254),(8,t51255)])
theorem t26836_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,8,0,4,3] [] [] t26836 = true := by
  dsimp only [t26836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51251_ok,t51252_ok,t51253_ok,t51254_ok,t51255_ok]
  decide +kernel
def t26835 : CertTree := (.branch false t51246 [(1,t51247),(4,t51248),(7,t51249),(8,t51250)])
theorem t26835_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,8,0,0,4,3] [] [] t26835 = true := by
  dsimp only [t26835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51246_ok,t51247_ok,t51248_ok,t51249_ok,t51250_ok]
  decide +kernel
def t26834 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26834_ok : checkTreeNode 12 85 9 [1,0,6,5,8,2,0,0,0,4,3] [] [] t26834 = true := by
  decide +kernel
def t26833 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26833_ok : checkTreeNode 12 85 9 [1,8,6,5,0,2,0,0,0,4,3] [] [] t26833 = true := by
  decide +kernel
def t26832 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26832_ok : checkTreeNode 12 85 9 [1,0,6,5,0,2,0,0,0,4,3] [8] [] t26832 = true := by
  decide +kernel
def t13365 : CertTree := (.branch false t26845 [(1,t26846),(2,t26847),(4,t26848),(6,t26849),(7,t26850)])
theorem t13365_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,0,6,4,3] [] [] t13365 = true := by
  dsimp only [t13365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26845_ok,t26846_ok,t26847_ok,t26848_ok,t26849_ok,t26850_ok]
  decide +kernel
def t13364 : CertTree := (.branch false t26839 [(1,t26840),(2,t26841),(4,t26842),(6,t26843),(8,t26844)])
theorem t13364_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,6,0,4,3] [] [] t13364 = true := by
  dsimp only [t13364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26839_ok,t26840_ok,t26841_ok,t26842_ok,t26843_ok,t26844_ok]
  decide +kernel
def t13363 : CertTree := (.advance 5 7 t26838)
theorem t13363_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,6,0,0,4,3] [] [] t13363 = true := by
  dsimp only [t13363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26838_ok]
  decide +kernel
def t13362 : CertTree := (.branch false t26832 [(1,t26833),(4,t26834),(6,t26835),(7,t26836),(8,t26837)])
theorem t13362_ok : checkTreeNode 12 85 8 [1,0,6,5,0,2,0,0,0,4,3] [] [] t13362 = true := by
  dsimp only [t13362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26832_ok,t26833_ok,t26834_ok,t26835_ok,t26836_ok,t26837_ok]
  decide +kernel
def t5932 : CertTree := (.advance 9 11 t13365)
theorem t5932_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,6,4,3] [] [] t5932 = true := by
  dsimp only [t5932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13365_ok]
  decide +kernel
def t5931 : CertTree := (.advance 9 11 t13364)
theorem t5931_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,6,0,4,3] [] [] t5931 = true := by
  dsimp only [t5931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13364_ok]
  decide +kernel
def t5930 : CertTree := (.advance 9 11 t13363)
theorem t5930_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,6,0,0,4,3] [] [] t5930 = true := by
  dsimp only [t5930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13363_ok]
  decide +kernel
def t5929 : CertTree := (.dual 16 [(1,p 0x175d320e61072883906962882),(3,p 0x5d13c739848a1082),(1,p 0x111ce70a1082),(3,p 0x4210)] [])
theorem t5929_ok : checkTreeNode 12 85 7 [1,0,0,5,6,2,0,0,0,4,3] [] [] t5929 = true := by
  decide +kernel
def t5928 : CertTree := (.advance 9 11 t13362)
theorem t5928_ok : checkTreeNode 12 85 7 [1,0,6,5,0,2,0,0,0,4,3] [] [] t5928 = true := by
  dsimp only [t5928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13362_ok]
  decide +kernel
def t5927 : CertTree := (.conflictDup 0 2 9 11)
theorem t5927_ok : checkTreeNode 12 85 7 [1,6,0,5,0,2,0,0,0,4,3] [] [] t5927 = true := by
  decide +kernel
def t5926 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5926_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,0,4,3] [6] [] t5926 = true := by
  decide +kernel
def t2182 : CertTree := (.conflictDup 5 7 9 11)
theorem t2182_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,0,0,4,3] [] [] t2182 = true := by
  decide +kernel
def t2181 : CertTree := (.conflictDup 4 6 9 11)
theorem t2181_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,0,0,4,3] [] [] t2181 = true := by
  decide +kernel
def t2180 : CertTree := (.branch false t5926 [(1,t5927),(2,t5928),(4,t5929),(6,t5930),(7,t5931),(8,t5932)])
theorem t2180_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,0,0,4,3] [] [] t2180 = true := by
  dsimp only [t2180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5926_ok,t5927_ok,t5928_ok,t5929_ok,t5930_ok,t5931_ok,t5932_ok]
  decide +kernel
end Pure12L85
