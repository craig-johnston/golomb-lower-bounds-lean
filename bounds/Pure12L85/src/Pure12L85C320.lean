import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195266 : CertTree := (.conflictDup 6 8 8 10)
theorem t195266_ok : checkTreeNode 12 85 14 [1,5,0,12,11,3,4,13,9,8,2] [] [] t195266 = true := by
  decide +kernel
def t195265 : CertTree := (.conflictDup 0 3 8 11)
theorem t195265_ok : checkTreeNode 12 85 14 [1,5,13,12,11,3,4,0,9,8,2] [] [] t195265 = true := by
  decide +kernel
def t195264 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195264_ok : checkTreeNode 12 85 14 [1,5,0,12,11,3,4,0,9,8,2] [13] [] t195264 = true := by
  decide +kernel
def t195263 : CertTree := (.conflictDup 3 5 8 11)
theorem t195263_ok : checkTreeNode 12 85 14 [1,5,0,9,13,3,4,11,12,8,2] [] [] t195263 = true := by
  decide +kernel
def t195262 : CertTree := (.conflictDup 2 4 8 11)
theorem t195262_ok : checkTreeNode 12 85 14 [1,5,13,9,0,3,4,11,12,8,2] [] [] t195262 = true := by
  decide +kernel
def t195261 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195261_ok : checkTreeNode 12 85 14 [1,5,0,9,0,3,4,11,12,8,2] [13] [] t195261 = true := by
  decide +kernel
def t195260 : CertTree := (.conflictDup 3 6 8 11)
theorem t195260_ok : checkTreeNode 12 85 14 [1,5,0,9,11,3,4,12,13,8,2] [] [] t195260 = true := by
  decide +kernel
def t195259 : CertTree := (.conflictDup 0 3 5 8)
theorem t195259_ok : checkTreeNode 12 85 14 [1,5,13,9,11,3,4,12,0,8,2] [] [] t195259 = true := by
  decide +kernel
def t195258 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195258_ok : checkTreeNode 12 85 14 [1,5,0,9,11,3,4,12,0,8,2] [13] [] t195258 = true := by
  decide +kernel
def t195257 : CertTree := (.conflictDup 6 8 8 10)
theorem t195257_ok : checkTreeNode 12 85 14 [1,5,10,12,0,3,4,13,8,9,2] [] [] t195257 = true := by
  decide +kernel
def t195256 : CertTree := (.conflictDup 0 3 4 6)
theorem t195256_ok : checkTreeNode 12 85 14 [1,5,10,12,13,3,4,0,8,9,2] [] [] t195256 = true := by
  decide +kernel
def t195255 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195255_ok : checkTreeNode 12 85 14 [1,5,10,12,0,3,4,0,8,9,2] [13] [] t195255 = true := by
  decide +kernel
def t195254 : CertTree := (.conflictDup 1 3 6 8)
theorem t195254_ok : checkTreeNode 12 85 14 [1,5,12,8,0,3,4,13,10,9,2] [] [] t195254 = true := by
  decide +kernel
def t195253 : CertTree := (.conflictDup 3 5 8 11)
theorem t195253_ok : checkTreeNode 12 85 14 [1,5,12,8,13,3,4,0,10,9,2] [] [] t195253 = true := by
  decide +kernel
def t195252 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195252_ok : checkTreeNode 12 85 14 [1,5,12,8,0,3,4,0,10,9,2] [13] [] t195252 = true := by
  decide +kernel
def t195251 : CertTree := (.conflictDup 3 5 8 10)
theorem t195251_ok : checkTreeNode 12 85 14 [1,5,0,8,13,3,4,10,12,9,2] [] [] t195251 = true := by
  decide +kernel
def t195250 : CertTree := (.conflictDup 2 4 8 10)
theorem t195250_ok : checkTreeNode 12 85 14 [1,5,13,8,0,3,4,10,12,9,2] [] [] t195250 = true := by
  decide +kernel
def t195249 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195249_ok : checkTreeNode 12 85 14 [1,5,0,8,0,3,4,10,12,9,2] [13] [] t195249 = true := by
  decide +kernel
def t174288 : CertTree := (.conflictDup 5 8 8 11)
theorem t174288_ok : checkTreeNode 12 85 13 [1,5,0,0,11,3,4,12,9,8,2] [] [] t174288 = true := by
  decide +kernel
def t174287 : CertTree := (.branch false t195264 [(2,t195265),(7,t195266)])
theorem t174287_ok : checkTreeNode 12 85 13 [1,5,0,12,11,3,4,0,9,8,2] [] [] t174287 = true := by
  dsimp only [t174287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195264_ok,t195265_ok,t195266_ok]
  decide +kernel
def t174286 : CertTree := (.conflictDup 1 3 8 10)
theorem t174286_ok : checkTreeNode 12 85 13 [1,5,12,0,11,3,4,0,9,8,2] [] [] t174286 = true := by
  decide +kernel
def t174285 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t174285_ok : checkTreeNode 12 85 13 [1,5,0,0,11,3,4,0,9,8,2] [12] [] t174285 = true := by
  decide +kernel
def t174284 : CertTree := (.conflictDup 5 8 8 11)
theorem t174284_ok : checkTreeNode 12 85 13 [1,5,0,11,0,3,4,12,9,8,2] [] [] t174284 = true := by
  decide +kernel
def t174283 : CertTree := (.conflictDup 4 7 8 11)
theorem t174283_ok : checkTreeNode 12 85 13 [1,5,0,11,12,3,4,0,9,8,2] [] [] t174283 = true := by
  decide +kernel
def t174282 : CertTree := (.conflictDup 1 3 8 10)
theorem t174282_ok : checkTreeNode 12 85 13 [1,5,12,11,0,3,4,0,9,8,2] [] [] t174282 = true := by
  decide +kernel
def t174281 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174281_ok : checkTreeNode 12 85 13 [1,5,0,11,0,3,4,0,9,8,2] [12] [] t174281 = true := by
  decide +kernel
def t174280 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174280_ok : checkTreeNode 12 85 13 [1,5,0,11,0,3,4,9,12,8,2] [] [] t174280 = true := by
  decide +kernel
def t174279 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t174279_ok : checkTreeNode 12 85 13 [1,5,0,11,12,3,4,9,0,8,2] [] [] t174279 = true := by
  decide +kernel
def t174278 : CertTree := (.dual 2 [(1,p 0x94a4314a),(1,p 0x4a52)] [])
theorem t174278_ok : checkTreeNode 12 85 13 [1,5,12,11,0,3,4,9,0,8,2] [] [] t174278 = true := by
  decide +kernel
def t174277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174277_ok : checkTreeNode 12 85 13 [1,5,0,11,0,3,4,9,0,8,2] [12] [] t174277 = true := by
  decide +kernel
def t174276 : CertTree := (.conflictDup 5 8 8 10)
theorem t174276_ok : checkTreeNode 12 85 13 [1,5,0,9,0,3,4,12,11,8,2] [] [] t174276 = true := by
  decide +kernel
def t174275 : CertTree := (.conflictDup 3 5 8 11)
theorem t174275_ok : checkTreeNode 12 85 13 [1,5,0,9,12,3,4,0,11,8,2] [] [] t174275 = true := by
  decide +kernel
def t174274 : CertTree := (.conflictDup 2 4 8 11)
theorem t174274_ok : checkTreeNode 12 85 13 [1,5,12,9,0,3,4,0,11,8,2] [] [] t174274 = true := by
  decide +kernel
def t174273 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174273_ok : checkTreeNode 12 85 13 [1,5,0,9,0,3,4,0,11,8,2] [12] [] t174273 = true := by
  decide +kernel
def t174272 : CertTree := (.branch false t195261 [(2,t195262),(4,t195263)])
theorem t174272_ok : checkTreeNode 12 85 13 [1,5,0,9,0,3,4,11,12,8,2] [] [] t174272 = true := by
  dsimp only [t174272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195261_ok,t195262_ok,t195263_ok]
  decide +kernel
def t174271 : CertTree := (.conflictDup 4 6 6 8)
theorem t174271_ok : checkTreeNode 12 85 13 [1,5,0,9,12,3,4,11,0,8,2] [] [] t174271 = true := by
  decide +kernel
def t174270 : CertTree := (.conflictDup 0 3 5 8)
theorem t174270_ok : checkTreeNode 12 85 13 [1,5,12,9,0,3,4,11,0,8,2] [] [] t174270 = true := by
  decide +kernel
def t174269 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174269_ok : checkTreeNode 12 85 13 [1,5,0,9,0,3,4,11,0,8,2] [12] [] t174269 = true := by
  decide +kernel
def t174268 : CertTree := (.conflictDup 3 5 8 10)
theorem t174268_ok : checkTreeNode 12 85 13 [1,5,0,9,11,3,4,0,12,8,2] [] [] t174268 = true := by
  decide +kernel
def t174267 : CertTree := (.branch false t195258 [(2,t195259),(8,t195260)])
theorem t174267_ok : checkTreeNode 12 85 13 [1,5,0,9,11,3,4,12,0,8,2] [] [] t174267 = true := by
  dsimp only [t174267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195258_ok,t195259_ok,t195260_ok]
  decide +kernel
def t174266 : CertTree := (.conflictDup 0 3 4 7)
theorem t174266_ok : checkTreeNode 12 85 13 [1,5,12,9,11,3,4,0,0,8,2] [] [] t174266 = true := by
  decide +kernel
def t174265 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174265_ok : checkTreeNode 12 85 13 [1,5,0,9,11,3,4,0,0,8,2] [12] [] t174265 = true := by
  decide +kernel
def t174264 : CertTree := (.conflictDup 2 4 8 10)
theorem t174264_ok : checkTreeNode 12 85 13 [1,5,11,9,0,3,4,0,12,8,2] [] [] t174264 = true := by
  decide +kernel
def t174263 : CertTree := (.conflictDup 1 3 6 8)
theorem t174263_ok : checkTreeNode 12 85 13 [1,5,11,9,0,3,4,12,0,8,2] [] [] t174263 = true := by
  decide +kernel
def t174262 : CertTree := (.dual 4 [(1,p 0x174c841c420c)] [])
theorem t174262_ok : checkTreeNode 12 85 13 [1,5,11,9,12,3,4,0,0,8,2] [] [] t174262 = true := by
  decide +kernel
def t174261 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174261_ok : checkTreeNode 12 85 13 [1,5,11,9,0,3,4,0,0,8,2] [12] [] t174261 = true := by
  decide +kernel
def t174260 : CertTree := (.conflictDup 5 8 8 10)
theorem t174260_ok : checkTreeNode 12 85 13 [1,5,9,0,0,3,4,12,11,8,2] [] [] t174260 = true := by
  decide +kernel
def t174259 : CertTree := (.conflictDup 4 7 8 10)
theorem t174259_ok : checkTreeNode 12 85 13 [1,5,9,0,12,3,4,0,11,8,2] [] [] t174259 = true := by
  decide +kernel
def t174258 : CertTree := (.conflictDup 2 4 8 11)
theorem t174258_ok : checkTreeNode 12 85 13 [1,5,9,12,0,3,4,0,11,8,2] [] [] t174258 = true := by
  decide +kernel
def t174257 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t174257_ok : checkTreeNode 12 85 13 [1,5,9,0,0,3,4,0,11,8,2] [12] [] t174257 = true := by
  decide +kernel
def t174256 : CertTree := (.conflictDup 2 4 8 10)
theorem t174256_ok : checkTreeNode 12 85 13 [1,5,9,11,0,3,4,0,12,8,2] [] [] t174256 = true := by
  decide +kernel
def t174255 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t174255_ok : checkTreeNode 12 85 13 [1,5,9,11,0,3,4,12,0,8,2] [] [] t174255 = true := by
  decide +kernel
def t174254 : CertTree := (.conflictDup 0 3 4 6)
theorem t174254_ok : checkTreeNode 12 85 13 [1,5,9,11,12,3,4,0,0,8,2] [] [] t174254 = true := by
  decide +kernel
def t174253 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174253_ok : checkTreeNode 12 85 13 [1,5,9,11,0,3,4,0,0,8,2] [12] [] t174253 = true := by
  decide +kernel
def t174252 : CertTree := (.conflictDup 5 8 8 11)
theorem t174252_ok : checkTreeNode 12 85 13 [1,5,0,10,0,3,4,12,8,9,2] [] [] t174252 = true := by
  decide +kernel
def t174251 : CertTree := (.conflictDup 4 7 8 11)
theorem t174251_ok : checkTreeNode 12 85 13 [1,5,0,10,12,3,4,0,8,9,2] [] [] t174251 = true := by
  decide +kernel
def t174250 : CertTree := (.conflictDup 1 3 8 10)
theorem t174250_ok : checkTreeNode 12 85 13 [1,5,12,10,0,3,4,0,8,9,2] [] [] t174250 = true := by
  decide +kernel
def t174249 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174249_ok : checkTreeNode 12 85 13 [1,5,0,10,0,3,4,0,8,9,2] [12] [] t174249 = true := by
  decide +kernel
def t174248 : CertTree := (.conflictDup 5 8 8 11)
theorem t174248_ok : checkTreeNode 12 85 13 [1,5,10,0,0,3,4,12,8,9,2] [] [] t174248 = true := by
  decide +kernel
def t174247 : CertTree := (.conflictDup 4 7 8 11)
theorem t174247_ok : checkTreeNode 12 85 13 [1,5,10,0,12,3,4,0,8,9,2] [] [] t174247 = true := by
  decide +kernel
def t174246 : CertTree := (.branch false t195255 [(4,t195256),(7,t195257)])
theorem t174246_ok : checkTreeNode 12 85 13 [1,5,10,12,0,3,4,0,8,9,2] [] [] t174246 = true := by
  dsimp only [t174246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195255_ok,t195256_ok,t195257_ok]
  decide +kernel
def t174245 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t174245_ok : checkTreeNode 12 85 13 [1,5,10,0,0,3,4,0,8,9,2] [12] [] t174245 = true := by
  decide +kernel
def t174244 : CertTree := (.conflictDup 5 8 8 10)
theorem t174244_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,4,12,10,9,2] [] [] t174244 = true := by
  decide +kernel
def t174243 : CertTree := (.conflictDup 4 7 8 10)
theorem t174243_ok : checkTreeNode 12 85 13 [1,5,0,8,12,3,4,0,10,9,2] [] [] t174243 = true := by
  decide +kernel
def t174242 : CertTree := (.branch false t195252 [(4,t195253),(7,t195254)])
theorem t174242_ok : checkTreeNode 12 85 13 [1,5,12,8,0,3,4,0,10,9,2] [] [] t174242 = true := by
  dsimp only [t174242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195252_ok,t195253_ok,t195254_ok]
  decide +kernel
def t174241 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174241_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,4,0,10,9,2] [12] [] t174241 = true := by
  decide +kernel
def t174240 : CertTree := (.branch false t195249 [(2,t195250),(4,t195251)])
theorem t174240_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,4,10,12,9,2] [] [] t174240 = true := by
  dsimp only [t174240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195249_ok,t195250_ok,t195251_ok]
  decide +kernel
def t174239 : CertTree := (.dual 15 [(1,p 0x172d2816938b4984a4a3c718838c2)] [])
theorem t174239_ok : checkTreeNode 12 85 13 [1,5,0,8,12,3,4,10,0,9,2] [] [] t174239 = true := by
  decide +kernel
def t174238 : CertTree := (.conflictDup 1 3 5 8)
theorem t174238_ok : checkTreeNode 12 85 13 [1,5,12,8,0,3,4,10,0,9,2] [] [] t174238 = true := by
  decide +kernel
def t174237 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174237_ok : checkTreeNode 12 85 13 [1,5,0,8,0,3,4,10,0,9,2] [12] [] t174237 = true := by
  decide +kernel
def t174236 : CertTree := (.conflictDup 1 4 8 11)
theorem t174236_ok : checkTreeNode 12 85 13 [1,5,10,8,0,3,4,0,12,9,2] [] [] t174236 = true := by
  decide +kernel
def t174235 : CertTree := (.conflictDup 0 3 6 8)
theorem t174235_ok : checkTreeNode 12 85 13 [1,5,10,8,0,3,4,12,0,9,2] [] [] t174235 = true := by
  decide +kernel
def t174234 : CertTree := (.conflictDup 1 3 4 6)
theorem t174234_ok : checkTreeNode 12 85 13 [1,5,10,8,12,3,4,0,0,9,2] [] [] t174234 = true := by
  decide +kernel
def t174233 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174233_ok : checkTreeNode 12 85 13 [1,5,10,8,0,3,4,0,0,9,2] [12] [] t174233 = true := by
  decide +kernel
def t140335 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t140335_ok : checkTreeNode 12 85 12 [1,5,0,0,0,3,4,11,9,8,2] [] [] t140335 = true := by
  decide +kernel
def t140334 : CertTree := (.branch false t174285 [(2,t174286),(3,t174287),(7,t174288)])
theorem t140334_ok : checkTreeNode 12 85 12 [1,5,0,0,11,3,4,0,9,8,2] [] [] t140334 = true := by
  dsimp only [t140334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174285_ok,t174286_ok,t174287_ok,t174288_ok]
  decide +kernel
def t140333 : CertTree := (.branch false t174281 [(2,t174282),(4,t174283),(7,t174284)])
theorem t140333_ok : checkTreeNode 12 85 12 [1,5,0,11,0,3,4,0,9,8,2] [] [] t140333 = true := by
  dsimp only [t140333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174281_ok,t174282_ok,t174283_ok,t174284_ok]
  decide +kernel
def t140332 : CertTree := (.conflictDup 0 3 8 10)
theorem t140332_ok : checkTreeNode 12 85 12 [1,5,11,0,0,3,4,0,9,8,2] [] [] t140332 = true := by
  decide +kernel
def t140331 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t140331_ok : checkTreeNode 12 85 12 [1,5,0,0,0,3,4,0,9,8,2] [11] [] t140331 = true := by
  decide +kernel
def t140330 : CertTree := (.dual 7 [(1,p 0x44f24418820c2)] [])
theorem t140330_ok : checkTreeNode 12 85 12 [1,5,0,0,0,3,4,9,11,8,2] [] [] t140330 = true := by
  decide +kernel
def t140329 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t140329_ok : checkTreeNode 12 85 12 [1,5,0,0,11,3,4,9,0,8,2] [] [] t140329 = true := by
  decide +kernel
def t140328 : CertTree := (.branch false t174277 [(2,t174278),(4,t174279),(8,t174280)])
theorem t140328_ok : checkTreeNode 12 85 12 [1,5,0,11,0,3,4,9,0,8,2] [] [] t140328 = true := by
  dsimp only [t140328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174277_ok,t174278_ok,t174279_ok,t174280_ok]
  decide +kernel
def t140327 : CertTree := (.conflictDup 1 3 5 8)
theorem t140327_ok : checkTreeNode 12 85 12 [1,5,11,0,0,3,4,9,0,8,2] [] [] t140327 = true := by
  decide +kernel
def t140326 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t140326_ok : checkTreeNode 12 85 12 [1,5,0,0,0,3,4,9,0,8,2] [11] [] t140326 = true := by
  decide +kernel
def t140325 : CertTree := (.branch false t174273 [(2,t174274),(4,t174275),(7,t174276)])
theorem t140325_ok : checkTreeNode 12 85 12 [1,5,0,9,0,3,4,0,11,8,2] [] [] t140325 = true := by
  dsimp only [t140325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174273_ok,t174274_ok,t174275_ok,t174276_ok]
  decide +kernel
def t140324 : CertTree := (.branch false t174269 [(2,t174270),(4,t174271),(8,t174272)])
theorem t140324_ok : checkTreeNode 12 85 12 [1,5,0,9,0,3,4,11,0,8,2] [] [] t140324 = true := by
  dsimp only [t140324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174269_ok,t174270_ok,t174271_ok,t174272_ok]
  decide +kernel
def t140323 : CertTree := (.branch false t174265 [(2,t174266),(7,t174267),(8,t174268)])
theorem t140323_ok : checkTreeNode 12 85 12 [1,5,0,9,11,3,4,0,0,8,2] [] [] t140323 = true := by
  dsimp only [t140323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174265_ok,t174266_ok,t174267_ok,t174268_ok]
  decide +kernel
def t140322 : CertTree := (.branch false t174261 [(4,t174262),(7,t174263),(8,t174264)])
theorem t140322_ok : checkTreeNode 12 85 12 [1,5,11,9,0,3,4,0,0,8,2] [] [] t140322 = true := by
  dsimp only [t140322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174261_ok,t174262_ok,t174263_ok,t174264_ok]
  decide +kernel
def t140321 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140321_ok : checkTreeNode 12 85 12 [1,5,0,9,0,3,4,0,0,8,2] [11] [] t140321 = true := by
  decide +kernel
def t140320 : CertTree := (.branch false t174257 [(3,t174258),(4,t174259),(7,t174260)])
theorem t140320_ok : checkTreeNode 12 85 12 [1,5,9,0,0,3,4,0,11,8,2] [] [] t140320 = true := by
  dsimp only [t140320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174257_ok,t174258_ok,t174259_ok,t174260_ok]
  decide +kernel
def t140319 : CertTree := (.conflictDup 0 3 6 8)
theorem t140319_ok : checkTreeNode 12 85 12 [1,5,9,0,0,3,4,11,0,8,2] [] [] t140319 = true := by
  decide +kernel
def t140318 : CertTree := (.conflictDup 1 3 4 6)
theorem t140318_ok : checkTreeNode 12 85 12 [1,5,9,0,11,3,4,0,0,8,2] [] [] t140318 = true := by
  decide +kernel
def t140317 : CertTree := (.branch false t174253 [(4,t174254),(7,t174255),(8,t174256)])
theorem t140317_ok : checkTreeNode 12 85 12 [1,5,9,11,0,3,4,0,0,8,2] [] [] t140317 = true := by
  dsimp only [t140317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174253_ok,t174254_ok,t174255_ok,t174256_ok]
  decide +kernel
def t140316 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t140316_ok : checkTreeNode 12 85 12 [1,5,9,0,0,3,4,0,0,8,2] [11] [] t140316 = true := by
  decide +kernel
def t140315 : CertTree := (.branch false t174249 [(2,t174250),(4,t174251),(7,t174252)])
theorem t140315_ok : checkTreeNode 12 85 12 [1,5,0,10,0,3,4,0,8,9,2] [] [] t140315 = true := by
  dsimp only [t140315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174249_ok,t174250_ok,t174251_ok,t174252_ok]
  decide +kernel
def t140314 : CertTree := (.branch false t174245 [(3,t174246),(4,t174247),(7,t174248)])
theorem t140314_ok : checkTreeNode 12 85 12 [1,5,10,0,0,3,4,0,8,9,2] [] [] t140314 = true := by
  dsimp only [t140314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174245_ok,t174246_ok,t174247_ok,t174248_ok]
  decide +kernel
def t140313 : CertTree := (.conflictDup 5 8 8 10)
theorem t140313_ok : checkTreeNode 12 85 12 [1,5,0,9,0,3,4,11,8,10,2] [] [] t140313 = true := by
  decide +kernel
def t140312 : CertTree := (.conflictDup 3 5 8 11)
theorem t140312_ok : checkTreeNode 12 85 12 [1,5,0,9,11,3,4,0,8,10,2] [] [] t140312 = true := by
  decide +kernel
def t140311 : CertTree := (.conflictDup 2 4 8 11)
theorem t140311_ok : checkTreeNode 12 85 12 [1,5,11,9,0,3,4,0,8,10,2] [] [] t140311 = true := by
  decide +kernel
def t140310 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140310_ok : checkTreeNode 12 85 12 [1,5,0,9,0,3,4,0,8,10,2] [11] [] t140310 = true := by
  decide +kernel
def t140309 : CertTree := (.conflictDup 2 4 8 10)
theorem t140309_ok : checkTreeNode 12 85 12 [1,5,10,9,0,3,4,0,8,11,2] [] [] t140309 = true := by
  decide +kernel
def t140308 : CertTree := (.conflictDup 2 4 7 9)
theorem t140308_ok : checkTreeNode 12 85 12 [1,5,10,9,0,3,4,11,8,0,2] [] [] t140308 = true := by
  decide +kernel
def t140307 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t140307_ok : checkTreeNode 12 85 12 [1,5,10,9,11,3,4,0,8,0,2] [] [] t140307 = true := by
  decide +kernel
def t140306 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140306_ok : checkTreeNode 12 85 12 [1,5,10,9,0,3,4,0,8,0,2] [11] [] t140306 = true := by
  decide +kernel
def t140305 : CertTree := (.conflictDup 5 8 8 10)
theorem t140305_ok : checkTreeNode 12 85 12 [1,5,9,0,0,3,4,11,8,10,2] [] [] t140305 = true := by
  decide +kernel
def t140304 : CertTree := (.conflictDup 4 7 8 10)
theorem t140304_ok : checkTreeNode 12 85 12 [1,5,9,0,11,3,4,0,8,10,2] [] [] t140304 = true := by
  decide +kernel
def t140303 : CertTree := (.conflictDup 2 4 8 11)
theorem t140303_ok : checkTreeNode 12 85 12 [1,5,9,11,0,3,4,0,8,10,2] [] [] t140303 = true := by
  decide +kernel
def t140302 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t140302_ok : checkTreeNode 12 85 12 [1,5,9,0,0,3,4,0,8,10,2] [11] [] t140302 = true := by
  decide +kernel
def t140301 : CertTree := (.conflictDup 2 4 8 10)
theorem t140301_ok : checkTreeNode 12 85 12 [1,5,9,10,0,3,4,0,8,11,2] [] [] t140301 = true := by
  decide +kernel
def t140300 : CertTree := (.conflictDup 2 4 7 9)
theorem t140300_ok : checkTreeNode 12 85 12 [1,5,9,10,0,3,4,11,8,0,2] [] [] t140300 = true := by
  decide +kernel
def t140299 : CertTree := (.conflictDup 1 3 4 6)
theorem t140299_ok : checkTreeNode 12 85 12 [1,5,9,10,11,3,4,0,8,0,2] [] [] t140299 = true := by
  decide +kernel
def t140298 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140298_ok : checkTreeNode 12 85 12 [1,5,9,10,0,3,4,0,8,0,2] [11] [] t140298 = true := by
  decide +kernel
def t140297 : CertTree := (.branch false t174241 [(2,t174242),(4,t174243),(7,t174244)])
theorem t140297_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,0,10,9,2] [] [] t140297 = true := by
  dsimp only [t140297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174241_ok,t174242_ok,t174243_ok,t174244_ok]
  decide +kernel
def t140296 : CertTree := (.branch false t174237 [(2,t174238),(4,t174239),(8,t174240)])
theorem t140296_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,10,0,9,2] [] [] t140296 = true := by
  dsimp only [t140296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174237_ok,t174238_ok,t174239_ok,t174240_ok]
  decide +kernel
def t140295 : CertTree := (.branch false t174233 [(4,t174234),(7,t174235),(8,t174236)])
theorem t140295_ok : checkTreeNode 12 85 12 [1,5,10,8,0,3,4,0,0,9,2] [] [] t140295 = true := by
  dsimp only [t140295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174233_ok,t174234_ok,t174235_ok,t174236_ok]
  decide +kernel
def t140294 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t140294_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,11,9,10,2] [] [] t140294 = true := by
  decide +kernel
def t140293 : CertTree := (.conflictDup 3 5 8 10)
theorem t140293_ok : checkTreeNode 12 85 12 [1,5,0,8,11,3,4,0,9,10,2] [] [] t140293 = true := by
  decide +kernel
def t140292 : CertTree := (.conflictDup 2 4 8 10)
theorem t140292_ok : checkTreeNode 12 85 12 [1,5,11,8,0,3,4,0,9,10,2] [] [] t140292 = true := by
  decide +kernel
def t140291 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140291_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,0,9,10,2] [11] [] t140291 = true := by
  decide +kernel
def t140290 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140290_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,9,11,10,2] [] [] t140290 = true := by
  decide +kernel
def t140289 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t140289_ok : checkTreeNode 12 85 12 [1,5,0,8,11,3,4,9,0,10,2] [] [] t140289 = true := by
  decide +kernel
def t140288 : CertTree := (.conflictDup 1 3 5 8)
theorem t140288_ok : checkTreeNode 12 85 12 [1,5,11,8,0,3,4,9,0,10,2] [] [] t140288 = true := by
  decide +kernel
def t140287 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140287_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,4,9,0,10,2] [11] [] t140287 = true := by
  decide +kernel
def t140286 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t140286_ok : checkTreeNode 12 85 12 [1,5,8,0,0,3,4,11,9,10,2] [] [] t140286 = true := by
  decide +kernel
def t140285 : CertTree := (.conflictDup 0 3 4 6)
theorem t140285_ok : checkTreeNode 12 85 12 [1,5,8,0,11,3,4,0,9,10,2] [] [] t140285 = true := by
  decide +kernel
def t140284 : CertTree := (.conflictDup 2 4 8 10)
theorem t140284_ok : checkTreeNode 12 85 12 [1,5,8,11,0,3,4,0,9,10,2] [] [] t140284 = true := by
  decide +kernel
def t140283 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t140283_ok : checkTreeNode 12 85 12 [1,5,8,0,0,3,4,0,9,10,2] [11] [] t140283 = true := by
  decide +kernel
def t101473 : CertTree := (.branch false t140331 [(2,t140332),(3,t140333),(4,t140334),(7,t140335)])
theorem t101473_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,4,0,9,8,2] [] [] t101473 = true := by
  dsimp only [t101473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140331_ok,t140332_ok,t140333_ok,t140334_ok,t140335_ok]
  decide +kernel
def t101472 : CertTree := (.branch false t140326 [(2,t140327),(3,t140328),(4,t140329),(8,t140330)])
theorem t101472_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,4,9,0,8,2] [] [] t101472 = true := by
  dsimp only [t101472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140326_ok,t140327_ok,t140328_ok,t140329_ok,t140330_ok]
  decide +kernel
def t101471 : CertTree := (.branch false t140321 [(2,t140322),(4,t140323),(7,t140324),(8,t140325)])
theorem t101471_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,0,0,8,2] [] [] t101471 = true := by
  dsimp only [t101471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140321_ok,t140322_ok,t140323_ok,t140324_ok,t140325_ok]
  decide +kernel
def t101470 : CertTree := (.branch false t140316 [(3,t140317),(4,t140318),(7,t140319),(8,t140320)])
theorem t101470_ok : checkTreeNode 12 85 11 [1,5,9,0,0,3,4,0,0,8,2] [] [] t101470 = true := by
  dsimp only [t101470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140316_ok,t140317_ok,t140318_ok,t140319_ok,t140320_ok]
  decide +kernel
def t101469 : CertTree := (.conflictDup 5 8 8 10)
theorem t101469_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,4,10,8,9,2] [] [] t101469 = true := by
  decide +kernel
def t101468 : CertTree := (.conflictDup 4 7 8 10)
theorem t101468_ok : checkTreeNode 12 85 11 [1,5,0,0,10,3,4,0,8,9,2] [] [] t101468 = true := by
  decide +kernel
def t101467 : CertTree := (.advance 9 11 t140315)
theorem t101467_ok : checkTreeNode 12 85 11 [1,5,0,10,0,3,4,0,8,9,2] [] [] t101467 = true := by
  dsimp only [t101467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140315_ok]
  decide +kernel
def t101466 : CertTree := (.advance 9 11 t140314)
theorem t101466_ok : checkTreeNode 12 85 11 [1,5,10,0,0,3,4,0,8,9,2] [] [] t101466 = true := by
  dsimp only [t101466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140314_ok]
  decide +kernel
def t101465 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t101465_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,4,0,8,9,2] [10] [] t101465 = true := by
  decide +kernel
def t101464 : CertTree := (.conflictDup 4 6 9 11)
theorem t101464_ok : checkTreeNode 12 85 11 [1,5,0,0,9,3,4,0,8,10,2] [] [] t101464 = true := by
  decide +kernel
def t101463 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101463_ok : checkTreeNode 12 85 11 [1,5,0,0,9,3,4,10,8,0,2] [] [] t101463 = true := by
  decide +kernel
def t101462 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101462_ok : checkTreeNode 12 85 11 [1,5,0,10,9,3,4,0,8,0,2] [] [] t101462 = true := by
  decide +kernel
def t101461 : CertTree := (.conflictDup 0 3 4 7)
theorem t101461_ok : checkTreeNode 12 85 11 [1,5,10,0,9,3,4,0,8,0,2] [] [] t101461 = true := by
  decide +kernel
def t101460 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t101460_ok : checkTreeNode 12 85 11 [1,5,0,0,9,3,4,0,8,0,2] [10] [] t101460 = true := by
  decide +kernel
def t101459 : CertTree := (.branch false t140310 [(2,t140311),(4,t140312),(7,t140313)])
theorem t101459_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,0,8,10,2] [] [] t101459 = true := by
  dsimp only [t101459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140310_ok,t140311_ok,t140312_ok,t140313_ok]
  decide +kernel
def t101458 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101458_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,10,8,0,2] [] [] t101458 = true := by
  decide +kernel
def t101457 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101457_ok : checkTreeNode 12 85 11 [1,5,0,9,10,3,4,0,8,0,2] [] [] t101457 = true := by
  decide +kernel
def t101456 : CertTree := (.branch false t140306 [(4,t140307),(7,t140308),(9,t140309)])
theorem t101456_ok : checkTreeNode 12 85 11 [1,5,10,9,0,3,4,0,8,0,2] [] [] t101456 = true := by
  dsimp only [t101456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140306_ok,t140307_ok,t140308_ok,t140309_ok]
  decide +kernel
def t101455 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101455_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,0,8,0,2] [10] [] t101455 = true := by
  decide +kernel
def t101454 : CertTree := (.branch false t140302 [(3,t140303),(4,t140304),(7,t140305)])
theorem t101454_ok : checkTreeNode 12 85 11 [1,5,9,0,0,3,4,0,8,10,2] [] [] t101454 = true := by
  dsimp only [t101454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140302_ok,t140303_ok,t140304_ok,t140305_ok]
  decide +kernel
def t101453 : CertTree := (.conflictDup 1 3 6 8)
theorem t101453_ok : checkTreeNode 12 85 11 [1,5,9,0,0,3,4,10,8,0,2] [] [] t101453 = true := by
  decide +kernel
def t101452 : CertTree := (.dual 10007 [(429,p 0xb96a4972d0716830941488e41872083902),(285,p 0x5ca52499083884182108),(2429,p 0x16a5084202108)] [])
theorem t101452_ok : checkTreeNode 12 85 11 [1,5,9,0,10,3,4,0,8,0,2] [] [] t101452 = true := by
  decide +kernel
def t101451 : CertTree := (.branch false t140298 [(4,t140299),(7,t140300),(9,t140301)])
theorem t101451_ok : checkTreeNode 12 85 11 [1,5,9,10,0,3,4,0,8,0,2] [] [] t101451 = true := by
  dsimp only [t101451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140298_ok,t140299_ok,t140300_ok,t140301_ok]
  decide +kernel
def t101450 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101450_ok : checkTreeNode 12 85 11 [1,5,9,0,0,3,4,0,8,0,2] [10] [] t101450 = true := by
  decide +kernel
def t101449 : CertTree := (.conflictDup 6 8 9 11)
theorem t101449_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,8,0,10,2] [] [] t101449 = true := by
  decide +kernel
def t101448 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101448_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,8,10,0,2] [] [] t101448 = true := by
  decide +kernel
def t101447 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t101447_ok : checkTreeNode 12 85 11 [1,5,0,9,10,3,4,8,0,0,2] [] [] t101447 = true := by
  decide +kernel
def t101446 : CertTree := (.conflictDup 1 3 5 8)
theorem t101446_ok : checkTreeNode 12 85 11 [1,5,10,9,0,3,4,8,0,0,2] [] [] t101446 = true := by
  decide +kernel
def t101445 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101445_ok : checkTreeNode 12 85 11 [1,5,0,9,0,3,4,8,0,0,2] [10] [] t101445 = true := by
  decide +kernel
def t101444 : CertTree := (.advance 9 11 t140297)
theorem t101444_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,0,10,9,2] [] [] t101444 = true := by
  dsimp only [t101444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140297_ok]
  decide +kernel
def t101443 : CertTree := (.advance 9 11 t140296)
theorem t101443_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,10,0,9,2] [] [] t101443 = true := by
  dsimp only [t101443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140296_ok]
  decide +kernel
def t101442 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t101442_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,4,0,0,9,2] [] [] t101442 = true := by
  decide +kernel
def t101441 : CertTree := (.advance 9 11 t140295)
theorem t101441_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,4,0,0,9,2] [] [] t101441 = true := by
  dsimp only [t101441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140295_ok]
  decide +kernel
def t101440 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t101440_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,0,0,9,2] [10] [] t101440 = true := by
  decide +kernel
def t101439 : CertTree := (.branch false t140291 [(2,t140292),(4,t140293),(7,t140294)])
theorem t101439_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,0,9,10,2] [] [] t101439 = true := by
  dsimp only [t101439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140291_ok,t140292_ok,t140293_ok,t140294_ok]
  decide +kernel
def t101438 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101438_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,10,9,0,2] [] [] t101438 = true := by
  decide +kernel
def t101437 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101437_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,4,0,9,0,2] [] [] t101437 = true := by
  decide +kernel
def t101436 : CertTree := (.dual 5 [(1,p 0x172d49264a0e21061e3148)] [])
theorem t101436_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,4,0,9,0,2] [] [] t101436 = true := by
  decide +kernel
def t101435 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101435_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,0,9,0,2] [10] [] t101435 = true := by
  decide +kernel
def t101434 : CertTree := (.branch false t140287 [(2,t140288),(4,t140289),(8,t140290)])
theorem t101434_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,9,0,10,2] [] [] t101434 = true := by
  dsimp only [t101434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140287_ok,t140288_ok,t140289_ok,t140290_ok]
  decide +kernel
def t101433 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101433_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,9,10,0,2] [] [] t101433 = true := by
  decide +kernel
def t101432 : CertTree := (.conflictDup 4 6 6 8)
theorem t101432_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,4,9,0,0,2] [] [] t101432 = true := by
  decide +kernel
def t101431 : CertTree := (.conflictDup 0 3 5 8)
theorem t101431_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,4,9,0,0,2] [] [] t101431 = true := by
  decide +kernel
def t101430 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101430_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,4,9,0,0,2] [10] [] t101430 = true := by
  decide +kernel
def t101429 : CertTree := (.branch false t140283 [(3,t140284),(4,t140285),(7,t140286)])
theorem t101429_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,4,0,9,10,2] [] [] t101429 = true := by
  dsimp only [t101429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140283_ok,t140284_ok,t140285_ok,t140286_ok]
  decide +kernel
def t101428 : CertTree := (.conflictDup 0 3 6 8)
theorem t101428_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,4,10,9,0,2] [] [] t101428 = true := by
  decide +kernel
def t101427 : CertTree := (.conflictDup 1 3 4 6)
theorem t101427_ok : checkTreeNode 12 85 11 [1,5,8,0,10,3,4,0,9,0,2] [] [] t101427 = true := by
  decide +kernel
def t101426 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t101426_ok : checkTreeNode 12 85 11 [1,5,8,10,0,3,4,0,9,0,2] [] [] t101426 = true := by
  decide +kernel
def t101425 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101425_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,4,0,9,0,2] [10] [] t101425 = true := by
  decide +kernel
def t63461 : CertTree := (.advance 9 11 t101473)
theorem t63461_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,0,9,8,2] [] [] t63461 = true := by
  dsimp only [t63461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101473_ok]
  decide +kernel
def t63460 : CertTree := (.advance 9 11 t101472)
theorem t63460_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,9,0,8,2] [] [] t63460 = true := by
  dsimp only [t63460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101472_ok]
  decide +kernel
def t63459 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t63459_ok : checkTreeNode 12 85 10 [1,5,0,0,9,3,4,0,0,8,2] [] [] t63459 = true := by
  decide +kernel
def t63458 : CertTree := (.advance 9 11 t101471)
theorem t63458_ok : checkTreeNode 12 85 10 [1,5,0,9,0,3,4,0,0,8,2] [] [] t63458 = true := by
  dsimp only [t63458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101471_ok]
  decide +kernel
def t63457 : CertTree := (.advance 9 11 t101470)
theorem t63457_ok : checkTreeNode 12 85 10 [1,5,9,0,0,3,4,0,0,8,2] [] [] t63457 = true := by
  dsimp only [t63457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101470_ok]
  decide +kernel
def t63456 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t63456_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,0,0,8,2] [9] [] t63456 = true := by
  decide +kernel
def t63455 : CertTree := (.branch false t101465 [(2,t101466),(3,t101467),(4,t101468),(7,t101469)])
theorem t63455_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,0,8,9,2] [] [] t63455 = true := by
  dsimp only [t63455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101465_ok,t101466_ok,t101467_ok,t101468_ok,t101469_ok]
  decide +kernel
def t63454 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c5a8c4d134418820c2),(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t63454_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,9,8,0,2] [] [] t63454 = true := by
  decide +kernel
def t63453 : CertTree := (.branch false t101460 [(2,t101461),(3,t101462),(7,t101463),(9,t101464)])
theorem t63453_ok : checkTreeNode 12 85 10 [1,5,0,0,9,3,4,0,8,0,2] [] [] t63453 = true := by
  dsimp only [t63453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101460_ok,t101461_ok,t101462_ok,t101463_ok,t101464_ok]
  decide +kernel
def t63452 : CertTree := (.branch false t101455 [(2,t101456),(4,t101457),(7,t101458),(9,t101459)])
theorem t63452_ok : checkTreeNode 12 85 10 [1,5,0,9,0,3,4,0,8,0,2] [] [] t63452 = true := by
  dsimp only [t63452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101455_ok,t101456_ok,t101457_ok,t101458_ok,t101459_ok]
  decide +kernel
def t63451 : CertTree := (.branch false t101450 [(3,t101451),(4,t101452),(7,t101453),(9,t101454)])
theorem t63451_ok : checkTreeNode 12 85 10 [1,5,9,0,0,3,4,0,8,0,2] [] [] t63451 = true := by
  dsimp only [t63451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101450_ok,t101451_ok,t101452_ok,t101453_ok,t101454_ok]
  decide +kernel
def t63450 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t63450_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,0,8,0,2] [9] [] t63450 = true := by
  decide +kernel
def t63449 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t63449_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,8,0,9,2] [] [] t63449 = true := by
  decide +kernel
def t63448 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c5a8c4d134418820c2),(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t63448_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,8,9,0,2] [] [] t63448 = true := by
  decide +kernel
def t63447 : CertTree := (.conflictDup 4 6 6 8)
theorem t63447_ok : checkTreeNode 12 85 10 [1,5,0,0,9,3,4,8,0,0,2] [] [] t63447 = true := by
  decide +kernel
def t63446 : CertTree := (.branch false t101445 [(2,t101446),(4,t101447),(8,t101448),(9,t101449)])
theorem t63446_ok : checkTreeNode 12 85 10 [1,5,0,9,0,3,4,8,0,0,2] [] [] t63446 = true := by
  dsimp only [t63446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101445_ok,t101446_ok,t101447_ok,t101448_ok,t101449_ok]
  decide +kernel
def t63445 : CertTree := (.conflictDup 0 3 5 8)
theorem t63445_ok : checkTreeNode 12 85 10 [1,5,9,0,0,3,4,8,0,0,2] [] [] t63445 = true := by
  decide +kernel
def t63444 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t63444_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,4,8,0,0,2] [9] [] t63444 = true := by
  decide +kernel
def t63443 : CertTree := (.branch false t101440 [(2,t101441),(4,t101442),(7,t101443),(8,t101444)])
theorem t63443_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,4,0,0,9,2] [] [] t63443 = true := by
  dsimp only [t63443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101440_ok,t101441_ok,t101442_ok,t101443_ok,t101444_ok]
  decide +kernel
def t63442 : CertTree := (.branch false t101435 [(2,t101436),(4,t101437),(7,t101438),(9,t101439)])
theorem t63442_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,4,0,9,0,2] [] [] t63442 = true := by
  dsimp only [t63442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101435_ok,t101436_ok,t101437_ok,t101438_ok,t101439_ok]
  decide +kernel
def t63441 : CertTree := (.branch false t101430 [(2,t101431),(4,t101432),(8,t101433),(9,t101434)])
theorem t63441_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,4,9,0,0,2] [] [] t63441 = true := by
  dsimp only [t63441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101430_ok,t101431_ok,t101432_ok,t101433_ok,t101434_ok]
  decide +kernel
def t63440 : CertTree := (.dual 40 [(2,p 0x175d72d071683094144a083c718838c2),(1,p 0x5d74c841c420c24418820c2),(4,p 0x174c842018c6),(4,p 0x2e4a52)] [])
theorem t63440_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,4,0,0,0,2] [] [] t63440 = true := by
  decide +kernel
def t63439 : CertTree := (.dual 5 [(1,p 0x2eba64a0e21061e3148)] [])
theorem t63439_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,4,0,0,0,2] [] [] t63439 = true := by
  decide +kernel
def t63438 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63438_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,4,0,0,0,2] [9] [] t63438 = true := by
  decide +kernel
def t63437 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t63437_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,4,0,0,9,2] [] [] t63437 = true := by
  decide +kernel
def t63436 : CertTree := (.branch false t101425 [(3,t101426),(4,t101427),(7,t101428),(9,t101429)])
theorem t63436_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,4,0,9,0,2] [] [] t63436 = true := by
  dsimp only [t63436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101425_ok,t101426_ok,t101427_ok,t101428_ok,t101429_ok]
  decide +kernel
def t63435 : CertTree := (.conflictDup 1 3 6 8)
theorem t63435_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,4,9,0,0,2] [] [] t63435 = true := by
  decide +kernel
def t63434 : CertTree := (.dual 10003 [(435,p 0x175d72d0716830a41488e41872083902),(2608,p 0x174c84202108)] [])
theorem t63434_ok : checkTreeNode 12 85 10 [1,5,8,0,9,3,4,0,0,0,2] [] [] t63434 = true := by
  decide +kernel
def t63433 : CertTree := (.dual 5 [(1,p 0x2eba64a0e21061e3148)] [])
theorem t63433_ok : checkTreeNode 12 85 10 [1,5,8,9,0,3,4,0,0,0,2] [] [] t63433 = true := by
  decide +kernel
def t63432 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e25062278c41852082902),(1,p 0x2ebae4a0e21061e68a41842082102),(2,p 0x2ebae420e21061e68841842082102),(3,p 0x175d121071a2908),(1,p 0x5a942108162108)] [])
theorem t63432_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,4,0,0,0,2] [9] [] t63432 = true := by
  decide +kernel
def t33862 : CertTree := (.branch false t63456 [(2,t63457),(3,t63458),(4,t63459),(7,t63460),(8,t63461)])
theorem t33862_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,4,0,0,8,2] [] [] t33862 = true := by
  dsimp only [t33862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63456_ok,t63457_ok,t63458_ok,t63459_ok,t63460_ok,t63461_ok]
  decide +kernel
def t33861 : CertTree := (.branch false t63450 [(2,t63451),(3,t63452),(4,t63453),(7,t63454),(9,t63455)])
theorem t33861_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,4,0,8,0,2] [] [] t33861 = true := by
  dsimp only [t33861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63450_ok,t63451_ok,t63452_ok,t63453_ok,t63454_ok,t63455_ok]
  decide +kernel
def t33860 : CertTree := (.branch false t63444 [(2,t63445),(3,t63446),(4,t63447),(8,t63448),(9,t63449)])
theorem t33860_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,4,8,0,0,2] [] [] t33860 = true := by
  dsimp only [t33860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63444_ok,t63445_ok,t63446_ok,t63447_ok,t63448_ok,t63449_ok]
  decide +kernel
def t33859 : CertTree := (.dual 10005 [(417,p 0x2ebae5a0e2d061282913c718838c2),(833,p 0x175d1210710830b1c318818c2),(1250,p 0x5d321081218c6)] [])
theorem t33859_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,4,0,0,0,2] [] [] t33859 = true := by
  decide +kernel
def t33858 : CertTree := (.branch false t63438 [(2,t63439),(4,t63440),(7,t63441),(8,t63442),(9,t63443)])
theorem t33858_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,4,0,0,0,2] [] [] t33858 = true := by
  dsimp only [t33858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63438_ok,t63439_ok,t63440_ok,t63441_ok,t63442_ok,t63443_ok]
  decide +kernel
def t33857 : CertTree := (.branch false t63432 [(3,t63433),(4,t63434),(7,t63435),(8,t63436),(9,t63437)])
theorem t33857_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,4,0,0,0,2] [] [] t33857 = true := by
  dsimp only [t33857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63432_ok,t63433_ok,t63434_ok,t63435_ok,t63436_ok,t63437_ok]
  decide +kernel
def t33856 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t33856_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,4,0,0,0,2] [8] [] t33856 = true := by
  decide +kernel
def t17049 : CertTree := (.branch false t33856 [(2,t33857),(3,t33858),(4,t33859),(7,t33860),(8,t33861),(9,t33862)])
theorem t17049_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,4,0,0,0,2] [] [] t17049 = true := by
  dsimp only [t17049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33856_ok,t33857_ok,t33858_ok,t33859_ok,t33860_ok,t33861_ok,t33862_ok]
  decide +kernel
def t7928 : CertTree := (.advance 5 7 t17049)
theorem t7928_ok : checkTreeNode 12 85 7 [1,5,0,0,0,3,4,0,0,0,2] [] [] t7928 = true := by
  dsimp only [t7928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17049_ok]
  decide +kernel
def t3036 : CertTree := (.advance 0 2 t7928)
theorem t3036_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,4,0,0,0,2] [] [] t3036 = true := by
  dsimp only [t3036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7928_ok]
  decide +kernel
end Pure12L85
