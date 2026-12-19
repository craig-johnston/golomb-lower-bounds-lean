import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206562 : CertTree := (.conflictDup 3 6 8 11)
theorem t206562_ok : checkTreeNode 12 85 15 [1,9,0,4,8,7,6,11,14,3,2] [] [] t206562 = true := by
  decide +kernel
def t206561 : CertTree := (.conflictDup 0 3 5 8)
theorem t206561_ok : checkTreeNode 12 85 15 [1,9,14,4,8,7,6,11,0,3,2] [] [] t206561 = true := by
  decide +kernel
def t206560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206560_ok : checkTreeNode 12 85 15 [1,9,0,4,8,7,6,11,0,3,2] [14] [] t206560 = true := by
  decide +kernel
def t206559 : CertTree := (.conflictDup 4 7 7 11)
theorem t206559_ok : checkTreeNode 12 85 15 [1,8,0,4,7,14,6,12,10,3,2] [] [] t206559 = true := by
  decide +kernel
def t206558 : CertTree := (.conflictDup 0 4 7 11)
theorem t206558_ok : checkTreeNode 12 85 15 [1,8,14,4,7,0,6,12,10,3,2] [] [] t206558 = true := by
  decide +kernel
def t206557 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206557_ok : checkTreeNode 12 85 15 [1,8,0,4,7,0,6,12,10,3,2] [14] [] t206557 = true := by
  decide +kernel
def t206556 : CertTree := (.conflictDup 3 7 7 11)
theorem t206556_ok : checkTreeNode 12 85 15 [1,8,0,4,7,12,6,14,10,3,2] [] [] t206556 = true := by
  decide +kernel
def t206555 : CertTree := (.conflictDup 2 4 5 7)
theorem t206555_ok : checkTreeNode 12 85 15 [1,8,14,4,7,12,6,0,10,3,2] [] [] t206555 = true := by
  decide +kernel
def t206554 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206554_ok : checkTreeNode 12 85 15 [1,8,0,4,7,12,6,0,10,3,2] [14] [] t206554 = true := by
  decide +kernel
def t206553 : CertTree := (.conflictDup 1 4 7 9)
theorem t206553_ok : checkTreeNode 12 85 15 [1,8,12,4,7,0,6,14,10,3,2] [] [] t206553 = true := by
  decide +kernel
def t206552 : CertTree := (.conflictDup 1 3 5 7)
theorem t206552_ok : checkTreeNode 12 85 15 [1,8,12,4,7,14,6,0,10,3,2] [] [] t206552 = true := by
  decide +kernel
def t206551 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206551_ok : checkTreeNode 12 85 15 [1,8,12,4,7,0,6,0,10,3,2] [14] [] t206551 = true := by
  decide +kernel
def t206550 : CertTree := (.conflictDup 0 4 7 11)
theorem t206550_ok : checkTreeNode 12 85 15 [1,8,14,4,7,13,6,10,12,3,2] [] [] t206550 = true := by
  decide +kernel
def t206549 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t206549_ok : checkTreeNode 12 85 15 [1,8,0,4,7,13,6,10,12,3,2] [14] [] t206549 = true := by
  decide +kernel
def t197284 : CertTree := (.branch false t206560 [(2,t206561),(8,t206562)])
theorem t197284_ok : checkTreeNode 12 85 14 [1,9,0,4,8,7,6,11,0,3,2] [] [] t197284 = true := by
  dsimp only [t197284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206560_ok,t206561_ok,t206562_ok]
  decide +kernel
def t197283 : CertTree := (.conflictDup 4 6 7 9)
theorem t197283_ok : checkTreeNode 12 85 14 [1,9,0,4,7,13,6,8,12,3,2] [] [] t197283 = true := by
  decide +kernel
def t197282 : CertTree := (.conflictDup 2 4 8 11)
theorem t197282_ok : checkTreeNode 12 85 14 [1,9,13,4,7,0,6,8,12,3,2] [] [] t197282 = true := by
  decide +kernel
def t197281 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197281_ok : checkTreeNode 12 85 14 [1,9,0,4,7,0,6,8,12,3,2] [13] [] t197281 = true := by
  decide +kernel
def t197280 : CertTree := (.conflictDup 5 7 8 11)
theorem t197280_ok : checkTreeNode 12 85 14 [1,9,0,4,7,12,6,8,13,3,2] [] [] t197280 = true := by
  decide +kernel
def t197279 : CertTree := (.conflictDup 1 4 5 8)
theorem t197279_ok : checkTreeNode 12 85 14 [1,9,13,4,7,12,6,8,0,3,2] [] [] t197279 = true := by
  decide +kernel
def t197278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197278_ok : checkTreeNode 12 85 14 [1,9,0,4,7,12,6,8,0,3,2] [13] [] t197278 = true := by
  decide +kernel
def t197277 : CertTree := (.conflictDup 2 4 8 10)
theorem t197277_ok : checkTreeNode 12 85 14 [1,9,12,4,7,0,6,8,13,3,2] [] [] t197277 = true := by
  decide +kernel
def t197276 : CertTree := (.conflictDup 0 4 4 7)
theorem t197276_ok : checkTreeNode 12 85 14 [1,9,12,4,7,13,6,8,0,3,2] [] [] t197276 = true := by
  decide +kernel
def t197275 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197275_ok : checkTreeNode 12 85 14 [1,9,12,4,7,0,6,8,0,3,2] [13] [] t197275 = true := by
  decide +kernel
def t197274 : CertTree := (.conflictDup 6 8 8 11)
theorem t197274_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,6,12,13,3,2] [] [] t197274 = true := by
  decide +kernel
def t197273 : CertTree := (.conflictDup 1 4 5 8)
theorem t197273_ok : checkTreeNode 12 85 14 [1,9,13,4,7,8,6,12,0,3,2] [] [] t197273 = true := by
  decide +kernel
def t197272 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197272_ok : checkTreeNode 12 85 14 [1,9,0,4,7,8,6,12,0,3,2] [13] [] t197272 = true := by
  decide +kernel
def t197271 : CertTree := (.branch false t206557 [(2,t206558),(5,t206559)])
theorem t197271_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,6,12,10,3,2] [] [] t197271 = true := by
  dsimp only [t197271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206557_ok,t206558_ok,t206559_ok]
  decide +kernel
def t197270 : CertTree := (.branch false t206554 [(2,t206555),(7,t206556)])
theorem t197270_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,6,0,10,3,2] [] [] t197270 = true := by
  dsimp only [t197270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206554_ok,t206555_ok,t206556_ok]
  decide +kernel
def t197269 : CertTree := (.branch false t206551 [(5,t206552),(7,t206553)])
theorem t197269_ok : checkTreeNode 12 85 14 [1,8,12,4,7,0,6,0,10,3,2] [] [] t197269 = true := by
  dsimp only [t197269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206551_ok,t206552_ok,t206553_ok]
  decide +kernel
def t197268 : CertTree := (.branch false t206549 [(2,t206550)])
theorem t197268_ok : checkTreeNode 12 85 14 [1,8,0,4,7,13,6,10,12,3,2] [] [] t197268 = true := by
  dsimp only [t197268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206549_ok,t206550_ok]
  decide +kernel
def t197267 : CertTree := (.conflictDup 2 4 8 11)
theorem t197267_ok : checkTreeNode 12 85 14 [1,8,13,4,7,0,6,10,12,3,2] [] [] t197267 = true := by
  decide +kernel
def t197266 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197266_ok : checkTreeNode 12 85 14 [1,8,0,4,7,0,6,10,12,3,2] [13] [] t197266 = true := by
  decide +kernel
def t197265 : CertTree := (.conflictDup 5 7 8 11)
theorem t197265_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,6,10,13,3,2] [] [] t197265 = true := by
  decide +kernel
def t197264 : CertTree := (.conflictDup 1 4 4 7)
theorem t197264_ok : checkTreeNode 12 85 14 [1,8,13,4,7,12,6,10,0,3,2] [] [] t197264 = true := by
  decide +kernel
def t197263 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197263_ok : checkTreeNode 12 85 14 [1,8,0,4,7,12,6,10,0,3,2] [13] [] t197263 = true := by
  decide +kernel
def t197262 : CertTree := (.conflictDup 6 8 8 11)
theorem t197262_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,6,12,13,3,2] [] [] t197262 = true := by
  decide +kernel
def t197261 : CertTree := (.conflictDup 2 4 4 6)
theorem t197261_ok : checkTreeNode 12 85 14 [1,8,13,4,7,10,6,12,0,3,2] [] [] t197261 = true := by
  decide +kernel
def t197260 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197260_ok : checkTreeNode 12 85 14 [1,8,0,4,7,10,6,12,0,3,2] [13] [] t197260 = true := by
  decide +kernel
def t197259 : CertTree := (.conflictDup 5 7 8 11)
theorem t197259_ok : checkTreeNode 12 85 14 [1,9,7,4,0,12,6,8,13,3,2] [] [] t197259 = true := by
  decide +kernel
def t197258 : CertTree := (.conflictDup 0 3 3 5)
theorem t197258_ok : checkTreeNode 12 85 14 [1,9,7,4,13,12,6,8,0,3,2] [] [] t197258 = true := by
  decide +kernel
def t197257 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197257_ok : checkTreeNode 12 85 14 [1,9,7,4,0,12,6,8,0,3,2] [13] [] t197257 = true := by
  decide +kernel
def t197256 : CertTree := (.conflictDup 6 8 8 11)
theorem t197256_ok : checkTreeNode 12 85 14 [1,9,7,4,0,8,6,12,13,3,2] [] [] t197256 = true := by
  decide +kernel
def t197255 : CertTree := (.conflictDup 0 4 4 6)
theorem t197255_ok : checkTreeNode 12 85 14 [1,9,7,4,13,8,6,12,0,3,2] [] [] t197255 = true := by
  decide +kernel
def t197254 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197254_ok : checkTreeNode 12 85 14 [1,9,7,4,0,8,6,12,0,3,2] [13] [] t197254 = true := by
  decide +kernel
def t197253 : CertTree := (.conflictDup 4 6 7 11)
theorem t197253_ok : checkTreeNode 12 85 14 [1,7,0,4,13,11,6,10,9,3,2] [] [] t197253 = true := by
  decide +kernel
def t197252 : CertTree := (.conflictDup 1 4 7 11)
theorem t197252_ok : checkTreeNode 12 85 14 [1,7,13,4,0,11,6,10,9,3,2] [] [] t197252 = true := by
  decide +kernel
def t197251 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197251_ok : checkTreeNode 12 85 14 [1,7,0,4,0,11,6,10,9,3,2] [13] [] t197251 = true := by
  decide +kernel
def t197250 : CertTree := (.conflictDup 4 6 7 11)
theorem t197250_ok : checkTreeNode 12 85 14 [1,7,0,4,11,13,6,10,9,3,2] [] [] t197250 = true := by
  decide +kernel
def t197249 : CertTree := (.conflictDup 1 4 7 11)
theorem t197249_ok : checkTreeNode 12 85 14 [1,7,13,4,11,0,6,10,9,3,2] [] [] t197249 = true := by
  decide +kernel
def t197248 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197248_ok : checkTreeNode 12 85 14 [1,7,0,4,11,0,6,10,9,3,2] [13] [] t197248 = true := by
  decide +kernel
def t197247 : CertTree := (.conflictDup 4 6 7 10)
theorem t197247_ok : checkTreeNode 12 85 14 [1,7,0,4,13,10,6,11,9,3,2] [] [] t197247 = true := by
  decide +kernel
def t197246 : CertTree := (.conflictDup 0 4 7 11)
theorem t197246_ok : checkTreeNode 12 85 14 [1,7,13,4,0,10,6,11,9,3,2] [] [] t197246 = true := by
  decide +kernel
def t197245 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197245_ok : checkTreeNode 12 85 14 [1,7,0,4,0,10,6,11,9,3,2] [13] [] t197245 = true := by
  decide +kernel
def t197244 : CertTree := (.conflictDup 4 7 7 11)
theorem t197244_ok : checkTreeNode 12 85 14 [1,7,0,4,11,10,6,13,9,3,2] [] [] t197244 = true := by
  decide +kernel
def t197243 : CertTree := (.conflictDup 0 3 4 6)
theorem t197243_ok : checkTreeNode 12 85 14 [1,7,13,4,11,10,6,0,9,3,2] [] [] t197243 = true := by
  decide +kernel
def t197242 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197242_ok : checkTreeNode 12 85 14 [1,7,0,4,11,10,6,0,9,3,2] [13] [] t197242 = true := by
  decide +kernel
def t197241 : CertTree := (.conflictDup 1 4 7 9)
theorem t197241_ok : checkTreeNode 12 85 14 [1,7,11,4,0,10,6,13,9,3,2] [] [] t197241 = true := by
  decide +kernel
def t197240 : CertTree := (.conflictDup 0 4 4 6)
theorem t197240_ok : checkTreeNode 12 85 14 [1,7,11,4,13,10,6,0,9,3,2] [] [] t197240 = true := by
  decide +kernel
def t197239 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t197239_ok : checkTreeNode 12 85 14 [1,7,11,4,0,10,6,0,9,3,2] [13] [] t197239 = true := by
  decide +kernel
def t177430 : CertTree := (.conflictDup 3 5 8 10)
theorem t177430_ok : checkTreeNode 12 85 13 [1,9,0,4,11,7,6,8,12,3,2] [] [] t177430 = true := by
  decide +kernel
def t177429 : CertTree := (.conflictDup 1 3 5 8)
theorem t177429_ok : checkTreeNode 12 85 13 [1,9,12,4,11,7,6,8,0,3,2] [] [] t177429 = true := by
  decide +kernel
def t177428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177428_ok : checkTreeNode 12 85 13 [1,9,0,4,11,7,6,8,0,3,2] [12] [] t177428 = true := by
  decide +kernel
def t177427 : CertTree := (.advance 5 7 t197284)
theorem t177427_ok : checkTreeNode 12 85 13 [1,9,0,4,8,7,6,11,0,3,2] [] [] t177427 = true := by
  dsimp only [t177427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197284_ok]
  decide +kernel
def t177426 : CertTree := (.conflictDup 3 5 8 10)
theorem t177426_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,6,10,12,3,2] [] [] t177426 = true := by
  decide +kernel
def t177425 : CertTree := (.conflictDup 2 4 6 8)
theorem t177425_ok : checkTreeNode 12 85 13 [1,8,12,4,11,7,6,10,0,3,2] [] [] t177425 = true := by
  decide +kernel
def t177424 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177424_ok : checkTreeNode 12 85 13 [1,8,0,4,11,7,6,10,0,3,2] [12] [] t177424 = true := by
  decide +kernel
def t177423 : CertTree := (.conflictDup 6 8 8 11)
theorem t177423_ok : checkTreeNode 12 85 13 [1,8,10,4,0,7,6,11,12,3,2] [] [] t177423 = true := by
  decide +kernel
def t177422 : CertTree := (.conflictDup 0 3 4 6)
theorem t177422_ok : checkTreeNode 12 85 13 [1,8,10,4,12,7,6,11,0,3,2] [] [] t177422 = true := by
  decide +kernel
def t177421 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177421_ok : checkTreeNode 12 85 13 [1,8,10,4,0,7,6,11,0,3,2] [12] [] t177421 = true := by
  decide +kernel
def t177420 : CertTree := (.branch false t197281 [(2,t197282),(5,t197283)])
theorem t177420_ok : checkTreeNode 12 85 13 [1,9,0,4,7,0,6,8,12,3,2] [] [] t177420 = true := by
  dsimp only [t177420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197281_ok,t197282_ok,t197283_ok]
  decide +kernel
def t177419 : CertTree := (.branch false t197278 [(2,t197279),(8,t197280)])
theorem t177419_ok : checkTreeNode 12 85 13 [1,9,0,4,7,12,6,8,0,3,2] [] [] t177419 = true := by
  dsimp only [t177419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197278_ok,t197279_ok,t197280_ok]
  decide +kernel
def t177418 : CertTree := (.branch false t197275 [(5,t197276),(8,t197277)])
theorem t177418_ok : checkTreeNode 12 85 13 [1,9,12,4,7,0,6,8,0,3,2] [] [] t177418 = true := by
  dsimp only [t177418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197275_ok,t197276_ok,t197277_ok]
  decide +kernel
def t177417 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177417_ok : checkTreeNode 12 85 13 [1,9,0,4,7,0,6,8,0,3,2] [12] [] t177417 = true := by
  decide +kernel
def t177416 : CertTree := (.conflictDup 4 6 8 10)
theorem t177416_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,0,12,3,2] [] [] t177416 = true := by
  decide +kernel
def t177415 : CertTree := (.branch false t197272 [(2,t197273),(8,t197274)])
theorem t177415_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,12,0,3,2] [] [] t177415 = true := by
  dsimp only [t177415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197272_ok,t197273_ok,t197274_ok]
  decide +kernel
def t177414 : CertTree := (.conflictDup 1 3 4 7)
theorem t177414_ok : checkTreeNode 12 85 13 [1,9,12,4,7,8,6,0,0,3,2] [] [] t177414 = true := by
  decide +kernel
def t177413 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177413_ok : checkTreeNode 12 85 13 [1,9,0,4,7,8,6,0,0,3,2] [12] [] t177413 = true := by
  decide +kernel
def t177412 : CertTree := (.advance 8 10 t197271)
theorem t177412_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,12,10,3,2] [] [] t177412 = true := by
  dsimp only [t177412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197271_ok]
  decide +kernel
def t177411 : CertTree := (.advance 8 10 t197270)
theorem t177411_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,6,0,10,3,2] [] [] t177411 = true := by
  dsimp only [t177411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197270_ok]
  decide +kernel
def t177410 : CertTree := (.advance 8 10 t197269)
theorem t177410_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,6,0,10,3,2] [] [] t177410 = true := by
  dsimp only [t177410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197269_ok]
  decide +kernel
def t177409 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177409_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,0,10,3,2] [12] [] t177409 = true := by
  decide +kernel
def t177408 : CertTree := (.branch false t197266 [(2,t197267),(5,t197268)])
theorem t177408_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,10,12,3,2] [] [] t177408 = true := by
  dsimp only [t177408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197266_ok,t197267_ok,t197268_ok]
  decide +kernel
def t177407 : CertTree := (.branch false t197263 [(2,t197264),(8,t197265)])
theorem t177407_ok : checkTreeNode 12 85 13 [1,8,0,4,7,12,6,10,0,3,2] [] [] t177407 = true := by
  dsimp only [t177407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197263_ok,t197264_ok,t197265_ok]
  decide +kernel
def t177406 : CertTree := (.conflictDup 2 4 6 8)
theorem t177406_ok : checkTreeNode 12 85 13 [1,8,12,4,7,0,6,10,0,3,2] [] [] t177406 = true := by
  decide +kernel
def t177405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177405_ok : checkTreeNode 12 85 13 [1,8,0,4,7,0,6,10,0,3,2] [12] [] t177405 = true := by
  decide +kernel
def t177404 : CertTree := (.conflictDup 4 6 8 11)
theorem t177404_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,0,12,3,2] [] [] t177404 = true := by
  decide +kernel
def t177403 : CertTree := (.branch false t197260 [(2,t197261),(8,t197262)])
theorem t177403_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,12,0,3,2] [] [] t177403 = true := by
  dsimp only [t177403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197260_ok,t197261_ok,t197262_ok]
  decide +kernel
def t177402 : CertTree := (.conflictDup 2 4 5 7)
theorem t177402_ok : checkTreeNode 12 85 13 [1,8,12,4,7,10,6,0,0,3,2] [] [] t177402 = true := by
  decide +kernel
def t177401 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177401_ok : checkTreeNode 12 85 13 [1,8,0,4,7,10,6,0,0,3,2] [12] [] t177401 = true := by
  decide +kernel
def t177400 : CertTree := (.dual 8 [(1,p 0x2e4a0e3c73143188),(1,p 0x1121071e318a)] [])
theorem t177400_ok : checkTreeNode 12 85 13 [1,8,10,4,7,0,6,0,12,3,2] [] [] t177400 = true := by
  decide +kernel
def t177399 : CertTree := (.conflictDup 1 3 6 8)
theorem t177399_ok : checkTreeNode 12 85 13 [1,8,10,4,7,0,6,12,0,3,2] [] [] t177399 = true := by
  decide +kernel
def t177398 : CertTree := (.conflictDup 1 3 5 7)
theorem t177398_ok : checkTreeNode 12 85 13 [1,8,10,4,7,12,6,0,0,3,2] [] [] t177398 = true := by
  decide +kernel
def t177397 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177397_ok : checkTreeNode 12 85 13 [1,8,10,4,7,0,6,0,0,3,2] [12] [] t177397 = true := by
  decide +kernel
def t177396 : CertTree := (.conflictDup 0 3 8 11)
theorem t177396_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,6,8,12,3,2] [] [] t177396 = true := by
  decide +kernel
def t177395 : CertTree := (.branch false t197257 [(4,t197258),(8,t197259)])
theorem t177395_ok : checkTreeNode 12 85 13 [1,9,7,4,0,12,6,8,0,3,2] [] [] t177395 = true := by
  dsimp only [t177395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197257_ok,t197258_ok,t197259_ok]
  decide +kernel
def t177394 : CertTree := (.conflictDup 1 3 3 5)
theorem t177394_ok : checkTreeNode 12 85 13 [1,9,7,4,12,0,6,8,0,3,2] [] [] t177394 = true := by
  decide +kernel
def t177393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t177393_ok : checkTreeNode 12 85 13 [1,9,7,4,0,0,6,8,0,3,2] [12] [] t177393 = true := by
  decide +kernel
def t177392 : CertTree := (.conflictDup 0 3 8 11)
theorem t177392_ok : checkTreeNode 12 85 13 [1,9,7,4,0,8,6,0,12,3,2] [] [] t177392 = true := by
  decide +kernel
def t177391 : CertTree := (.branch false t197254 [(4,t197255),(8,t197256)])
theorem t177391_ok : checkTreeNode 12 85 13 [1,9,7,4,0,8,6,12,0,3,2] [] [] t177391 = true := by
  dsimp only [t177391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197254_ok,t197255_ok,t197256_ok]
  decide +kernel
def t177390 : CertTree := (.conflictDup 1 4 4 6)
theorem t177390_ok : checkTreeNode 12 85 13 [1,9,7,4,12,8,6,0,0,3,2] [] [] t177390 = true := by
  decide +kernel
def t177389 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t177389_ok : checkTreeNode 12 85 13 [1,9,7,4,0,8,6,0,0,3,2] [12] [] t177389 = true := by
  decide +kernel
def t177388 : CertTree := (.branch false t197251 [(2,t197252),(4,t197253)])
theorem t177388_ok : checkTreeNode 12 85 13 [1,7,0,4,0,11,6,10,9,3,2] [] [] t177388 = true := by
  dsimp only [t177388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197251_ok,t197252_ok,t197253_ok]
  decide +kernel
def t177387 : CertTree := (.branch false t197248 [(2,t197249),(5,t197250)])
theorem t177387_ok : checkTreeNode 12 85 13 [1,7,0,4,11,0,6,10,9,3,2] [] [] t177387 = true := by
  dsimp only [t177387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197248_ok,t197249_ok,t197250_ok]
  decide +kernel
def t177386 : CertTree := (.branch false t197245 [(2,t197246),(4,t197247)])
theorem t177386_ok : checkTreeNode 12 85 13 [1,7,0,4,0,10,6,11,9,3,2] [] [] t177386 = true := by
  dsimp only [t177386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197245_ok,t197246_ok,t197247_ok]
  decide +kernel
def t177385 : CertTree := (.branch false t197242 [(2,t197243),(7,t197244)])
theorem t177385_ok : checkTreeNode 12 85 13 [1,7,0,4,11,10,6,0,9,3,2] [] [] t177385 = true := by
  dsimp only [t177385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197242_ok,t197243_ok,t197244_ok]
  decide +kernel
def t177384 : CertTree := (.branch false t197239 [(4,t197240),(7,t197241)])
theorem t177384_ok : checkTreeNode 12 85 13 [1,7,11,4,0,10,6,0,9,3,2] [] [] t177384 = true := by
  dsimp only [t177384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197239_ok,t197240_ok,t197241_ok]
  decide +kernel
def t177383 : CertTree := (.conflictDup 5 7 8 11)
theorem t177383_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,6,9,12,3,2] [] [] t177383 = true := by
  decide +kernel
def t177382 : CertTree := (.conflictDup 2 5 5 8)
theorem t177382_ok : checkTreeNode 12 85 13 [1,7,12,4,10,11,6,9,0,3,2] [] [] t177382 = true := by
  decide +kernel
def t177381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177381_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,6,9,0,3,2] [12] [] t177381 = true := by
  decide +kernel
def t177380 : CertTree := (.conflictDup 6 8 8 11)
theorem t177380_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,11,12,3,2] [] [] t177380 = true := by
  decide +kernel
def t177379 : CertTree := (.conflictDup 2 5 5 8)
theorem t177379_ok : checkTreeNode 12 85 13 [1,7,12,4,10,9,6,11,0,3,2] [] [] t177379 = true := by
  decide +kernel
def t177378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177378_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,11,0,3,2] [12] [] t177378 = true := by
  decide +kernel
def t177377 : CertTree := (.conflictDup 5 7 8 11)
theorem t177377_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,6,10,12,3,2] [] [] t177377 = true := by
  decide +kernel
def t177376 : CertTree := (.conflictDup 2 4 6 8)
theorem t177376_ok : checkTreeNode 12 85 13 [1,7,12,4,9,11,6,10,0,3,2] [] [] t177376 = true := by
  decide +kernel
def t177375 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177375_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,6,10,0,3,2] [12] [] t177375 = true := by
  decide +kernel
def t177374 : CertTree := (.conflictDup 2 4 8 10)
theorem t177374_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,6,10,12,3,2] [] [] t177374 = true := by
  decide +kernel
def t177373 : CertTree := (.conflictDup 1 3 5 7)
theorem t177373_ok : checkTreeNode 12 85 13 [1,7,11,4,9,12,6,10,0,3,2] [] [] t177373 = true := by
  decide +kernel
def t177372 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177372_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,6,10,0,3,2] [12] [] t177372 = true := by
  decide +kernel
def t177371 : CertTree := (.conflictDup 6 8 8 11)
theorem t177371_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,6,11,12,3,2] [] [] t177371 = true := by
  decide +kernel
def t177370 : CertTree := (.conflictDup 2 4 5 7)
theorem t177370_ok : checkTreeNode 12 85 13 [1,7,12,4,9,10,6,11,0,3,2] [] [] t177370 = true := by
  decide +kernel
def t177369 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177369_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,6,11,0,3,2] [12] [] t177369 = true := by
  decide +kernel
def t144473 : CertTree := (.conflictDup 6 8 8 10)
theorem t144473_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,6,8,11,3,2] [] [] t144473 = true := by
  decide +kernel
def t144472 : CertTree := (.branch false t177428 [(2,t177429),(8,t177430)])
theorem t144472_ok : checkTreeNode 12 85 12 [1,9,0,4,11,7,6,8,0,3,2] [] [] t144472 = true := by
  dsimp only [t144472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177428_ok,t177429_ok,t177430_ok]
  decide +kernel
def t144471 : CertTree := (.conflictDup 0 3 5 8)
theorem t144471_ok : checkTreeNode 12 85 12 [1,9,11,4,0,7,6,8,0,3,2] [] [] t144471 = true := by
  decide +kernel
def t144470 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144470_ok : checkTreeNode 12 85 12 [1,9,0,4,0,7,6,8,0,3,2] [11] [] t144470 = true := by
  decide +kernel
def t144469 : CertTree := (.dual 2 [(1,p 0x842020c6),(1,p 0x4210)] [])
theorem t144469_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,0,11,3,2] [] [] t144469 = true := by
  decide +kernel
def t144468 : CertTree := (.advance 3 5 t177427)
theorem t144468_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,11,0,3,2] [] [] t144468 = true := by
  dsimp only [t144468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177427_ok]
  decide +kernel
def t144467 : CertTree := (.conflictDup 0 3 4 7)
theorem t144467_ok : checkTreeNode 12 85 12 [1,9,11,4,8,7,6,0,0,3,2] [] [] t144467 = true := by
  decide +kernel
def t144466 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144466_ok : checkTreeNode 12 85 12 [1,9,0,4,8,7,6,0,0,3,2] [11] [] t144466 = true := by
  decide +kernel
def t144465 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t144465_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,0,11,3,2] [] [] t144465 = true := by
  decide +kernel
def t144464 : CertTree := (.conflictDup 1 3 6 8)
theorem t144464_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,11,0,3,2] [] [] t144464 = true := by
  decide +kernel
def t144463 : CertTree := (.conflictDup 0 3 4 6)
theorem t144463_ok : checkTreeNode 12 85 12 [1,9,8,4,11,7,6,0,0,3,2] [] [] t144463 = true := by
  decide +kernel
def t144462 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144462_ok : checkTreeNode 12 85 12 [1,9,8,4,0,7,6,0,0,3,2] [11] [] t144462 = true := by
  decide +kernel
def t144461 : CertTree := (.conflictDup 6 8 8 11)
theorem t144461_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,10,11,3,2] [] [] t144461 = true := by
  decide +kernel
def t144460 : CertTree := (.branch false t177424 [(2,t177425),(8,t177426)])
theorem t144460_ok : checkTreeNode 12 85 12 [1,8,0,4,11,7,6,10,0,3,2] [] [] t144460 = true := by
  dsimp only [t144460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177424_ok,t177425_ok,t177426_ok]
  decide +kernel
def t144459 : CertTree := (.conflictDup 1 4 5 8)
theorem t144459_ok : checkTreeNode 12 85 12 [1,8,11,4,0,7,6,10,0,3,2] [] [] t144459 = true := by
  decide +kernel
def t144458 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144458_ok : checkTreeNode 12 85 12 [1,8,0,4,0,7,6,10,0,3,2] [11] [] t144458 = true := by
  decide +kernel
def t144457 : CertTree := (.conflictDup 3 5 8 10)
theorem t144457_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,0,11,3,2] [] [] t144457 = true := by
  decide +kernel
def t144456 : CertTree := (.conflictDup 4 6 6 8)
theorem t144456_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,11,0,3,2] [] [] t144456 = true := by
  decide +kernel
def t144455 : CertTree := (.conflictDup 1 4 4 7)
theorem t144455_ok : checkTreeNode 12 85 12 [1,8,11,4,10,7,6,0,0,3,2] [] [] t144455 = true := by
  decide +kernel
def t144454 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144454_ok : checkTreeNode 12 85 12 [1,8,0,4,10,7,6,0,0,3,2] [11] [] t144454 = true := by
  decide +kernel
def t144453 : CertTree := (.conflictDup 2 4 8 10)
theorem t144453_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,0,11,3,2] [] [] t144453 = true := by
  decide +kernel
def t144452 : CertTree := (.branch false t177421 [(4,t177422),(8,t177423)])
theorem t144452_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,11,0,3,2] [] [] t144452 = true := by
  dsimp only [t144452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177421_ok,t177422_ok,t177423_ok]
  decide +kernel
def t144451 : CertTree := (.conflictDup 1 3 4 6)
theorem t144451_ok : checkTreeNode 12 85 12 [1,8,10,4,11,7,6,0,0,3,2] [] [] t144451 = true := by
  decide +kernel
def t144450 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144450_ok : checkTreeNode 12 85 12 [1,8,10,4,0,7,6,0,0,3,2] [11] [] t144450 = true := by
  decide +kernel
def t144449 : CertTree := (.branch false t177417 [(2,t177418),(5,t177419),(8,t177420)])
theorem t144449_ok : checkTreeNode 12 85 12 [1,9,0,4,7,0,6,8,0,3,2] [] [] t144449 = true := by
  dsimp only [t144449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177417_ok,t177418_ok,t177419_ok,t177420_ok]
  decide +kernel
def t144448 : CertTree := (.branch false t177413 [(2,t177414),(7,t177415),(8,t177416)])
theorem t144448_ok : checkTreeNode 12 85 12 [1,9,0,4,7,8,6,0,0,3,2] [] [] t144448 = true := by
  dsimp only [t144448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177413_ok,t177414_ok,t177415_ok,t177416_ok]
  decide +kernel
def t144447 : CertTree := (.branch false t177409 [(2,t177410),(5,t177411),(7,t177412)])
theorem t144447_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,6,0,10,3,2] [] [] t144447 = true := by
  dsimp only [t144447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177409_ok,t177410_ok,t177411_ok,t177412_ok]
  decide +kernel
def t144446 : CertTree := (.branch false t177405 [(2,t177406),(5,t177407),(8,t177408)])
theorem t144446_ok : checkTreeNode 12 85 12 [1,8,0,4,7,0,6,10,0,3,2] [] [] t144446 = true := by
  dsimp only [t144446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177405_ok,t177406_ok,t177407_ok,t177408_ok]
  decide +kernel
def t144445 : CertTree := (.branch false t177401 [(2,t177402),(7,t177403),(8,t177404)])
theorem t144445_ok : checkTreeNode 12 85 12 [1,8,0,4,7,10,6,0,0,3,2] [] [] t144445 = true := by
  dsimp only [t144445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177401_ok,t177402_ok,t177403_ok,t177404_ok]
  decide +kernel
def t144444 : CertTree := (.branch false t177397 [(5,t177398),(7,t177399),(8,t177400)])
theorem t144444_ok : checkTreeNode 12 85 12 [1,8,10,4,7,0,6,0,0,3,2] [] [] t144444 = true := by
  dsimp only [t144444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177397_ok,t177398_ok,t177399_ok,t177400_ok]
  decide +kernel
def t144443 : CertTree := (.branch false t177393 [(4,t177394),(5,t177395),(8,t177396)])
theorem t144443_ok : checkTreeNode 12 85 12 [1,9,7,4,0,0,6,8,0,3,2] [] [] t144443 = true := by
  dsimp only [t144443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177393_ok,t177394_ok,t177395_ok,t177396_ok]
  decide +kernel
def t144442 : CertTree := (.branch false t177389 [(4,t177390),(7,t177391),(8,t177392)])
theorem t144442_ok : checkTreeNode 12 85 12 [1,9,7,4,0,8,6,0,0,3,2] [] [] t144442 = true := by
  dsimp only [t144442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177389_ok,t177390_ok,t177391_ok,t177392_ok]
  decide +kernel
def t144441 : CertTree := (.advance 8 10 t177388)
theorem t144441_ok : checkTreeNode 12 85 12 [1,7,0,4,0,11,6,10,9,3,2] [] [] t144441 = true := by
  dsimp only [t144441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177388_ok]
  decide +kernel
def t144440 : CertTree := (.advance 8 10 t177387)
theorem t144440_ok : checkTreeNode 12 85 12 [1,7,0,4,11,0,6,10,9,3,2] [] [] t144440 = true := by
  dsimp only [t144440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177387_ok]
  decide +kernel
def t144439 : CertTree := (.conflictDup 1 4 7 10)
theorem t144439_ok : checkTreeNode 12 85 12 [1,7,11,4,0,0,6,10,9,3,2] [] [] t144439 = true := by
  decide +kernel
def t144438 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144438_ok : checkTreeNode 12 85 12 [1,7,0,4,0,0,6,10,9,3,2] [11] [] t144438 = true := by
  decide +kernel
def t144437 : CertTree := (.advance 8 10 t177386)
theorem t144437_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,11,9,3,2] [] [] t144437 = true := by
  dsimp only [t144437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177386_ok]
  decide +kernel
def t144436 : CertTree := (.advance 8 10 t177385)
theorem t144436_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,6,0,9,3,2] [] [] t144436 = true := by
  dsimp only [t144436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177385_ok]
  decide +kernel
def t144435 : CertTree := (.advance 8 10 t177384)
theorem t144435_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,6,0,9,3,2] [] [] t144435 = true := by
  dsimp only [t144435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177384_ok]
  decide +kernel
def t144434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t144434_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,0,9,3,2] [11] [] t144434 = true := by
  decide +kernel
def t144433 : CertTree := (.conflictDup 5 7 8 11)
theorem t144433_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,9,11,3,2] [] [] t144433 = true := by
  decide +kernel
def t144432 : CertTree := (.conflictDup 3 5 6 8)
theorem t144432_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,6,9,0,3,2] [] [] t144432 = true := by
  decide +kernel
def t144431 : CertTree := (.conflictDup 2 4 6 8)
theorem t144431_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,6,9,0,3,2] [] [] t144431 = true := by
  decide +kernel
def t144430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144430_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,9,0,3,2] [11] [] t144430 = true := by
  decide +kernel
def t144429 : CertTree := (.conflictDup 3 5 8 10)
theorem t144429_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,6,9,11,3,2] [] [] t144429 = true := by
  decide +kernel
def t144428 : CertTree := (.branch false t177381 [(2,t177382),(8,t177383)])
theorem t144428_ok : checkTreeNode 12 85 12 [1,7,0,4,10,11,6,9,0,3,2] [] [] t144428 = true := by
  dsimp only [t144428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177381_ok,t177382_ok,t177383_ok]
  decide +kernel
def t144427 : CertTree := (.conflictDup 2 4 6 8)
theorem t144427_ok : checkTreeNode 12 85 12 [1,7,11,4,10,0,6,9,0,3,2] [] [] t144427 = true := by
  decide +kernel
def t144426 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144426_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,6,9,0,3,2] [11] [] t144426 = true := by
  decide +kernel
def t144425 : CertTree := (.conflictDup 2 4 8 10)
theorem t144425_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,6,9,11,3,2] [] [] t144425 = true := by
  decide +kernel
def t144424 : CertTree := (.conflictDup 1 3 5 7)
theorem t144424_ok : checkTreeNode 12 85 12 [1,7,10,4,0,11,6,9,0,3,2] [] [] t144424 = true := by
  decide +kernel
def t144423 : CertTree := (.conflictDup 3 5 6 8)
theorem t144423_ok : checkTreeNode 12 85 12 [1,7,10,4,11,0,6,9,0,3,2] [] [] t144423 = true := by
  decide +kernel
def t144422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144422_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,6,9,0,3,2] [11] [] t144422 = true := by
  decide +kernel
def t144421 : CertTree := (.conflictDup 6 8 8 11)
theorem t144421_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,6,10,11,3,2] [] [] t144421 = true := by
  decide +kernel
def t144420 : CertTree := (.conflictDup 3 5 5 7)
theorem t144420_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,6,10,0,3,2] [] [] t144420 = true := by
  decide +kernel
def t144419 : CertTree := (.conflictDup 2 4 5 7)
theorem t144419_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,6,10,0,3,2] [] [] t144419 = true := by
  decide +kernel
def t144418 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144418_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,6,10,0,3,2] [11] [] t144418 = true := by
  decide +kernel
def t144417 : CertTree := (.conflictDup 3 5 8 10)
theorem t144417_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,0,11,3,2] [] [] t144417 = true := by
  decide +kernel
def t144416 : CertTree := (.branch false t177378 [(2,t177379),(8,t177380)])
theorem t144416_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,11,0,3,2] [] [] t144416 = true := by
  dsimp only [t144416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177378_ok,t177379_ok,t177380_ok]
  decide +kernel
def t144415 : CertTree := (.conflictDup 2 4 5 7)
theorem t144415_ok : checkTreeNode 12 85 12 [1,7,11,4,10,9,6,0,0,3,2] [] [] t144415 = true := by
  decide +kernel
def t144414 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144414_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,0,0,3,2] [11] [] t144414 = true := by
  decide +kernel
def t144413 : CertTree := (.conflictDup 2 4 8 10)
theorem t144413_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,0,11,3,2] [] [] t144413 = true := by
  decide +kernel
def t144412 : CertTree := (.conflictDup 1 3 6 8)
theorem t144412_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,11,0,3,2] [] [] t144412 = true := by
  decide +kernel
def t144411 : CertTree := (.conflictDup 3 5 5 7)
theorem t144411_ok : checkTreeNode 12 85 12 [1,7,10,4,11,9,6,0,0,3,2] [] [] t144411 = true := by
  decide +kernel
def t144410 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144410_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,0,0,3,2] [11] [] t144410 = true := by
  decide +kernel
def t144409 : CertTree := (.conflictDup 6 8 8 11)
theorem t144409_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,10,11,3,2] [] [] t144409 = true := by
  decide +kernel
def t144408 : CertTree := (.branch false t177375 [(2,t177376),(8,t177377)])
theorem t144408_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,6,10,0,3,2] [] [] t144408 = true := by
  dsimp only [t144408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177375_ok,t177376_ok,t177377_ok]
  decide +kernel
def t144407 : CertTree := (.branch false t177372 [(5,t177373),(8,t177374)])
theorem t144407_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,6,10,0,3,2] [] [] t144407 = true := by
  dsimp only [t144407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177372_ok,t177373_ok,t177374_ok]
  decide +kernel
def t144406 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144406_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,10,0,3,2] [11] [] t144406 = true := by
  decide +kernel
def t144405 : CertTree := (.conflictDup 5 7 8 11)
theorem t144405_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,0,11,3,2] [] [] t144405 = true := by
  decide +kernel
def t144404 : CertTree := (.branch false t177369 [(2,t177370),(8,t177371)])
theorem t144404_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,11,0,3,2] [] [] t144404 = true := by
  dsimp only [t144404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177369_ok,t177370_ok,t177371_ok]
  decide +kernel
def t144403 : CertTree := (.conflictDup 0 3 4 6)
theorem t144403_ok : checkTreeNode 12 85 12 [1,7,11,4,9,10,6,0,0,3,2] [] [] t144403 = true := by
  decide +kernel
def t144402 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144402_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,0,0,3,2] [11] [] t144402 = true := by
  decide +kernel
def t144401 : CertTree := (.conflictDup 2 4 8 10)
theorem t144401_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,0,11,3,2] [] [] t144401 = true := by
  decide +kernel
def t144400 : CertTree := (.conflictDup 1 3 6 8)
theorem t144400_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,11,0,3,2] [] [] t144400 = true := by
  decide +kernel
def t144399 : CertTree := (.conflictDup 1 3 5 7)
theorem t144399_ok : checkTreeNode 12 85 12 [1,7,10,4,9,11,6,0,0,3,2] [] [] t144399 = true := by
  decide +kernel
def t144398 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144398_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,0,0,3,2] [11] [] t144398 = true := by
  decide +kernel
def t105378 : CertTree := (.branch false t144470 [(2,t144471),(4,t144472),(8,t144473)])
theorem t105378_ok : checkTreeNode 12 85 11 [1,9,0,4,0,7,6,8,0,3,2] [] [] t105378 = true := by
  dsimp only [t105378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144470_ok,t144471_ok,t144472_ok,t144473_ok]
  decide +kernel
def t105377 : CertTree := (.branch false t144466 [(2,t144467),(7,t144468),(8,t144469)])
theorem t105377_ok : checkTreeNode 12 85 11 [1,9,0,4,8,7,6,0,0,3,2] [] [] t105377 = true := by
  dsimp only [t105377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144466_ok,t144467_ok,t144468_ok,t144469_ok]
  decide +kernel
def t105376 : CertTree := (.conflictDup 6 8 8 11)
theorem t105376_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,9,10,3,2] [] [] t105376 = true := by
  decide +kernel
def t105375 : CertTree := (.conflictDup 2 5 5 8)
theorem t105375_ok : checkTreeNode 12 85 11 [1,0,8,4,10,7,6,9,0,3,2] [] [] t105375 = true := by
  decide +kernel
def t105374 : CertTree := (.conflictDup 1 4 5 8)
theorem t105374_ok : checkTreeNode 12 85 11 [1,10,8,4,0,7,6,9,0,3,2] [] [] t105374 = true := by
  decide +kernel
def t105373 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105373_ok : checkTreeNode 12 85 11 [1,0,8,4,0,7,6,9,0,3,2] [10] [] t105373 = true := by
  decide +kernel
def t105372 : CertTree := (.branch false t144462 [(4,t144463),(7,t144464),(8,t144465)])
theorem t105372_ok : checkTreeNode 12 85 11 [1,9,8,4,0,7,6,0,0,3,2] [] [] t105372 = true := by
  dsimp only [t105372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144462_ok,t144463_ok,t144464_ok,t144465_ok]
  decide +kernel
def t105371 : CertTree := (.conflictDup 5 7 8 10)
theorem t105371_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,0,10,3,2] [] [] t105371 = true := by
  decide +kernel
def t105370 : CertTree := (.branch false t144458 [(2,t144459),(4,t144460),(8,t144461)])
theorem t105370_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,10,0,3,2] [] [] t105370 = true := by
  dsimp only [t105370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144458_ok,t144459_ok,t144460_ok,t144461_ok]
  decide +kernel
def t105369 : CertTree := (.branch false t144454 [(2,t144455),(7,t144456),(8,t144457)])
theorem t105369_ok : checkTreeNode 12 85 11 [1,8,0,4,10,7,6,0,0,3,2] [] [] t105369 = true := by
  dsimp only [t105369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144454_ok,t144455_ok,t144456_ok,t144457_ok]
  decide +kernel
def t105368 : CertTree := (.branch false t144450 [(4,t144451),(7,t144452),(8,t144453)])
theorem t105368_ok : checkTreeNode 12 85 11 [1,8,10,4,0,7,6,0,0,3,2] [] [] t105368 = true := by
  dsimp only [t105368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144450_ok,t144451_ok,t144452_ok,t144453_ok]
  decide +kernel
def t105367 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105367_ok : checkTreeNode 12 85 11 [1,8,0,4,0,7,6,0,0,3,2] [10] [] t105367 = true := by
  decide +kernel
def t105366 : CertTree := (.advance 3 5 t144449)
theorem t105366_ok : checkTreeNode 12 85 11 [1,9,0,4,7,0,6,8,0,3,2] [] [] t105366 = true := by
  dsimp only [t105366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144449_ok]
  decide +kernel
def t105365 : CertTree := (.advance 3 5 t144448)
theorem t105365_ok : checkTreeNode 12 85 11 [1,9,0,4,7,8,6,0,0,3,2] [] [] t105365 = true := by
  dsimp only [t105365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144448_ok]
  decide +kernel
def t105364 : CertTree := (.advance 3 5 t144447)
theorem t105364_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,0,10,3,2] [] [] t105364 = true := by
  dsimp only [t105364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144447_ok]
  decide +kernel
def t105363 : CertTree := (.advance 3 5 t144446)
theorem t105363_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,10,0,3,2] [] [] t105363 = true := by
  dsimp only [t105363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144446_ok]
  decide +kernel
def t105362 : CertTree := (.advance 3 5 t144445)
theorem t105362_ok : checkTreeNode 12 85 11 [1,8,0,4,7,10,6,0,0,3,2] [] [] t105362 = true := by
  dsimp only [t105362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144445_ok]
  decide +kernel
def t105361 : CertTree := (.advance 3 5 t144444)
theorem t105361_ok : checkTreeNode 12 85 11 [1,8,10,4,7,0,6,0,0,3,2] [] [] t105361 = true := by
  dsimp only [t105361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144444_ok]
  decide +kernel
def t105360 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105360_ok : checkTreeNode 12 85 11 [1,8,0,4,7,0,6,0,0,3,2] [10] [] t105360 = true := by
  decide +kernel
def t105359 : CertTree := (.conflictDup 5 7 8 11)
theorem t105359_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,6,8,10,3,2] [] [] t105359 = true := by
  decide +kernel
def t105358 : CertTree := (.conflictDup 3 5 6 8)
theorem t105358_ok : checkTreeNode 12 85 11 [1,0,7,4,10,9,6,8,0,3,2] [] [] t105358 = true := by
  decide +kernel
def t105357 : CertTree := (.conflictDup 0 2 2 4)
theorem t105357_ok : checkTreeNode 12 85 11 [1,10,7,4,0,9,6,8,0,3,2] [] [] t105357 = true := by
  decide +kernel
def t105356 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105356_ok : checkTreeNode 12 85 11 [1,0,7,4,0,9,6,8,0,3,2] [10] [] t105356 = true := by
  decide +kernel
def t105355 : CertTree := (.advance 2 4 t144443)
theorem t105355_ok : checkTreeNode 12 85 11 [1,9,7,4,0,0,6,8,0,3,2] [] [] t105355 = true := by
  dsimp only [t105355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144443_ok]
  decide +kernel
def t105354 : CertTree := (.conflictDup 6 8 8 11)
theorem t105354_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,6,9,10,3,2] [] [] t105354 = true := by
  decide +kernel
def t105353 : CertTree := (.conflictDup 3 5 5 7)
theorem t105353_ok : checkTreeNode 12 85 11 [1,0,7,4,10,8,6,9,0,3,2] [] [] t105353 = true := by
  decide +kernel
def t105352 : CertTree := (.conflictDup 0 2 2 4)
theorem t105352_ok : checkTreeNode 12 85 11 [1,10,7,4,0,8,6,9,0,3,2] [] [] t105352 = true := by
  decide +kernel
def t105351 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105351_ok : checkTreeNode 12 85 11 [1,0,7,4,0,8,6,9,0,3,2] [10] [] t105351 = true := by
  decide +kernel
def t105350 : CertTree := (.advance 2 4 t144442)
theorem t105350_ok : checkTreeNode 12 85 11 [1,9,7,4,0,8,6,0,0,3,2] [] [] t105350 = true := by
  dsimp only [t105350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144442_ok]
  decide +kernel
def t105349 : CertTree := (.branch false t144438 [(2,t144439),(4,t144440),(5,t144441)])
theorem t105349_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,10,9,3,2] [] [] t105349 = true := by
  dsimp only [t105349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144438_ok,t144439_ok,t144440_ok,t144441_ok]
  decide +kernel
def t105348 : CertTree := (.branch false t144434 [(2,t144435),(4,t144436),(7,t144437)])
theorem t105348_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,6,0,9,3,2] [] [] t105348 = true := by
  dsimp only [t105348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144434_ok,t144435_ok,t144436_ok,t144437_ok]
  decide +kernel
def t105347 : CertTree := (.conflictDup 3 5 8 11)
theorem t105347_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,6,0,9,3,2] [] [] t105347 = true := by
  decide +kernel
def t105346 : CertTree := (.conflictDup 2 4 8 11)
theorem t105346_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,6,0,9,3,2] [] [] t105346 = true := by
  decide +kernel
def t105345 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t105345_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,0,9,3,2] [10] [] t105345 = true := by
  decide +kernel
def t105344 : CertTree := (.conflictDup 6 8 8 11)
theorem t105344_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,9,10,3,2] [] [] t105344 = true := by
  decide +kernel
def t105343 : CertTree := (.branch false t144430 [(2,t144431),(4,t144432),(8,t144433)])
theorem t105343_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,6,9,0,3,2] [] [] t105343 = true := by
  dsimp only [t105343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144430_ok,t144431_ok,t144432_ok,t144433_ok]
  decide +kernel
def t105342 : CertTree := (.branch false t144426 [(2,t144427),(5,t144428),(8,t144429)])
theorem t105342_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,6,9,0,3,2] [] [] t105342 = true := by
  dsimp only [t105342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144426_ok,t144427_ok,t144428_ok,t144429_ok]
  decide +kernel
def t105341 : CertTree := (.branch false t144422 [(4,t144423),(5,t144424),(8,t144425)])
theorem t105341_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,6,9,0,3,2] [] [] t105341 = true := by
  dsimp only [t105341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144422_ok,t144423_ok,t144424_ok,t144425_ok]
  decide +kernel
def t105340 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105340_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,9,0,3,2] [10] [] t105340 = true := by
  decide +kernel
def t105339 : CertTree := (.conflictDup 5 7 8 11)
theorem t105339_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,0,10,3,2] [] [] t105339 = true := by
  decide +kernel
def t105338 : CertTree := (.branch false t144418 [(2,t144419),(4,t144420),(8,t144421)])
theorem t105338_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,10,0,3,2] [] [] t105338 = true := by
  dsimp only [t105338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144418_ok,t144419_ok,t144420_ok,t144421_ok]
  decide +kernel
def t105337 : CertTree := (.branch false t144414 [(2,t144415),(7,t144416),(8,t144417)])
theorem t105337_ok : checkTreeNode 12 85 11 [1,7,0,4,10,9,6,0,0,3,2] [] [] t105337 = true := by
  dsimp only [t105337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144414_ok,t144415_ok,t144416_ok,t144417_ok]
  decide +kernel
def t105336 : CertTree := (.branch false t144410 [(4,t144411),(7,t144412),(8,t144413)])
theorem t105336_ok : checkTreeNode 12 85 11 [1,7,10,4,0,9,6,0,0,3,2] [] [] t105336 = true := by
  dsimp only [t105336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144410_ok,t144411_ok,t144412_ok,t144413_ok]
  decide +kernel
def t105335 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105335_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,0,0,3,2] [10] [] t105335 = true := by
  decide +kernel
def t105334 : CertTree := (.conflictDup 3 5 8 10)
theorem t105334_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,0,10,3,2] [] [] t105334 = true := by
  decide +kernel
def t105333 : CertTree := (.branch false t144406 [(2,t144407),(5,t144408),(8,t144409)])
theorem t105333_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,10,0,3,2] [] [] t105333 = true := by
  dsimp only [t105333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144406_ok,t144407_ok,t144408_ok,t144409_ok]
  decide +kernel
def t105332 : CertTree := (.branch false t144402 [(2,t144403),(7,t144404),(8,t144405)])
theorem t105332_ok : checkTreeNode 12 85 11 [1,7,0,4,9,10,6,0,0,3,2] [] [] t105332 = true := by
  dsimp only [t105332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144402_ok,t144403_ok,t144404_ok,t144405_ok]
  decide +kernel
def t105331 : CertTree := (.branch false t144398 [(5,t144399),(7,t144400),(8,t144401)])
theorem t105331_ok : checkTreeNode 12 85 11 [1,7,10,4,9,0,6,0,0,3,2] [] [] t105331 = true := by
  dsimp only [t105331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144398_ok,t144399_ok,t144400_ok,t144401_ok]
  decide +kernel
def t105330 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105330_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,0,0,3,2] [10] [] t105330 = true := by
  decide +kernel
def t105329 : CertTree := (.conflictDup 2 4 8 10)
theorem t105329_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,0,10,3,2] [] [] t105329 = true := by
  decide +kernel
def t105328 : CertTree := (.conflictDup 1 3 6 8)
theorem t105328_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,10,0,3,2] [] [] t105328 = true := by
  decide +kernel
def t105327 : CertTree := (.conflictDup 1 3 5 7)
theorem t105327_ok : checkTreeNode 12 85 11 [1,7,9,4,0,10,6,0,0,3,2] [] [] t105327 = true := by
  decide +kernel
def t105326 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t105326_ok : checkTreeNode 12 85 11 [1,7,9,4,10,0,6,0,0,3,2] [] [] t105326 = true := by
  decide +kernel
def t105325 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t105325_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,0,0,3,2] [10] [] t105325 = true := by
  decide +kernel
def t67567 : CertTree := (.conflictDup 6 8 8 11)
theorem t67567_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,6,8,9,3,2] [] [] t67567 = true := by
  decide +kernel
def t67566 : CertTree := (.conflictDup 3 5 5 7)
theorem t67566_ok : checkTreeNode 12 85 10 [1,0,0,4,9,7,6,8,0,3,2] [] [] t67566 = true := by
  decide +kernel
def t67565 : CertTree := (.conflictDup 2 4 5 7)
theorem t67565_ok : checkTreeNode 12 85 10 [1,0,9,4,0,7,6,8,0,3,2] [] [] t67565 = true := by
  decide +kernel
def t67564 : CertTree := (.advance 0 2 t105378)
theorem t67564_ok : checkTreeNode 12 85 10 [1,9,0,4,0,7,6,8,0,3,2] [] [] t67564 = true := by
  dsimp only [t67564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105378_ok]
  decide +kernel
def t67563 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67563_ok : checkTreeNode 12 85 10 [1,0,0,4,0,7,6,8,0,3,2] [9] [] t67563 = true := by
  decide +kernel
def t67562 : CertTree := (.conflictDup 3 5 8 10)
theorem t67562_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,0,9,3,2] [] [] t67562 = true := by
  decide +kernel
def t67561 : CertTree := (.conflictDup 4 6 6 8)
theorem t67561_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,9,0,3,2] [] [] t67561 = true := by
  decide +kernel
def t67560 : CertTree := (.conflictDup 2 4 5 7)
theorem t67560_ok : checkTreeNode 12 85 10 [1,0,9,4,8,7,6,0,0,3,2] [] [] t67560 = true := by
  decide +kernel
def t67559 : CertTree := (.advance 0 2 t105377)
theorem t67559_ok : checkTreeNode 12 85 10 [1,9,0,4,8,7,6,0,0,3,2] [] [] t67559 = true := by
  dsimp only [t67559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105377_ok]
  decide +kernel
def t67558 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67558_ok : checkTreeNode 12 85 10 [1,0,0,4,8,7,6,0,0,3,2] [9] [] t67558 = true := by
  decide +kernel
def t67557 : CertTree := (.conflictDup 2 4 8 10)
theorem t67557_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,0,9,3,2] [] [] t67557 = true := by
  decide +kernel
def t67556 : CertTree := (.branch false t105373 [(1,t105374),(4,t105375),(8,t105376)])
theorem t67556_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,9,0,3,2] [] [] t67556 = true := by
  dsimp only [t67556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105373_ok,t105374_ok,t105375_ok,t105376_ok]
  decide +kernel
def t67555 : CertTree := (.conflictDup 3 5 5 7)
theorem t67555_ok : checkTreeNode 12 85 10 [1,0,8,4,9,7,6,0,0,3,2] [] [] t67555 = true := by
  decide +kernel
def t67554 : CertTree := (.advance 0 2 t105372)
theorem t67554_ok : checkTreeNode 12 85 10 [1,9,8,4,0,7,6,0,0,3,2] [] [] t67554 = true := by
  dsimp only [t67554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105372_ok]
  decide +kernel
def t67553 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67553_ok : checkTreeNode 12 85 10 [1,0,8,4,0,7,6,0,0,3,2] [9] [] t67553 = true := by
  decide +kernel
def t67552 : CertTree := (.branch false t105367 [(2,t105368),(4,t105369),(7,t105370),(8,t105371)])
theorem t67552_ok : checkTreeNode 12 85 10 [1,8,0,4,0,7,6,0,0,3,2] [] [] t67552 = true := by
  dsimp only [t67552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105367_ok,t105368_ok,t105369_ok,t105370_ok,t105371_ok]
  decide +kernel
def t67551 : CertTree := (.conflictDup 6 8 8 11)
theorem t67551_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,6,8,9,3,2] [] [] t67551 = true := by
  decide +kernel
def t67550 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67550_ok : checkTreeNode 12 85 10 [1,0,0,4,7,9,6,8,0,3,2] [] [] t67550 = true := by
  decide +kernel
def t67549 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67549_ok : checkTreeNode 12 85 10 [1,0,9,4,7,0,6,8,0,3,2] [] [] t67549 = true := by
  decide +kernel
def t67548 : CertTree := (.advance 0 2 t105366)
theorem t67548_ok : checkTreeNode 12 85 10 [1,9,0,4,7,0,6,8,0,3,2] [] [] t67548 = true := by
  dsimp only [t67548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105366_ok]
  decide +kernel
def t67547 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67547_ok : checkTreeNode 12 85 10 [1,0,0,4,7,0,6,8,0,3,2] [9] [] t67547 = true := by
  decide +kernel
def t67546 : CertTree := (.conflictDup 5 7 8 11)
theorem t67546_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,0,9,3,2] [] [] t67546 = true := by
  decide +kernel
def t67545 : CertTree := (.conflictDup 4 6 6 8)
theorem t67545_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,9,0,3,2] [] [] t67545 = true := by
  decide +kernel
def t67544 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67544_ok : checkTreeNode 12 85 10 [1,0,9,4,7,8,6,0,0,3,2] [] [] t67544 = true := by
  decide +kernel
def t67543 : CertTree := (.advance 0 2 t105365)
theorem t67543_ok : checkTreeNode 12 85 10 [1,9,0,4,7,8,6,0,0,3,2] [] [] t67543 = true := by
  dsimp only [t67543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105365_ok]
  decide +kernel
def t67542 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67542_ok : checkTreeNode 12 85 10 [1,0,0,4,7,8,6,0,0,3,2] [9] [] t67542 = true := by
  decide +kernel
def t67541 : CertTree := (.branch false t105360 [(2,t105361),(5,t105362),(7,t105363),(8,t105364)])
theorem t67541_ok : checkTreeNode 12 85 10 [1,8,0,4,7,0,6,0,0,3,2] [] [] t67541 = true := by
  dsimp only [t67541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105360_ok,t105361_ok,t105362_ok,t105363_ok,t105364_ok]
  decide +kernel
def t67540 : CertTree := (.conflictDup 6 8 8 11)
theorem t67540_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,8,9,3,2] [] [] t67540 = true := by
  decide +kernel
def t67539 : CertTree := (.branch false t105356 [(1,t105357),(4,t105358),(8,t105359)])
theorem t67539_ok : checkTreeNode 12 85 10 [1,0,7,4,0,9,6,8,0,3,2] [] [] t67539 = true := by
  dsimp only [t67539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105356_ok,t105357_ok,t105358_ok,t105359_ok]
  decide +kernel
def t67538 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e44831441881cc3162882),(926,p 0x5cb4a05a4e447314398818c3162882),(556,p 0x18c60a1082)] [])
theorem t67538_ok : checkTreeNode 12 85 10 [1,0,7,4,9,0,6,8,0,3,2] [] [] t67538 = true := by
  decide +kernel
def t67537 : CertTree := (.advance 0 2 t105355)
theorem t67537_ok : checkTreeNode 12 85 10 [1,9,7,4,0,0,6,8,0,3,2] [] [] t67537 = true := by
  dsimp only [t67537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105355_ok]
  decide +kernel
def t67536 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67536_ok : checkTreeNode 12 85 10 [1,0,7,4,0,0,6,8,0,3,2] [9] [] t67536 = true := by
  decide +kernel
def t67535 : CertTree := (.conflictDup 5 7 8 11)
theorem t67535_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,0,9,3,2] [] [] t67535 = true := by
  decide +kernel
def t67534 : CertTree := (.branch false t105351 [(1,t105352),(4,t105353),(8,t105354)])
theorem t67534_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,9,0,3,2] [] [] t67534 = true := by
  dsimp only [t67534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105351_ok,t105352_ok,t105353_ok,t105354_ok]
  decide +kernel
def t67533 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67533_ok : checkTreeNode 12 85 10 [1,0,7,4,9,8,6,0,0,3,2] [] [] t67533 = true := by
  decide +kernel
def t67532 : CertTree := (.advance 0 2 t105350)
theorem t67532_ok : checkTreeNode 12 85 10 [1,9,7,4,0,8,6,0,0,3,2] [] [] t67532 = true := by
  dsimp only [t67532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105350_ok]
  decide +kernel
def t67531 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67531_ok : checkTreeNode 12 85 10 [1,0,7,4,0,8,6,0,0,3,2] [9] [] t67531 = true := by
  decide +kernel
def t67530 : CertTree := (.branch false t105345 [(2,t105346),(4,t105347),(5,t105348),(7,t105349)])
theorem t67530_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,0,9,3,2] [] [] t67530 = true := by
  dsimp only [t67530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105345_ok,t105346_ok,t105347_ok,t105348_ok,t105349_ok]
  decide +kernel
def t67529 : CertTree := (.branch false t105340 [(2,t105341),(4,t105342),(5,t105343),(8,t105344)])
theorem t67529_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,9,0,3,2] [] [] t67529 = true := by
  dsimp only [t67529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105340_ok,t105341_ok,t105342_ok,t105343_ok,t105344_ok]
  decide +kernel
def t67528 : CertTree := (.branch false t105335 [(2,t105336),(4,t105337),(7,t105338),(8,t105339)])
theorem t67528_ok : checkTreeNode 12 85 10 [1,7,0,4,0,9,6,0,0,3,2] [] [] t67528 = true := by
  dsimp only [t67528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105335_ok,t105336_ok,t105337_ok,t105338_ok,t105339_ok]
  decide +kernel
def t67527 : CertTree := (.branch false t105330 [(2,t105331),(5,t105332),(7,t105333),(8,t105334)])
theorem t67527_ok : checkTreeNode 12 85 10 [1,7,0,4,9,0,6,0,0,3,2] [] [] t67527 = true := by
  dsimp only [t67527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105330_ok,t105331_ok,t105332_ok,t105333_ok,t105334_ok]
  decide +kernel
def t67526 : CertTree := (.branch false t105325 [(4,t105326),(5,t105327),(7,t105328),(8,t105329)])
theorem t67526_ok : checkTreeNode 12 85 10 [1,7,9,4,0,0,6,0,0,3,2] [] [] t67526 = true := by
  dsimp only [t67526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105325_ok,t105326_ok,t105327_ok,t105328_ok,t105329_ok]
  decide +kernel
def t67525 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t67525_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,0,0,3,2] [9] [] t67525 = true := by
  decide +kernel
def t36338 : CertTree := (.conflictDup 5 7 8 11)
theorem t36338_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,0,8,3,2] [] [] t36338 = true := by
  decide +kernel
def t36337 : CertTree := (.branch false t67563 [(1,t67564),(2,t67565),(4,t67566),(8,t67567)])
theorem t36337_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,8,0,3,2] [] [] t36337 = true := by
  dsimp only [t36337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67563_ok,t67564_ok,t67565_ok,t67566_ok,t67567_ok]
  decide +kernel
def t36336 : CertTree := (.branch false t67558 [(1,t67559),(2,t67560),(7,t67561),(8,t67562)])
theorem t36336_ok : checkTreeNode 12 85 9 [1,0,0,4,8,7,6,0,0,3,2] [] [] t36336 = true := by
  dsimp only [t36336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67558_ok,t67559_ok,t67560_ok,t67561_ok,t67562_ok]
  decide +kernel
def t36335 : CertTree := (.branch false t67553 [(1,t67554),(4,t67555),(7,t67556),(8,t67557)])
theorem t36335_ok : checkTreeNode 12 85 9 [1,0,8,4,0,7,6,0,0,3,2] [] [] t36335 = true := by
  dsimp only [t36335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67553_ok,t67554_ok,t67555_ok,t67556_ok,t67557_ok]
  decide +kernel
def t36334 : CertTree := (.advance 0 2 t67552)
theorem t36334_ok : checkTreeNode 12 85 9 [1,8,0,4,0,7,6,0,0,3,2] [] [] t36334 = true := by
  dsimp only [t36334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67552_ok]
  decide +kernel
def t36333 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36333_ok : checkTreeNode 12 85 9 [1,0,0,4,0,7,6,0,0,3,2] [8] [] t36333 = true := by
  decide +kernel
def t36332 : CertTree := (.conflictDup 3 5 8 10)
theorem t36332_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,0,8,3,2] [] [] t36332 = true := by
  decide +kernel
def t36331 : CertTree := (.branch false t67547 [(1,t67548),(2,t67549),(5,t67550),(8,t67551)])
theorem t36331_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,8,0,3,2] [] [] t36331 = true := by
  dsimp only [t36331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67547_ok,t67548_ok,t67549_ok,t67550_ok,t67551_ok]
  decide +kernel
def t36330 : CertTree := (.branch false t67542 [(1,t67543),(2,t67544),(7,t67545),(8,t67546)])
theorem t36330_ok : checkTreeNode 12 85 9 [1,0,0,4,7,8,6,0,0,3,2] [] [] t36330 = true := by
  dsimp only [t36330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67542_ok,t67543_ok,t67544_ok,t67545_ok,t67546_ok]
  decide +kernel
def t36329 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t36329_ok : checkTreeNode 12 85 9 [1,0,8,4,7,0,6,0,0,3,2] [] [] t36329 = true := by
  decide +kernel
def t36328 : CertTree := (.advance 0 2 t67541)
theorem t36328_ok : checkTreeNode 12 85 9 [1,8,0,4,7,0,6,0,0,3,2] [] [] t36328 = true := by
  dsimp only [t36328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67541_ok]
  decide +kernel
def t36327 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36327_ok : checkTreeNode 12 85 9 [1,0,0,4,7,0,6,0,0,3,2] [8] [] t36327 = true := by
  decide +kernel
def t36326 : CertTree := (.conflictDup 2 4 8 10)
theorem t36326_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,0,8,3,2] [] [] t36326 = true := by
  decide +kernel
def t36325 : CertTree := (.branch false t67536 [(1,t67537),(4,t67538),(5,t67539),(8,t67540)])
theorem t36325_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,8,0,3,2] [] [] t36325 = true := by
  dsimp only [t36325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67536_ok,t67537_ok,t67538_ok,t67539_ok,t67540_ok]
  decide +kernel
def t36324 : CertTree := (.branch false t67531 [(1,t67532),(4,t67533),(7,t67534),(8,t67535)])
theorem t36324_ok : checkTreeNode 12 85 9 [1,0,7,4,0,8,6,0,0,3,2] [] [] t36324 = true := by
  dsimp only [t36324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67531_ok,t67532_ok,t67533_ok,t67534_ok,t67535_ok]
  decide +kernel
def t36323 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t36323_ok : checkTreeNode 12 85 9 [1,0,7,4,8,0,6,0,0,3,2] [] [] t36323 = true := by
  decide +kernel
def t36322 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t36322_ok : checkTreeNode 12 85 9 [1,8,7,4,0,0,6,0,0,3,2] [] [] t36322 = true := by
  decide +kernel
def t36321 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36321_ok : checkTreeNode 12 85 9 [1,0,7,4,0,0,6,0,0,3,2] [8] [] t36321 = true := by
  decide +kernel
def t36320 : CertTree := (.branch false t67525 [(2,t67526),(4,t67527),(5,t67528),(7,t67529),(8,t67530)])
theorem t36320_ok : checkTreeNode 12 85 9 [1,7,0,4,0,0,6,0,0,3,2] [] [] t36320 = true := by
  dsimp only [t36320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67525_ok,t67526_ok,t67527_ok,t67528_ok,t67529_ok,t67530_ok]
  decide +kernel
def t18434 : CertTree := (.branch false t36333 [(1,t36334),(2,t36335),(4,t36336),(7,t36337),(8,t36338)])
theorem t18434_ok : checkTreeNode 12 85 8 [1,0,0,4,0,7,6,0,0,3,2] [] [] t18434 = true := by
  dsimp only [t18434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36333_ok,t36334_ok,t36335_ok,t36336_ok,t36337_ok,t36338_ok]
  decide +kernel
def t18433 : CertTree := (.branch false t36327 [(1,t36328),(2,t36329),(5,t36330),(7,t36331),(8,t36332)])
theorem t18433_ok : checkTreeNode 12 85 8 [1,0,0,4,7,0,6,0,0,3,2] [] [] t18433 = true := by
  dsimp only [t18433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36327_ok,t36328_ok,t36329_ok,t36330_ok,t36331_ok,t36332_ok]
  decide +kernel
def t18432 : CertTree := (.branch false t36321 [(1,t36322),(4,t36323),(5,t36324),(7,t36325),(8,t36326)])
theorem t18432_ok : checkTreeNode 12 85 8 [1,0,7,4,0,0,6,0,0,3,2] [] [] t18432 = true := by
  dsimp only [t18432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36321_ok,t36322_ok,t36323_ok,t36324_ok,t36325_ok,t36326_ok]
  decide +kernel
def t18431 : CertTree := (.advance 0 2 t36320)
theorem t18431_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,6,0,0,3,2] [] [] t18431 = true := by
  dsimp only [t18431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36320_ok]
  decide +kernel
end Pure12L85
