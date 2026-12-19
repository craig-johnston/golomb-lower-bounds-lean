import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190216 : CertTree := (.conflictDup 3 6 7 10)
theorem t190216_ok : checkTreeNode 12 85 14 [1,3,0,8,6,11,5,13,10,2,7] [] [] t190216 = true := by
  decide +kernel
def t190215 : CertTree := (.conflictDup 1 3 5 7)
theorem t190215_ok : checkTreeNode 12 85 14 [1,3,13,8,6,11,5,0,10,2,7] [] [] t190215 = true := by
  decide +kernel
def t190214 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190214_ok : checkTreeNode 12 85 14 [1,3,0,8,6,11,5,0,10,2,7] [13] [] t190214 = true := by
  decide +kernel
def t190213 : CertTree := (.conflictDup 4 6 7 10)
theorem t190213_ok : checkTreeNode 12 85 14 [1,3,0,6,12,11,5,13,8,2,7] [] [] t190213 = true := by
  decide +kernel
def t190212 : CertTree := (.conflictDup 0 3 8 11)
theorem t190212_ok : checkTreeNode 12 85 14 [1,3,13,6,12,11,5,0,8,2,7] [] [] t190212 = true := by
  decide +kernel
def t190211 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190211_ok : checkTreeNode 12 85 14 [1,3,0,6,12,11,5,0,8,2,7] [13] [] t190211 = true := by
  decide +kernel
def t164416 : CertTree := (.branch false t190214 [(2,t190215),(7,t190216)])
theorem t164416_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,5,0,10,2,7] [] [] t164416 = true := by
  dsimp only [t164416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190214_ok,t190215_ok,t190216_ok]
  decide +kernel
def t164415 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t164415_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,5,12,11,2,7] [] [] t164415 = true := by
  decide +kernel
def t164414 : CertTree := (.conflictDup 2 4 8 11)
theorem t164414_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,5,0,11,2,7] [] [] t164414 = true := by
  decide +kernel
def t164413 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164413_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,5,0,11,2,7] [12] [] t164413 = true := by
  decide +kernel
def t164412 : CertTree := (.conflictDup 6 8 8 11)
theorem t164412_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,5,12,8,2,7] [] [] t164412 = true := by
  decide +kernel
def t164411 : CertTree := (.branch false t190211 [(2,t190212),(7,t190213)])
theorem t164411_ok : checkTreeNode 12 85 13 [1,3,0,6,12,11,5,0,8,2,7] [] [] t164411 = true := by
  dsimp only [t164411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190211_ok,t190212_ok,t190213_ok]
  decide +kernel
def t164410 : CertTree := (.conflictDup 0 3 5 7)
theorem t164410_ok : checkTreeNode 12 85 13 [1,3,12,6,0,11,5,0,8,2,7] [] [] t164410 = true := by
  decide +kernel
def t164409 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164409_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,5,0,8,2,7] [12] [] t164409 = true := by
  decide +kernel
def t164408 : CertTree := (.conflictDup 4 7 7 10)
theorem t164408_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,5,10,12,2,7] [] [] t164408 = true := by
  decide +kernel
def t164407 : CertTree := (.conflictDup 1 3 6 8)
theorem t164407_ok : checkTreeNode 12 85 13 [1,3,12,6,11,8,5,10,0,2,7] [] [] t164407 = true := by
  decide +kernel
def t164406 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164406_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,5,10,0,2,7] [12] [] t164406 = true := by
  decide +kernel
def t164405 : CertTree := (.conflictDup 4 7 7 9)
theorem t164405_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,5,12,11,2,7] [] [] t164405 = true := by
  decide +kernel
def t164404 : CertTree := (.conflictDup 1 3 5 7)
theorem t164404_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,5,0,11,2,7] [] [] t164404 = true := by
  decide +kernel
def t164403 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164403_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,5,0,11,2,7] [12] [] t164403 = true := by
  decide +kernel
def t164352 : CertTree := (.conflictDup 3 5 8 11)
theorem t164352_ok : checkTreeNode 12 85 13 [1,3,0,11,10,5,8,6,12,2,7] [] [] t164352 = true := by
  decide +kernel
def t164351 : CertTree := (.conflictDup 2 4 4 7)
theorem t164351_ok : checkTreeNode 12 85 13 [1,3,12,11,10,5,8,6,0,2,7] [] [] t164351 = true := by
  decide +kernel
def t164350 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164350_ok : checkTreeNode 12 85 13 [1,3,0,11,10,5,8,6,0,2,7] [12] [] t164350 = true := by
  decide +kernel
def t164349 : CertTree := (.conflictDup 3 5 8 11)
theorem t164349_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,8,6,12,2,7] [] [] t164349 = true := by
  decide +kernel
def t164348 : CertTree := (.conflictDup 0 3 4 6)
theorem t164348_ok : checkTreeNode 12 85 13 [1,3,12,10,11,5,8,6,0,2,7] [] [] t164348 = true := by
  decide +kernel
def t164347 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164347_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,8,6,0,2,7] [12] [] t164347 = true := by
  decide +kernel
def t164346 : CertTree := (.conflictDup 3 5 7 9)
theorem t164346_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,11,6,12,2,7] [] [] t164346 = true := by
  decide +kernel
def t164345 : CertTree := (.conflictDup 0 3 5 7)
theorem t164345_ok : checkTreeNode 12 85 13 [1,3,12,8,10,5,11,6,0,2,7] [] [] t164345 = true := by
  decide +kernel
def t164344 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164344_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,11,6,0,2,7] [12] [] t164344 = true := by
  decide +kernel
def t127285 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127285_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,5,11,8,2,7] [] [] t127285 = true := by
  decide +kernel
def t127284 : CertTree := (.conflictDup 4 6 8 11)
theorem t127284_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,5,0,8,2,7] [] [] t127284 = true := by
  decide +kernel
def t127283 : CertTree := (.conflictDup 3 5 8 11)
theorem t127283_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,5,0,8,2,7] [] [] t127283 = true := by
  decide +kernel
def t127282 : CertTree := (.dual 10003 [(667,p 0x2e5a0e44731468a41852082902),(2000,p 0x22420e3c63142908)] [])
theorem t127282_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,5,0,8,2,7] [] [] t127282 = true := by
  decide +kernel
def t127281 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t127281_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,5,0,8,2,7] [11] [] t127281 = true := by
  decide +kernel
def t127280 : CertTree := (.conflictDup 6 8 8 10)
theorem t127280_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,5,8,11,2,7] [] [] t127280 = true := by
  decide +kernel
def t127279 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e2c518828c2),(417,p 0x5cb4a0524e24418820c2)] [])
theorem t127279_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,5,8,0,2,7] [] [] t127279 = true := by
  decide +kernel
def t127278 : CertTree := (.conflictDup 0 3 5 7)
theorem t127278_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,5,8,0,2,7] [] [] t127278 = true := by
  decide +kernel
def t127277 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127277_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,5,8,0,2,7] [11] [] t127277 = true := by
  decide +kernel
def t127276 : CertTree := (.conflictDup 5 7 8 10)
theorem t127276_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,0,11,2,7] [] [] t127276 = true := by
  decide +kernel
def t127275 : CertTree := (.conflictDup 3 5 6 8)
theorem t127275_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,11,0,2,7] [] [] t127275 = true := by
  decide +kernel
def t127274 : CertTree := (.conflictDup 1 3 4 6)
theorem t127274_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,5,0,0,2,7] [] [] t127274 = true := by
  decide +kernel
def t127273 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127273_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,5,0,0,2,7] [11] [] t127273 = true := by
  decide +kernel
def t127272 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t127272_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,11,10,2,7] [] [] t127272 = true := by
  decide +kernel
def t127271 : CertTree := (.advance 8 10 t164416)
theorem t127271_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,5,0,10,2,7] [] [] t127271 = true := by
  dsimp only [t127271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164416_ok]
  decide +kernel
def t127270 : CertTree := (.conflictDup 2 4 8 11)
theorem t127270_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,5,0,10,2,7] [] [] t127270 = true := by
  decide +kernel
def t127269 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127269_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,5,0,10,2,7] [11] [] t127269 = true := by
  decide +kernel
def t127268 : CertTree := (.branch false t164413 [(2,t164414),(7,t164415)])
theorem t127268_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,0,11,2,7] [] [] t127268 = true := by
  dsimp only [t127268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164413_ok,t164414_ok,t164415_ok]
  decide +kernel
def t127267 : CertTree := (.conflictDup 4 6 6 8)
theorem t127267_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,11,0,2,7] [] [] t127267 = true := by
  decide +kernel
def t127266 : CertTree := (.conflictDup 0 3 5 7)
theorem t127266_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,5,0,0,2,7] [] [] t127266 = true := by
  decide +kernel
def t127265 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127265_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,5,0,0,2,7] [11] [] t127265 = true := by
  decide +kernel
def t127264 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127264_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,5,11,8,2,7] [] [] t127264 = true := by
  decide +kernel
def t127263 : CertTree := (.branch false t164409 [(2,t164410),(4,t164411),(7,t164412)])
theorem t127263_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,5,0,8,2,7] [] [] t127263 = true := by
  dsimp only [t127263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164409_ok,t164410_ok,t164411_ok,t164412_ok]
  decide +kernel
def t127262 : CertTree := (.conflictDup 3 5 8 11)
theorem t127262_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,5,0,8,2,7] [] [] t127262 = true := by
  decide +kernel
def t127261 : CertTree := (.conflictDup 2 4 8 11)
theorem t127261_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,5,0,8,2,7] [] [] t127261 = true := by
  decide +kernel
def t127260 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t127260_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,5,0,8,2,7] [11] [] t127260 = true := by
  decide +kernel
def t127259 : CertTree := (.conflictDup 6 8 8 10)
theorem t127259_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,5,8,11,2,7] [] [] t127259 = true := by
  decide +kernel
def t127258 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e2c518828c2),(417,p 0x5cb4a0524e24418820c2)] [])
theorem t127258_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,5,8,0,2,7] [] [] t127258 = true := by
  decide +kernel
def t127257 : CertTree := (.conflictDup 0 3 5 7)
theorem t127257_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,5,8,0,2,7] [] [] t127257 = true := by
  decide +kernel
def t127256 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127256_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,5,8,0,2,7] [11] [] t127256 = true := by
  decide +kernel
def t127255 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t127255_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,11,10,2,7] [] [] t127255 = true := by
  decide +kernel
def t127254 : CertTree := (.conflictDup 4 6 8 11)
theorem t127254_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,5,0,10,2,7] [] [] t127254 = true := by
  decide +kernel
def t127253 : CertTree := (.dual 5 [(1,p 0x1525071a2948),(2,p 0x294a)] [])
theorem t127253_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,5,0,10,2,7] [] [] t127253 = true := by
  decide +kernel
def t127252 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t127252_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,0,10,2,7] [11] [] t127252 = true := by
  decide +kernel
def t127251 : CertTree := (.conflictDup 5 7 8 10)
theorem t127251_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,10,11,2,7] [] [] t127251 = true := by
  decide +kernel
def t127250 : CertTree := (.branch false t164406 [(2,t164407),(8,t164408)])
theorem t127250_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,5,10,0,2,7] [] [] t127250 = true := by
  dsimp only [t127250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164406_ok,t164407_ok,t164408_ok]
  decide +kernel
def t127249 : CertTree := (.conflictDup 0 3 6 8)
theorem t127249_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,5,10,0,2,7] [] [] t127249 = true := by
  decide +kernel
def t127248 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127248_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,10,0,2,7] [11] [] t127248 = true := by
  decide +kernel
def t127247 : CertTree := (.conflictDup 5 7 8 10)
theorem t127247_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,0,11,2,7] [] [] t127247 = true := by
  decide +kernel
def t127246 : CertTree := (.conflictDup 3 5 6 8)
theorem t127246_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,11,0,2,7] [] [] t127246 = true := by
  decide +kernel
def t127245 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t127245_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,5,0,0,2,7] [] [] t127245 = true := by
  decide +kernel
def t127244 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127244_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,0,0,2,7] [11] [] t127244 = true := by
  decide +kernel
def t127243 : CertTree := (.branch false t164403 [(2,t164404),(7,t164405)])
theorem t127243_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,0,11,2,7] [] [] t127243 = true := by
  dsimp only [t127243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164403_ok,t164404_ok,t164405_ok]
  decide +kernel
def t127242 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t127242_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,11,0,2,7] [] [] t127242 = true := by
  decide +kernel
def t127241 : CertTree := (.conflictDup 0 3 5 7)
theorem t127241_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,5,0,0,2,7] [] [] t127241 = true := by
  decide +kernel
def t127240 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127240_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,0,0,2,7] [11] [] t127240 = true := by
  decide +kernel
def t127121 : CertTree := (.conflictDup 5 7 8 10)
theorem t127121_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,8,6,11,2,7] [] [] t127121 = true := by
  decide +kernel
def t127120 : CertTree := (.branch false t164350 [(2,t164351),(8,t164352)])
theorem t127120_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,8,6,0,2,7] [] [] t127120 = true := by
  dsimp only [t127120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164350_ok,t164351_ok,t164352_ok]
  decide +kernel
def t127119 : CertTree := (.conflictDup 1 3 6 8)
theorem t127119_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,8,6,0,2,7] [] [] t127119 = true := by
  decide +kernel
def t127118 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127118_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,8,6,0,2,7] [11] [] t127118 = true := by
  decide +kernel
def t127117 : CertTree := (.conflictDup 5 7 8 10)
theorem t127117_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,8,6,11,2,7] [] [] t127117 = true := by
  decide +kernel
def t127116 : CertTree := (.branch false t164347 [(2,t164348),(8,t164349)])
theorem t127116_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,8,6,0,2,7] [] [] t127116 = true := by
  dsimp only [t127116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164347_ok,t164348_ok,t164349_ok]
  decide +kernel
def t127115 : CertTree := (.conflictDup 1 3 6 8)
theorem t127115_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,8,6,0,2,7] [] [] t127115 = true := by
  decide +kernel
def t127114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127114_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,8,6,0,2,7] [11] [] t127114 = true := by
  decide +kernel
def t127113 : CertTree := (.conflictDup 4 6 8 10)
theorem t127113_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,10,6,11,2,7] [] [] t127113 = true := by
  decide +kernel
def t127112 : CertTree := (.dual 9997 [(278,p 0x172d2816938b498524a34618830c2),(555,p 0xb96940b49c524c34618830c2)] [])
theorem t127112_ok : checkTreeNode 12 85 12 [1,3,0,11,8,5,10,6,0,2,7] [] [] t127112 = true := by
  decide +kernel
def t127111 : CertTree := (.conflictDup 0 3 5 7)
theorem t127111_ok : checkTreeNode 12 85 12 [1,3,11,0,8,5,10,6,0,2,7] [] [] t127111 = true := by
  decide +kernel
def t127110 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127110_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,10,6,0,2,7] [11] [] t127110 = true := by
  decide +kernel
def t127109 : CertTree := (.conflictDup 4 6 8 10)
theorem t127109_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,0,6,11,2,7] [] [] t127109 = true := by
  decide +kernel
def t127108 : CertTree := (.dual 9997 [(278,p 0x172d2816938b498524a34618830c2),(555,p 0xb96940b49c524c34618830c2)] [])
theorem t127108_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,11,6,0,2,7] [] [] t127108 = true := by
  decide +kernel
def t127107 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127107_ok : checkTreeNode 12 85 12 [1,3,11,10,8,5,0,6,0,2,7] [] [] t127107 = true := by
  decide +kernel
def t127106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127106_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,0,6,0,2,7] [11] [] t127106 = true := by
  decide +kernel
def t127105 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127105_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,10,6,11,2,7] [] [] t127105 = true := by
  decide +kernel
def t127104 : CertTree := (.conflictDup 4 6 6 8)
theorem t127104_ok : checkTreeNode 12 85 12 [1,3,0,8,11,5,10,6,0,2,7] [] [] t127104 = true := by
  decide +kernel
def t127103 : CertTree := (.conflictDup 0 3 5 7)
theorem t127103_ok : checkTreeNode 12 85 12 [1,3,11,8,0,5,10,6,0,2,7] [] [] t127103 = true := by
  decide +kernel
def t127102 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127102_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,10,6,0,2,7] [11] [] t127102 = true := by
  decide +kernel
def t127101 : CertTree := (.dual 10002 [(833,p 0x54839839ca24418820c2),(834,p 0x44839839ca24418820c2)] [])
theorem t127101_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,0,6,11,2,7] [] [] t127101 = true := by
  decide +kernel
def t127100 : CertTree := (.branch false t164344 [(2,t164345),(8,t164346)])
theorem t127100_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,11,6,0,2,7] [] [] t127100 = true := by
  dsimp only [t127100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164344_ok,t164345_ok,t164346_ok]
  decide +kernel
def t127099 : CertTree := (.conflictDup 0 3 4 6)
theorem t127099_ok : checkTreeNode 12 85 12 [1,3,11,8,10,5,0,6,0,2,7] [] [] t127099 = true := by
  decide +kernel
def t127098 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127098_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,0,6,0,2,7] [11] [] t127098 = true := by
  decide +kernel
def t90290 : CertTree := (.branch false t127281 [(2,t127282),(3,t127283),(5,t127284),(7,t127285)])
theorem t90290_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,0,8,2,7] [] [] t90290 = true := by
  dsimp only [t90290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127281_ok,t127282_ok,t127283_ok,t127284_ok,t127285_ok]
  decide +kernel
def t90289 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90289_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,8,10,2,7] [] [] t90289 = true := by
  decide +kernel
def t90288 : CertTree := (.branch false t127277 [(2,t127278),(3,t127279),(8,t127280)])
theorem t90288_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,5,8,0,2,7] [] [] t90288 = true := by
  dsimp only [t90288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127277_ok,t127278_ok,t127279_ok,t127280_ok]
  decide +kernel
def t90287 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t90287_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,5,8,0,2,7] [] [] t90287 = true := by
  decide +kernel
def t90286 : CertTree := (.conflictDup 1 3 6 8)
theorem t90286_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,5,8,0,2,7] [] [] t90286 = true := by
  decide +kernel
def t90285 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90285_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,5,8,0,2,7] [10] [] t90285 = true := by
  decide +kernel
def t90284 : CertTree := (.conflictDup 4 7 8 11)
theorem t90284_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,0,10,2,7] [] [] t90284 = true := by
  decide +kernel
def t90283 : CertTree := (.dual 10001 [(323,p 0x5cb4a05a4e2d261492913c618830c2),(322,p 0x2e5a502d2714930f2c518828c2),(968,p 0x14948b1c318818c2)] [])
theorem t90283_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,10,0,2,7] [] [] t90283 = true := by
  decide +kernel
def t90282 : CertTree := (.branch false t127273 [(2,t127274),(7,t127275),(8,t127276)])
theorem t90282_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,5,0,0,2,7] [] [] t90282 = true := by
  dsimp only [t90282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127273_ok,t127274_ok,t127275_ok,t127276_ok]
  decide +kernel
def t90281 : CertTree := (.conflictDup 1 3 5 7)
theorem t90281_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,5,0,0,2,7] [] [] t90281 = true := by
  decide +kernel
def t90280 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90280_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,5,0,0,2,7] [10] [] t90280 = true := by
  decide +kernel
def t90279 : CertTree := (.branch false t127269 [(2,t127270),(5,t127271),(7,t127272)])
theorem t90279_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,0,10,2,7] [] [] t90279 = true := by
  dsimp only [t90279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127269_ok,t127270_ok,t127271_ok,t127272_ok]
  decide +kernel
def t90278 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t90278_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,10,0,2,7] [] [] t90278 = true := by
  decide +kernel
def t90277 : CertTree := (.branch false t127265 [(2,t127266),(7,t127267),(8,t127268)])
theorem t90277_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,5,0,0,2,7] [] [] t90277 = true := by
  dsimp only [t90277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127265_ok,t127266_ok,t127267_ok,t127268_ok]
  decide +kernel
def t90276 : CertTree := (.conflictDup 0 3 3 5)
theorem t90276_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,5,0,0,2,7] [] [] t90276 = true := by
  decide +kernel
def t90275 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90275_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,5,0,0,2,7] [10] [] t90275 = true := by
  decide +kernel
def t90274 : CertTree := (.branch false t127260 [(2,t127261),(4,t127262),(5,t127263),(7,t127264)])
theorem t90274_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,0,8,2,7] [] [] t90274 = true := by
  dsimp only [t90274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127260_ok,t127261_ok,t127262_ok,t127263_ok,t127264_ok]
  decide +kernel
def t90273 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90273_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,8,10,2,7] [] [] t90273 = true := by
  decide +kernel
def t90272 : CertTree := (.branch false t127256 [(2,t127257),(4,t127258),(8,t127259)])
theorem t90272_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,5,8,0,2,7] [] [] t90272 = true := by
  dsimp only [t90272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127256_ok,t127257_ok,t127258_ok,t127259_ok]
  decide +kernel
def t90271 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t90271_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,5,8,0,2,7] [] [] t90271 = true := by
  decide +kernel
def t90270 : CertTree := (.conflictDup 1 3 6 8)
theorem t90270_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,5,8,0,2,7] [] [] t90270 = true := by
  decide +kernel
def t90269 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90269_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,8,0,2,7] [10] [] t90269 = true := by
  decide +kernel
def t90268 : CertTree := (.branch false t127252 [(2,t127253),(4,t127254),(7,t127255)])
theorem t90268_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,0,10,2,7] [] [] t90268 = true := by
  dsimp only [t90268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127252_ok,t127253_ok,t127254_ok,t127255_ok]
  decide +kernel
def t90267 : CertTree := (.branch false t127248 [(2,t127249),(4,t127250),(8,t127251)])
theorem t90267_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,10,0,2,7] [] [] t90267 = true := by
  dsimp only [t90267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127248_ok,t127249_ok,t127250_ok,t127251_ok]
  decide +kernel
def t90266 : CertTree := (.branch false t127244 [(2,t127245),(7,t127246),(8,t127247)])
theorem t90266_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,0,0,2,7] [] [] t90266 = true := by
  dsimp only [t90266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127244_ok,t127245_ok,t127246_ok,t127247_ok]
  decide +kernel
def t90265 : CertTree := (.conflictDup 1 3 5 7)
theorem t90265_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,0,0,2,7] [] [] t90265 = true := by
  decide +kernel
def t90264 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90264_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,0,0,2,7] [10] [] t90264 = true := by
  decide +kernel
def t90263 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2)] [])
theorem t90263_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,0,10,2,7] [] [] t90263 = true := by
  decide +kernel
def t90262 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t90262_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,10,0,2,7] [] [] t90262 = true := by
  decide +kernel
def t90261 : CertTree := (.branch false t127240 [(2,t127241),(7,t127242),(8,t127243)])
theorem t90261_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,5,0,0,2,7] [] [] t90261 = true := by
  dsimp only [t90261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127240_ok,t127241_ok,t127242_ok,t127243_ok]
  decide +kernel
def t90260 : CertTree := (.conflictDup 0 3 3 5)
theorem t90260_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,5,0,0,2,7] [] [] t90260 = true := by
  decide +kernel
def t90259 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90259_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,0,0,2,7] [10] [] t90259 = true := by
  decide +kernel
def t90188 : CertTree := (.conflictDup 5 8 8 11)
theorem t90188_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,8,6,10,2,7] [] [] t90188 = true := by
  decide +kernel
def t90187 : CertTree := (.branch false t127118 [(2,t127119),(3,t127120),(8,t127121)])
theorem t90187_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,8,6,0,2,7] [] [] t90187 = true := by
  dsimp only [t90187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127118_ok,t127119_ok,t127120_ok,t127121_ok]
  decide +kernel
def t90186 : CertTree := (.branch false t127114 [(2,t127115),(4,t127116),(8,t127117)])
theorem t90186_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,8,6,0,2,7] [] [] t90186 = true := by
  dsimp only [t90186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127114_ok,t127115_ok,t127116_ok,t127117_ok]
  decide +kernel
def t90185 : CertTree := (.conflictDup 0 3 6 8)
theorem t90185_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,8,6,0,2,7] [] [] t90185 = true := by
  decide +kernel
def t90184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90184_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,8,6,0,2,7] [10] [] t90184 = true := by
  decide +kernel
def t90183 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t90183_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,0,6,10,2,7] [] [] t90183 = true := by
  decide +kernel
def t90182 : CertTree := (.branch false t127110 [(2,t127111),(3,t127112),(8,t127113)])
theorem t90182_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,10,6,0,2,7] [] [] t90182 = true := by
  dsimp only [t90182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127110_ok,t127111_ok,t127112_ok,t127113_ok]
  decide +kernel
def t90181 : CertTree := (.branch false t127106 [(2,t127107),(6,t127108),(8,t127109)])
theorem t90181_ok : checkTreeNode 12 85 11 [1,3,0,10,8,5,0,6,0,2,7] [] [] t90181 = true := by
  dsimp only [t90181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127106_ok,t127107_ok,t127108_ok,t127109_ok]
  decide +kernel
def t90180 : CertTree := (.conflictDup 1 3 4 6)
theorem t90180_ok : checkTreeNode 12 85 11 [1,3,10,0,8,5,0,6,0,2,7] [] [] t90180 = true := by
  decide +kernel
def t90179 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90179_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,0,6,0,2,7] [10] [] t90179 = true := by
  decide +kernel
def t90178 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t90178_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,6,10,2,7] [] [] t90178 = true := by
  decide +kernel
def t90177 : CertTree := (.branch false t127102 [(2,t127103),(4,t127104),(8,t127105)])
theorem t90177_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,6,0,2,7] [] [] t90177 = true := by
  dsimp only [t90177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127102_ok,t127103_ok,t127104_ok,t127105_ok]
  decide +kernel
def t90176 : CertTree := (.branch false t127098 [(2,t127099),(6,t127100),(8,t127101)])
theorem t90176_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,6,0,2,7] [] [] t90176 = true := by
  dsimp only [t90176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127098_ok,t127099_ok,t127100_ok,t127101_ok]
  decide +kernel
def t90175 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t90175_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,6,0,2,7] [] [] t90175 = true := by
  decide +kernel
def t90174 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90174_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,6,0,2,7] [10] [] t90174 = true := by
  decide +kernel
def t54368 : CertTree := (.advance 8 10 t90290)
theorem t54368_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,0,8,2,7] [] [] t54368 = true := by
  dsimp only [t54368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90290_ok]
  decide +kernel
def t54367 : CertTree := (.branch false t90285 [(2,t90286),(3,t90287),(5,t90288),(8,t90289)])
theorem t54367_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,5,8,0,2,7] [] [] t54367 = true := by
  dsimp only [t54367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90285_ok,t90286_ok,t90287_ok,t90288_ok,t90289_ok]
  decide +kernel
def t54366 : CertTree := (.branch false t90280 [(2,t90281),(3,t90282),(7,t90283),(8,t90284)])
theorem t54366_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,5,0,0,2,7] [] [] t54366 = true := by
  dsimp only [t54366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90280_ok,t90281_ok,t90282_ok,t90283_ok,t90284_ok]
  decide +kernel
def t54365 : CertTree := (.branch false t90275 [(2,t90276),(5,t90277),(7,t90278),(8,t90279)])
theorem t54365_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,5,0,0,2,7] [] [] t54365 = true := by
  dsimp only [t54365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90275_ok,t90276_ok,t90277_ok,t90278_ok,t90279_ok]
  decide +kernel
def t54364 : CertTree := (.advance 8 10 t90274)
theorem t54364_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,0,8,2,7] [] [] t54364 = true := by
  dsimp only [t54364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90274_ok]
  decide +kernel
def t54363 : CertTree := (.branch false t90269 [(2,t90270),(4,t90271),(5,t90272),(8,t90273)])
theorem t54363_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,8,0,2,7] [] [] t54363 = true := by
  dsimp only [t54363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90269_ok,t90270_ok,t90271_ok,t90272_ok,t90273_ok]
  decide +kernel
def t54362 : CertTree := (.branch false t90264 [(2,t90265),(4,t90266),(7,t90267),(8,t90268)])
theorem t54362_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,0,0,2,7] [] [] t54362 = true := by
  dsimp only [t54362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90264_ok,t90265_ok,t90266_ok,t90267_ok,t90268_ok]
  decide +kernel
def t54361 : CertTree := (.branch false t90259 [(2,t90260),(5,t90261),(7,t90262),(8,t90263)])
theorem t54361_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,0,0,2,7] [] [] t54361 = true := by
  dsimp only [t54361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90259_ok,t90260_ok,t90261_ok,t90262_ok,t90263_ok]
  decide +kernel
def t54336 : CertTree := (.branch false t90184 [(2,t90185),(3,t90186),(4,t90187),(8,t90188)])
theorem t54336_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,8,6,0,2,7] [] [] t54336 = true := by
  dsimp only [t54336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90184_ok,t90185_ok,t90186_ok,t90187_ok,t90188_ok]
  decide +kernel
def t54335 : CertTree := (.branch false t90179 [(2,t90180),(3,t90181),(6,t90182),(8,t90183)])
theorem t54335_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,0,6,0,2,7] [] [] t54335 = true := by
  dsimp only [t54335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90179_ok,t90180_ok,t90181_ok,t90182_ok,t90183_ok]
  decide +kernel
def t54334 : CertTree := (.branch false t90174 [(2,t90175),(4,t90176),(6,t90177),(8,t90178)])
theorem t54334_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,6,0,2,7] [] [] t54334 = true := by
  dsimp only [t54334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90174_ok,t90175_ok,t90176_ok,t90177_ok,t90178_ok]
  decide +kernel
def t54333 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54333_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,9,2,8] [] [] t54333 = true := by
  decide +kernel
def t54332 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e29261492913c618830c2),(351,p 0xb94940b1c318818c2),(702,p 0x14948b1c318818c2)] [])
theorem t54332_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,6,0,2,8] [] [] t54332 = true := by
  decide +kernel
def t54331 : CertTree := (.dual 10002 [(250,p 0x5cb4a0b96730a39441c834618830c2),(167,p 0x5cb4a0a92730839441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t54331_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,6,0,2,8] [] [] t54331 = true := by
  decide +kernel
def t54330 : CertTree := (.conflictDup 1 3 4 6)
theorem t54330_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,6,0,2,8] [] [] t54330 = true := by
  decide +kernel
def t54329 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54329_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,6,0,2,8] [9] [] t54329 = true := by
  decide +kernel
def t29008 : CertTree := (.advance 9 11 t54368)
theorem t29008_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,8,2,7] [] [] t29008 = true := by
  dsimp only [t29008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54368_ok]
  decide +kernel
def t29007 : CertTree := (.advance 9 11 t54367)
theorem t29007_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,8,0,2,7] [] [] t29007 = true := by
  dsimp only [t29007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54367_ok]
  decide +kernel
def t29006 : CertTree := (.advance 9 11 t54366)
theorem t29006_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,5,0,0,2,7] [] [] t29006 = true := by
  dsimp only [t29006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54366_ok]
  decide +kernel
def t29005 : CertTree := (.advance 9 11 t54365)
theorem t29005_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,5,0,0,2,7] [] [] t29005 = true := by
  dsimp only [t29005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54365_ok]
  decide +kernel
def t29004 : CertTree := (.dual 16 [(1,p 0xbae520e44731468a41852082902),(3,p 0xaa2420e3c63142908),(1,p 0x2a89083863182108)] [])
theorem t29004_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,5,0,0,2,7] [] [] t29004 = true := by
  decide +kernel
def t29003 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t29003_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,5,0,0,2,7] [8] [] t29003 = true := by
  decide +kernel
def t29002 : CertTree := (.advance 9 11 t54364)
theorem t29002_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,8,2,7] [] [] t29002 = true := by
  dsimp only [t29002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54364_ok]
  decide +kernel
def t29001 : CertTree := (.advance 9 11 t54363)
theorem t29001_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,8,0,2,7] [] [] t29001 = true := by
  dsimp only [t29001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54363_ok]
  decide +kernel
def t29000 : CertTree := (.advance 9 11 t54362)
theorem t29000_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,5,0,0,2,7] [] [] t29000 = true := by
  dsimp only [t29000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54362_ok]
  decide +kernel
def t28999 : CertTree := (.advance 9 11 t54361)
theorem t28999_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,5,0,0,2,7] [] [] t28999 = true := by
  dsimp only [t28999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54361_ok]
  decide +kernel
def t28998 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t28998_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,5,0,0,2,7] [] [] t28998 = true := by
  decide +kernel
def t28997 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t28997_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,0,2,7] [8] [] t28997 = true := by
  decide +kernel
def t28992 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t28992_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,8,2,7] [] [] t28992 = true := by
  decide +kernel
def t28991 : CertTree := (.advance 9 11 t54336)
theorem t28991_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,6,0,2,7] [] [] t28991 = true := by
  dsimp only [t28991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54336_ok]
  decide +kernel
def t28990 : CertTree := (.advance 9 11 t54335)
theorem t28990_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,6,0,2,7] [] [] t28990 = true := by
  dsimp only [t28990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54335_ok]
  decide +kernel
def t28989 : CertTree := (.advance 9 11 t54334)
theorem t28989_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,6,0,2,7] [] [] t28989 = true := by
  dsimp only [t28989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54334_ok]
  decide +kernel
def t28988 : CertTree := (.dual 9999 [(1333,p 0xb96941120e61e68841842082102),(667,p 0x1494911ce61a2108),(667,p 0x4a521ce71a2108),(666,p 0x1ce7162108)] [])
theorem t28988_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,6,0,2,7] [] [] t28988 = true := by
  decide +kernel
def t28987 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t28987_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,6,0,2,7] [8] [] t28987 = true := by
  decide +kernel
def t28986 : CertTree := (.branch false t54329 [(2,t54330),(3,t54331),(6,t54332),(8,t54333)])
theorem t28986_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,0,2,8] [] [] t28986 = true := by
  dsimp only [t28986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54329_ok,t54330_ok,t54331_ok,t54332_ok,t54333_ok]
  decide +kernel
def t28985 : CertTree := (.dual 48 [(2,p 0x2e5ad42d6916b41724e610728f34518828c2),(1,p 0x2e5ad42d6916b41320e60e728d2c418820c2),(2,p 0x2e5ad42d6916b41120e60e728d24418820c2),(3,p 0xb96b50b5a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28985_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,8,2,0] [] [] t28985 = true := by
  decide +kernel
def t28984 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a502d2712930f34518828c2),(1,p 0xb96b5172d2812938d2c418820c2),(2,p 0x5cb5a8b96940d24418820c2),(3,p 0x172d6a16948b1c318818c2),(1,p 0x5cb5a82108),(15,p 0x5ad6)] [])
theorem t28984_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,8,6,0,2,0] [] [] t28984 = true := by
  decide +kernel
def t28983 : CertTree := (.dual 10003 [(455,p 0x172d6a2e5a5054839841ca2c518820c2),(454,p 0x172d6a2e5a504c839841ca2c518820c2),(455,p 0x172d6a2e5a504c839841ca24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t28983_ok : checkTreeNode 12 85 9 [1,3,0,8,7,5,0,6,0,2,0] [] [] t28983 = true := by
  decide +kernel
def t28982 : CertTree := (.conflictDup 0 3 4 6)
theorem t28982_ok : checkTreeNode 12 85 9 [1,3,8,0,7,5,0,6,0,2,0] [] [] t28982 = true := by
  decide +kernel
def t28981 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e610728f34518828c2),(1,p 0x5cb5a8b96941320e60e728d2c418820c2),(2,p 0x5cb5a8b96941120e60e728d24418820c2),(3,p 0xb96b50b4a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28981_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,6,0,2,0] [8] [] t28981 = true := by
  decide +kernel
def t14751 : CertTree := (.branch false t29003 [(2,t29004),(3,t29005),(5,t29006),(7,t29007),(8,t29008)])
theorem t14751_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,0,2,7] [] [] t14751 = true := by
  dsimp only [t14751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29003_ok,t29004_ok,t29005_ok,t29006_ok,t29007_ok,t29008_ok]
  decide +kernel
def t14750 : CertTree := (.dual 10003 [(725,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(1014,p 0x5cb5a85ad254841c78e628b1c318818c2),(145,p 0x172d6a16b48842078c628b1c318818c2),(435,p 0xb96b5063182108)] [])
theorem t14750_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,7,2,0] [] [] t14750 = true := by
  decide +kernel
def t14749 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14749_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,7,0,2,0] [] [] t14749 = true := by
  decide +kernel
def t14748 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14748_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,5,0,0,2,0] [] [] t14748 = true := by
  decide +kernel
def t14747 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14747_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,5,0,0,2,0] [] [] t14747 = true := by
  decide +kernel
def t14746 : CertTree := (.dual 10004 [(556,p 0x5cb5a8bae5a0e4c831478c41852082902),(555,p 0x5cb5a8ba2420e3c63142908),(1389,p 0x5cb5a8a9084063182108),(1389,p 0x172d6a1084063182108)] [])
theorem t14746_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,5,0,0,2,0] [] [] t14746 = true := by
  decide +kernel
def t14745 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t14745_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,0,2,0] [7] [] t14745 = true := by
  decide +kernel
def t14744 : CertTree := (.branch false t28997 [(2,t28998),(4,t28999),(5,t29000),(7,t29001),(8,t29002)])
theorem t14744_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,0,2,7] [] [] t14744 = true := by
  dsimp only [t14744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28997_ok,t28998_ok,t28999_ok,t29000_ok,t29001_ok,t29002_ok]
  decide +kernel
def t14743 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14743_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,7,2,0] [] [] t14743 = true := by
  decide +kernel
def t14742 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c8a231482c518828c2),(417,p 0x5cb5a8b96940a49c8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14742_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,7,0,2,0] [] [] t14742 = true := by
  decide +kernel
def t14741 : CertTree := (.dual 10003 [(556,p 0x5cb5a8bae520e21061e394824418820c2),(1111,p 0x5cb5a8baa420e21061e394824418820c2)] [])
theorem t14741_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,5,0,0,2,0] [] [] t14741 = true := by
  decide +kernel
def t14740 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14740_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,5,0,0,2,0] [] [] t14740 = true := by
  decide +kernel
def t14739 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4d11ca40c51852882942),(1,p 0x172d6a2eb9283913c62902946),(2,p 0xb96b5175c841c89e3148),(3,p 0xb96b51744841c79a2948),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t14739_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,5,0,0,2,0] [] [] t14739 = true := by
  decide +kernel
def t14738 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c9a2394834518828c2),(1,p 0xb96b5175c941c89e31482c418820c2),(2,p 0xb96b5175c841c89e314824418820c2),(3,p 0xb96b51744841c79a29481c318818c2),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t14738_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,0,2,0] [7] [] t14738 = true := by
  decide +kernel
def t14730 : CertTree := (.branch false t28987 [(2,t28988),(3,t28989),(4,t28990),(6,t28991),(8,t28992)])
theorem t14730_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,0,2,7] [] [] t14730 = true := by
  dsimp only [t14730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28987_ok,t28988_ok,t28989_ok,t28990_ok,t28991_ok,t28992_ok]
  decide +kernel
def t14729 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14729_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,7,2,0] [] [] t14729 = true := by
  decide +kernel
def t14728 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14728_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,6,0,2,0] [] [] t14728 = true := by
  decide +kernel
def t14727 : CertTree := (.branch false t28981 [(2,t28982),(3,t28983),(6,t28984),(8,t28985),(10,t28986)])
theorem t14727_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,6,0,2,0] [] [] t14727 = true := by
  dsimp only [t14727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28981_ok,t28982_ok,t28983_ok,t28984_ok,t28985_ok,t28986_ok]
  decide +kernel
def t14726 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t14726_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,6,0,2,0] [] [] t14726 = true := by
  decide +kernel
def t14725 : CertTree := (.dual 20 [(3,p 0x5cb5a8b96941120e61e68841842082102),(1,p 0x172d6a1494911ce61a2108),(1,p 0x2e5ad41ce7162108),(1,p 0xb96b50739c294a)] [])
theorem t14725_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,6,0,2,0] [] [] t14725 = true := by
  decide +kernel
def t14724 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14724_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,0,2,0] [7] [] t14724 = true := by
  decide +kernel
def t6864 : CertTree := (.branch false t14745 [(2,t14746),(3,t14747),(5,t14748),(7,t14749),(8,t14750),(10,t14751)])
theorem t6864_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,5,0,0,2,0] [] [] t6864 = true := by
  dsimp only [t6864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14745_ok,t14746_ok,t14747_ok,t14748_ok,t14749_ok,t14750_ok,t14751_ok]
  decide +kernel
def t6863 : CertTree := (.branch false t14738 [(2,t14739),(4,t14740),(5,t14741),(7,t14742),(8,t14743),(10,t14744)])
theorem t6863_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,5,0,0,2,0] [] [] t6863 = true := by
  dsimp only [t6863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14738_ok,t14739_ok,t14740_ok,t14741_ok,t14742_ok,t14743_ok,t14744_ok]
  decide +kernel
def t6862 : CertTree := (.dual 10002 [(1429,p 0xb96b51744841c79a58841842082102),(2857,p 0xb96b51544841c7962108)] [])
theorem t6862_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,5,0,0,2,0] [] [] t6862 = true := by
  decide +kernel
def t6861 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t6861_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,0,2,0] [6] [] t6861 = true := by
  decide +kernel
def t6859 : CertTree := (.dual 9999 [(476,p 0xb96b50b5a4baa41cc3cf24418820c2),(476,p 0xb96b50b5a4ba241cc3cd24418820c2),(1429,p 0xb96b50b5a499e39cc34b1c318818c2),(476,p 0xb96b5111ce7162108),(476,p 0xb96b50739c2108)] [])
theorem t6859_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,6,2,0] [] [] t6859 = true := by
  decide +kernel
def t6858 : CertTree := (.branch false t14724 [(2,t14725),(3,t14726),(4,t14727),(6,t14728),(8,t14729),(10,t14730)])
theorem t6858_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,6,0,2,0] [] [] t6858 = true := by
  dsimp only [t6858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14724_ok,t14725_ok,t14726_ok,t14727_ok,t14728_ok,t14729_ok,t14730_ok]
  decide +kernel
end Pure12L85
