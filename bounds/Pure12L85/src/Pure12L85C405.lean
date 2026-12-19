import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201061 : CertTree := (.conflictDup 6 8 8 11)
theorem t201061_ok : checkTreeNode 12 85 14 [3,4,0,1,11,9,5,13,10,6,2] [] [] t201061 = true := by
  decide +kernel
def t201060 : CertTree := (.conflictDup 1 4 8 11)
theorem t201060_ok : checkTreeNode 12 85 14 [3,4,13,1,11,9,5,0,10,6,2] [] [] t201060 = true := by
  decide +kernel
def t201059 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201059_ok : checkTreeNode 12 85 14 [3,4,0,1,11,9,5,0,10,6,2] [13] [] t201059 = true := by
  decide +kernel
def t201058 : CertTree := (.conflictDup 6 8 8 10)
theorem t201058_ok : checkTreeNode 12 85 14 [3,4,0,1,11,5,10,9,13,6,2] [] [] t201058 = true := by
  decide +kernel
def t201057 : CertTree := (.conflictDup 1 3 3 6)
theorem t201057_ok : checkTreeNode 12 85 14 [3,4,13,1,11,5,10,9,0,6,2] [] [] t201057 = true := by
  decide +kernel
def t201056 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201056_ok : checkTreeNode 12 85 14 [3,4,0,1,11,5,10,9,0,6,2] [13] [] t201056 = true := by
  decide +kernel
def t201055 : CertTree := (.conflictDup 5 7 8 10)
theorem t201055_ok : checkTreeNode 12 85 14 [3,4,0,1,10,5,13,9,12,6,2] [] [] t201055 = true := by
  decide +kernel
def t201054 : CertTree := (.conflictDup 0 3 8 11)
theorem t201054_ok : checkTreeNode 12 85 14 [3,4,13,1,10,5,0,9,12,6,2] [] [] t201054 = true := by
  decide +kernel
def t201053 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201053_ok : checkTreeNode 12 85 14 [3,4,0,1,10,5,0,9,12,6,2] [13] [] t201053 = true := by
  decide +kernel
def t201052 : CertTree := (.conflictDup 6 8 8 10)
theorem t201052_ok : checkTreeNode 12 85 14 [3,4,0,1,11,5,9,10,13,6,2] [] [] t201052 = true := by
  decide +kernel
def t201051 : CertTree := (.conflictDup 2 4 5 7)
theorem t201051_ok : checkTreeNode 12 85 14 [3,4,13,1,11,5,9,10,0,6,2] [] [] t201051 = true := by
  decide +kernel
def t201050 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201050_ok : checkTreeNode 12 85 14 [3,4,0,1,11,5,9,10,0,6,2] [13] [] t201050 = true := by
  decide +kernel
def t201049 : CertTree := (.conflictDup 3 7 7 9)
theorem t201049_ok : checkTreeNode 12 85 14 [3,4,0,1,10,5,9,13,12,6,2] [] [] t201049 = true := by
  decide +kernel
def t201048 : CertTree := (.conflictDup 0 3 8 11)
theorem t201048_ok : checkTreeNode 12 85 14 [3,4,13,1,10,5,9,0,12,6,2] [] [] t201048 = true := by
  decide +kernel
def t201047 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201047_ok : checkTreeNode 12 85 14 [3,4,0,1,10,5,9,0,12,6,2] [13] [] t201047 = true := by
  decide +kernel
def t185257 : CertTree := (.conflictDup 6 8 8 11)
theorem t185257_ok : checkTreeNode 12 85 13 [3,4,0,1,10,0,5,12,9,6,2] [] [] t185257 = true := by
  decide +kernel
def t185256 : CertTree := (.conflictDup 5 7 8 11)
theorem t185256_ok : checkTreeNode 12 85 13 [3,4,0,1,10,12,5,0,9,6,2] [] [] t185256 = true := by
  decide +kernel
def t185255 : CertTree := (.conflictDup 1 4 8 11)
theorem t185255_ok : checkTreeNode 12 85 13 [3,4,12,1,10,0,5,0,9,6,2] [] [] t185255 = true := by
  decide +kernel
def t185254 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185254_ok : checkTreeNode 12 85 13 [3,4,0,1,10,0,5,0,9,6,2] [12] [] t185254 = true := by
  decide +kernel
def t185253 : CertTree := (.branch false t201059 [(2,t201060),(7,t201061)])
theorem t185253_ok : checkTreeNode 12 85 13 [3,4,0,1,11,9,5,0,10,6,2] [] [] t185253 = true := by
  dsimp only [t185253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201059_ok,t201060_ok,t201061_ok]
  decide +kernel
def t185252 : CertTree := (.conflictDup 3 6 8 11)
theorem t185252_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,5,0,12,6,2] [] [] t185252 = true := by
  decide +kernel
def t185251 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185251_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,5,12,0,6,2] [] [] t185251 = true := by
  decide +kernel
def t185250 : CertTree := (.conflictDup 0 3 4 6)
theorem t185250_ok : checkTreeNode 12 85 13 [3,4,12,1,10,9,5,0,0,6,2] [] [] t185250 = true := by
  decide +kernel
def t185249 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185249_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,5,0,0,6,2] [12] [] t185249 = true := by
  decide +kernel
def t185248 : CertTree := (.conflictDup 6 8 8 10)
theorem t185248_ok : checkTreeNode 12 85 13 [3,4,0,1,9,0,5,12,11,6,2] [] [] t185248 = true := by
  decide +kernel
def t185247 : CertTree := (.conflictDup 5 7 8 10)
theorem t185247_ok : checkTreeNode 12 85 13 [3,4,0,1,9,12,5,0,11,6,2] [] [] t185247 = true := by
  decide +kernel
def t185246 : CertTree := (.conflictDup 0 3 8 11)
theorem t185246_ok : checkTreeNode 12 85 13 [3,4,12,1,9,0,5,0,11,6,2] [] [] t185246 = true := by
  decide +kernel
def t185245 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185245_ok : checkTreeNode 12 85 13 [3,4,0,1,9,0,5,0,11,6,2] [12] [] t185245 = true := by
  decide +kernel
def t185244 : CertTree := (.conflictDup 4 6 8 11)
theorem t185244_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,5,0,12,6,2] [] [] t185244 = true := by
  decide +kernel
def t185243 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185243_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,5,12,0,6,2] [] [] t185243 = true := by
  decide +kernel
def t185242 : CertTree := (.conflictDup 1 3 5 7)
theorem t185242_ok : checkTreeNode 12 85 13 [3,4,12,1,9,11,5,0,0,6,2] [] [] t185242 = true := by
  decide +kernel
def t185241 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185241_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,5,0,0,6,2] [12] [] t185241 = true := by
  decide +kernel
def t185240 : CertTree := (.conflictDup 6 8 8 10)
theorem t185240_ok : checkTreeNode 12 85 13 [3,4,0,1,0,6,5,12,9,8,2] [] [] t185240 = true := by
  decide +kernel
def t185239 : CertTree := (.conflictDup 3 6 8 11)
theorem t185239_ok : checkTreeNode 12 85 13 [3,4,0,1,12,6,5,0,9,8,2] [] [] t185239 = true := by
  decide +kernel
def t185238 : CertTree := (.conflictDup 0 3 8 11)
theorem t185238_ok : checkTreeNode 12 85 13 [3,4,12,1,0,6,5,0,9,8,2] [] [] t185238 = true := by
  decide +kernel
def t185237 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185237_ok : checkTreeNode 12 85 13 [3,4,0,1,0,6,5,0,9,8,2] [12] [] t185237 = true := by
  decide +kernel
def t185236 : CertTree := (.conflictDup 5 8 8 10)
theorem t185236_ok : checkTreeNode 12 85 13 [3,4,0,1,0,6,5,9,12,8,2] [] [] t185236 = true := by
  decide +kernel
def t185235 : CertTree := (.dual 12 [(1,p 0xb96940b49c4a4c34618830c2)] [])
theorem t185235_ok : checkTreeNode 12 85 13 [3,4,0,1,12,6,5,9,0,8,2] [] [] t185235 = true := by
  decide +kernel
def t185234 : CertTree := (.conflictDup 0 4 5 8)
theorem t185234_ok : checkTreeNode 12 85 13 [3,4,12,1,0,6,5,9,0,8,2] [] [] t185234 = true := by
  decide +kernel
def t185233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185233_ok : checkTreeNode 12 85 13 [3,4,0,1,0,6,5,9,0,8,2] [12] [] t185233 = true := by
  decide +kernel
def t185232 : CertTree := (.conflictDup 4 6 8 11)
theorem t185232_ok : checkTreeNode 12 85 13 [3,4,0,1,12,5,11,10,9,6,2] [] [] t185232 = true := by
  decide +kernel
def t185231 : CertTree := (.conflictDup 1 4 8 11)
theorem t185231_ok : checkTreeNode 12 85 13 [3,4,12,1,0,5,11,10,9,6,2] [] [] t185231 = true := by
  decide +kernel
def t185230 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185230_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,11,10,9,6,2] [12] [] t185230 = true := by
  decide +kernel
def t185229 : CertTree := (.branch false t201056 [(2,t201057),(8,t201058)])
theorem t185229_ok : checkTreeNode 12 85 13 [3,4,0,1,11,5,10,9,0,6,2] [] [] t185229 = true := by
  dsimp only [t185229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201056_ok,t201057_ok,t201058_ok]
  decide +kernel
def t185228 : CertTree := (.branch false t201053 [(2,t201054),(6,t201055)])
theorem t185228_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,0,9,12,6,2] [] [] t185228 = true := by
  dsimp only [t185228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201053_ok,t201054_ok,t201055_ok]
  decide +kernel
def t185227 : CertTree := (.dual 12 [(1,p 0xb96940b49c4a4c34618830c2)] [])
theorem t185227_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,12,9,0,6,2] [] [] t185227 = true := by
  decide +kernel
def t185226 : CertTree := (.conflictDup 1 3 3 6)
theorem t185226_ok : checkTreeNode 12 85 13 [3,4,12,1,10,5,0,9,0,6,2] [] [] t185226 = true := by
  decide +kernel
def t185225 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185225_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,0,9,0,6,2] [12] [] t185225 = true := by
  decide +kernel
def t185224 : CertTree := (.conflictDup 3 6 8 11)
theorem t185224_ok : checkTreeNode 12 85 13 [3,4,0,1,12,5,9,11,10,6,2] [] [] t185224 = true := by
  decide +kernel
def t185223 : CertTree := (.conflictDup 1 3 8 10)
theorem t185223_ok : checkTreeNode 12 85 13 [3,4,12,1,0,5,9,11,10,6,2] [] [] t185223 = true := by
  decide +kernel
def t185222 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185222_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,9,11,10,6,2] [12] [] t185222 = true := by
  decide +kernel
def t185221 : CertTree := (.branch false t201050 [(2,t201051),(8,t201052)])
theorem t185221_ok : checkTreeNode 12 85 13 [3,4,0,1,11,5,9,10,0,6,2] [] [] t185221 = true := by
  dsimp only [t185221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201050_ok,t201051_ok,t201052_ok]
  decide +kernel
def t185220 : CertTree := (.branch false t201047 [(2,t201048),(7,t201049)])
theorem t185220_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,9,0,12,6,2] [] [] t185220 = true := by
  dsimp only [t185220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201047_ok,t201048_ok,t201049_ok]
  decide +kernel
def t185219 : CertTree := (.dual 13 [(1,p 0xb96940b49c4a4c3c618830c2)] [])
theorem t185219_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,9,12,0,6,2] [] [] t185219 = true := by
  decide +kernel
def t185218 : CertTree := (.conflictDup 1 3 3 6)
theorem t185218_ok : checkTreeNode 12 85 13 [3,4,12,1,10,5,9,0,0,6,2] [] [] t185218 = true := by
  decide +kernel
def t185217 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185217_ok : checkTreeNode 12 85 13 [3,4,0,1,10,5,9,0,0,6,2] [12] [] t185217 = true := by
  decide +kernel
def t185216 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t185216_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,6,12,9,8,2] [] [] t185216 = true := by
  decide +kernel
def t185215 : CertTree := (.conflictDup 4 6 8 10)
theorem t185215_ok : checkTreeNode 12 85 13 [3,4,0,1,12,5,6,0,9,8,2] [] [] t185215 = true := by
  decide +kernel
def t185214 : CertTree := (.conflictDup 0 3 8 11)
theorem t185214_ok : checkTreeNode 12 85 13 [3,4,12,1,0,5,6,0,9,8,2] [] [] t185214 = true := by
  decide +kernel
def t185213 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185213_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,6,0,9,8,2] [12] [] t185213 = true := by
  decide +kernel
def t185212 : CertTree := (.conflictDup 5 8 8 10)
theorem t185212_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,6,9,12,8,2] [] [] t185212 = true := by
  decide +kernel
def t185211 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185211_ok : checkTreeNode 12 85 13 [3,4,0,1,12,5,6,9,0,8,2] [] [] t185211 = true := by
  decide +kernel
def t185210 : CertTree := (.conflictDup 0 4 5 8)
theorem t185210_ok : checkTreeNode 12 85 13 [3,4,12,1,0,5,6,9,0,8,2] [] [] t185210 = true := by
  decide +kernel
def t185209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185209_ok : checkTreeNode 12 85 13 [3,4,0,1,0,5,6,9,0,8,2] [12] [] t185209 = true := by
  decide +kernel
def t156378 : CertTree := (.branch false t185254 [(2,t185255),(5,t185256),(7,t185257)])
theorem t156378_ok : checkTreeNode 12 85 12 [3,4,0,1,10,0,5,0,9,6,2] [] [] t156378 = true := by
  dsimp only [t156378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185254_ok,t185255_ok,t185256_ok,t185257_ok]
  decide +kernel
def t156377 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156377_ok : checkTreeNode 12 85 12 [3,4,0,1,0,10,5,9,11,6,2] [] [] t156377 = true := by
  decide +kernel
def t156376 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156376_ok : checkTreeNode 12 85 12 [3,4,0,1,11,10,5,9,0,6,2] [] [] t156376 = true := by
  decide +kernel
def t156375 : CertTree := (.conflictDup 1 3 5 7)
theorem t156375_ok : checkTreeNode 12 85 12 [3,4,11,1,0,10,5,9,0,6,2] [] [] t156375 = true := by
  decide +kernel
def t156374 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156374_ok : checkTreeNode 12 85 12 [3,4,0,1,0,10,5,9,0,6,2] [11] [] t156374 = true := by
  decide +kernel
def t156373 : CertTree := (.conflictDup 6 8 8 10)
theorem t156373_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,5,11,10,6,2] [] [] t156373 = true := by
  decide +kernel
def t156372 : CertTree := (.advance 3 5 t185253)
theorem t156372_ok : checkTreeNode 12 85 12 [3,4,0,1,11,9,5,0,10,6,2] [] [] t156372 = true := by
  dsimp only [t156372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185253_ok]
  decide +kernel
def t156371 : CertTree := (.conflictDup 0 3 8 11)
theorem t156371_ok : checkTreeNode 12 85 12 [3,4,11,1,0,9,5,0,10,6,2] [] [] t156371 = true := by
  decide +kernel
def t156370 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156370_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,5,0,10,6,2] [11] [] t156370 = true := by
  decide +kernel
def t156369 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t156369_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,5,10,11,6,2] [] [] t156369 = true := by
  decide +kernel
def t156368 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156368_ok : checkTreeNode 12 85 12 [3,4,0,1,11,9,5,10,0,6,2] [] [] t156368 = true := by
  decide +kernel
def t156367 : CertTree := (.conflictDup 1 3 6 8)
theorem t156367_ok : checkTreeNode 12 85 12 [3,4,11,1,0,9,5,10,0,6,2] [] [] t156367 = true := by
  decide +kernel
def t156366 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156366_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,5,10,0,6,2] [11] [] t156366 = true := by
  decide +kernel
def t156365 : CertTree := (.branch false t185249 [(2,t185250),(7,t185251),(8,t185252)])
theorem t156365_ok : checkTreeNode 12 85 12 [3,4,0,1,10,9,5,0,0,6,2] [] [] t156365 = true := by
  dsimp only [t156365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185249_ok,t185250_ok,t185251_ok,t185252_ok]
  decide +kernel
def t156364 : CertTree := (.branch false t185245 [(2,t185246),(5,t185247),(7,t185248)])
theorem t156364_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,5,0,11,6,2] [] [] t156364 = true := by
  dsimp only [t156364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185245_ok,t185246_ok,t185247_ok,t185248_ok]
  decide +kernel
def t156363 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156363_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,5,11,0,6,2] [] [] t156363 = true := by
  decide +kernel
def t156362 : CertTree := (.branch false t185241 [(2,t185242),(7,t185243),(8,t185244)])
theorem t156362_ok : checkTreeNode 12 85 12 [3,4,0,1,9,11,5,0,0,6,2] [] [] t156362 = true := by
  dsimp only [t156362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185241_ok,t185242_ok,t185243_ok,t185244_ok]
  decide +kernel
def t156361 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t156361_ok : checkTreeNode 12 85 12 [3,4,11,1,9,0,5,0,0,6,2] [] [] t156361 = true := by
  decide +kernel
def t156360 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t156360_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,5,0,0,6,2] [11] [] t156360 = true := by
  decide +kernel
def t156359 : CertTree := (.branch false t185237 [(2,t185238),(4,t185239),(7,t185240)])
theorem t156359_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,5,0,9,8,2] [] [] t156359 = true := by
  dsimp only [t156359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185237_ok,t185238_ok,t185239_ok,t185240_ok]
  decide +kernel
def t156358 : CertTree := (.branch false t185233 [(2,t185234),(4,t185235),(8,t185236)])
theorem t156358_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,5,9,0,8,2] [] [] t156358 = true := by
  dsimp only [t156358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185233_ok,t185234_ok,t185235_ok,t185236_ok]
  decide +kernel
def t156357 : CertTree := (.branch false t185230 [(2,t185231),(4,t185232)])
theorem t156357_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,11,10,9,6,2] [] [] t156357 = true := by
  dsimp only [t156357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185230_ok,t185231_ok,t185232_ok]
  decide +kernel
def t156356 : CertTree := (.conflictDup 3 6 8 11)
theorem t156356_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,0,10,9,6,2] [] [] t156356 = true := by
  decide +kernel
def t156355 : CertTree := (.conflictDup 1 3 8 10)
theorem t156355_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,0,10,9,6,2] [] [] t156355 = true := by
  decide +kernel
def t156354 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156354_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,0,10,9,6,2] [11] [] t156354 = true := by
  decide +kernel
def t156353 : CertTree := (.conflictDup 5 7 8 10)
theorem t156353_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,11,9,10,6,2] [] [] t156353 = true := by
  decide +kernel
def t156352 : CertTree := (.conflictDup 4 6 8 10)
theorem t156352_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,0,9,10,6,2] [] [] t156352 = true := by
  decide +kernel
def t156351 : CertTree := (.conflictDup 0 3 8 11)
theorem t156351_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,0,9,10,6,2] [] [] t156351 = true := by
  decide +kernel
def t156350 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156350_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,0,9,10,6,2] [11] [] t156350 = true := by
  decide +kernel
def t156349 : CertTree := (.conflictDup 6 8 8 11)
theorem t156349_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,10,9,11,6,2] [] [] t156349 = true := by
  decide +kernel
def t156348 : CertTree := (.advance 3 5 t185229)
theorem t156348_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,10,9,0,6,2] [] [] t156348 = true := by
  dsimp only [t156348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185229_ok]
  decide +kernel
def t156347 : CertTree := (.conflictDup 0 4 6 8)
theorem t156347_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,10,9,0,6,2] [] [] t156347 = true := by
  decide +kernel
def t156346 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156346_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,10,9,0,6,2] [11] [] t156346 = true := by
  decide +kernel
def t156345 : CertTree := (.branch false t185225 [(2,t185226),(6,t185227),(8,t185228)])
theorem t156345_ok : checkTreeNode 12 85 12 [3,4,0,1,10,5,0,9,0,6,2] [] [] t156345 = true := by
  dsimp only [t156345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185225_ok,t185226_ok,t185227_ok,t185228_ok]
  decide +kernel
def t156344 : CertTree := (.branch false t185222 [(2,t185223),(4,t185224)])
theorem t156344_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,11,10,6,2] [] [] t156344 = true := by
  dsimp only [t156344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185222_ok,t185223_ok,t185224_ok]
  decide +kernel
def t156343 : CertTree := (.conflictDup 4 6 8 10)
theorem t156343_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,9,0,10,6,2] [] [] t156343 = true := by
  decide +kernel
def t156342 : CertTree := (.conflictDup 0 3 8 11)
theorem t156342_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,9,0,10,6,2] [] [] t156342 = true := by
  decide +kernel
def t156341 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156341_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,0,10,6,2] [11] [] t156341 = true := by
  decide +kernel
def t156340 : CertTree := (.conflictDup 6 8 8 11)
theorem t156340_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,10,11,6,2] [] [] t156340 = true := by
  decide +kernel
def t156339 : CertTree := (.advance 3 5 t185221)
theorem t156339_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,9,10,0,6,2] [] [] t156339 = true := by
  dsimp only [t156339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185221_ok]
  decide +kernel
def t156338 : CertTree := (.conflictDup 0 4 6 8)
theorem t156338_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,9,10,0,6,2] [] [] t156338 = true := by
  decide +kernel
def t156337 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156337_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,10,0,6,2] [11] [] t156337 = true := by
  decide +kernel
def t156336 : CertTree := (.branch false t185217 [(2,t185218),(7,t185219),(8,t185220)])
theorem t156336_ok : checkTreeNode 12 85 12 [3,4,0,1,10,5,9,0,0,6,2] [] [] t156336 = true := by
  dsimp only [t156336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185217_ok,t185218_ok,t185219_ok,t185220_ok]
  decide +kernel
def t156335 : CertTree := (.conflictDup 5 7 8 11)
theorem t156335_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,11,9,6,8,2] [] [] t156335 = true := by
  decide +kernel
def t156334 : CertTree := (.conflictDup 4 6 8 11)
theorem t156334_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,0,9,6,8,2] [] [] t156334 = true := by
  decide +kernel
def t156333 : CertTree := (.conflictDup 1 4 8 11)
theorem t156333_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,0,9,6,8,2] [] [] t156333 = true := by
  decide +kernel
def t156332 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156332_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,0,9,6,8,2] [11] [] t156332 = true := by
  decide +kernel
def t156331 : CertTree := (.conflictDup 6 8 8 10)
theorem t156331_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,11,6,9,8,2] [] [] t156331 = true := by
  decide +kernel
def t156330 : CertTree := (.conflictDup 3 6 8 10)
theorem t156330_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,0,6,9,8,2] [] [] t156330 = true := by
  decide +kernel
def t156329 : CertTree := (.conflictDup 0 4 8 11)
theorem t156329_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,0,6,9,8,2] [] [] t156329 = true := by
  decide +kernel
def t156328 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156328_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,0,6,9,8,2] [11] [] t156328 = true := by
  decide +kernel
def t156327 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156327_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,6,11,8,2] [] [] t156327 = true := by
  decide +kernel
def t156326 : CertTree := (.dual 9996 [(667,p 0x172d281693894984a4a34618830c2),(166,p 0x5cb4a04a4e34618830c2)] [])
theorem t156326_ok : checkTreeNode 12 85 12 [3,4,0,1,11,5,9,6,0,8,2] [] [] t156326 = true := by
  decide +kernel
def t156325 : CertTree := (.conflictDup 1 3 6 8)
theorem t156325_ok : checkTreeNode 12 85 12 [3,4,11,1,0,5,9,6,0,8,2] [] [] t156325 = true := by
  decide +kernel
def t156324 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156324_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,9,6,0,8,2] [11] [] t156324 = true := by
  decide +kernel
def t156323 : CertTree := (.branch false t185213 [(2,t185214),(4,t185215),(7,t185216)])
theorem t156323_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,6,0,9,8,2] [] [] t156323 = true := by
  dsimp only [t156323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185213_ok,t185214_ok,t185215_ok,t185216_ok]
  decide +kernel
def t156322 : CertTree := (.branch false t185209 [(2,t185210),(4,t185211),(8,t185212)])
theorem t156322_ok : checkTreeNode 12 85 12 [3,4,0,1,0,5,6,9,0,8,2] [] [] t156322 = true := by
  dsimp only [t156322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185209_ok,t185210_ok,t185211_ok,t185212_ok]
  decide +kernel
def t116427 : CertTree := (.conflictDup 6 8 8 10)
theorem t116427_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,5,10,9,6,2] [] [] t116427 = true := by
  decide +kernel
def t116426 : CertTree := (.conflictDup 5 7 8 10)
theorem t116426_ok : checkTreeNode 12 85 11 [3,4,0,1,0,10,5,0,9,6,2] [] [] t116426 = true := by
  decide +kernel
def t116425 : CertTree := (.advance 3 5 t156378)
theorem t116425_ok : checkTreeNode 12 85 11 [3,4,0,1,10,0,5,0,9,6,2] [] [] t116425 = true := by
  dsimp only [t116425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156378_ok]
  decide +kernel
def t116424 : CertTree := (.conflictDup 0 3 8 11)
theorem t116424_ok : checkTreeNode 12 85 11 [3,4,10,1,0,0,5,0,9,6,2] [] [] t116424 = true := by
  decide +kernel
def t116423 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116423_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,5,0,9,6,2] [10] [] t116423 = true := by
  decide +kernel
def t116422 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t116422_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,5,9,10,6,2] [] [] t116422 = true := by
  decide +kernel
def t116421 : CertTree := (.branch false t156374 [(2,t156375),(4,t156376),(8,t156377)])
theorem t116421_ok : checkTreeNode 12 85 11 [3,4,0,1,0,10,5,9,0,6,2] [] [] t116421 = true := by
  dsimp only [t116421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156374_ok,t156375_ok,t156376_ok,t156377_ok]
  decide +kernel
def t116420 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116420_ok : checkTreeNode 12 85 11 [3,4,0,1,10,0,5,9,0,6,2] [] [] t116420 = true := by
  decide +kernel
def t116419 : CertTree := (.conflictDup 1 3 6 8)
theorem t116419_ok : checkTreeNode 12 85 11 [3,4,10,1,0,0,5,9,0,6,2] [] [] t116419 = true := by
  decide +kernel
def t116418 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116418_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,5,9,0,6,2] [10] [] t116418 = true := by
  decide +kernel
def t116417 : CertTree := (.branch false t156370 [(2,t156371),(4,t156372),(7,t156373)])
theorem t116417_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,5,0,10,6,2] [] [] t116417 = true := by
  dsimp only [t116417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156370_ok,t156371_ok,t156372_ok,t156373_ok]
  decide +kernel
def t116416 : CertTree := (.branch false t156366 [(2,t156367),(4,t156368),(8,t156369)])
theorem t116416_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,5,10,0,6,2] [] [] t116416 = true := by
  dsimp only [t116416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156366_ok,t156367_ok,t156368_ok,t156369_ok]
  decide +kernel
def t116415 : CertTree := (.advance 3 5 t156365)
theorem t116415_ok : checkTreeNode 12 85 11 [3,4,0,1,10,9,5,0,0,6,2] [] [] t116415 = true := by
  dsimp only [t116415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156365_ok]
  decide +kernel
def t116414 : CertTree := (.conflictDup 1 3 5 7)
theorem t116414_ok : checkTreeNode 12 85 11 [3,4,10,1,0,9,5,0,0,6,2] [] [] t116414 = true := by
  decide +kernel
def t116413 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116413_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,5,0,0,6,2] [10] [] t116413 = true := by
  decide +kernel
def t116412 : CertTree := (.branch false t156360 [(2,t156361),(5,t156362),(7,t156363),(8,t156364)])
theorem t116412_ok : checkTreeNode 12 85 11 [3,4,0,1,9,0,5,0,0,6,2] [] [] t116412 = true := by
  dsimp only [t116412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156360_ok,t156361_ok,t156362_ok,t156363_ok,t156364_ok]
  decide +kernel
def t116411 : CertTree := (.conflictDup 6 8 8 10)
theorem t116411_ok : checkTreeNode 12 85 11 [3,4,0,1,0,8,5,10,6,9,2] [] [] t116411 = true := by
  decide +kernel
def t116410 : CertTree := (.conflictDup 3 5 9 11)
theorem t116410_ok : checkTreeNode 12 85 11 [3,4,0,1,10,8,5,0,6,9,2] [] [] t116410 = true := by
  decide +kernel
def t116409 : CertTree := (.conflictDup 2 4 9 11)
theorem t116409_ok : checkTreeNode 12 85 11 [3,4,10,1,0,8,5,0,6,9,2] [] [] t116409 = true := by
  decide +kernel
def t116408 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116408_ok : checkTreeNode 12 85 11 [3,4,0,1,0,8,5,0,6,9,2] [10] [] t116408 = true := by
  decide +kernel
def t116407 : CertTree := (.advance 5 7 t156359)
theorem t116407_ok : checkTreeNode 12 85 11 [3,4,0,1,0,6,5,0,9,8,2] [] [] t116407 = true := by
  dsimp only [t116407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156359_ok]
  decide +kernel
def t116406 : CertTree := (.advance 5 7 t156358)
theorem t116406_ok : checkTreeNode 12 85 11 [3,4,0,1,0,6,5,9,0,8,2] [] [] t116406 = true := by
  dsimp only [t116406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156358_ok]
  decide +kernel
def t116405 : CertTree := (.branch false t156354 [(2,t156355),(4,t156356),(6,t156357)])
theorem t116405_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,10,9,6,2] [] [] t116405 = true := by
  dsimp only [t116405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156354_ok,t156355_ok,t156356_ok,t156357_ok]
  decide +kernel
def t116404 : CertTree := (.conflictDup 5 7 8 10)
theorem t116404_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,10,0,9,6,2] [] [] t116404 = true := by
  decide +kernel
def t116403 : CertTree := (.conflictDup 4 6 8 10)
theorem t116403_ok : checkTreeNode 12 85 11 [3,4,0,1,10,5,0,0,9,6,2] [] [] t116403 = true := by
  decide +kernel
def t116402 : CertTree := (.conflictDup 0 3 8 11)
theorem t116402_ok : checkTreeNode 12 85 11 [3,4,10,1,0,5,0,0,9,6,2] [] [] t116402 = true := by
  decide +kernel
def t116401 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116401_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,0,9,6,2] [10] [] t116401 = true := by
  decide +kernel
def t116400 : CertTree := (.branch false t156350 [(2,t156351),(4,t156352),(6,t156353)])
theorem t116400_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,9,10,6,2] [] [] t116400 = true := by
  dsimp only [t116400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156350_ok,t156351_ok,t156352_ok,t156353_ok]
  decide +kernel
def t116399 : CertTree := (.branch false t156346 [(2,t156347),(4,t156348),(8,t156349)])
theorem t116399_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,10,9,0,6,2] [] [] t116399 = true := by
  dsimp only [t116399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156346_ok,t156347_ok,t156348_ok,t156349_ok]
  decide +kernel
def t116398 : CertTree := (.advance 3 5 t156345)
theorem t116398_ok : checkTreeNode 12 85 11 [3,4,0,1,10,5,0,9,0,6,2] [] [] t116398 = true := by
  dsimp only [t116398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156345_ok]
  decide +kernel
def t116397 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116397_ok : checkTreeNode 12 85 11 [3,4,10,1,0,5,0,9,0,6,2] [] [] t116397 = true := by
  decide +kernel
def t116396 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116396_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,9,0,6,2] [10] [] t116396 = true := by
  decide +kernel
def t116395 : CertTree := (.branch false t156341 [(2,t156342),(4,t156343),(7,t156344)])
theorem t116395_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,9,0,10,6,2] [] [] t116395 = true := by
  dsimp only [t116395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156341_ok,t156342_ok,t156343_ok,t156344_ok]
  decide +kernel
def t116394 : CertTree := (.branch false t156337 [(2,t156338),(4,t156339),(8,t156340)])
theorem t116394_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,9,10,0,6,2] [] [] t116394 = true := by
  dsimp only [t116394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156337_ok,t156338_ok,t156339_ok,t156340_ok]
  decide +kernel
def t116393 : CertTree := (.advance 3 5 t156336)
theorem t116393_ok : checkTreeNode 12 85 11 [3,4,0,1,10,5,9,0,0,6,2] [] [] t116393 = true := by
  dsimp only [t116393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156336_ok]
  decide +kernel
def t116392 : CertTree := (.conflictDup 1 3 5 7)
theorem t116392_ok : checkTreeNode 12 85 11 [3,4,10,1,0,5,9,0,0,6,2] [] [] t116392 = true := by
  decide +kernel
def t116391 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116391_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,9,0,0,6,2] [10] [] t116391 = true := by
  decide +kernel
def t116390 : CertTree := (.branch false t156332 [(2,t156333),(4,t156334),(6,t156335)])
theorem t116390_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,9,6,8,2] [] [] t116390 = true := by
  dsimp only [t116390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156332_ok,t156333_ok,t156334_ok,t156335_ok]
  decide +kernel
def t116389 : CertTree := (.conflictDup 5 7 8 10)
theorem t116389_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,10,8,6,9,2] [] [] t116389 = true := by
  decide +kernel
def t116388 : CertTree := (.conflictDup 3 5 9 11)
theorem t116388_ok : checkTreeNode 12 85 11 [3,4,0,1,10,5,0,8,6,9,2] [] [] t116388 = true := by
  decide +kernel
def t116387 : CertTree := (.conflictDup 2 4 9 11)
theorem t116387_ok : checkTreeNode 12 85 11 [3,4,10,1,0,5,0,8,6,9,2] [] [] t116387 = true := by
  decide +kernel
def t116386 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116386_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,8,6,9,2] [10] [] t116386 = true := by
  decide +kernel
def t116385 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116385_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,8,10,6,9,2] [] [] t116385 = true := by
  decide +kernel
def t116384 : CertTree := (.conflictDup 3 5 9 11)
theorem t116384_ok : checkTreeNode 12 85 11 [3,4,0,1,10,5,8,0,6,9,2] [] [] t116384 = true := by
  decide +kernel
def t116383 : CertTree := (.conflictDup 2 4 9 11)
theorem t116383_ok : checkTreeNode 12 85 11 [3,4,10,1,0,5,8,0,6,9,2] [] [] t116383 = true := by
  decide +kernel
def t116382 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116382_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,8,0,6,9,2] [10] [] t116382 = true := by
  decide +kernel
def t116381 : CertTree := (.branch false t156328 [(2,t156329),(4,t156330),(6,t156331)])
theorem t116381_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,0,6,9,8,2] [] [] t116381 = true := by
  dsimp only [t116381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156328_ok,t156329_ok,t156330_ok,t156331_ok]
  decide +kernel
def t116380 : CertTree := (.branch false t156324 [(2,t156325),(4,t156326),(8,t156327)])
theorem t116380_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,9,6,0,8,2] [] [] t116380 = true := by
  dsimp only [t116380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156324_ok,t156325_ok,t156326_ok,t156327_ok]
  decide +kernel
def t116379 : CertTree := (.advance 5 7 t156323)
theorem t116379_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,6,0,9,8,2] [] [] t116379 = true := by
  dsimp only [t116379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156323_ok]
  decide +kernel
def t116378 : CertTree := (.advance 5 7 t156322)
theorem t116378_ok : checkTreeNode 12 85 11 [3,4,0,1,0,5,6,9,0,8,2] [] [] t116378 = true := by
  dsimp only [t116378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156322_ok]
  decide +kernel
def t77291 : CertTree := (.branch false t116423 [(2,t116424),(4,t116425),(5,t116426),(7,t116427)])
theorem t77291_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,5,0,9,6,2] [] [] t77291 = true := by
  dsimp only [t77291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116423_ok,t116424_ok,t116425_ok,t116426_ok,t116427_ok]
  decide +kernel
def t77290 : CertTree := (.branch false t116418 [(2,t116419),(4,t116420),(5,t116421),(8,t116422)])
theorem t77290_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,5,9,0,6,2] [] [] t77290 = true := by
  dsimp only [t77290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116418_ok,t116419_ok,t116420_ok,t116421_ok,t116422_ok]
  decide +kernel
def t77289 : CertTree := (.branch false t116413 [(2,t116414),(4,t116415),(7,t116416),(8,t116417)])
theorem t77289_ok : checkTreeNode 12 85 10 [3,4,0,1,0,9,5,0,0,6,2] [] [] t77289 = true := by
  dsimp only [t77289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116413_ok,t116414_ok,t116415_ok,t116416_ok,t116417_ok]
  decide +kernel
def t77288 : CertTree := (.advance 3 5 t116412)
theorem t77288_ok : checkTreeNode 12 85 10 [3,4,0,1,9,0,5,0,0,6,2] [] [] t77288 = true := by
  dsimp only [t77288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116412_ok]
  decide +kernel
def t77287 : CertTree := (.dual 10002 [(55,p 0xbae5a0e4d11ca40c51862883142),(164,p 0xbae5a0e4d11ca40c51852882942),(54,p 0xbae4a0e45118a40c51852882942),(765,p 0x2eb9283913c62902946),(55,p 0x2ea9083913c62902946),(492,p 0x1744841c79a2948),(328,p 0x1321081e294a),(218,p 0x21081a294a)] [])
theorem t77287_ok : checkTreeNode 12 85 10 [3,4,9,1,0,0,5,0,0,6,2] [] [] t77287 = true := by
  decide +kernel
def t77286 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77286_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,5,0,0,6,2] [9] [] t77286 = true := by
  decide +kernel
def t77285 : CertTree := (.conflictDup 6 8 8 10)
theorem t77285_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,5,9,6,8,2] [] [] t77285 = true := by
  decide +kernel
def t77284 : CertTree := (.conflictDup 5 7 8 10)
theorem t77284_ok : checkTreeNode 12 85 10 [3,4,0,1,0,9,5,0,6,8,2] [] [] t77284 = true := by
  decide +kernel
def t77283 : CertTree := (.conflictDup 3 5 9 11)
theorem t77283_ok : checkTreeNode 12 85 10 [3,4,0,1,9,0,5,0,6,8,2] [] [] t77283 = true := by
  decide +kernel
def t77282 : CertTree := (.conflictDup 2 4 9 11)
theorem t77282_ok : checkTreeNode 12 85 10 [3,4,9,1,0,0,5,0,6,8,2] [] [] t77282 = true := by
  decide +kernel
def t77281 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77281_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,5,0,6,8,2] [9] [] t77281 = true := by
  decide +kernel
def t77280 : CertTree := (.branch false t116408 [(2,t116409),(4,t116410),(7,t116411)])
theorem t77280_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,5,0,6,9,2] [] [] t77280 = true := by
  dsimp only [t77280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116408_ok,t116409_ok,t116410_ok,t116411_ok]
  decide +kernel
def t77279 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77279_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,5,9,6,0,2] [] [] t77279 = true := by
  decide +kernel
def t77278 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t77278_ok : checkTreeNode 12 85 10 [3,4,0,1,9,8,5,0,6,0,2] [] [] t77278 = true := by
  decide +kernel
def t77277 : CertTree := (.conflictDup 1 3 5 7)
theorem t77277_ok : checkTreeNode 12 85 10 [3,4,9,1,0,8,5,0,6,0,2] [] [] t77277 = true := by
  decide +kernel
def t77276 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77276_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,5,0,6,0,2] [9] [] t77276 = true := by
  decide +kernel
def t77275 : CertTree := (.advance 9 11 t116407)
theorem t77275_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,5,0,9,8,2] [] [] t77275 = true := by
  dsimp only [t77275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116407_ok]
  decide +kernel
def t77274 : CertTree := (.advance 9 11 t116406)
theorem t77274_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,5,9,0,8,2] [] [] t77274 = true := by
  dsimp only [t77274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116406_ok]
  decide +kernel
def t77273 : CertTree := (.conflictDup 3 5 9 11)
theorem t77273_ok : checkTreeNode 12 85 10 [3,4,0,1,9,6,5,0,0,8,2] [] [] t77273 = true := by
  decide +kernel
def t77272 : CertTree := (.conflictDup 2 4 9 11)
theorem t77272_ok : checkTreeNode 12 85 10 [3,4,9,1,0,6,5,0,0,8,2] [] [] t77272 = true := by
  decide +kernel
def t77271 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77271_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,5,0,0,8,2] [9] [] t77271 = true := by
  decide +kernel
def t77270 : CertTree := (.branch false t116401 [(2,t116402),(4,t116403),(6,t116404),(7,t116405)])
theorem t77270_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,0,9,6,2] [] [] t77270 = true := by
  dsimp only [t77270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116401_ok,t116402_ok,t116403_ok,t116404_ok,t116405_ok]
  decide +kernel
def t77269 : CertTree := (.branch false t116396 [(2,t116397),(4,t116398),(6,t116399),(8,t116400)])
theorem t77269_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,9,0,6,2] [] [] t77269 = true := by
  dsimp only [t77269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116396_ok,t116397_ok,t116398_ok,t116399_ok,t116400_ok]
  decide +kernel
def t77268 : CertTree := (.branch false t116391 [(2,t116392),(4,t116393),(7,t116394),(8,t116395)])
theorem t77268_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,9,0,0,6,2] [] [] t77268 = true := by
  dsimp only [t77268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116391_ok,t116392_ok,t116393_ok,t116394_ok,t116395_ok]
  decide +kernel
def t77267 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t77267_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,0,0,0,6,2] [] [] t77267 = true := by
  decide +kernel
def t77266 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t77266_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,0,0,0,6,2] [] [] t77266 = true := by
  decide +kernel
def t77265 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77265_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,0,0,6,2] [9] [] t77265 = true := by
  decide +kernel
def t77264 : CertTree := (.advance 9 11 t116390)
theorem t77264_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,9,6,8,2] [] [] t77264 = true := by
  dsimp only [t77264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116390_ok]
  decide +kernel
def t77263 : CertTree := (.conflictDup 5 7 8 10)
theorem t77263_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,9,0,6,8,2] [] [] t77263 = true := by
  decide +kernel
def t77262 : CertTree := (.conflictDup 3 5 9 11)
theorem t77262_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,0,0,6,8,2] [] [] t77262 = true := by
  decide +kernel
def t77261 : CertTree := (.conflictDup 2 4 9 11)
theorem t77261_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,0,0,6,8,2] [] [] t77261 = true := by
  decide +kernel
def t77260 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77260_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,0,6,8,2] [9] [] t77260 = true := by
  decide +kernel
def t77259 : CertTree := (.branch false t116386 [(2,t116387),(4,t116388),(6,t116389)])
theorem t77259_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,8,6,9,2] [] [] t77259 = true := by
  dsimp only [t77259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116386_ok,t116387_ok,t116388_ok,t116389_ok]
  decide +kernel
def t77258 : CertTree := (.conflictDup 5 7 7 9)
theorem t77258_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,9,8,6,0,2] [] [] t77258 = true := by
  decide +kernel
def t77257 : CertTree := (.conflictDup 4 6 7 9)
theorem t77257_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,0,8,6,0,2] [] [] t77257 = true := by
  decide +kernel
def t77256 : CertTree := (.conflictDup 1 4 7 9)
theorem t77256_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,0,8,6,0,2] [] [] t77256 = true := by
  decide +kernel
def t77255 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t77255_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,8,6,0,2] [9] [] t77255 = true := by
  decide +kernel
def t77254 : CertTree := (.branch false t116382 [(2,t116383),(4,t116384),(7,t116385)])
theorem t77254_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,8,0,6,9,2] [] [] t77254 = true := by
  dsimp only [t77254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116382_ok,t116383_ok,t116384_ok,t116385_ok]
  decide +kernel
def t77253 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77253_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,8,9,6,0,2] [] [] t77253 = true := by
  decide +kernel
def t77252 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t77252_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,8,0,6,0,2] [] [] t77252 = true := by
  decide +kernel
def t77251 : CertTree := (.conflictDup 1 3 5 7)
theorem t77251_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,8,0,6,0,2] [] [] t77251 = true := by
  decide +kernel
def t77250 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77250_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,8,0,6,0,2] [9] [] t77250 = true := by
  decide +kernel
def t77249 : CertTree := (.advance 9 11 t116381)
theorem t77249_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,6,9,8,2] [] [] t77249 = true := by
  dsimp only [t77249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116381_ok]
  decide +kernel
def t77248 : CertTree := (.advance 9 11 t116380)
theorem t77248_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,9,6,0,8,2] [] [] t77248 = true := by
  dsimp only [t77248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116380_ok]
  decide +kernel
def t77247 : CertTree := (.conflictDup 3 5 9 11)
theorem t77247_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,0,6,0,8,2] [] [] t77247 = true := by
  decide +kernel
def t77246 : CertTree := (.conflictDup 2 4 9 11)
theorem t77246_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,0,6,0,8,2] [] [] t77246 = true := by
  decide +kernel
def t77245 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77245_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,0,6,0,8,2] [9] [] t77245 = true := by
  decide +kernel
def t77244 : CertTree := (.advance 9 11 t116379)
theorem t77244_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,6,0,9,8,2] [] [] t77244 = true := by
  dsimp only [t77244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116379_ok]
  decide +kernel
def t77243 : CertTree := (.advance 9 11 t116378)
theorem t77243_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,6,9,0,8,2] [] [] t77243 = true := by
  dsimp only [t77243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116378_ok]
  decide +kernel
def t77242 : CertTree := (.conflictDup 3 5 9 11)
theorem t77242_ok : checkTreeNode 12 85 10 [3,4,0,1,9,5,6,0,0,8,2] [] [] t77242 = true := by
  decide +kernel
def t77241 : CertTree := (.conflictDup 2 4 9 11)
theorem t77241_ok : checkTreeNode 12 85 10 [3,4,9,1,0,5,6,0,0,8,2] [] [] t77241 = true := by
  decide +kernel
def t77240 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77240_ok : checkTreeNode 12 85 10 [3,4,0,1,0,5,6,0,0,8,2] [9] [] t77240 = true := by
  decide +kernel
def t41830 : CertTree := (.branch false t77286 [(2,t77287),(4,t77288),(5,t77289),(7,t77290),(8,t77291)])
theorem t41830_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,5,0,0,6,2] [] [] t41830 = true := by
  dsimp only [t41830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77286_ok,t77287_ok,t77288_ok,t77289_ok,t77290_ok,t77291_ok]
  decide +kernel
def t41829 : CertTree := (.branch false t77281 [(2,t77282),(4,t77283),(5,t77284),(7,t77285)])
theorem t41829_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,5,0,6,8,2] [] [] t41829 = true := by
  dsimp only [t41829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77281_ok,t77282_ok,t77283_ok,t77284_ok,t77285_ok]
  decide +kernel
def t41828 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41828_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,5,8,6,0,2] [] [] t41828 = true := by
  decide +kernel
def t41827 : CertTree := (.branch false t77276 [(2,t77277),(4,t77278),(7,t77279),(9,t77280)])
theorem t41827_ok : checkTreeNode 12 85 9 [3,4,0,1,0,8,5,0,6,0,2] [] [] t41827 = true := by
  dsimp only [t41827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77276_ok,t77277_ok,t77278_ok,t77279_ok,t77280_ok]
  decide +kernel
def t41826 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41826_ok : checkTreeNode 12 85 9 [3,4,0,1,8,0,5,0,6,0,2] [] [] t41826 = true := by
  decide +kernel
def t41825 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41825_ok : checkTreeNode 12 85 9 [3,4,8,1,0,0,5,0,6,0,2] [] [] t41825 = true := by
  decide +kernel
def t41824 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41824_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,5,0,6,0,2] [8] [] t41824 = true := by
  decide +kernel
def t41823 : CertTree := (.branch false t77271 [(2,t77272),(4,t77273),(7,t77274),(8,t77275)])
theorem t41823_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,5,0,0,8,2] [] [] t41823 = true := by
  dsimp only [t41823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77271_ok,t77272_ok,t77273_ok,t77274_ok,t77275_ok]
  decide +kernel
def t41822 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41822_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,5,0,8,0,2] [] [] t41822 = true := by
  decide +kernel
def t41821 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41821_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,5,8,0,0,2] [] [] t41821 = true := by
  decide +kernel
def t41820 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t41820_ok : checkTreeNode 12 85 9 [3,4,0,1,8,6,5,0,0,0,2] [] [] t41820 = true := by
  decide +kernel
def t41819 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t41819_ok : checkTreeNode 12 85 9 [3,4,8,1,0,6,5,0,0,0,2] [] [] t41819 = true := by
  decide +kernel
def t41818 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t41818_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,5,0,0,0,2] [8] [] t41818 = true := by
  decide +kernel
def t41817 : CertTree := (.branch false t77265 [(2,t77266),(4,t77267),(6,t77268),(7,t77269),(8,t77270)])
theorem t41817_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,0,0,6,2] [] [] t41817 = true := by
  dsimp only [t41817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77265_ok,t77266_ok,t77267_ok,t77268_ok,t77269_ok,t77270_ok]
  decide +kernel
def t41816 : CertTree := (.branch false t77260 [(2,t77261),(4,t77262),(6,t77263),(7,t77264)])
theorem t41816_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,0,6,8,2] [] [] t41816 = true := by
  dsimp only [t41816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77260_ok,t77261_ok,t77262_ok,t77263_ok,t77264_ok]
  decide +kernel
def t41815 : CertTree := (.branch false t77255 [(2,t77256),(4,t77257),(6,t77258),(9,t77259)])
theorem t41815_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,8,6,0,2] [] [] t41815 = true := by
  dsimp only [t41815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77255_ok,t77256_ok,t77257_ok,t77258_ok,t77259_ok]
  decide +kernel
def t41814 : CertTree := (.branch false t77250 [(2,t77251),(4,t77252),(7,t77253),(9,t77254)])
theorem t41814_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,8,0,6,0,2] [] [] t41814 = true := by
  dsimp only [t41814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77250_ok,t77251_ok,t77252_ok,t77253_ok,t77254_ok]
  decide +kernel
def t41813 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t41813_ok : checkTreeNode 12 85 9 [3,4,0,1,8,5,0,0,6,0,2] [] [] t41813 = true := by
  decide +kernel
def t41812 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41812_ok : checkTreeNode 12 85 9 [3,4,8,1,0,5,0,0,6,0,2] [] [] t41812 = true := by
  decide +kernel
def t41811 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41811_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,0,6,0,2] [8] [] t41811 = true := by
  decide +kernel
def t41810 : CertTree := (.branch false t77245 [(2,t77246),(4,t77247),(6,t77248),(8,t77249)])
theorem t41810_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,6,0,8,2] [] [] t41810 = true := by
  dsimp only [t41810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77245_ok,t77246_ok,t77247_ok,t77248_ok,t77249_ok]
  decide +kernel
def t41809 : CertTree := (.dual 17 [(1,p 0x172d4916a41724e622414834618828c2),(1,p 0x172d4916a41320e61a314824418820c2)] [])
theorem t41809_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,6,8,0,2] [] [] t41809 = true := by
  decide +kernel
def t41808 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41808_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,8,6,0,0,2] [] [] t41808 = true := by
  decide +kernel
def t41807 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t41807_ok : checkTreeNode 12 85 9 [3,4,0,1,8,5,0,6,0,0,2] [] [] t41807 = true := by
  decide +kernel
def t41806 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t41806_ok : checkTreeNode 12 85 9 [3,4,8,1,0,5,0,6,0,0,2] [] [] t41806 = true := by
  decide +kernel
def t41805 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t41805_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,0,6,0,0,2] [8] [] t41805 = true := by
  decide +kernel
def t41804 : CertTree := (.branch false t77240 [(2,t77241),(4,t77242),(7,t77243),(8,t77244)])
theorem t41804_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,6,0,0,8,2] [] [] t41804 = true := by
  dsimp only [t41804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77240_ok,t77241_ok,t77242_ok,t77243_ok,t77244_ok]
  decide +kernel
def t41803 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41803_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,6,0,8,0,2] [] [] t41803 = true := by
  decide +kernel
def t41802 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41802_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,6,8,0,0,2] [] [] t41802 = true := by
  decide +kernel
def t41801 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t41801_ok : checkTreeNode 12 85 9 [3,4,0,1,8,5,6,0,0,0,2] [] [] t41801 = true := by
  decide +kernel
def t41800 : CertTree := (.dual 48 [(2,p 0x175d72d071283111ca40c51852882942),(1,p 0x5d75c941c420c3c62902946),(2,p 0x2ebae420e21061e3148),(3,p 0x175d121071a2948),(1,p 0x16a508420294a)] [])
theorem t41800_ok : checkTreeNode 12 85 9 [3,4,8,1,0,5,6,0,0,0,2] [] [] t41800 = true := by
  decide +kernel
def t41799 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t41799_ok : checkTreeNode 12 85 9 [3,4,0,1,0,5,6,0,0,0,2] [8] [] t41799 = true := by
  decide +kernel
def t20716 : CertTree := (.advance 9 11 t41830)
theorem t20716_ok : checkTreeNode 12 85 8 [3,4,0,1,0,0,5,0,0,6,2] [] [] t20716 = true := by
  dsimp only [t20716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41830_ok]
  decide +kernel
def t20715 : CertTree := (.branch false t41824 [(2,t41825),(4,t41826),(5,t41827),(7,t41828),(9,t41829)])
theorem t20715_ok : checkTreeNode 12 85 8 [3,4,0,1,0,0,5,0,6,0,2] [] [] t20715 = true := by
  dsimp only [t20715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41824_ok,t41825_ok,t41826_ok,t41827_ok,t41828_ok,t41829_ok]
  decide +kernel
def t20714 : CertTree := (.branch false t41818 [(2,t41819),(4,t41820),(7,t41821),(8,t41822),(9,t41823)])
theorem t20714_ok : checkTreeNode 12 85 8 [3,4,0,1,0,6,5,0,0,0,2] [] [] t20714 = true := by
  dsimp only [t20714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41818_ok,t41819_ok,t41820_ok,t41821_ok,t41822_ok,t41823_ok]
  decide +kernel
def t20713 : CertTree := (.advance 9 11 t41817)
theorem t20713_ok : checkTreeNode 12 85 8 [3,4,0,1,0,5,0,0,0,6,2] [] [] t20713 = true := by
  dsimp only [t20713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41817_ok]
  decide +kernel
def t20712 : CertTree := (.branch false t41811 [(2,t41812),(4,t41813),(6,t41814),(7,t41815),(9,t41816)])
theorem t20712_ok : checkTreeNode 12 85 8 [3,4,0,1,0,5,0,0,6,0,2] [] [] t20712 = true := by
  dsimp only [t20712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41811_ok,t41812_ok,t41813_ok,t41814_ok,t41815_ok,t41816_ok]
  decide +kernel
def t20711 : CertTree := (.branch false t41805 [(2,t41806),(4,t41807),(6,t41808),(8,t41809),(9,t41810)])
theorem t20711_ok : checkTreeNode 12 85 8 [3,4,0,1,0,5,0,6,0,0,2] [] [] t20711 = true := by
  dsimp only [t20711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41805_ok,t41806_ok,t41807_ok,t41808_ok,t41809_ok,t41810_ok]
  decide +kernel
def t20710 : CertTree := (.branch false t41799 [(2,t41800),(4,t41801),(7,t41802),(8,t41803),(9,t41804)])
theorem t20710_ok : checkTreeNode 12 85 8 [3,4,0,1,0,5,6,0,0,0,2] [] [] t20710 = true := by
  dsimp only [t20710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41799_ok,t41800_ok,t41801_ok,t41802_ok,t41803_ok,t41804_ok]
  decide +kernel
def t9682 : CertTree := (.advance 0 2 t20716)
theorem t9682_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,5,0,0,6,2] [] [] t9682 = true := by
  dsimp only [t9682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20716_ok]
  decide +kernel
def t9681 : CertTree := (.advance 0 2 t20715)
theorem t9681_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,5,0,6,0,2] [] [] t9681 = true := by
  dsimp only [t9681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20715_ok]
  decide +kernel
def t9680 : CertTree := (.dual 9999 [(833,p 0x2eb96940b49c9a241482c518828c2),(417,p 0x175c94a0896294824418820c2),(417,p 0xb528318c),(833,p 0x5294)] [])
theorem t9680_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,5,6,0,0,2] [] [] t9680 = true := by
  decide +kernel
def t9679 : CertTree := (.advance 0 2 t20714)
theorem t9679_ok : checkTreeNode 12 85 7 [3,4,0,1,0,6,5,0,0,0,2] [] [] t9679 = true := by
  dsimp only [t9679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20714_ok]
  decide +kernel
def t9678 : CertTree := (.conflictDup 0 2 3 5)
theorem t9678_ok : checkTreeNode 12 85 7 [3,4,0,1,6,0,5,0,0,0,2] [] [] t9678 = true := by
  decide +kernel
def t9677 : CertTree := (.conflictDup 0 2 2 4)
theorem t9677_ok : checkTreeNode 12 85 7 [3,4,6,1,0,0,5,0,0,0,2] [] [] t9677 = true := by
  decide +kernel
def t9676 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t9676_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,5,0,0,0,2] [6] [] t9676 = true := by
  decide +kernel
def t9675 : CertTree := (.advance 0 2 t20713)
theorem t9675_ok : checkTreeNode 12 85 7 [3,4,0,1,0,5,0,0,0,6,2] [] [] t9675 = true := by
  dsimp only [t9675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20713_ok]
  decide +kernel
def t9674 : CertTree := (.advance 0 2 t20712)
theorem t9674_ok : checkTreeNode 12 85 7 [3,4,0,1,0,5,0,0,6,0,2] [] [] t9674 = true := by
  dsimp only [t9674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20712_ok]
  decide +kernel
def t9673 : CertTree := (.advance 0 2 t20711)
theorem t9673_ok : checkTreeNode 12 85 7 [3,4,0,1,0,5,0,6,0,0,2] [] [] t9673 = true := by
  dsimp only [t9673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20711_ok]
  decide +kernel
def t9672 : CertTree := (.advance 0 2 t20710)
theorem t9672_ok : checkTreeNode 12 85 7 [3,4,0,1,0,5,6,0,0,0,2] [] [] t9672 = true := by
  dsimp only [t9672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20710_ok]
  decide +kernel
def t9671 : CertTree := (.conflictDup 0 2 3 5)
theorem t9671_ok : checkTreeNode 12 85 7 [3,4,0,1,6,5,0,0,0,0,2] [] [] t9671 = true := by
  decide +kernel
def t9670 : CertTree := (.conflictDup 0 2 2 4)
theorem t9670_ok : checkTreeNode 12 85 7 [3,4,6,1,0,5,0,0,0,0,2] [] [] t9670 = true := by
  decide +kernel
def t9669 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t9669_ok : checkTreeNode 12 85 7 [3,4,0,1,0,5,0,0,0,0,2] [6] [] t9669 = true := by
  decide +kernel
def t3869 : CertTree := (.branch false t9676 [(2,t9677),(4,t9678),(5,t9679),(7,t9680),(8,t9681),(9,t9682)])
theorem t3869_ok : checkTreeNode 12 85 6 [3,4,0,1,0,0,5,0,0,0,2] [] [] t3869 = true := by
  dsimp only [t3869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9676_ok,t9677_ok,t9678_ok,t9679_ok,t9680_ok,t9681_ok,t9682_ok]
  decide +kernel
def t3868 : CertTree := (.branch false t9669 [(2,t9670),(4,t9671),(6,t9672),(7,t9673),(8,t9674),(9,t9675)])
theorem t3868_ok : checkTreeNode 12 85 6 [3,4,0,1,0,5,0,0,0,0,2] [] [] t3868 = true := by
  dsimp only [t3868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9669_ok,t9670_ok,t9671_ok,t9672_ok,t9673_ok,t9674_ok,t9675_ok]
  decide +kernel
end Pure12L85
