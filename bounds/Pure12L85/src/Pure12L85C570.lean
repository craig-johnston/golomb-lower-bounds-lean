import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209012 : CertTree := (.conflictDup 2 4 7 9)
theorem t209012_ok : checkTreeNode 12 85 16 [1,3,15,10,8,6,5,12,13,7,2] [] [] t209012 = true := by
  decide +kernel
def t209011 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209011_ok : checkTreeNode 12 85 16 [1,3,0,10,8,6,5,12,13,7,2] [15] [] t209011 = true := by
  decide +kernel
def t209010 : CertTree := (.conflictDup 3 6 8 11)
theorem t209010_ok : checkTreeNode 12 85 16 [1,3,0,12,7,6,5,9,15,8,2] [] [] t209010 = true := by
  decide +kernel
def t209009 : CertTree := (.conflictDup 2 4 4 8)
theorem t209009_ok : checkTreeNode 12 85 16 [1,3,15,12,7,6,5,9,0,8,2] [] [] t209009 = true := by
  decide +kernel
def t209008 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209008_ok : checkTreeNode 12 85 16 [1,3,0,12,7,6,5,9,0,8,2] [15] [] t209008 = true := by
  decide +kernel
def t204364 : CertTree := (.conflictDup 4 7 8 10)
theorem t204364_ok : checkTreeNode 12 85 15 [1,3,0,12,10,6,5,8,14,7,2] [] [] t204364 = true := by
  decide +kernel
def t204363 : CertTree := (.conflictDup 1 4 4 8)
theorem t204363_ok : checkTreeNode 12 85 15 [1,3,14,12,10,6,5,8,0,7,2] [] [] t204363 = true := by
  decide +kernel
def t204362 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204362_ok : checkTreeNode 12 85 15 [1,3,0,12,10,6,5,8,0,7,2] [14] [] t204362 = true := by
  decide +kernel
def t204361 : CertTree := (.conflictDup 4 7 8 11)
theorem t204361_ok : checkTreeNode 12 85 15 [1,3,0,10,12,6,5,8,14,7,2] [] [] t204361 = true := by
  decide +kernel
def t204360 : CertTree := (.conflictDup 0 3 4 6)
theorem t204360_ok : checkTreeNode 12 85 15 [1,3,14,10,12,6,5,8,0,7,2] [] [] t204360 = true := by
  decide +kernel
def t204359 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204359_ok : checkTreeNode 12 85 15 [1,3,0,10,12,6,5,8,0,7,2] [14] [] t204359 = true := by
  decide +kernel
def t204358 : CertTree := (.branch false t209011 [(2,t209012)])
theorem t204358_ok : checkTreeNode 12 85 15 [1,3,0,10,8,6,5,12,13,7,2] [] [] t204358 = true := by
  dsimp only [t204358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209011_ok,t209012_ok]
  decide +kernel
def t204357 : CertTree := (.conflictDup 2 4 8 11)
theorem t204357_ok : checkTreeNode 12 85 15 [1,3,14,8,10,6,5,12,13,7,2] [] [] t204357 = true := by
  decide +kernel
def t204356 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204356_ok : checkTreeNode 12 85 15 [1,3,0,8,10,6,5,12,13,7,2] [14] [] t204356 = true := by
  decide +kernel
def t204355 : CertTree := (.conflictDup 3 5 8 10)
theorem t204355_ok : checkTreeNode 12 85 15 [1,3,0,13,9,6,5,7,14,8,2] [] [] t204355 = true := by
  decide +kernel
def t204354 : CertTree := (.conflictDup 0 3 5 8)
theorem t204354_ok : checkTreeNode 12 85 15 [1,3,14,13,9,6,5,7,0,8,2] [] [] t204354 = true := by
  decide +kernel
def t204353 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204353_ok : checkTreeNode 12 85 15 [1,3,0,13,9,6,5,7,0,8,2] [14] [] t204353 = true := by
  decide +kernel
def t204352 : CertTree := (.conflictDup 3 5 8 11)
theorem t204352_ok : checkTreeNode 12 85 15 [1,3,0,9,14,6,5,7,13,8,2] [] [] t204352 = true := by
  decide +kernel
def t204351 : CertTree := (.conflictDup 2 4 8 11)
theorem t204351_ok : checkTreeNode 12 85 15 [1,3,14,9,0,6,5,7,13,8,2] [] [] t204351 = true := by
  decide +kernel
def t204350 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204350_ok : checkTreeNode 12 85 15 [1,3,0,9,0,6,5,7,13,8,2] [14] [] t204350 = true := by
  decide +kernel
def t204349 : CertTree := (.conflictDup 4 7 8 11)
theorem t204349_ok : checkTreeNode 12 85 15 [1,3,0,9,13,6,5,7,14,8,2] [] [] t204349 = true := by
  decide +kernel
def t204348 : CertTree := (.conflictDup 0 3 5 8)
theorem t204348_ok : checkTreeNode 12 85 15 [1,3,14,9,13,6,5,7,0,8,2] [] [] t204348 = true := by
  decide +kernel
def t204347 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204347_ok : checkTreeNode 12 85 15 [1,3,0,9,13,6,5,7,0,8,2] [14] [] t204347 = true := by
  decide +kernel
def t204346 : CertTree := (.conflictDup 2 4 8 10)
theorem t204346_ok : checkTreeNode 12 85 15 [1,3,13,9,0,6,5,7,14,8,2] [] [] t204346 = true := by
  decide +kernel
def t204345 : CertTree := (.conflictDup 1 4 4 7)
theorem t204345_ok : checkTreeNode 12 85 15 [1,3,13,9,14,6,5,7,0,8,2] [] [] t204345 = true := by
  decide +kernel
def t204344 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204344_ok : checkTreeNode 12 85 15 [1,3,13,9,0,6,5,7,0,8,2] [14] [] t204344 = true := by
  decide +kernel
def t204343 : CertTree := (.branch false t209008 [(2,t209009),(8,t209010)])
theorem t204343_ok : checkTreeNode 12 85 15 [1,3,0,12,7,6,5,9,0,8,2] [] [] t204343 = true := by
  dsimp only [t204343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209008_ok,t209009_ok,t209010_ok]
  decide +kernel
def t204342 : CertTree := (.conflictDup 3 6 8 10)
theorem t204342_ok : checkTreeNode 12 85 15 [1,3,0,9,7,6,5,12,14,8,2] [] [] t204342 = true := by
  decide +kernel
def t204341 : CertTree := (.conflictDup 1 3 6 8)
theorem t204341_ok : checkTreeNode 12 85 15 [1,3,14,9,7,6,5,12,0,8,2] [] [] t204341 = true := by
  decide +kernel
def t204340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204340_ok : checkTreeNode 12 85 15 [1,3,0,9,7,6,5,12,0,8,2] [14] [] t204340 = true := by
  decide +kernel
def t204339 : CertTree := (.conflictDup 3 6 7 9)
theorem t204339_ok : checkTreeNode 12 85 15 [1,3,0,7,9,6,5,8,14,10,2] [] [] t204339 = true := by
  decide +kernel
def t204338 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t204338_ok : checkTreeNode 12 85 15 [1,3,14,7,9,6,5,8,0,10,2] [] [] t204338 = true := by
  decide +kernel
def t204337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204337_ok : checkTreeNode 12 85 15 [1,3,0,7,9,6,5,8,0,10,2] [14] [] t204337 = true := by
  decide +kernel
def t193089 : CertTree := (.conflictDup 3 6 7 10)
theorem t193089_ok : checkTreeNode 12 85 14 [1,3,0,12,10,6,5,13,8,7,2] [] [] t193089 = true := by
  decide +kernel
def t193088 : CertTree := (.conflictDup 0 3 8 11)
theorem t193088_ok : checkTreeNode 12 85 14 [1,3,13,12,10,6,5,0,8,7,2] [] [] t193088 = true := by
  decide +kernel
def t193087 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193087_ok : checkTreeNode 12 85 14 [1,3,0,12,10,6,5,0,8,7,2] [13] [] t193087 = true := by
  decide +kernel
def t193086 : CertTree := (.conflictDup 3 6 7 10)
theorem t193086_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,5,13,8,7,2] [] [] t193086 = true := by
  decide +kernel
def t193085 : CertTree := (.conflictDup 0 3 8 11)
theorem t193085_ok : checkTreeNode 12 85 14 [1,3,13,10,12,6,5,0,8,7,2] [] [] t193085 = true := by
  decide +kernel
def t193084 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193084_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,5,0,8,7,2] [13] [] t193084 = true := by
  decide +kernel
def t193083 : CertTree := (.branch false t204362 [(2,t204363),(8,t204364)])
theorem t193083_ok : checkTreeNode 12 85 14 [1,3,0,12,10,6,5,8,0,7,2] [] [] t193083 = true := by
  dsimp only [t193083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204362_ok,t204363_ok,t204364_ok]
  decide +kernel
def t193082 : CertTree := (.branch false t204359 [(2,t204360),(8,t204361)])
theorem t193082_ok : checkTreeNode 12 85 14 [1,3,0,10,12,6,5,8,0,7,2] [] [] t193082 = true := by
  dsimp only [t193082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204359_ok,t204360_ok,t204361_ok]
  decide +kernel
def t193081 : CertTree := (.conflictDup 3 5 8 10)
theorem t193081_ok : checkTreeNode 12 85 14 [1,3,0,12,8,6,5,10,13,7,2] [] [] t193081 = true := by
  decide +kernel
def t193080 : CertTree := (.conflictDup 0 4 4 8)
theorem t193080_ok : checkTreeNode 12 85 14 [1,3,13,12,8,6,5,10,0,7,2] [] [] t193080 = true := by
  decide +kernel
def t193079 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193079_ok : checkTreeNode 12 85 14 [1,3,0,12,8,6,5,10,0,7,2] [13] [] t193079 = true := by
  decide +kernel
def t193078 : CertTree := (.advance 4 6 t204358)
theorem t193078_ok : checkTreeNode 12 85 14 [1,3,0,10,8,6,5,12,13,7,2] [] [] t193078 = true := by
  dsimp only [t193078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204358_ok]
  decide +kernel
def t193077 : CertTree := (.conflictDup 0 3 6 8)
theorem t193077_ok : checkTreeNode 12 85 14 [1,3,13,10,8,6,5,12,0,7,2] [] [] t193077 = true := by
  decide +kernel
def t193076 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193076_ok : checkTreeNode 12 85 14 [1,3,0,10,8,6,5,12,0,7,2] [13] [] t193076 = true := by
  decide +kernel
def t193075 : CertTree := (.conflictDup 2 4 8 11)
theorem t193075_ok : checkTreeNode 12 85 14 [1,3,12,10,8,6,5,0,13,7,2] [] [] t193075 = true := by
  decide +kernel
def t193074 : CertTree := (.conflictDup 3 5 6 8)
theorem t193074_ok : checkTreeNode 12 85 14 [1,3,12,10,8,6,5,13,0,7,2] [] [] t193074 = true := by
  decide +kernel
def t193073 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t193073_ok : checkTreeNode 12 85 14 [1,3,12,10,8,6,5,0,0,7,2] [13] [] t193073 = true := by
  decide +kernel
def t193072 : CertTree := (.conflictDup 4 7 7 9)
theorem t193072_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,13,10,7,2] [] [] t193072 = true := by
  decide +kernel
def t193071 : CertTree := (.conflictDup 0 3 8 10)
theorem t193071_ok : checkTreeNode 12 85 14 [1,3,13,8,12,6,5,0,10,7,2] [] [] t193071 = true := by
  decide +kernel
def t193070 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193070_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,0,10,7,2] [13] [] t193070 = true := by
  decide +kernel
def t193069 : CertTree := (.conflictDup 1 4 7 9)
theorem t193069_ok : checkTreeNode 12 85 14 [1,3,12,8,0,6,5,13,10,7,2] [] [] t193069 = true := by
  decide +kernel
def t193068 : CertTree := (.conflictDup 4 6 8 11)
theorem t193068_ok : checkTreeNode 12 85 14 [1,3,12,8,13,6,5,0,10,7,2] [] [] t193068 = true := by
  decide +kernel
def t193067 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t193067_ok : checkTreeNode 12 85 14 [1,3,12,8,0,6,5,0,10,7,2] [13] [] t193067 = true := by
  decide +kernel
def t193066 : CertTree := (.conflictDup 3 5 8 10)
theorem t193066_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,10,13,7,2] [] [] t193066 = true := by
  decide +kernel
def t193065 : CertTree := (.conflictDup 2 4 5 8)
theorem t193065_ok : checkTreeNode 12 85 14 [1,3,13,8,12,6,5,10,0,7,2] [] [] t193065 = true := by
  decide +kernel
def t193064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193064_ok : checkTreeNode 12 85 14 [1,3,0,8,12,6,5,10,0,7,2] [13] [] t193064 = true := by
  decide +kernel
def t193063 : CertTree := (.branch false t204356 [(2,t204357)])
theorem t193063_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,5,12,13,7,2] [] [] t193063 = true := by
  dsimp only [t193063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204356_ok,t204357_ok]
  decide +kernel
def t193062 : CertTree := (.conflictDup 0 3 6 8)
theorem t193062_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,5,12,0,7,2] [] [] t193062 = true := by
  decide +kernel
def t193061 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193061_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,5,12,0,7,2] [13] [] t193061 = true := by
  decide +kernel
def t193060 : CertTree := (.conflictDup 4 6 6 8)
theorem t193060_ok : checkTreeNode 12 85 14 [1,3,0,9,12,6,5,13,7,8,2] [] [] t193060 = true := by
  decide +kernel
def t193059 : CertTree := (.conflictDup 0 3 8 11)
theorem t193059_ok : checkTreeNode 12 85 14 [1,3,13,9,12,6,5,0,7,8,2] [] [] t193059 = true := by
  decide +kernel
def t193058 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193058_ok : checkTreeNode 12 85 14 [1,3,0,9,12,6,5,0,7,8,2] [13] [] t193058 = true := by
  decide +kernel
def t193057 : CertTree := (.conflictDup 4 7 7 9)
theorem t193057_ok : checkTreeNode 12 85 14 [1,3,0,0,9,6,5,7,13,8,2] [] [] t193057 = true := by
  decide +kernel
def t193056 : CertTree := (.branch false t204353 [(2,t204354),(8,t204355)])
theorem t193056_ok : checkTreeNode 12 85 14 [1,3,0,13,9,6,5,7,0,8,2] [] [] t193056 = true := by
  dsimp only [t193056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204353_ok,t204354_ok,t204355_ok]
  decide +kernel
def t193055 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t193055_ok : checkTreeNode 12 85 14 [1,3,13,0,9,6,5,7,0,8,2] [] [] t193055 = true := by
  decide +kernel
def t193054 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t193054_ok : checkTreeNode 12 85 14 [1,3,0,0,9,6,5,7,0,8,2] [13] [] t193054 = true := by
  decide +kernel
def t193053 : CertTree := (.branch false t204350 [(2,t204351),(4,t204352)])
theorem t193053_ok : checkTreeNode 12 85 14 [1,3,0,9,0,6,5,7,13,8,2] [] [] t193053 = true := by
  dsimp only [t193053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204350_ok,t204351_ok,t204352_ok]
  decide +kernel
def t193052 : CertTree := (.branch false t204347 [(2,t204348),(8,t204349)])
theorem t193052_ok : checkTreeNode 12 85 14 [1,3,0,9,13,6,5,7,0,8,2] [] [] t193052 = true := by
  dsimp only [t193052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204347_ok,t204348_ok,t204349_ok]
  decide +kernel
def t193051 : CertTree := (.branch false t204344 [(4,t204345),(8,t204346)])
theorem t193051_ok : checkTreeNode 12 85 14 [1,3,13,9,0,6,5,7,0,8,2] [] [] t193051 = true := by
  dsimp only [t193051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204344_ok,t204345_ok,t204346_ok]
  decide +kernel
def t193050 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t193050_ok : checkTreeNode 12 85 14 [1,3,0,9,0,6,5,7,0,8,2] [13] [] t193050 = true := by
  decide +kernel
def t193049 : CertTree := (.advance 6 8 t204343)
theorem t193049_ok : checkTreeNode 12 85 14 [1,3,0,12,7,6,5,9,0,8,2] [] [] t193049 = true := by
  dsimp only [t193049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204343_ok]
  decide +kernel
def t193048 : CertTree := (.branch false t204340 [(2,t204341),(8,t204342)])
theorem t193048_ok : checkTreeNode 12 85 14 [1,3,0,9,7,6,5,12,0,8,2] [] [] t193048 = true := by
  dsimp only [t193048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204340_ok,t204341_ok,t204342_ok]
  decide +kernel
def t193047 : CertTree := (.conflictDup 4 7 8 11)
theorem t193047_ok : checkTreeNode 12 85 14 [1,3,0,7,12,6,5,9,13,8,2] [] [] t193047 = true := by
  decide +kernel
def t193046 : CertTree := (.conflictDup 2 4 5 8)
theorem t193046_ok : checkTreeNode 12 85 14 [1,3,13,7,12,6,5,9,0,8,2] [] [] t193046 = true := by
  decide +kernel
def t193045 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193045_ok : checkTreeNode 12 85 14 [1,3,0,7,12,6,5,9,0,8,2] [13] [] t193045 = true := by
  decide +kernel
def t193044 : CertTree := (.conflictDup 0 4 8 11)
theorem t193044_ok : checkTreeNode 12 85 14 [1,3,12,7,0,6,5,9,13,8,2] [] [] t193044 = true := by
  decide +kernel
def t193043 : CertTree := (.conflictDup 3 5 5 8)
theorem t193043_ok : checkTreeNode 12 85 14 [1,3,12,7,13,6,5,9,0,8,2] [] [] t193043 = true := by
  decide +kernel
def t193042 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t193042_ok : checkTreeNode 12 85 14 [1,3,12,7,0,6,5,9,0,8,2] [13] [] t193042 = true := by
  decide +kernel
def t193041 : CertTree := (.conflictDup 5 8 8 11)
theorem t193041_ok : checkTreeNode 12 85 14 [1,3,0,7,9,6,5,12,13,8,2] [] [] t193041 = true := by
  decide +kernel
def t193040 : CertTree := (.conflictDup 0 3 6 8)
theorem t193040_ok : checkTreeNode 12 85 14 [1,3,13,7,9,6,5,12,0,8,2] [] [] t193040 = true := by
  decide +kernel
def t193039 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193039_ok : checkTreeNode 12 85 14 [1,3,0,7,9,6,5,12,0,8,2] [13] [] t193039 = true := by
  decide +kernel
def t193038 : CertTree := (.branch false t204337 [(2,t204338),(8,t204339)])
theorem t193038_ok : checkTreeNode 12 85 14 [1,3,0,7,9,6,5,8,0,10,2] [] [] t193038 = true := by
  dsimp only [t193038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204337_ok,t204338_ok,t204339_ok]
  decide +kernel
def t169900 : CertTree := (.conflictDup 6 8 8 11)
theorem t169900_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,5,12,8,7,2] [] [] t169900 = true := by
  decide +kernel
def t169899 : CertTree := (.branch false t193087 [(2,t193088),(7,t193089)])
theorem t169899_ok : checkTreeNode 12 85 13 [1,3,0,12,10,6,5,0,8,7,2] [] [] t169899 = true := by
  dsimp only [t169899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193087_ok,t193088_ok,t193089_ok]
  decide +kernel
def t169898 : CertTree := (.conflictDup 1 3 8 10)
theorem t169898_ok : checkTreeNode 12 85 13 [1,3,12,0,10,6,5,0,8,7,2] [] [] t169898 = true := by
  decide +kernel
def t169897 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t169897_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,5,0,8,7,2] [12] [] t169897 = true := by
  decide +kernel
def t169896 : CertTree := (.conflictDup 6 8 8 11)
theorem t169896_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,12,8,7,2] [] [] t169896 = true := by
  decide +kernel
def t169895 : CertTree := (.branch false t193084 [(2,t193085),(7,t193086)])
theorem t169895_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,5,0,8,7,2] [] [] t169895 = true := by
  dsimp only [t169895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193084_ok,t193085_ok,t193086_ok]
  decide +kernel
def t169894 : CertTree := (.conflictDup 1 3 8 10)
theorem t169894_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,5,0,8,7,2] [] [] t169894 = true := by
  decide +kernel
def t169893 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169893_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,0,8,7,2] [12] [] t169893 = true := by
  decide +kernel
def t169892 : CertTree := (.conflictDup 4 7 8 11)
theorem t169892_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,5,8,12,7,2] [] [] t169892 = true := by
  decide +kernel
def t169891 : CertTree := (.advance 6 8 t193083)
theorem t169891_ok : checkTreeNode 12 85 13 [1,3,0,12,10,6,5,8,0,7,2] [] [] t169891 = true := by
  dsimp only [t169891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193083_ok]
  decide +kernel
def t169890 : CertTree := (.conflictDup 0 3 4 6)
theorem t169890_ok : checkTreeNode 12 85 13 [1,3,12,0,10,6,5,8,0,7,2] [] [] t169890 = true := by
  decide +kernel
def t169889 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169889_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,5,8,0,7,2] [12] [] t169889 = true := by
  decide +kernel
def t169888 : CertTree := (.conflictDup 5 8 8 10)
theorem t169888_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,8,12,7,2] [] [] t169888 = true := by
  decide +kernel
def t169887 : CertTree := (.advance 6 8 t193082)
theorem t169887_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,5,8,0,7,2] [] [] t169887 = true := by
  dsimp only [t169887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193082_ok]
  decide +kernel
def t169886 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t169886_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,5,8,0,7,2] [] [] t169886 = true := by
  decide +kernel
def t169885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169885_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,5,8,0,7,2] [12] [] t169885 = true := by
  decide +kernel
def t169884 : CertTree := (.conflictDup 5 8 8 11)
theorem t169884_ok : checkTreeNode 12 85 13 [1,3,0,0,8,6,5,10,12,7,2] [] [] t169884 = true := by
  decide +kernel
def t169883 : CertTree := (.branch false t193079 [(2,t193080),(8,t193081)])
theorem t169883_ok : checkTreeNode 12 85 13 [1,3,0,12,8,6,5,10,0,7,2] [] [] t169883 = true := by
  dsimp only [t169883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193079_ok,t193080_ok,t193081_ok]
  decide +kernel
def t169882 : CertTree := (.conflictDup 1 3 6 8)
theorem t169882_ok : checkTreeNode 12 85 13 [1,3,12,0,8,6,5,10,0,7,2] [] [] t169882 = true := by
  decide +kernel
def t169881 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169881_ok : checkTreeNode 12 85 13 [1,3,0,0,8,6,5,10,0,7,2] [12] [] t169881 = true := by
  decide +kernel
def t169880 : CertTree := (.conflictDup 4 7 8 10)
theorem t169880_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,5,0,12,7,2] [] [] t169880 = true := by
  decide +kernel
def t169879 : CertTree := (.branch false t193076 [(2,t193077),(8,t193078)])
theorem t169879_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,5,12,0,7,2] [] [] t169879 = true := by
  dsimp only [t169879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193076_ok,t193077_ok,t193078_ok]
  decide +kernel
def t169878 : CertTree := (.branch false t193073 [(7,t193074),(8,t193075)])
theorem t169878_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,5,0,0,7,2] [] [] t169878 = true := by
  dsimp only [t169878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193073_ok,t193074_ok,t193075_ok]
  decide +kernel
def t169877 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169877_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,5,0,0,7,2] [12] [] t169877 = true := by
  decide +kernel
def t169876 : CertTree := (.conflictDup 6 8 8 10)
theorem t169876_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,12,10,7,2] [] [] t169876 = true := by
  decide +kernel
def t169875 : CertTree := (.branch false t193070 [(2,t193071),(7,t193072)])
theorem t169875_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,5,0,10,7,2] [] [] t169875 = true := by
  dsimp only [t169875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193070_ok,t193071_ok,t193072_ok]
  decide +kernel
def t169874 : CertTree := (.branch false t193067 [(4,t193068),(7,t193069)])
theorem t169874_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,5,0,10,7,2] [] [] t169874 = true := by
  dsimp only [t169874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193067_ok,t193068_ok,t193069_ok]
  decide +kernel
def t169873 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169873_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,0,10,7,2] [12] [] t169873 = true := by
  decide +kernel
def t169872 : CertTree := (.conflictDup 5 8 8 11)
theorem t169872_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,10,12,7,2] [] [] t169872 = true := by
  decide +kernel
def t169871 : CertTree := (.branch false t193064 [(2,t193065),(8,t193066)])
theorem t169871_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,5,10,0,7,2] [] [] t169871 = true := by
  dsimp only [t169871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193064_ok,t193065_ok,t193066_ok]
  decide +kernel
def t169870 : CertTree := (.conflictDup 1 3 6 8)
theorem t169870_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,5,10,0,7,2] [] [] t169870 = true := by
  decide +kernel
def t169869 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169869_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,5,10,0,7,2] [12] [] t169869 = true := by
  decide +kernel
def t169868 : CertTree := (.conflictDup 4 7 8 11)
theorem t169868_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,0,12,7,2] [] [] t169868 = true := by
  decide +kernel
def t169867 : CertTree := (.branch false t193061 [(2,t193062),(8,t193063)])
theorem t169867_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,12,0,7,2] [] [] t169867 = true := by
  dsimp only [t169867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193061_ok,t193062_ok,t193063_ok]
  decide +kernel
def t169866 : CertTree := (.conflictDup 0 3 4 6)
theorem t169866_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,5,0,0,7,2] [] [] t169866 = true := by
  decide +kernel
def t169865 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169865_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,5,0,0,7,2] [12] [] t169865 = true := by
  decide +kernel
def t169864 : CertTree := (.conflictDup 6 8 8 11)
theorem t169864_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,5,12,7,8,2] [] [] t169864 = true := by
  decide +kernel
def t169863 : CertTree := (.branch false t193058 [(2,t193059),(7,t193060)])
theorem t169863_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,5,0,7,8,2] [] [] t169863 = true := by
  dsimp only [t169863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193058_ok,t193059_ok,t193060_ok]
  decide +kernel
def t169862 : CertTree := (.conflictDup 1 3 8 10)
theorem t169862_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,5,0,7,8,2] [] [] t169862 = true := by
  decide +kernel
def t169861 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169861_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,5,0,7,8,2] [12] [] t169861 = true := by
  decide +kernel
def t169860 : CertTree := (.branch false t193054 [(2,t193055),(3,t193056),(8,t193057)])
theorem t169860_ok : checkTreeNode 12 85 13 [1,3,0,0,9,6,5,7,0,8,2] [] [] t169860 = true := by
  dsimp only [t169860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193054_ok,t193055_ok,t193056_ok,t193057_ok]
  decide +kernel
def t169859 : CertTree := (.branch false t193050 [(2,t193051),(4,t193052),(8,t193053)])
theorem t169859_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,5,7,0,8,2] [] [] t169859 = true := by
  dsimp only [t169859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193050_ok,t193051_ok,t193052_ok,t193053_ok]
  decide +kernel
def t169858 : CertTree := (.conflictDup 6 8 8 10)
theorem t169858_ok : checkTreeNode 12 85 13 [1,3,0,0,7,6,5,12,9,8,2] [] [] t169858 = true := by
  decide +kernel
def t169857 : CertTree := (.conflictDup 3 5 8 11)
theorem t169857_ok : checkTreeNode 12 85 13 [1,3,0,12,7,6,5,0,9,8,2] [] [] t169857 = true := by
  decide +kernel
def t169856 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t169856_ok : checkTreeNode 12 85 13 [1,3,12,0,7,6,5,0,9,8,2] [] [] t169856 = true := by
  decide +kernel
def t169855 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t169855_ok : checkTreeNode 12 85 13 [1,3,0,0,7,6,5,0,9,8,2] [12] [] t169855 = true := by
  decide +kernel
def t169854 : CertTree := (.conflictDup 5 8 8 10)
theorem t169854_ok : checkTreeNode 12 85 13 [1,3,0,0,7,6,5,9,12,8,2] [] [] t169854 = true := by
  decide +kernel
def t169853 : CertTree := (.advance 4 6 t193049)
theorem t169853_ok : checkTreeNode 12 85 13 [1,3,0,12,7,6,5,9,0,8,2] [] [] t169853 = true := by
  dsimp only [t169853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193049_ok]
  decide +kernel
def t169852 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t169852_ok : checkTreeNode 12 85 13 [1,3,12,0,7,6,5,9,0,8,2] [] [] t169852 = true := by
  decide +kernel
def t169851 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169851_ok : checkTreeNode 12 85 13 [1,3,0,0,7,6,5,9,0,8,2] [12] [] t169851 = true := by
  decide +kernel
def t169850 : CertTree := (.conflictDup 3 6 8 11)
theorem t169850_ok : checkTreeNode 12 85 13 [1,3,0,9,7,6,5,0,12,8,2] [] [] t169850 = true := by
  decide +kernel
def t169849 : CertTree := (.advance 4 6 t193048)
theorem t169849_ok : checkTreeNode 12 85 13 [1,3,0,9,7,6,5,12,0,8,2] [] [] t169849 = true := by
  dsimp only [t169849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193048_ok]
  decide +kernel
def t169848 : CertTree := (.conflictDup 0 3 3 5)
theorem t169848_ok : checkTreeNode 12 85 13 [1,3,12,9,7,6,5,0,0,8,2] [] [] t169848 = true := by
  decide +kernel
def t169847 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169847_ok : checkTreeNode 12 85 13 [1,3,0,9,7,6,5,0,0,8,2] [12] [] t169847 = true := by
  decide +kernel
def t169846 : CertTree := (.conflictDup 6 8 8 10)
theorem t169846_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,5,12,9,8,2] [] [] t169846 = true := by
  decide +kernel
def t169845 : CertTree := (.conflictDup 3 5 8 11)
theorem t169845_ok : checkTreeNode 12 85 13 [1,3,0,7,12,6,5,0,9,8,2] [] [] t169845 = true := by
  decide +kernel
def t169844 : CertTree := (.conflictDup 2 4 8 11)
theorem t169844_ok : checkTreeNode 12 85 13 [1,3,12,7,0,6,5,0,9,8,2] [] [] t169844 = true := by
  decide +kernel
def t169843 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169843_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,5,0,9,8,2] [12] [] t169843 = true := by
  decide +kernel
def t169842 : CertTree := (.conflictDup 5 8 8 10)
theorem t169842_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,5,9,12,8,2] [] [] t169842 = true := by
  decide +kernel
def t169841 : CertTree := (.branch false t193045 [(2,t193046),(8,t193047)])
theorem t169841_ok : checkTreeNode 12 85 13 [1,3,0,7,12,6,5,9,0,8,2] [] [] t169841 = true := by
  dsimp only [t169841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193045_ok,t193046_ok,t193047_ok]
  decide +kernel
def t169840 : CertTree := (.branch false t193042 [(4,t193043),(8,t193044)])
theorem t169840_ok : checkTreeNode 12 85 13 [1,3,12,7,0,6,5,9,0,8,2] [] [] t169840 = true := by
  dsimp only [t169840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193042_ok,t193043_ok,t193044_ok]
  decide +kernel
def t169839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169839_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,5,9,0,8,2] [12] [] t169839 = true := by
  decide +kernel
def t169838 : CertTree := (.conflictDup 3 6 8 11)
theorem t169838_ok : checkTreeNode 12 85 13 [1,3,0,7,9,6,5,0,12,8,2] [] [] t169838 = true := by
  decide +kernel
def t169837 : CertTree := (.branch false t193039 [(2,t193040),(8,t193041)])
theorem t169837_ok : checkTreeNode 12 85 13 [1,3,0,7,9,6,5,12,0,8,2] [] [] t169837 = true := by
  dsimp only [t169837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193039_ok,t193040_ok,t193041_ok]
  decide +kernel
def t169836 : CertTree := (.conflictDup 1 3 4 6)
theorem t169836_ok : checkTreeNode 12 85 13 [1,3,12,7,9,6,5,0,0,8,2] [] [] t169836 = true := by
  decide +kernel
def t169835 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169835_ok : checkTreeNode 12 85 13 [1,3,0,7,9,6,5,0,0,8,2] [12] [] t169835 = true := by
  decide +kernel
def t169834 : CertTree := (.advance 6 8 t193038)
theorem t169834_ok : checkTreeNode 12 85 13 [1,3,0,7,9,6,5,8,0,10,2] [] [] t169834 = true := by
  dsimp only [t169834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193038_ok]
  decide +kernel
def t134672 : CertTree := (.branch false t169897 [(2,t169898),(3,t169899),(7,t169900)])
theorem t134672_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,5,0,8,7,2] [] [] t134672 = true := by
  dsimp only [t134672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169897_ok,t169898_ok,t169899_ok,t169900_ok]
  decide +kernel
def t134671 : CertTree := (.branch false t169893 [(2,t169894),(4,t169895),(7,t169896)])
theorem t134671_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,5,0,8,7,2] [] [] t134671 = true := by
  dsimp only [t134671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169893_ok,t169894_ok,t169895_ok,t169896_ok]
  decide +kernel
def t134670 : CertTree := (.branch false t169889 [(2,t169890),(3,t169891),(8,t169892)])
theorem t134670_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,5,8,0,7,2] [] [] t134670 = true := by
  dsimp only [t134670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169889_ok,t169890_ok,t169891_ok,t169892_ok]
  decide +kernel
def t134669 : CertTree := (.branch false t169885 [(2,t169886),(4,t169887),(8,t169888)])
theorem t134669_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,5,8,0,7,2] [] [] t134669 = true := by
  dsimp only [t134669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169885_ok,t169886_ok,t169887_ok,t169888_ok]
  decide +kernel
def t134668 : CertTree := (.branch false t169881 [(2,t169882),(3,t169883),(8,t169884)])
theorem t134668_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,5,10,0,7,2] [] [] t134668 = true := by
  dsimp only [t134668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169881_ok,t169882_ok,t169883_ok,t169884_ok]
  decide +kernel
def t134667 : CertTree := (.branch false t169877 [(2,t169878),(7,t169879),(8,t169880)])
theorem t134667_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,5,0,0,7,2] [] [] t134667 = true := by
  dsimp only [t134667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169877_ok,t169878_ok,t169879_ok,t169880_ok]
  decide +kernel
def t134666 : CertTree := (.branch false t169873 [(2,t169874),(4,t169875),(7,t169876)])
theorem t134666_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,5,0,10,7,2] [] [] t134666 = true := by
  dsimp only [t134666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169873_ok,t169874_ok,t169875_ok,t169876_ok]
  decide +kernel
def t134665 : CertTree := (.branch false t169869 [(2,t169870),(4,t169871),(8,t169872)])
theorem t134665_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,5,10,0,7,2] [] [] t134665 = true := by
  dsimp only [t134665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169869_ok,t169870_ok,t169871_ok,t169872_ok]
  decide +kernel
def t134664 : CertTree := (.branch false t169865 [(2,t169866),(7,t169867),(8,t169868)])
theorem t134664_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,5,0,0,7,2] [] [] t134664 = true := by
  dsimp only [t134664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169865_ok,t169866_ok,t169867_ok,t169868_ok]
  decide +kernel
def t134663 : CertTree := (.branch false t169861 [(2,t169862),(4,t169863),(7,t169864)])
theorem t134663_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,5,0,7,8,2] [] [] t134663 = true := by
  dsimp only [t134663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169861_ok,t169862_ok,t169863_ok,t169864_ok]
  decide +kernel
def t134662 : CertTree := (.advance 6 8 t169860)
theorem t134662_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,5,7,0,8,2] [] [] t134662 = true := by
  dsimp only [t134662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169860_ok]
  decide +kernel
def t134661 : CertTree := (.advance 6 8 t169859)
theorem t134661_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,5,7,0,8,2] [] [] t134661 = true := by
  dsimp only [t134661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169859_ok]
  decide +kernel
def t134660 : CertTree := (.branch false t169855 [(2,t169856),(3,t169857),(7,t169858)])
theorem t134660_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,5,0,9,8,2] [] [] t134660 = true := by
  dsimp only [t134660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169855_ok,t169856_ok,t169857_ok,t169858_ok]
  decide +kernel
def t134659 : CertTree := (.branch false t169851 [(2,t169852),(3,t169853),(8,t169854)])
theorem t134659_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,5,9,0,8,2] [] [] t134659 = true := by
  dsimp only [t134659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169851_ok,t169852_ok,t169853_ok,t169854_ok]
  decide +kernel
def t134658 : CertTree := (.branch false t169847 [(2,t169848),(7,t169849),(8,t169850)])
theorem t134658_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,5,0,0,8,2] [] [] t134658 = true := by
  dsimp only [t134658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169847_ok,t169848_ok,t169849_ok,t169850_ok]
  decide +kernel
def t134657 : CertTree := (.branch false t169843 [(2,t169844),(4,t169845),(7,t169846)])
theorem t134657_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,5,0,9,8,2] [] [] t134657 = true := by
  dsimp only [t134657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169843_ok,t169844_ok,t169845_ok,t169846_ok]
  decide +kernel
def t134656 : CertTree := (.branch false t169839 [(2,t169840),(4,t169841),(8,t169842)])
theorem t134656_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,5,9,0,8,2] [] [] t134656 = true := by
  dsimp only [t134656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169839_ok,t169840_ok,t169841_ok,t169842_ok]
  decide +kernel
def t134655 : CertTree := (.branch false t169835 [(2,t169836),(7,t169837),(8,t169838)])
theorem t134655_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,5,0,0,8,2] [] [] t134655 = true := by
  dsimp only [t134655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169835_ok,t169836_ok,t169837_ok,t169838_ok]
  decide +kernel
def t134654 : CertTree := (.advance 9 11 t169834)
theorem t134654_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,5,8,0,10,2] [] [] t134654 = true := by
  dsimp only [t134654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169834_ok]
  decide +kernel
def t96454 : CertTree := (.conflictDup 6 8 8 10)
theorem t96454_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,10,8,7,2] [] [] t96454 = true := by
  decide +kernel
def t96453 : CertTree := (.advance 5 7 t134672)
theorem t96453_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,5,0,8,7,2] [] [] t96453 = true := by
  dsimp only [t96453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134672_ok]
  decide +kernel
def t96452 : CertTree := (.advance 5 7 t134671)
theorem t96452_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,5,0,8,7,2] [] [] t96452 = true := by
  dsimp only [t96452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134671_ok]
  decide +kernel
def t96451 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t96451_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,5,0,8,7,2] [] [] t96451 = true := by
  decide +kernel
def t96450 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t96450_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,0,8,7,2] [10] [] t96450 = true := by
  decide +kernel
def t96449 : CertTree := (.conflictDup 5 8 8 11)
theorem t96449_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,8,10,7,2] [] [] t96449 = true := by
  decide +kernel
def t96448 : CertTree := (.advance 5 7 t134670)
theorem t96448_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,5,8,0,7,2] [] [] t96448 = true := by
  dsimp only [t96448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134670_ok]
  decide +kernel
def t96447 : CertTree := (.advance 5 7 t134669)
theorem t96447_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,5,8,0,7,2] [] [] t96447 = true := by
  dsimp only [t96447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134669_ok]
  decide +kernel
def t96446 : CertTree := (.conflictDup 1 3 6 8)
theorem t96446_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,5,8,0,7,2] [] [] t96446 = true := by
  decide +kernel
def t96445 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96445_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,5,8,0,7,2] [10] [] t96445 = true := by
  decide +kernel
def t96444 : CertTree := (.conflictDup 4 7 8 11)
theorem t96444_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,0,10,7,2] [] [] t96444 = true := by
  decide +kernel
def t96443 : CertTree := (.advance 5 7 t134668)
theorem t96443_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,10,0,7,2] [] [] t96443 = true := by
  dsimp only [t96443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134668_ok]
  decide +kernel
def t96442 : CertTree := (.advance 5 7 t134667)
theorem t96442_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,5,0,0,7,2] [] [] t96442 = true := by
  dsimp only [t96442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134667_ok]
  decide +kernel
def t96441 : CertTree := (.conflictDup 0 3 4 6)
theorem t96441_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,5,0,0,7,2] [] [] t96441 = true := by
  decide +kernel
def t96440 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96440_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,5,0,0,7,2] [10] [] t96440 = true := by
  decide +kernel
def t96439 : CertTree := (.advance 5 7 t134666)
theorem t96439_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,0,10,7,2] [] [] t96439 = true := by
  dsimp only [t96439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134666_ok]
  decide +kernel
def t96438 : CertTree := (.advance 5 7 t134665)
theorem t96438_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,10,0,7,2] [] [] t96438 = true := by
  dsimp only [t96438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134665_ok]
  decide +kernel
def t96437 : CertTree := (.advance 5 7 t134664)
theorem t96437_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,5,0,0,7,2] [] [] t96437 = true := by
  dsimp only [t96437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134664_ok]
  decide +kernel
def t96436 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t96436_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,5,0,0,7,2] [] [] t96436 = true := by
  decide +kernel
def t96435 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96435_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,5,0,0,7,2] [10] [] t96435 = true := by
  decide +kernel
def t96434 : CertTree := (.advance 5 7 t134663)
theorem t96434_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,5,0,7,8,2] [] [] t96434 = true := by
  dsimp only [t96434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134663_ok]
  decide +kernel
def t96433 : CertTree := (.conflictDup 4 7 8 11)
theorem t96433_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,5,0,7,10,2] [] [] t96433 = true := by
  decide +kernel
def t96432 : CertTree := (.conflictDup 3 5 7 9)
theorem t96432_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,5,10,7,0,2] [] [] t96432 = true := by
  decide +kernel
def t96431 : CertTree := (.conflictDup 2 4 4 7)
theorem t96431_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,5,0,7,0,2] [] [] t96431 = true := by
  decide +kernel
def t96430 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96430_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,5,0,7,0,2] [10] [] t96430 = true := by
  decide +kernel
def t96429 : CertTree := (.conflictDup 1 3 9 11)
theorem t96429_ok : checkTreeNode 12 85 11 [1,3,9,0,8,6,5,0,7,10,2] [] [] t96429 = true := by
  decide +kernel
def t96428 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t96428_ok : checkTreeNode 12 85 11 [1,3,9,0,8,6,5,10,7,0,2] [] [] t96428 = true := by
  decide +kernel
def t96427 : CertTree := (.conflictDup 2 4 4 7)
theorem t96427_ok : checkTreeNode 12 85 11 [1,3,9,10,8,6,5,0,7,0,2] [] [] t96427 = true := by
  decide +kernel
def t96426 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t96426_ok : checkTreeNode 12 85 11 [1,3,9,0,8,6,5,0,7,0,2] [10] [] t96426 = true := by
  decide +kernel
def t96425 : CertTree := (.conflictDup 3 5 8 10)
theorem t96425_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,5,0,7,10,2] [] [] t96425 = true := by
  decide +kernel
def t96424 : CertTree := (.conflictDup 3 5 7 9)
theorem t96424_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,5,10,7,0,2] [] [] t96424 = true := by
  decide +kernel
def t96423 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t96423_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,5,0,7,0,2] [] [] t96423 = true := by
  decide +kernel
def t96422 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96422_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,5,0,7,0,2] [10] [] t96422 = true := by
  decide +kernel
def t96421 : CertTree := (.advance 5 7 t134662)
theorem t96421_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,5,7,0,8,2] [] [] t96421 = true := by
  dsimp only [t96421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134662_ok]
  decide +kernel
def t96420 : CertTree := (.advance 5 7 t134661)
theorem t96420_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,5,7,0,8,2] [] [] t96420 = true := by
  dsimp only [t96420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134661_ok]
  decide +kernel
def t96419 : CertTree := (.advance 5 7 t134660)
theorem t96419_ok : checkTreeNode 12 85 11 [1,3,0,0,7,6,5,0,9,8,2] [] [] t96419 = true := by
  dsimp only [t96419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134660_ok]
  decide +kernel
def t96418 : CertTree := (.advance 5 7 t134659)
theorem t96418_ok : checkTreeNode 12 85 11 [1,3,0,0,7,6,5,9,0,8,2] [] [] t96418 = true := by
  dsimp only [t96418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134659_ok]
  decide +kernel
def t96417 : CertTree := (.advance 5 7 t134658)
theorem t96417_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,5,0,0,8,2] [] [] t96417 = true := by
  dsimp only [t96417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134658_ok]
  decide +kernel
def t96416 : CertTree := (.conflictDup 4 7 8 10)
theorem t96416_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,5,0,8,10,2] [] [] t96416 = true := by
  decide +kernel
def t96415 : CertTree := (.conflictDup 4 7 7 9)
theorem t96415_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,5,10,8,0,2] [] [] t96415 = true := by
  decide +kernel
def t96414 : CertTree := (.conflictDup 1 3 4 6)
theorem t96414_ok : checkTreeNode 12 85 11 [1,3,10,9,7,6,5,0,8,0,2] [] [] t96414 = true := by
  decide +kernel
def t96413 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96413_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,5,0,8,0,2] [10] [] t96413 = true := by
  decide +kernel
def t96412 : CertTree := (.conflictDup 3 6 8 11)
theorem t96412_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,5,0,9,10,2] [] [] t96412 = true := by
  decide +kernel
def t96411 : CertTree := (.conflictDup 3 5 6 8)
theorem t96411_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,5,10,9,0,2] [] [] t96411 = true := by
  decide +kernel
def t96410 : CertTree := (.conflictDup 2 4 4 7)
theorem t96410_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,5,0,9,0,2] [] [] t96410 = true := by
  decide +kernel
def t96409 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96409_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,5,0,9,0,2] [10] [] t96409 = true := by
  decide +kernel
def t96408 : CertTree := (.advance 5 7 t134657)
theorem t96408_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,0,9,8,2] [] [] t96408 = true := by
  dsimp only [t96408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134657_ok]
  decide +kernel
def t96407 : CertTree := (.advance 5 7 t134656)
theorem t96407_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,9,0,8,2] [] [] t96407 = true := by
  dsimp only [t96407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134656_ok]
  decide +kernel
def t96406 : CertTree := (.advance 5 7 t134655)
theorem t96406_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,0,0,8,2] [] [] t96406 = true := by
  dsimp only [t96406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134655_ok]
  decide +kernel
def t96405 : CertTree := (.conflictDup 5 8 8 11)
theorem t96405_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,9,8,10,2] [] [] t96405 = true := by
  decide +kernel
def t96404 : CertTree := (.conflictDup 3 5 7 9)
theorem t96404_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,5,9,8,0,2] [] [] t96404 = true := by
  decide +kernel
def t96403 : CertTree := (.conflictDup 2 4 7 9)
theorem t96403_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,5,9,8,0,2] [] [] t96403 = true := by
  decide +kernel
def t96402 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96402_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,9,8,0,2] [10] [] t96402 = true := by
  decide +kernel
def t96401 : CertTree := (.conflictDup 4 7 8 11)
theorem t96401_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,0,8,10,2] [] [] t96401 = true := by
  decide +kernel
def t96400 : CertTree := (.conflictDup 4 6 6 8)
theorem t96400_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,10,8,0,2] [] [] t96400 = true := by
  decide +kernel
def t96399 : CertTree := (.conflictDup 1 4 4 7)
theorem t96399_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,5,0,8,0,2] [] [] t96399 = true := by
  decide +kernel
def t96398 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96398_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,0,8,0,2] [10] [] t96398 = true := by
  decide +kernel
def t96397 : CertTree := (.conflictDup 5 8 8 10)
theorem t96397_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,8,9,10,2] [] [] t96397 = true := by
  decide +kernel
def t96396 : CertTree := (.conflictDup 3 5 7 9)
theorem t96396_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,5,8,9,0,2] [] [] t96396 = true := by
  decide +kernel
def t96395 : CertTree := (.conflictDup 2 4 7 9)
theorem t96395_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,5,8,9,0,2] [] [] t96395 = true := by
  decide +kernel
def t96394 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96394_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,5,8,9,0,2] [10] [] t96394 = true := by
  decide +kernel
def t96393 : CertTree := (.advance 5 7 t134654)
theorem t96393_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,8,0,10,2] [] [] t96393 = true := by
  dsimp only [t96393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134654_ok]
  decide +kernel
def t96392 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t96392_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,8,10,0,2] [] [] t96392 = true := by
  decide +kernel
def t96391 : CertTree := (.conflictDup 1 3 6 8)
theorem t96391_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,5,8,0,0,2] [] [] t96391 = true := by
  decide +kernel
def t96390 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96390_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,5,8,0,0,2] [10] [] t96390 = true := by
  decide +kernel
def t96389 : CertTree := (.conflictDup 3 6 8 11)
theorem t96389_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,5,0,9,10,2] [] [] t96389 = true := by
  decide +kernel
def t96388 : CertTree := (.conflictDup 4 7 7 9)
theorem t96388_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,5,10,9,0,2] [] [] t96388 = true := by
  decide +kernel
def t96387 : CertTree := (.conflictDup 0 3 4 6)
theorem t96387_ok : checkTreeNode 12 85 11 [1,3,10,7,8,6,5,0,9,0,2] [] [] t96387 = true := by
  decide +kernel
def t96386 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96386_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,5,0,9,0,2] [10] [] t96386 = true := by
  decide +kernel
def t58998 : CertTree := (.branch false t96450 [(2,t96451),(3,t96452),(4,t96453),(7,t96454)])
theorem t58998_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,0,8,7,2] [] [] t58998 = true := by
  dsimp only [t58998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96450_ok,t96451_ok,t96452_ok,t96453_ok,t96454_ok]
  decide +kernel
def t58997 : CertTree := (.branch false t96445 [(2,t96446),(3,t96447),(4,t96448),(8,t96449)])
theorem t58997_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,8,0,7,2] [] [] t58997 = true := by
  dsimp only [t58997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96445_ok,t96446_ok,t96447_ok,t96448_ok,t96449_ok]
  decide +kernel
def t58996 : CertTree := (.branch false t96440 [(2,t96441),(3,t96442),(7,t96443),(8,t96444)])
theorem t58996_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,0,0,7,2] [] [] t58996 = true := by
  dsimp only [t58996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96440_ok,t96441_ok,t96442_ok,t96443_ok,t96444_ok]
  decide +kernel
def t58995 : CertTree := (.branch false t96435 [(2,t96436),(4,t96437),(7,t96438),(8,t96439)])
theorem t58995_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,0,0,7,2] [] [] t58995 = true := by
  dsimp only [t58995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96435_ok,t96436_ok,t96437_ok,t96438_ok,t96439_ok]
  decide +kernel
def t58994 : CertTree := (.dual 10002 [(909,p 0x44d2c518820c2),(455,p 0x44d24418820c2)] [])
theorem t58994_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,9,7,8,2] [] [] t58994 = true := by
  decide +kernel
def t58993 : CertTree := (.conflictDup 4 6 8 10)
theorem t58993_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,5,0,7,8,2] [] [] t58993 = true := by
  decide +kernel
def t58992 : CertTree := (.advance 9 11 t96434)
theorem t58992_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,5,0,7,8,2] [] [] t58992 = true := by
  dsimp only [t58992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96434_ok]
  decide +kernel
def t58991 : CertTree := (.dual 10000 [(3333,p 0x84206922106),(3334,p 0x2108162108)] [])
theorem t58991_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,5,0,7,8,2] [] [] t58991 = true := by
  decide +kernel
def t58990 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t58990_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,0,7,8,2] [9] [] t58990 = true := by
  decide +kernel
def t58989 : CertTree := (.conflictDup 5 7 9 11)
theorem t58989_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,0,7,9,2] [] [] t58989 = true := by
  decide +kernel
def t58988 : CertTree := (.conflictDup 4 6 6 8)
theorem t58988_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,9,7,0,2] [] [] t58988 = true := by
  decide +kernel
def t58987 : CertTree := (.branch false t96430 [(2,t96431),(7,t96432),(9,t96433)])
theorem t58987_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,5,0,7,0,2] [] [] t58987 = true := by
  dsimp only [t58987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96430_ok,t96431_ok,t96432_ok,t96433_ok]
  decide +kernel
def t58986 : CertTree := (.branch false t96426 [(3,t96427),(7,t96428),(9,t96429)])
theorem t58986_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,5,0,7,0,2] [] [] t58986 = true := by
  dsimp only [t58986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96426_ok,t96427_ok,t96428_ok,t96429_ok]
  decide +kernel
def t58985 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58985_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,0,7,0,2] [9] [] t58985 = true := by
  decide +kernel
def t58984 : CertTree := (.conflictDup 5 7 9 11)
theorem t58984_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,0,7,9,2] [] [] t58984 = true := by
  decide +kernel
def t58983 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58983_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,9,7,0,2] [] [] t58983 = true := by
  decide +kernel
def t58982 : CertTree := (.branch false t96422 [(2,t96423),(7,t96424),(9,t96425)])
theorem t58982_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,5,0,7,0,2] [] [] t58982 = true := by
  dsimp only [t58982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96422_ok,t96423_ok,t96424_ok,t96425_ok]
  decide +kernel
def t58981 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t58981_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,5,0,7,0,2] [] [] t58981 = true := by
  decide +kernel
def t58980 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58980_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,0,7,0,2] [9] [] t58980 = true := by
  decide +kernel
def t58979 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t58979_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,7,9,8,2] [] [] t58979 = true := by
  decide +kernel
def t58978 : CertTree := (.advance 9 11 t96421)
theorem t58978_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,5,7,0,8,2] [] [] t58978 = true := by
  dsimp only [t58978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96421_ok]
  decide +kernel
def t58977 : CertTree := (.advance 9 11 t96420)
theorem t58977_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,5,7,0,8,2] [] [] t58977 = true := by
  dsimp only [t58977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96420_ok]
  decide +kernel
def t58976 : CertTree := (.conflictDup 1 3 6 8)
theorem t58976_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,5,7,0,8,2] [] [] t58976 = true := by
  decide +kernel
def t58975 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t58975_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,5,7,0,8,2] [9] [] t58975 = true := by
  decide +kernel
def t58974 : CertTree := (.conflictDup 5 7 9 11)
theorem t58974_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,7,0,9,2] [] [] t58974 = true := by
  decide +kernel
def t58973 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t58973_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,7,9,0,2] [] [] t58973 = true := by
  decide +kernel
def t58972 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t58972_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,5,7,0,0,2] [] [] t58972 = true := by
  decide +kernel
def t58971 : CertTree := (.conflictDup 1 3 6 8)
theorem t58971_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,5,7,0,0,2] [] [] t58971 = true := by
  decide +kernel
def t58970 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58970_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,5,7,0,0,2] [9] [] t58970 = true := by
  decide +kernel
def t58969 : CertTree := (.conflictDup 5 7 9 11)
theorem t58969_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,7,0,9,2] [] [] t58969 = true := by
  decide +kernel
def t58968 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t58968_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,7,9,0,2] [] [] t58968 = true := by
  decide +kernel
def t58967 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t58967_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,5,7,0,0,2] [] [] t58967 = true := by
  decide +kernel
def t58966 : CertTree := (.conflictDup 1 3 6 8)
theorem t58966_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,5,7,0,0,2] [] [] t58966 = true := by
  decide +kernel
def t58965 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58965_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,5,7,0,0,2] [9] [] t58965 = true := by
  decide +kernel
def t58964 : CertTree := (.advance 9 11 t96419)
theorem t58964_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,0,9,8,2] [] [] t58964 = true := by
  dsimp only [t58964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96419_ok]
  decide +kernel
def t58963 : CertTree := (.advance 9 11 t96418)
theorem t58963_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,9,0,8,2] [] [] t58963 = true := by
  dsimp only [t58963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96418_ok]
  decide +kernel
def t58962 : CertTree := (.advance 9 11 t96417)
theorem t58962_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,5,0,0,8,2] [] [] t58962 = true := by
  dsimp only [t58962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96417_ok]
  decide +kernel
def t58961 : CertTree := (.conflictDup 0 3 4 6)
theorem t58961_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,5,0,0,8,2] [] [] t58961 = true := by
  decide +kernel
def t58960 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t58960_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,0,0,8,2] [9] [] t58960 = true := by
  decide +kernel
def t58959 : CertTree := (.conflictDup 5 7 9 11)
theorem t58959_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,0,8,9,2] [] [] t58959 = true := by
  decide +kernel
def t58958 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58958_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,9,8,0,2] [] [] t58958 = true := by
  decide +kernel
def t58957 : CertTree := (.branch false t96413 [(2,t96414),(7,t96415),(9,t96416)])
theorem t58957_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,5,0,8,0,2] [] [] t58957 = true := by
  dsimp only [t58957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96413_ok,t96414_ok,t96415_ok,t96416_ok]
  decide +kernel
def t58956 : CertTree := (.conflictDup 0 3 4 6)
theorem t58956_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,5,0,8,0,2] [] [] t58956 = true := by
  decide +kernel
def t58955 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58955_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,5,0,8,0,2] [9] [] t58955 = true := by
  decide +kernel
def t58954 : CertTree := (.conflictDup 5 7 9 11)
theorem t58954_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,5,0,0,9,2] [] [] t58954 = true := by
  decide +kernel
def t58953 : CertTree := (.branch false t96409 [(2,t96410),(7,t96411),(9,t96412)])
theorem t58953_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,5,0,9,0,2] [] [] t58953 = true := by
  dsimp only [t58953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96409_ok,t96410_ok,t96411_ok,t96412_ok]
  decide +kernel
def t58952 : CertTree := (.dual 13 [(1,p 0x5d72d2816938b4984a4a3c618830c2)] [])
theorem t58952_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,5,9,0,0,2] [] [] t58952 = true := by
  decide +kernel
def t58951 : CertTree := (.conflictDup 0 3 4 6)
theorem t58951_ok : checkTreeNode 12 85 10 [1,3,9,8,7,6,5,0,0,0,2] [] [] t58951 = true := by
  decide +kernel
def t58950 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58950_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,5,0,0,0,2] [9] [] t58950 = true := by
  decide +kernel
def t58949 : CertTree := (.advance 9 11 t96408)
theorem t58949_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,0,9,8,2] [] [] t58949 = true := by
  dsimp only [t58949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96408_ok]
  decide +kernel
def t58948 : CertTree := (.advance 9 11 t96407)
theorem t58948_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,9,0,8,2] [] [] t58948 = true := by
  dsimp only [t58948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96407_ok]
  decide +kernel
def t58947 : CertTree := (.advance 9 11 t96406)
theorem t58947_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,5,0,0,8,2] [] [] t58947 = true := by
  dsimp only [t58947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96406_ok]
  decide +kernel
def t58946 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t58946_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,5,0,0,8,2] [] [] t58946 = true := by
  decide +kernel
def t58945 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t58945_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,0,0,8,2] [9] [] t58945 = true := by
  decide +kernel
def t58944 : CertTree := (.conflictDup 5 7 9 11)
theorem t58944_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,0,8,9,2] [] [] t58944 = true := by
  decide +kernel
def t58943 : CertTree := (.branch false t96402 [(2,t96403),(4,t96404),(9,t96405)])
theorem t58943_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,9,8,0,2] [] [] t58943 = true := by
  dsimp only [t58943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96402_ok,t96403_ok,t96404_ok,t96405_ok]
  decide +kernel
def t58942 : CertTree := (.branch false t96398 [(2,t96399),(7,t96400),(9,t96401)])
theorem t58942_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,5,0,8,0,2] [] [] t58942 = true := by
  dsimp only [t58942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96398_ok,t96399_ok,t96400_ok,t96401_ok]
  decide +kernel
def t58941 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t58941_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,5,0,8,0,2] [] [] t58941 = true := by
  decide +kernel
def t58940 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58940_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,0,8,0,2] [9] [] t58940 = true := by
  decide +kernel
def t58939 : CertTree := (.conflictDup 5 7 9 11)
theorem t58939_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,8,0,9,2] [] [] t58939 = true := by
  decide +kernel
def t58938 : CertTree := (.branch false t96394 [(2,t96395),(4,t96396),(9,t96397)])
theorem t58938_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,8,9,0,2] [] [] t58938 = true := by
  dsimp only [t58938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96394_ok,t96395_ok,t96396_ok,t96397_ok]
  decide +kernel
def t58937 : CertTree := (.branch false t96390 [(2,t96391),(8,t96392),(9,t96393)])
theorem t58937_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,5,8,0,0,2] [] [] t58937 = true := by
  dsimp only [t58937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96390_ok,t96391_ok,t96392_ok,t96393_ok]
  decide +kernel
def t58936 : CertTree := (.conflictDup 0 3 6 8)
theorem t58936_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,5,8,0,0,2] [] [] t58936 = true := by
  decide +kernel
def t58935 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58935_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,5,8,0,0,2] [9] [] t58935 = true := by
  decide +kernel
def t58934 : CertTree := (.conflictDup 5 7 9 11)
theorem t58934_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,5,0,0,9,2] [] [] t58934 = true := by
  decide +kernel
def t58933 : CertTree := (.branch false t96386 [(2,t96387),(7,t96388),(9,t96389)])
theorem t58933_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,5,0,9,0,2] [] [] t58933 = true := by
  dsimp only [t58933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96386_ok,t96387_ok,t96388_ok,t96389_ok]
  decide +kernel
def t58932 : CertTree := (.conflictDup 4 6 6 8)
theorem t58932_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,5,9,0,0,2] [] [] t58932 = true := by
  decide +kernel
def t58931 : CertTree := (.conflictDup 1 4 4 7)
theorem t58931_ok : checkTreeNode 12 85 10 [1,3,9,7,8,6,5,0,0,0,2] [] [] t58931 = true := by
  decide +kernel
def t58930 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58930_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,5,0,0,0,2] [9] [] t58930 = true := by
  decide +kernel
def t31279 : CertTree := (.advance 9 11 t58998)
theorem t31279_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,8,7,2] [] [] t31279 = true := by
  dsimp only [t31279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58998_ok]
  decide +kernel
def t31278 : CertTree := (.advance 9 11 t58997)
theorem t31278_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,8,0,7,2] [] [] t31278 = true := by
  dsimp only [t31278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58997_ok]
  decide +kernel
def t31277 : CertTree := (.advance 9 11 t58996)
theorem t31277_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,5,0,0,7,2] [] [] t31277 = true := by
  dsimp only [t31277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58996_ok]
  decide +kernel
def t31276 : CertTree := (.advance 9 11 t58995)
theorem t31276_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,5,0,0,7,2] [] [] t31276 = true := by
  dsimp only [t31276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58995_ok]
  decide +kernel
def t31275 : CertTree := (.conflictDup 1 3 5 7)
theorem t31275_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,5,0,0,7,2] [] [] t31275 = true := by
  decide +kernel
def t31274 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t31274_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,0,7,2] [8] [] t31274 = true := by
  decide +kernel
def t31273 : CertTree := (.branch false t58990 [(2,t58991),(3,t58992),(4,t58993),(7,t58994)])
theorem t31273_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,7,8,2] [] [] t31273 = true := by
  dsimp only [t31273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58990_ok,t58991_ok,t58992_ok,t58993_ok,t58994_ok]
  decide +kernel
def t31272 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31272_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,8,7,0,2] [] [] t31272 = true := by
  decide +kernel
def t31271 : CertTree := (.branch false t58985 [(2,t58986),(3,t58987),(7,t58988),(9,t58989)])
theorem t31271_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,5,0,7,0,2] [] [] t31271 = true := by
  dsimp only [t31271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58985_ok,t58986_ok,t58987_ok,t58988_ok,t58989_ok]
  decide +kernel
def t31270 : CertTree := (.branch false t58980 [(2,t58981),(4,t58982),(7,t58983),(9,t58984)])
theorem t31270_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,5,0,7,0,2] [] [] t31270 = true := by
  dsimp only [t31270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58980_ok,t58981_ok,t58982_ok,t58983_ok,t58984_ok]
  decide +kernel
def t31269 : CertTree := (.conflictDup 1 3 5 7)
theorem t31269_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,5,0,7,0,2] [] [] t31269 = true := by
  decide +kernel
def t31268 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31268_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,0,7,0,2] [8] [] t31268 = true := by
  decide +kernel
def t31267 : CertTree := (.branch false t58975 [(2,t58976),(3,t58977),(4,t58978),(8,t58979)])
theorem t31267_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,7,0,8,2] [] [] t31267 = true := by
  dsimp only [t31267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58975_ok,t58976_ok,t58977_ok,t58978_ok,t58979_ok]
  decide +kernel
def t31266 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31266_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,7,8,0,2] [] [] t31266 = true := by
  decide +kernel
def t31265 : CertTree := (.branch false t58970 [(2,t58971),(3,t58972),(8,t58973),(9,t58974)])
theorem t31265_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,5,7,0,0,2] [] [] t31265 = true := by
  dsimp only [t31265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58970_ok,t58971_ok,t58972_ok,t58973_ok,t58974_ok]
  decide +kernel
def t31264 : CertTree := (.branch false t58965 [(2,t58966),(4,t58967),(8,t58968),(9,t58969)])
theorem t31264_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,5,7,0,0,2] [] [] t31264 = true := by
  dsimp only [t31264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58965_ok,t58966_ok,t58967_ok,t58968_ok,t58969_ok]
  decide +kernel
def t31263 : CertTree := (.conflictDup 0 3 6 8)
theorem t31263_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,5,7,0,0,2] [] [] t31263 = true := by
  decide +kernel
def t31262 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31262_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,5,7,0,0,2] [8] [] t31262 = true := by
  decide +kernel
def t31261 : CertTree := (.branch false t58960 [(2,t58961),(3,t58962),(7,t58963),(8,t58964)])
theorem t31261_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,5,0,0,8,2] [] [] t31261 = true := by
  dsimp only [t31261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58960_ok,t58961_ok,t58962_ok,t58963_ok,t58964_ok]
  decide +kernel
def t31260 : CertTree := (.branch false t58955 [(2,t58956),(3,t58957),(7,t58958),(9,t58959)])
theorem t31260_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,5,0,8,0,2] [] [] t31260 = true := by
  dsimp only [t31260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58955_ok,t58956_ok,t58957_ok,t58958_ok,t58959_ok]
  decide +kernel
def t31259 : CertTree := (.conflictDup 4 6 6 8)
theorem t31259_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,5,8,0,0,2] [] [] t31259 = true := by
  decide +kernel
def t31258 : CertTree := (.branch false t58950 [(2,t58951),(7,t58952),(8,t58953),(9,t58954)])
theorem t31258_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,5,0,0,0,2] [] [] t31258 = true := by
  dsimp only [t31258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58950_ok,t58951_ok,t58952_ok,t58953_ok,t58954_ok]
  decide +kernel
def t31257 : CertTree := (.conflictDup 1 3 5 7)
theorem t31257_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,5,0,0,0,2] [] [] t31257 = true := by
  decide +kernel
def t31256 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t31256_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,5,0,0,0,2] [8] [] t31256 = true := by
  decide +kernel
def t31255 : CertTree := (.branch false t58945 [(2,t58946),(4,t58947),(7,t58948),(8,t58949)])
theorem t31255_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,5,0,0,8,2] [] [] t31255 = true := by
  dsimp only [t31255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58945_ok,t58946_ok,t58947_ok,t58948_ok,t58949_ok]
  decide +kernel
def t31254 : CertTree := (.branch false t58940 [(2,t58941),(4,t58942),(7,t58943),(9,t58944)])
theorem t31254_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,5,0,8,0,2] [] [] t31254 = true := by
  dsimp only [t31254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58940_ok,t58941_ok,t58942_ok,t58943_ok,t58944_ok]
  decide +kernel
def t31253 : CertTree := (.branch false t58935 [(2,t58936),(4,t58937),(8,t58938),(9,t58939)])
theorem t31253_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,5,8,0,0,2] [] [] t31253 = true := by
  dsimp only [t31253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58935_ok,t58936_ok,t58937_ok,t58938_ok,t58939_ok]
  decide +kernel
def t31252 : CertTree := (.branch false t58930 [(2,t58931),(7,t58932),(8,t58933),(9,t58934)])
theorem t31252_ok : checkTreeNode 12 85 9 [1,3,0,7,8,6,5,0,0,0,2] [] [] t31252 = true := by
  dsimp only [t31252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58930_ok,t58931_ok,t58932_ok,t58933_ok,t58934_ok]
  decide +kernel
def t31251 : CertTree := (.conflictDup 1 3 5 7)
theorem t31251_ok : checkTreeNode 12 85 9 [1,3,8,7,0,6,5,0,0,0,2] [] [] t31251 = true := by
  decide +kernel
def t31250 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t31250_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,5,0,0,0,2] [8] [] t31250 = true := by
  decide +kernel
def t15602 : CertTree := (.branch false t31274 [(2,t31275),(3,t31276),(4,t31277),(7,t31278),(8,t31279)])
theorem t15602_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,0,7,2] [] [] t15602 = true := by
  dsimp only [t15602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31274_ok,t31275_ok,t31276_ok,t31277_ok,t31278_ok,t31279_ok]
  decide +kernel
def t15601 : CertTree := (.branch false t31268 [(2,t31269),(3,t31270),(4,t31271),(7,t31272),(9,t31273)])
theorem t15601_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,7,0,2] [] [] t15601 = true := by
  dsimp only [t15601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31268_ok,t31269_ok,t31270_ok,t31271_ok,t31272_ok,t31273_ok]
  decide +kernel
def t15600 : CertTree := (.branch false t31262 [(2,t31263),(3,t31264),(4,t31265),(8,t31266),(9,t31267)])
theorem t15600_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,7,0,0,2] [] [] t15600 = true := by
  dsimp only [t15600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31262_ok,t31263_ok,t31264_ok,t31265_ok,t31266_ok,t31267_ok]
  decide +kernel
def t15599 : CertTree := (.branch false t31256 [(2,t31257),(3,t31258),(7,t31259),(8,t31260),(9,t31261)])
theorem t15599_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,5,0,0,0,2] [] [] t15599 = true := by
  dsimp only [t15599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31256_ok,t31257_ok,t31258_ok,t31259_ok,t31260_ok,t31261_ok]
  decide +kernel
def t15598 : CertTree := (.branch false t31250 [(2,t31251),(4,t31252),(7,t31253),(8,t31254),(9,t31255)])
theorem t15598_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,5,0,0,0,2] [] [] t15598 = true := by
  dsimp only [t15598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31250_ok,t31251_ok,t31252_ok,t31253_ok,t31254_ok,t31255_ok]
  decide +kernel
def t15597 : CertTree := (.conflictDup 0 3 5 7)
theorem t15597_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,5,0,0,0,2] [] [] t15597 = true := by
  decide +kernel
def t15596 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t15596_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,5,0,0,0,2] [7] [] t15596 = true := by
  decide +kernel
def t7229 : CertTree := (.branch false t15596 [(2,t15597),(3,t15598),(4,t15599),(7,t15600),(8,t15601),(9,t15602)])
theorem t7229_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,5,0,0,0,2] [] [] t7229 = true := by
  dsimp only [t7229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15596_ok,t15597_ok,t15598_ok,t15599_ok,t15600_ok,t15601_ok,t15602_ok]
  decide +kernel
end Pure12L85
