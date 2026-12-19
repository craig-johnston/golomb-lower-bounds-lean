import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179696 : CertTree := (.conflictDup 3 6 8 11)
theorem t179696_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,11,7,12,4,6] [] [] t179696 = true := by
  decide +kernel
def t179695 : CertTree := (.conflictDup 1 4 6 8)
theorem t179695_ok : checkTreeNode 12 85 13 [2,1,12,5,9,8,11,7,0,4,6] [] [] t179695 = true := by
  decide +kernel
def t179694 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179694_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,11,7,0,4,6] [12] [] t179694 = true := by
  decide +kernel
def t179693 : CertTree := (.conflictDup 3 6 8 11)
theorem t179693_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,7,11,12,4,6] [] [] t179693 = true := by
  decide +kernel
def t179692 : CertTree := (.conflictDup 1 4 6 8)
theorem t179692_ok : checkTreeNode 12 85 13 [2,1,12,5,9,8,7,11,0,4,6] [] [] t179692 = true := by
  decide +kernel
def t179691 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179691_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,7,11,0,4,6] [12] [] t179691 = true := by
  decide +kernel
def t179690 : CertTree := (.conflictDup 3 7 7 11)
theorem t179690_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,12,9,4,6] [] [] t179690 = true := by
  decide +kernel
def t179689 : CertTree := (.conflictDup 1 3 8 10)
theorem t179689_ok : checkTreeNode 12 85 13 [2,1,12,5,11,7,8,0,9,4,6] [] [] t179689 = true := by
  decide +kernel
def t179688 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179688_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,0,9,4,6] [12] [] t179688 = true := by
  decide +kernel
def t179687 : CertTree := (.conflictDup 3 5 8 10)
theorem t179687_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,9,12,4,6] [] [] t179687 = true := by
  decide +kernel
def t179686 : CertTree := (.conflictDup 2 4 6 8)
theorem t179686_ok : checkTreeNode 12 85 13 [2,1,12,5,11,7,8,9,0,4,6] [] [] t179686 = true := by
  decide +kernel
def t179685 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179685_ok : checkTreeNode 12 85 13 [2,1,0,5,11,7,8,9,0,4,6] [12] [] t179685 = true := by
  decide +kernel
def t147363 : CertTree := (.conflictDup 6 8 8 10)
theorem t147363_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,8,7,11,4,6] [] [] t147363 = true := by
  decide +kernel
def t147362 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147362_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,8,7,0,4,6] [] [] t147362 = true := by
  decide +kernel
def t147361 : CertTree := (.conflictDup 1 4 5 7)
theorem t147361_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,8,7,0,4,6] [] [] t147361 = true := by
  decide +kernel
def t147360 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147360_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,8,7,0,4,6] [11] [] t147360 = true := by
  decide +kernel
def t147359 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t147359_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,9,7,11,4,6] [] [] t147359 = true := by
  decide +kernel
def t147358 : CertTree := (.conflictDup 3 5 6 8)
theorem t147358_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,9,7,0,4,6] [] [] t147358 = true := by
  decide +kernel
def t147357 : CertTree := (.conflictDup 2 4 6 8)
theorem t147357_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,9,7,0,4,6] [] [] t147357 = true := by
  decide +kernel
def t147356 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147356_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,9,7,0,4,6] [11] [] t147356 = true := by
  decide +kernel
def t147355 : CertTree := (.conflictDup 3 6 7 10)
theorem t147355_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,0,7,11,4,6] [] [] t147355 = true := by
  decide +kernel
def t147354 : CertTree := (.branch false t179694 [(2,t179695),(8,t179696)])
theorem t147354_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,11,7,0,4,6] [] [] t147354 = true := by
  dsimp only [t147354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179694_ok,t179695_ok,t179696_ok]
  decide +kernel
def t147353 : CertTree := (.conflictDup 1 4 4 6)
theorem t147353_ok : checkTreeNode 12 85 12 [2,1,11,5,9,8,0,7,0,4,6] [] [] t147353 = true := by
  decide +kernel
def t147352 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147352_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,0,7,0,4,6] [11] [] t147352 = true := by
  decide +kernel
def t147351 : CertTree := (.conflictDup 6 8 8 11)
theorem t147351_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,11,8,4,6] [] [] t147351 = true := by
  decide +kernel
def t147350 : CertTree := (.conflictDup 3 5 5 7)
theorem t147350_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,7,0,8,4,6] [] [] t147350 = true := by
  decide +kernel
def t147349 : CertTree := (.conflictDup 1 3 8 10)
theorem t147349_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,7,0,8,4,6] [] [] t147349 = true := by
  decide +kernel
def t147348 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147348_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,0,8,4,6] [11] [] t147348 = true := by
  decide +kernel
def t147347 : CertTree := (.conflictDup 6 8 8 10)
theorem t147347_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,8,11,4,6] [] [] t147347 = true := by
  decide +kernel
def t147346 : CertTree := (.conflictDup 3 5 5 7)
theorem t147346_ok : checkTreeNode 12 85 12 [2,1,0,5,11,9,7,8,0,4,6] [] [] t147346 = true := by
  decide +kernel
def t147345 : CertTree := (.conflictDup 2 4 5 7)
theorem t147345_ok : checkTreeNode 12 85 12 [2,1,11,5,0,9,7,8,0,4,6] [] [] t147345 = true := by
  decide +kernel
def t147344 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147344_ok : checkTreeNode 12 85 12 [2,1,0,5,0,9,7,8,0,4,6] [11] [] t147344 = true := by
  decide +kernel
def t147343 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t147343_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,11,9,4,6] [] [] t147343 = true := by
  decide +kernel
def t147342 : CertTree := (.conflictDup 4 6 8 11)
theorem t147342_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,7,0,9,4,6] [] [] t147342 = true := by
  decide +kernel
def t147341 : CertTree := (.conflictDup 0 4 8 11)
theorem t147341_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,7,0,9,4,6] [] [] t147341 = true := by
  decide +kernel
def t147340 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147340_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,0,9,4,6] [11] [] t147340 = true := by
  decide +kernel
def t147339 : CertTree := (.conflictDup 5 7 8 10)
theorem t147339_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,9,11,4,6] [] [] t147339 = true := by
  decide +kernel
def t147338 : CertTree := (.conflictDup 3 5 6 8)
theorem t147338_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,7,9,0,4,6] [] [] t147338 = true := by
  decide +kernel
def t147337 : CertTree := (.conflictDup 2 4 6 8)
theorem t147337_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,7,9,0,4,6] [] [] t147337 = true := by
  decide +kernel
def t147336 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147336_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,7,9,0,4,6] [11] [] t147336 = true := by
  decide +kernel
def t147335 : CertTree := (.conflictDup 5 7 8 10)
theorem t147335_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,0,11,4,6] [] [] t147335 = true := by
  decide +kernel
def t147334 : CertTree := (.branch false t179691 [(2,t179692),(8,t179693)])
theorem t147334_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,11,0,4,6] [] [] t147334 = true := by
  dsimp only [t147334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179691_ok,t179692_ok,t179693_ok]
  decide +kernel
def t147333 : CertTree := (.conflictDup 1 4 4 6)
theorem t147333_ok : checkTreeNode 12 85 12 [2,1,11,5,9,8,7,0,0,4,6] [] [] t147333 = true := by
  decide +kernel
def t147332 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147332_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,7,0,0,4,6] [11] [] t147332 = true := by
  decide +kernel
def t147331 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t147331_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,11,8,4,6] [] [] t147331 = true := by
  decide +kernel
def t147330 : CertTree := (.conflictDup 4 6 8 11)
theorem t147330_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,9,0,8,4,6] [] [] t147330 = true := by
  decide +kernel
def t147329 : CertTree := (.conflictDup 1 3 8 10)
theorem t147329_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,9,0,8,4,6] [] [] t147329 = true := by
  decide +kernel
def t147328 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147328_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,0,8,4,6] [11] [] t147328 = true := by
  decide +kernel
def t147327 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t147327_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,11,8,4,6] [] [] t147327 = true := by
  decide +kernel
def t147326 : CertTree := (.conflictDup 5 7 8 11)
theorem t147326_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,11,0,8,4,6] [] [] t147326 = true := by
  decide +kernel
def t147325 : CertTree := (.conflictDup 1 3 8 10)
theorem t147325_ok : checkTreeNode 12 85 12 [2,1,11,5,9,7,0,0,8,4,6] [] [] t147325 = true := by
  decide +kernel
def t147324 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t147324_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,0,8,4,6] [11] [] t147324 = true := by
  decide +kernel
def t147323 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t147323_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,8,11,4,6] [] [] t147323 = true := by
  decide +kernel
def t147322 : CertTree := (.conflictDup 3 5 5 7)
theorem t147322_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,9,8,0,4,6] [] [] t147322 = true := by
  decide +kernel
def t147321 : CertTree := (.conflictDup 1 4 6 8)
theorem t147321_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,9,8,0,4,6] [] [] t147321 = true := by
  decide +kernel
def t147320 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147320_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,9,8,0,4,6] [11] [] t147320 = true := by
  decide +kernel
def t147319 : CertTree := (.conflictDup 3 6 8 11)
theorem t147319_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,8,11,4,6] [] [] t147319 = true := by
  decide +kernel
def t147318 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147318_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,11,8,0,4,6] [] [] t147318 = true := by
  decide +kernel
def t147317 : CertTree := (.conflictDup 2 4 4 6)
theorem t147317_ok : checkTreeNode 12 85 12 [2,1,11,5,9,7,0,8,0,4,6] [] [] t147317 = true := by
  decide +kernel
def t147316 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147316_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,0,8,0,4,6] [11] [] t147316 = true := by
  decide +kernel
def t147315 : CertTree := (.conflictDup 6 8 8 11)
theorem t147315_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,11,9,4,6] [] [] t147315 = true := by
  decide +kernel
def t147314 : CertTree := (.branch false t179688 [(2,t179689),(7,t179690)])
theorem t147314_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,8,0,9,4,6] [] [] t147314 = true := by
  dsimp only [t147314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179688_ok,t179689_ok,t179690_ok]
  decide +kernel
def t147313 : CertTree := (.conflictDup 0 4 8 11)
theorem t147313_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,8,0,9,4,6] [] [] t147313 = true := by
  decide +kernel
def t147312 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147312_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,0,9,4,6] [11] [] t147312 = true := by
  decide +kernel
def t147311 : CertTree := (.conflictDup 5 7 8 10)
theorem t147311_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,9,11,4,6] [] [] t147311 = true := by
  decide +kernel
def t147310 : CertTree := (.branch false t179685 [(2,t179686),(8,t179687)])
theorem t147310_ok : checkTreeNode 12 85 12 [2,1,0,5,11,7,8,9,0,4,6] [] [] t147310 = true := by
  dsimp only [t147310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179685_ok,t179686_ok,t179687_ok]
  decide +kernel
def t147309 : CertTree := (.conflictDup 1 4 6 8)
theorem t147309_ok : checkTreeNode 12 85 12 [2,1,11,5,0,7,8,9,0,4,6] [] [] t147309 = true := by
  decide +kernel
def t147308 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147308_ok : checkTreeNode 12 85 12 [2,1,0,5,0,7,8,9,0,4,6] [11] [] t147308 = true := by
  decide +kernel
def t147307 : CertTree := (.conflictDup 3 6 8 11)
theorem t147307_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,0,11,4,6] [] [] t147307 = true := by
  decide +kernel
def t147306 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147306_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,11,0,4,6] [] [] t147306 = true := by
  decide +kernel
def t147305 : CertTree := (.conflictDup 2 4 4 6)
theorem t147305_ok : checkTreeNode 12 85 12 [2,1,11,5,9,7,8,0,0,4,6] [] [] t147305 = true := by
  decide +kernel
def t147304 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147304_ok : checkTreeNode 12 85 12 [2,1,0,5,9,7,8,0,0,4,6] [11] [] t147304 = true := by
  decide +kernel
def t147303 : CertTree := (.conflictDup 4 6 8 10)
theorem t147303_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,0,9,11,4,6] [] [] t147303 = true := by
  decide +kernel
def t147302 : CertTree := (.conflictDup 3 6 6 8)
theorem t147302_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,11,9,0,4,6] [] [] t147302 = true := by
  decide +kernel
def t147301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147301_ok : checkTreeNode 12 85 12 [2,1,11,5,8,7,0,9,0,4,6] [] [] t147301 = true := by
  decide +kernel
def t147300 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147300_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,0,9,0,4,6] [11] [] t147300 = true := by
  decide +kernel
def t147299 : CertTree := (.conflictDup 4 6 8 10)
theorem t147299_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,0,11,4,6] [] [] t147299 = true := by
  decide +kernel
def t147298 : CertTree := (.conflictDup 3 6 6 8)
theorem t147298_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,11,0,4,6] [] [] t147298 = true := by
  decide +kernel
def t147297 : CertTree := (.conflictDup 2 4 5 7)
theorem t147297_ok : checkTreeNode 12 85 12 [2,1,11,5,8,7,9,0,0,4,6] [] [] t147297 = true := by
  decide +kernel
def t147296 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147296_ok : checkTreeNode 12 85 12 [2,1,0,5,8,7,9,0,0,4,6] [11] [] t147296 = true := by
  decide +kernel
def t108100 : CertTree := (.branch false t147360 [(2,t147361),(4,t147362),(8,t147363)])
theorem t108100_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,8,7,0,4,6] [] [] t108100 = true := by
  dsimp only [t108100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147360_ok,t147361_ok,t147362_ok,t147363_ok]
  decide +kernel
def t108099 : CertTree := (.branch false t147356 [(2,t147357),(4,t147358),(8,t147359)])
theorem t108099_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,9,7,0,4,6] [] [] t108099 = true := by
  dsimp only [t108099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147356_ok,t147357_ok,t147358_ok,t147359_ok]
  decide +kernel
def t108098 : CertTree := (.branch false t147352 [(2,t147353),(6,t147354),(8,t147355)])
theorem t108098_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,7,0,4,6] [] [] t108098 = true := by
  dsimp only [t108098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147352_ok,t147353_ok,t147354_ok,t147355_ok]
  decide +kernel
def t108097 : CertTree := (.branch false t147348 [(2,t147349),(4,t147350),(7,t147351)])
theorem t108097_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,0,8,4,6] [] [] t108097 = true := by
  dsimp only [t108097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147348_ok,t147349_ok,t147350_ok,t147351_ok]
  decide +kernel
def t108096 : CertTree := (.branch false t147344 [(2,t147345),(4,t147346),(8,t147347)])
theorem t108096_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,8,0,4,6] [] [] t108096 = true := by
  dsimp only [t108096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147344_ok,t147345_ok,t147346_ok,t147347_ok]
  decide +kernel
def t108095 : CertTree := (.branch false t147340 [(2,t147341),(4,t147342),(7,t147343)])
theorem t108095_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,7,0,9,4,6] [] [] t108095 = true := by
  dsimp only [t108095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147340_ok,t147341_ok,t147342_ok,t147343_ok]
  decide +kernel
def t108094 : CertTree := (.branch false t147336 [(2,t147337),(4,t147338),(8,t147339)])
theorem t108094_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,7,9,0,4,6] [] [] t108094 = true := by
  dsimp only [t108094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147336_ok,t147337_ok,t147338_ok,t147339_ok]
  decide +kernel
def t108093 : CertTree := (.branch false t147332 [(2,t147333),(7,t147334),(8,t147335)])
theorem t108093_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,7,0,0,4,6] [] [] t108093 = true := by
  dsimp only [t108093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147332_ok,t147333_ok,t147334_ok,t147335_ok]
  decide +kernel
def t108092 : CertTree := (.branch false t147328 [(2,t147329),(4,t147330),(7,t147331)])
theorem t108092_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,0,8,4,6] [] [] t108092 = true := by
  dsimp only [t108092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147328_ok,t147329_ok,t147330_ok,t147331_ok]
  decide +kernel
def t108091 : CertTree := (.branch false t147324 [(2,t147325),(6,t147326),(7,t147327)])
theorem t108091_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,0,0,8,4,6] [] [] t108091 = true := by
  dsimp only [t108091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147324_ok,t147325_ok,t147326_ok,t147327_ok]
  decide +kernel
def t108090 : CertTree := (.branch false t147320 [(2,t147321),(4,t147322),(8,t147323)])
theorem t108090_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,8,0,4,6] [] [] t108090 = true := by
  dsimp only [t108090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147320_ok,t147321_ok,t147322_ok,t147323_ok]
  decide +kernel
def t108089 : CertTree := (.branch false t147316 [(2,t147317),(6,t147318),(8,t147319)])
theorem t108089_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,0,8,0,4,6] [] [] t108089 = true := by
  dsimp only [t108089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147316_ok,t147317_ok,t147318_ok,t147319_ok]
  decide +kernel
def t108088 : CertTree := (.branch false t147312 [(2,t147313),(4,t147314),(7,t147315)])
theorem t108088_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,8,0,9,4,6] [] [] t108088 = true := by
  dsimp only [t108088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147312_ok,t147313_ok,t147314_ok,t147315_ok]
  decide +kernel
def t108087 : CertTree := (.branch false t147308 [(2,t147309),(4,t147310),(8,t147311)])
theorem t108087_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,8,9,0,4,6] [] [] t108087 = true := by
  dsimp only [t108087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147308_ok,t147309_ok,t147310_ok,t147311_ok]
  decide +kernel
def t108086 : CertTree := (.branch false t147304 [(2,t147305),(7,t147306),(8,t147307)])
theorem t108086_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,8,0,0,4,6] [] [] t108086 = true := by
  dsimp only [t108086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147304_ok,t147305_ok,t147306_ok,t147307_ok]
  decide +kernel
def t108085 : CertTree := (.branch false t147300 [(2,t147301),(6,t147302),(8,t147303)])
theorem t108085_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,0,9,0,4,6] [] [] t108085 = true := by
  dsimp only [t108085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147300_ok,t147301_ok,t147302_ok,t147303_ok]
  decide +kernel
def t108084 : CertTree := (.branch false t147296 [(2,t147297),(7,t147298),(8,t147299)])
theorem t108084_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,9,0,0,4,6] [] [] t108084 = true := by
  dsimp only [t108084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147296_ok,t147297_ok,t147298_ok,t147299_ok]
  decide +kernel
def t70175 : CertTree := (.conflictDup 6 8 8 11)
theorem t70175_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,9,7,4,6] [] [] t70175 = true := by
  decide +kernel
def t70174 : CertTree := (.conflictDup 5 7 8 11)
theorem t70174_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,0,7,4,6] [] [] t70174 = true := by
  decide +kernel
def t70173 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t70173_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,0,7,4,6] [] [] t70173 = true := by
  decide +kernel
def t70172 : CertTree := (.conflictDup 1 3 9 11)
theorem t70172_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,0,7,4,6] [] [] t70172 = true := by
  decide +kernel
def t70171 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70171_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,0,7,4,6] [9] [] t70171 = true := by
  decide +kernel
def t70170 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70170_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,9,7,4,6] [] [] t70170 = true := by
  decide +kernel
def t70169 : CertTree := (.conflictDup 5 7 8 11)
theorem t70169_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,0,7,4,6] [] [] t70169 = true := by
  decide +kernel
def t70168 : CertTree := (.conflictDup 4 6 8 11)
theorem t70168_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,0,7,4,6] [] [] t70168 = true := by
  decide +kernel
def t70167 : CertTree := (.conflictDup 1 3 9 11)
theorem t70167_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,0,7,4,6] [] [] t70167 = true := by
  decide +kernel
def t70166 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70166_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,0,7,4,6] [9] [] t70166 = true := by
  decide +kernel
def t70165 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70165_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,7,9,4,6] [] [] t70165 = true := by
  decide +kernel
def t70164 : CertTree := (.advance 9 11 t108100)
theorem t70164_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,7,0,4,6] [] [] t70164 = true := by
  dsimp only [t70164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108100_ok]
  decide +kernel
def t70163 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t70163_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,7,0,4,6] [] [] t70163 = true := by
  decide +kernel
def t70162 : CertTree := (.conflictDup 1 3 9 11)
theorem t70162_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,7,0,4,6] [] [] t70162 = true := by
  decide +kernel
def t70161 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70161_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,7,0,4,6] [9] [] t70161 = true := by
  decide +kernel
def t70160 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70160_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,9,4,6] [] [] t70160 = true := by
  decide +kernel
def t70159 : CertTree := (.advance 9 11 t108099)
theorem t70159_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,7,0,4,6] [] [] t70159 = true := by
  dsimp only [t70159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108099_ok]
  decide +kernel
def t70158 : CertTree := (.advance 9 11 t108098)
theorem t70158_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,7,0,4,6] [] [] t70158 = true := by
  dsimp only [t70158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108098_ok]
  decide +kernel
def t70157 : CertTree := (.conflictDup 1 3 9 11)
theorem t70157_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,7,0,4,6] [] [] t70157 = true := by
  decide +kernel
def t70156 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70156_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,0,4,6] [9] [] t70156 = true := by
  decide +kernel
def t70155 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t70155_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,9,8,4,6] [] [] t70155 = true := by
  decide +kernel
def t70154 : CertTree := (.advance 9 11 t108097)
theorem t70154_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,0,8,4,6] [] [] t70154 = true := by
  dsimp only [t70154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108097_ok]
  decide +kernel
def t70153 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t70153_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,0,8,4,6] [] [] t70153 = true := by
  decide +kernel
def t70152 : CertTree := (.conflictDup 1 3 9 11)
theorem t70152_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,0,8,4,6] [] [] t70152 = true := by
  decide +kernel
def t70151 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70151_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,0,8,4,6] [9] [] t70151 = true := by
  decide +kernel
def t70150 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t70150_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,8,9,4,6] [] [] t70150 = true := by
  decide +kernel
def t70149 : CertTree := (.advance 9 11 t108096)
theorem t70149_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,8,0,4,6] [] [] t70149 = true := by
  dsimp only [t70149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108096_ok]
  decide +kernel
def t70148 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e44731439882c518820c2),(1,p 0x318c)] [])
theorem t70148_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,8,0,4,6] [] [] t70148 = true := by
  decide +kernel
def t70147 : CertTree := (.conflictDup 1 3 9 11)
theorem t70147_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,8,0,4,6] [] [] t70147 = true := by
  decide +kernel
def t70146 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70146_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,8,0,4,6] [9] [] t70146 = true := by
  decide +kernel
def t70145 : CertTree := (.advance 9 11 t108095)
theorem t70145_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,9,4,6] [] [] t70145 = true := by
  dsimp only [t70145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108095_ok]
  decide +kernel
def t70144 : CertTree := (.advance 9 11 t108094)
theorem t70144_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,9,0,4,6] [] [] t70144 = true := by
  dsimp only [t70144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108094_ok]
  decide +kernel
def t70143 : CertTree := (.advance 9 11 t108093)
theorem t70143_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,7,0,0,4,6] [] [] t70143 = true := by
  dsimp only [t70143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108093_ok]
  decide +kernel
def t70142 : CertTree := (.conflictDup 1 3 9 11)
theorem t70142_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,7,0,0,4,6] [] [] t70142 = true := by
  decide +kernel
def t70141 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70141_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,0,4,6] [9] [] t70141 = true := by
  decide +kernel
def t70140 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70140_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,9,8,4,6] [] [] t70140 = true := by
  decide +kernel
def t70139 : CertTree := (.advance 9 11 t108092)
theorem t70139_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,0,8,4,6] [] [] t70139 = true := by
  dsimp only [t70139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108092_ok]
  decide +kernel
def t70138 : CertTree := (.advance 9 11 t108091)
theorem t70138_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,0,8,4,6] [] [] t70138 = true := by
  dsimp only [t70138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108091_ok]
  decide +kernel
def t70137 : CertTree := (.conflictDup 1 3 9 11)
theorem t70137_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,0,8,4,6] [] [] t70137 = true := by
  decide +kernel
def t70136 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70136_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,0,8,4,6] [9] [] t70136 = true := by
  decide +kernel
def t70135 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t70135_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,9,4,6] [] [] t70135 = true := by
  decide +kernel
def t70134 : CertTree := (.advance 9 11 t108090)
theorem t70134_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,8,0,4,6] [] [] t70134 = true := by
  dsimp only [t70134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108090_ok]
  decide +kernel
def t70133 : CertTree := (.advance 9 11 t108089)
theorem t70133_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,8,0,4,6] [] [] t70133 = true := by
  dsimp only [t70133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108089_ok]
  decide +kernel
def t70132 : CertTree := (.conflictDup 1 3 9 11)
theorem t70132_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,8,0,4,6] [] [] t70132 = true := by
  decide +kernel
def t70131 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70131_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,0,4,6] [9] [] t70131 = true := by
  decide +kernel
def t70130 : CertTree := (.advance 9 11 t108088)
theorem t70130_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,9,4,6] [] [] t70130 = true := by
  dsimp only [t70130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108088_ok]
  decide +kernel
def t70129 : CertTree := (.advance 9 11 t108087)
theorem t70129_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,9,0,4,6] [] [] t70129 = true := by
  dsimp only [t70129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108087_ok]
  decide +kernel
def t70128 : CertTree := (.advance 9 11 t108086)
theorem t70128_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,8,0,0,4,6] [] [] t70128 = true := by
  dsimp only [t70128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108086_ok]
  decide +kernel
def t70127 : CertTree := (.conflictDup 1 3 9 11)
theorem t70127_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,8,0,0,4,6] [] [] t70127 = true := by
  decide +kernel
def t70126 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70126_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,0,4,6] [9] [] t70126 = true := by
  decide +kernel
def t70125 : CertTree := (.conflictDup 3 5 8 10)
theorem t70125_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,9,4,6] [] [] t70125 = true := by
  decide +kernel
def t70124 : CertTree := (.advance 9 11 t108085)
theorem t70124_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,9,0,4,6] [] [] t70124 = true := by
  dsimp only [t70124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108085_ok]
  decide +kernel
def t70123 : CertTree := (.advance 9 11 t108084)
theorem t70123_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,9,0,0,4,6] [] [] t70123 = true := by
  dsimp only [t70123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108084_ok]
  decide +kernel
def t70122 : CertTree := (.conflictDup 1 3 9 11)
theorem t70122_ok : checkTreeNode 12 85 10 [2,1,9,5,8,7,0,0,0,4,6] [] [] t70122 = true := by
  decide +kernel
def t70121 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t70121_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,0,4,6] [9] [] t70121 = true := by
  decide +kernel
def t37629 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37629_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,8,7,4,6] [] [] t37629 = true := by
  decide +kernel
def t37628 : CertTree := (.branch false t70171 [(2,t70172),(4,t70173),(5,t70174),(7,t70175)])
theorem t37628_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,0,7,4,6] [] [] t37628 = true := by
  dsimp only [t37628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70171_ok,t70172_ok,t70173_ok,t70174_ok,t70175_ok]
  decide +kernel
def t37627 : CertTree := (.branch false t70166 [(2,t70167),(4,t70168),(6,t70169),(7,t70170)])
theorem t37627_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,0,7,4,6] [] [] t37627 = true := by
  dsimp only [t37627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70166_ok,t70167_ok,t70168_ok,t70169_ok,t70170_ok]
  decide +kernel
def t37626 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t37626_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,0,7,4,6] [] [] t37626 = true := by
  decide +kernel
def t37625 : CertTree := (.conflictDup 0 3 8 10)
theorem t37625_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,0,7,4,6] [] [] t37625 = true := by
  decide +kernel
def t37624 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37624_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,0,7,4,6] [8] [] t37624 = true := by
  decide +kernel
def t37623 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37623_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,8,4,6] [] [] t37623 = true := by
  decide +kernel
def t37622 : CertTree := (.branch false t70161 [(2,t70162),(4,t70163),(5,t70164),(8,t70165)])
theorem t37622_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,7,0,4,6] [] [] t37622 = true := by
  dsimp only [t37622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70161_ok,t70162_ok,t70163_ok,t70164_ok,t70165_ok]
  decide +kernel
def t37621 : CertTree := (.branch false t70156 [(2,t70157),(4,t70158),(6,t70159),(8,t70160)])
theorem t37621_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,7,0,4,6] [] [] t37621 = true := by
  dsimp only [t37621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70156_ok,t70157_ok,t70158_ok,t70159_ok,t70160_ok]
  decide +kernel
def t37620 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37620_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,7,0,4,6] [] [] t37620 = true := by
  decide +kernel
def t37619 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t37619_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,7,0,4,6] [] [] t37619 = true := by
  decide +kernel
def t37618 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37618_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,0,4,6] [8] [] t37618 = true := by
  decide +kernel
def t37617 : CertTree := (.branch false t70151 [(2,t70152),(4,t70153),(5,t70154),(7,t70155)])
theorem t37617_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,8,4,6] [] [] t37617 = true := by
  dsimp only [t37617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70151_ok,t70152_ok,t70153_ok,t70154_ok,t70155_ok]
  decide +kernel
def t37616 : CertTree := (.branch false t70146 [(2,t70147),(4,t70148),(5,t70149),(8,t70150)])
theorem t37616_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,8,0,4,6] [] [] t37616 = true := by
  dsimp only [t37616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70146_ok,t70147_ok,t70148_ok,t70149_ok,t70150_ok]
  decide +kernel
def t37615 : CertTree := (.branch false t70141 [(2,t70142),(4,t70143),(7,t70144),(8,t70145)])
theorem t37615_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,7,0,0,4,6] [] [] t37615 = true := by
  dsimp only [t37615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70141_ok,t70142_ok,t70143_ok,t70144_ok,t70145_ok]
  decide +kernel
def t37614 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37614_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,7,0,0,4,6] [] [] t37614 = true := by
  decide +kernel
def t37613 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t37613_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,7,0,0,4,6] [] [] t37613 = true := by
  decide +kernel
def t37612 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37612_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,0,4,6] [8] [] t37612 = true := by
  decide +kernel
def t37611 : CertTree := (.branch false t70136 [(2,t70137),(4,t70138),(6,t70139),(7,t70140)])
theorem t37611_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,8,4,6] [] [] t37611 = true := by
  dsimp only [t37611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70136_ok,t70137_ok,t70138_ok,t70139_ok,t70140_ok]
  decide +kernel
def t37610 : CertTree := (.branch false t70131 [(2,t70132),(4,t70133),(6,t70134),(8,t70135)])
theorem t37610_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,8,0,4,6] [] [] t37610 = true := by
  dsimp only [t37610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70131_ok,t70132_ok,t70133_ok,t70134_ok,t70135_ok]
  decide +kernel
def t37609 : CertTree := (.branch false t70126 [(2,t70127),(4,t70128),(7,t70129),(8,t70130)])
theorem t37609_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,8,0,0,4,6] [] [] t37609 = true := by
  dsimp only [t37609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70126_ok,t70127_ok,t70128_ok,t70129_ok,t70130_ok]
  decide +kernel
def t37608 : CertTree := (.branch false t70121 [(2,t70122),(6,t70123),(7,t70124),(8,t70125)])
theorem t37608_ok : checkTreeNode 12 85 9 [2,1,0,5,8,7,0,0,0,4,6] [] [] t37608 = true := by
  dsimp only [t37608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70121_ok,t70122_ok,t70123_ok,t70124_ok,t70125_ok]
  decide +kernel
def t37607 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t37607_ok : checkTreeNode 12 85 9 [2,1,8,5,0,7,0,0,0,4,6] [] [] t37607 = true := by
  decide +kernel
def t37606 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37606_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,0,4,6] [8] [] t37606 = true := by
  decide +kernel
def t18916 : CertTree := (.branch false t37624 [(2,t37625),(4,t37626),(5,t37627),(6,t37628),(7,t37629)])
theorem t18916_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,7,4,6] [] [] t18916 = true := by
  dsimp only [t18916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37624_ok,t37625_ok,t37626_ok,t37627_ok,t37628_ok,t37629_ok]
  decide +kernel
def t18915 : CertTree := (.branch false t37618 [(2,t37619),(4,t37620),(5,t37621),(6,t37622),(8,t37623)])
theorem t18915_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,7,0,4,6] [] [] t18915 = true := by
  dsimp only [t18915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37618_ok,t37619_ok,t37620_ok,t37621_ok,t37622_ok,t37623_ok]
  decide +kernel
def t18914 : CertTree := (.branch false t37612 [(2,t37613),(4,t37614),(5,t37615),(7,t37616),(8,t37617)])
theorem t18914_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,7,0,0,4,6] [] [] t18914 = true := by
  dsimp only [t18914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37612_ok,t37613_ok,t37614_ok,t37615_ok,t37616_ok,t37617_ok]
  decide +kernel
def t18913 : CertTree := (.branch false t37606 [(2,t37607),(4,t37608),(6,t37609),(7,t37610),(8,t37611)])
theorem t18913_ok : checkTreeNode 12 85 8 [2,1,0,5,0,7,0,0,0,4,6] [] [] t18913 = true := by
  dsimp only [t18913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37606_ok,t37607_ok,t37608_ok,t37609_ok,t37610_ok,t37611_ok]
  decide +kernel
def t18912 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(2,p 0x2689e318c)] [])
theorem t18912_ok : checkTreeNode 12 85 8 [2,1,0,5,7,0,0,0,0,4,6] [] [] t18912 = true := by
  decide +kernel
def t18911 : CertTree := (.conflictDup 0 3 9 11)
theorem t18911_ok : checkTreeNode 12 85 8 [2,1,7,5,0,0,0,0,0,4,6] [] [] t18911 = true := by
  decide +kernel
def t18910 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t18910_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,0,4,6] [7] [] t18910 = true := by
  decide +kernel
def t8803 : CertTree := (.branch false t18910 [(2,t18911),(4,t18912),(5,t18913),(6,t18914),(7,t18915),(8,t18916)])
theorem t8803_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,0,0,4,6] [] [] t8803 = true := by
  dsimp only [t8803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18910_ok,t18911_ok,t18912_ok,t18913_ok,t18914_ok,t18915_ok,t18916_ok]
  decide +kernel
def t8802 : CertTree := (.dual 10001 [(127,p 0xb96b50b5a4baa89e39482c518828c2),(379,p 0xb96b50b5a4baa89e39482c418820c2),(127,p 0xb96b50b5a4baa79e39482c418820c2),(886,p 0xb96b50b5a4aa279a314824418820c2),(1519,p 0x172d6a2279a294a),(253,p 0x5cb5a879a294a),(380,p 0x172d6a1e318c),(253,p 0x5cb5a839ce)] [])
theorem t8802_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,0,6,4,0] [] [] t8802 = true := by
  decide +kernel
def t8801 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t8801_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,6,0,4,0] [] [] t8801 = true := by
  decide +kernel
def t8800 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8800_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,6,0,0,4,0] [] [] t8800 = true := by
  decide +kernel
def t8799 : CertTree := (.dual 9997 [(333,p 0xb96b5175d728e622394834618830c2),(667,p 0xb96b5175d320e61e394824418820c2),(333,p 0xb96b5175511ce61e314824418820c2)] [])
theorem t8799_ok : checkTreeNode 12 85 7 [2,1,0,5,0,6,0,0,0,4,0] [] [] t8799 = true := by
  decide +kernel
def t8798 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t8798_ok : checkTreeNode 12 85 7 [2,1,0,5,6,0,0,0,0,4,0] [] [] t8798 = true := by
  decide +kernel
def t8797 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8797_ok : checkTreeNode 12 85 7 [2,1,6,5,0,0,0,0,0,4,0] [] [] t8797 = true := by
  decide +kernel
def t8796 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t8796_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,0,0,4,0] [6] [] t8796 = true := by
  decide +kernel
def t3301 : CertTree := (.branch false t8796 [(2,t8797),(4,t8798),(5,t8799),(6,t8800),(7,t8801),(8,t8802),(10,t8803)])
theorem t3301_ok : checkTreeNode 12 85 6 [2,1,0,5,0,0,0,0,0,4,0] [] [] t3301 = true := by
  dsimp only [t3301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8796_ok,t8797_ok,t8798_ok,t8799_ok,t8800_ok,t8801_ok,t8802_ok,t8803_ok]
  decide +kernel
def t3300 : CertTree := (.dual 10000 [(806,p 0x172d6a2eba689e68a41842082102),(162,p 0x172d6a2eaa279a58841842082102),(80,p 0x5cb5a8baa89e6962106),(162,p 0x5cb5a8ba289e6962106),(484,p 0x172d6a2e8a279a2908),(241,p 0x172d6a2e8a279a2108),(162,p 0x172d6a2e89e7962108),(1451,p 0x5cb5a889e6962108)] [])
theorem t3300_ok : checkTreeNode 12 85 6 [2,1,5,0,0,0,0,0,0,4,0] [] [] t3300 = true := by
  decide +kernel
end Pure12L85
