import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180382 : CertTree := (.conflictDup 5 7 8 11)
theorem t180382_ok : checkTreeNode 12 85 13 [2,1,0,9,10,5,12,8,6,7,4] [] [] t180382 = true := by
  decide +kernel
def t180381 : CertTree := (.conflictDup 1 3 8 10)
theorem t180381_ok : checkTreeNode 12 85 13 [2,1,12,9,10,5,0,8,6,7,4] [] [] t180381 = true := by
  decide +kernel
def t180380 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180380_ok : checkTreeNode 12 85 13 [2,1,0,9,10,5,0,8,6,7,4] [12] [] t180380 = true := by
  decide +kernel
def t180379 : CertTree := (.conflictDup 3 5 7 9)
theorem t180379_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,9,12,6,7,4] [] [] t180379 = true := by
  decide +kernel
def t180378 : CertTree := (.conflictDup 1 3 8 10)
theorem t180378_ok : checkTreeNode 12 85 13 [2,1,12,8,10,5,9,0,6,7,4] [] [] t180378 = true := by
  decide +kernel
def t180377 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180377_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,9,0,6,7,4] [12] [] t180377 = true := by
  decide +kernel
def t148735 : CertTree := (.branch false t180380 [(2,t180381),(6,t180382)])
theorem t148735_ok : checkTreeNode 12 85 12 [2,1,0,9,10,5,0,8,6,7,4] [] [] t148735 = true := by
  dsimp only [t148735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180380_ok,t180381_ok,t180382_ok]
  decide +kernel
def t148734 : CertTree := (.branch false t180377 [(2,t180378),(7,t180379)])
theorem t148734_ok : checkTreeNode 12 85 12 [2,1,0,8,10,5,9,0,6,7,4] [] [] t148734 = true := by
  dsimp only [t148734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180377_ok,t180378_ok,t180379_ok]
  decide +kernel
def t148733 : CertTree := (.conflictDup 6 8 8 11)
theorem t148733_ok : checkTreeNode 12 85 12 [2,1,0,10,7,5,11,8,6,9,4] [] [] t148733 = true := by
  decide +kernel
def t148732 : CertTree := (.conflictDup 0 3 7 9)
theorem t148732_ok : checkTreeNode 12 85 12 [2,1,11,10,7,5,0,8,6,9,4] [] [] t148732 = true := by
  decide +kernel
def t148731 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148731_ok : checkTreeNode 12 85 12 [2,1,0,10,7,5,0,8,6,9,4] [11] [] t148731 = true := by
  decide +kernel
def t109356 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109356_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,10,8,6,7,4] [] [] t109356 = true := by
  decide +kernel
def t109355 : CertTree := (.advance 9 11 t148735)
theorem t109355_ok : checkTreeNode 12 85 11 [2,1,0,9,10,5,0,8,6,7,4] [] [] t109355 = true := by
  dsimp only [t109355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148735_ok]
  decide +kernel
def t109354 : CertTree := (.conflictDup 1 3 9 11)
theorem t109354_ok : checkTreeNode 12 85 11 [2,1,10,9,0,5,0,8,6,7,4] [] [] t109354 = true := by
  decide +kernel
def t109353 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109353_ok : checkTreeNode 12 85 11 [2,1,0,9,0,5,0,8,6,7,4] [10] [] t109353 = true := by
  decide +kernel
def t109352 : CertTree := (.conflictDup 5 7 7 9)
theorem t109352_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,10,9,6,7,4] [] [] t109352 = true := by
  decide +kernel
def t109351 : CertTree := (.conflictDup 4 6 7 9)
theorem t109351_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,0,9,6,7,4] [] [] t109351 = true := by
  decide +kernel
def t109350 : CertTree := (.conflictDup 1 3 9 11)
theorem t109350_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,0,9,6,7,4] [] [] t109350 = true := by
  decide +kernel
def t109349 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109349_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,0,9,6,7,4] [10] [] t109349 = true := by
  decide +kernel
def t109348 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109348_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,10,6,7,4] [] [] t109348 = true := by
  decide +kernel
def t109347 : CertTree := (.advance 9 11 t148734)
theorem t109347_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,9,0,6,7,4] [] [] t109347 = true := by
  dsimp only [t109347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148734_ok]
  decide +kernel
def t109346 : CertTree := (.conflictDup 1 3 9 11)
theorem t109346_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,9,0,6,7,4] [] [] t109346 = true := by
  decide +kernel
def t109345 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109345_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,0,6,7,4] [10] [] t109345 = true := by
  decide +kernel
def t109344 : CertTree := (.conflictDup 4 6 9 11)
theorem t109344_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,7,6,10,4] [] [] t109344 = true := by
  decide +kernel
def t109343 : CertTree := (.conflictDup 3 5 6 8)
theorem t109343_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,10,7,6,0,4] [] [] t109343 = true := by
  decide +kernel
def t109342 : CertTree := (.conflictDup 0 3 7 9)
theorem t109342_ok : checkTreeNode 12 85 11 [2,1,10,8,9,5,0,7,6,0,4] [] [] t109342 = true := by
  decide +kernel
def t109341 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109341_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,0,7,6,0,4] [10] [] t109341 = true := by
  decide +kernel
def t109340 : CertTree := (.conflictDup 4 7 8 11)
theorem t109340_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,7,0,6,10,4] [] [] t109340 = true := by
  decide +kernel
def t109339 : CertTree := (.conflictDup 3 5 6 8)
theorem t109339_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,7,10,6,0,4] [] [] t109339 = true := by
  decide +kernel
def t109338 : CertTree := (.conflictDup 1 4 4 7)
theorem t109338_ok : checkTreeNode 12 85 11 [2,1,10,9,8,5,7,0,6,0,4] [] [] t109338 = true := by
  decide +kernel
def t109337 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109337_ok : checkTreeNode 12 85 11 [2,1,0,9,8,5,7,0,6,0,4] [10] [] t109337 = true := by
  decide +kernel
def t109336 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t109336_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,10,6,9,4] [] [] t109336 = true := by
  decide +kernel
def t109335 : CertTree := (.conflictDup 4 6 8 10)
theorem t109335_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,7,0,6,9,4] [] [] t109335 = true := by
  decide +kernel
def t109334 : CertTree := (.conflictDup 0 3 9 11)
theorem t109334_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,7,0,6,9,4] [] [] t109334 = true := by
  decide +kernel
def t109333 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109333_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,7,0,6,9,4] [10] [] t109333 = true := by
  decide +kernel
def t109332 : CertTree := (.conflictDup 4 6 9 11)
theorem t109332_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,7,0,6,10,4] [] [] t109332 = true := by
  decide +kernel
def t109331 : CertTree := (.conflictDup 3 5 6 8)
theorem t109331_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,7,10,6,0,4] [] [] t109331 = true := by
  decide +kernel
def t109330 : CertTree := (.conflictDup 0 4 4 7)
theorem t109330_ok : checkTreeNode 12 85 11 [2,1,10,8,9,5,7,0,6,0,4] [] [] t109330 = true := by
  decide +kernel
def t109329 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109329_ok : checkTreeNode 12 85 11 [2,1,0,8,9,5,7,0,6,0,4] [10] [] t109329 = true := by
  decide +kernel
def t109328 : CertTree := (.conflictDup 5 7 8 10)
theorem t109328_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,10,8,6,9,4] [] [] t109328 = true := by
  decide +kernel
def t109327 : CertTree := (.branch false t148731 [(2,t148732),(6,t148733)])
theorem t109327_ok : checkTreeNode 12 85 11 [2,1,0,10,7,5,0,8,6,9,4] [] [] t109327 = true := by
  dsimp only [t109327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148731_ok,t148732_ok,t148733_ok]
  decide +kernel
def t109326 : CertTree := (.conflictDup 0 3 9 11)
theorem t109326_ok : checkTreeNode 12 85 11 [2,1,10,0,7,5,0,8,6,9,4] [] [] t109326 = true := by
  decide +kernel
def t109325 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109325_ok : checkTreeNode 12 85 11 [2,1,0,0,7,5,0,8,6,9,4] [10] [] t109325 = true := by
  decide +kernel
def t109324 : CertTree := (.conflictDup 7 9 9 11)
theorem t109324_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,0,8,6,10,4] [] [] t109324 = true := by
  decide +kernel
def t109323 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109323_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,10,8,6,0,4] [] [] t109323 = true := by
  decide +kernel
def t109322 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109322_ok : checkTreeNode 12 85 11 [2,1,10,9,7,5,0,8,6,0,4] [] [] t109322 = true := by
  decide +kernel
def t109321 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109321_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,0,8,6,0,4] [10] [] t109321 = true := by
  decide +kernel
def t109320 : CertTree := (.conflictDup 4 7 8 11)
theorem t109320_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,8,0,6,10,4] [] [] t109320 = true := by
  decide +kernel
def t109319 : CertTree := (.conflictDup 3 5 7 9)
theorem t109319_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,8,10,6,0,4] [] [] t109319 = true := by
  decide +kernel
def t109318 : CertTree := (.conflictDup 0 3 5 7)
theorem t109318_ok : checkTreeNode 12 85 11 [2,1,10,9,7,5,8,0,6,0,4] [] [] t109318 = true := by
  decide +kernel
def t109317 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109317_ok : checkTreeNode 12 85 11 [2,1,0,9,7,5,8,0,6,0,4] [10] [] t109317 = true := by
  decide +kernel
def t109316 : CertTree := (.conflictDup 5 7 9 11)
theorem t109316_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,9,0,6,10,4] [] [] t109316 = true := by
  decide +kernel
def t109315 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109315_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,9,10,6,0,4] [] [] t109315 = true := by
  decide +kernel
def t109314 : CertTree := (.conflictDup 0 4 4 7)
theorem t109314_ok : checkTreeNode 12 85 11 [2,1,10,8,7,5,9,0,6,0,4] [] [] t109314 = true := by
  decide +kernel
def t109313 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109313_ok : checkTreeNode 12 85 11 [2,1,0,8,7,5,9,0,6,0,4] [10] [] t109313 = true := by
  decide +kernel
def t109312 : CertTree := (.conflictDup 5 7 7 9)
theorem t109312_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,10,9,6,8,4] [] [] t109312 = true := by
  decide +kernel
def t109311 : CertTree := (.conflictDup 4 6 7 9)
theorem t109311_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,0,9,6,8,4] [] [] t109311 = true := by
  decide +kernel
def t109310 : CertTree := (.conflictDup 1 4 8 11)
theorem t109310_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,0,9,6,8,4] [] [] t109310 = true := by
  decide +kernel
def t109309 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109309_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,9,6,8,4] [10] [] t109309 = true := by
  decide +kernel
def t109308 : CertTree := (.conflictDup 5 7 8 10)
theorem t109308_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,10,8,6,9,4] [] [] t109308 = true := by
  decide +kernel
def t109307 : CertTree := (.conflictDup 4 6 8 10)
theorem t109307_ok : checkTreeNode 12 85 11 [2,1,0,7,10,5,0,8,6,9,4] [] [] t109307 = true := by
  decide +kernel
def t109306 : CertTree := (.conflictDup 0 3 9 11)
theorem t109306_ok : checkTreeNode 12 85 11 [2,1,10,7,0,5,0,8,6,9,4] [] [] t109306 = true := by
  decide +kernel
def t109305 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t109305_ok : checkTreeNode 12 85 11 [2,1,0,7,0,5,0,8,6,9,4] [10] [] t109305 = true := by
  decide +kernel
def t109304 : CertTree := (.conflictDup 4 6 9 11)
theorem t109304_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,8,0,6,10,4] [] [] t109304 = true := by
  decide +kernel
def t109303 : CertTree := (.conflictDup 3 5 7 9)
theorem t109303_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,8,10,6,0,4] [] [] t109303 = true := by
  decide +kernel
def t109302 : CertTree := (.conflictDup 0 3 5 7)
theorem t109302_ok : checkTreeNode 12 85 11 [2,1,10,7,9,5,8,0,6,0,4] [] [] t109302 = true := by
  decide +kernel
def t109301 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109301_ok : checkTreeNode 12 85 11 [2,1,0,7,9,5,8,0,6,0,4] [10] [] t109301 = true := by
  decide +kernel
def t109300 : CertTree := (.conflictDup 5 7 9 11)
theorem t109300_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,9,0,6,10,4] [] [] t109300 = true := by
  decide +kernel
def t109299 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t109299_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,9,10,6,0,4] [] [] t109299 = true := by
  decide +kernel
def t109298 : CertTree := (.conflictDup 0 3 4 6)
theorem t109298_ok : checkTreeNode 12 85 11 [2,1,10,7,8,5,9,0,6,0,4] [] [] t109298 = true := by
  decide +kernel
def t109297 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t109297_ok : checkTreeNode 12 85 11 [2,1,0,7,8,5,9,0,6,0,4] [10] [] t109297 = true := by
  decide +kernel
def t71458 : CertTree := (.conflictDup 6 8 8 11)
theorem t71458_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,8,6,7,4] [] [] t71458 = true := by
  decide +kernel
def t71457 : CertTree := (.conflictDup 4 6 7 9)
theorem t71457_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,8,6,7,4] [] [] t71457 = true := by
  decide +kernel
def t71456 : CertTree := (.branch false t109353 [(2,t109354),(4,t109355),(6,t109356)])
theorem t71456_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,8,6,7,4] [] [] t71456 = true := by
  dsimp only [t71456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109353_ok,t109354_ok,t109355_ok,t109356_ok]
  decide +kernel
def t71455 : CertTree := (.dual 10000 [(64,p 0x1320e61e68c41852082902),(1082,p 0x1320e61e68a41842082102),(128,p 0x1120e61e58841842082102),(382,p 0x111ce61a2908),(382,p 0x1ce71a2108),(64,p 0x739c314a),(382,p 0x739c294a)] [])
theorem t71455_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,8,6,7,4] [] [] t71455 = true := by
  decide +kernel
def t71454 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71454_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,8,6,7,4] [9] [] t71454 = true := by
  decide +kernel
def t71453 : CertTree := (.branch false t109349 [(2,t109350),(4,t109351),(6,t109352)])
theorem t71453_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,9,6,7,4] [] [] t71453 = true := by
  dsimp only [t71453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109349_ok,t109350_ok,t109351_ok,t109352_ok]
  decide +kernel
def t71452 : CertTree := (.branch false t109345 [(2,t109346),(4,t109347),(7,t109348)])
theorem t71452_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,0,6,7,4] [] [] t71452 = true := by
  dsimp only [t71452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109345_ok,t109346_ok,t109347_ok,t109348_ok]
  decide +kernel
def t71451 : CertTree := (.conflictDup 3 5 8 11)
theorem t71451_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,0,6,7,4] [] [] t71451 = true := by
  decide +kernel
def t71450 : CertTree := (.conflictDup 2 4 8 11)
theorem t71450_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,0,6,7,4] [] [] t71450 = true := by
  decide +kernel
def t71449 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71449_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,0,6,7,4] [9] [] t71449 = true := by
  decide +kernel
def t71448 : CertTree := (.conflictDup 5 7 8 10)
theorem t71448_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,9,7,6,8,4] [] [] t71448 = true := by
  decide +kernel
def t71447 : CertTree := (.conflictDup 4 6 8 10)
theorem t71447_ok : checkTreeNode 12 85 10 [2,1,0,0,9,5,0,7,6,8,4] [] [] t71447 = true := by
  decide +kernel
def t71446 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t71446_ok : checkTreeNode 12 85 10 [2,1,0,9,0,5,0,7,6,8,4] [] [] t71446 = true := by
  decide +kernel
def t71445 : CertTree := (.conflictDup 0 3 9 11)
theorem t71445_ok : checkTreeNode 12 85 10 [2,1,9,0,0,5,0,7,6,8,4] [] [] t71445 = true := by
  decide +kernel
def t71444 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t71444_ok : checkTreeNode 12 85 10 [2,1,0,0,0,5,0,7,6,8,4] [9] [] t71444 = true := by
  decide +kernel
def t71443 : CertTree := (.conflictDup 7 9 9 11)
theorem t71443_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,6,9,4] [] [] t71443 = true := by
  decide +kernel
def t71442 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71442_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,7,6,0,4] [] [] t71442 = true := by
  decide +kernel
def t71441 : CertTree := (.branch false t109341 [(2,t109342),(6,t109343),(9,t109344)])
theorem t71441_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,7,6,0,4] [] [] t71441 = true := by
  dsimp only [t71441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109341_ok,t109342_ok,t109343_ok,t109344_ok]
  decide +kernel
def t71440 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71440_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,7,6,0,4] [] [] t71440 = true := by
  decide +kernel
def t71439 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71439_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,7,6,0,4] [9] [] t71439 = true := by
  decide +kernel
def t71438 : CertTree := (.conflictDup 4 6 9 11)
theorem t71438_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,6,9,4] [] [] t71438 = true := by
  decide +kernel
def t71437 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71437_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,9,6,0,4] [] [] t71437 = true := by
  decide +kernel
def t71436 : CertTree := (.branch false t109337 [(2,t109338),(7,t109339),(9,t109340)])
theorem t71436_ok : checkTreeNode 12 85 10 [2,1,0,9,8,5,7,0,6,0,4] [] [] t71436 = true := by
  dsimp only [t71436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109337_ok,t109338_ok,t109339_ok,t109340_ok]
  decide +kernel
def t71435 : CertTree := (.conflictDup 0 3 5 7)
theorem t71435_ok : checkTreeNode 12 85 10 [2,1,9,0,8,5,7,0,6,0,4] [] [] t71435 = true := by
  decide +kernel
def t71434 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71434_ok : checkTreeNode 12 85 10 [2,1,0,0,8,5,7,0,6,0,4] [9] [] t71434 = true := by
  decide +kernel
def t71433 : CertTree := (.branch false t109333 [(2,t109334),(4,t109335),(7,t109336)])
theorem t71433_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,6,9,4] [] [] t71433 = true := by
  dsimp only [t71433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109333_ok,t109334_ok,t109335_ok,t109336_ok]
  decide +kernel
def t71432 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71432_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,9,6,0,4] [] [] t71432 = true := by
  decide +kernel
def t71431 : CertTree := (.branch false t109329 [(2,t109330),(7,t109331),(9,t109332)])
theorem t71431_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,7,0,6,0,4] [] [] t71431 = true := by
  dsimp only [t71431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109329_ok,t109330_ok,t109331_ok,t109332_ok]
  decide +kernel
def t71430 : CertTree := (.conflictDup 0 3 5 7)
theorem t71430_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,7,0,6,0,4] [] [] t71430 = true := by
  decide +kernel
def t71429 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71429_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,7,0,6,0,4] [9] [] t71429 = true := by
  decide +kernel
def t71428 : CertTree := (.branch false t109325 [(2,t109326),(3,t109327),(6,t109328)])
theorem t71428_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,6,9,4] [] [] t71428 = true := by
  dsimp only [t71428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109325_ok,t109326_ok,t109327_ok,t109328_ok]
  decide +kernel
def t71427 : CertTree := (.conflictDup 5 7 7 9)
theorem t71427_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,9,8,6,0,4] [] [] t71427 = true := by
  decide +kernel
def t71426 : CertTree := (.branch false t109321 [(2,t109322),(6,t109323),(9,t109324)])
theorem t71426_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,0,8,6,0,4] [] [] t71426 = true := by
  dsimp only [t71426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109321_ok,t109322_ok,t109323_ok,t109324_ok]
  decide +kernel
def t71425 : CertTree := (.conflictDup 0 3 4 6)
theorem t71425_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,0,8,6,0,4] [] [] t71425 = true := by
  decide +kernel
def t71424 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71424_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,0,8,6,0,4] [9] [] t71424 = true := by
  decide +kernel
def t71423 : CertTree := (.conflictDup 5 7 9 11)
theorem t71423_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,6,9,4] [] [] t71423 = true := by
  decide +kernel
def t71422 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71422_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,9,6,0,4] [] [] t71422 = true := by
  decide +kernel
def t71421 : CertTree := (.branch false t109317 [(2,t109318),(7,t109319),(9,t109320)])
theorem t71421_ok : checkTreeNode 12 85 10 [2,1,0,9,7,5,8,0,6,0,4] [] [] t71421 = true := by
  dsimp only [t71421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109317_ok,t109318_ok,t109319_ok,t109320_ok]
  decide +kernel
def t71420 : CertTree := (.conflictDup 0 3 4 6)
theorem t71420_ok : checkTreeNode 12 85 10 [2,1,9,0,7,5,8,0,6,0,4] [] [] t71420 = true := by
  decide +kernel
def t71419 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71419_ok : checkTreeNode 12 85 10 [2,1,0,0,7,5,8,0,6,0,4] [9] [] t71419 = true := by
  decide +kernel
def t71418 : CertTree := (.conflictDup 3 5 8 10)
theorem t71418_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,6,9,4] [] [] t71418 = true := by
  decide +kernel
def t71417 : CertTree := (.conflictDup 3 5 7 9)
theorem t71417_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,9,6,0,4] [] [] t71417 = true := by
  decide +kernel
def t71416 : CertTree := (.branch false t109313 [(2,t109314),(7,t109315),(9,t109316)])
theorem t71416_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,9,0,6,0,4] [] [] t71416 = true := by
  dsimp only [t71416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109313_ok,t109314_ok,t109315_ok,t109316_ok]
  decide +kernel
def t71415 : CertTree := (.conflictDup 0 3 4 6)
theorem t71415_ok : checkTreeNode 12 85 10 [2,1,9,8,7,5,0,0,6,0,4] [] [] t71415 = true := by
  decide +kernel
def t71414 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71414_ok : checkTreeNode 12 85 10 [2,1,0,8,7,5,0,0,6,0,4] [9] [] t71414 = true := by
  decide +kernel
def t71413 : CertTree := (.branch false t109309 [(2,t109310),(4,t109311),(6,t109312)])
theorem t71413_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,9,6,8,4] [] [] t71413 = true := by
  dsimp only [t71413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109309_ok,t109310_ok,t109311_ok,t109312_ok]
  decide +kernel
def t71412 : CertTree := (.conflictDup 5 7 8 10)
theorem t71412_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,0,6,8,4] [] [] t71412 = true := by
  decide +kernel
def t71411 : CertTree := (.conflictDup 4 6 8 10)
theorem t71411_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,0,6,8,4] [] [] t71411 = true := by
  decide +kernel
def t71410 : CertTree := (.conflictDup 0 3 9 11)
theorem t71410_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,0,6,8,4] [] [] t71410 = true := by
  decide +kernel
def t71409 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t71409_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,0,6,8,4] [9] [] t71409 = true := by
  decide +kernel
def t71408 : CertTree := (.branch false t109305 [(2,t109306),(4,t109307),(6,t109308)])
theorem t71408_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,6,9,4] [] [] t71408 = true := by
  dsimp only [t71408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109305_ok,t109306_ok,t109307_ok,t109308_ok]
  decide +kernel
def t71407 : CertTree := (.conflictDup 5 7 7 9)
theorem t71407_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,9,8,6,0,4] [] [] t71407 = true := by
  decide +kernel
def t71406 : CertTree := (.conflictDup 4 6 7 9)
theorem t71406_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,0,8,6,0,4] [] [] t71406 = true := by
  decide +kernel
def t71405 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t71405_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,0,8,6,0,4] [] [] t71405 = true := by
  decide +kernel
def t71404 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t71404_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,0,8,6,0,4] [9] [] t71404 = true := by
  decide +kernel
def t71403 : CertTree := (.conflictDup 5 7 9 11)
theorem t71403_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,6,9,4] [] [] t71403 = true := by
  decide +kernel
def t71402 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71402_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,9,6,0,4] [] [] t71402 = true := by
  decide +kernel
def t71401 : CertTree := (.branch false t109301 [(2,t109302),(7,t109303),(9,t109304)])
theorem t71401_ok : checkTreeNode 12 85 10 [2,1,0,7,9,5,8,0,6,0,4] [] [] t71401 = true := by
  dsimp only [t71401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109301_ok,t109302_ok,t109303_ok,t109304_ok]
  decide +kernel
def t71400 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71400_ok : checkTreeNode 12 85 10 [2,1,9,7,0,5,8,0,6,0,4] [] [] t71400 = true := by
  decide +kernel
def t71399 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71399_ok : checkTreeNode 12 85 10 [2,1,0,7,0,5,8,0,6,0,4] [9] [] t71399 = true := by
  decide +kernel
def t71398 : CertTree := (.conflictDup 4 6 9 11)
theorem t71398_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,6,9,4] [] [] t71398 = true := by
  decide +kernel
def t71397 : CertTree := (.conflictDup 3 5 7 9)
theorem t71397_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,9,6,0,4] [] [] t71397 = true := by
  decide +kernel
def t71396 : CertTree := (.branch false t109297 [(2,t109298),(7,t109299),(9,t109300)])
theorem t71396_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,9,0,6,0,4] [] [] t71396 = true := by
  dsimp only [t71396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109297_ok,t109298_ok,t109299_ok,t109300_ok]
  decide +kernel
def t71395 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t71395_ok : checkTreeNode 12 85 10 [2,1,9,7,8,5,0,0,6,0,4] [] [] t71395 = true := by
  decide +kernel
def t71394 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t71394_ok : checkTreeNode 12 85 10 [2,1,0,7,8,5,0,0,6,0,4] [9] [] t71394 = true := by
  decide +kernel
def t38373 : CertTree := (.branch false t71454 [(2,t71455),(3,t71456),(4,t71457),(6,t71458)])
theorem t38373_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,8,6,7,4] [] [] t38373 = true := by
  dsimp only [t38373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71454_ok,t71455_ok,t71456_ok,t71457_ok,t71458_ok]
  decide +kernel
def t38372 : CertTree := (.conflictDup 5 7 8 10)
theorem t38372_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,0,6,7,4] [] [] t38372 = true := by
  decide +kernel
def t38371 : CertTree := (.conflictDup 4 6 8 10)
theorem t38371_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,0,6,7,4] [] [] t38371 = true := by
  decide +kernel
def t38370 : CertTree := (.branch false t71449 [(2,t71450),(4,t71451),(6,t71452),(7,t71453)])
theorem t38370_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,0,6,7,4] [] [] t38370 = true := by
  dsimp only [t38370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71449_ok,t71450_ok,t71451_ok,t71452_ok,t71453_ok]
  decide +kernel
def t38369 : CertTree := (.conflictDup 0 3 9 11)
theorem t38369_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,0,6,7,4] [] [] t38369 = true := by
  decide +kernel
def t38368 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38368_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,0,6,7,4] [8] [] t38368 = true := by
  decide +kernel
def t38367 : CertTree := (.branch false t71444 [(2,t71445),(3,t71446),(4,t71447),(6,t71448)])
theorem t38367_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,6,8,4] [] [] t38367 = true := by
  dsimp only [t38367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71444_ok,t71445_ok,t71446_ok,t71447_ok,t71448_ok]
  decide +kernel
def t38366 : CertTree := (.conflictDup 5 7 7 9)
theorem t38366_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,7,6,0,4] [] [] t38366 = true := by
  decide +kernel
def t38365 : CertTree := (.conflictDup 4 6 7 9)
theorem t38365_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,7,6,0,4] [] [] t38365 = true := by
  decide +kernel
def t38364 : CertTree := (.branch false t71439 [(2,t71440),(4,t71441),(6,t71442),(9,t71443)])
theorem t38364_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,7,6,0,4] [] [] t38364 = true := by
  dsimp only [t38364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71439_ok,t71440_ok,t71441_ok,t71442_ok,t71443_ok]
  decide +kernel
def t38363 : CertTree := (.dual 10003 [(1053,p 0x172d4916a41324e61e68a41852082102),(526,p 0xb94a4911ce61a2108),(526,p 0x5a941ce71a2108),(527,p 0x5a941ce7162108)] [])
theorem t38363_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,7,6,0,4] [] [] t38363 = true := by
  decide +kernel
def t38362 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t38362_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,7,6,0,4] [8] [] t38362 = true := by
  decide +kernel
def t38361 : CertTree := (.conflictDup 5 7 9 11)
theorem t38361_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,6,8,4] [] [] t38361 = true := by
  decide +kernel
def t38360 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38360_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,8,6,0,4] [] [] t38360 = true := by
  decide +kernel
def t38359 : CertTree := (.branch false t71434 [(2,t71435),(3,t71436),(7,t71437),(9,t71438)])
theorem t38359_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,7,0,6,0,4] [] [] t38359 = true := by
  dsimp only [t38359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71434_ok,t71435_ok,t71436_ok,t71437_ok,t71438_ok]
  decide +kernel
def t38358 : CertTree := (.branch false t71429 [(2,t71430),(4,t71431),(7,t71432),(9,t71433)])
theorem t38358_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,7,0,6,0,4] [] [] t38358 = true := by
  dsimp only [t38358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71429_ok,t71430_ok,t71431_ok,t71432_ok,t71433_ok]
  decide +kernel
def t38357 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t38357_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,7,0,6,0,4] [] [] t38357 = true := by
  decide +kernel
def t38356 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38356_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,7,0,6,0,4] [8] [] t38356 = true := by
  decide +kernel
def t38355 : CertTree := (.conflictDup 4 6 9 11)
theorem t38355_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,6,8,4] [] [] t38355 = true := by
  decide +kernel
def t38354 : CertTree := (.branch false t71424 [(2,t71425),(3,t71426),(6,t71427),(9,t71428)])
theorem t38354_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,8,6,0,4] [] [] t38354 = true := by
  dsimp only [t38354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71424_ok,t71425_ok,t71426_ok,t71427_ok,t71428_ok]
  decide +kernel
def t38353 : CertTree := (.branch false t71419 [(2,t71420),(3,t71421),(7,t71422),(9,t71423)])
theorem t38353_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,8,0,6,0,4] [] [] t38353 = true := by
  dsimp only [t38353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71419_ok,t71420_ok,t71421_ok,t71422_ok,t71423_ok]
  decide +kernel
def t38352 : CertTree := (.branch false t71414 [(2,t71415),(6,t71416),(7,t71417),(9,t71418)])
theorem t38352_ok : checkTreeNode 12 85 9 [2,1,0,8,7,5,0,0,6,0,4] [] [] t38352 = true := by
  dsimp only [t38352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71414_ok,t71415_ok,t71416_ok,t71417_ok,t71418_ok]
  decide +kernel
def t38351 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t38351_ok : checkTreeNode 12 85 9 [2,1,8,0,7,5,0,0,6,0,4] [] [] t38351 = true := by
  decide +kernel
def t38350 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t38350_ok : checkTreeNode 12 85 9 [2,1,0,0,7,5,0,0,6,0,4] [8] [] t38350 = true := by
  decide +kernel
def t38349 : CertTree := (.branch false t71409 [(2,t71410),(4,t71411),(6,t71412),(7,t71413)])
theorem t38349_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,6,8,4] [] [] t38349 = true := by
  dsimp only [t38349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71409_ok,t71410_ok,t71411_ok,t71412_ok,t71413_ok]
  decide +kernel
def t38348 : CertTree := (.branch false t71404 [(2,t71405),(4,t71406),(6,t71407),(9,t71408)])
theorem t38348_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,8,6,0,4] [] [] t38348 = true := by
  dsimp only [t38348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71404_ok,t71405_ok,t71406_ok,t71407_ok,t71408_ok]
  decide +kernel
def t38347 : CertTree := (.branch false t71399 [(2,t71400),(4,t71401),(7,t71402),(9,t71403)])
theorem t38347_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,8,0,6,0,4] [] [] t38347 = true := by
  dsimp only [t38347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71399_ok,t71400_ok,t71401_ok,t71402_ok,t71403_ok]
  decide +kernel
def t38346 : CertTree := (.branch false t71394 [(2,t71395),(6,t71396),(7,t71397),(9,t71398)])
theorem t38346_ok : checkTreeNode 12 85 9 [2,1,0,7,8,5,0,0,6,0,4] [] [] t38346 = true := by
  dsimp only [t38346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71394_ok,t71395_ok,t71396_ok,t71397_ok,t71398_ok]
  decide +kernel
def t38345 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t38345_ok : checkTreeNode 12 85 9 [2,1,8,7,0,5,0,0,6,0,4] [] [] t38345 = true := by
  decide +kernel
def t38344 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t38344_ok : checkTreeNode 12 85 9 [2,1,0,7,0,5,0,0,6,0,4] [8] [] t38344 = true := by
  decide +kernel
def t19161 : CertTree := (.branch false t38368 [(2,t38369),(3,t38370),(4,t38371),(6,t38372),(7,t38373)])
theorem t19161_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,6,7,4] [] [] t19161 = true := by
  dsimp only [t19161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38368_ok,t38369_ok,t38370_ok,t38371_ok,t38372_ok,t38373_ok]
  decide +kernel
def t19160 : CertTree := (.branch false t38362 [(2,t38363),(3,t38364),(4,t38365),(6,t38366),(9,t38367)])
theorem t19160_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,7,6,0,4] [] [] t19160 = true := by
  dsimp only [t19160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38362_ok,t38363_ok,t38364_ok,t38365_ok,t38366_ok,t38367_ok]
  decide +kernel
def t19159 : CertTree := (.branch false t38356 [(2,t38357),(3,t38358),(4,t38359),(7,t38360),(9,t38361)])
theorem t19159_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,0,6,0,4] [] [] t19159 = true := by
  dsimp only [t19159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38356_ok,t38357_ok,t38358_ok,t38359_ok,t38360_ok,t38361_ok]
  decide +kernel
def t19158 : CertTree := (.branch false t38350 [(2,t38351),(3,t38352),(6,t38353),(7,t38354),(9,t38355)])
theorem t19158_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,0,6,0,4] [] [] t19158 = true := by
  dsimp only [t19158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38350_ok,t38351_ok,t38352_ok,t38353_ok,t38354_ok,t38355_ok]
  decide +kernel
def t19157 : CertTree := (.branch false t38344 [(2,t38345),(4,t38346),(6,t38347),(7,t38348),(9,t38349)])
theorem t19157_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,0,6,0,4] [] [] t19157 = true := by
  dsimp only [t19157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38344_ok,t38345_ok,t38346_ok,t38347_ok,t38348_ok,t38349_ok]
  decide +kernel
def t19156 : CertTree := (.dual 9999 [(236,p 0x2e5a925d324e62268c41862082902),(236,p 0x2e5a925d324e61e68a41852082902),(473,p 0x2e5a924d320e61e58841842082102),(315,p 0x2e5a924d11ce61a58841842082102),(1338,p 0x2e52924cf1ce61a2108)] [])
theorem t19156_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,0,6,0,4] [] [] t19156 = true := by
  decide +kernel
def t19155 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19155_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,6,0,4] [7] [] t19155 = true := by
  decide +kernel
def t8869 : CertTree := (.dual 10000 [(370,p 0x5d754941c89e68a41852082102),(371,p 0x5d74c941c79e58a41852082102),(864,p 0x5d74c941c79e58841842082102),(123,p 0x5d344841c7962108),(1235,p 0x174d121071e294a),(123,p 0x5d321081a294a),(124,p 0x5494a4294a),(123,p 0xa528294a)] [])
theorem t8869_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,5,0,0,0,4] [] [] t8869 = true := by
  decide +kernel
def t8868 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t8868_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,0,0,4] [6] [] t8868 = true := by
  decide +kernel
def t8866 : CertTree := (.branch false t19155 [(2,t19156),(3,t19157),(4,t19158),(6,t19159),(7,t19160),(9,t19161)])
theorem t8866_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,6,0,4] [] [] t8866 = true := by
  dsimp only [t8866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19155_ok,t19156_ok,t19157_ok,t19158_ok,t19159_ok,t19160_ok,t19161_ok]
  decide +kernel
end Pure12L85
