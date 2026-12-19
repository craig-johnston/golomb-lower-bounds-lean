import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208459 : CertTree := (.conflictDup 4 7 7 9)
theorem t208459_ok : checkTreeNode 12 85 16 [1,3,0,9,12,2,8,15,7,6,5] [] [] t208459 = true := by
  decide +kernel
def t208458 : CertTree := (.conflictDup 1 3 8 11)
theorem t208458_ok : checkTreeNode 12 85 16 [1,3,15,9,12,2,8,0,7,6,5] [] [] t208458 = true := by
  decide +kernel
def t208457 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208457_ok : checkTreeNode 12 85 16 [1,3,0,9,12,2,8,0,7,6,5] [15] [] t208457 = true := by
  decide +kernel
def t202332 : CertTree := (.branch false t208457 [(2,t208458),(7,t208459)])
theorem t202332_ok : checkTreeNode 12 85 15 [1,3,0,9,12,2,8,0,7,6,5] [] [] t202332 = true := by
  dsimp only [t202332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208457_ok,t208458_ok,t208459_ok]
  decide +kernel
def t188434 : CertTree := (.advance 4 6 t202332)
theorem t188434_ok : checkTreeNode 12 85 14 [1,3,0,9,12,2,8,0,7,6,5] [] [] t188434 = true := by
  dsimp only [t188434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202332_ok]
  decide +kernel
def t188433 : CertTree := (.conflictDup 2 4 5 8)
theorem t188433_ok : checkTreeNode 12 85 14 [1,3,12,10,0,2,7,13,8,6,5] [] [] t188433 = true := by
  decide +kernel
def t188432 : CertTree := (.conflictDup 2 4 4 7)
theorem t188432_ok : checkTreeNode 12 85 14 [1,3,12,10,13,2,7,0,8,6,5] [] [] t188432 = true := by
  decide +kernel
def t188431 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188431_ok : checkTreeNode 12 85 14 [1,3,12,10,0,2,7,0,8,6,5] [13] [] t188431 = true := by
  decide +kernel
def t188430 : CertTree := (.conflictDup 3 6 8 11)
theorem t188430_ok : checkTreeNode 12 85 14 [1,3,0,8,13,2,7,10,12,6,5] [] [] t188430 = true := by
  decide +kernel
def t188429 : CertTree := (.conflictDup 0 3 6 8)
theorem t188429_ok : checkTreeNode 12 85 14 [1,3,13,8,0,2,7,10,12,6,5] [] [] t188429 = true := by
  decide +kernel
def t188428 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188428_ok : checkTreeNode 12 85 14 [1,3,0,8,0,2,7,10,12,6,5] [13] [] t188428 = true := by
  decide +kernel
def t188427 : CertTree := (.conflictDup 5 8 8 11)
theorem t188427_ok : checkTreeNode 12 85 14 [1,3,0,10,7,2,13,8,12,6,5] [] [] t188427 = true := by
  decide +kernel
def t188426 : CertTree := (.conflictDup 2 4 8 11)
theorem t188426_ok : checkTreeNode 12 85 14 [1,3,13,10,7,2,0,8,12,6,5] [] [] t188426 = true := by
  decide +kernel
def t188425 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188425_ok : checkTreeNode 12 85 14 [1,3,0,10,7,2,0,8,12,6,5] [13] [] t188425 = true := by
  decide +kernel
def t188424 : CertTree := (.conflictDup 4 7 7 9)
theorem t188424_ok : checkTreeNode 12 85 14 [1,3,0,8,7,2,13,12,10,6,5] [] [] t188424 = true := by
  decide +kernel
def t188423 : CertTree := (.conflictDup 2 4 8 11)
theorem t188423_ok : checkTreeNode 12 85 14 [1,3,13,8,7,2,0,12,10,6,5] [] [] t188423 = true := by
  decide +kernel
def t188422 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188422_ok : checkTreeNode 12 85 14 [1,3,0,8,7,2,0,12,10,6,5] [13] [] t188422 = true := by
  decide +kernel
def t188421 : CertTree := (.conflictDup 4 7 7 9)
theorem t188421_ok : checkTreeNode 12 85 14 [1,3,0,7,12,2,8,13,9,6,5] [] [] t188421 = true := by
  decide +kernel
def t188420 : CertTree := (.conflictDup 2 4 8 11)
theorem t188420_ok : checkTreeNode 12 85 14 [1,3,13,7,12,2,8,0,9,6,5] [] [] t188420 = true := by
  decide +kernel
def t188419 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188419_ok : checkTreeNode 12 85 14 [1,3,0,7,12,2,8,0,9,6,5] [13] [] t188419 = true := by
  decide +kernel
def t188418 : CertTree := (.conflictDup 4 7 8 11)
theorem t188418_ok : checkTreeNode 12 85 14 [1,3,0,7,13,2,8,9,12,6,5] [] [] t188418 = true := by
  decide +kernel
def t188417 : CertTree := (.conflictDup 1 4 8 11)
theorem t188417_ok : checkTreeNode 12 85 14 [1,3,13,7,0,2,8,9,12,6,5] [] [] t188417 = true := by
  decide +kernel
def t188416 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188416_ok : checkTreeNode 12 85 14 [1,3,0,7,0,2,8,9,12,6,5] [13] [] t188416 = true := by
  decide +kernel
def t161424 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t161424_ok : checkTreeNode 12 85 13 [1,3,0,9,0,2,8,12,7,6,5] [] [] t161424 = true := by
  decide +kernel
def t161423 : CertTree := (.advance 8 10 t188434)
theorem t161423_ok : checkTreeNode 12 85 13 [1,3,0,9,12,2,8,0,7,6,5] [] [] t161423 = true := by
  dsimp only [t161423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188434_ok]
  decide +kernel
def t161422 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e3148),(1428,p 0x8420314a)] [])
theorem t161422_ok : checkTreeNode 12 85 13 [1,3,12,9,0,2,8,0,7,6,5] [] [] t161422 = true := by
  decide +kernel
def t161421 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161421_ok : checkTreeNode 12 85 13 [1,3,0,9,0,2,8,0,7,6,5] [12] [] t161421 = true := by
  decide +kernel
def t161420 : CertTree := (.conflictDup 4 7 7 10)
theorem t161420_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,12,9,7,6,5] [] [] t161420 = true := by
  decide +kernel
def t161419 : CertTree := (.conflictDup 3 6 7 10)
theorem t161419_ok : checkTreeNode 12 85 13 [1,3,0,12,8,2,0,9,7,6,5] [] [] t161419 = true := by
  decide +kernel
def t161418 : CertTree := (.conflictDup 0 3 7 9)
theorem t161418_ok : checkTreeNode 12 85 13 [1,3,12,0,8,2,0,9,7,6,5] [] [] t161418 = true := by
  decide +kernel
def t161417 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161417_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,0,9,7,6,5] [12] [] t161417 = true := by
  decide +kernel
def t161416 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t161416_ok : checkTreeNode 12 85 13 [1,3,0,9,0,2,8,7,12,6,5] [] [] t161416 = true := by
  decide +kernel
def t161415 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161415_ok : checkTreeNode 12 85 13 [1,3,0,9,12,2,8,7,0,6,5] [] [] t161415 = true := by
  decide +kernel
def t161414 : CertTree := (.conflictDup 1 3 6 8)
theorem t161414_ok : checkTreeNode 12 85 13 [1,3,12,9,0,2,8,7,0,6,5] [] [] t161414 = true := by
  decide +kernel
def t161413 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161413_ok : checkTreeNode 12 85 13 [1,3,0,9,0,2,8,7,0,6,5] [12] [] t161413 = true := by
  decide +kernel
def t161412 : CertTree := (.conflictDup 4 7 7 10)
theorem t161412_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,12,7,9,6,5] [] [] t161412 = true := by
  decide +kernel
def t161411 : CertTree := (.conflictDup 3 5 8 11)
theorem t161411_ok : checkTreeNode 12 85 13 [1,3,0,12,8,2,0,7,9,6,5] [] [] t161411 = true := by
  decide +kernel
def t161410 : CertTree := (.conflictDup 1 3 8 10)
theorem t161410_ok : checkTreeNode 12 85 13 [1,3,12,0,8,2,0,7,9,6,5] [] [] t161410 = true := by
  decide +kernel
def t161409 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161409_ok : checkTreeNode 12 85 13 [1,3,0,0,8,2,0,7,9,6,5] [12] [] t161409 = true := by
  decide +kernel
def t161408 : CertTree := (.conflictDup 3 6 7 9)
theorem t161408_ok : checkTreeNode 12 85 13 [1,3,0,9,8,2,0,7,12,6,5] [] [] t161408 = true := by
  decide +kernel
def t161407 : CertTree := (.conflictDup 3 6 6 8)
theorem t161407_ok : checkTreeNode 12 85 13 [1,3,0,9,8,2,12,7,0,6,5] [] [] t161407 = true := by
  decide +kernel
def t161406 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161406_ok : checkTreeNode 12 85 13 [1,3,12,9,8,2,0,7,0,6,5] [] [] t161406 = true := by
  decide +kernel
def t161405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161405_ok : checkTreeNode 12 85 13 [1,3,0,9,8,2,0,7,0,6,5] [12] [] t161405 = true := by
  decide +kernel
def t161404 : CertTree := (.conflictDup 6 8 8 11)
theorem t161404_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,12,8,6,5] [] [] t161404 = true := by
  decide +kernel
def t161403 : CertTree := (.conflictDup 4 6 8 10)
theorem t161403_ok : checkTreeNode 12 85 13 [1,3,0,10,12,2,7,0,8,6,5] [] [] t161403 = true := by
  decide +kernel
def t161402 : CertTree := (.branch false t188431 [(4,t188432),(7,t188433)])
theorem t161402_ok : checkTreeNode 12 85 13 [1,3,12,10,0,2,7,0,8,6,5] [] [] t161402 = true := by
  dsimp only [t161402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188431_ok,t188432_ok,t188433_ok]
  decide +kernel
def t161401 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161401_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,0,8,6,5] [12] [] t161401 = true := by
  decide +kernel
def t161400 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t161400_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,8,12,6,5] [] [] t161400 = true := by
  decide +kernel
def t161399 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161399_ok : checkTreeNode 12 85 13 [1,3,0,10,12,2,7,8,0,6,5] [] [] t161399 = true := by
  decide +kernel
def t161398 : CertTree := (.conflictDup 1 3 6 8)
theorem t161398_ok : checkTreeNode 12 85 13 [1,3,12,10,0,2,7,8,0,6,5] [] [] t161398 = true := by
  decide +kernel
def t161397 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161397_ok : checkTreeNode 12 85 13 [1,3,0,10,0,2,7,8,0,6,5] [12] [] t161397 = true := by
  decide +kernel
def t161396 : CertTree := (.conflictDup 5 8 8 11)
theorem t161396_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,12,10,6,5] [] [] t161396 = true := by
  decide +kernel
def t161395 : CertTree := (.conflictDup 4 7 8 11)
theorem t161395_ok : checkTreeNode 12 85 13 [1,3,0,8,12,2,7,0,10,6,5] [] [] t161395 = true := by
  decide +kernel
def t161394 : CertTree := (.conflictDup 0 3 8 10)
theorem t161394_ok : checkTreeNode 12 85 13 [1,3,12,8,0,2,7,0,10,6,5] [] [] t161394 = true := by
  decide +kernel
def t161393 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161393_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,0,10,6,5] [12] [] t161393 = true := by
  decide +kernel
def t161392 : CertTree := (.branch false t188428 [(2,t188429),(4,t188430)])
theorem t161392_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,10,12,6,5] [] [] t161392 = true := by
  dsimp only [t161392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188428_ok,t188429_ok,t188430_ok]
  decide +kernel
def t161391 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161391_ok : checkTreeNode 12 85 13 [1,3,0,8,12,2,7,10,0,6,5] [] [] t161391 = true := by
  decide +kernel
def t161390 : CertTree := (.dual 5 [(1,p 0x1725281e3148),(1,p 0x4a52)] [])
theorem t161390_ok : checkTreeNode 12 85 13 [1,3,12,8,0,2,7,10,0,6,5] [] [] t161390 = true := by
  decide +kernel
def t161389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161389_ok : checkTreeNode 12 85 13 [1,3,0,8,0,2,7,10,0,6,5] [12] [] t161389 = true := by
  decide +kernel
def t161388 : CertTree := (.conflictDup 5 7 8 10)
theorem t161388_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,12,10,8,6,5] [] [] t161388 = true := by
  decide +kernel
def t161387 : CertTree := (.conflictDup 3 5 8 11)
theorem t161387_ok : checkTreeNode 12 85 13 [1,3,0,12,7,2,0,10,8,6,5] [] [] t161387 = true := by
  decide +kernel
def t161386 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t161386_ok : checkTreeNode 12 85 13 [1,3,12,0,7,2,0,10,8,6,5] [] [] t161386 = true := by
  decide +kernel
def t161385 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161385_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,0,10,8,6,5] [12] [] t161385 = true := by
  decide +kernel
def t161384 : CertTree := (.conflictDup 4 7 8 11)
theorem t161384_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,12,8,10,6,5] [] [] t161384 = true := by
  decide +kernel
def t161383 : CertTree := (.conflictDup 3 6 8 11)
theorem t161383_ok : checkTreeNode 12 85 13 [1,3,0,12,7,2,0,8,10,6,5] [] [] t161383 = true := by
  decide +kernel
def t161382 : CertTree := (.conflictDup 0 3 8 10)
theorem t161382_ok : checkTreeNode 12 85 13 [1,3,12,0,7,2,0,8,10,6,5] [] [] t161382 = true := by
  decide +kernel
def t161381 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161381_ok : checkTreeNode 12 85 13 [1,3,0,0,7,2,0,8,10,6,5] [12] [] t161381 = true := by
  decide +kernel
def t161380 : CertTree := (.branch false t188425 [(2,t188426),(6,t188427)])
theorem t161380_ok : checkTreeNode 12 85 13 [1,3,0,10,7,2,0,8,12,6,5] [] [] t161380 = true := by
  dsimp only [t161380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188425_ok,t188426_ok,t188427_ok]
  decide +kernel
def t161379 : CertTree := (.dual 9996 [(500,p 0x172d2816938a4984a4a34618830c2),(333,p 0xb96940949c4a4c34618830c2)] [])
theorem t161379_ok : checkTreeNode 12 85 13 [1,3,0,10,7,2,12,8,0,6,5] [] [] t161379 = true := by
  decide +kernel
def t161378 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161378_ok : checkTreeNode 12 85 13 [1,3,12,10,7,2,0,8,0,6,5] [] [] t161378 = true := by
  decide +kernel
def t161377 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161377_ok : checkTreeNode 12 85 13 [1,3,0,10,7,2,0,8,0,6,5] [12] [] t161377 = true := by
  decide +kernel
def t161376 : CertTree := (.branch false t188422 [(2,t188423),(6,t188424)])
theorem t161376_ok : checkTreeNode 12 85 13 [1,3,0,8,7,2,0,12,10,6,5] [] [] t161376 = true := by
  dsimp only [t161376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188422_ok,t188423_ok,t188424_ok]
  decide +kernel
def t161375 : CertTree := (.conflictDup 4 7 8 11)
theorem t161375_ok : checkTreeNode 12 85 13 [1,3,0,8,7,2,12,0,10,6,5] [] [] t161375 = true := by
  decide +kernel
def t161374 : CertTree := (.conflictDup 0 3 8 10)
theorem t161374_ok : checkTreeNode 12 85 13 [1,3,12,8,7,2,0,0,10,6,5] [] [] t161374 = true := by
  decide +kernel
def t161373 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t161373_ok : checkTreeNode 12 85 13 [1,3,0,8,7,2,0,0,10,6,5] [12] [] t161373 = true := by
  decide +kernel
def t161372 : CertTree := (.conflictDup 6 8 8 11)
theorem t161372_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,12,9,6,5] [] [] t161372 = true := by
  decide +kernel
def t161371 : CertTree := (.branch false t188419 [(2,t188420),(7,t188421)])
theorem t161371_ok : checkTreeNode 12 85 13 [1,3,0,7,12,2,8,0,9,6,5] [] [] t161371 = true := by
  dsimp only [t161371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188419_ok,t188420_ok,t188421_ok]
  decide +kernel
def t161370 : CertTree := (.conflictDup 1 3 8 10)
theorem t161370_ok : checkTreeNode 12 85 13 [1,3,12,7,0,2,8,0,9,6,5] [] [] t161370 = true := by
  decide +kernel
def t161369 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161369_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,0,9,6,5] [12] [] t161369 = true := by
  decide +kernel
def t161368 : CertTree := (.branch false t188416 [(2,t188417),(4,t188418)])
theorem t161368_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,9,12,6,5] [] [] t161368 = true := by
  dsimp only [t161368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188416_ok,t188417_ok,t188418_ok]
  decide +kernel
def t161367 : CertTree := (.conflictDup 3 5 5 8)
theorem t161367_ok : checkTreeNode 12 85 13 [1,3,0,7,12,2,8,9,0,6,5] [] [] t161367 = true := by
  decide +kernel
def t161366 : CertTree := (.conflictDup 2 4 5 8)
theorem t161366_ok : checkTreeNode 12 85 13 [1,3,12,7,0,2,8,9,0,6,5] [] [] t161366 = true := by
  decide +kernel
def t161365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161365_ok : checkTreeNode 12 85 13 [1,3,0,7,0,2,8,9,0,6,5] [12] [] t161365 = true := by
  decide +kernel
def t123178 : CertTree := (.branch false t161421 [(2,t161422),(4,t161423),(7,t161424)])
theorem t123178_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,0,7,6,5] [] [] t123178 = true := by
  dsimp only [t123178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161421_ok,t161422_ok,t161423_ok,t161424_ok]
  decide +kernel
def t123177 : CertTree := (.branch false t161417 [(2,t161418),(3,t161419),(6,t161420)])
theorem t123177_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,9,7,6,5] [] [] t123177 = true := by
  dsimp only [t123177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161417_ok,t161418_ok,t161419_ok,t161420_ok]
  decide +kernel
def t123176 : CertTree := (.branch false t161413 [(2,t161414),(4,t161415),(8,t161416)])
theorem t123176_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,8,7,0,6,5] [] [] t123176 = true := by
  dsimp only [t123176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161413_ok,t161414_ok,t161415_ok,t161416_ok]
  decide +kernel
def t123175 : CertTree := (.branch false t161409 [(2,t161410),(3,t161411),(6,t161412)])
theorem t123175_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,7,9,6,5] [] [] t123175 = true := by
  dsimp only [t123175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161409_ok,t161410_ok,t161411_ok,t161412_ok]
  decide +kernel
def t123174 : CertTree := (.branch false t161405 [(2,t161406),(6,t161407),(8,t161408)])
theorem t123174_ok : checkTreeNode 12 85 12 [1,3,0,9,8,2,0,7,0,6,5] [] [] t123174 = true := by
  dsimp only [t123174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161405_ok,t161406_ok,t161407_ok,t161408_ok]
  decide +kernel
def t123173 : CertTree := (.branch false t161401 [(2,t161402),(4,t161403),(7,t161404)])
theorem t123173_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,7,0,8,6,5] [] [] t123173 = true := by
  dsimp only [t123173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161401_ok,t161402_ok,t161403_ok,t161404_ok]
  decide +kernel
def t123172 : CertTree := (.branch false t161397 [(2,t161398),(4,t161399),(8,t161400)])
theorem t123172_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,7,8,0,6,5] [] [] t123172 = true := by
  dsimp only [t123172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161397_ok,t161398_ok,t161399_ok,t161400_ok]
  decide +kernel
def t123171 : CertTree := (.branch false t161393 [(2,t161394),(4,t161395),(7,t161396)])
theorem t123171_ok : checkTreeNode 12 85 12 [1,3,0,8,0,2,7,0,10,6,5] [] [] t123171 = true := by
  dsimp only [t123171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161393_ok,t161394_ok,t161395_ok,t161396_ok]
  decide +kernel
def t123170 : CertTree := (.branch false t161389 [(2,t161390),(4,t161391),(8,t161392)])
theorem t123170_ok : checkTreeNode 12 85 12 [1,3,0,8,0,2,7,10,0,6,5] [] [] t123170 = true := by
  dsimp only [t123170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161389_ok,t161390_ok,t161391_ok,t161392_ok]
  decide +kernel
def t123169 : CertTree := (.branch false t161385 [(2,t161386),(3,t161387),(6,t161388)])
theorem t123169_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,0,10,8,6,5] [] [] t123169 = true := by
  dsimp only [t123169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161385_ok,t161386_ok,t161387_ok,t161388_ok]
  decide +kernel
def t123168 : CertTree := (.branch false t161381 [(2,t161382),(3,t161383),(6,t161384)])
theorem t123168_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,0,8,10,6,5] [] [] t123168 = true := by
  dsimp only [t123168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161381_ok,t161382_ok,t161383_ok,t161384_ok]
  decide +kernel
def t123167 : CertTree := (.branch false t161377 [(2,t161378),(6,t161379),(8,t161380)])
theorem t123167_ok : checkTreeNode 12 85 12 [1,3,0,10,7,2,0,8,0,6,5] [] [] t123167 = true := by
  dsimp only [t123167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161377_ok,t161378_ok,t161379_ok,t161380_ok]
  decide +kernel
def t123166 : CertTree := (.branch false t161373 [(2,t161374),(6,t161375),(7,t161376)])
theorem t123166_ok : checkTreeNode 12 85 12 [1,3,0,8,7,2,0,0,10,6,5] [] [] t123166 = true := by
  dsimp only [t123166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161373_ok,t161374_ok,t161375_ok,t161376_ok]
  decide +kernel
def t123165 : CertTree := (.branch false t161369 [(2,t161370),(4,t161371),(7,t161372)])
theorem t123165_ok : checkTreeNode 12 85 12 [1,3,0,7,0,2,8,0,9,6,5] [] [] t123165 = true := by
  dsimp only [t123165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161369_ok,t161370_ok,t161371_ok,t161372_ok]
  decide +kernel
def t123164 : CertTree := (.branch false t161365 [(2,t161366),(4,t161367),(8,t161368)])
theorem t123164_ok : checkTreeNode 12 85 12 [1,3,0,7,0,2,8,9,0,6,5] [] [] t123164 = true := by
  dsimp only [t123164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161365_ok,t161366_ok,t161367_ok,t161368_ok]
  decide +kernel
def t86232 : CertTree := (.conflictDup 6 8 8 11)
theorem t86232_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,10,8,7,6,5] [] [] t86232 = true := by
  decide +kernel
def t86231 : CertTree := (.conflictDup 3 6 7 10)
theorem t86231_ok : checkTreeNode 12 85 11 [1,3,0,9,10,2,0,8,7,6,5] [] [] t86231 = true := by
  decide +kernel
def t86230 : CertTree := (.conflictDup 1 3 8 10)
theorem t86230_ok : checkTreeNode 12 85 11 [1,3,10,9,0,2,0,8,7,6,5] [] [] t86230 = true := by
  decide +kernel
def t86229 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86229_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,0,8,7,6,5] [10] [] t86229 = true := by
  decide +kernel
def t86228 : CertTree := (.advance 9 11 t123178)
theorem t86228_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,8,0,7,6,5] [] [] t86228 = true := by
  dsimp only [t86228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123178_ok]
  decide +kernel
def t86227 : CertTree := (.advance 9 11 t123177)
theorem t86227_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,9,7,6,5] [] [] t86227 = true := by
  dsimp only [t86227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123177_ok]
  decide +kernel
def t86226 : CertTree := (.dual 10003 [(323,p 0x2641483c618830c2),(967,p 0x1e314824418820c2)] [])
theorem t86226_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,10,9,7,6,5] [] [] t86226 = true := by
  decide +kernel
def t86225 : CertTree := (.conflictDup 3 5 8 11)
theorem t86225_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,0,9,7,6,5] [] [] t86225 = true := by
  decide +kernel
def t86224 : CertTree := (.conflictDup 2 4 8 11)
theorem t86224_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,0,9,7,6,5] [] [] t86224 = true := by
  decide +kernel
def t86223 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86223_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,0,9,7,6,5] [10] [] t86223 = true := by
  decide +kernel
def t86222 : CertTree := (.conflictDup 5 8 8 11)
theorem t86222_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,10,7,8,6,5] [] [] t86222 = true := by
  decide +kernel
def t86221 : CertTree := (.conflictDup 3 5 8 11)
theorem t86221_ok : checkTreeNode 12 85 11 [1,3,0,9,10,2,0,7,8,6,5] [] [] t86221 = true := by
  decide +kernel
def t86220 : CertTree := (.conflictDup 2 4 8 11)
theorem t86220_ok : checkTreeNode 12 85 11 [1,3,10,9,0,2,0,7,8,6,5] [] [] t86220 = true := by
  decide +kernel
def t86219 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86219_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,0,7,8,6,5] [10] [] t86219 = true := by
  decide +kernel
def t86218 : CertTree := (.advance 9 11 t123176)
theorem t86218_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,8,7,0,6,5] [] [] t86218 = true := by
  dsimp only [t86218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123176_ok]
  decide +kernel
def t86217 : CertTree := (.advance 9 11 t123175)
theorem t86217_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,7,9,6,5] [] [] t86217 = true := by
  dsimp only [t86217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123175_ok]
  decide +kernel
def t86216 : CertTree := (.advance 9 11 t123174)
theorem t86216_ok : checkTreeNode 12 85 11 [1,3,0,9,8,2,0,7,0,6,5] [] [] t86216 = true := by
  dsimp only [t86216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123174_ok]
  decide +kernel
def t86215 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t86215_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,10,7,9,6,5] [] [] t86215 = true := by
  decide +kernel
def t86214 : CertTree := (.conflictDup 3 6 8 11)
theorem t86214_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,0,7,9,6,5] [] [] t86214 = true := by
  decide +kernel
def t86213 : CertTree := (.conflictDup 0 4 7 10)
theorem t86213_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,0,7,9,6,5] [] [] t86213 = true := by
  decide +kernel
def t86212 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86212_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,0,7,9,6,5] [10] [] t86212 = true := by
  decide +kernel
def t86211 : CertTree := (.conflictDup 5 8 8 11)
theorem t86211_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,10,8,6,5] [] [] t86211 = true := by
  decide +kernel
def t86210 : CertTree := (.conflictDup 4 7 8 11)
theorem t86210_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,7,0,8,6,5] [] [] t86210 = true := by
  decide +kernel
def t86209 : CertTree := (.advance 9 11 t123173)
theorem t86209_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,7,0,8,6,5] [] [] t86209 = true := by
  dsimp only [t86209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123173_ok]
  decide +kernel
def t86208 : CertTree := (.conflictDup 0 3 8 10)
theorem t86208_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,7,0,8,6,5] [] [] t86208 = true := by
  decide +kernel
def t86207 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86207_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,0,8,6,5] [10] [] t86207 = true := by
  decide +kernel
def t86206 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t86206_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,8,10,6,5] [] [] t86206 = true := by
  decide +kernel
def t86205 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t86205_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,7,8,0,6,5] [] [] t86205 = true := by
  decide +kernel
def t86204 : CertTree := (.advance 9 11 t123172)
theorem t86204_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,7,8,0,6,5] [] [] t86204 = true := by
  dsimp only [t86204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123172_ok]
  decide +kernel
def t86203 : CertTree := (.dual 9998 [(204,p 0x5cb4a05a4e2d262688e41862083102),(612,p 0x5cb4a04a4e25262278841842082102),(1225,p 0x29291a2108),(1428,p 0x2108)] [])
theorem t86203_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,7,8,0,6,5] [] [] t86203 = true := by
  decide +kernel
def t86202 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t86202_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,7,8,0,6,5] [10] [] t86202 = true := by
  decide +kernel
def t86201 : CertTree := (.advance 9 11 t123171)
theorem t86201_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,0,10,6,5] [] [] t86201 = true := by
  dsimp only [t86201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123171_ok]
  decide +kernel
def t86200 : CertTree := (.advance 9 11 t123170)
theorem t86200_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,10,0,6,5] [] [] t86200 = true := by
  dsimp only [t86200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123170_ok]
  decide +kernel
def t86199 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t86199_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,7,0,0,6,5] [] [] t86199 = true := by
  decide +kernel
def t86198 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86198_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,7,0,0,6,5] [] [] t86198 = true := by
  decide +kernel
def t86197 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86197_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,7,0,0,6,5] [10] [] t86197 = true := by
  decide +kernel
def t86196 : CertTree := (.advance 9 11 t123169)
theorem t86196_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,10,8,6,5] [] [] t86196 = true := by
  dsimp only [t86196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123169_ok]
  decide +kernel
def t86195 : CertTree := (.conflictDup 4 7 8 11)
theorem t86195_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,10,0,8,6,5] [] [] t86195 = true := by
  decide +kernel
def t86194 : CertTree := (.conflictDup 3 6 8 11)
theorem t86194_ok : checkTreeNode 12 85 11 [1,3,0,10,7,2,0,0,8,6,5] [] [] t86194 = true := by
  decide +kernel
def t86193 : CertTree := (.conflictDup 0 3 8 10)
theorem t86193_ok : checkTreeNode 12 85 11 [1,3,10,0,7,2,0,0,8,6,5] [] [] t86193 = true := by
  decide +kernel
def t86192 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t86192_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,0,8,6,5] [10] [] t86192 = true := by
  decide +kernel
def t86191 : CertTree := (.advance 9 11 t123168)
theorem t86191_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,8,10,6,5] [] [] t86191 = true := by
  dsimp only [t86191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123168_ok]
  decide +kernel
def t86190 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t86190_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,10,8,0,6,5] [] [] t86190 = true := by
  decide +kernel
def t86189 : CertTree := (.advance 9 11 t123167)
theorem t86189_ok : checkTreeNode 12 85 11 [1,3,0,10,7,2,0,8,0,6,5] [] [] t86189 = true := by
  dsimp only [t86189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123167_ok]
  decide +kernel
def t86188 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t86188_ok : checkTreeNode 12 85 11 [1,3,10,0,7,2,0,8,0,6,5] [] [] t86188 = true := by
  decide +kernel
def t86187 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86187_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,8,0,6,5] [10] [] t86187 = true := by
  decide +kernel
def t86186 : CertTree := (.advance 9 11 t123166)
theorem t86186_ok : checkTreeNode 12 85 11 [1,3,0,8,7,2,0,0,10,6,5] [] [] t86186 = true := by
  dsimp only [t86186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123166_ok]
  decide +kernel
def t86185 : CertTree := (.dual 9999 [(667,p 0x5cb4a0a94730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2),(1500,p 0x4a52)] [])
theorem t86185_ok : checkTreeNode 12 85 11 [1,3,0,8,7,2,0,10,0,6,5] [] [] t86185 = true := by
  decide +kernel
def t86184 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t86184_ok : checkTreeNode 12 85 11 [1,3,0,8,7,2,10,0,0,6,5] [] [] t86184 = true := by
  decide +kernel
def t86183 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t86183_ok : checkTreeNode 12 85 11 [1,3,10,8,7,2,0,0,0,6,5] [] [] t86183 = true := by
  decide +kernel
def t86182 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t86182_ok : checkTreeNode 12 85 11 [1,3,0,8,7,2,0,0,0,6,5] [10] [] t86182 = true := by
  decide +kernel
def t86181 : CertTree := (.conflictDup 6 8 8 11)
theorem t86181_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,10,9,8,6,5] [] [] t86181 = true := by
  decide +kernel
def t86180 : CertTree := (.conflictDup 3 6 8 11)
theorem t86180_ok : checkTreeNode 12 85 11 [1,3,0,7,10,2,0,9,8,6,5] [] [] t86180 = true := by
  decide +kernel
def t86179 : CertTree := (.conflictDup 0 3 8 10)
theorem t86179_ok : checkTreeNode 12 85 11 [1,3,10,7,0,2,0,9,8,6,5] [] [] t86179 = true := by
  decide +kernel
def t86178 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86178_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,0,9,8,6,5] [10] [] t86178 = true := by
  decide +kernel
def t86177 : CertTree := (.conflictDup 5 8 8 11)
theorem t86177_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,10,8,9,6,5] [] [] t86177 = true := by
  decide +kernel
def t86176 : CertTree := (.conflictDup 3 5 7 9)
theorem t86176_ok : checkTreeNode 12 85 11 [1,3,0,7,10,2,0,8,9,6,5] [] [] t86176 = true := by
  decide +kernel
def t86175 : CertTree := (.conflictDup 1 4 8 11)
theorem t86175_ok : checkTreeNode 12 85 11 [1,3,10,7,0,2,0,8,9,6,5] [] [] t86175 = true := by
  decide +kernel
def t86174 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86174_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,0,8,9,6,5] [10] [] t86174 = true := by
  decide +kernel
def t86173 : CertTree := (.advance 9 11 t123165)
theorem t86173_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,8,0,9,6,5] [] [] t86173 = true := by
  dsimp only [t86173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123165_ok]
  decide +kernel
def t86172 : CertTree := (.advance 9 11 t123164)
theorem t86172_ok : checkTreeNode 12 85 11 [1,3,0,7,0,2,8,9,0,6,5] [] [] t86172 = true := by
  dsimp only [t86172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123164_ok]
  decide +kernel
def t50393 : CertTree := (.conflictDup 5 7 9 11)
theorem t50393_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,9,8,7,6,5] [] [] t50393 = true := by
  decide +kernel
def t50392 : CertTree := (.conflictDup 4 6 9 11)
theorem t50392_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,0,8,7,6,5] [] [] t50392 = true := by
  decide +kernel
def t50391 : CertTree := (.branch false t86229 [(2,t86230),(4,t86231),(6,t86232)])
theorem t50391_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,0,8,7,6,5] [] [] t50391 = true := by
  dsimp only [t50391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86229_ok,t86230_ok,t86231_ok,t86232_ok]
  decide +kernel
def t50390 : CertTree := (.conflictDup 0 3 8 10)
theorem t50390_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,0,8,7,6,5] [] [] t50390 = true := by
  decide +kernel
def t50389 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50389_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,0,8,7,6,5] [9] [] t50389 = true := by
  decide +kernel
def t50388 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50388_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,9,7,6,5] [] [] t50388 = true := by
  decide +kernel
def t50387 : CertTree := (.conflictDup 4 6 9 11)
theorem t50387_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,8,0,7,6,5] [] [] t50387 = true := by
  decide +kernel
def t50386 : CertTree := (.advance 5 7 t86228)
theorem t50386_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,8,0,7,6,5] [] [] t50386 = true := by
  dsimp only [t50386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86228_ok]
  decide +kernel
def t50385 : CertTree := (.conflictDup 0 3 8 10)
theorem t50385_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,8,0,7,6,5] [] [] t50385 = true := by
  decide +kernel
def t50384 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50384_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,0,7,6,5] [9] [] t50384 = true := by
  decide +kernel
def t50383 : CertTree := (.advance 4 6 t86227)
theorem t50383_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,9,7,6,5] [] [] t50383 = true := by
  dsimp only [t50383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86227_ok]
  decide +kernel
def t50382 : CertTree := (.conflictDup 5 7 9 11)
theorem t50382_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,0,7,6,5] [] [] t50382 = true := by
  decide +kernel
def t50381 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t50381_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,0,7,6,5] [] [] t50381 = true := by
  decide +kernel
def t50380 : CertTree := (.conflictDup 0 3 8 10)
theorem t50380_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,0,7,6,5] [] [] t50380 = true := by
  decide +kernel
def t50379 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50379_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,0,7,6,5] [9] [] t50379 = true := by
  decide +kernel
def t50378 : CertTree := (.branch false t86223 [(2,t86224),(4,t86225),(6,t86226)])
theorem t50378_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,9,7,6,5] [] [] t50378 = true := by
  dsimp only [t50378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86223_ok,t86224_ok,t86225_ok,t86226_ok]
  decide +kernel
def t50377 : CertTree := (.conflictDup 5 7 9 11)
theorem t50377_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,0,7,6,5] [] [] t50377 = true := by
  decide +kernel
def t50376 : CertTree := (.conflictDup 4 6 9 11)
theorem t50376_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,0,7,6,5] [] [] t50376 = true := by
  decide +kernel
def t50375 : CertTree := (.conflictDup 0 3 8 10)
theorem t50375_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,0,7,6,5] [] [] t50375 = true := by
  decide +kernel
def t50374 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50374_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,0,7,6,5] [9] [] t50374 = true := by
  decide +kernel
def t50373 : CertTree := (.conflictDup 5 7 9 11)
theorem t50373_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,9,7,8,6,5] [] [] t50373 = true := by
  decide +kernel
def t50372 : CertTree := (.conflictDup 4 6 9 11)
theorem t50372_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,0,7,8,6,5] [] [] t50372 = true := by
  decide +kernel
def t50371 : CertTree := (.branch false t86219 [(2,t86220),(4,t86221),(6,t86222)])
theorem t50371_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,0,7,8,6,5] [] [] t50371 = true := by
  dsimp only [t50371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86219_ok,t86220_ok,t86221_ok,t86222_ok]
  decide +kernel
def t50370 : CertTree := (.dual 8 [(1,p 0x1120e61e68841842082102),(1,p 0x111ce61a2908)] [])
theorem t50370_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,0,7,8,6,5] [] [] t50370 = true := by
  decide +kernel
def t50369 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50369_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,0,7,8,6,5] [9] [] t50369 = true := by
  decide +kernel
def t50368 : CertTree := (.conflictDup 6 8 8 10)
theorem t50368_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,7,9,6,5] [] [] t50368 = true := by
  decide +kernel
def t50367 : CertTree := (.conflictDup 4 6 9 11)
theorem t50367_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,8,7,0,6,5] [] [] t50367 = true := by
  decide +kernel
def t50366 : CertTree := (.advance 5 7 t86218)
theorem t50366_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,8,7,0,6,5] [] [] t50366 = true := by
  dsimp only [t50366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86218_ok]
  decide +kernel
def t50365 : CertTree := (.dual 10000 [(3333,p 0x1525281a2108),(3334,p 0x162108)] [])
theorem t50365_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,8,7,0,6,5] [] [] t50365 = true := by
  decide +kernel
def t50364 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t50364_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,8,7,0,6,5] [9] [] t50364 = true := by
  decide +kernel
def t50363 : CertTree := (.advance 4 6 t86217)
theorem t50363_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,9,6,5] [] [] t50363 = true := by
  dsimp only [t50363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86217_ok]
  decide +kernel
def t50362 : CertTree := (.conflictDup 5 7 9 11)
theorem t50362_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,7,0,6,5] [] [] t50362 = true := by
  decide +kernel
def t50361 : CertTree := (.advance 4 6 t86216)
theorem t50361_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,7,0,6,5] [] [] t50361 = true := by
  dsimp only [t50361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86216_ok]
  decide +kernel
def t50360 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t50360_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,7,0,6,5] [] [] t50360 = true := by
  decide +kernel
def t50359 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50359_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,7,0,6,5] [9] [] t50359 = true := by
  decide +kernel
def t50358 : CertTree := (.branch false t86212 [(2,t86213),(4,t86214),(6,t86215)])
theorem t50358_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,7,9,6,5] [] [] t50358 = true := by
  dsimp only [t50358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86212_ok,t86213_ok,t86214_ok,t86215_ok]
  decide +kernel
def t50357 : CertTree := (.conflictDup 5 7 9 11)
theorem t50357_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,7,0,6,5] [] [] t50357 = true := by
  decide +kernel
def t50356 : CertTree := (.conflictDup 4 6 9 11)
theorem t50356_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,7,0,6,5] [] [] t50356 = true := by
  decide +kernel
def t50355 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t50355_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,7,0,6,5] [] [] t50355 = true := by
  decide +kernel
def t50354 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50354_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,7,0,6,5] [9] [] t50354 = true := by
  decide +kernel
def t50353 : CertTree := (.branch false t86207 [(2,t86208),(3,t86209),(4,t86210),(7,t86211)])
theorem t50353_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,7,0,8,6,5] [] [] t50353 = true := by
  dsimp only [t50353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86207_ok,t86208_ok,t86209_ok,t86210_ok,t86211_ok]
  decide +kernel
def t50352 : CertTree := (.branch false t86202 [(2,t86203),(3,t86204),(4,t86205),(8,t86206)])
theorem t50352_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,7,8,0,6,5] [] [] t50352 = true := by
  dsimp only [t50352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86202_ok,t86203_ok,t86204_ok,t86205_ok,t86206_ok]
  decide +kernel
def t50351 : CertTree := (.branch false t86197 [(2,t86198),(4,t86199),(7,t86200),(8,t86201)])
theorem t50351_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,7,0,0,6,5] [] [] t50351 = true := by
  dsimp only [t50351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86197_ok,t86198_ok,t86199_ok,t86200_ok,t86201_ok]
  decide +kernel
def t50350 : CertTree := (.branch false t86192 [(2,t86193),(3,t86194),(6,t86195),(7,t86196)])
theorem t50350_ok : checkTreeNode 12 85 10 [1,3,0,0,7,2,0,0,8,6,5] [] [] t50350 = true := by
  dsimp only [t50350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86192_ok,t86193_ok,t86194_ok,t86195_ok,t86196_ok]
  decide +kernel
def t50349 : CertTree := (.branch false t86187 [(2,t86188),(3,t86189),(6,t86190),(8,t86191)])
theorem t50349_ok : checkTreeNode 12 85 10 [1,3,0,0,7,2,0,8,0,6,5] [] [] t50349 = true := by
  dsimp only [t50349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86187_ok,t86188_ok,t86189_ok,t86190_ok,t86191_ok]
  decide +kernel
def t50348 : CertTree := (.branch false t86182 [(2,t86183),(6,t86184),(7,t86185),(8,t86186)])
theorem t50348_ok : checkTreeNode 12 85 10 [1,3,0,8,7,2,0,0,0,6,5] [] [] t50348 = true := by
  dsimp only [t50348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86182_ok,t86183_ok,t86184_ok,t86185_ok,t86186_ok]
  decide +kernel
def t50347 : CertTree := (.branch false t86178 [(2,t86179),(4,t86180),(6,t86181)])
theorem t50347_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,9,8,6,5] [] [] t50347 = true := by
  dsimp only [t50347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86178_ok,t86179_ok,t86180_ok,t86181_ok]
  decide +kernel
def t50346 : CertTree := (.conflictDup 5 7 9 11)
theorem t50346_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,0,8,6,5] [] [] t50346 = true := by
  decide +kernel
def t50345 : CertTree := (.conflictDup 4 6 9 11)
theorem t50345_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,0,8,6,5] [] [] t50345 = true := by
  decide +kernel
def t50344 : CertTree := (.conflictDup 1 4 8 11)
theorem t50344_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,0,8,6,5] [] [] t50344 = true := by
  decide +kernel
def t50343 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50343_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,0,8,6,5] [9] [] t50343 = true := by
  decide +kernel
def t50342 : CertTree := (.branch false t86174 [(2,t86175),(4,t86176),(6,t86177)])
theorem t50342_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,8,9,6,5] [] [] t50342 = true := by
  dsimp only [t50342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86174_ok,t86175_ok,t86176_ok,t86177_ok]
  decide +kernel
def t50341 : CertTree := (.conflictDup 5 7 9 11)
theorem t50341_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,8,0,6,5] [] [] t50341 = true := by
  decide +kernel
def t50340 : CertTree := (.conflictDup 4 6 9 11)
theorem t50340_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,8,0,6,5] [] [] t50340 = true := by
  decide +kernel
def t50339 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t50339_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,8,0,6,5] [] [] t50339 = true := by
  decide +kernel
def t50338 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50338_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,8,0,6,5] [9] [] t50338 = true := by
  decide +kernel
def t50337 : CertTree := (.advance 5 7 t86173)
theorem t50337_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,0,9,6,5] [] [] t50337 = true := by
  dsimp only [t50337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86173_ok]
  decide +kernel
def t50336 : CertTree := (.advance 5 7 t86172)
theorem t50336_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,9,0,6,5] [] [] t50336 = true := by
  dsimp only [t50336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86172_ok]
  decide +kernel
def t50335 : CertTree := (.conflictDup 4 6 9 11)
theorem t50335_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,8,0,0,6,5] [] [] t50335 = true := by
  decide +kernel
def t50334 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t50334_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,8,0,0,6,5] [] [] t50334 = true := by
  decide +kernel
def t50333 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t50333_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,8,0,0,6,5] [9] [] t50333 = true := by
  decide +kernel
def t50332 : CertTree := (.conflictDup 3 5 8 10)
theorem t50332_ok : checkTreeNode 12 85 10 [1,3,0,7,8,2,0,0,9,6,5] [] [] t50332 = true := by
  decide +kernel
def t50331 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50331_ok : checkTreeNode 12 85 10 [1,3,0,7,8,2,0,9,0,6,5] [] [] t50331 = true := by
  decide +kernel
def t50330 : CertTree := (.conflictDup 5 7 9 11)
theorem t50330_ok : checkTreeNode 12 85 10 [1,3,0,7,8,2,9,0,0,6,5] [] [] t50330 = true := by
  decide +kernel
def t50329 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t50329_ok : checkTreeNode 12 85 10 [1,3,9,7,8,2,0,0,0,6,5] [] [] t50329 = true := by
  decide +kernel
def t50328 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t50328_ok : checkTreeNode 12 85 10 [1,3,0,7,8,2,0,0,0,6,5] [9] [] t50328 = true := by
  decide +kernel
def t26205 : CertTree := (.branch false t50389 [(2,t50390),(3,t50391),(4,t50392),(6,t50393)])
theorem t26205_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,8,7,6,5] [] [] t26205 = true := by
  dsimp only [t26205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50389_ok,t50390_ok,t50391_ok,t50392_ok,t50393_ok]
  decide +kernel
def t26204 : CertTree := (.branch false t50384 [(2,t50385),(3,t50386),(4,t50387),(7,t50388)])
theorem t26204_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,0,7,6,5] [] [] t26204 = true := by
  dsimp only [t26204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50384_ok,t50385_ok,t50386_ok,t50387_ok,t50388_ok]
  decide +kernel
def t26203 : CertTree := (.branch false t50379 [(2,t50380),(3,t50381),(6,t50382),(7,t50383)])
theorem t26203_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,0,7,6,5] [] [] t26203 = true := by
  dsimp only [t26203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50379_ok,t50380_ok,t50381_ok,t50382_ok,t50383_ok]
  decide +kernel
def t26202 : CertTree := (.branch false t50374 [(2,t50375),(4,t50376),(6,t50377),(7,t50378)])
theorem t26202_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,0,7,6,5] [] [] t26202 = true := by
  dsimp only [t26202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50374_ok,t50375_ok,t50376_ok,t50377_ok,t50378_ok]
  decide +kernel
def t26201 : CertTree := (.conflictDup 1 3 9 11)
theorem t26201_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,0,7,6,5] [] [] t26201 = true := by
  decide +kernel
def t26200 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26200_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,0,7,6,5] [8] [] t26200 = true := by
  decide +kernel
def t26199 : CertTree := (.branch false t50369 [(2,t50370),(3,t50371),(4,t50372),(6,t50373)])
theorem t26199_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,8,6,5] [] [] t26199 = true := by
  dsimp only [t26199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50369_ok,t50370_ok,t50371_ok,t50372_ok,t50373_ok]
  decide +kernel
def t26198 : CertTree := (.branch false t50364 [(2,t50365),(3,t50366),(4,t50367),(8,t50368)])
theorem t26198_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,7,0,6,5] [] [] t26198 = true := by
  dsimp only [t26198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50364_ok,t50365_ok,t50366_ok,t50367_ok,t50368_ok]
  decide +kernel
def t26197 : CertTree := (.branch false t50359 [(2,t50360),(3,t50361),(6,t50362),(8,t50363)])
theorem t26197_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,7,0,6,5] [] [] t26197 = true := by
  dsimp only [t26197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50359_ok,t50360_ok,t50361_ok,t50362_ok,t50363_ok]
  decide +kernel
def t26196 : CertTree := (.branch false t50354 [(2,t50355),(4,t50356),(6,t50357),(8,t50358)])
theorem t26196_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,7,0,6,5] [] [] t26196 = true := by
  dsimp only [t26196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50354_ok,t50355_ok,t50356_ok,t50357_ok,t50358_ok]
  decide +kernel
def t26195 : CertTree := (.conflictDup 1 3 9 11)
theorem t26195_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,7,0,6,5] [] [] t26195 = true := by
  decide +kernel
def t26194 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26194_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,7,0,6,5] [8] [] t26194 = true := by
  decide +kernel
def t26193 : CertTree := (.advance 5 7 t50353)
theorem t26193_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,8,6,5] [] [] t26193 = true := by
  dsimp only [t26193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50353_ok]
  decide +kernel
def t26192 : CertTree := (.advance 5 7 t50352)
theorem t26192_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,8,0,6,5] [] [] t26192 = true := by
  dsimp only [t26192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50352_ok]
  decide +kernel
def t26191 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t26191_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,7,0,0,6,5] [] [] t26191 = true := by
  decide +kernel
def t26190 : CertTree := (.advance 5 7 t50351)
theorem t26190_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,7,0,0,6,5] [] [] t26190 = true := by
  dsimp only [t26190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50351_ok]
  decide +kernel
def t26189 : CertTree := (.conflictDup 1 3 9 11)
theorem t26189_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,7,0,0,6,5] [] [] t26189 = true := by
  decide +kernel
def t26188 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t26188_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,7,0,0,6,5] [8] [] t26188 = true := by
  decide +kernel
def t26187 : CertTree := (.advance 4 6 t50350)
theorem t26187_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,8,6,5] [] [] t26187 = true := by
  dsimp only [t26187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50350_ok]
  decide +kernel
def t26186 : CertTree := (.advance 4 6 t50349)
theorem t26186_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,8,0,6,5] [] [] t26186 = true := by
  dsimp only [t26186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50349_ok]
  decide +kernel
def t26185 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t26185_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,8,0,0,6,5] [] [] t26185 = true := by
  decide +kernel
def t26184 : CertTree := (.advance 4 6 t50348)
theorem t26184_ok : checkTreeNode 12 85 9 [1,3,0,8,7,2,0,0,0,6,5] [] [] t26184 = true := by
  dsimp only [t26184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50348_ok]
  decide +kernel
def t26183 : CertTree := (.conflictDup 1 3 9 11)
theorem t26183_ok : checkTreeNode 12 85 9 [1,3,8,0,7,2,0,0,0,6,5] [] [] t26183 = true := by
  decide +kernel
def t26182 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t26182_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,0,0,6,5] [8] [] t26182 = true := by
  decide +kernel
def t26181 : CertTree := (.branch false t50343 [(2,t50344),(4,t50345),(6,t50346),(7,t50347)])
theorem t26181_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,8,6,5] [] [] t26181 = true := by
  dsimp only [t26181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50343_ok,t50344_ok,t50345_ok,t50346_ok,t50347_ok]
  decide +kernel
def t26180 : CertTree := (.branch false t50338 [(2,t50339),(4,t50340),(6,t50341),(8,t50342)])
theorem t26180_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,8,0,6,5] [] [] t26180 = true := by
  dsimp only [t26180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50338_ok,t50339_ok,t50340_ok,t50341_ok,t50342_ok]
  decide +kernel
def t26179 : CertTree := (.branch false t50333 [(2,t50334),(4,t50335),(7,t50336),(8,t50337)])
theorem t26179_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,8,0,0,6,5] [] [] t26179 = true := by
  dsimp only [t26179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50333_ok,t50334_ok,t50335_ok,t50336_ok,t50337_ok]
  decide +kernel
def t26178 : CertTree := (.branch false t50328 [(2,t50329),(6,t50330),(7,t50331),(8,t50332)])
theorem t26178_ok : checkTreeNode 12 85 9 [1,3,0,7,8,2,0,0,0,6,5] [] [] t26178 = true := by
  dsimp only [t26178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50328_ok,t50329_ok,t50330_ok,t50331_ok,t50332_ok]
  decide +kernel
def t26177 : CertTree := (.conflictDup 1 3 9 11)
theorem t26177_ok : checkTreeNode 12 85 9 [1,3,8,7,0,2,0,0,0,6,5] [] [] t26177 = true := by
  decide +kernel
def t26176 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26176_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,0,0,6,5] [8] [] t26176 = true := by
  decide +kernel
def t12893 : CertTree := (.branch false t26200 [(2,t26201),(3,t26202),(4,t26203),(6,t26204),(7,t26205)])
theorem t12893_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,7,6,5] [] [] t12893 = true := by
  dsimp only [t12893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26200_ok,t26201_ok,t26202_ok,t26203_ok,t26204_ok,t26205_ok]
  decide +kernel
def t12892 : CertTree := (.branch false t26194 [(2,t26195),(3,t26196),(4,t26197),(6,t26198),(8,t26199)])
theorem t12892_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,7,0,6,5] [] [] t12892 = true := by
  dsimp only [t12892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26194_ok,t26195_ok,t26196_ok,t26197_ok,t26198_ok,t26199_ok]
  decide +kernel
def t12891 : CertTree := (.branch false t26188 [(2,t26189),(3,t26190),(4,t26191),(7,t26192),(8,t26193)])
theorem t12891_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,0,0,6,5] [] [] t12891 = true := by
  dsimp only [t12891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26188_ok,t26189_ok,t26190_ok,t26191_ok,t26192_ok,t26193_ok]
  decide +kernel
def t12890 : CertTree := (.branch false t26182 [(2,t26183),(3,t26184),(6,t26185),(7,t26186),(8,t26187)])
theorem t12890_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,0,0,6,5] [] [] t12890 = true := by
  dsimp only [t12890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26182_ok,t26183_ok,t26184_ok,t26185_ok,t26186_ok,t26187_ok]
  decide +kernel
def t12889 : CertTree := (.branch false t26176 [(2,t26177),(4,t26178),(6,t26179),(7,t26180),(8,t26181)])
theorem t12889_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,0,0,6,5] [] [] t12889 = true := by
  dsimp only [t12889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26176_ok,t26177_ok,t26178_ok,t26179_ok,t26180_ok,t26181_ok]
  decide +kernel
def t12888 : CertTree := (.conflictDup 0 3 9 11)
theorem t12888_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,0,0,6,5] [] [] t12888 = true := by
  decide +kernel
def t12887 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t12887_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,0,0,6,5] [7] [] t12887 = true := by
  decide +kernel
def t5775 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t5775_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,0,0,3] [6] [] t5775 = true := by
  decide +kernel
def t5604 : CertTree := (.branch false t12887 [(2,t12888),(3,t12889),(4,t12890),(6,t12891),(7,t12892),(8,t12893)])
theorem t5604_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,0,6,5] [] [] t5604 = true := by
  dsimp only [t5604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12887_ok,t12888_ok,t12889_ok,t12890_ok,t12891_ok,t12892_ok,t12893_ok]
  decide +kernel
end Pure12L85
