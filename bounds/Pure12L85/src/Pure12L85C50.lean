import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187516 : CertTree := (.conflictDup 4 6 8 11)
theorem t187516_ok : checkTreeNode 12 85 14 [1,6,0,2,13,4,11,10,9,3,5] [] [] t187516 = true := by
  decide +kernel
def t187515 : CertTree := (.conflictDup 0 4 7 10)
theorem t187515_ok : checkTreeNode 12 85 14 [1,6,13,2,0,4,11,10,9,3,5] [] [] t187515 = true := by
  decide +kernel
def t187514 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187514_ok : checkTreeNode 12 85 14 [1,6,0,2,0,4,11,10,9,3,5] [13] [] t187514 = true := by
  decide +kernel
def t187513 : CertTree := (.conflictDup 4 6 8 11)
theorem t187513_ok : checkTreeNode 12 85 14 [1,6,0,2,13,4,10,11,9,3,5] [] [] t187513 = true := by
  decide +kernel
def t187512 : CertTree := (.conflictDup 0 3 7 9)
theorem t187512_ok : checkTreeNode 12 85 14 [1,6,13,2,0,4,10,11,9,3,5] [] [] t187512 = true := by
  decide +kernel
def t187511 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187511_ok : checkTreeNode 12 85 14 [1,6,0,2,0,4,10,11,9,3,5] [13] [] t187511 = true := by
  decide +kernel
def t187510 : CertTree := (.conflictDup 3 7 7 10)
theorem t187510_ok : checkTreeNode 12 85 14 [1,4,0,2,10,7,8,13,11,3,6] [] [] t187510 = true := by
  decide +kernel
def t187509 : CertTree := (.conflictDup 0 4 8 11)
theorem t187509_ok : checkTreeNode 12 85 14 [1,4,13,2,10,7,8,0,11,3,6] [] [] t187509 = true := by
  decide +kernel
def t187508 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187508_ok : checkTreeNode 12 85 14 [1,4,0,2,10,7,8,0,11,3,6] [13] [] t187508 = true := by
  decide +kernel
def t159956 : CertTree := (.branch false t187514 [(2,t187515),(4,t187516)])
theorem t159956_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,11,10,9,3,5] [] [] t159956 = true := by
  dsimp only [t159956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187514_ok,t187515_ok,t187516_ok]
  decide +kernel
def t159955 : CertTree := (.branch false t187511 [(2,t187512),(4,t187513)])
theorem t159955_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,10,11,9,3,5] [] [] t159955 = true := by
  dsimp only [t159955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187511_ok,t187512_ok,t187513_ok]
  decide +kernel
def t159954 : CertTree := (.conflictDup 3 6 8 11)
theorem t159954_ok : checkTreeNode 12 85 13 [1,6,0,2,12,4,11,9,10,3,5] [] [] t159954 = true := by
  decide +kernel
def t159953 : CertTree := (.conflictDup 1 3 8 11)
theorem t159953_ok : checkTreeNode 12 85 13 [1,6,12,2,0,4,11,9,10,3,5] [] [] t159953 = true := by
  decide +kernel
def t159952 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159952_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,11,9,10,3,5] [12] [] t159952 = true := by
  decide +kernel
def t159951 : CertTree := (.branch false t187508 [(2,t187509),(7,t187510)])
theorem t159951_ok : checkTreeNode 12 85 13 [1,4,0,2,10,7,8,0,11,3,6] [] [] t159951 = true := by
  dsimp only [t159951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187508_ok,t187509_ok,t187510_ok]
  decide +kernel
def t121353 : CertTree := (.advance 8 10 t159956)
theorem t121353_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,11,10,9,3,5] [] [] t121353 = true := by
  dsimp only [t121353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159956_ok]
  decide +kernel
def t121352 : CertTree := (.conflictDup 3 6 8 11)
theorem t121352_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,0,10,9,3,5] [] [] t121352 = true := by
  decide +kernel
def t121351 : CertTree := (.conflictDup 1 3 8 11)
theorem t121351_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,0,10,9,3,5] [] [] t121351 = true := by
  decide +kernel
def t121350 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121350_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,0,10,9,3,5] [11] [] t121350 = true := by
  decide +kernel
def t121349 : CertTree := (.advance 8 10 t159955)
theorem t121349_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,11,9,3,5] [] [] t121349 = true := by
  dsimp only [t121349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159955_ok]
  decide +kernel
def t121348 : CertTree := (.conflictDup 3 6 8 11)
theorem t121348_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,10,0,9,3,5] [] [] t121348 = true := by
  decide +kernel
def t121347 : CertTree := (.conflictDup 1 3 8 11)
theorem t121347_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,10,0,9,3,5] [] [] t121347 = true := by
  decide +kernel
def t121346 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121346_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,0,9,3,5] [11] [] t121346 = true := by
  decide +kernel
def t121345 : CertTree := (.branch false t159952 [(2,t159953),(4,t159954)])
theorem t121345_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,11,9,10,3,5] [] [] t121345 = true := by
  dsimp only [t121345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159952_ok,t159953_ok,t159954_ok]
  decide +kernel
def t121344 : CertTree := (.conflictDup 3 5 8 10)
theorem t121344_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,0,9,10,3,5] [] [] t121344 = true := by
  decide +kernel
def t121343 : CertTree := (.conflictDup 0 3 8 11)
theorem t121343_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,0,9,10,3,5] [] [] t121343 = true := by
  decide +kernel
def t121342 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121342_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,0,9,10,3,5] [11] [] t121342 = true := by
  decide +kernel
def t121341 : CertTree := (.conflictDup 6 8 8 11)
theorem t121341_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,9,11,3,5] [] [] t121341 = true := by
  decide +kernel
def t121340 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t121340_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,10,9,0,3,5] [] [] t121340 = true := by
  decide +kernel
def t121339 : CertTree := (.conflictDup 1 4 6 8)
theorem t121339_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,10,9,0,3,5] [] [] t121339 = true := by
  decide +kernel
def t121338 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121338_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,10,9,0,3,5] [11] [] t121338 = true := by
  decide +kernel
def t121337 : CertTree := (.conflictDup 4 6 8 10)
theorem t121337_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,0,9,11,3,5] [] [] t121337 = true := by
  decide +kernel
def t121336 : CertTree := (.dual 10001 [(526,p 0xb96940b49c524c34618830c2),(527,p 0x2e5a502c418820c2),(1052,p 0x4a52)] [])
theorem t121336_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,11,9,0,3,5] [] [] t121336 = true := by
  decide +kernel
def t121335 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121335_ok : checkTreeNode 12 85 12 [1,6,11,2,10,4,0,9,0,3,5] [] [] t121335 = true := by
  decide +kernel
def t121334 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121334_ok : checkTreeNode 12 85 12 [1,6,0,2,10,4,0,9,0,3,5] [11] [] t121334 = true := by
  decide +kernel
def t121333 : CertTree := (.conflictDup 6 8 8 11)
theorem t121333_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,10,11,3,5] [] [] t121333 = true := by
  decide +kernel
def t121332 : CertTree := (.conflictDup 3 5 5 7)
theorem t121332_ok : checkTreeNode 12 85 12 [1,6,0,2,11,4,9,10,0,3,5] [] [] t121332 = true := by
  decide +kernel
def t121331 : CertTree := (.conflictDup 1 4 6 8)
theorem t121331_ok : checkTreeNode 12 85 12 [1,6,11,2,0,4,9,10,0,3,5] [] [] t121331 = true := by
  decide +kernel
def t121330 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121330_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,9,10,0,3,5] [11] [] t121330 = true := by
  decide +kernel
def t121329 : CertTree := (.conflictDup 5 7 7 9)
theorem t121329_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,7,11,3,6] [] [] t121329 = true := by
  decide +kernel
def t121328 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t121328_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,10,7,0,3,6] [] [] t121328 = true := by
  decide +kernel
def t121327 : CertTree := (.conflictDup 1 4 6 8)
theorem t121327_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,10,7,0,3,6] [] [] t121327 = true := by
  decide +kernel
def t121326 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121326_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,7,0,3,6] [11] [] t121326 = true := by
  decide +kernel
def t121325 : CertTree := (.conflictDup 3 6 8 11)
theorem t121325_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,7,11,3,6] [] [] t121325 = true := by
  decide +kernel
def t121324 : CertTree := (.conflictDup 4 6 6 8)
theorem t121324_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,11,7,0,3,6] [] [] t121324 = true := by
  decide +kernel
def t121323 : CertTree := (.conflictDup 0 4 4 6)
theorem t121323_ok : checkTreeNode 12 85 12 [1,4,11,2,10,8,0,7,0,3,6] [] [] t121323 = true := by
  decide +kernel
def t121322 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121322_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,7,0,3,6] [11] [] t121322 = true := by
  decide +kernel
def t121321 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121321_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,11,10,3,6] [] [] t121321 = true := by
  decide +kernel
def t121320 : CertTree := (.conflictDup 4 6 8 11)
theorem t121320_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,7,0,10,3,6] [] [] t121320 = true := by
  decide +kernel
def t121319 : CertTree := (.conflictDup 2 4 8 10)
theorem t121319_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,7,0,10,3,6] [] [] t121319 = true := by
  decide +kernel
def t121318 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121318_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,0,10,3,6] [11] [] t121318 = true := by
  decide +kernel
def t121317 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121317_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,10,11,3,6] [] [] t121317 = true := by
  decide +kernel
def t121316 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t121316_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,7,10,0,3,6] [] [] t121316 = true := by
  decide +kernel
def t121315 : CertTree := (.conflictDup 1 4 6 8)
theorem t121315_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,7,10,0,3,6] [] [] t121315 = true := by
  decide +kernel
def t121314 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121314_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,10,0,3,6] [11] [] t121314 = true := by
  decide +kernel
def t121313 : CertTree := (.conflictDup 3 6 8 11)
theorem t121313_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,0,11,3,6] [] [] t121313 = true := by
  decide +kernel
def t121312 : CertTree := (.conflictDup 4 6 6 8)
theorem t121312_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,11,0,3,6] [] [] t121312 = true := by
  decide +kernel
def t121311 : CertTree := (.conflictDup 1 3 5 7)
theorem t121311_ok : checkTreeNode 12 85 12 [1,4,11,2,10,8,7,0,0,3,6] [] [] t121311 = true := by
  decide +kernel
def t121310 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121310_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,0,0,3,6] [11] [] t121310 = true := by
  decide +kernel
def t121309 : CertTree := (.conflictDup 6 8 8 11)
theorem t121309_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,11,8,10,3,6] [] [] t121309 = true := by
  decide +kernel
def t121308 : CertTree := (.conflictDup 3 5 8 10)
theorem t121308_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,0,8,10,3,6] [] [] t121308 = true := by
  decide +kernel
def t121307 : CertTree := (.conflictDup 2 4 8 10)
theorem t121307_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,0,8,10,3,6] [] [] t121307 = true := by
  decide +kernel
def t121306 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121306_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,0,8,10,3,6] [11] [] t121306 = true := by
  decide +kernel
def t121305 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121305_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,10,8,11,3,6] [] [] t121305 = true := by
  decide +kernel
def t121304 : CertTree := (.conflictDup 4 6 6 8)
theorem t121304_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,10,8,0,3,6] [] [] t121304 = true := by
  decide +kernel
def t121303 : CertTree := (.conflictDup 0 4 6 8)
theorem t121303_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,10,8,0,3,6] [] [] t121303 = true := by
  decide +kernel
def t121302 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121302_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,10,8,0,3,6] [11] [] t121302 = true := by
  decide +kernel
def t121301 : CertTree := (.conflictDup 3 6 7 9)
theorem t121301_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,0,8,11,3,6] [] [] t121301 = true := by
  decide +kernel
def t121300 : CertTree := (.conflictDup 3 6 6 8)
theorem t121300_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,11,8,0,3,6] [] [] t121300 = true := by
  decide +kernel
def t121299 : CertTree := (.conflictDup 1 4 4 6)
theorem t121299_ok : checkTreeNode 12 85 12 [1,4,11,2,10,7,0,8,0,3,6] [] [] t121299 = true := by
  decide +kernel
def t121298 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121298_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,0,8,0,3,6] [11] [] t121298 = true := by
  decide +kernel
def t121297 : CertTree := (.conflictDup 6 8 8 11)
theorem t121297_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,11,10,3,6] [] [] t121297 = true := by
  decide +kernel
def t121296 : CertTree := (.conflictDup 3 5 8 10)
theorem t121296_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,8,0,10,3,6] [] [] t121296 = true := by
  decide +kernel
def t121295 : CertTree := (.conflictDup 2 4 8 10)
theorem t121295_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,8,0,10,3,6] [] [] t121295 = true := by
  decide +kernel
def t121294 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121294_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,0,10,3,6] [11] [] t121294 = true := by
  decide +kernel
def t121293 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121293_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,10,11,3,6] [] [] t121293 = true := by
  decide +kernel
def t121292 : CertTree := (.conflictDup 4 6 6 8)
theorem t121292_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,8,10,0,3,6] [] [] t121292 = true := by
  decide +kernel
def t121291 : CertTree := (.conflictDup 0 4 6 8)
theorem t121291_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,8,10,0,3,6] [] [] t121291 = true := by
  decide +kernel
def t121290 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121290_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,10,0,3,6] [11] [] t121290 = true := by
  decide +kernel
def t121289 : CertTree := (.advance 3 5 t159951)
theorem t121289_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,0,11,3,6] [] [] t121289 = true := by
  dsimp only [t121289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159951_ok]
  decide +kernel
def t121288 : CertTree := (.conflictDup 3 6 6 8)
theorem t121288_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,11,0,3,6] [] [] t121288 = true := by
  decide +kernel
def t121287 : CertTree := (.conflictDup 1 3 5 7)
theorem t121287_ok : checkTreeNode 12 85 12 [1,4,11,2,10,7,8,0,0,3,6] [] [] t121287 = true := by
  decide +kernel
def t121286 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121286_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,0,0,3,6] [11] [] t121286 = true := by
  decide +kernel
def t84361 : CertTree := (.branch false t121350 [(2,t121351),(4,t121352),(6,t121353)])
theorem t84361_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,10,9,3,5] [] [] t84361 = true := by
  dsimp only [t84361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121350_ok,t121351_ok,t121352_ok,t121353_ok]
  decide +kernel
def t84360 : CertTree := (.branch false t121346 [(2,t121347),(4,t121348),(7,t121349)])
theorem t84360_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,0,9,3,5] [] [] t84360 = true := by
  dsimp only [t84360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121346_ok,t121347_ok,t121348_ok,t121349_ok]
  decide +kernel
def t84359 : CertTree := (.conflictDup 3 5 8 10)
theorem t84359_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,0,9,3,5] [] [] t84359 = true := by
  decide +kernel
def t84358 : CertTree := (.conflictDup 0 3 8 11)
theorem t84358_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,0,9,3,5] [] [] t84358 = true := by
  decide +kernel
def t84357 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84357_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,0,9,3,5] [10] [] t84357 = true := by
  decide +kernel
def t84356 : CertTree := (.branch false t121342 [(2,t121343),(4,t121344),(6,t121345)])
theorem t84356_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,9,10,3,5] [] [] t84356 = true := by
  dsimp only [t84356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121342_ok,t121343_ok,t121344_ok,t121345_ok]
  decide +kernel
def t84355 : CertTree := (.branch false t121338 [(2,t121339),(4,t121340),(8,t121341)])
theorem t84355_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,10,9,0,3,5] [] [] t84355 = true := by
  dsimp only [t84355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121338_ok,t121339_ok,t121340_ok,t121341_ok]
  decide +kernel
def t84354 : CertTree := (.branch false t121334 [(2,t121335),(6,t121336),(8,t121337)])
theorem t84354_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,0,9,0,3,5] [] [] t84354 = true := by
  dsimp only [t84354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121334_ok,t121335_ok,t121336_ok,t121337_ok]
  decide +kernel
def t84353 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t84353_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,0,9,0,3,5] [] [] t84353 = true := by
  decide +kernel
def t84352 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84352_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,0,9,0,3,5] [10] [] t84352 = true := by
  decide +kernel
def t84351 : CertTree := (.conflictDup 5 7 8 10)
theorem t84351_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,0,10,3,5] [] [] t84351 = true := by
  decide +kernel
def t84350 : CertTree := (.branch false t121330 [(2,t121331),(4,t121332),(8,t121333)])
theorem t84350_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,10,0,3,5] [] [] t84350 = true := by
  dsimp only [t84350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121330_ok,t121331_ok,t121332_ok,t121333_ok]
  decide +kernel
def t84349 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t84349_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,9,0,0,3,5] [] [] t84349 = true := by
  decide +kernel
def t84348 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t84348_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,9,0,0,3,5] [] [] t84348 = true := by
  decide +kernel
def t84347 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84347_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,9,0,0,3,5] [10] [] t84347 = true := by
  decide +kernel
def t84346 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t84346_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,7,10,3,6] [] [] t84346 = true := by
  decide +kernel
def t84345 : CertTree := (.branch false t121326 [(2,t121327),(4,t121328),(8,t121329)])
theorem t84345_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,10,7,0,3,6] [] [] t84345 = true := by
  dsimp only [t84345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121326_ok,t121327_ok,t121328_ok,t121329_ok]
  decide +kernel
def t84344 : CertTree := (.branch false t121322 [(2,t121323),(6,t121324),(8,t121325)])
theorem t84344_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,0,7,0,3,6] [] [] t84344 = true := by
  dsimp only [t84344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121322_ok,t121323_ok,t121324_ok,t121325_ok]
  decide +kernel
def t84343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t84343_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,0,7,0,3,6] [] [] t84343 = true := by
  decide +kernel
def t84342 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84342_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,7,0,3,6] [10] [] t84342 = true := by
  decide +kernel
def t84341 : CertTree := (.branch false t121318 [(2,t121319),(4,t121320),(7,t121321)])
theorem t84341_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,0,10,3,6] [] [] t84341 = true := by
  dsimp only [t84341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121318_ok,t121319_ok,t121320_ok,t121321_ok]
  decide +kernel
def t84340 : CertTree := (.branch false t121314 [(2,t121315),(4,t121316),(8,t121317)])
theorem t84340_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,10,0,3,6] [] [] t84340 = true := by
  dsimp only [t84340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121314_ok,t121315_ok,t121316_ok,t121317_ok]
  decide +kernel
def t84339 : CertTree := (.branch false t121310 [(2,t121311),(7,t121312),(8,t121313)])
theorem t84339_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,7,0,0,3,6] [] [] t84339 = true := by
  dsimp only [t84339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121310_ok,t121311_ok,t121312_ok,t121313_ok]
  decide +kernel
def t84338 : CertTree := (.conflictDup 0 3 5 7)
theorem t84338_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,7,0,0,3,6] [] [] t84338 = true := by
  decide +kernel
def t84337 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84337_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,0,0,3,6] [10] [] t84337 = true := by
  decide +kernel
def t84336 : CertTree := (.dual 10002 [(833,p 0x1320e61a314824418820c2),(834,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t84336_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,10,8,3,6] [] [] t84336 = true := by
  decide +kernel
def t84335 : CertTree := (.conflictDup 5 7 8 11)
theorem t84335_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,0,8,3,6] [] [] t84335 = true := by
  decide +kernel
def t84334 : CertTree := (.conflictDup 4 6 8 11)
theorem t84334_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,0,8,3,6] [] [] t84334 = true := by
  decide +kernel
def t84333 : CertTree := (.conflictDup 0 4 8 11)
theorem t84333_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,0,8,3,6] [] [] t84333 = true := by
  decide +kernel
def t84332 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84332_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,0,8,3,6] [10] [] t84332 = true := by
  decide +kernel
def t84331 : CertTree := (.branch false t121306 [(2,t121307),(4,t121308),(6,t121309)])
theorem t84331_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,8,10,3,6] [] [] t84331 = true := by
  dsimp only [t84331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121306_ok,t121307_ok,t121308_ok,t121309_ok]
  decide +kernel
def t84330 : CertTree := (.branch false t121302 [(2,t121303),(4,t121304),(8,t121305)])
theorem t84330_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,8,0,3,6] [] [] t84330 = true := by
  dsimp only [t84330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121302_ok,t121303_ok,t121304_ok,t121305_ok]
  decide +kernel
def t84329 : CertTree := (.branch false t121298 [(2,t121299),(6,t121300),(8,t121301)])
theorem t84329_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,8,0,3,6] [] [] t84329 = true := by
  dsimp only [t84329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121298_ok,t121299_ok,t121300_ok,t121301_ok]
  decide +kernel
def t84328 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t84328_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,8,0,3,6] [] [] t84328 = true := by
  decide +kernel
def t84327 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84327_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,8,0,3,6] [10] [] t84327 = true := by
  decide +kernel
def t84326 : CertTree := (.branch false t121294 [(2,t121295),(4,t121296),(7,t121297)])
theorem t84326_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,0,10,3,6] [] [] t84326 = true := by
  dsimp only [t84326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121294_ok,t121295_ok,t121296_ok,t121297_ok]
  decide +kernel
def t84325 : CertTree := (.branch false t121290 [(2,t121291),(4,t121292),(8,t121293)])
theorem t84325_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,10,0,3,6] [] [] t84325 = true := by
  dsimp only [t84325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121290_ok,t121291_ok,t121292_ok,t121293_ok]
  decide +kernel
def t84324 : CertTree := (.branch false t121286 [(2,t121287),(7,t121288),(8,t121289)])
theorem t84324_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,8,0,0,3,6] [] [] t84324 = true := by
  dsimp only [t84324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121286_ok,t121287_ok,t121288_ok,t121289_ok]
  decide +kernel
def t84323 : CertTree := (.conflictDup 0 3 5 7)
theorem t84323_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,8,0,0,3,6] [] [] t84323 = true := by
  decide +kernel
def t84322 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84322_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,0,0,3,6] [10] [] t84322 = true := by
  decide +kernel
def t48416 : CertTree := (.branch false t84357 [(2,t84358),(4,t84359),(6,t84360),(7,t84361)])
theorem t48416_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,0,9,3,5] [] [] t48416 = true := by
  dsimp only [t48416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84357_ok,t84358_ok,t84359_ok,t84360_ok,t84361_ok]
  decide +kernel
def t48415 : CertTree := (.branch false t84352 [(2,t84353),(4,t84354),(6,t84355),(8,t84356)])
theorem t48415_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,9,0,3,5] [] [] t48415 = true := by
  dsimp only [t48415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84352_ok,t84353_ok,t84354_ok,t84355_ok,t84356_ok]
  decide +kernel
def t48414 : CertTree := (.branch false t84347 [(2,t84348),(4,t84349),(7,t84350),(8,t84351)])
theorem t48414_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,9,0,0,3,5] [] [] t48414 = true := by
  dsimp only [t48414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84347_ok,t84348_ok,t84349_ok,t84350_ok,t84351_ok]
  decide +kernel
def t48413 : CertTree := (.dual 10004 [(417,p 0xbaeb94730839441c834618830c2),(625,p 0xbae890730739439c834418820c2),(833,p 0xaa239ce)] [])
theorem t48413_ok : checkTreeNode 12 85 10 [1,6,0,2,9,4,0,0,0,3,5] [] [] t48413 = true := by
  decide +kernel
def t48412 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t48412_ok : checkTreeNode 12 85 10 [1,6,9,2,0,4,0,0,0,3,5] [] [] t48412 = true := by
  decide +kernel
def t48411 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48411_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,0,0,0,3,5] [9] [] t48411 = true := by
  decide +kernel
def t48410 : CertTree := (.branch false t84342 [(2,t84343),(4,t84344),(6,t84345),(8,t84346)])
theorem t48410_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,7,0,3,6] [] [] t48410 = true := by
  dsimp only [t48410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84342_ok,t84343_ok,t84344_ok,t84345_ok,t84346_ok]
  decide +kernel
def t48409 : CertTree := (.branch false t84337 [(2,t84338),(4,t84339),(7,t84340),(8,t84341)])
theorem t48409_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,0,0,3,6] [] [] t48409 = true := by
  dsimp only [t48409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84337_ok,t84338_ok,t84339_ok,t84340_ok,t84341_ok]
  decide +kernel
def t48408 : CertTree := (.branch false t84332 [(2,t84333),(4,t84334),(6,t84335),(7,t84336)])
theorem t48408_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,0,8,3,6] [] [] t48408 = true := by
  dsimp only [t48408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84332_ok,t84333_ok,t84334_ok,t84335_ok,t84336_ok]
  decide +kernel
def t48407 : CertTree := (.branch false t84327 [(2,t84328),(4,t84329),(6,t84330),(8,t84331)])
theorem t48407_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,8,0,3,6] [] [] t48407 = true := by
  dsimp only [t48407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84327_ok,t84328_ok,t84329_ok,t84330_ok,t84331_ok]
  decide +kernel
def t48406 : CertTree := (.branch false t84322 [(2,t84323),(4,t84324),(7,t84325),(8,t84326)])
theorem t48406_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,0,0,3,6] [] [] t48406 = true := by
  dsimp only [t48406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84322_ok,t84323_ok,t84324_ok,t84325_ok,t84326_ok]
  decide +kernel
def t24854 : CertTree := (.branch false t48411 [(2,t48412),(4,t48413),(6,t48414),(7,t48415),(8,t48416)])
theorem t24854_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,0,0,0,3,5] [] [] t24854 = true := by
  dsimp only [t24854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48411_ok,t48412_ok,t48413_ok,t48414_ok,t48415_ok,t48416_ok]
  decide +kernel
def t24853 : CertTree := (.dual 9999 [(769,p 0x2689e31482c418820c2),(769,p 0x2689e314824418820c2),(770,p 0x1e6962948)] [])
theorem t24853_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,8,3,6] [] [] t24853 = true := by
  decide +kernel
def t24852 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t24852_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,7,0,3,6] [] [] t24852 = true := by
  decide +kernel
def t24851 : CertTree := (.advance 9 11 t48410)
theorem t24851_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,7,0,3,6] [] [] t24851 = true := by
  dsimp only [t24851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48410_ok]
  decide +kernel
def t24850 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24850_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,7,0,3,6] [] [] t24850 = true := by
  decide +kernel
def t24849 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t24849_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,7,0,3,6] [] [] t24849 = true := by
  decide +kernel
def t24848 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24848_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,0,3,6] [8] [] t24848 = true := by
  decide +kernel
def t24847 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t24847_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,8,3,6] [] [] t24847 = true := by
  decide +kernel
def t24846 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t24846_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,8,0,3,6] [] [] t24846 = true := by
  decide +kernel
def t24845 : CertTree := (.advance 9 11 t48409)
theorem t24845_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,7,0,0,3,6] [] [] t24845 = true := by
  dsimp only [t24845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48409_ok]
  decide +kernel
def t24844 : CertTree := (.dual 20 [(1,p 0xbae5a0e4c831441883c518828c2),(1,p 0xbae520e44731439882c518828c2),(1,p 0x94a4318c),(1,p 0x4a52)] [])
theorem t24844_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,7,0,0,3,6] [] [] t24844 = true := by
  decide +kernel
def t24843 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t24843_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,7,0,0,3,6] [] [] t24843 = true := by
  decide +kernel
def t24842 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24842_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,0,3,6] [8] [] t24842 = true := by
  decide +kernel
def t24841 : CertTree := (.advance 9 11 t48408)
theorem t24841_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,8,3,6] [] [] t24841 = true := by
  dsimp only [t24841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48408_ok]
  decide +kernel
def t24840 : CertTree := (.advance 9 11 t48407)
theorem t24840_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,8,0,3,6] [] [] t24840 = true := by
  dsimp only [t24840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48407_ok]
  decide +kernel
def t24839 : CertTree := (.advance 9 11 t48406)
theorem t24839_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,8,0,0,3,6] [] [] t24839 = true := by
  dsimp only [t24839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48406_ok]
  decide +kernel
def t24838 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t24838_ok : checkTreeNode 12 85 9 [1,4,0,2,8,7,0,0,0,3,6] [] [] t24838 = true := by
  decide +kernel
def t24837 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t24837_ok : checkTreeNode 12 85 9 [1,4,8,2,0,7,0,0,0,3,6] [] [] t24837 = true := by
  decide +kernel
def t24836 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24836_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,0,3,6] [8] [] t24836 = true := by
  decide +kernel
def t12115 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12115_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,7,6,3,5] [] [] t12115 = true := by
  decide +kernel
def t12114 : CertTree := (.dual 20 [(2,p 0x5cb41c4a0c3c72905922082),(3,p 0x2c529048a1082),(1,p 0xa1082)] [])
theorem t12114_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,7,0,6,3,5] [] [] t12114 = true := by
  decide +kernel
def t12113 : CertTree := (.conflictDup 3 5 8 10)
theorem t12113_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,0,0,6,3,5] [] [] t12113 = true := by
  decide +kernel
def t12112 : CertTree := (.conflictDup 2 4 8 10)
theorem t12112_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,0,0,6,3,5] [] [] t12112 = true := by
  decide +kernel
def t12111 : CertTree := (.conflictDup 0 2 9 11)
theorem t12111_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,0,0,6,3,5] [] [] t12111 = true := by
  decide +kernel
def t12110 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12110_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,0,0,6,3,5] [7] [] t12110 = true := by
  decide +kernel
def t12109 : CertTree := (.conflictDup 5 7 8 10)
theorem t12109_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,7,3,5] [] [] t12109 = true := by
  decide +kernel
def t12108 : CertTree := (.dual 10004 [(330,p 0xb96940b49c5a4c44829079a3082),(55,p 0xb96940b49c5a4c4482905922082),(714,p 0x5cb4a04a4e3c62905922082),(55,p 0x5cb4a04a4e3c62904922082),(879,p 0xa1082)] [])
theorem t12108_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,7,0,3,5] [] [] t12108 = true := by
  decide +kernel
def t12107 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t12107_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,6,0,0,3,5] [] [] t12107 = true := by
  decide +kernel
def t12106 : CertTree := (.dual 10001 [(60,p 0xbae4a0e21061e39481ca3162882),(181,p 0xbae4a0e21061e39481ca3122082),(964,p 0xbae4a0e21061e314814a3122082),(60,p 0xbaa4a0e21061e314814a3122082),(181,p 0xba6420e21061e314814a3122082),(120,p 0x2e890838d14a4122082),(121,p 0x9a2420e14a50e1882)] [])
theorem t12106_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,6,0,0,3,5] [] [] t12106 = true := by
  decide +kernel
def t12105 : CertTree := (.conflictDup 0 2 9 11)
theorem t12105_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,6,0,0,3,5] [] [] t12105 = true := by
  decide +kernel
def t12104 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t12104_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,6,0,0,3,5] [7] [] t12104 = true := by
  decide +kernel
def t12103 : CertTree := (.advance 9 11 t24854)
theorem t12103_ok : checkTreeNode 12 85 8 [1,6,0,2,0,4,0,0,0,3,5] [] [] t12103 = true := by
  dsimp only [t12103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24854_ok]
  decide +kernel
def t12102 : CertTree := (.dual 9998 [(769,p 0xbaa89e39482c418820c2),(769,p 0xaa279a314824418820c2),(770,p 0x2279a294a),(769,p 0x79a294a)] [])
theorem t12102_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,7,3,6] [] [] t12102 = true := by
  decide +kernel
def t12101 : CertTree := (.branch false t24848 [(2,t24849),(4,t24850),(5,t24851),(6,t24852),(8,t24853)])
theorem t12101_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,7,0,3,6] [] [] t12101 = true := by
  dsimp only [t12101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24848_ok,t24849_ok,t24850_ok,t24851_ok,t24852_ok,t24853_ok]
  decide +kernel
def t12100 : CertTree := (.branch false t24842 [(2,t24843),(4,t24844),(5,t24845),(7,t24846),(8,t24847)])
theorem t12100_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,7,0,0,3,6] [] [] t12100 = true := by
  dsimp only [t12100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24842_ok,t24843_ok,t24844_ok,t24845_ok,t24846_ok,t24847_ok]
  decide +kernel
def t12099 : CertTree := (.branch false t24836 [(2,t24837),(4,t24838),(6,t24839),(7,t24840),(8,t24841)])
theorem t12099_ok : checkTreeNode 12 85 8 [1,4,0,2,0,7,0,0,0,3,6] [] [] t12099 = true := by
  dsimp only [t12099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24836_ok,t24837_ok,t24838_ok,t24839_ok,t24840_ok,t24841_ok]
  decide +kernel
def t12098 : CertTree := (.conflictDup 3 5 9 11)
theorem t12098_ok : checkTreeNode 12 85 8 [1,4,0,2,7,0,0,0,0,3,6] [] [] t12098 = true := by
  decide +kernel
def t12097 : CertTree := (.conflictDup 2 4 9 11)
theorem t12097_ok : checkTreeNode 12 85 8 [1,4,7,2,0,0,0,0,0,3,6] [] [] t12097 = true := by
  decide +kernel
def t12096 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t12096_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,0,3,6] [7] [] t12096 = true := by
  decide +kernel
def t5064 : CertTree := (.branch false t12110 [(1,t12111),(2,t12112),(4,t12113),(6,t12114),(7,t12115)])
theorem t5064_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,6,3,5] [] [] t5064 = true := by
  dsimp only [t5064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12110_ok,t12111_ok,t12112_ok,t12113_ok,t12114_ok,t12115_ok]
  decide +kernel
def t5063 : CertTree := (.dual 10004 [(556,p 0x172d282e59cc44829069a3082),(555,p 0x172d282241cc3462904922082),(1111,p 0x1084)] [])
theorem t5063_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,6,0,3,5] [] [] t5063 = true := by
  decide +kernel
def t5062 : CertTree := (.branch false t12104 [(1,t12105),(2,t12106),(4,t12107),(7,t12108),(8,t12109)])
theorem t5062_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,6,0,0,3,5] [] [] t5062 = true := by
  dsimp only [t5062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12104_ok,t12105_ok,t12106_ok,t12107_ok,t12108_ok,t12109_ok]
  decide +kernel
def t5061 : CertTree := (.conflictDup 3 5 9 11)
theorem t5061_ok : checkTreeNode 12 85 7 [1,0,0,2,6,4,0,0,0,3,5] [] [] t5061 = true := by
  decide +kernel
def t5060 : CertTree := (.conflictDup 2 4 9 11)
theorem t5060_ok : checkTreeNode 12 85 7 [1,0,6,2,0,4,0,0,0,3,5] [] [] t5060 = true := by
  decide +kernel
def t5059 : CertTree := (.advance 0 2 t12103)
theorem t5059_ok : checkTreeNode 12 85 7 [1,6,0,2,0,4,0,0,0,3,5] [] [] t5059 = true := by
  dsimp only [t5059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12103_ok]
  decide +kernel
def t5058 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5058_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,0,0,0,3,5] [6] [] t5058 = true := by
  decide +kernel
def t5057 : CertTree := (.branch false t12096 [(2,t12097),(4,t12098),(5,t12099),(6,t12100),(7,t12101),(8,t12102)])
theorem t5057_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,0,3,6] [] [] t5057 = true := by
  dsimp only [t5057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12096_ok,t12097_ok,t12098_ok,t12099_ok,t12100_ok,t12101_ok,t12102_ok]
  decide +kernel
def t5056 : CertTree := (.dual 10002 [(1667,p 0xb96b50b5a4aa679a314824418820c2),(1666,p 0x172d6a2279a294a),(1667,p 0xb5ac79a294a)] [])
theorem t5056_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,6,3,0] [] [] t5056 = true := by
  decide +kernel
def t5055 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a9a239482c518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(1,p 0xb5ac318c)] [])
theorem t5055_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,6,0,3,0] [] [] t5055 = true := by
  decide +kernel
def t5054 : CertTree := (.dual 7 [(1,p 0xb96b51754a41c89e39482c418820c2)] [])
theorem t5054_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,6,0,0,3,0] [] [] t5054 = true := by
  decide +kernel
def t5053 : CertTree := (.dual 8 [(1,p 0xb96b5175d520e61e39482c518820c2),(4,p 0x5ad6)] [])
theorem t5053_ok : checkTreeNode 12 85 7 [1,4,0,2,0,6,0,0,0,3,0] [] [] t5053 = true := by
  decide +kernel
def t5052 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t5052_ok : checkTreeNode 12 85 7 [1,4,0,2,6,0,0,0,0,3,0] [] [] t5052 = true := by
  decide +kernel
def t5051 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t5051_ok : checkTreeNode 12 85 7 [1,4,6,2,0,0,0,0,0,3,0] [] [] t5051 = true := by
  decide +kernel
def t5050 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t5050_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,0,3,0] [6] [] t5050 = true := by
  decide +kernel
def t1791 : CertTree := (.branch false t5058 [(1,t5059),(2,t5060),(4,t5061),(6,t5062),(7,t5063),(8,t5064)])
theorem t1791_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,0,3,5] [] [] t1791 = true := by
  dsimp only [t1791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5058_ok,t5059_ok,t5060_ok,t5061_ok,t5062_ok,t5063_ok,t5064_ok]
  decide +kernel
def t1790 : CertTree := (.dual 10001 [(1111,p 0xb96b50b5a4ba649cc3c72905922082),(556,p 0xb96b50b5a499e39cc34629048e1882),(555,p 0x2d6b0a1082)] [])
theorem t1790_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,5,3,0] [] [] t1790 = true := by
  decide +kernel
def t1789 : CertTree := (.dual 9998 [(588,p 0xb96b5172d282e49cc4482906962882),(588,p 0xb96b5172d282641cc3462905922082),(589,p 0x172d6a0a1082),(294,p 0x2d6b0a1082)] [])
theorem t1789_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,5,0,3,0] [] [] t1789 = true := by
  decide +kernel
def t1788 : CertTree := (.dual 10003 [(1429,p 0xb96b51754a41c420c3c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t1788_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,5,0,0,3,0] [] [] t1788 = true := by
  decide +kernel
def t1787 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t1787_ok : checkTreeNode 12 85 6 [1,0,0,2,5,4,0,0,0,3,0] [] [] t1787 = true := by
  decide +kernel
def t1786 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t1786_ok : checkTreeNode 12 85 6 [1,0,5,2,0,4,0,0,0,3,0] [] [] t1786 = true := by
  decide +kernel
def t1785 : CertTree := (.dual 10003 [(233,p 0xb96b5175d72ce62641483c618830c2),(465,p 0xb96b5175d120e61e394824418820c2),(232,p 0xb96b5175d120e61e314824418820c2),(465,p 0xb96b51755120e61e314824418820c2),(465,p 0xb5ac4a52),(3954,p 0x5ad6)] [])
theorem t1785_ok : checkTreeNode 12 85 6 [1,5,0,2,0,4,0,0,0,3,0] [] [] t1785 = true := by
  decide +kernel
def t1784 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc4472906962882),(1,p 0x172d6a2eba641cc3c62905922082),(2,p 0x172d6a2eba241cc3c62904922082),(3,p 0x172d6a2e8a239cc34529038e1882),(1,p 0x172d6a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t1784_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,0,0,0,3,0] [5] [] t1784 = true := by
  decide +kernel
def t1783 : CertTree := (.branch false t5050 [(2,t5051),(4,t5052),(5,t5053),(6,t5054),(7,t5055),(8,t5056),(10,t5057)])
theorem t1783_ok : checkTreeNode 12 85 6 [1,4,0,2,0,0,0,0,0,3,0] [] [] t1783 = true := by
  dsimp only [t1783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5050_ok,t5051_ok,t5052_ok,t5053_ok,t5054_ok,t5055_ok,t5056_ok,t5057_ok]
  decide +kernel
def t485 : CertTree := (.branch false t1784 [(1,t1785),(2,t1786),(4,t1787),(6,t1788),(7,t1789),(8,t1790),(10,t1791)])
theorem t485_ok : checkTreeNode 12 85 5 [1,0,0,2,0,4,0,0,0,3,0] [] [] t485 = true := by
  dsimp only [t485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1784_ok,t1785_ok,t1786_ok,t1787_ok,t1788_ok,t1789_ok,t1790_ok,t1791_ok]
  decide +kernel
def t484 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t484_ok : checkTreeNode 12 85 5 [1,0,0,2,4,0,0,0,0,3,0] [] [] t484 = true := by
  decide +kernel
def t483 : CertTree := (.dual 10001 [(60,p 0x172d6a2eba689e39481ca3162882),(181,p 0x172d6a2eba689e39481ca3122082),(964,p 0x172d6a2eba689e314814a3122082),(60,p 0x172d6a2eaa689e314814a3122082),(181,p 0x172d6a2e9a289e314814a3122082),(120,p 0xb96b5174513cd14a4122082),(121,p 0x2e5ad44d144f14a50e1882)] [])
theorem t483_ok : checkTreeNode 12 85 5 [1,0,4,2,0,0,0,0,0,3,0] [] [] t483 = true := by
  decide +kernel
def t482 : CertTree := (.advance 0 2 t1783)
theorem t482_ok : checkTreeNode 12 85 5 [1,4,0,2,0,0,0,0,0,3,0] [] [] t482 = true := by
  dsimp only [t482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1783_ok]
  decide +kernel
end Pure12L85
