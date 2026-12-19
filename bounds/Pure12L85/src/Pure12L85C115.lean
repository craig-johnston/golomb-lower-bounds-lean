import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210153 : CertTree := (.conflictDup 0 4 7 9)
theorem t210153_ok : checkTreeNode 12 85 16 [3,8,12,1,0,4,6,15,9,5,2] [] [] t210153 = true := by
  decide +kernel
def t210152 : CertTree := (.conflictDup 3 5 8 11)
theorem t210152_ok : checkTreeNode 12 85 16 [3,8,12,1,15,4,6,0,9,5,2] [] [] t210152 = true := by
  decide +kernel
def t210151 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210151_ok : checkTreeNode 12 85 16 [3,8,12,1,0,4,6,0,9,5,2] [15] [] t210151 = true := by
  decide +kernel
def t207779 : CertTree := (.branch false t210151 [(4,t210152),(7,t210153)])
theorem t207779_ok : checkTreeNode 12 85 15 [3,8,12,1,0,4,6,0,9,5,2] [] [] t207779 = true := by
  dsimp only [t207779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210151_ok,t210152_ok,t210153_ok]
  decide +kernel
def t201068 : CertTree := (.advance 8 10 t207779)
theorem t201068_ok : checkTreeNode 12 85 14 [3,8,12,1,0,4,6,0,9,5,2] [] [] t201068 = true := by
  dsimp only [t201068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207779_ok]
  decide +kernel
def t201067 : CertTree := (.conflictDup 5 7 8 10)
theorem t201067_ok : checkTreeNode 12 85 14 [3,6,0,1,10,4,13,8,12,5,2] [] [] t201067 = true := by
  decide +kernel
def t201066 : CertTree := (.conflictDup 1 3 8 11)
theorem t201066_ok : checkTreeNode 12 85 14 [3,6,13,1,10,4,0,8,12,5,2] [] [] t201066 = true := by
  decide +kernel
def t201065 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201065_ok : checkTreeNode 12 85 14 [3,6,0,1,10,4,0,8,12,5,2] [13] [] t201065 = true := by
  decide +kernel
def t201064 : CertTree := (.conflictDup 4 6 8 11)
theorem t201064_ok : checkTreeNode 12 85 14 [3,6,0,1,13,4,8,11,10,5,2] [] [] t201064 = true := by
  decide +kernel
def t201063 : CertTree := (.conflictDup 1 3 6 8)
theorem t201063_ok : checkTreeNode 12 85 14 [3,6,13,1,0,4,8,11,10,5,2] [] [] t201063 = true := by
  decide +kernel
def t201062 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201062_ok : checkTreeNode 12 85 14 [3,6,0,1,0,4,8,11,10,5,2] [13] [] t201062 = true := by
  decide +kernel
def t185297 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t185297_ok : checkTreeNode 12 85 13 [3,8,0,1,0,4,6,12,9,5,2] [] [] t185297 = true := by
  decide +kernel
def t185296 : CertTree := (.conflictDup 4 6 8 11)
theorem t185296_ok : checkTreeNode 12 85 13 [3,8,0,1,12,4,6,0,9,5,2] [] [] t185296 = true := by
  decide +kernel
def t185295 : CertTree := (.advance 2 4 t201068)
theorem t185295_ok : checkTreeNode 12 85 13 [3,8,12,1,0,4,6,0,9,5,2] [] [] t185295 = true := by
  dsimp only [t185295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201068_ok]
  decide +kernel
def t185294 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185294_ok : checkTreeNode 12 85 13 [3,8,0,1,0,4,6,0,9,5,2] [12] [] t185294 = true := by
  decide +kernel
def t185293 : CertTree := (.conflictDup 3 5 8 10)
theorem t185293_ok : checkTreeNode 12 85 13 [3,6,0,1,12,4,10,11,8,5,2] [] [] t185293 = true := by
  decide +kernel
def t185292 : CertTree := (.conflictDup 2 4 8 10)
theorem t185292_ok : checkTreeNode 12 85 13 [3,6,12,1,0,4,10,11,8,5,2] [] [] t185292 = true := by
  decide +kernel
def t185291 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185291_ok : checkTreeNode 12 85 13 [3,6,0,1,0,4,10,11,8,5,2] [12] [] t185291 = true := by
  decide +kernel
def t185290 : CertTree := (.branch false t201065 [(2,t201066),(6,t201067)])
theorem t185290_ok : checkTreeNode 12 85 13 [3,6,0,1,10,4,0,8,12,5,2] [] [] t185290 = true := by
  dsimp only [t185290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201065_ok,t201066_ok,t201067_ok]
  decide +kernel
def t185289 : CertTree := (.dual 12 [(1,p 0xb96940b49c4a4c34618830c2)] [])
theorem t185289_ok : checkTreeNode 12 85 13 [3,6,0,1,10,4,12,8,0,5,2] [] [] t185289 = true := by
  decide +kernel
def t185288 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185288_ok : checkTreeNode 12 85 13 [3,6,12,1,10,4,0,8,0,5,2] [] [] t185288 = true := by
  decide +kernel
def t185287 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185287_ok : checkTreeNode 12 85 13 [3,6,0,1,10,4,0,8,0,5,2] [12] [] t185287 = true := by
  decide +kernel
def t185286 : CertTree := (.branch false t201062 [(2,t201063),(4,t201064)])
theorem t185286_ok : checkTreeNode 12 85 13 [3,6,0,1,0,4,8,11,10,5,2] [] [] t185286 = true := by
  dsimp only [t185286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201062_ok,t201063_ok,t201064_ok]
  decide +kernel
def t185285 : CertTree := (.conflictDup 6 8 8 10)
theorem t185285_ok : checkTreeNode 12 85 13 [3,7,0,1,0,4,5,12,11,6,2] [] [] t185285 = true := by
  decide +kernel
def t185284 : CertTree := (.conflictDup 3 6 8 10)
theorem t185284_ok : checkTreeNode 12 85 13 [3,7,0,1,12,4,5,0,11,6,2] [] [] t185284 = true := by
  decide +kernel
def t185283 : CertTree := (.conflictDup 1 3 8 11)
theorem t185283_ok : checkTreeNode 12 85 13 [3,7,12,1,0,4,5,0,11,6,2] [] [] t185283 = true := by
  decide +kernel
def t185282 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185282_ok : checkTreeNode 12 85 13 [3,7,0,1,0,4,5,0,11,6,2] [12] [] t185282 = true := by
  decide +kernel
def t185281 : CertTree := (.conflictDup 6 8 8 10)
theorem t185281_ok : checkTreeNode 12 85 13 [3,5,0,1,0,4,6,12,11,7,2] [] [] t185281 = true := by
  decide +kernel
def t185280 : CertTree := (.dual 10004 [(667,p 0x172d0716830841442083c618830c2),(666,p 0x842020c6)] [])
theorem t185280_ok : checkTreeNode 12 85 13 [3,5,0,1,12,4,6,0,11,7,2] [] [] t185280 = true := by
  decide +kernel
def t185279 : CertTree := (.conflictDup 0 3 8 11)
theorem t185279_ok : checkTreeNode 12 85 13 [3,5,12,1,0,4,6,0,11,7,2] [] [] t185279 = true := by
  decide +kernel
def t185278 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185278_ok : checkTreeNode 12 85 13 [3,5,0,1,0,4,6,0,11,7,2] [12] [] t185278 = true := by
  decide +kernel
def t185277 : CertTree := (.conflictDup 5 8 8 11)
theorem t185277_ok : checkTreeNode 12 85 13 [3,5,0,1,0,4,6,11,12,7,2] [] [] t185277 = true := by
  decide +kernel
def t185276 : CertTree := (.conflictDup 3 6 6 8)
theorem t185276_ok : checkTreeNode 12 85 13 [3,5,0,1,12,4,6,11,0,7,2] [] [] t185276 = true := by
  decide +kernel
def t185275 : CertTree := (.conflictDup 1 3 6 8)
theorem t185275_ok : checkTreeNode 12 85 13 [3,5,12,1,0,4,6,11,0,7,2] [] [] t185275 = true := by
  decide +kernel
def t185274 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185274_ok : checkTreeNode 12 85 13 [3,5,0,1,0,4,6,11,0,7,2] [12] [] t185274 = true := by
  decide +kernel
def t156458 : CertTree := (.branch false t185294 [(2,t185295),(4,t185296),(7,t185297)])
theorem t156458_ok : checkTreeNode 12 85 12 [3,8,0,1,0,4,6,0,9,5,2] [] [] t156458 = true := by
  dsimp only [t156458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185294_ok,t185295_ok,t185296_ok,t185297_ok]
  decide +kernel
def t156457 : CertTree := (.conflictDup 5 7 8 11)
theorem t156457_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,11,10,8,5,2] [] [] t156457 = true := by
  decide +kernel
def t156456 : CertTree := (.conflictDup 4 6 8 11)
theorem t156456_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,0,10,8,5,2] [] [] t156456 = true := by
  decide +kernel
def t156455 : CertTree := (.conflictDup 1 4 7 9)
theorem t156455_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,0,10,8,5,2] [] [] t156455 = true := by
  decide +kernel
def t156454 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156454_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,0,10,8,5,2] [11] [] t156454 = true := by
  decide +kernel
def t156453 : CertTree := (.branch false t185291 [(2,t185292),(4,t185293)])
theorem t156453_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,10,11,8,5,2] [] [] t156453 = true := by
  dsimp only [t156453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185291_ok,t185292_ok,t185293_ok]
  decide +kernel
def t156452 : CertTree := (.conflictDup 4 6 8 11)
theorem t156452_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,10,0,8,5,2] [] [] t156452 = true := by
  decide +kernel
def t156451 : CertTree := (.dual 9999 [(3333,p 0x29081a2948)] [])
theorem t156451_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,10,0,8,5,2] [] [] t156451 = true := by
  decide +kernel
def t156450 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156450_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,10,0,8,5,2] [11] [] t156450 = true := by
  decide +kernel
def t156449 : CertTree := (.conflictDup 5 7 8 10)
theorem t156449_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,11,8,10,5,2] [] [] t156449 = true := by
  decide +kernel
def t156448 : CertTree := (.conflictDup 4 6 8 10)
theorem t156448_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,0,8,10,5,2] [] [] t156448 = true := by
  decide +kernel
def t156447 : CertTree := (.conflictDup 1 3 8 11)
theorem t156447_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,0,8,10,5,2] [] [] t156447 = true := by
  decide +kernel
def t156446 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156446_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,0,8,10,5,2] [11] [] t156446 = true := by
  decide +kernel
def t156445 : CertTree := (.conflictDup 6 8 8 11)
theorem t156445_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,10,8,11,5,2] [] [] t156445 = true := by
  decide +kernel
def t156444 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t156444_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,10,8,0,5,2] [] [] t156444 = true := by
  decide +kernel
def t156443 : CertTree := (.conflictDup 1 4 6 8)
theorem t156443_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,10,8,0,5,2] [] [] t156443 = true := by
  decide +kernel
def t156442 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156442_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,10,8,0,5,2] [11] [] t156442 = true := by
  decide +kernel
def t156441 : CertTree := (.branch false t185287 [(2,t185288),(6,t185289),(8,t185290)])
theorem t156441_ok : checkTreeNode 12 85 12 [3,6,0,1,10,4,0,8,0,5,2] [] [] t156441 = true := by
  dsimp only [t156441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185287_ok,t185288_ok,t185289_ok,t185290_ok]
  decide +kernel
def t156440 : CertTree := (.advance 5 7 t185286)
theorem t156440_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,8,11,10,5,2] [] [] t156440 = true := by
  dsimp only [t156440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185286_ok]
  decide +kernel
def t156439 : CertTree := (.conflictDup 4 6 8 10)
theorem t156439_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,8,0,10,5,2] [] [] t156439 = true := by
  decide +kernel
def t156438 : CertTree := (.conflictDup 1 3 8 11)
theorem t156438_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,8,0,10,5,2] [] [] t156438 = true := by
  decide +kernel
def t156437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156437_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,8,0,10,5,2] [11] [] t156437 = true := by
  decide +kernel
def t156436 : CertTree := (.conflictDup 6 8 8 11)
theorem t156436_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,8,10,11,5,2] [] [] t156436 = true := by
  decide +kernel
def t156435 : CertTree := (.conflictDup 3 5 5 7)
theorem t156435_ok : checkTreeNode 12 85 12 [3,6,0,1,11,4,8,10,0,5,2] [] [] t156435 = true := by
  decide +kernel
def t156434 : CertTree := (.conflictDup 1 4 6 8)
theorem t156434_ok : checkTreeNode 12 85 12 [3,6,11,1,0,4,8,10,0,5,2] [] [] t156434 = true := by
  decide +kernel
def t156433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156433_ok : checkTreeNode 12 85 12 [3,6,0,1,0,4,8,10,0,5,2] [11] [] t156433 = true := by
  decide +kernel
def t156432 : CertTree := (.branch false t185282 [(2,t185283),(4,t185284),(7,t185285)])
theorem t156432_ok : checkTreeNode 12 85 12 [3,7,0,1,0,4,5,0,11,6,2] [] [] t156432 = true := by
  dsimp only [t156432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185282_ok,t185283_ok,t185284_ok,t185285_ok]
  decide +kernel
def t156431 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d262241483c618828c2),(1,p 0x5cb4a0524e25261e39482c418820c2)] [])
theorem t156431_ok : checkTreeNode 12 85 12 [3,7,0,1,0,4,5,11,0,6,2] [] [] t156431 = true := by
  decide +kernel
def t156430 : CertTree := (.dual 10001 [(435,p 0x5d72d07168308414420834618828c2),(869,p 0x174c841c420c24418818c2),(435,p 0x1721080e18c4)] [])
theorem t156430_ok : checkTreeNode 12 85 12 [3,7,0,1,11,4,5,0,0,6,2] [] [] t156430 = true := by
  decide +kernel
def t156429 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t156429_ok : checkTreeNode 12 85 12 [3,7,11,1,0,4,5,0,0,6,2] [] [] t156429 = true := by
  decide +kernel
def t156428 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156428_ok : checkTreeNode 12 85 12 [3,7,0,1,0,4,5,0,0,6,2] [11] [] t156428 = true := by
  decide +kernel
def t156427 : CertTree := (.conflictDup 5 7 8 11)
theorem t156427_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,11,10,6,7,2] [] [] t156427 = true := by
  decide +kernel
def t156426 : CertTree := (.conflictDup 4 6 8 11)
theorem t156426_ok : checkTreeNode 12 85 12 [3,5,0,1,11,4,0,10,6,7,2] [] [] t156426 = true := by
  decide +kernel
def t156425 : CertTree := (.conflictDup 1 3 7 9)
theorem t156425_ok : checkTreeNode 12 85 12 [3,5,11,1,0,4,0,10,6,7,2] [] [] t156425 = true := by
  decide +kernel
def t156424 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156424_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,0,10,6,7,2] [11] [] t156424 = true := by
  decide +kernel
def t156423 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t156423_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,10,11,6,7,2] [] [] t156423 = true := by
  decide +kernel
def t156422 : CertTree := (.conflictDup 4 6 8 11)
theorem t156422_ok : checkTreeNode 12 85 12 [3,5,0,1,11,4,10,0,6,7,2] [] [] t156422 = true := by
  decide +kernel
def t156421 : CertTree := (.dual 10000 [(1667,p 0x22420e21061a2948),(1666,p 0x44841c314a),(1667,p 0x8420294a)] [])
theorem t156421_ok : checkTreeNode 12 85 12 [3,5,11,1,0,4,10,0,6,7,2] [] [] t156421 = true := by
  decide +kernel
def t156420 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156420_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,10,0,6,7,2] [11] [] t156420 = true := by
  decide +kernel
def t156419 : CertTree := (.conflictDup 6 8 8 10)
theorem t156419_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,11,6,10,7,2] [] [] t156419 = true := by
  decide +kernel
def t156418 : CertTree := (.conflictDup 3 6 7 9)
theorem t156418_ok : checkTreeNode 12 85 12 [3,5,0,1,11,4,0,6,10,7,2] [] [] t156418 = true := by
  decide +kernel
def t156417 : CertTree := (.conflictDup 0 3 8 11)
theorem t156417_ok : checkTreeNode 12 85 12 [3,5,11,1,0,4,0,6,10,7,2] [] [] t156417 = true := by
  decide +kernel
def t156416 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156416_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,0,6,10,7,2] [11] [] t156416 = true := by
  decide +kernel
def t156415 : CertTree := (.conflictDup 5 8 8 11)
theorem t156415_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,10,6,11,7,2] [] [] t156415 = true := by
  decide +kernel
def t156414 : CertTree := (.conflictDup 3 6 6 8)
theorem t156414_ok : checkTreeNode 12 85 12 [3,5,0,1,11,4,10,6,0,7,2] [] [] t156414 = true := by
  decide +kernel
def t156413 : CertTree := (.conflictDup 1 3 6 8)
theorem t156413_ok : checkTreeNode 12 85 12 [3,5,11,1,0,4,10,6,0,7,2] [] [] t156413 = true := by
  decide +kernel
def t156412 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156412_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,10,6,0,7,2] [11] [] t156412 = true := by
  decide +kernel
def t156411 : CertTree := (.branch false t185278 [(2,t185279),(4,t185280),(7,t185281)])
theorem t156411_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,6,0,11,7,2] [] [] t156411 = true := by
  dsimp only [t156411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185278_ok,t185279_ok,t185280_ok,t185281_ok]
  decide +kernel
def t156410 : CertTree := (.branch false t185274 [(2,t185275),(4,t185276),(8,t185277)])
theorem t156410_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,6,11,0,7,2] [] [] t156410 = true := by
  dsimp only [t156410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185274_ok,t185275_ok,t185276_ok,t185277_ok]
  decide +kernel
def t156409 : CertTree := (.dual 10001 [(435,p 0x5d72d07168308414420834618828c2),(869,p 0x174c841c420c24418818c2),(435,p 0x1721080e18c4)] [])
theorem t156409_ok : checkTreeNode 12 85 12 [3,5,0,1,11,4,6,0,0,7,2] [] [] t156409 = true := by
  decide +kernel
def t156408 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t156408_ok : checkTreeNode 12 85 12 [3,5,11,1,0,4,6,0,0,7,2] [] [] t156408 = true := by
  decide +kernel
def t156407 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156407_ok : checkTreeNode 12 85 12 [3,5,0,1,0,4,6,0,0,7,2] [11] [] t156407 = true := by
  decide +kernel
def t116478 : CertTree := (.advance 0 2 t156458)
theorem t116478_ok : checkTreeNode 12 85 11 [3,8,0,1,0,4,6,0,9,5,2] [] [] t116478 = true := by
  dsimp only [t116478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156458_ok]
  decide +kernel
def t116477 : CertTree := (.branch false t156454 [(2,t156455),(4,t156456),(6,t156457)])
theorem t116477_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,0,10,8,5,2] [] [] t116477 = true := by
  dsimp only [t116477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156454_ok,t156455_ok,t156456_ok,t156457_ok]
  decide +kernel
def t116476 : CertTree := (.branch false t156450 [(2,t156451),(4,t156452),(7,t156453)])
theorem t116476_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,10,0,8,5,2] [] [] t116476 = true := by
  dsimp only [t116476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156450_ok,t156451_ok,t156452_ok,t156453_ok]
  decide +kernel
def t116475 : CertTree := (.conflictDup 3 6 8 11)
theorem t116475_ok : checkTreeNode 12 85 11 [3,6,0,1,10,4,0,0,8,5,2] [] [] t116475 = true := by
  decide +kernel
def t116474 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t116474_ok : checkTreeNode 12 85 11 [3,6,10,1,0,4,0,0,8,5,2] [] [] t116474 = true := by
  decide +kernel
def t116473 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116473_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,0,0,8,5,2] [10] [] t116473 = true := by
  decide +kernel
def t116472 : CertTree := (.branch false t156446 [(2,t156447),(4,t156448),(6,t156449)])
theorem t116472_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,0,8,10,5,2] [] [] t116472 = true := by
  dsimp only [t116472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156446_ok,t156447_ok,t156448_ok,t156449_ok]
  decide +kernel
def t116471 : CertTree := (.branch false t156442 [(2,t156443),(4,t156444),(8,t156445)])
theorem t116471_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,10,8,0,5,2] [] [] t116471 = true := by
  dsimp only [t116471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156442_ok,t156443_ok,t156444_ok,t156445_ok]
  decide +kernel
def t116470 : CertTree := (.advance 3 5 t156441)
theorem t116470_ok : checkTreeNode 12 85 11 [3,6,0,1,10,4,0,8,0,5,2] [] [] t116470 = true := by
  dsimp only [t116470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156441_ok]
  decide +kernel
def t116469 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116469_ok : checkTreeNode 12 85 11 [3,6,10,1,0,4,0,8,0,5,2] [] [] t116469 = true := by
  decide +kernel
def t116468 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116468_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,0,8,0,5,2] [10] [] t116468 = true := by
  decide +kernel
def t116467 : CertTree := (.branch false t156437 [(2,t156438),(4,t156439),(7,t156440)])
theorem t116467_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,8,0,10,5,2] [] [] t116467 = true := by
  dsimp only [t116467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156437_ok,t156438_ok,t156439_ok,t156440_ok]
  decide +kernel
def t116466 : CertTree := (.branch false t156433 [(2,t156434),(4,t156435),(8,t156436)])
theorem t116466_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,8,10,0,5,2] [] [] t116466 = true := by
  dsimp only [t116466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156433_ok,t156434_ok,t156435_ok,t156436_ok]
  decide +kernel
def t116465 : CertTree := (.dual 10003 [(1429,p 0x175c841c420c2c418820c2),(1428,p 0x264210)] [])
theorem t116465_ok : checkTreeNode 12 85 11 [3,6,0,1,10,4,8,0,0,5,2] [] [] t116465 = true := by
  decide +kernel
def t116464 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t116464_ok : checkTreeNode 12 85 11 [3,6,10,1,0,4,8,0,0,5,2] [] [] t116464 = true := by
  decide +kernel
def t116463 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116463_ok : checkTreeNode 12 85 11 [3,6,0,1,0,4,8,0,0,5,2] [10] [] t116463 = true := by
  decide +kernel
def t116462 : CertTree := (.branch false t156428 [(2,t156429),(4,t156430),(7,t156431),(8,t156432)])
theorem t116462_ok : checkTreeNode 12 85 11 [3,7,0,1,0,4,5,0,0,6,2] [] [] t116462 = true := by
  dsimp only [t116462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156428_ok,t156429_ok,t156430_ok,t156431_ok,t156432_ok]
  decide +kernel
def t116461 : CertTree := (.branch false t156424 [(2,t156425),(4,t156426),(6,t156427)])
theorem t116461_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,0,10,6,7,2] [] [] t116461 = true := by
  dsimp only [t116461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156424_ok,t156425_ok,t156426_ok,t156427_ok]
  decide +kernel
def t116460 : CertTree := (.branch false t156420 [(2,t156421),(4,t156422),(7,t156423)])
theorem t116460_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,10,0,6,7,2] [] [] t116460 = true := by
  dsimp only [t116460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156420_ok,t156421_ok,t156422_ok,t156423_ok]
  decide +kernel
def t116459 : CertTree := (.conflictDup 3 6 8 11)
theorem t116459_ok : checkTreeNode 12 85 11 [3,5,0,1,10,4,0,0,6,7,2] [] [] t116459 = true := by
  decide +kernel
def t116458 : CertTree := (.conflictDup 1 3 8 11)
theorem t116458_ok : checkTreeNode 12 85 11 [3,5,10,1,0,4,0,0,6,7,2] [] [] t116458 = true := by
  decide +kernel
def t116457 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116457_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,0,0,6,7,2] [10] [] t116457 = true := by
  decide +kernel
def t116456 : CertTree := (.branch false t156416 [(2,t156417),(4,t156418),(6,t156419)])
theorem t116456_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,0,6,10,7,2] [] [] t116456 = true := by
  dsimp only [t116456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156416_ok,t156417_ok,t156418_ok,t156419_ok]
  decide +kernel
def t116455 : CertTree := (.branch false t156412 [(2,t156413),(4,t156414),(8,t156415)])
theorem t116455_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,10,6,0,7,2] [] [] t116455 = true := by
  dsimp only [t116455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156412_ok,t156413_ok,t156414_ok,t156415_ok]
  decide +kernel
def t116454 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116454_ok : checkTreeNode 12 85 11 [3,5,0,1,10,4,0,6,0,7,2] [] [] t116454 = true := by
  decide +kernel
def t116453 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116453_ok : checkTreeNode 12 85 11 [3,5,10,1,0,4,0,6,0,7,2] [] [] t116453 = true := by
  decide +kernel
def t116452 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116452_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,0,6,0,7,2] [10] [] t116452 = true := by
  decide +kernel
def t116451 : CertTree := (.branch false t156407 [(2,t156408),(4,t156409),(7,t156410),(8,t156411)])
theorem t116451_ok : checkTreeNode 12 85 11 [3,5,0,1,0,4,6,0,0,7,2] [] [] t116451 = true := by
  dsimp only [t116451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156407_ok,t156408_ok,t156409_ok,t156410_ok,t156411_ok]
  decide +kernel
def t77345 : CertTree := (.advance 5 7 t116478)
theorem t77345_ok : checkTreeNode 12 85 10 [3,8,0,1,0,4,6,0,9,5,2] [] [] t77345 = true := by
  dsimp only [t77345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116478_ok]
  decide +kernel
def t77344 : CertTree := (.dual 5002 [(326,p 0x5cb4a05a4e2d262241483c518828c2),(109,p 0x5cb4a05a4e25261e39482c418820c2),(326,p 0x20c6)] [])
theorem t77344_ok : checkTreeNode 12 85 10 [3,8,0,1,0,4,6,9,0,5,2] [] [] t77344 = true := by
  decide +kernel
def t77343 : CertTree := (.conflictDup 3 5 5 7)
theorem t77343_ok : checkTreeNode 12 85 10 [3,8,0,1,9,4,6,0,0,5,2] [] [] t77343 = true := by
  decide +kernel
def t77342 : CertTree := (.conflictDup 2 4 5 7)
theorem t77342_ok : checkTreeNode 12 85 10 [3,8,9,1,0,4,6,0,0,5,2] [] [] t77342 = true := by
  decide +kernel
def t77341 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77341_ok : checkTreeNode 12 85 10 [3,8,0,1,0,4,6,0,0,5,2] [9] [] t77341 = true := by
  decide +kernel
def t77340 : CertTree := (.branch false t116473 [(2,t116474),(4,t116475),(6,t116476),(7,t116477)])
theorem t77340_ok : checkTreeNode 12 85 10 [3,6,0,1,0,4,0,0,8,5,2] [] [] t77340 = true := by
  dsimp only [t77340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116473_ok,t116474_ok,t116475_ok,t116476_ok,t116477_ok]
  decide +kernel
def t77339 : CertTree := (.branch false t116468 [(2,t116469),(4,t116470),(6,t116471),(8,t116472)])
theorem t77339_ok : checkTreeNode 12 85 10 [3,6,0,1,0,4,0,8,0,5,2] [] [] t77339 = true := by
  dsimp only [t77339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116468_ok,t116469_ok,t116470_ok,t116471_ok,t116472_ok]
  decide +kernel
def t77338 : CertTree := (.branch false t116463 [(2,t116464),(4,t116465),(7,t116466),(8,t116467)])
theorem t77338_ok : checkTreeNode 12 85 10 [3,6,0,1,0,4,8,0,0,5,2] [] [] t77338 = true := by
  dsimp only [t77338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116463_ok,t116464_ok,t116465_ok,t116466_ok,t116467_ok]
  decide +kernel
def t77337 : CertTree := (.dual 10000 [(256,p 0x1720e61e39482c418820c2),(1026,p 0x1320e61e31482c418820c2),(513,p 0x2239cc34629020c6)] [])
theorem t77337_ok : checkTreeNode 12 85 10 [3,7,0,1,0,4,0,9,5,6,2] [] [] t77337 = true := by
  decide +kernel
def t77336 : CertTree := (.conflictDup 5 7 8 11)
theorem t77336_ok : checkTreeNode 12 85 10 [3,7,0,1,0,4,9,0,5,6,2] [] [] t77336 = true := by
  decide +kernel
def t77335 : CertTree := (.conflictDup 4 6 8 11)
theorem t77335_ok : checkTreeNode 12 85 10 [3,7,0,1,9,4,0,0,5,6,2] [] [] t77335 = true := by
  decide +kernel
def t77334 : CertTree := (.conflictDup 0 2 2 4)
theorem t77334_ok : checkTreeNode 12 85 10 [3,7,9,1,0,4,0,0,5,6,2] [] [] t77334 = true := by
  decide +kernel
def t77333 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77333_ok : checkTreeNode 12 85 10 [3,7,0,1,0,4,0,0,5,6,2] [9] [] t77333 = true := by
  decide +kernel
def t77332 : CertTree := (.advance 0 2 t116462)
theorem t77332_ok : checkTreeNode 12 85 10 [3,7,0,1,0,4,5,0,0,6,2] [] [] t77332 = true := by
  dsimp only [t77332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116462_ok]
  decide +kernel
def t77331 : CertTree := (.branch false t116457 [(2,t116458),(4,t116459),(6,t116460),(7,t116461)])
theorem t77331_ok : checkTreeNode 12 85 10 [3,5,0,1,0,4,0,0,6,7,2] [] [] t77331 = true := by
  dsimp only [t77331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116457_ok,t116458_ok,t116459_ok,t116460_ok,t116461_ok]
  decide +kernel
def t77330 : CertTree := (.branch false t116452 [(2,t116453),(4,t116454),(6,t116455),(8,t116456)])
theorem t77330_ok : checkTreeNode 12 85 10 [3,5,0,1,0,4,0,6,0,7,2] [] [] t77330 = true := by
  dsimp only [t77330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116452_ok,t116453_ok,t116454_ok,t116455_ok,t116456_ok]
  decide +kernel
def t77329 : CertTree := (.advance 5 7 t116451)
theorem t77329_ok : checkTreeNode 12 85 10 [3,5,0,1,0,4,6,0,0,7,2] [] [] t77329 = true := by
  dsimp only [t77329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116451_ok]
  decide +kernel
def t41873 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t41873_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,0,8,6,5,2] [] [] t41873 = true := by
  decide +kernel
def t41872 : CertTree := (.dual 10001 [(417,p 0x5cb41c4a0c3c72906922082),(833,p 0x5c941c420c3c72906922082)] [])
theorem t41872_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,8,0,6,5,2] [] [] t41872 = true := by
  decide +kernel
def t41871 : CertTree := (.conflictDup 3 6 8 11)
theorem t41871_ok : checkTreeNode 12 85 9 [3,0,0,1,8,4,0,0,6,5,2] [] [] t41871 = true := by
  decide +kernel
def t41870 : CertTree := (.dual 10001 [(60,p 0x5d320e61e39481ca3162882),(181,p 0x5d320e61e39481ca3122082),(964,p 0x5d320e61e314814a3122082),(60,p 0x55320e61e314814a3122082),(181,p 0x4d120e61e314814a3122082),(120,p 0x2288e730d14a4122082),(121,p 0x8a239cc14a50e1882)] [])
theorem t41870_ok : checkTreeNode 12 85 9 [3,0,8,1,0,4,0,0,6,5,2] [] [] t41870 = true := by
  decide +kernel
def t41869 : CertTree := (.conflictDup 0 2 8 10)
theorem t41869_ok : checkTreeNode 12 85 9 [3,8,0,1,0,4,0,0,6,5,2] [] [] t41869 = true := by
  decide +kernel
def t41868 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t41868_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,0,0,6,5,2] [8] [] t41868 = true := by
  decide +kernel
def t41867 : CertTree := (.dual 10001 [(417,p 0x5cb41c4a0c3c72906922082),(833,p 0x5c941c420c3c72906922082)] [])
theorem t41867_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,6,0,8,5,2] [] [] t41867 = true := by
  decide +kernel
def t41866 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41866_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,6,8,0,5,2] [] [] t41866 = true := by
  decide +kernel
def t41865 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t41865_ok : checkTreeNode 12 85 9 [3,0,0,1,8,4,6,0,0,5,2] [] [] t41865 = true := by
  decide +kernel
def t41864 : CertTree := (.dual 10002 [(556,p 0xbae4a0e21061e394818a3122082),(555,p 0xbae4a0e21061e314814a3122082),(556,p 0x5d3210710830d18a4122082)] [])
theorem t41864_ok : checkTreeNode 12 85 9 [3,0,8,1,0,4,6,0,0,5,2] [] [] t41864 = true := by
  decide +kernel
def t41863 : CertTree := (.branch false t77341 [(2,t77342),(4,t77343),(7,t77344),(8,t77345)])
theorem t41863_ok : checkTreeNode 12 85 9 [3,8,0,1,0,4,6,0,0,5,2] [] [] t41863 = true := by
  dsimp only [t41863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77341_ok,t77342_ok,t77343_ok,t77344_ok,t77345_ok]
  decide +kernel
def t41862 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t41862_ok : checkTreeNode 12 85 9 [3,0,0,1,0,4,6,0,0,5,2] [8] [] t41862 = true := by
  decide +kernel
def t41861 : CertTree := (.advance 0 2 t77340)
theorem t41861_ok : checkTreeNode 12 85 9 [3,6,0,1,0,4,0,0,8,5,2] [] [] t41861 = true := by
  dsimp only [t41861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77340_ok]
  decide +kernel
def t41860 : CertTree := (.advance 0 2 t77339)
theorem t41860_ok : checkTreeNode 12 85 9 [3,6,0,1,0,4,0,8,0,5,2] [] [] t41860 = true := by
  dsimp only [t41860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77339_ok]
  decide +kernel
def t41859 : CertTree := (.advance 0 2 t77338)
theorem t41859_ok : checkTreeNode 12 85 9 [3,6,0,1,0,4,8,0,0,5,2] [] [] t41859 = true := by
  dsimp only [t41859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77338_ok]
  decide +kernel
def t41858 : CertTree := (.conflictDup 0 2 3 5)
theorem t41858_ok : checkTreeNode 12 85 9 [3,6,0,1,8,4,0,0,0,5,2] [] [] t41858 = true := by
  decide +kernel
def t41857 : CertTree := (.conflictDup 0 2 2 4)
theorem t41857_ok : checkTreeNode 12 85 9 [3,6,8,1,0,4,0,0,0,5,2] [] [] t41857 = true := by
  decide +kernel
def t41856 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41856_ok : checkTreeNode 12 85 9 [3,6,0,1,0,4,0,0,0,5,2] [8] [] t41856 = true := by
  decide +kernel
def t41855 : CertTree := (.branch false t77333 [(2,t77334),(4,t77335),(6,t77336),(7,t77337)])
theorem t41855_ok : checkTreeNode 12 85 9 [3,7,0,1,0,4,0,0,5,6,2] [] [] t41855 = true := by
  dsimp only [t41855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77333_ok,t77334_ok,t77335_ok,t77336_ok,t77337_ok]
  decide +kernel
def t41854 : CertTree := (.advance 5 7 t77332)
theorem t41854_ok : checkTreeNode 12 85 9 [3,7,0,1,0,4,5,0,0,6,2] [] [] t41854 = true := by
  dsimp only [t41854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77332_ok]
  decide +kernel
def t41853 : CertTree := (.advance 9 11 t77331)
theorem t41853_ok : checkTreeNode 12 85 9 [3,5,0,1,0,4,0,0,6,7,2] [] [] t41853 = true := by
  dsimp only [t41853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77331_ok]
  decide +kernel
def t41852 : CertTree := (.advance 9 11 t77330)
theorem t41852_ok : checkTreeNode 12 85 9 [3,5,0,1,0,4,0,6,0,7,2] [] [] t41852 = true := by
  dsimp only [t41852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77330_ok]
  decide +kernel
def t41851 : CertTree := (.advance 9 11 t77329)
theorem t41851_ok : checkTreeNode 12 85 9 [3,5,0,1,0,4,6,0,0,7,2] [] [] t41851 = true := by
  dsimp only [t41851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77329_ok]
  decide +kernel
def t20760 : CertTree := (.branch false t41868 [(1,t41869),(2,t41870),(4,t41871),(6,t41872),(7,t41873)])
theorem t20760_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,0,0,6,5,2] [] [] t20760 = true := by
  dsimp only [t20760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41868_ok,t41869_ok,t41870_ok,t41871_ok,t41872_ok,t41873_ok]
  decide +kernel
def t20759 : CertTree := (.branch false t41862 [(1,t41863),(2,t41864),(4,t41865),(7,t41866),(8,t41867)])
theorem t20759_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,6,0,0,5,2] [] [] t20759 = true := by
  dsimp only [t20759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41862_ok,t41863_ok,t41864_ok,t41865_ok,t41866_ok,t41867_ok]
  decide +kernel
def t20758 : CertTree := (.branch false t41856 [(2,t41857),(4,t41858),(6,t41859),(7,t41860),(8,t41861)])
theorem t20758_ok : checkTreeNode 12 85 8 [3,6,0,1,0,4,0,0,0,5,2] [] [] t20758 = true := by
  dsimp only [t20758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41856_ok,t41857_ok,t41858_ok,t41859_ok,t41860_ok,t41861_ok]
  decide +kernel
def t20757 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20757_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,0,7,5,6,2] [] [] t20757 = true := by
  decide +kernel
def t20756 : CertTree := (.conflictDup 5 7 8 10)
theorem t20756_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,7,0,5,6,2] [] [] t20756 = true := by
  decide +kernel
def t20755 : CertTree := (.conflictDup 3 5 9 11)
theorem t20755_ok : checkTreeNode 12 85 8 [3,0,0,1,7,4,0,0,5,6,2] [] [] t20755 = true := by
  decide +kernel
def t20754 : CertTree := (.conflictDup 2 4 9 11)
theorem t20754_ok : checkTreeNode 12 85 8 [3,0,7,1,0,4,0,0,5,6,2] [] [] t20754 = true := by
  decide +kernel
def t20753 : CertTree := (.advance 9 11 t41855)
theorem t20753_ok : checkTreeNode 12 85 8 [3,7,0,1,0,4,0,0,5,6,2] [] [] t20753 = true := by
  dsimp only [t20753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41855_ok]
  decide +kernel
def t20752 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20752_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,0,0,5,6,2] [7] [] t20752 = true := by
  decide +kernel
def t20751 : CertTree := (.conflictDup 0 2 9 11)
theorem t20751_ok : checkTreeNode 12 85 8 [3,6,0,1,0,4,0,0,5,7,2] [] [] t20751 = true := by
  decide +kernel
def t20750 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t20750_ok : checkTreeNode 12 85 8 [3,6,0,1,0,4,0,7,5,0,2] [] [] t20750 = true := by
  decide +kernel
def t20749 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20749_ok : checkTreeNode 12 85 8 [3,6,0,1,0,4,7,0,5,0,2] [] [] t20749 = true := by
  decide +kernel
def t20748 : CertTree := (.dual 10003 [(526,p 0x172d492eb92730839439c834518828c2),(527,p 0x172d492e98e730739439c82c518828c2),(1052,p 0x2d4a2239ce),(527,p 0x5294)] [])
theorem t20748_ok : checkTreeNode 12 85 8 [3,6,0,1,7,4,0,0,5,0,2] [] [] t20748 = true := by
  decide +kernel
def t20747 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t20747_ok : checkTreeNode 12 85 8 [3,6,7,1,0,4,0,0,5,0,2] [] [] t20747 = true := by
  decide +kernel
def t20746 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20746_ok : checkTreeNode 12 85 8 [3,6,0,1,0,4,0,0,5,0,2] [7] [] t20746 = true := by
  decide +kernel
def t20745 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20745_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,5,0,7,6,2] [] [] t20745 = true := by
  decide +kernel
def t20744 : CertTree := (.dual 9999 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906962082),(834,p 0x48a1082),(1041,p 0xa1082)] [])
theorem t20744_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,5,7,0,6,2] [] [] t20744 = true := by
  decide +kernel
def t20743 : CertTree := (.conflictDup 3 5 9 11)
theorem t20743_ok : checkTreeNode 12 85 8 [3,0,0,1,7,4,5,0,0,6,2] [] [] t20743 = true := by
  decide +kernel
def t20742 : CertTree := (.conflictDup 2 4 9 11)
theorem t20742_ok : checkTreeNode 12 85 8 [3,0,7,1,0,4,5,0,0,6,2] [] [] t20742 = true := by
  decide +kernel
def t20741 : CertTree := (.advance 9 11 t41854)
theorem t20741_ok : checkTreeNode 12 85 8 [3,7,0,1,0,4,5,0,0,6,2] [] [] t20741 = true := by
  dsimp only [t20741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41854_ok]
  decide +kernel
def t20740 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t20740_ok : checkTreeNode 12 85 8 [3,0,0,1,0,4,5,0,0,6,2] [7] [] t20740 = true := by
  decide +kernel
def t20739 : CertTree := (.advance 0 2 t41853)
theorem t20739_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,0,6,7,2] [] [] t20739 = true := by
  dsimp only [t20739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41853_ok]
  decide +kernel
def t20738 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t20738_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,7,6,0,2] [] [] t20738 = true := by
  decide +kernel
def t20737 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20737_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,7,0,6,0,2] [] [] t20737 = true := by
  decide +kernel
def t20736 : CertTree := (.conflictDup 0 2 3 5)
theorem t20736_ok : checkTreeNode 12 85 8 [3,5,0,1,7,4,0,0,6,0,2] [] [] t20736 = true := by
  decide +kernel
def t20735 : CertTree := (.conflictDup 0 2 2 4)
theorem t20735_ok : checkTreeNode 12 85 8 [3,5,7,1,0,4,0,0,6,0,2] [] [] t20735 = true := by
  decide +kernel
def t20734 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20734_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,0,6,0,2] [7] [] t20734 = true := by
  decide +kernel
def t20733 : CertTree := (.advance 0 2 t41852)
theorem t20733_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,6,0,7,2] [] [] t20733 = true := by
  dsimp only [t20733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41852_ok]
  decide +kernel
def t20732 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t20732_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,6,7,0,2] [] [] t20732 = true := by
  decide +kernel
def t20731 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e252622414834518828c2),(1,p 0xbae525025271a314824418820c2)] [])
theorem t20731_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,7,6,0,0,2] [] [] t20731 = true := by
  decide +kernel
def t20730 : CertTree := (.conflictDup 0 2 3 5)
theorem t20730_ok : checkTreeNode 12 85 8 [3,5,0,1,7,4,0,6,0,0,2] [] [] t20730 = true := by
  decide +kernel
def t20729 : CertTree := (.conflictDup 0 2 2 4)
theorem t20729_ok : checkTreeNode 12 85 8 [3,5,7,1,0,4,0,6,0,0,2] [] [] t20729 = true := by
  decide +kernel
def t20728 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t20728_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,0,6,0,0,2] [7] [] t20728 = true := by
  decide +kernel
def t20727 : CertTree := (.advance 0 2 t41851)
theorem t20727_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,6,0,0,7,2] [] [] t20727 = true := by
  dsimp only [t20727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41851_ok]
  decide +kernel
def t20726 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20726_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,6,0,7,0,2] [] [] t20726 = true := by
  decide +kernel
def t20725 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e252622414834518828c2),(1,p 0xbae525025271a314824418820c2)] [])
theorem t20725_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,6,7,0,0,2] [] [] t20725 = true := by
  decide +kernel
def t20724 : CertTree := (.conflictDup 0 2 3 5)
theorem t20724_ok : checkTreeNode 12 85 8 [3,5,0,1,7,4,6,0,0,0,2] [] [] t20724 = true := by
  decide +kernel
def t20723 : CertTree := (.conflictDup 0 2 2 4)
theorem t20723_ok : checkTreeNode 12 85 8 [3,5,7,1,0,4,6,0,0,0,2] [] [] t20723 = true := by
  decide +kernel
def t20722 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t20722_ok : checkTreeNode 12 85 8 [3,5,0,1,0,4,6,0,0,0,2] [7] [] t20722 = true := by
  decide +kernel
def t9724 : CertTree := (.advance 9 11 t20760)
theorem t9724_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,0,6,5,2] [] [] t9724 = true := by
  dsimp only [t9724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20760_ok]
  decide +kernel
def t9723 : CertTree := (.dual 10004 [(556,p 0x172d282e59cc44829069a2882),(555,p 0x172d282241cc3462905922082),(1667,p 0x1084)] [])
theorem t9723_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,6,0,5,2] [] [] t9723 = true := by
  decide +kernel
def t9722 : CertTree := (.advance 9 11 t20759)
theorem t9722_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,6,0,0,5,2] [] [] t9722 = true := by
  dsimp only [t9722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20759_ok]
  decide +kernel
def t9721 : CertTree := (.conflictDup 3 5 9 11)
theorem t9721_ok : checkTreeNode 12 85 7 [3,0,0,1,6,4,0,0,0,5,2] [] [] t9721 = true := by
  decide +kernel
def t9720 : CertTree := (.conflictDup 2 4 9 11)
theorem t9720_ok : checkTreeNode 12 85 7 [3,0,6,1,0,4,0,0,0,5,2] [] [] t9720 = true := by
  decide +kernel
def t9719 : CertTree := (.advance 9 11 t20758)
theorem t9719_ok : checkTreeNode 12 85 7 [3,6,0,1,0,4,0,0,0,5,2] [] [] t9719 = true := by
  dsimp only [t9719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20758_ok]
  decide +kernel
def t9718 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t9718_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,0,0,5,2] [6] [] t9718 = true := by
  decide +kernel
def t9717 : CertTree := (.branch false t20752 [(1,t20753),(2,t20754),(4,t20755),(6,t20756),(7,t20757)])
theorem t9717_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,0,5,6,2] [] [] t9717 = true := by
  dsimp only [t9717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20752_ok,t20753_ok,t20754_ok,t20755_ok,t20756_ok,t20757_ok]
  decide +kernel
def t9716 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t9716_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,6,5,0,2] [] [] t9716 = true := by
  decide +kernel
def t9715 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9715_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,6,0,5,0,2] [] [] t9715 = true := by
  decide +kernel
def t9714 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t9714_ok : checkTreeNode 12 85 7 [3,0,0,1,6,4,0,0,5,0,2] [] [] t9714 = true := by
  decide +kernel
def t9713 : CertTree := (.dual 10001 [(60,p 0x2e5a925d320e61e39481ca3162882),(181,p 0x2e5a925d320e61e39481ca3122082),(964,p 0x2e5a925d320e61e314814a3122082),(60,p 0x2e5a9255320e61e314814a3122082),(181,p 0x2e5a924d120e61e314814a3122082),(120,p 0x172d492288e730d14a4122082),(121,p 0xb5288a239cc14a50e1882)] [])
theorem t9713_ok : checkTreeNode 12 85 7 [3,0,6,1,0,4,0,0,5,0,2] [] [] t9713 = true := by
  decide +kernel
def t9712 : CertTree := (.branch false t20746 [(2,t20747),(4,t20748),(6,t20749),(7,t20750),(9,t20751)])
theorem t9712_ok : checkTreeNode 12 85 7 [3,6,0,1,0,4,0,0,5,0,2] [] [] t9712 = true := by
  dsimp only [t9712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20746_ok,t20747_ok,t20748_ok,t20749_ok,t20750_ok,t20751_ok]
  decide +kernel
def t9711 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t9711_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,0,0,5,0,2] [6] [] t9711 = true := by
  decide +kernel
def t9710 : CertTree := (.branch false t20740 [(1,t20741),(2,t20742),(4,t20743),(7,t20744),(8,t20745)])
theorem t9710_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,5,0,0,6,2] [] [] t9710 = true := by
  dsimp only [t9710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20740_ok,t20741_ok,t20742_ok,t20743_ok,t20744_ok,t20745_ok]
  decide +kernel
def t9709 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9709_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,5,0,6,0,2] [] [] t9709 = true := by
  decide +kernel
def t9708 : CertTree := (.dual 10002 [(556,p 0x2eb96940b49c5a4c44829079a2882),(277,p 0x2eb96940b49c5a4c4482904922082),(834,p 0xb52848a1082)] [])
theorem t9708_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,5,6,0,0,2] [] [] t9708 = true := by
  decide +kernel
def t9707 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t9707_ok : checkTreeNode 12 85 7 [3,0,0,1,6,4,5,0,0,0,2] [] [] t9707 = true := by
  decide +kernel
def t9706 : CertTree := (.dual 10001 [(60,p 0x2ebae4a0e21061e39481ca3162882),(181,p 0x2ebae4a0e21061e39481ca3122082),(964,p 0x2ebae4a0e21061e314814a3122082),(60,p 0x2ebaa4a0e21061e314814a3122082),(181,p 0x2eba6420e21061e314814a3122082),(120,p 0xbae890838d14a4122082),(121,p 0x2e9a2420e14a50e1882)] [])
theorem t9706_ok : checkTreeNode 12 85 7 [3,0,6,1,0,4,5,0,0,0,2] [] [] t9706 = true := by
  decide +kernel
def t9705 : CertTree := (.conflictDup 0 2 5 7)
theorem t9705_ok : checkTreeNode 12 85 7 [3,6,0,1,0,4,5,0,0,0,2] [] [] t9705 = true := by
  decide +kernel
def t9704 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t9704_ok : checkTreeNode 12 85 7 [3,0,0,1,0,4,5,0,0,0,2] [6] [] t9704 = true := by
  decide +kernel
def t9703 : CertTree := (.conflictDup 0 2 9 11)
theorem t9703_ok : checkTreeNode 12 85 7 [3,5,0,1,0,4,0,0,0,6,2] [] [] t9703 = true := by
  decide +kernel
def t9702 : CertTree := (.branch false t20734 [(2,t20735),(4,t20736),(6,t20737),(7,t20738),(9,t20739)])
theorem t9702_ok : checkTreeNode 12 85 7 [3,5,0,1,0,4,0,0,6,0,2] [] [] t9702 = true := by
  dsimp only [t9702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20734_ok,t20735_ok,t20736_ok,t20737_ok,t20738_ok,t20739_ok]
  decide +kernel
def t9701 : CertTree := (.branch false t20728 [(2,t20729),(4,t20730),(6,t20731),(8,t20732),(9,t20733)])
theorem t9701_ok : checkTreeNode 12 85 7 [3,5,0,1,0,4,0,6,0,0,2] [] [] t9701 = true := by
  dsimp only [t9701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20728_ok,t20729_ok,t20730_ok,t20731_ok,t20732_ok,t20733_ok]
  decide +kernel
def t9700 : CertTree := (.branch false t20722 [(2,t20723),(4,t20724),(7,t20725),(8,t20726),(9,t20727)])
theorem t9700_ok : checkTreeNode 12 85 7 [3,5,0,1,0,4,6,0,0,0,2] [] [] t9700 = true := by
  dsimp only [t9700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20722_ok,t20723_ok,t20724_ok,t20725_ok,t20726_ok,t20727_ok]
  decide +kernel
def t9699 : CertTree := (.dual 10000 [(179,p 0x2ebaeb92730839441c834618828c2),(892,p 0x2ebae990730739439c82c518828c2),(1608,p 0x2e9a239ce)] [])
theorem t9699_ok : checkTreeNode 12 85 7 [3,5,0,1,6,4,0,0,0,0,2] [] [] t9699 = true := by
  decide +kernel
def t9698 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t9698_ok : checkTreeNode 12 85 7 [3,5,6,1,0,4,0,0,0,0,2] [] [] t9698 = true := by
  decide +kernel
def t9697 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t9697_ok : checkTreeNode 12 85 7 [3,5,0,1,0,4,0,0,0,0,2] [6] [] t9697 = true := by
  decide +kernel
def t3880 : CertTree := (.branch false t9718 [(1,t9719),(2,t9720),(4,t9721),(6,t9722),(7,t9723),(8,t9724)])
theorem t3880_ok : checkTreeNode 12 85 6 [3,0,0,1,0,4,0,0,0,5,2] [] [] t3880 = true := by
  dsimp only [t3880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9718_ok,t9719_ok,t9720_ok,t9721_ok,t9722_ok,t9723_ok,t9724_ok]
  decide +kernel
def t3879 : CertTree := (.branch false t9711 [(1,t9712),(2,t9713),(4,t9714),(6,t9715),(7,t9716),(9,t9717)])
theorem t3879_ok : checkTreeNode 12 85 6 [3,0,0,1,0,4,0,0,5,0,2] [] [] t3879 = true := by
  dsimp only [t3879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9711_ok,t9712_ok,t9713_ok,t9714_ok,t9715_ok,t9716_ok,t9717_ok]
  decide +kernel
def t3878 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t3878_ok : checkTreeNode 12 85 6 [3,0,0,1,0,4,0,5,0,0,2] [] [] t3878 = true := by
  decide +kernel
def t3877 : CertTree := (.branch false t9704 [(1,t9705),(2,t9706),(4,t9707),(7,t9708),(8,t9709),(9,t9710)])
theorem t3877_ok : checkTreeNode 12 85 6 [3,0,0,1,0,4,5,0,0,0,2] [] [] t3877 = true := by
  dsimp only [t3877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9704_ok,t9705_ok,t9706_ok,t9707_ok,t9708_ok,t9709_ok,t9710_ok]
  decide +kernel
def t3876 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t3876_ok : checkTreeNode 12 85 6 [3,0,0,1,5,4,0,0,0,0,2] [] [] t3876 = true := by
  decide +kernel
def t3875 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3875_ok : checkTreeNode 12 85 6 [3,0,5,1,0,4,0,0,0,0,2] [] [] t3875 = true := by
  decide +kernel
def t3874 : CertTree := (.branch false t9697 [(2,t9698),(4,t9699),(6,t9700),(7,t9701),(8,t9702),(9,t9703)])
theorem t3874_ok : checkTreeNode 12 85 6 [3,5,0,1,0,4,0,0,0,0,2] [] [] t3874 = true := by
  dsimp only [t3874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9697_ok,t9698_ok,t9699_ok,t9700_ok,t9701_ok,t9702_ok,t9703_ok]
  decide +kernel
def t3873 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t3873_ok : checkTreeNode 12 85 6 [3,0,0,1,0,4,0,0,0,0,2] [5] [] t3873 = true := by
  decide +kernel
def t1263 : CertTree := (.branch false t3873 [(1,t3874),(2,t3875),(4,t3876),(6,t3877),(7,t3878),(8,t3879),(9,t3880)])
theorem t1263_ok : checkTreeNode 12 85 5 [3,0,0,1,0,4,0,0,0,0,2] [] [] t1263 = true := by
  dsimp only [t1263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3873_ok,t3874_ok,t3875_ok,t3876_ok,t3877_ok,t3878_ok,t3879_ok,t3880_ok]
  decide +kernel
end Pure12L85
