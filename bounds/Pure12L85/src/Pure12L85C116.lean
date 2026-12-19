import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211118 : CertTree := (.conflictDup 2 5 7 10)
theorem t211118_ok : checkTreeNode 12 85 18 [3,6,17,1,11,10,4,16,8,5,2] [] [] t211118 = true := by
  decide +kernel
def t211117 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211117_ok : checkTreeNode 12 85 18 [3,6,0,1,11,10,4,16,8,5,2] [17] [] t211117 = true := by
  decide +kernel
def t210895 : CertTree := (.branch false t211117 [(2,t211118)])
theorem t210895_ok : checkTreeNode 12 85 17 [3,6,0,1,11,10,4,16,8,5,2] [] [] t210895 = true := by
  dsimp only [t210895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211117_ok,t211118_ok]
  decide +kernel
def t210894 : CertTree := (.conflictDup 0 3 4 7)
theorem t210894_ok : checkTreeNode 12 85 17 [3,6,16,1,11,10,4,0,8,5,2] [] [] t210894 = true := by
  decide +kernel
def t210893 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210893_ok : checkTreeNode 12 85 17 [3,6,0,1,11,10,4,0,8,5,2] [16] [] t210893 = true := by
  decide +kernel
def t210892 : CertTree := (.conflictDup 3 6 7 9)
theorem t210892_ok : checkTreeNode 12 85 17 [3,5,0,1,11,10,4,16,6,7,2] [] [] t210892 = true := by
  decide +kernel
def t210891 : CertTree := (.conflictDup 0 4 4 7)
theorem t210891_ok : checkTreeNode 12 85 17 [3,5,16,1,11,10,4,0,6,7,2] [] [] t210891 = true := by
  decide +kernel
def t210890 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210890_ok : checkTreeNode 12 85 17 [3,5,0,1,11,10,4,0,6,7,2] [16] [] t210890 = true := by
  decide +kernel
def t210158 : CertTree := (.conflictDup 0 4 7 9)
theorem t210158_ok : checkTreeNode 12 85 16 [3,8,12,1,0,6,4,15,9,5,2] [] [] t210158 = true := by
  decide +kernel
def t210157 : CertTree := (.conflictDup 3 5 8 11)
theorem t210157_ok : checkTreeNode 12 85 16 [3,8,12,1,15,6,4,0,9,5,2] [] [] t210157 = true := by
  decide +kernel
def t210156 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210156_ok : checkTreeNode 12 85 16 [3,8,12,1,0,6,4,0,9,5,2] [15] [] t210156 = true := by
  decide +kernel
def t210155 : CertTree := (.branch false t210893 [(2,t210894),(7,t210895)])
theorem t210155_ok : checkTreeNode 12 85 16 [3,6,0,1,11,10,4,0,8,5,2] [] [] t210155 = true := by
  dsimp only [t210155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210893_ok,t210894_ok,t210895_ok]
  decide +kernel
def t210154 : CertTree := (.branch false t210890 [(2,t210891),(7,t210892)])
theorem t210154_ok : checkTreeNode 12 85 16 [3,5,0,1,11,10,4,0,6,7,2] [] [] t210154 = true := by
  dsimp only [t210154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210890_ok,t210891_ok,t210892_ok]
  decide +kernel
def t207782 : CertTree := (.branch false t210156 [(4,t210157),(7,t210158)])
theorem t207782_ok : checkTreeNode 12 85 15 [3,8,12,1,0,6,4,0,9,5,2] [] [] t207782 = true := by
  dsimp only [t207782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210156_ok,t210157_ok,t210158_ok]
  decide +kernel
def t207781 : CertTree := (.advance 8 11 t210155)
theorem t207781_ok : checkTreeNode 12 85 15 [3,6,0,1,11,10,4,0,8,5,2] [] [] t207781 = true := by
  dsimp only [t207781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210155_ok]
  decide +kernel
def t207780 : CertTree := (.advance 8 11 t210154)
theorem t207780_ok : checkTreeNode 12 85 15 [3,5,0,1,11,10,4,0,6,7,2] [] [] t207780 = true := by
  dsimp only [t207780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210154_ok]
  decide +kernel
def t201071 : CertTree := (.advance 8 10 t207782)
theorem t201071_ok : checkTreeNode 12 85 14 [3,8,12,1,0,6,4,0,9,5,2] [] [] t201071 = true := by
  dsimp only [t201071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207782_ok]
  decide +kernel
def t201070 : CertTree := (.advance 5 7 t207781)
theorem t201070_ok : checkTreeNode 12 85 14 [3,6,0,1,11,10,4,0,8,5,2] [] [] t201070 = true := by
  dsimp only [t201070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207781_ok]
  decide +kernel
def t201069 : CertTree := (.advance 5 7 t207780)
theorem t201069_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,4,0,6,7,2] [] [] t201069 = true := by
  dsimp only [t201069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207780_ok]
  decide +kernel
def t185315 : CertTree := (.conflictDup 6 8 8 11)
theorem t185315_ok : checkTreeNode 12 85 13 [3,8,0,1,0,6,4,12,9,5,2] [] [] t185315 = true := by
  decide +kernel
def t185314 : CertTree := (.dual 10004 [(667,p 0x172d0716830841442083c618830c2),(666,p 0x842020c6)] [])
theorem t185314_ok : checkTreeNode 12 85 13 [3,8,0,1,12,6,4,0,9,5,2] [] [] t185314 = true := by
  decide +kernel
def t185313 : CertTree := (.advance 2 4 t201071)
theorem t185313_ok : checkTreeNode 12 85 13 [3,8,12,1,0,6,4,0,9,5,2] [] [] t185313 = true := by
  dsimp only [t185313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201071_ok]
  decide +kernel
def t185312 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185312_ok : checkTreeNode 12 85 13 [3,8,0,1,0,6,4,0,9,5,2] [12] [] t185312 = true := by
  decide +kernel
def t185311 : CertTree := (.advance 8 10 t201070)
theorem t185311_ok : checkTreeNode 12 85 13 [3,6,0,1,11,10,4,0,8,5,2] [] [] t185311 = true := by
  dsimp only [t185311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201070_ok]
  decide +kernel
def t185310 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t185310_ok : checkTreeNode 12 85 13 [3,7,0,1,0,5,4,12,11,6,2] [] [] t185310 = true := by
  decide +kernel
def t185309 : CertTree := (.conflictDup 4 6 8 10)
theorem t185309_ok : checkTreeNode 12 85 13 [3,7,0,1,12,5,4,0,11,6,2] [] [] t185309 = true := by
  decide +kernel
def t185308 : CertTree := (.conflictDup 1 3 8 11)
theorem t185308_ok : checkTreeNode 12 85 13 [3,7,12,1,0,5,4,0,11,6,2] [] [] t185308 = true := by
  decide +kernel
def t185307 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185307_ok : checkTreeNode 12 85 13 [3,7,0,1,0,5,4,0,11,6,2] [12] [] t185307 = true := by
  decide +kernel
def t185306 : CertTree := (.advance 8 10 t201069)
theorem t185306_ok : checkTreeNode 12 85 13 [3,5,0,1,11,10,4,0,6,7,2] [] [] t185306 = true := by
  dsimp only [t185306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201069_ok]
  decide +kernel
def t185305 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t185305_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,4,12,11,7,2] [] [] t185305 = true := by
  decide +kernel
def t185304 : CertTree := (.conflictDup 4 6 8 10)
theorem t185304_ok : checkTreeNode 12 85 13 [3,5,0,1,12,6,4,0,11,7,2] [] [] t185304 = true := by
  decide +kernel
def t185303 : CertTree := (.conflictDup 0 3 8 11)
theorem t185303_ok : checkTreeNode 12 85 13 [3,5,12,1,0,6,4,0,11,7,2] [] [] t185303 = true := by
  decide +kernel
def t185302 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185302_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,4,0,11,7,2] [12] [] t185302 = true := by
  decide +kernel
def t185301 : CertTree := (.conflictDup 5 8 8 11)
theorem t185301_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,4,11,12,7,2] [] [] t185301 = true := by
  decide +kernel
def t185300 : CertTree := (.dual 12 [(1,p 0xb96940b49c4a4c34618830c2)] [])
theorem t185300_ok : checkTreeNode 12 85 13 [3,5,0,1,12,6,4,11,0,7,2] [] [] t185300 = true := by
  decide +kernel
def t185299 : CertTree := (.conflictDup 0 4 5 8)
theorem t185299_ok : checkTreeNode 12 85 13 [3,5,12,1,0,6,4,11,0,7,2] [] [] t185299 = true := by
  decide +kernel
def t185298 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185298_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,4,11,0,7,2] [12] [] t185298 = true := by
  decide +kernel
def t156489 : CertTree := (.branch false t185312 [(2,t185313),(4,t185314),(7,t185315)])
theorem t156489_ok : checkTreeNode 12 85 12 [3,8,0,1,0,6,4,0,9,5,2] [] [] t156489 = true := by
  dsimp only [t156489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185312_ok,t185313_ok,t185314_ok,t185315_ok]
  decide +kernel
def t156488 : CertTree := (.conflictDup 6 8 8 11)
theorem t156488_ok : checkTreeNode 12 85 12 [3,6,0,1,0,10,4,11,8,5,2] [] [] t156488 = true := by
  decide +kernel
def t156487 : CertTree := (.advance 3 5 t185311)
theorem t156487_ok : checkTreeNode 12 85 12 [3,6,0,1,11,10,4,0,8,5,2] [] [] t156487 = true := by
  dsimp only [t156487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185311_ok]
  decide +kernel
def t156486 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t156486_ok : checkTreeNode 12 85 12 [3,6,11,1,0,10,4,0,8,5,2] [] [] t156486 = true := by
  decide +kernel
def t156485 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156485_ok : checkTreeNode 12 85 12 [3,6,0,1,0,10,4,0,8,5,2] [11] [] t156485 = true := by
  decide +kernel
def t156484 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156484_ok : checkTreeNode 12 85 12 [3,6,0,1,0,10,4,8,11,5,2] [] [] t156484 = true := by
  decide +kernel
def t156483 : CertTree := (.conflictDup 3 5 6 8)
theorem t156483_ok : checkTreeNode 12 85 12 [3,6,0,1,11,10,4,8,0,5,2] [] [] t156483 = true := by
  decide +kernel
def t156482 : CertTree := (.conflictDup 2 4 6 8)
theorem t156482_ok : checkTreeNode 12 85 12 [3,6,11,1,0,10,4,8,0,5,2] [] [] t156482 = true := by
  decide +kernel
def t156481 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156481_ok : checkTreeNode 12 85 12 [3,6,0,1,0,10,4,8,0,5,2] [11] [] t156481 = true := by
  decide +kernel
def t156480 : CertTree := (.conflictDup 6 8 8 10)
theorem t156480_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,4,11,10,5,2] [] [] t156480 = true := by
  decide +kernel
def t156479 : CertTree := (.conflictDup 3 5 5 7)
theorem t156479_ok : checkTreeNode 12 85 12 [3,6,0,1,11,8,4,0,10,5,2] [] [] t156479 = true := by
  decide +kernel
def t156478 : CertTree := (.conflictDup 1 3 8 11)
theorem t156478_ok : checkTreeNode 12 85 12 [3,6,11,1,0,8,4,0,10,5,2] [] [] t156478 = true := by
  decide +kernel
def t156477 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156477_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,4,0,10,5,2] [11] [] t156477 = true := by
  decide +kernel
def t156476 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156476_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,4,10,11,5,2] [] [] t156476 = true := by
  decide +kernel
def t156475 : CertTree := (.conflictDup 3 5 5 7)
theorem t156475_ok : checkTreeNode 12 85 12 [3,6,0,1,11,8,4,10,0,5,2] [] [] t156475 = true := by
  decide +kernel
def t156474 : CertTree := (.conflictDup 2 4 5 7)
theorem t156474_ok : checkTreeNode 12 85 12 [3,6,11,1,0,8,4,10,0,5,2] [] [] t156474 = true := by
  decide +kernel
def t156473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156473_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,4,10,0,5,2] [11] [] t156473 = true := by
  decide +kernel
def t156472 : CertTree := (.branch false t185307 [(2,t185308),(4,t185309),(7,t185310)])
theorem t156472_ok : checkTreeNode 12 85 12 [3,7,0,1,0,5,4,0,11,6,2] [] [] t156472 = true := by
  dsimp only [t156472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185307_ok,t185308_ok,t185309_ok,t185310_ok]
  decide +kernel
def t156471 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d262241483c618828c2),(1,p 0x5cb4a0524e25261e39482c418820c2)] [])
theorem t156471_ok : checkTreeNode 12 85 12 [3,7,0,1,0,5,4,11,0,6,2] [] [] t156471 = true := by
  decide +kernel
def t156470 : CertTree := (.dual 10001 [(435,p 0x5d72d07168308414420834618828c2),(869,p 0x174c841c420c24418818c2),(435,p 0x1721080e18c4)] [])
theorem t156470_ok : checkTreeNode 12 85 12 [3,7,0,1,11,5,4,0,0,6,2] [] [] t156470 = true := by
  decide +kernel
def t156469 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t156469_ok : checkTreeNode 12 85 12 [3,7,11,1,0,5,4,0,0,6,2] [] [] t156469 = true := by
  decide +kernel
def t156468 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156468_ok : checkTreeNode 12 85 12 [3,7,0,1,0,5,4,0,0,6,2] [11] [] t156468 = true := by
  decide +kernel
def t156467 : CertTree := (.conflictDup 6 8 8 11)
theorem t156467_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,4,11,6,7,2] [] [] t156467 = true := by
  decide +kernel
def t156466 : CertTree := (.advance 3 5 t185306)
theorem t156466_ok : checkTreeNode 12 85 12 [3,5,0,1,11,10,4,0,6,7,2] [] [] t156466 = true := by
  dsimp only [t156466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185306_ok]
  decide +kernel
def t156465 : CertTree := (.dual 10000 [(1667,p 0x22420e21061a2948),(1666,p 0x44841c314a),(1667,p 0x8420294a)] [])
theorem t156465_ok : checkTreeNode 12 85 12 [3,5,11,1,0,10,4,0,6,7,2] [] [] t156465 = true := by
  decide +kernel
def t156464 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156464_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,4,0,6,7,2] [11] [] t156464 = true := by
  decide +kernel
def t156463 : CertTree := (.branch false t185302 [(2,t185303),(4,t185304),(7,t185305)])
theorem t156463_ok : checkTreeNode 12 85 12 [3,5,0,1,0,6,4,0,11,7,2] [] [] t156463 = true := by
  dsimp only [t156463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185302_ok,t185303_ok,t185304_ok,t185305_ok]
  decide +kernel
def t156462 : CertTree := (.branch false t185298 [(2,t185299),(4,t185300),(8,t185301)])
theorem t156462_ok : checkTreeNode 12 85 12 [3,5,0,1,0,6,4,11,0,7,2] [] [] t156462 = true := by
  dsimp only [t156462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185298_ok,t185299_ok,t185300_ok,t185301_ok]
  decide +kernel
def t156461 : CertTree := (.dual 9996 [(208,p 0x5d72d0712830841442083c718838c2),(625,p 0x5d72d0712830841442083c518828c2)] [])
theorem t156461_ok : checkTreeNode 12 85 12 [3,5,0,1,11,6,4,0,0,7,2] [] [] t156461 = true := by
  decide +kernel
def t156460 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t156460_ok : checkTreeNode 12 85 12 [3,5,11,1,0,6,4,0,0,7,2] [] [] t156460 = true := by
  decide +kernel
def t156459 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156459_ok : checkTreeNode 12 85 12 [3,5,0,1,0,6,4,0,0,7,2] [11] [] t156459 = true := by
  decide +kernel
def t116501 : CertTree := (.advance 0 2 t156489)
theorem t116501_ok : checkTreeNode 12 85 11 [3,8,0,1,0,6,4,0,9,5,2] [] [] t116501 = true := by
  dsimp only [t116501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156489_ok]
  decide +kernel
def t116500 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t116500_ok : checkTreeNode 12 85 11 [3,6,0,1,0,0,4,10,8,5,2] [] [] t116500 = true := by
  decide +kernel
def t116499 : CertTree := (.branch false t156485 [(2,t156486),(4,t156487),(7,t156488)])
theorem t116499_ok : checkTreeNode 12 85 11 [3,6,0,1,0,10,4,0,8,5,2] [] [] t116499 = true := by
  dsimp only [t116499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156485_ok,t156486_ok,t156487_ok,t156488_ok]
  decide +kernel
def t116498 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c518828c2),(2,p 0x318c)] [])
theorem t116498_ok : checkTreeNode 12 85 11 [3,6,0,1,10,0,4,0,8,5,2] [] [] t116498 = true := by
  decide +kernel
def t116497 : CertTree := (.dual 9 [(1,p 0xb9283913c62902946),(1,p 0x44841c79a2948)] [])
theorem t116497_ok : checkTreeNode 12 85 11 [3,6,10,1,0,0,4,0,8,5,2] [] [] t116497 = true := by
  decide +kernel
def t116496 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116496_ok : checkTreeNode 12 85 11 [3,6,0,1,0,0,4,0,8,5,2] [10] [] t116496 = true := by
  decide +kernel
def t116495 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t116495_ok : checkTreeNode 12 85 11 [3,6,0,1,0,0,4,8,10,5,2] [] [] t116495 = true := by
  decide +kernel
def t116494 : CertTree := (.branch false t156481 [(2,t156482),(4,t156483),(8,t156484)])
theorem t116494_ok : checkTreeNode 12 85 11 [3,6,0,1,0,10,4,8,0,5,2] [] [] t116494 = true := by
  dsimp only [t116494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156481_ok,t156482_ok,t156483_ok,t156484_ok]
  decide +kernel
def t116493 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116493_ok : checkTreeNode 12 85 11 [3,6,0,1,10,0,4,8,0,5,2] [] [] t116493 = true := by
  decide +kernel
def t116492 : CertTree := (.dual 8 [(1,p 0x2e5a5029272278e520528c2944),(1,p 0x318c)] [])
theorem t116492_ok : checkTreeNode 12 85 11 [3,6,10,1,0,0,4,8,0,5,2] [] [] t116492 = true := by
  decide +kernel
def t116491 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116491_ok : checkTreeNode 12 85 11 [3,6,0,1,0,0,4,8,0,5,2] [10] [] t116491 = true := by
  decide +kernel
def t116490 : CertTree := (.branch false t156477 [(2,t156478),(4,t156479),(7,t156480)])
theorem t116490_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,4,0,10,5,2] [] [] t116490 = true := by
  dsimp only [t116490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156477_ok,t156478_ok,t156479_ok,t156480_ok]
  decide +kernel
def t116489 : CertTree := (.branch false t156473 [(2,t156474),(4,t156475),(8,t156476)])
theorem t116489_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,4,10,0,5,2] [] [] t116489 = true := by
  dsimp only [t116489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156473_ok,t156474_ok,t156475_ok,t156476_ok]
  decide +kernel
def t116488 : CertTree := (.dual 50 [(3,p 0x5d72d0716830841442083c618828c2),(2,p 0x174c841c420c2c418820c2),(6,p 0x4a52)] [])
theorem t116488_ok : checkTreeNode 12 85 11 [3,6,0,1,10,8,4,0,0,5,2] [] [] t116488 = true := by
  decide +kernel
def t116487 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t116487_ok : checkTreeNode 12 85 11 [3,6,10,1,0,8,4,0,0,5,2] [] [] t116487 = true := by
  decide +kernel
def t116486 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116486_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,4,0,0,5,2] [10] [] t116486 = true := by
  decide +kernel
def t116485 : CertTree := (.branch false t156468 [(2,t156469),(4,t156470),(7,t156471),(8,t156472)])
theorem t116485_ok : checkTreeNode 12 85 11 [3,7,0,1,0,5,4,0,0,6,2] [] [] t116485 = true := by
  dsimp only [t116485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156468_ok,t156469_ok,t156470_ok,t156471_ok,t156472_ok]
  decide +kernel
def t116484 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t116484_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,4,10,6,7,2] [] [] t116484 = true := by
  decide +kernel
def t116483 : CertTree := (.branch false t156464 [(2,t156465),(4,t156466),(7,t156467)])
theorem t116483_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,4,0,6,7,2] [] [] t116483 = true := by
  dsimp only [t116483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156464_ok,t156465_ok,t156466_ok,t156467_ok]
  decide +kernel
def t116482 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c518828c2),(2,p 0x318c)] [])
theorem t116482_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,4,0,6,7,2] [] [] t116482 = true := by
  decide +kernel
def t116481 : CertTree := (.conflictDup 1 3 8 11)
theorem t116481_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,4,0,6,7,2] [] [] t116481 = true := by
  decide +kernel
def t116480 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116480_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,4,0,6,7,2] [10] [] t116480 = true := by
  decide +kernel
def t116479 : CertTree := (.branch false t156459 [(2,t156460),(4,t156461),(7,t156462),(8,t156463)])
theorem t116479_ok : checkTreeNode 12 85 11 [3,5,0,1,0,6,4,0,0,7,2] [] [] t116479 = true := by
  dsimp only [t116479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156459_ok,t156460_ok,t156461_ok,t156462_ok,t156463_ok]
  decide +kernel
def t77356 : CertTree := (.advance 5 7 t116501)
theorem t77356_ok : checkTreeNode 12 85 10 [3,8,0,1,0,6,4,0,9,5,2] [] [] t77356 = true := by
  dsimp only [t77356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116501_ok]
  decide +kernel
def t77355 : CertTree := (.dual 5002 [(326,p 0x5cb4a05a4e2d262241483c518828c2),(109,p 0x5cb4a05a4e25261e39482c418820c2),(326,p 0x20c6)] [])
theorem t77355_ok : checkTreeNode 12 85 10 [3,8,0,1,0,6,4,9,0,5,2] [] [] t77355 = true := by
  decide +kernel
def t77354 : CertTree := (.conflictDup 3 5 5 7)
theorem t77354_ok : checkTreeNode 12 85 10 [3,8,0,1,9,6,4,0,0,5,2] [] [] t77354 = true := by
  decide +kernel
def t77353 : CertTree := (.conflictDup 2 4 5 7)
theorem t77353_ok : checkTreeNode 12 85 10 [3,8,9,1,0,6,4,0,0,5,2] [] [] t77353 = true := by
  decide +kernel
def t77352 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77352_ok : checkTreeNode 12 85 10 [3,8,0,1,0,6,4,0,0,5,2] [9] [] t77352 = true := by
  decide +kernel
def t77351 : CertTree := (.branch false t116496 [(2,t116497),(4,t116498),(5,t116499),(7,t116500)])
theorem t77351_ok : checkTreeNode 12 85 10 [3,6,0,1,0,0,4,0,8,5,2] [] [] t77351 = true := by
  dsimp only [t77351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116496_ok,t116497_ok,t116498_ok,t116499_ok,t116500_ok]
  decide +kernel
def t77350 : CertTree := (.branch false t116491 [(2,t116492),(4,t116493),(5,t116494),(8,t116495)])
theorem t77350_ok : checkTreeNode 12 85 10 [3,6,0,1,0,0,4,8,0,5,2] [] [] t77350 = true := by
  dsimp only [t77350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116491_ok,t116492_ok,t116493_ok,t116494_ok,t116495_ok]
  decide +kernel
def t77349 : CertTree := (.branch false t116486 [(2,t116487),(4,t116488),(7,t116489),(8,t116490)])
theorem t77349_ok : checkTreeNode 12 85 10 [3,6,0,1,0,8,4,0,0,5,2] [] [] t77349 = true := by
  dsimp only [t77349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116486_ok,t116487_ok,t116488_ok,t116489_ok,t116490_ok]
  decide +kernel
def t77348 : CertTree := (.advance 0 2 t116485)
theorem t77348_ok : checkTreeNode 12 85 10 [3,7,0,1,0,5,4,0,0,6,2] [] [] t77348 = true := by
  dsimp only [t77348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116485_ok]
  decide +kernel
def t77347 : CertTree := (.branch false t116480 [(2,t116481),(4,t116482),(5,t116483),(7,t116484)])
theorem t77347_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,4,0,6,7,2] [] [] t77347 = true := by
  dsimp only [t77347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116480_ok,t116481_ok,t116482_ok,t116483_ok,t116484_ok]
  decide +kernel
def t77346 : CertTree := (.advance 5 7 t116479)
theorem t77346_ok : checkTreeNode 12 85 10 [3,5,0,1,0,6,4,0,0,7,2] [] [] t77346 = true := by
  dsimp only [t77346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116479_ok]
  decide +kernel
def t41888 : CertTree := (.dual 7 [(1,p 0x5c941c420c3c72905922082)] [])
theorem t41888_ok : checkTreeNode 12 85 9 [3,0,0,1,0,6,4,0,8,5,2] [] [] t41888 = true := by
  decide +kernel
def t41887 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t41887_ok : checkTreeNode 12 85 9 [3,0,0,1,0,6,4,8,0,5,2] [] [] t41887 = true := by
  decide +kernel
def t41886 : CertTree := (.dual 10002 [(531,p 0x5d72d071283084146962882),(439,p 0x2eb9283884186962882),(151,p 0x5ca42048a1082),(19,p 0x1725080a1082),(15,p 0x1525080a1082),(370,p 0x1521080a1082),(195,p 0x21080a1082),(371,p 0xa1082)] [])
theorem t41886_ok : checkTreeNode 12 85 9 [3,0,0,1,8,6,4,0,0,5,2] [] [] t41886 = true := by
  decide +kernel
def t41885 : CertTree := (.dual 10002 [(556,p 0xbae4a0e21061e394818a3122082),(555,p 0xbae4a0e21061e314814a3122082),(556,p 0x5d3210710830d18a4122082)] [])
theorem t41885_ok : checkTreeNode 12 85 9 [3,0,8,1,0,6,4,0,0,5,2] [] [] t41885 = true := by
  decide +kernel
def t41884 : CertTree := (.branch false t77352 [(2,t77353),(4,t77354),(7,t77355),(8,t77356)])
theorem t41884_ok : checkTreeNode 12 85 9 [3,8,0,1,0,6,4,0,0,5,2] [] [] t41884 = true := by
  dsimp only [t41884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77352_ok,t77353_ok,t77354_ok,t77355_ok,t77356_ok]
  decide +kernel
def t41883 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t41883_ok : checkTreeNode 12 85 9 [3,0,0,1,0,6,4,0,0,5,2] [8] [] t41883 = true := by
  decide +kernel
def t41882 : CertTree := (.advance 0 2 t77351)
theorem t41882_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,4,0,8,5,2] [] [] t41882 = true := by
  dsimp only [t41882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77351_ok]
  decide +kernel
def t41881 : CertTree := (.advance 0 2 t77350)
theorem t41881_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,4,8,0,5,2] [] [] t41881 = true := by
  dsimp only [t41881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77350_ok]
  decide +kernel
def t41880 : CertTree := (.advance 0 2 t77349)
theorem t41880_ok : checkTreeNode 12 85 9 [3,6,0,1,0,8,4,0,0,5,2] [] [] t41880 = true := by
  dsimp only [t41880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77349_ok]
  decide +kernel
def t41879 : CertTree := (.conflictDup 0 2 3 5)
theorem t41879_ok : checkTreeNode 12 85 9 [3,6,0,1,8,0,4,0,0,5,2] [] [] t41879 = true := by
  decide +kernel
def t41878 : CertTree := (.conflictDup 0 2 2 4)
theorem t41878_ok : checkTreeNode 12 85 9 [3,6,8,1,0,0,4,0,0,5,2] [] [] t41878 = true := by
  decide +kernel
def t41877 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41877_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,4,0,0,5,2] [8] [] t41877 = true := by
  decide +kernel
def t41876 : CertTree := (.advance 5 7 t77348)
theorem t41876_ok : checkTreeNode 12 85 9 [3,7,0,1,0,5,4,0,0,6,2] [] [] t41876 = true := by
  dsimp only [t41876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77348_ok]
  decide +kernel
def t41875 : CertTree := (.advance 9 11 t77347)
theorem t41875_ok : checkTreeNode 12 85 9 [3,5,0,1,0,0,4,0,6,7,2] [] [] t41875 = true := by
  dsimp only [t41875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77347_ok]
  decide +kernel
def t41874 : CertTree := (.advance 9 11 t77346)
theorem t41874_ok : checkTreeNode 12 85 9 [3,5,0,1,0,6,4,0,0,7,2] [] [] t41874 = true := by
  dsimp only [t41874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77346_ok]
  decide +kernel
def t20786 : CertTree := (.branch false t41883 [(1,t41884),(2,t41885),(4,t41886),(7,t41887),(8,t41888)])
theorem t20786_ok : checkTreeNode 12 85 8 [3,0,0,1,0,6,4,0,0,5,2] [] [] t20786 = true := by
  dsimp only [t20786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41883_ok,t41884_ok,t41885_ok,t41886_ok,t41887_ok,t41888_ok]
  decide +kernel
def t20785 : CertTree := (.branch false t41877 [(2,t41878),(4,t41879),(5,t41880),(7,t41881),(8,t41882)])
theorem t20785_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,4,0,0,5,2] [] [] t20785 = true := by
  dsimp only [t20785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41877_ok,t41878_ok,t41879_ok,t41880_ok,t41881_ok,t41882_ok]
  decide +kernel
def t20784 : CertTree := (.conflictDup 0 2 9 11)
theorem t20784_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,4,0,5,7,2] [] [] t20784 = true := by
  decide +kernel
def t20783 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20783_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,4,7,5,0,2] [] [] t20783 = true := by
  decide +kernel
def t20782 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20782_ok : checkTreeNode 12 85 8 [3,6,0,1,0,7,4,0,5,0,2] [] [] t20782 = true := by
  decide +kernel
def t20781 : CertTree := (.dual 10003 [(526,p 0x172d492e5a0e4c8314398834518828c2),(527,p 0x172d492e4a0e3c731439882c518828c2),(1052,p 0x16a508420318c),(527,p 0xa528318c)] [])
theorem t20781_ok : checkTreeNode 12 85 8 [3,6,0,1,7,0,4,0,5,0,2] [] [] t20781 = true := by
  decide +kernel
def t20780 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20780_ok : checkTreeNode 12 85 8 [3,6,7,1,0,0,4,0,5,0,2] [] [] t20780 = true := by
  decide +kernel
def t20779 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20779_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,4,0,5,0,2] [7] [] t20779 = true := by
  decide +kernel
def t20778 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20778_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,4,0,7,6,2] [] [] t20778 = true := by
  decide +kernel
def t20777 : CertTree := (.dual 9999 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906962082),(834,p 0x48a1082),(1041,p 0xa1082)] [])
theorem t20777_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,4,7,0,6,2] [] [] t20777 = true := by
  decide +kernel
def t20776 : CertTree := (.conflictDup 3 5 9 11)
theorem t20776_ok : checkTreeNode 12 85 8 [3,0,0,1,7,5,4,0,0,6,2] [] [] t20776 = true := by
  decide +kernel
def t20775 : CertTree := (.conflictDup 2 4 9 11)
theorem t20775_ok : checkTreeNode 12 85 8 [3,0,7,1,0,5,4,0,0,6,2] [] [] t20775 = true := by
  decide +kernel
def t20774 : CertTree := (.advance 9 11 t41876)
theorem t20774_ok : checkTreeNode 12 85 8 [3,7,0,1,0,5,4,0,0,6,2] [] [] t20774 = true := by
  dsimp only [t20774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41876_ok]
  decide +kernel
def t20773 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t20773_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,4,0,0,6,2] [7] [] t20773 = true := by
  decide +kernel
def t20772 : CertTree := (.advance 0 2 t41875)
theorem t20772_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,4,0,6,7,2] [] [] t20772 = true := by
  dsimp only [t20772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41875_ok]
  decide +kernel
def t20771 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20771_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,4,7,6,0,2] [] [] t20771 = true := by
  decide +kernel
def t20770 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20770_ok : checkTreeNode 12 85 8 [3,5,0,1,0,7,4,0,6,0,2] [] [] t20770 = true := by
  decide +kernel
def t20769 : CertTree := (.conflictDup 0 2 3 5)
theorem t20769_ok : checkTreeNode 12 85 8 [3,5,0,1,7,0,4,0,6,0,2] [] [] t20769 = true := by
  decide +kernel
def t20768 : CertTree := (.conflictDup 0 2 2 4)
theorem t20768_ok : checkTreeNode 12 85 8 [3,5,7,1,0,0,4,0,6,0,2] [] [] t20768 = true := by
  decide +kernel
def t20767 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20767_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,4,0,6,0,2] [7] [] t20767 = true := by
  decide +kernel
def t20766 : CertTree := (.advance 0 2 t41874)
theorem t20766_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,4,0,0,7,2] [] [] t20766 = true := by
  dsimp only [t20766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41874_ok]
  decide +kernel
def t20765 : CertTree := (.dual 9998 [(769,p 0x172d492e4a0e25061e39482c418820c2),(769,p 0x172d49264a0e21061e394824418820c2),(1154,p 0x5a94)] [])
theorem t20765_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,4,0,7,0,2] [] [] t20765 = true := by
  decide +kernel
def t20764 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e252622414834518828c2),(1,p 0xbae525025271a314824418820c2)] [])
theorem t20764_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,4,7,0,0,2] [] [] t20764 = true := by
  decide +kernel
def t20763 : CertTree := (.conflictDup 0 2 3 5)
theorem t20763_ok : checkTreeNode 12 85 8 [3,5,0,1,7,6,4,0,0,0,2] [] [] t20763 = true := by
  decide +kernel
def t20762 : CertTree := (.conflictDup 0 2 2 4)
theorem t20762_ok : checkTreeNode 12 85 8 [3,5,7,1,0,6,4,0,0,0,2] [] [] t20762 = true := by
  decide +kernel
def t20761 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t20761_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,4,0,0,0,2] [7] [] t20761 = true := by
  decide +kernel
def t9752 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9752_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,0,6,5,2] [] [] t9752 = true := by
  decide +kernel
def t9751 : CertTree := (.dual 10003 [(526,p 0x172d281693934482906962882),(527,p 0x172d281693913c72905922082),(526,p 0x631848a1082),(1579,p 0x1084)] [])
theorem t9751_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,6,0,5,2] [] [] t9751 = true := by
  decide +kernel
def t9750 : CertTree := (.advance 9 11 t20786)
theorem t9750_ok : checkTreeNode 12 85 7 [3,0,0,1,0,6,4,0,0,5,2] [] [] t9750 = true := by
  dsimp only [t9750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20786_ok]
  decide +kernel
def t9749 : CertTree := (.conflictDup 3 5 9 11)
theorem t9749_ok : checkTreeNode 12 85 7 [3,0,0,1,6,0,4,0,0,5,2] [] [] t9749 = true := by
  decide +kernel
def t9748 : CertTree := (.conflictDup 2 4 9 11)
theorem t9748_ok : checkTreeNode 12 85 7 [3,0,6,1,0,0,4,0,0,5,2] [] [] t9748 = true := by
  decide +kernel
def t9747 : CertTree := (.advance 9 11 t20785)
theorem t9747_ok : checkTreeNode 12 85 7 [3,6,0,1,0,0,4,0,0,5,2] [] [] t9747 = true := by
  dsimp only [t9747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20785_ok]
  decide +kernel
def t9746 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t9746_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,0,0,5,2] [6] [] t9746 = true := by
  decide +kernel
def t9745 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9745_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,0,5,6,2] [] [] t9745 = true := by
  decide +kernel
def t9744 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t9744_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,6,5,0,2] [] [] t9744 = true := by
  decide +kernel
def t9743 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9743_ok : checkTreeNode 12 85 7 [3,0,0,1,0,6,4,0,5,0,2] [] [] t9743 = true := by
  decide +kernel
def t9742 : CertTree := (.dual 10002 [(531,p 0x2e5a925cb41c99062873106962882),(439,p 0x2e5a925c941c88e62873106962882),(151,p 0xb96a48a42068c628631048a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t9742_ok : checkTreeNode 12 85 7 [3,0,0,1,6,0,4,0,5,0,2] [] [] t9742 = true := by
  decide +kernel
def t9741 : CertTree := (.dual 10001 [(60,p 0x2e5a925c941c89e39481ca3162882),(181,p 0x2e5a925c941c89e39481ca3122082),(964,p 0x2e5a925c941c89e314814a3122082),(60,p 0x2e5a9254941c89e314814a3122082),(181,p 0x2e5a924c841c89e314814a3122082),(120,p 0x172d4922420e3cd14a4122082),(121,p 0xb528890838f14a50e1882)] [])
theorem t9741_ok : checkTreeNode 12 85 7 [3,0,6,1,0,0,4,0,5,0,2] [] [] t9741 = true := by
  decide +kernel
def t9740 : CertTree := (.branch false t20779 [(2,t20780),(4,t20781),(5,t20782),(7,t20783),(9,t20784)])
theorem t9740_ok : checkTreeNode 12 85 7 [3,6,0,1,0,0,4,0,5,0,2] [] [] t9740 = true := by
  dsimp only [t9740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20779_ok,t20780_ok,t20781_ok,t20782_ok,t20783_ok,t20784_ok]
  decide +kernel
def t9739 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t9739_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,4,0,5,0,2] [6] [] t9739 = true := by
  decide +kernel
def t9738 : CertTree := (.branch false t20773 [(1,t20774),(2,t20775),(4,t20776),(7,t20777),(8,t20778)])
theorem t9738_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,4,0,0,6,2] [] [] t9738 = true := by
  dsimp only [t9738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20773_ok,t20774_ok,t20775_ok,t20776_ok,t20777_ok,t20778_ok]
  decide +kernel
def t9737 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9737_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,4,0,6,0,2] [] [] t9737 = true := by
  decide +kernel
def t9736 : CertTree := (.dual 10002 [(556,p 0x2eb96940b49c5a4c44829079a2882),(277,p 0x2eb96940b49c5a4c4482904922082),(834,p 0xb52848a1082)] [])
theorem t9736_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,4,6,0,0,2] [] [] t9736 = true := by
  decide +kernel
def t9735 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t9735_ok : checkTreeNode 12 85 7 [3,0,0,1,6,5,4,0,0,0,2] [] [] t9735 = true := by
  decide +kernel
def t9734 : CertTree := (.dual 10001 [(60,p 0x2ebae4a0e21061e39481ca3162882),(181,p 0x2ebae4a0e21061e39481ca3122082),(964,p 0x2ebae4a0e21061e314814a3122082),(60,p 0x2ebaa4a0e21061e314814a3122082),(181,p 0x2eba6420e21061e314814a3122082),(120,p 0xbae890838d14a4122082),(121,p 0x2e9a2420e14a50e1882)] [])
theorem t9734_ok : checkTreeNode 12 85 7 [3,0,6,1,0,5,4,0,0,0,2] [] [] t9734 = true := by
  decide +kernel
def t9733 : CertTree := (.conflictDup 0 2 5 7)
theorem t9733_ok : checkTreeNode 12 85 7 [3,6,0,1,0,5,4,0,0,0,2] [] [] t9733 = true := by
  decide +kernel
def t9732 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t9732_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,4,0,0,0,2] [6] [] t9732 = true := by
  decide +kernel
def t9731 : CertTree := (.conflictDup 0 2 9 11)
theorem t9731_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,4,0,0,6,2] [] [] t9731 = true := by
  decide +kernel
def t9730 : CertTree := (.branch false t20767 [(2,t20768),(4,t20769),(5,t20770),(7,t20771),(9,t20772)])
theorem t9730_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,4,0,6,0,2] [] [] t9730 = true := by
  dsimp only [t9730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20767_ok,t20768_ok,t20769_ok,t20770_ok,t20771_ok,t20772_ok]
  decide +kernel
def t9729 : CertTree := (.dual 9999 [(833,p 0x2eb96940b49c9a241482c518828c2),(417,p 0x175c94a0896294824418820c2),(417,p 0xb528318c),(833,p 0x5294)] [])
theorem t9729_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,4,6,0,0,2] [] [] t9729 = true := by
  decide +kernel
def t9728 : CertTree := (.branch false t20761 [(2,t20762),(4,t20763),(7,t20764),(8,t20765),(9,t20766)])
theorem t9728_ok : checkTreeNode 12 85 7 [3,5,0,1,0,6,4,0,0,0,2] [] [] t9728 = true := by
  dsimp only [t9728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20761_ok,t20762_ok,t20763_ok,t20764_ok,t20765_ok,t20766_ok]
  decide +kernel
def t9727 : CertTree := (.dual 10000 [(179,p 0x2ebae5a0e4c8314418834618828c2),(892,p 0x2ebae4a0e44731439882c518828c2),(1608,p 0x174c8420318c)] [])
theorem t9727_ok : checkTreeNode 12 85 7 [3,5,0,1,6,0,4,0,0,0,2] [] [] t9727 = true := by
  decide +kernel
def t9726 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t9726_ok : checkTreeNode 12 85 7 [3,5,6,1,0,0,4,0,0,0,2] [] [] t9726 = true := by
  decide +kernel
def t9725 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t9725_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,4,0,0,0,2] [6] [] t9725 = true := by
  decide +kernel
def t3888 : CertTree := (.branch false t9746 [(1,t9747),(2,t9748),(4,t9749),(5,t9750),(7,t9751),(8,t9752)])
theorem t3888_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,4,0,0,5,2] [] [] t3888 = true := by
  dsimp only [t3888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9746_ok,t9747_ok,t9748_ok,t9749_ok,t9750_ok,t9751_ok,t9752_ok]
  decide +kernel
def t3887 : CertTree := (.branch false t9739 [(1,t9740),(2,t9741),(4,t9742),(5,t9743),(7,t9744),(9,t9745)])
theorem t3887_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,4,0,5,0,2] [] [] t3887 = true := by
  dsimp only [t3887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9739_ok,t9740_ok,t9741_ok,t9742_ok,t9743_ok,t9744_ok,t9745_ok]
  decide +kernel
def t3886 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3886_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,4,5,0,0,2] [] [] t3886 = true := by
  decide +kernel
def t3885 : CertTree := (.branch false t9732 [(1,t9733),(2,t9734),(4,t9735),(7,t9736),(8,t9737),(9,t9738)])
theorem t3885_ok : checkTreeNode 12 85 6 [3,0,0,1,0,5,4,0,0,0,2] [] [] t3885 = true := by
  dsimp only [t3885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9732_ok,t9733_ok,t9734_ok,t9735_ok,t9736_ok,t9737_ok,t9738_ok]
  decide +kernel
def t3884 : CertTree := (.dual 10002 [(531,p 0x5d75cb41c99062873106962882),(439,p 0x5d75c941c88e62873106962882),(151,p 0x175ca42068c628631048a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t3884_ok : checkTreeNode 12 85 6 [3,0,0,1,5,0,4,0,0,0,2] [] [] t3884 = true := by
  decide +kernel
def t3883 : CertTree := (.dual 10003 [(435,p 0x5d75cb41c99e39481ca3162882),(435,p 0x5d75c941c89e314814a3122082),(652,p 0x5d74c841c89a294814a3122082),(435,p 0xb528318c)] [])
theorem t3883_ok : checkTreeNode 12 85 6 [3,0,5,1,0,0,4,0,0,0,2] [] [] t3883 = true := by
  decide +kernel
def t3882 : CertTree := (.branch false t9725 [(2,t9726),(4,t9727),(5,t9728),(7,t9729),(8,t9730),(9,t9731)])
theorem t3882_ok : checkTreeNode 12 85 6 [3,5,0,1,0,0,4,0,0,0,2] [] [] t3882 = true := by
  dsimp only [t3882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9725_ok,t9726_ok,t9727_ok,t9728_ok,t9729_ok,t9730_ok,t9731_ok]
  decide +kernel
def t3881 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t3881_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,4,0,0,0,2] [5] [] t3881 = true := by
  decide +kernel
def t1264 : CertTree := (.branch false t3881 [(1,t3882),(2,t3883),(4,t3884),(5,t3885),(7,t3886),(8,t3887),(9,t3888)])
theorem t1264_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,4,0,0,0,2] [] [] t1264 = true := by
  dsimp only [t1264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3881_ok,t3882_ok,t3883_ok,t3884_ok,t3885_ok,t3886_ok,t3887_ok,t3888_ok]
  decide +kernel
end Pure12L85
