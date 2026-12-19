import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208346 : CertTree := (.conflictDup 0 3 6 8)
theorem t208346_ok : checkTreeNode 12 85 16 [1,8,12,2,0,5,6,15,10,3,4] [] [] t208346 = true := by
  decide +kernel
def t208345 : CertTree := (.conflictDup 3 5 8 11)
theorem t208345_ok : checkTreeNode 12 85 16 [1,8,12,2,15,5,6,0,10,3,4] [] [] t208345 = true := by
  decide +kernel
def t208344 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208344_ok : checkTreeNode 12 85 16 [1,8,12,2,0,5,6,0,10,3,4] [15] [] t208344 = true := by
  decide +kernel
def t201985 : CertTree := (.branch false t208344 [(4,t208345),(7,t208346)])
theorem t201985_ok : checkTreeNode 12 85 15 [1,8,12,2,0,5,6,0,10,3,4] [] [] t201985 = true := by
  dsimp only [t201985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208344_ok,t208345_ok,t208346_ok]
  decide +kernel
def t187584 : CertTree := (.advance 2 4 t201985)
theorem t187584_ok : checkTreeNode 12 85 14 [1,8,12,2,0,5,6,0,10,3,4] [] [] t187584 = true := by
  dsimp only [t187584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201985_ok]
  decide +kernel
def t160052 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t160052_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,12,10,3,4] [] [] t160052 = true := by
  decide +kernel
def t160051 : CertTree := (.conflictDup 4 6 8 11)
theorem t160051_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,6,0,10,3,4] [] [] t160051 = true := by
  decide +kernel
def t160050 : CertTree := (.advance 8 10 t187584)
theorem t160050_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,6,0,10,3,4] [] [] t160050 = true := by
  dsimp only [t160050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187584_ok]
  decide +kernel
def t160049 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160049_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,0,10,3,4] [12] [] t160049 = true := by
  decide +kernel
def t160048 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t160048_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,10,12,3,4] [] [] t160048 = true := by
  decide +kernel
def t160047 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t160047_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,6,10,0,3,4] [] [] t160047 = true := by
  decide +kernel
def t160046 : CertTree := (.conflictDup 0 3 5 8)
theorem t160046_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,6,10,0,3,4] [] [] t160046 = true := by
  decide +kernel
def t160045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160045_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,10,0,3,4] [12] [] t160045 = true := by
  decide +kernel
def t121483 : CertTree := (.conflictDup 6 8 8 10)
theorem t121483_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,8,6,11,3,4] [] [] t121483 = true := by
  decide +kernel
def t121482 : CertTree := (.conflictDup 3 5 5 7)
theorem t121482_ok : checkTreeNode 12 85 12 [1,9,0,2,11,5,8,6,0,3,4] [] [] t121482 = true := by
  decide +kernel
def t121481 : CertTree := (.conflictDup 2 4 5 7)
theorem t121481_ok : checkTreeNode 12 85 12 [1,9,11,2,0,5,8,6,0,3,4] [] [] t121481 = true := by
  decide +kernel
def t121480 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121480_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,8,6,0,3,4] [11] [] t121480 = true := by
  decide +kernel
def t121479 : CertTree := (.conflictDup 6 8 8 11)
theorem t121479_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,11,6,10,3,4] [] [] t121479 = true := by
  decide +kernel
def t121478 : CertTree := (.conflictDup 3 5 8 10)
theorem t121478_ok : checkTreeNode 12 85 12 [1,8,0,2,11,5,0,6,10,3,4] [] [] t121478 = true := by
  decide +kernel
def t121477 : CertTree := (.conflictDup 2 4 8 10)
theorem t121477_ok : checkTreeNode 12 85 12 [1,8,11,2,0,5,0,6,10,3,4] [] [] t121477 = true := by
  decide +kernel
def t121476 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121476_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,0,6,10,3,4] [11] [] t121476 = true := by
  decide +kernel
def t121475 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121475_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,10,6,11,3,4] [] [] t121475 = true := by
  decide +kernel
def t121474 : CertTree := (.conflictDup 4 6 6 8)
theorem t121474_ok : checkTreeNode 12 85 12 [1,8,0,2,11,5,10,6,0,3,4] [] [] t121474 = true := by
  decide +kernel
def t121473 : CertTree := (.conflictDup 1 4 5 8)
theorem t121473_ok : checkTreeNode 12 85 12 [1,8,11,2,0,5,10,6,0,3,4] [] [] t121473 = true := by
  decide +kernel
def t121472 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121472_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,10,6,0,3,4] [11] [] t121472 = true := by
  decide +kernel
def t121471 : CertTree := (.conflictDup 3 6 7 9)
theorem t121471_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,0,6,11,3,4] [] [] t121471 = true := by
  decide +kernel
def t121470 : CertTree := (.conflictDup 3 6 6 8)
theorem t121470_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,11,6,0,3,4] [] [] t121470 = true := by
  decide +kernel
def t121469 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t121469_ok : checkTreeNode 12 85 12 [1,8,11,2,10,5,0,6,0,3,4] [] [] t121469 = true := by
  decide +kernel
def t121468 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121468_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,0,6,0,3,4] [11] [] t121468 = true := by
  decide +kernel
def t121467 : CertTree := (.branch false t160049 [(2,t160050),(4,t160051),(7,t160052)])
theorem t121467_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,6,0,10,3,4] [] [] t121467 = true := by
  dsimp only [t121467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160049_ok,t160050_ok,t160051_ok,t160052_ok]
  decide +kernel
def t121466 : CertTree := (.branch false t160045 [(2,t160046),(4,t160047),(8,t160048)])
theorem t121466_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,6,10,0,3,4] [] [] t121466 = true := by
  dsimp only [t121466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160045_ok,t160046_ok,t160047_ok,t160048_ok]
  decide +kernel
def t84464 : CertTree := (.branch false t121480 [(2,t121481),(4,t121482),(8,t121483)])
theorem t84464_ok : checkTreeNode 12 85 11 [1,9,0,2,0,5,8,6,0,3,4] [] [] t84464 = true := by
  dsimp only [t84464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121480_ok,t121481_ok,t121482_ok,t121483_ok]
  decide +kernel
def t84463 : CertTree := (.branch false t121476 [(2,t121477),(4,t121478),(6,t121479)])
theorem t84463_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,0,6,10,3,4] [] [] t84463 = true := by
  dsimp only [t84463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121476_ok,t121477_ok,t121478_ok,t121479_ok]
  decide +kernel
def t84462 : CertTree := (.branch false t121472 [(2,t121473),(4,t121474),(8,t121475)])
theorem t84462_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,10,6,0,3,4] [] [] t84462 = true := by
  dsimp only [t84462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121472_ok,t121473_ok,t121474_ok,t121475_ok]
  decide +kernel
def t84461 : CertTree := (.branch false t121468 [(2,t121469),(6,t121470),(8,t121471)])
theorem t84461_ok : checkTreeNode 12 85 11 [1,8,0,2,10,5,0,6,0,3,4] [] [] t84461 = true := by
  dsimp only [t84461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121468_ok,t121469_ok,t121470_ok,t121471_ok]
  decide +kernel
def t84460 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t84460_ok : checkTreeNode 12 85 11 [1,8,10,2,0,5,0,6,0,3,4] [] [] t84460 = true := by
  decide +kernel
def t84459 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84459_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,0,6,0,3,4] [10] [] t84459 = true := by
  decide +kernel
def t84458 : CertTree := (.advance 5 7 t121467)
theorem t84458_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,0,10,3,4] [] [] t84458 = true := by
  dsimp only [t84458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121467_ok]
  decide +kernel
def t84457 : CertTree := (.advance 5 7 t121466)
theorem t84457_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,10,0,3,4] [] [] t84457 = true := by
  dsimp only [t84457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121466_ok]
  decide +kernel
def t84456 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t84456_ok : checkTreeNode 12 85 11 [1,8,0,2,10,5,6,0,0,3,4] [] [] t84456 = true := by
  decide +kernel
def t84455 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t84455_ok : checkTreeNode 12 85 11 [1,8,10,2,0,5,6,0,0,3,4] [] [] t84455 = true := by
  decide +kernel
def t84454 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84454_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,0,0,3,4] [10] [] t84454 = true := by
  decide +kernel
def t84074 : CertTree := (.conflictDup 5 7 7 9)
theorem t84074_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,10,7,5,6] [] [] t84074 = true := by
  decide +kernel
def t84073 : CertTree := (.conflictDup 4 6 8 11)
theorem t84073_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,9,0,7,5,6] [] [] t84073 = true := by
  decide +kernel
def t84072 : CertTree := (.conflictDup 2 4 8 10)
theorem t84072_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,9,0,7,5,6] [] [] t84072 = true := by
  decide +kernel
def t84071 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84071_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,9,0,7,5,6] [10] [] t84071 = true := by
  decide +kernel
def t84070 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t84070_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,10,7,9,5,6] [] [] t84070 = true := by
  decide +kernel
def t84069 : CertTree := (.conflictDup 3 6 8 11)
theorem t84069_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,0,7,9,5,6] [] [] t84069 = true := by
  decide +kernel
def t84068 : CertTree := (.conflictDup 0 3 8 10)
theorem t84068_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,0,7,9,5,6] [] [] t84068 = true := by
  decide +kernel
def t84067 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84067_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,0,7,9,5,6] [10] [] t84067 = true := by
  decide +kernel
def t84066 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84066_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,10,9,5,6] [] [] t84066 = true := by
  decide +kernel
def t84065 : CertTree := (.conflictDup 3 6 8 11)
theorem t84065_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,7,0,9,5,6] [] [] t84065 = true := by
  decide +kernel
def t84064 : CertTree := (.conflictDup 0 3 8 10)
theorem t84064_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,7,0,9,5,6] [] [] t84064 = true := by
  decide +kernel
def t84063 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84063_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,0,9,5,6] [10] [] t84063 = true := by
  decide +kernel
def t84062 : CertTree := (.conflictDup 5 7 8 10)
theorem t84062_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,9,10,5,6] [] [] t84062 = true := by
  decide +kernel
def t84061 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t84061_ok : checkTreeNode 12 85 11 [1,3,0,2,10,8,7,9,0,5,6] [] [] t84061 = true := by
  decide +kernel
def t84060 : CertTree := (.conflictDup 0 4 6 8)
theorem t84060_ok : checkTreeNode 12 85 11 [1,3,10,2,0,8,7,9,0,5,6] [] [] t84060 = true := by
  decide +kernel
def t84059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84059_ok : checkTreeNode 12 85 11 [1,3,0,2,0,8,7,9,0,5,6] [10] [] t84059 = true := by
  decide +kernel
def t84058 : CertTree := (.conflictDup 6 8 8 11)
theorem t84058_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,10,9,8,5,6] [] [] t84058 = true := by
  decide +kernel
def t84057 : CertTree := (.conflictDup 3 6 8 11)
theorem t84057_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,0,9,8,5,6] [] [] t84057 = true := by
  decide +kernel
def t84056 : CertTree := (.conflictDup 1 3 8 10)
theorem t84056_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,0,9,8,5,6] [] [] t84056 = true := by
  decide +kernel
def t84055 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84055_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,0,9,8,5,6] [10] [] t84055 = true := by
  decide +kernel
def t84054 : CertTree := (.conflictDup 6 8 8 11)
theorem t84054_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,10,8,5,6] [] [] t84054 = true := by
  decide +kernel
def t84053 : CertTree := (.conflictDup 3 6 8 11)
theorem t84053_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,9,0,8,5,6] [] [] t84053 = true := by
  decide +kernel
def t84052 : CertTree := (.conflictDup 1 3 8 10)
theorem t84052_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,9,0,8,5,6] [] [] t84052 = true := by
  decide +kernel
def t84051 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84051_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,0,8,5,6] [10] [] t84051 = true := by
  decide +kernel
def t84050 : CertTree := (.conflictDup 5 7 7 9)
theorem t84050_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,10,8,9,5,6] [] [] t84050 = true := by
  decide +kernel
def t84049 : CertTree := (.conflictDup 4 6 7 9)
theorem t84049_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,0,8,9,5,6] [] [] t84049 = true := by
  decide +kernel
def t84048 : CertTree := (.conflictDup 0 3 8 10)
theorem t84048_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,0,8,9,5,6] [] [] t84048 = true := by
  decide +kernel
def t84047 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84047_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,0,8,9,5,6] [10] [] t84047 = true := by
  decide +kernel
def t84046 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84046_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,8,10,5,6] [] [] t84046 = true := by
  decide +kernel
def t84045 : CertTree := (.conflictDup 4 6 6 8)
theorem t84045_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,9,8,0,5,6] [] [] t84045 = true := by
  decide +kernel
def t84044 : CertTree := (.conflictDup 0 4 5 7)
theorem t84044_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,9,8,0,5,6] [] [] t84044 = true := by
  decide +kernel
def t84043 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84043_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,9,8,0,5,6] [10] [] t84043 = true := by
  decide +kernel
def t84042 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84042_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,10,9,5,6] [] [] t84042 = true := by
  decide +kernel
def t84041 : CertTree := (.dual 10001 [(526,p 0x172d07148308414420834618830c2),(527,p 0x54941c420c2c418820c2)] [])
theorem t84041_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,8,0,9,5,6] [] [] t84041 = true := by
  decide +kernel
def t84040 : CertTree := (.conflictDup 0 3 8 10)
theorem t84040_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,8,0,9,5,6] [] [] t84040 = true := by
  decide +kernel
def t84039 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84039_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,0,9,5,6] [10] [] t84039 = true := by
  decide +kernel
def t84038 : CertTree := (.conflictDup 5 7 8 10)
theorem t84038_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,9,10,5,6] [] [] t84038 = true := by
  decide +kernel
def t84037 : CertTree := (.conflictDup 4 6 6 8)
theorem t84037_ok : checkTreeNode 12 85 11 [1,3,0,2,10,7,8,9,0,5,6] [] [] t84037 = true := by
  decide +kernel
def t84036 : CertTree := (.conflictDup 1 4 5 7)
theorem t84036_ok : checkTreeNode 12 85 11 [1,3,10,2,0,7,8,9,0,5,6] [] [] t84036 = true := by
  decide +kernel
def t84035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84035_ok : checkTreeNode 12 85 11 [1,3,0,2,0,7,8,9,0,5,6] [10] [] t84035 = true := by
  decide +kernel
def t48464 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t48464_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,8,6,9,3,4] [] [] t48464 = true := by
  decide +kernel
def t48463 : CertTree := (.conflictDup 4 6 6 8)
theorem t48463_ok : checkTreeNode 12 85 10 [1,0,0,2,9,5,8,6,0,3,4] [] [] t48463 = true := by
  decide +kernel
def t48462 : CertTree := (.dual 10000 [(303,p 0x5cb4a05a4e2d262241481ca31a3082),(909,p 0x2e5a5025271e314814a3122082),(758,p 0xa1082)] [])
theorem t48462_ok : checkTreeNode 12 85 10 [1,0,9,2,0,5,8,6,0,3,4] [] [] t48462 = true := by
  decide +kernel
def t48461 : CertTree := (.advance 0 2 t84464)
theorem t48461_ok : checkTreeNode 12 85 10 [1,9,0,2,0,5,8,6,0,3,4] [] [] t48461 = true := by
  dsimp only [t48461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84464_ok]
  decide +kernel
def t48460 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t48460_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,8,6,0,3,4] [9] [] t48460 = true := by
  decide +kernel
def t48459 : CertTree := (.branch false t84459 [(2,t84460),(4,t84461),(6,t84462),(8,t84463)])
theorem t48459_ok : checkTreeNode 12 85 10 [1,8,0,2,0,5,0,6,0,3,4] [] [] t48459 = true := by
  dsimp only [t48459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84459_ok,t84460_ok,t84461_ok,t84462_ok,t84463_ok]
  decide +kernel
def t48458 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t48458_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,0,9,3,4] [] [] t48458 = true := by
  decide +kernel
def t48457 : CertTree := (.dual 10000 [(303,p 0x5cb4a05a4e2d262241481ca31a3082),(909,p 0x2e5a5025271e314814a3122082),(758,p 0xa1082)] [])
theorem t48457_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,9,0,3,4] [] [] t48457 = true := by
  decide +kernel
def t48456 : CertTree := (.conflictDup 3 5 5 7)
theorem t48456_ok : checkTreeNode 12 85 10 [1,0,8,2,9,5,6,0,0,3,4] [] [] t48456 = true := by
  decide +kernel
def t48455 : CertTree := (.conflictDup 0 2 2 4)
theorem t48455_ok : checkTreeNode 12 85 10 [1,9,8,2,0,5,6,0,0,3,4] [] [] t48455 = true := by
  decide +kernel
def t48454 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t48454_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,0,0,3,4] [9] [] t48454 = true := by
  decide +kernel
def t48453 : CertTree := (.branch false t84454 [(2,t84455),(4,t84456),(7,t84457),(8,t84458)])
theorem t48453_ok : checkTreeNode 12 85 10 [1,8,0,2,0,5,6,0,0,3,4] [] [] t48453 = true := by
  dsimp only [t48453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84454_ok,t84455_ok,t84456_ok,t84457_ok,t84458_ok]
  decide +kernel
def t48205 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t48205_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,9,7,5,6] [] [] t48205 = true := by
  decide +kernel
def t48204 : CertTree := (.branch false t84071 [(2,t84072),(4,t84073),(7,t84074)])
theorem t48204_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,0,7,5,6] [] [] t48204 = true := by
  dsimp only [t48204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84071_ok,t84072_ok,t84073_ok,t84074_ok]
  decide +kernel
def t48203 : CertTree := (.conflictDup 3 5 9 11)
theorem t48203_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,0,7,5,6] [] [] t48203 = true := by
  decide +kernel
def t48202 : CertTree := (.conflictDup 2 4 9 11)
theorem t48202_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,0,7,5,6] [] [] t48202 = true := by
  decide +kernel
def t48201 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48201_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,0,7,5,6] [9] [] t48201 = true := by
  decide +kernel
def t48200 : CertTree := (.branch false t84067 [(2,t84068),(4,t84069),(6,t84070)])
theorem t48200_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,7,9,5,6] [] [] t48200 = true := by
  dsimp only [t48200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84067_ok,t84068_ok,t84069_ok,t84070_ok]
  decide +kernel
def t48199 : CertTree := (.dual 9999 [(833,p 0x5cb4a0524e25262239482c518828c2),(417,p 0x2e525025271a314824418820c2)] [])
theorem t48199_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,9,7,0,5,6] [] [] t48199 = true := by
  decide +kernel
def t48198 : CertTree := (.conflictDup 3 5 9 11)
theorem t48198_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,0,7,0,5,6] [] [] t48198 = true := by
  decide +kernel
def t48197 : CertTree := (.conflictDup 2 4 9 11)
theorem t48197_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,0,7,0,5,6] [] [] t48197 = true := by
  decide +kernel
def t48196 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48196_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,0,7,0,5,6] [9] [] t48196 = true := by
  decide +kernel
def t48195 : CertTree := (.branch false t84063 [(2,t84064),(4,t84065),(7,t84066)])
theorem t48195_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,0,9,5,6] [] [] t48195 = true := by
  dsimp only [t48195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84063_ok,t84064_ok,t84065_ok,t84066_ok]
  decide +kernel
def t48194 : CertTree := (.branch false t84059 [(2,t84060),(4,t84061),(8,t84062)])
theorem t48194_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,9,0,5,6] [] [] t48194 = true := by
  dsimp only [t48194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84059_ok,t84060_ok,t84061_ok,t84062_ok]
  decide +kernel
def t48193 : CertTree := (.conflictDup 3 5 9 11)
theorem t48193_ok : checkTreeNode 12 85 10 [1,3,0,2,9,8,7,0,0,5,6] [] [] t48193 = true := by
  decide +kernel
def t48192 : CertTree := (.conflictDup 2 4 9 11)
theorem t48192_ok : checkTreeNode 12 85 10 [1,3,9,2,0,8,7,0,0,5,6] [] [] t48192 = true := by
  decide +kernel
def t48191 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48191_ok : checkTreeNode 12 85 10 [1,3,0,2,0,8,7,0,0,5,6] [9] [] t48191 = true := by
  decide +kernel
def t48190 : CertTree := (.branch false t84055 [(2,t84056),(4,t84057),(6,t84058)])
theorem t48190_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,9,8,5,6] [] [] t48190 = true := by
  dsimp only [t48190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84055_ok,t84056_ok,t84057_ok,t84058_ok]
  decide +kernel
def t48189 : CertTree := (.branch false t84051 [(2,t84052),(4,t84053),(7,t84054)])
theorem t48189_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,9,0,8,5,6] [] [] t48189 = true := by
  dsimp only [t48189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84051_ok,t84052_ok,t84053_ok,t84054_ok]
  decide +kernel
def t48188 : CertTree := (.conflictDup 3 5 9 11)
theorem t48188_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,0,0,8,5,6] [] [] t48188 = true := by
  decide +kernel
def t48187 : CertTree := (.conflictDup 2 4 9 11)
theorem t48187_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,0,0,8,5,6] [] [] t48187 = true := by
  decide +kernel
def t48186 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48186_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,0,8,5,6] [9] [] t48186 = true := by
  decide +kernel
def t48185 : CertTree := (.branch false t84047 [(2,t84048),(4,t84049),(6,t84050)])
theorem t48185_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,8,9,5,6] [] [] t48185 = true := by
  dsimp only [t48185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84047_ok,t84048_ok,t84049_ok,t84050_ok]
  decide +kernel
def t48184 : CertTree := (.branch false t84043 [(2,t84044),(4,t84045),(8,t84046)])
theorem t48184_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,9,8,0,5,6] [] [] t48184 = true := by
  dsimp only [t48184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84043_ok,t84044_ok,t84045_ok,t84046_ok]
  decide +kernel
def t48183 : CertTree := (.conflictDup 3 5 9 11)
theorem t48183_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,0,8,0,5,6] [] [] t48183 = true := by
  decide +kernel
def t48182 : CertTree := (.conflictDup 2 4 9 11)
theorem t48182_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,0,8,0,5,6] [] [] t48182 = true := by
  decide +kernel
def t48181 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48181_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,0,8,0,5,6] [9] [] t48181 = true := by
  decide +kernel
def t48180 : CertTree := (.branch false t84039 [(2,t84040),(4,t84041),(7,t84042)])
theorem t48180_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,0,9,5,6] [] [] t48180 = true := by
  dsimp only [t48180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84039_ok,t84040_ok,t84041_ok,t84042_ok]
  decide +kernel
def t48179 : CertTree := (.branch false t84035 [(2,t84036),(4,t84037),(8,t84038)])
theorem t48179_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,9,0,5,6] [] [] t48179 = true := by
  dsimp only [t48179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84035_ok,t84036_ok,t84037_ok,t84038_ok]
  decide +kernel
def t48178 : CertTree := (.conflictDup 3 5 9 11)
theorem t48178_ok : checkTreeNode 12 85 10 [1,3,0,2,9,7,8,0,0,5,6] [] [] t48178 = true := by
  decide +kernel
def t48177 : CertTree := (.conflictDup 2 4 9 11)
theorem t48177_ok : checkTreeNode 12 85 10 [1,3,9,2,0,7,8,0,0,5,6] [] [] t48177 = true := by
  decide +kernel
def t48176 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48176_ok : checkTreeNode 12 85 10 [1,3,0,2,0,7,8,0,0,5,6] [9] [] t48176 = true := by
  decide +kernel
def t24880 : CertTree := (.dual 9999 [(435,p 0x2a41cc3c72905922082),(869,p 0x2641cc3c62905922082),(435,p 0x2239cc34629048a1082)] [])
theorem t24880_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,8,6,3,4] [] [] t24880 = true := by
  decide +kernel
def t24879 : CertTree := (.conflictDup 5 7 8 11)
theorem t24879_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,8,0,6,3,4] [] [] t24879 = true := by
  decide +kernel
def t24878 : CertTree := (.conflictDup 4 6 8 11)
theorem t24878_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,0,0,6,3,4] [] [] t24878 = true := by
  decide +kernel
def t24877 : CertTree := (.dual 10002 [(1364,p 0x5d320e61e314818a3122082),(454,p 0x89e39cc14a50e1882),(909,p 0x39ce)] [])
theorem t24877_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,0,0,6,3,4] [] [] t24877 = true := by
  decide +kernel
def t24876 : CertTree := (.conflictDup 0 2 8 10)
theorem t24876_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,0,0,6,3,4] [] [] t24876 = true := by
  decide +kernel
def t24875 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t24875_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,0,6,3,4] [8] [] t24875 = true := by
  decide +kernel
def t24874 : CertTree := (.dual 9999 [(435,p 0x2a41cc3c72905922082),(869,p 0x2641cc3c62905922082),(435,p 0x2239cc34629048a1082)] [])
theorem t24874_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,6,8,3,4] [] [] t24874 = true := by
  decide +kernel
def t24873 : CertTree := (.branch false t48460 [(1,t48461),(2,t48462),(4,t48463),(8,t48464)])
theorem t24873_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,8,6,0,3,4] [] [] t24873 = true := by
  dsimp only [t24873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48460_ok,t48461_ok,t48462_ok,t48463_ok,t48464_ok]
  decide +kernel
def t24872 : CertTree := (.dual 9998 [(636,p 0xb96941728e610728839069a3082),(273,p 0xb96941120e60e72873906922082),(91,p 0xb94940739c48a1082),(909,p 0x25290a1082)] [])
theorem t24872_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,0,6,0,3,4] [] [] t24872 = true := by
  decide +kernel
def t24871 : CertTree := (.dual 50 [(1,p 0xb96941728e62241481ca31a3082),(5,p 0xb96941320e61e314814a3122082),(1,p 0xb92941120e61a314814a3122082),(2,p 0x1ce70a1082)] [])
theorem t24871_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,0,6,0,3,4] [] [] t24871 = true := by
  decide +kernel
def t24870 : CertTree := (.advance 0 2 t48459)
theorem t24870_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,0,6,0,3,4] [] [] t24870 = true := by
  dsimp only [t24870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48459_ok]
  decide +kernel
def t24869 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t24869_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,6,0,3,4] [8] [] t24869 = true := by
  decide +kernel
def t24868 : CertTree := (.conflictDup 5 7 8 10)
theorem t24868_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,0,8,3,4] [] [] t24868 = true := by
  decide +kernel
def t24867 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(4,p 0x38a1082)] [])
theorem t24867_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,8,0,3,4] [] [] t24867 = true := by
  decide +kernel
def t24866 : CertTree := (.dual 9999 [(306,p 0xbae5a0e2d0610828841079a3082),(102,p 0x2eb9283884186962082),(816,p 0x2eb9083884184922082),(103,p 0x5c842048a1082),(408,p 0x25290a1082),(153,p 0xa1082)] [])
theorem t24866_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,6,0,0,3,4] [] [] t24866 = true := by
  decide +kernel
def t24865 : CertTree := (.branch false t48454 [(1,t48455),(4,t48456),(7,t48457),(8,t48458)])
theorem t24865_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,6,0,0,3,4] [] [] t24865 = true := by
  dsimp only [t24865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48454_ok,t48455_ok,t48456_ok,t48457_ok,t48458_ok]
  decide +kernel
def t24864 : CertTree := (.advance 0 2 t48453)
theorem t24864_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,6,0,0,3,4] [] [] t24864 = true := by
  dsimp only [t24864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48453_ok]
  decide +kernel
def t24863 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t24863_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,0,0,3,4] [8] [] t24863 = true := by
  decide +kernel
def t24690 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24690_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,8,7,5,6] [] [] t24690 = true := by
  decide +kernel
def t24689 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t24689_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,0,7,5,6] [] [] t24689 = true := by
  decide +kernel
def t24688 : CertTree := (.branch false t48201 [(2,t48202),(4,t48203),(6,t48204),(7,t48205)])
theorem t24688_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,0,7,5,6] [] [] t24688 = true := by
  dsimp only [t24688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48201_ok,t48202_ok,t48203_ok,t48204_ok,t48205_ok]
  decide +kernel
def t24687 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t24687_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,0,7,5,6] [] [] t24687 = true := by
  decide +kernel
def t24686 : CertTree := (.conflictDup 1 3 9 11)
theorem t24686_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,0,7,5,6] [] [] t24686 = true := by
  decide +kernel
def t24685 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24685_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,0,7,5,6] [8] [] t24685 = true := by
  decide +kernel
def t24684 : CertTree := (.dual 8 [(1,p 0x2a89e39482c518820c2),(1,p 0x318c)] [])
theorem t24684_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,7,8,5,6] [] [] t24684 = true := by
  decide +kernel
def t24683 : CertTree := (.dual 10000 [(667,p 0xb96940a49c9a239482c518828c2),(666,p 0xb94940949c89e314824418820c2)] [])
theorem t24683_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,8,7,0,5,6] [] [] t24683 = true := by
  decide +kernel
def t24682 : CertTree := (.branch false t48196 [(2,t48197),(4,t48198),(6,t48199),(8,t48200)])
theorem t24682_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,0,7,0,5,6] [] [] t24682 = true := by
  dsimp only [t24682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48196_ok,t48197_ok,t48198_ok,t48199_ok,t48200_ok]
  decide +kernel
def t24681 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24681_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,0,7,0,5,6] [] [] t24681 = true := by
  decide +kernel
def t24680 : CertTree := (.conflictDup 1 3 9 11)
theorem t24680_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,0,7,0,5,6] [] [] t24680 = true := by
  decide +kernel
def t24679 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24679_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,0,7,0,5,6] [8] [] t24679 = true := by
  decide +kernel
def t24678 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t24678_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,0,8,5,6] [] [] t24678 = true := by
  decide +kernel
def t24677 : CertTree := (.dual 10000 [(667,p 0xb96940a49c9a239482c518828c2),(666,p 0xb94940949c89e314824418820c2)] [])
theorem t24677_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,8,0,5,6] [] [] t24677 = true := by
  decide +kernel
def t24676 : CertTree := (.branch false t48191 [(2,t48192),(4,t48193),(7,t48194),(8,t48195)])
theorem t24676_ok : checkTreeNode 12 85 9 [1,3,0,2,0,8,7,0,0,5,6] [] [] t24676 = true := by
  dsimp only [t24676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48191_ok,t48192_ok,t48193_ok,t48194_ok,t48195_ok]
  decide +kernel
def t24675 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t24675_ok : checkTreeNode 12 85 9 [1,3,0,2,8,0,7,0,0,5,6] [] [] t24675 = true := by
  decide +kernel
def t24674 : CertTree := (.conflictDup 1 3 9 11)
theorem t24674_ok : checkTreeNode 12 85 9 [1,3,8,2,0,0,7,0,0,5,6] [] [] t24674 = true := by
  decide +kernel
def t24673 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t24673_ok : checkTreeNode 12 85 9 [1,3,0,2,0,0,7,0,0,5,6] [8] [] t24673 = true := by
  decide +kernel
def t24672 : CertTree := (.branch false t48186 [(2,t48187),(4,t48188),(6,t48189),(7,t48190)])
theorem t24672_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,8,5,6] [] [] t24672 = true := by
  dsimp only [t24672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48186_ok,t48187_ok,t48188_ok,t48189_ok,t48190_ok]
  decide +kernel
def t24671 : CertTree := (.branch false t48181 [(2,t48182),(4,t48183),(6,t48184),(8,t48185)])
theorem t24671_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,8,0,5,6] [] [] t24671 = true := by
  dsimp only [t24671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48181_ok,t48182_ok,t48183_ok,t48184_ok,t48185_ok]
  decide +kernel
def t24670 : CertTree := (.branch false t48176 [(2,t48177),(4,t48178),(7,t48179),(8,t48180)])
theorem t24670_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,8,0,0,5,6] [] [] t24670 = true := by
  dsimp only [t24670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48176_ok,t48177_ok,t48178_ok,t48179_ok,t48180_ok]
  decide +kernel
def t24669 : CertTree := (.dual 9997 [(208,p 0xbaeb94730839441c834618830c2),(625,p 0xbaea92730839439c834618830c2),(1042,p 0xaa239ce)] [])
theorem t24669_ok : checkTreeNode 12 85 9 [1,3,0,2,8,7,0,0,0,5,6] [] [] t24669 = true := by
  decide +kernel
def t24668 : CertTree := (.conflictDup 1 3 9 11)
theorem t24668_ok : checkTreeNode 12 85 9 [1,3,8,2,0,7,0,0,0,5,6] [] [] t24668 = true := by
  decide +kernel
def t24667 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24667_ok : checkTreeNode 12 85 9 [1,3,0,2,0,7,0,0,0,5,6] [8] [] t24667 = true := by
  decide +kernel
def t12120 : CertTree := (.branch false t24875 [(1,t24876),(2,t24877),(4,t24878),(6,t24879),(7,t24880)])
theorem t12120_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,0,6,3,4] [] [] t12120 = true := by
  dsimp only [t12120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24875_ok,t24876_ok,t24877_ok,t24878_ok,t24879_ok,t24880_ok]
  decide +kernel
def t12119 : CertTree := (.branch false t24869 [(1,t24870),(2,t24871),(4,t24872),(6,t24873),(8,t24874)])
theorem t12119_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,6,0,3,4] [] [] t12119 = true := by
  dsimp only [t12119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24869_ok,t24870_ok,t24871_ok,t24872_ok,t24873_ok,t24874_ok]
  decide +kernel
def t12118 : CertTree := (.branch false t24863 [(1,t24864),(2,t24865),(4,t24866),(7,t24867),(8,t24868)])
theorem t12118_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,6,0,0,3,4] [] [] t12118 = true := by
  dsimp only [t12118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24863_ok,t24864_ok,t24865_ok,t24866_ok,t24867_ok,t24868_ok]
  decide +kernel
def t11985 : CertTree := (.branch false t24685 [(2,t24686),(4,t24687),(5,t24688),(6,t24689),(7,t24690)])
theorem t11985_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,7,5,6] [] [] t11985 = true := by
  dsimp only [t11985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24685_ok,t24686_ok,t24687_ok,t24688_ok,t24689_ok,t24690_ok]
  decide +kernel
def t11984 : CertTree := (.branch false t24679 [(2,t24680),(4,t24681),(5,t24682),(6,t24683),(8,t24684)])
theorem t11984_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,7,0,5,6] [] [] t11984 = true := by
  dsimp only [t11984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24679_ok,t24680_ok,t24681_ok,t24682_ok,t24683_ok,t24684_ok]
  decide +kernel
def t11983 : CertTree := (.branch false t24673 [(2,t24674),(4,t24675),(5,t24676),(7,t24677),(8,t24678)])
theorem t11983_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,7,0,0,5,6] [] [] t11983 = true := by
  dsimp only [t11983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24673_ok,t24674_ok,t24675_ok,t24676_ok,t24677_ok,t24678_ok]
  decide +kernel
def t11982 : CertTree := (.branch false t24667 [(2,t24668),(4,t24669),(6,t24670),(7,t24671),(8,t24672)])
theorem t11982_ok : checkTreeNode 12 85 8 [1,3,0,2,0,7,0,0,0,5,6] [] [] t11982 = true := by
  dsimp only [t11982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24667_ok,t24668_ok,t24669_ok,t24670_ok,t24671_ok,t24672_ok]
  decide +kernel
def t11981 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(1,p 0x2a89e318c),(1,p 0x89e318c)] [])
theorem t11981_ok : checkTreeNode 12 85 8 [1,3,0,2,7,0,0,0,0,5,6] [] [] t11981 = true := by
  decide +kernel
def t11980 : CertTree := (.conflictDup 0 3 9 11)
theorem t11980_ok : checkTreeNode 12 85 8 [1,3,7,2,0,0,0,0,0,5,6] [] [] t11980 = true := by
  decide +kernel
def t11979 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t11979_ok : checkTreeNode 12 85 8 [1,3,0,2,0,0,0,0,0,5,6] [7] [] t11979 = true := by
  decide +kernel
def t5079 : CertTree := (.advance 9 11 t12120)
theorem t5079_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,6,3,4] [] [] t5079 = true := by
  dsimp only [t5079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12120_ok]
  decide +kernel
def t5078 : CertTree := (.advance 9 11 t12119)
theorem t5078_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,6,0,3,4] [] [] t5078 = true := by
  dsimp only [t5078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12119_ok]
  decide +kernel
def t5077 : CertTree := (.advance 9 11 t12118)
theorem t5077_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,6,0,0,3,4] [] [] t5077 = true := by
  dsimp only [t5077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12118_ok]
  decide +kernel
def t5076 : CertTree := (.dual 10002 [(531,p 0x175d724e61072873906962882),(439,p 0x175d320e60e72873906962882),(151,p 0x1754739c48a1082),(19,p 0x5d31ce70a1082),(15,p 0x5531ce70a1082),(370,p 0x5511ce70a1082),(195,p 0x111ce70a1082),(337,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t5076_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,0,0,0,3,4] [] [] t5076 = true := by
  decide +kernel
def t5075 : CertTree := (.dual 10002 [(1111,p 0x175d320e61e314818a3122082),(556,p 0x174d120e61a294814a3122082)] [])
theorem t5075_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,0,0,0,3,4] [] [] t5075 = true := by
  decide +kernel
def t5074 : CertTree := (.conflictDup 0 2 9 11)
theorem t5074_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,0,0,0,3,4] [] [] t5074 = true := by
  decide +kernel
def t5073 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5073_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,0,3,4] [6] [] t5073 = true := by
  decide +kernel
def t4975 : CertTree := (.branch false t11979 [(2,t11980),(4,t11981),(5,t11982),(6,t11983),(7,t11984),(8,t11985)])
theorem t4975_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,0,5,6] [] [] t4975 = true := by
  dsimp only [t4975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11979_ok,t11980_ok,t11981_ok,t11982_ok,t11983_ok,t11984_ok,t11985_ok]
  decide +kernel
def t4974 : CertTree := (.dual 8 [(1,p 0xb96b50b5a4baa89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t4974_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,6,5,0] [] [] t4974 = true := by
  decide +kernel
def t4973 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a9a239482c518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(1,p 0xb5ac318c)] [])
theorem t4973_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,6,0,5,0] [] [] t4973 = true := by
  decide +kernel
def t4972 : CertTree := (.dual 7 [(1,p 0xb96b51754a41c89e39482c418820c2)] [])
theorem t4972_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,6,0,0,5,0] [] [] t4972 = true := by
  decide +kernel
def t4971 : CertTree := (.dual 9997 [(250,p 0xb96b5175d728e622414834618830c2),(83,p 0xb96b5175d524e61e394834618830c2),(500,p 0xb96b5175d320e61e394824418820c2),(500,p 0xb96b51755120e61e314824418820c2)] [])
theorem t4971_ok : checkTreeNode 12 85 7 [1,3,0,2,0,6,0,0,0,5,0] [] [] t4971 = true := by
  decide +kernel
def t4970 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t4970_ok : checkTreeNode 12 85 7 [1,3,0,2,6,0,0,0,0,5,0] [] [] t4970 = true := by
  decide +kernel
def t4969 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4969_ok : checkTreeNode 12 85 7 [1,3,6,2,0,0,0,0,0,5,0] [] [] t4969 = true := by
  decide +kernel
def t4968 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4968_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,0,5,0] [6] [] t4968 = true := by
  decide +kernel
def t1804 : CertTree := (.branch false t5073 [(1,t5074),(2,t5075),(4,t5076),(6,t5077),(7,t5078),(8,t5079)])
theorem t1804_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,0,0,3,4] [] [] t1804 = true := by
  dsimp only [t1804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5073_ok,t5074_ok,t5075_ok,t5076_ok,t5077_ok,t5078_ok,t5079_ok]
  decide +kernel
def t1803 : CertTree := (.conflictDup 3 5 9 11)
theorem t1803_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,0,0,3,4] [] [] t1803 = true := by
  decide +kernel
def t1802 : CertTree := (.conflictDup 2 4 9 11)
theorem t1802_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,0,0,3,4] [] [] t1802 = true := by
  decide +kernel
def t1800 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t1800_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,0,3,4] [5] [] t1800 = true := by
  decide +kernel
def t1741 : CertTree := (.branch false t4968 [(2,t4969),(4,t4970),(5,t4971),(6,t4972),(7,t4973),(8,t4974),(10,t4975)])
theorem t1741_ok : checkTreeNode 12 85 6 [1,3,0,2,0,0,0,0,0,5,0] [] [] t1741 = true := by
  dsimp only [t1741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4968_ok,t4969_ok,t4970_ok,t4971_ok,t4972_ok,t4973_ok,t4974_ok,t4975_ok]
  decide +kernel
end Pure12L85
