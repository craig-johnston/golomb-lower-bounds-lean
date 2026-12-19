import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t154465 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154465_ok : checkTreeNode 12 85 12 [5,1,0,3,0,7,9,11,4,8,2] [] [] t154465 = true := by
  decide +kernel
def t154464 : CertTree := (.conflictDup 3 5 8 11)
theorem t154464_ok : checkTreeNode 12 85 12 [5,1,0,3,11,7,9,0,4,8,2] [] [] t154464 = true := by
  decide +kernel
def t154463 : CertTree := (.conflictDup 2 4 8 11)
theorem t154463_ok : checkTreeNode 12 85 12 [5,1,11,3,0,7,9,0,4,8,2] [] [] t154463 = true := by
  decide +kernel
def t154462 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154462_ok : checkTreeNode 12 85 12 [5,1,0,3,0,7,9,0,4,8,2] [11] [] t154462 = true := by
  decide +kernel
def t154461 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154461_ok : checkTreeNode 12 85 12 [5,1,0,3,0,8,4,11,10,7,2] [] [] t154461 = true := by
  decide +kernel
def t154460 : CertTree := (.conflictDup 4 6 8 11)
theorem t154460_ok : checkTreeNode 12 85 12 [5,1,0,3,11,8,4,0,10,7,2] [] [] t154460 = true := by
  decide +kernel
def t154459 : CertTree := (.conflictDup 0 3 8 10)
theorem t154459_ok : checkTreeNode 12 85 12 [5,1,11,3,0,8,4,0,10,7,2] [] [] t154459 = true := by
  decide +kernel
def t154458 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154458_ok : checkTreeNode 12 85 12 [5,1,0,3,0,8,4,0,10,7,2] [11] [] t154458 = true := by
  decide +kernel
def t154457 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154457_ok : checkTreeNode 12 85 12 [5,1,0,3,0,8,4,10,11,7,2] [] [] t154457 = true := by
  decide +kernel
def t154456 : CertTree := (.conflictDup 3 5 6 8)
theorem t154456_ok : checkTreeNode 12 85 12 [5,1,0,3,11,8,4,10,0,7,2] [] [] t154456 = true := by
  decide +kernel
def t154455 : CertTree := (.conflictDup 2 4 6 8)
theorem t154455_ok : checkTreeNode 12 85 12 [5,1,11,3,0,8,4,10,0,7,2] [] [] t154455 = true := by
  decide +kernel
def t154454 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154454_ok : checkTreeNode 12 85 12 [5,1,0,3,0,8,4,10,0,7,2] [11] [] t154454 = true := by
  decide +kernel
def t154453 : CertTree := (.conflictDup 5 7 8 10)
theorem t154453_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,11,10,8,7,2] [] [] t154453 = true := by
  decide +kernel
def t154452 : CertTree := (.conflictDup 4 6 8 10)
theorem t154452_ok : checkTreeNode 12 85 12 [5,1,0,3,11,4,0,10,8,7,2] [] [] t154452 = true := by
  decide +kernel
def t154451 : CertTree := (.conflictDup 0 3 8 11)
theorem t154451_ok : checkTreeNode 12 85 12 [5,1,11,3,0,4,0,10,8,7,2] [] [] t154451 = true := by
  decide +kernel
def t154450 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154450_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,0,10,8,7,2] [11] [] t154450 = true := by
  decide +kernel
def t154449 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t154449_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,10,11,8,7,2] [] [] t154449 = true := by
  decide +kernel
def t154448 : CertTree := (.conflictDup 4 6 8 10)
theorem t154448_ok : checkTreeNode 12 85 12 [5,1,0,3,11,4,10,0,8,7,2] [] [] t154448 = true := by
  decide +kernel
def t154447 : CertTree := (.conflictDup 0 3 8 11)
theorem t154447_ok : checkTreeNode 12 85 12 [5,1,11,3,0,4,10,0,8,7,2] [] [] t154447 = true := by
  decide +kernel
def t154446 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154446_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,10,0,8,7,2] [11] [] t154446 = true := by
  decide +kernel
def t154445 : CertTree := (.conflictDup 6 8 8 11)
theorem t154445_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,8,11,10,7,2] [] [] t154445 = true := by
  decide +kernel
def t154444 : CertTree := (.dual 10004 [(556,p 0x172d071683094144a083c718838c2),(277,p 0x4c841c420c24418820c2)] [])
theorem t154444_ok : checkTreeNode 12 85 12 [5,1,0,3,11,4,8,0,10,7,2] [] [] t154444 = true := by
  decide +kernel
def t154443 : CertTree := (.conflictDup 0 3 8 10)
theorem t154443_ok : checkTreeNode 12 85 12 [5,1,11,3,0,4,8,0,10,7,2] [] [] t154443 = true := by
  decide +kernel
def t154442 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154442_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,8,0,10,7,2] [11] [] t154442 = true := by
  decide +kernel
def t154441 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t154441_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,9,11,7,8,2] [] [] t154441 = true := by
  decide +kernel
def t154440 : CertTree := (.conflictDup 4 6 8 10)
theorem t154440_ok : checkTreeNode 12 85 12 [5,1,0,3,11,4,9,0,7,8,2] [] [] t154440 = true := by
  decide +kernel
def t154439 : CertTree := (.conflictDup 0 3 8 11)
theorem t154439_ok : checkTreeNode 12 85 12 [5,1,11,3,0,4,9,0,7,8,2] [] [] t154439 = true := by
  decide +kernel
def t154438 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154438_ok : checkTreeNode 12 85 12 [5,1,0,3,0,4,9,0,7,8,2] [11] [] t154438 = true := by
  decide +kernel
def t114552 : CertTree := (.branch false t154462 [(2,t154463),(4,t154464),(7,t154465)])
theorem t114552_ok : checkTreeNode 12 85 11 [5,1,0,3,0,7,9,0,4,8,2] [] [] t114552 = true := by
  dsimp only [t114552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154462_ok,t154463_ok,t154464_ok,t154465_ok]
  decide +kernel
def t114551 : CertTree := (.branch false t154458 [(2,t154459),(4,t154460),(7,t154461)])
theorem t114551_ok : checkTreeNode 12 85 11 [5,1,0,3,0,8,4,0,10,7,2] [] [] t114551 = true := by
  dsimp only [t114551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154458_ok,t154459_ok,t154460_ok,t154461_ok]
  decide +kernel
def t114550 : CertTree := (.branch false t154454 [(2,t154455),(4,t154456),(8,t154457)])
theorem t114550_ok : checkTreeNode 12 85 11 [5,1,0,3,0,8,4,10,0,7,2] [] [] t114550 = true := by
  dsimp only [t114550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154454_ok,t154455_ok,t154456_ok,t154457_ok]
  decide +kernel
def t114549 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t114549_ok : checkTreeNode 12 85 11 [5,1,0,3,10,8,4,0,0,7,2] [] [] t114549 = true := by
  decide +kernel
def t114548 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t114548_ok : checkTreeNode 12 85 11 [5,1,10,3,0,8,4,0,0,7,2] [] [] t114548 = true := by
  decide +kernel
def t114547 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114547_ok : checkTreeNode 12 85 11 [5,1,0,3,0,8,4,0,0,7,2] [10] [] t114547 = true := by
  decide +kernel
def t114546 : CertTree := (.branch false t154450 [(2,t154451),(4,t154452),(6,t154453)])
theorem t114546_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,0,10,8,7,2] [] [] t114546 = true := by
  dsimp only [t114546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154450_ok,t154451_ok,t154452_ok,t154453_ok]
  decide +kernel
def t114545 : CertTree := (.branch false t154446 [(2,t154447),(4,t154448),(7,t154449)])
theorem t114545_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,10,0,8,7,2] [] [] t114545 = true := by
  dsimp only [t114545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154446_ok,t154447_ok,t154448_ok,t154449_ok]
  decide +kernel
def t114544 : CertTree := (.conflictDup 3 6 8 11)
theorem t114544_ok : checkTreeNode 12 85 11 [5,1,0,3,10,4,0,0,8,7,2] [] [] t114544 = true := by
  decide +kernel
def t114543 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t114543_ok : checkTreeNode 12 85 11 [5,1,10,3,0,4,0,0,8,7,2] [] [] t114543 = true := by
  decide +kernel
def t114542 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114542_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,0,0,8,7,2] [10] [] t114542 = true := by
  decide +kernel
def t114541 : CertTree := (.branch false t154442 [(2,t154443),(4,t154444),(7,t154445)])
theorem t114541_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,8,0,10,7,2] [] [] t114541 = true := by
  dsimp only [t114541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154442_ok,t154443_ok,t154444_ok,t154445_ok]
  decide +kernel
def t114540 : CertTree := (.dual 10000 [(244,p 0x5cb4a05a4e2d2622414834618828c2),(732,p 0x2e5a5025271e394824418820c2),(487,p 0x1725281e314824418820c2)] [])
theorem t114540_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,8,10,0,7,2] [] [] t114540 = true := by
  decide +kernel
def t114539 : CertTree := (.dual 5 [(1,p 0x174c841c420c24418818c2),(1,p 0x264210)] [])
theorem t114539_ok : checkTreeNode 12 85 11 [5,1,0,3,10,4,8,0,0,7,2] [] [] t114539 = true := by
  decide +kernel
def t114538 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t114538_ok : checkTreeNode 12 85 11 [5,1,10,3,0,4,8,0,0,7,2] [] [] t114538 = true := by
  decide +kernel
def t114537 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t114537_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,8,0,0,7,2] [10] [] t114537 = true := by
  decide +kernel
def t114536 : CertTree := (.branch false t154438 [(2,t154439),(4,t154440),(7,t154441)])
theorem t114536_ok : checkTreeNode 12 85 11 [5,1,0,3,0,4,9,0,7,8,2] [] [] t114536 = true := by
  dsimp only [t114536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154438_ok,t154439_ok,t154440_ok,t154441_ok]
  decide +kernel
def t75379 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t75379_ok : checkTreeNode 12 85 10 [5,1,0,3,0,7,0,9,4,8,2] [] [] t75379 = true := by
  decide +kernel
def t75378 : CertTree := (.advance 9 11 t114552)
theorem t75378_ok : checkTreeNode 12 85 10 [5,1,0,3,0,7,9,0,4,8,2] [] [] t75378 = true := by
  dsimp only [t75378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114552_ok]
  decide +kernel
def t75377 : CertTree := (.conflictDup 3 5 8 10)
theorem t75377_ok : checkTreeNode 12 85 10 [5,1,0,3,9,7,0,0,4,8,2] [] [] t75377 = true := by
  decide +kernel
def t75376 : CertTree := (.conflictDup 1 3 9 11)
theorem t75376_ok : checkTreeNode 12 85 10 [5,1,9,3,0,7,0,0,4,8,2] [] [] t75376 = true := by
  decide +kernel
def t75375 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75375_ok : checkTreeNode 12 85 10 [5,1,0,3,0,7,0,0,4,8,2] [9] [] t75375 = true := by
  decide +kernel
def t75374 : CertTree := (.branch false t114547 [(2,t114548),(4,t114549),(7,t114550),(8,t114551)])
theorem t75374_ok : checkTreeNode 12 85 10 [5,1,0,3,0,8,4,0,0,7,2] [] [] t75374 = true := by
  dsimp only [t75374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114547_ok,t114548_ok,t114549_ok,t114550_ok,t114551_ok]
  decide +kernel
def t75373 : CertTree := (.branch false t114542 [(2,t114543),(4,t114544),(6,t114545),(7,t114546)])
theorem t75373_ok : checkTreeNode 12 85 10 [5,1,0,3,0,4,0,0,8,7,2] [] [] t75373 = true := by
  dsimp only [t75373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114542_ok,t114543_ok,t114544_ok,t114545_ok,t114546_ok]
  decide +kernel
def t75372 : CertTree := (.branch false t114537 [(2,t114538),(4,t114539),(7,t114540),(8,t114541)])
theorem t75372_ok : checkTreeNode 12 85 10 [5,1,0,3,0,4,8,0,0,7,2] [] [] t75372 = true := by
  dsimp only [t75372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114537_ok,t114538_ok,t114539_ok,t114540_ok,t114541_ok]
  decide +kernel
def t75371 : CertTree := (.dual 10003 [(278,p 0x172ce626494834618830c2),(1111,p 0x1120e61e314824418820c2)] [])
theorem t75371_ok : checkTreeNode 12 85 10 [5,1,0,3,0,4,0,9,7,8,2] [] [] t75371 = true := by
  decide +kernel
def t75370 : CertTree := (.advance 9 11 t114536)
theorem t75370_ok : checkTreeNode 12 85 10 [5,1,0,3,0,4,9,0,7,8,2] [] [] t75370 = true := by
  dsimp only [t75370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114536_ok]
  decide +kernel
def t75369 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t75369_ok : checkTreeNode 12 85 10 [5,1,0,3,9,4,0,0,7,8,2] [] [] t75369 = true := by
  decide +kernel
def t75368 : CertTree := (.conflictDup 1 3 9 11)
theorem t75368_ok : checkTreeNode 12 85 10 [5,1,9,3,0,4,0,0,7,8,2] [] [] t75368 = true := by
  decide +kernel
def t75367 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75367_ok : checkTreeNode 12 85 10 [5,1,0,3,0,4,0,0,7,8,2] [9] [] t75367 = true := by
  decide +kernel
def t40529 : CertTree := (.branch false t75375 [(2,t75376),(4,t75377),(6,t75378),(7,t75379)])
theorem t40529_ok : checkTreeNode 12 85 9 [5,1,0,3,0,7,0,0,4,8,2] [] [] t40529 = true := by
  dsimp only [t40529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75375_ok,t75376_ok,t75377_ok,t75378_ok,t75379_ok]
  decide +kernel
def t40528 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e39482c518820c2)] [])
theorem t40528_ok : checkTreeNode 12 85 9 [5,1,0,3,0,7,0,8,4,0,2] [] [] t40528 = true := by
  decide +kernel
def t40527 : CertTree := (.dual 10001 [(417,p 0x172d492e5a0e25061e39482c518820c2),(833,p 0x172d492e4a0e21061e39482c518820c2)] [])
theorem t40527_ok : checkTreeNode 12 85 9 [5,1,0,3,0,7,8,0,4,0,2] [] [] t40527 = true := by
  decide +kernel
def t40526 : CertTree := (.dual 9998 [(526,p 0x172d492eb92730939439c834618828c2),(263,p 0x172d492e98e730739439c82c518820c2),(1053,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40526_ok : checkTreeNode 12 85 9 [5,1,0,3,8,7,0,0,4,0,2] [] [] t40526 = true := by
  decide +kernel
def t40525 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40525_ok : checkTreeNode 12 85 9 [5,1,8,3,0,7,0,0,4,0,2] [] [] t40525 = true := by
  decide +kernel
def t40524 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40524_ok : checkTreeNode 12 85 9 [5,1,0,3,0,7,0,0,4,0,2] [8] [] t40524 = true := by
  decide +kernel
def t40523 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t40523_ok : checkTreeNode 12 85 9 [5,1,0,3,0,0,4,0,8,7,2] [] [] t40523 = true := by
  decide +kernel
def t40522 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t40522_ok : checkTreeNode 12 85 9 [5,1,0,3,0,0,4,8,0,7,2] [] [] t40522 = true := by
  decide +kernel
def t40521 : CertTree := (.advance 9 11 t75374)
theorem t40521_ok : checkTreeNode 12 85 9 [5,1,0,3,0,8,4,0,0,7,2] [] [] t40521 = true := by
  dsimp only [t40521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75374_ok]
  decide +kernel
def t40520 : CertTree := (.dual 8 [(1,p 0xbae520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t40520_ok : checkTreeNode 12 85 9 [5,1,0,3,8,0,4,0,0,7,2] [] [] t40520 = true := by
  decide +kernel
def t40519 : CertTree := (.conflictDup 1 3 9 11)
theorem t40519_ok : checkTreeNode 12 85 9 [5,1,8,3,0,0,4,0,0,7,2] [] [] t40519 = true := by
  decide +kernel
def t40518 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t40518_ok : checkTreeNode 12 85 9 [5,1,0,3,0,0,4,0,0,7,2] [8] [] t40518 = true := by
  decide +kernel
def t40517 : CertTree := (.advance 9 11 t75373)
theorem t40517_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,0,8,7,2] [] [] t40517 = true := by
  dsimp only [t40517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75373_ok]
  decide +kernel
def t40516 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t40516_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,8,0,7,2] [] [] t40516 = true := by
  decide +kernel
def t40515 : CertTree := (.advance 9 11 t75372)
theorem t40515_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,8,0,0,7,2] [] [] t40515 = true := by
  dsimp only [t40515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75372_ok]
  decide +kernel
def t40514 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce),(1,p 0x4a52)] [])
theorem t40514_ok : checkTreeNode 12 85 9 [5,1,0,3,8,4,0,0,0,7,2] [] [] t40514 = true := by
  decide +kernel
def t40513 : CertTree := (.conflictDup 1 3 9 11)
theorem t40513_ok : checkTreeNode 12 85 9 [5,1,8,3,0,4,0,0,0,7,2] [] [] t40513 = true := by
  decide +kernel
def t40512 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t40512_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,0,0,7,2] [8] [] t40512 = true := by
  decide +kernel
def t40511 : CertTree := (.branch false t75367 [(2,t75368),(4,t75369),(6,t75370),(7,t75371)])
theorem t40511_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,0,7,8,2] [] [] t40511 = true := by
  dsimp only [t40511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75367_ok,t75368_ok,t75369_ok,t75370_ok,t75371_ok]
  decide +kernel
def t40510 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e39482c518820c2)] [])
theorem t40510_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,8,7,0,2] [] [] t40510 = true := by
  decide +kernel
def t40509 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t40509_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,8,0,7,0,2] [] [] t40509 = true := by
  decide +kernel
def t40508 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40508_ok : checkTreeNode 12 85 9 [5,1,0,3,8,4,0,0,7,0,2] [] [] t40508 = true := by
  decide +kernel
def t40507 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40507_ok : checkTreeNode 12 85 9 [5,1,8,3,0,4,0,0,7,0,2] [] [] t40507 = true := by
  decide +kernel
def t40506 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40506_ok : checkTreeNode 12 85 9 [5,1,0,3,0,4,0,0,7,0,2] [8] [] t40506 = true := by
  decide +kernel
def t19921 : CertTree := (.dual 10002 [(1667,p 0xba679e314824418820c2),(833,p 0x1e6962948),(833,p 0x1e318c)] [])
theorem t19921_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,0,0,4,7,2] [] [] t19921 = true := by
  decide +kernel
def t19920 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t19920_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,0,7,4,0,2] [] [] t19920 = true := by
  decide +kernel
def t19919 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t19919_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,7,0,4,0,2] [] [] t19919 = true := by
  decide +kernel
def t19918 : CertTree := (.branch false t40524 [(2,t40525),(4,t40526),(6,t40527),(7,t40528),(9,t40529)])
theorem t19918_ok : checkTreeNode 12 85 8 [5,1,0,3,0,7,0,0,4,0,2] [] [] t19918 = true := by
  dsimp only [t19918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40524_ok,t40525_ok,t40526_ok,t40527_ok,t40528_ok,t40529_ok]
  decide +kernel
def t19917 : CertTree := (.dual 9999 [(270,p 0x2e5a925d74c8314398834518828c2),(811,p 0x2e5a925d344731439882c518828c2),(1351,p 0xb52889e318c),(271,p 0xa528318c)] [])
theorem t19917_ok : checkTreeNode 12 85 8 [5,1,0,3,7,0,0,0,4,0,2] [] [] t19917 = true := by
  decide +kernel
def t19916 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19916_ok : checkTreeNode 12 85 8 [5,1,7,3,0,0,0,0,4,0,2] [] [] t19916 = true := by
  decide +kernel
def t19915 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19915_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,0,0,4,0,2] [7] [] t19915 = true := by
  decide +kernel
def t19914 : CertTree := (.branch false t40518 [(2,t40519),(4,t40520),(5,t40521),(7,t40522),(8,t40523)])
theorem t19914_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,4,0,0,7,2] [] [] t19914 = true := by
  dsimp only [t19914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40518_ok,t40519_ok,t40520_ok,t40521_ok,t40522_ok,t40523_ok]
  decide +kernel
def t19913 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t19913_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,4,0,7,0,2] [] [] t19913 = true := by
  decide +kernel
def t19912 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t19912_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,4,7,0,0,2] [] [] t19912 = true := by
  decide +kernel
def t19911 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19911_ok : checkTreeNode 12 85 8 [5,1,0,3,0,7,4,0,0,0,2] [] [] t19911 = true := by
  decide +kernel
def t19910 : CertTree := (.dual 4999 [(345,p 0x2ebae5a0e4c8314398834518828c2),(172,p 0x2ebae4a0e44731439882c518828c2),(345,p 0x5c94a4318c)] [])
theorem t19910_ok : checkTreeNode 12 85 8 [5,1,0,3,7,0,4,0,0,0,2] [] [] t19910 = true := by
  decide +kernel
def t19909 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19909_ok : checkTreeNode 12 85 8 [5,1,7,3,0,0,4,0,0,0,2] [] [] t19909 = true := by
  decide +kernel
def t19908 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19908_ok : checkTreeNode 12 85 8 [5,1,0,3,0,0,4,0,0,0,2] [7] [] t19908 = true := by
  decide +kernel
def t19907 : CertTree := (.branch false t40512 [(2,t40513),(4,t40514),(6,t40515),(7,t40516),(8,t40517)])
theorem t19907_ok : checkTreeNode 12 85 8 [5,1,0,3,0,4,0,0,0,7,2] [] [] t19907 = true := by
  dsimp only [t19907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40512_ok,t40513_ok,t40514_ok,t40515_ok,t40516_ok,t40517_ok]
  decide +kernel
def t19906 : CertTree := (.branch false t40506 [(2,t40507),(4,t40508),(6,t40509),(7,t40510),(9,t40511)])
theorem t19906_ok : checkTreeNode 12 85 8 [5,1,0,3,0,4,0,0,7,0,2] [] [] t19906 = true := by
  dsimp only [t19906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40506_ok,t40507_ok,t40508_ok,t40509_ok,t40510_ok,t40511_ok]
  decide +kernel
def t19905 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t19905_ok : checkTreeNode 12 85 8 [5,1,0,3,0,4,0,7,0,0,2] [] [] t19905 = true := by
  decide +kernel
def t19904 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19904_ok : checkTreeNode 12 85 8 [5,1,0,3,0,4,7,0,0,0,2] [] [] t19904 = true := by
  decide +kernel
def t19903 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19903_ok : checkTreeNode 12 85 8 [5,1,0,3,7,4,0,0,0,0,2] [] [] t19903 = true := by
  decide +kernel
def t19902 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19902_ok : checkTreeNode 12 85 8 [5,1,7,3,0,4,0,0,0,0,2] [] [] t19902 = true := by
  decide +kernel
def t19901 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19901_ok : checkTreeNode 12 85 8 [5,1,0,3,0,4,0,0,0,0,2] [7] [] t19901 = true := by
  decide +kernel
def t9115 : CertTree := (.branch false t19915 [(2,t19916),(4,t19917),(5,t19918),(6,t19919),(7,t19920),(9,t19921)])
theorem t9115_ok : checkTreeNode 12 85 7 [5,1,0,3,0,0,0,0,4,0,2] [] [] t9115 = true := by
  dsimp only [t9115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19915_ok,t19916_ok,t19917_ok,t19918_ok,t19919_ok,t19920_ok,t19921_ok]
  decide +kernel
def t9114 : CertTree := (.branch false t19908 [(2,t19909),(4,t19910),(5,t19911),(7,t19912),(8,t19913),(9,t19914)])
theorem t9114_ok : checkTreeNode 12 85 7 [5,1,0,3,0,0,4,0,0,0,2] [] [] t9114 = true := by
  dsimp only [t9114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19908_ok,t19909_ok,t19910_ok,t19911_ok,t19912_ok,t19913_ok,t19914_ok]
  decide +kernel
def t9113 : CertTree := (.branch false t19901 [(2,t19902),(4,t19903),(6,t19904),(7,t19905),(8,t19906),(9,t19907)])
theorem t9113_ok : checkTreeNode 12 85 7 [5,1,0,3,0,4,0,0,0,0,2] [] [] t9113 = true := by
  dsimp only [t9113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19901_ok,t19902_ok,t19903_ok,t19904_ok,t19905_ok,t19906_ok,t19907_ok]
  decide +kernel
def t3459 : CertTree := (.dual 10000 [(118,p 0x175d33c729068c310b),(947,p 0x174d13c62905883109),(414,p 0x113cf2c52904883107),(1775,p 0x89e68a5285),(415,p 0x1e68a5285)] [])
theorem t3459_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,0,5,4,2] [] [] t3459 = true := by
  decide +kernel
def t3458 : CertTree := (.dual 10003 [(455,p 0x2e5a5055144629058a3109),(454,p 0x2e5a504d144629058a3109),(455,p 0x2e5a504d14462904883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3458_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,5,0,4,2] [] [] t3458 = true := by
  decide +kernel
def t3457 : CertTree := (.dual 5000 [(156,p 0x2eb9683953c729058a3109),(469,p 0x2eb9283913c729058a3109),(2500,p 0x3)] [])
theorem t3457_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,5,0,0,4,2] [] [] t3457 = true := by
  decide +kernel
def t3456 : CertTree := (.dual 20 [(1,p 0x2eba641cc3c729058a3109),(1,p 0x2eba641cc3c72904883109),(1,p 0x2eba241cc3c72904883109),(4,p 0x5)] [])
theorem t3456_ok : checkTreeNode 12 85 6 [0,1,0,3,0,5,0,0,0,4,2] [] [] t3456 = true := by
  decide +kernel
def t3455 : CertTree := (.dual 10004 [(146,p 0x2ebaeb90628831078e310d),(631,p 0x2ebaa88e628731058a3109),(485,p 0x2eba288e62863104883109),(49,p 0xa4a478e6305),(97,p 0xa4a478c6305),(4369,p 0x3)] [])
theorem t3455_ok : checkTreeNode 12 85 6 [0,1,0,3,5,0,0,0,0,4,2] [] [] t3455 = true := by
  decide +kernel
def t3454 : CertTree := (.conflictDup 1 3 9 11)
theorem t3454_ok : checkTreeNode 12 85 6 [0,1,5,3,0,0,0,0,0,4,2] [] [] t3454 = true := by
  decide +kernel
def t3453 : CertTree := (.conflictDup 0 2 9 11)
theorem t3453_ok : checkTreeNode 12 85 6 [5,1,0,3,0,0,0,0,0,4,2] [] [] t3453 = true := by
  decide +kernel
def t3452 : CertTree := (.dual 48 [(2,p 0x5d75d344729068a310b),(1,p 0x5d74d13c62905883109),(2,p 0x5d74513c62904883109),(3,p 0x5d144f3452903863107),(1,p 0x89e68a5285),(15,p 0x3)] [])
theorem t3452_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,0,0,4,2] [5] [] t3452 = true := by
  decide +kernel
def t3451 : CertTree := (.dual 10000 [(118,p 0x175d33c729068c310b),(947,p 0x174d13c62905883109),(414,p 0x113cf2c52904883107),(1775,p 0x89e68a5285),(415,p 0x1e68a5285)] [])
theorem t3451_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,0,4,5,2] [] [] t3451 = true := by
  decide +kernel
def t3450 : CertTree := (.dual 10000 [(222,p 0x5cb5245a905d344729068a310b),(111,p 0x5cb5245a904d13c72905883109),(889,p 0x5cb5245a904d13c62905883109),(111,p 0x5cb52452904cf3c62905883109),(389,p 0x5cb52479e58a5205),(111,p 0xa52878c6305),(223,p 0xc6305),(3000,p 0x3)] [])
theorem t3450_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,5,4,0,2] [] [] t3450 = true := by
  decide +kernel
def t3449 : CertTree := (.dual 10002 [(213,p 0x5cb524b9683933c729058a310b),(425,p 0x5cb524b9683913c729058a310b),(213,p 0x5cb524b9683913c729058a3109),(426,p 0x5cb52499283913c72904883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3449_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,5,0,4,0,2] [] [] t3449 = true := by
  decide +kernel
def t3448 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3448_ok : checkTreeNode 12 85 6 [0,1,0,3,0,5,0,0,4,0,2] [] [] t3448 = true := by
  decide +kernel
def t3447 : CertTree := (.dual 10003 [(81,p 0x5cb524bae990628731068c310d),(651,p 0x5cb524bae990628731068a310b),(81,p 0x5cb524ba688e628731068a310b),(163,p 0x5cb524ba688e62863105883109),(81,p 0x5cb524a9e78e62863105883109),(163,p 0x2e5a923cd18c50c6205),(4552,p 0x3)] [])
theorem t3447_ok : checkTreeNode 12 85 6 [0,1,0,3,5,0,0,0,4,0,2] [] [] t3447 = true := by
  decide +kernel
def t3446 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394818a30a510b),(1,p 0x2e5a925d344f18a40a5189),(2,p 0x172d492e8a278c5209),(3,p 0x172d492289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t3446_ok : checkTreeNode 12 85 6 [0,1,5,3,0,0,0,0,4,0,2] [] [] t3446 = true := by
  decide +kernel
def t3445 : CertTree := (.advance 0 2 t9115)
theorem t3445_ok : checkTreeNode 12 85 6 [5,1,0,3,0,0,0,0,4,0,2] [] [] t3445 = true := by
  dsimp only [t3445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9115_ok]
  decide +kernel
def t3444 : CertTree := (.dual 48 [(2,p 0xb96a4975d344729068a310b),(1,p 0xb96a4974d13c62905883109),(2,p 0xb96a4974513c62904883109),(3,p 0xb96a49144f3452903863107),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t3444_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,0,0,4,0,2] [5] [] t3444 = true := by
  decide +kernel
def t3443 : CertTree := (.dual 16 [(1,p 0x2eb9683933c729058a3109),(1,p 0x2ea9283913c729058a3109),(1,p 0xc6305)] [])
theorem t3443_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,4,0,0,5,2] [] [] t3443 = true := by
  decide +kernel
def t3442 : CertTree := (.dual 10002 [(213,p 0x5cb524b9683933c729058a310b),(425,p 0x5cb524b9683913c729058a310b),(213,p 0x5cb524b9683913c729058a3109),(426,p 0x5cb52499283913c72904883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3442_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,4,0,5,0,2] [] [] t3442 = true := by
  decide +kernel
def t3441 : CertTree := (.dual 9999 [(109,p 0x5d72d2816939544729068a310b),(656,p 0x5d72d2816939344729068a310b),(109,p 0x5d72d281693934462905883109),(55,p 0x5d72d281293913c62905883109),(109,p 0x175cb4a04a4e4472944883109),(164,p 0x5a944452943863107),(4590,p 0x3)] [])
theorem t3441_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,4,5,0,0,2] [] [] t3441 = true := by
  decide +kernel
def t3440 : CertTree := (.dual 10001 [(247,p 0x5d75cb41c5a0c44829078e310f),(185,p 0x5d75cb41c4a0c44729068a310b),(741,p 0x5d75c841c420c3c62904883109),(62,p 0x5d321080a5285),(679,p 0xb929485),(61,p 0x16a505)] [])
theorem t3440_ok : checkTreeNode 12 85 6 [0,1,0,3,0,5,4,0,0,0,2] [] [] t3440 = true := by
  decide +kernel
def t3439 : CertTree := (.dual 10002 [(213,p 0x5d75cb41c98e628731058a310b),(425,p 0x5d75cb41c88e628731058a310b),(213,p 0x5d75cb41c88e628731058a3109),(426,p 0x5d74c941c88e62873104883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3439_ok : checkTreeNode 12 85 6 [0,1,0,3,5,0,4,0,0,0,2] [] [] t3439 = true := by
  decide +kernel
def t3438 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a30a510b),(1,p 0x2ebae4a0e44f18a40a5189),(2,p 0x175d721072278c5209),(3,p 0x175d121071e68a5207),(1,p 0x16a50842068a5285),(15,p 0x3)] [])
theorem t3438_ok : checkTreeNode 12 85 6 [0,1,5,3,0,0,4,0,0,0,2] [] [] t3438 = true := by
  decide +kernel
def t3437 : CertTree := (.advance 0 2 t9114)
theorem t3437_ok : checkTreeNode 12 85 6 [5,1,0,3,0,0,4,0,0,0,2] [] [] t3437 = true := by
  dsimp only [t3437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9114_ok]
  decide +kernel
def t3436 : CertTree := (.dual 48 [(2,p 0xbaeb96839344729068a310b),(1,p 0xbaeb9283913c62905883109),(2,p 0xbaeb9083913c62904883109),(3,p 0xbae890838f3452903863107),(1,p 0x16a50842068a5285),(15,p 0x3)] [])
theorem t3436_ok : checkTreeNode 12 85 6 [0,1,0,3,0,0,4,0,0,0,2] [5] [] t3436 = true := by
  decide +kernel
def t3435 : CertTree := (.dual 20 [(1,p 0x2eba641cc3c729058a3109),(1,p 0x2eba641cc3c72904883109),(1,p 0x2eba241cc3c72904883109),(4,p 0x5)] [])
theorem t3435_ok : checkTreeNode 12 85 6 [0,1,0,3,0,4,0,0,0,5,2] [] [] t3435 = true := by
  decide +kernel
def t3434 : CertTree := (.dual 9999 [(345,p 0x5cb524ba649cc3c729068c310b),(1034,p 0x5cb524ba641cc3c72904883109),(1724,p 0x14a505)] [])
theorem t3434_ok : checkTreeNode 12 85 6 [0,1,0,3,0,4,0,0,5,0,2] [] [] t3434 = true := by
  decide +kernel
def t3433 : CertTree := (.dual 9999 [(333,p 0x5d72d282e49cc44729068a310b),(667,p 0x5d72d282641cc3c62905883109),(333,p 0x5d72d282241cc3c62904883109),(667,p 0x5a941ce70a5285),(3000,p 0x3)] [])
theorem t3433_ok : checkTreeNode 12 85 6 [0,1,0,3,0,4,0,5,0,0,2] [] [] t3433 = true := by
  decide +kernel
def t3432 : CertTree := (.dual 10001 [(247,p 0x5d75cb41c5a0c44829078e310f),(185,p 0x5d75cb41c4a0c44729068a310b),(741,p 0x5d75c841c420c3c62904883109),(62,p 0x5d321080a5285),(679,p 0xb929485),(61,p 0x16a505)] [])
theorem t3432_ok : checkTreeNode 12 85 6 [0,1,0,3,0,4,5,0,0,0,2] [] [] t3432 = true := by
  decide +kernel
def t3431 : CertTree := (.dual 10000 [(306,p 0x5d75d72ce610728839078c310d),(102,p 0x5d75d320e60e728739068a3109),(816,p 0x2ebae89073073944883109),(103,p 0x5d744f1ce6083185),(408,p 0x1725290e7385),(153,p 0x14a505),(51,p 0x14a503),(3112,p 0x3)] [])
theorem t3431_ok : checkTreeNode 12 85 6 [0,1,0,3,5,4,0,0,0,0,2] [] [] t3431 = true := by
  decide +kernel
def t3430 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394818a30a510b),(1,p 0x2ebae990730f18a40a5189),(2,p 0x175d744839878c5209),(3,p 0x175d144739868a5207),(1,p 0x16a5111ce70a5285),(15,p 0x3)] [])
theorem t3430_ok : checkTreeNode 12 85 6 [0,1,5,3,0,4,0,0,0,0,2] [] [] t3430 = true := by
  decide +kernel
def t3429 : CertTree := (.advance 0 2 t9113)
theorem t3429_ok : checkTreeNode 12 85 6 [5,1,0,3,0,4,0,0,0,0,2] [] [] t3429 = true := by
  dsimp only [t3429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9113_ok]
  decide +kernel
def t3428 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44729068a310b),(1,p 0xbaeba641cc3c62905883109),(2,p 0xbaeba241cc3c62904883109),(3,p 0xbae8a239cc3452903863107),(1,p 0x16a5111ce70a5285),(15,p 0x3)] [])
theorem t3428_ok : checkTreeNode 12 85 6 [0,1,0,3,0,4,0,0,0,0,2] [5] [] t3428 = true := by
  decide +kernel
def t1056 : CertTree := (.dual 10003 [(179,p 0xbaebae49cc24e51e68c310d),(357,p 0xbaebaa49cc24e51e68c310d),(893,p 0xbae9a239cc1ce51a3863107),(178,p 0x5d74cf1ce6163863107),(179,p 0x174c84203863105),(714,p 0x2d4a108405)] [])
theorem t1056_ok : checkTreeNode 12 85 5 [0,1,0,0,3,4,0,0,0,0,2] [] [] t1056 = true := by
  decide +kernel
def t1055 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1055_ok : checkTreeNode 12 85 5 [0,1,0,4,3,0,0,0,0,0,2] [] [] t1055 = true := by
  decide +kernel
def t1054 : CertTree := (.dual 9999 [(686,p 0xbaebae990628f18830a410b),(98,p 0xbae9a278e628b14830a410b),(98,p 0xbae9a268c628b1083084107),(1275,p 0x174d13cd18c5084207),(588,p 0xba688e7387),(196,p 0x3)] [])
theorem t1054_ok : checkTreeNode 12 85 5 [0,1,4,0,3,0,0,0,0,0,2] [] [] t1054 = true := by
  decide +kernel
def t1052 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e68a310b),(1,p 0x175d74d11cc51a5883109),(2,p 0x175d74511cc51a4883109),(3,p 0x175d144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t1052_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,0,0,2] [4] [] t1052 = true := by
  decide +kernel
def t1051 : CertTree := (.branch false t3452 [(0,t3453),(2,t3454),(4,t3455),(5,t3456),(6,t3457),(7,t3458),(8,t3459)])
theorem t1051_ok : checkTreeNode 12 85 5 [0,1,0,3,0,0,0,0,0,4,2] [] [] t1051 = true := by
  dsimp only [t1051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3452_ok,t3453_ok,t3454_ok,t3455_ok,t3456_ok,t3457_ok,t3458_ok,t3459_ok]
  decide +kernel
def t1050 : CertTree := (.branch false t3444 [(0,t3445),(2,t3446),(4,t3447),(5,t3448),(6,t3449),(7,t3450),(9,t3451)])
theorem t1050_ok : checkTreeNode 12 85 5 [0,1,0,3,0,0,0,0,4,0,2] [] [] t1050 = true := by
  dsimp only [t1050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3444_ok,t3445_ok,t3446_ok,t3447_ok,t3448_ok,t3449_ok,t3450_ok,t3451_ok]
  decide +kernel
def t1049 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t1049_ok : checkTreeNode 12 85 5 [0,1,0,3,0,0,0,4,0,0,2] [] [] t1049 = true := by
  decide +kernel
def t1048 : CertTree := (.branch false t3436 [(0,t3437),(2,t3438),(4,t3439),(5,t3440),(7,t3441),(8,t3442),(9,t3443)])
theorem t1048_ok : checkTreeNode 12 85 5 [0,1,0,3,0,0,4,0,0,0,2] [] [] t1048 = true := by
  dsimp only [t1048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3436_ok,t3437_ok,t3438_ok,t3439_ok,t3440_ok,t3441_ok,t3442_ok,t3443_ok]
  decide +kernel
def t1047 : CertTree := (.branch false t3428 [(0,t3429),(2,t3430),(4,t3431),(6,t3432),(7,t3433),(8,t3434),(9,t3435)])
theorem t1047_ok : checkTreeNode 12 85 5 [0,1,0,3,0,4,0,0,0,0,2] [] [] t1047 = true := by
  dsimp only [t1047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3428_ok,t3429_ok,t3430_ok,t3431_ok,t3432_ok,t3433_ok,t3434_ok,t3435_ok]
  decide +kernel
end Pure12L85
