import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208123 : CertTree := (.conflictDup 4 7 7 11)
theorem t208123_ok : checkTreeNode 12 85 15 [2,6,0,5,14,1,11,10,9,4,3] [] [] t208123 = true := by
  decide +kernel
def t208122 : CertTree := (.conflictDup 2 4 7 9)
theorem t208122_ok : checkTreeNode 12 85 15 [2,6,14,5,0,1,11,10,9,4,3] [] [] t208122 = true := by
  decide +kernel
def t208121 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208121_ok : checkTreeNode 12 85 15 [2,6,0,5,0,1,11,10,9,4,3] [14] [] t208121 = true := by
  decide +kernel
def t208120 : CertTree := (.conflictDup 4 7 7 10)
theorem t208120_ok : checkTreeNode 12 85 15 [2,6,0,5,14,1,10,12,9,4,3] [] [] t208120 = true := by
  decide +kernel
def t208119 : CertTree := (.conflictDup 1 4 7 10)
theorem t208119_ok : checkTreeNode 12 85 15 [2,6,14,5,0,1,10,12,9,4,3] [] [] t208119 = true := by
  decide +kernel
def t208118 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208118_ok : checkTreeNode 12 85 15 [2,6,0,5,0,1,10,12,9,4,3] [14] [] t208118 = true := by
  decide +kernel
def t208117 : CertTree := (.conflictDup 1 4 7 9)
theorem t208117_ok : checkTreeNode 12 85 15 [2,6,12,5,0,1,10,14,9,4,3] [] [] t208117 = true := by
  decide +kernel
def t208116 : CertTree := (.conflictDup 0 4 4 7)
theorem t208116_ok : checkTreeNode 12 85 15 [2,6,12,5,14,1,10,0,9,4,3] [] [] t208116 = true := by
  decide +kernel
def t208115 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208115_ok : checkTreeNode 12 85 15 [2,6,12,5,0,1,10,0,9,4,3] [14] [] t208115 = true := by
  decide +kernel
def t201587 : CertTree := (.conflictDup 6 8 8 11)
theorem t201587_ok : checkTreeNode 12 85 14 [2,8,12,9,0,1,5,13,11,4,3] [] [] t201587 = true := by
  decide +kernel
def t201586 : CertTree := (.conflictDup 0 3 3 5)
theorem t201586_ok : checkTreeNode 12 85 14 [2,8,12,9,13,1,5,0,11,4,3] [] [] t201586 = true := by
  decide +kernel
def t201585 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t201585_ok : checkTreeNode 12 85 14 [2,8,12,9,0,1,5,0,11,4,3] [13] [] t201585 = true := by
  decide +kernel
def t201584 : CertTree := (.conflictDup 3 5 8 10)
theorem t201584_ok : checkTreeNode 12 85 14 [2,8,11,12,5,1,0,9,13,4,3] [] [] t201584 = true := by
  decide +kernel
def t201583 : CertTree := (.conflictDup 2 4 5 8)
theorem t201583_ok : checkTreeNode 12 85 14 [2,8,11,12,5,1,13,9,0,4,3] [] [] t201583 = true := by
  decide +kernel
def t201582 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201582_ok : checkTreeNode 12 85 14 [2,8,11,12,5,1,0,9,0,4,3] [13] [] t201582 = true := by
  decide +kernel
def t201581 : CertTree := (.branch false t208121 [(2,t208122),(4,t208123)])
theorem t201581_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,11,10,9,4,3] [] [] t201581 = true := by
  dsimp only [t201581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208121_ok,t208122_ok,t208123_ok]
  decide +kernel
def t201580 : CertTree := (.branch false t208118 [(2,t208119),(4,t208120)])
theorem t201580_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,10,12,9,4,3] [] [] t201580 = true := by
  dsimp only [t201580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208118_ok,t208119_ok,t208120_ok]
  decide +kernel
def t201579 : CertTree := (.branch false t208115 [(4,t208116),(7,t208117)])
theorem t201579_ok : checkTreeNode 12 85 14 [2,6,12,5,0,1,10,0,9,4,3] [] [] t201579 = true := by
  dsimp only [t201579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208115_ok,t208116_ok,t208117_ok]
  decide +kernel
def t201578 : CertTree := (.conflictDup 3 5 8 11)
theorem t201578_ok : checkTreeNode 12 85 14 [2,6,0,5,13,1,9,12,11,4,3] [] [] t201578 = true := by
  decide +kernel
def t201577 : CertTree := (.conflictDup 2 4 8 11)
theorem t201577_ok : checkTreeNode 12 85 14 [2,6,13,5,0,1,9,12,11,4,3] [] [] t201577 = true := by
  decide +kernel
def t201576 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201576_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,9,12,11,4,3] [13] [] t201576 = true := by
  decide +kernel
def t201575 : CertTree := (.conflictDup 3 6 8 11)
theorem t201575_ok : checkTreeNode 12 85 14 [2,6,0,5,13,1,9,11,12,4,3] [] [] t201575 = true := by
  decide +kernel
def t201574 : CertTree := (.conflictDup 1 3 8 11)
theorem t201574_ok : checkTreeNode 12 85 14 [2,6,13,5,0,1,9,11,12,4,3] [] [] t201574 = true := by
  decide +kernel
def t201573 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201573_ok : checkTreeNode 12 85 14 [2,6,0,5,0,1,9,11,12,4,3] [13] [] t201573 = true := by
  decide +kernel
def t201572 : CertTree := (.conflictDup 3 6 8 10)
theorem t201572_ok : checkTreeNode 12 85 14 [2,6,0,5,11,1,9,0,13,4,3] [] [] t201572 = true := by
  decide +kernel
def t201571 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t201571_ok : checkTreeNode 12 85 14 [2,6,0,5,11,1,9,13,0,4,3] [] [] t201571 = true := by
  decide +kernel
def t201570 : CertTree := (.conflictDup 0 3 4 7)
theorem t201570_ok : checkTreeNode 12 85 14 [2,6,13,5,11,1,9,0,0,4,3] [] [] t201570 = true := by
  decide +kernel
def t201569 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201569_ok : checkTreeNode 12 85 14 [2,6,0,5,11,1,9,0,0,4,3] [13] [] t201569 = true := by
  decide +kernel
def t186461 : CertTree := (.conflictDup 5 8 8 11)
theorem t186461_ok : checkTreeNode 12 85 13 [2,8,0,9,0,1,5,12,11,4,3] [] [] t186461 = true := by
  decide +kernel
def t186460 : CertTree := (.conflictDup 4 7 8 11)
theorem t186460_ok : checkTreeNode 12 85 13 [2,8,0,9,12,1,5,0,11,4,3] [] [] t186460 = true := by
  decide +kernel
def t186459 : CertTree := (.branch false t201585 [(4,t201586),(7,t201587)])
theorem t186459_ok : checkTreeNode 12 85 13 [2,8,12,9,0,1,5,0,11,4,3] [] [] t186459 = true := by
  dsimp only [t186459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201585_ok,t201586_ok,t201587_ok]
  decide +kernel
def t186458 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186458_ok : checkTreeNode 12 85 13 [2,8,0,9,0,1,5,0,11,4,3] [12] [] t186458 = true := by
  decide +kernel
def t186457 : CertTree := (.conflictDup 1 3 8 11)
theorem t186457_ok : checkTreeNode 12 85 13 [2,8,11,9,0,1,5,0,12,4,3] [] [] t186457 = true := by
  decide +kernel
def t186456 : CertTree := (.dual 25 [(1,p 0x2e5a502d2716931320a40e51862883142),(1,p 0xb96940b49c5a4c4472903146)] [])
theorem t186456_ok : checkTreeNode 12 85 13 [2,8,11,9,0,1,5,12,0,4,3] [] [] t186456 = true := by
  decide +kernel
def t186455 : CertTree := (.conflictDup 0 3 3 5)
theorem t186455_ok : checkTreeNode 12 85 13 [2,8,11,9,12,1,5,0,0,4,3] [] [] t186455 = true := by
  decide +kernel
def t186454 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t186454_ok : checkTreeNode 12 85 13 [2,8,11,9,0,1,5,0,0,4,3] [12] [] t186454 = true := by
  decide +kernel
def t186453 : CertTree := (.conflictDup 0 3 8 11)
theorem t186453_ok : checkTreeNode 12 85 13 [2,9,8,0,5,1,0,10,12,4,3] [] [] t186453 = true := by
  decide +kernel
def t186452 : CertTree := (.dual 4 [(1,p 0x1725281a2106)] [])
theorem t186452_ok : checkTreeNode 12 85 13 [2,9,8,0,5,1,12,10,0,4,3] [] [] t186452 = true := by
  decide +kernel
def t186451 : CertTree := (.conflictDup 1 3 3 5)
theorem t186451_ok : checkTreeNode 12 85 13 [2,9,8,12,5,1,0,10,0,4,3] [] [] t186451 = true := by
  decide +kernel
def t186450 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186450_ok : checkTreeNode 12 85 13 [2,9,8,0,5,1,0,10,0,4,3] [12] [] t186450 = true := by
  decide +kernel
def t186449 : CertTree := (.conflictDup 1 3 8 11)
theorem t186449_ok : checkTreeNode 12 85 13 [2,8,11,0,5,1,0,9,12,4,3] [] [] t186449 = true := by
  decide +kernel
def t186448 : CertTree := (.conflictDup 0 3 6 8)
theorem t186448_ok : checkTreeNode 12 85 13 [2,8,11,0,5,1,12,9,0,4,3] [] [] t186448 = true := by
  decide +kernel
def t186447 : CertTree := (.branch false t201582 [(6,t201583),(8,t201584)])
theorem t186447_ok : checkTreeNode 12 85 13 [2,8,11,12,5,1,0,9,0,4,3] [] [] t186447 = true := by
  dsimp only [t186447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201582_ok,t201583_ok,t201584_ok]
  decide +kernel
def t186446 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186446_ok : checkTreeNode 12 85 13 [2,8,11,0,5,1,0,9,0,4,3] [12] [] t186446 = true := by
  decide +kernel
def t186445 : CertTree := (.conflictDup 0 3 8 11)
theorem t186445_ok : checkTreeNode 12 85 13 [2,8,9,0,5,1,0,11,12,4,3] [] [] t186445 = true := by
  decide +kernel
def t186444 : CertTree := (.dual 4 [(1,p 0x1725281a2106)] [])
theorem t186444_ok : checkTreeNode 12 85 13 [2,8,9,0,5,1,12,11,0,4,3] [] [] t186444 = true := by
  decide +kernel
def t186443 : CertTree := (.conflictDup 1 3 3 5)
theorem t186443_ok : checkTreeNode 12 85 13 [2,8,9,12,5,1,0,11,0,4,3] [] [] t186443 = true := by
  decide +kernel
def t186442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186442_ok : checkTreeNode 12 85 13 [2,8,9,0,5,1,0,11,0,4,3] [12] [] t186442 = true := by
  decide +kernel
def t186441 : CertTree := (.advance 8 10 t201581)
theorem t186441_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,11,10,9,4,3] [] [] t186441 = true := by
  dsimp only [t186441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201581_ok]
  decide +kernel
def t186440 : CertTree := (.advance 8 10 t201580)
theorem t186440_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,12,9,4,3] [] [] t186440 = true := by
  dsimp only [t186440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201580_ok]
  decide +kernel
def t186439 : CertTree := (.conflictDup 4 6 8 10)
theorem t186439_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,10,0,9,4,3] [] [] t186439 = true := by
  decide +kernel
def t186438 : CertTree := (.advance 8 10 t201579)
theorem t186438_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,10,0,9,4,3] [] [] t186438 = true := by
  dsimp only [t186438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201579_ok]
  decide +kernel
def t186437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186437_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,0,9,4,3] [12] [] t186437 = true := by
  decide +kernel
def t186436 : CertTree := (.conflictDup 6 8 8 11)
theorem t186436_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,9,12,4,3] [] [] t186436 = true := by
  decide +kernel
def t186435 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186435_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,10,9,0,4,3] [] [] t186435 = true := by
  decide +kernel
def t186434 : CertTree := (.conflictDup 0 3 5 8)
theorem t186434_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,10,9,0,4,3] [] [] t186434 = true := by
  decide +kernel
def t186433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186433_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,10,9,0,4,3] [12] [] t186433 = true := by
  decide +kernel
def t186432 : CertTree := (.conflictDup 3 6 8 10)
theorem t186432_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,0,9,12,4,3] [] [] t186432 = true := by
  decide +kernel
def t186431 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186431_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,12,9,0,4,3] [] [] t186431 = true := by
  decide +kernel
def t186430 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186430_ok : checkTreeNode 12 85 13 [2,6,12,5,10,1,0,9,0,4,3] [] [] t186430 = true := by
  decide +kernel
def t186429 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186429_ok : checkTreeNode 12 85 13 [2,6,0,5,10,1,0,9,0,4,3] [12] [] t186429 = true := by
  decide +kernel
def t186428 : CertTree := (.branch false t201576 [(2,t201577),(4,t201578)])
theorem t186428_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,12,11,4,3] [] [] t186428 = true := by
  dsimp only [t186428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201576_ok,t201577_ok,t201578_ok]
  decide +kernel
def t186427 : CertTree := (.conflictDup 3 6 8 11)
theorem t186427_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,9,0,11,4,3] [] [] t186427 = true := by
  decide +kernel
def t186426 : CertTree := (.conflictDup 1 3 8 11)
theorem t186426_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,9,0,11,4,3] [] [] t186426 = true := by
  decide +kernel
def t186425 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186425_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,0,11,4,3] [12] [] t186425 = true := by
  decide +kernel
def t186424 : CertTree := (.branch false t201573 [(2,t201574),(4,t201575)])
theorem t186424_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,11,12,4,3] [] [] t186424 = true := by
  dsimp only [t186424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201573_ok,t201574_ok,t201575_ok]
  decide +kernel
def t186423 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t186423_ok : checkTreeNode 12 85 13 [2,6,0,5,12,1,9,11,0,4,3] [] [] t186423 = true := by
  decide +kernel
def t186422 : CertTree := (.conflictDup 0 3 6 8)
theorem t186422_ok : checkTreeNode 12 85 13 [2,6,12,5,0,1,9,11,0,4,3] [] [] t186422 = true := by
  decide +kernel
def t186421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186421_ok : checkTreeNode 12 85 13 [2,6,0,5,0,1,9,11,0,4,3] [12] [] t186421 = true := by
  decide +kernel
def t186420 : CertTree := (.branch false t201569 [(2,t201570),(7,t201571),(8,t201572)])
theorem t186420_ok : checkTreeNode 12 85 13 [2,6,0,5,11,1,9,0,0,4,3] [] [] t186420 = true := by
  dsimp only [t186420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201569_ok,t201570_ok,t201571_ok,t201572_ok]
  decide +kernel
def t186419 : CertTree := (.conflictDup 0 3 8 11)
theorem t186419_ok : checkTreeNode 12 85 13 [2,6,11,5,0,1,9,0,12,4,3] [] [] t186419 = true := by
  decide +kernel
def t186418 : CertTree := (.conflictDup 1 4 5 8)
theorem t186418_ok : checkTreeNode 12 85 13 [2,6,11,5,0,1,9,12,0,4,3] [] [] t186418 = true := by
  decide +kernel
def t186417 : CertTree := (.conflictDup 1 4 4 7)
theorem t186417_ok : checkTreeNode 12 85 13 [2,6,11,5,12,1,9,0,0,4,3] [] [] t186417 = true := by
  decide +kernel
def t186416 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t186416_ok : checkTreeNode 12 85 13 [2,6,11,5,0,1,9,0,0,4,3] [12] [] t186416 = true := by
  decide +kernel
def t157598 : CertTree := (.conflictDup 1 3 8 11)
theorem t157598_ok : checkTreeNode 12 85 12 [2,10,8,9,0,1,5,0,11,4,3] [] [] t157598 = true := by
  decide +kernel
def t157597 : CertTree := (.conflictDup 2 4 5 8)
theorem t157597_ok : checkTreeNode 12 85 12 [2,10,8,9,0,1,5,11,0,4,3] [] [] t157597 = true := by
  decide +kernel
def t157596 : CertTree := (.conflictDup 2 4 4 7)
theorem t157596_ok : checkTreeNode 12 85 12 [2,10,8,9,11,1,5,0,0,4,3] [] [] t157596 = true := by
  decide +kernel
def t157595 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t157595_ok : checkTreeNode 12 85 12 [2,10,8,9,0,1,5,0,0,4,3] [11] [] t157595 = true := by
  decide +kernel
def t157594 : CertTree := (.branch false t186458 [(2,t186459),(4,t186460),(7,t186461)])
theorem t157594_ok : checkTreeNode 12 85 12 [2,8,0,9,0,1,5,0,11,4,3] [] [] t157594 = true := by
  dsimp only [t157594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186458_ok,t186459_ok,t186460_ok,t186461_ok]
  decide +kernel
def t157593 : CertTree := (.dual 25 [(1,p 0x5cb4a05a4e2d262641483c618830c2),(1,p 0x5cb4a05a4e2d2622394834418820c2)] [])
theorem t157593_ok : checkTreeNode 12 85 12 [2,8,0,9,0,1,5,11,0,4,3] [] [] t157593 = true := by
  decide +kernel
def t157592 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t157592_ok : checkTreeNode 12 85 12 [2,8,0,9,11,1,5,0,0,4,3] [] [] t157592 = true := by
  decide +kernel
def t157591 : CertTree := (.branch false t186454 [(4,t186455),(7,t186456),(8,t186457)])
theorem t157591_ok : checkTreeNode 12 85 12 [2,8,11,9,0,1,5,0,0,4,3] [] [] t157591 = true := by
  dsimp only [t157591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186454_ok,t186455_ok,t186456_ok,t186457_ok]
  decide +kernel
def t157590 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157590_ok : checkTreeNode 12 85 12 [2,8,0,9,0,1,5,0,0,4,3] [11] [] t157590 = true := by
  decide +kernel
def t157589 : CertTree := (.branch false t186450 [(3,t186451),(6,t186452),(8,t186453)])
theorem t157589_ok : checkTreeNode 12 85 12 [2,9,8,0,5,1,0,10,0,4,3] [] [] t157589 = true := by
  dsimp only [t157589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186450_ok,t186451_ok,t186452_ok,t186453_ok]
  decide +kernel
def t157588 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t157588_ok : checkTreeNode 12 85 12 [2,8,0,0,5,1,0,9,11,4,3] [] [] t157588 = true := by
  decide +kernel
def t157587 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157587_ok : checkTreeNode 12 85 12 [2,8,0,0,5,1,11,9,0,4,3] [] [] t157587 = true := by
  decide +kernel
def t157586 : CertTree := (.dual 10004 [(488,p 0x5cb4a0b96730a39441c83c618830c2),(244,p 0x5cb4a0890730839439c834418820c2),(1707,p 0x94a418c6)] [])
theorem t157586_ok : checkTreeNode 12 85 12 [2,8,0,11,5,1,0,9,0,4,3] [] [] t157586 = true := by
  decide +kernel
def t157585 : CertTree := (.branch false t186446 [(3,t186447),(6,t186448),(8,t186449)])
theorem t157585_ok : checkTreeNode 12 85 12 [2,8,11,0,5,1,0,9,0,4,3] [] [] t157585 = true := by
  dsimp only [t157585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186446_ok,t186447_ok,t186448_ok,t186449_ok]
  decide +kernel
def t157584 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157584_ok : checkTreeNode 12 85 12 [2,8,0,0,5,1,0,9,0,4,3] [11] [] t157584 = true := by
  decide +kernel
def t157583 : CertTree := (.dual 3 [(1,p 0x2678e73073943108)] [])
theorem t157583_ok : checkTreeNode 12 85 12 [2,8,9,0,5,1,0,0,11,4,3] [] [] t157583 = true := by
  decide +kernel
def t157582 : CertTree := (.branch false t186442 [(3,t186443),(6,t186444),(8,t186445)])
theorem t157582_ok : checkTreeNode 12 85 12 [2,8,9,0,5,1,0,11,0,4,3] [] [] t157582 = true := by
  dsimp only [t157582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186442_ok,t186443_ok,t186444_ok,t186445_ok]
  decide +kernel
def t157581 : CertTree := (.conflictDup 1 3 4 7)
theorem t157581_ok : checkTreeNode 12 85 12 [2,8,9,0,5,1,11,0,0,4,3] [] [] t157581 = true := by
  decide +kernel
def t157580 : CertTree := (.conflictDup 1 3 3 6)
theorem t157580_ok : checkTreeNode 12 85 12 [2,8,9,11,5,1,0,0,0,4,3] [] [] t157580 = true := by
  decide +kernel
def t157579 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t157579_ok : checkTreeNode 12 85 12 [2,8,9,0,5,1,0,0,0,4,3] [11] [] t157579 = true := by
  decide +kernel
def t157578 : CertTree := (.advance 5 7 t186441)
theorem t157578_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,11,10,9,4,3] [] [] t157578 = true := by
  dsimp only [t157578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186441_ok]
  decide +kernel
def t157577 : CertTree := (.conflictDup 3 5 8 11)
theorem t157577_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,0,10,9,4,3] [] [] t157577 = true := by
  decide +kernel
def t157576 : CertTree := (.conflictDup 2 4 8 11)
theorem t157576_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,0,10,9,4,3] [] [] t157576 = true := by
  decide +kernel
def t157575 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157575_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,0,10,9,4,3] [11] [] t157575 = true := by
  decide +kernel
def t157574 : CertTree := (.branch false t186437 [(2,t186438),(4,t186439),(7,t186440)])
theorem t157574_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,10,0,9,4,3] [] [] t157574 = true := by
  dsimp only [t157574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186437_ok,t186438_ok,t186439_ok,t186440_ok]
  decide +kernel
def t157573 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t157573_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,11,9,10,4,3] [] [] t157573 = true := by
  decide +kernel
def t157572 : CertTree := (.conflictDup 3 6 8 11)
theorem t157572_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,0,9,10,4,3] [] [] t157572 = true := by
  decide +kernel
def t157571 : CertTree := (.conflictDup 1 3 8 11)
theorem t157571_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,0,9,10,4,3] [] [] t157571 = true := by
  decide +kernel
def t157570 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t157570_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,0,9,10,4,3] [11] [] t157570 = true := by
  decide +kernel
def t157569 : CertTree := (.branch false t186433 [(2,t186434),(4,t186435),(8,t186436)])
theorem t157569_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,10,9,0,4,3] [] [] t157569 = true := by
  dsimp only [t157569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186433_ok,t186434_ok,t186435_ok,t186436_ok]
  decide +kernel
def t157568 : CertTree := (.branch false t186429 [(2,t186430),(6,t186431),(8,t186432)])
theorem t157568_ok : checkTreeNode 12 85 12 [2,6,0,5,10,1,0,9,0,4,3] [] [] t157568 = true := by
  dsimp only [t157568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186429_ok,t186430_ok,t186431_ok,t186432_ok]
  decide +kernel
def t157567 : CertTree := (.branch false t186425 [(2,t186426),(4,t186427),(7,t186428)])
theorem t157567_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,0,11,4,3] [] [] t157567 = true := by
  dsimp only [t157567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186425_ok,t186426_ok,t186427_ok,t186428_ok]
  decide +kernel
def t157566 : CertTree := (.branch false t186421 [(2,t186422),(4,t186423),(8,t186424)])
theorem t157566_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,11,0,4,3] [] [] t157566 = true := by
  dsimp only [t157566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186421_ok,t186422_ok,t186423_ok,t186424_ok]
  decide +kernel
def t157565 : CertTree := (.advance 4 6 t186420)
theorem t157565_ok : checkTreeNode 12 85 12 [2,6,0,5,11,1,9,0,0,4,3] [] [] t157565 = true := by
  dsimp only [t157565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186420_ok]
  decide +kernel
def t157564 : CertTree := (.branch false t186416 [(4,t186417),(7,t186418),(8,t186419)])
theorem t157564_ok : checkTreeNode 12 85 12 [2,6,11,5,0,1,9,0,0,4,3] [] [] t157564 = true := by
  dsimp only [t157564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186416_ok,t186417_ok,t186418_ok,t186419_ok]
  decide +kernel
def t157563 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157563_ok : checkTreeNode 12 85 12 [2,6,0,5,0,1,9,0,0,4,3] [11] [] t157563 = true := by
  decide +kernel
def t117665 : CertTree := (.conflictDup 2 4 8 11)
theorem t117665_ok : checkTreeNode 12 85 11 [2,0,8,9,0,1,5,0,10,4,3] [] [] t117665 = true := by
  decide +kernel
def t117664 : CertTree := (.dual 10002 [(270,p 0x5cb4a05a4e2d2626414820a31e3882),(541,p 0x5cb4a05a4e2d2622394818a3122082)] [])
theorem t117664_ok : checkTreeNode 12 85 11 [2,0,8,9,0,1,5,10,0,4,3] [] [] t117664 = true := by
  decide +kernel
def t117663 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t117663_ok : checkTreeNode 12 85 11 [2,0,8,9,10,1,5,0,0,4,3] [] [] t117663 = true := by
  decide +kernel
def t117662 : CertTree := (.branch false t157595 [(4,t157596),(7,t157597),(8,t157598)])
theorem t117662_ok : checkTreeNode 12 85 11 [2,10,8,9,0,1,5,0,0,4,3] [] [] t117662 = true := by
  dsimp only [t117662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157595_ok,t157596_ok,t157597_ok,t157598_ok]
  decide +kernel
def t117661 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t117661_ok : checkTreeNode 12 85 11 [2,0,8,9,0,1,5,0,0,4,3] [10] [] t117661 = true := by
  decide +kernel
def t117660 : CertTree := (.branch false t157590 [(2,t157591),(4,t157592),(7,t157593),(8,t157594)])
theorem t117660_ok : checkTreeNode 12 85 11 [2,8,0,9,0,1,5,0,0,4,3] [] [] t117660 = true := by
  dsimp only [t117660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157590_ok,t157591_ok,t157592_ok,t157593_ok,t157594_ok]
  decide +kernel
def t117659 : CertTree := (.conflictDup 1 3 8 11)
theorem t117659_ok : checkTreeNode 12 85 11 [2,9,8,0,5,1,0,0,10,4,3] [] [] t117659 = true := by
  decide +kernel
def t117658 : CertTree := (.advance 0 2 t157589)
theorem t117658_ok : checkTreeNode 12 85 11 [2,9,8,0,5,1,0,10,0,4,3] [] [] t117658 = true := by
  dsimp only [t117658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157589_ok]
  decide +kernel
def t117657 : CertTree := (.conflictDup 0 2 5 7)
theorem t117657_ok : checkTreeNode 12 85 11 [2,9,8,0,5,1,10,0,0,4,3] [] [] t117657 = true := by
  decide +kernel
def t117656 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t117656_ok : checkTreeNode 12 85 11 [2,9,8,10,5,1,0,0,0,4,3] [] [] t117656 = true := by
  decide +kernel
def t117655 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117655_ok : checkTreeNode 12 85 11 [2,9,8,0,5,1,0,0,0,4,3] [10] [] t117655 = true := by
  decide +kernel
def t117654 : CertTree := (.branch false t157584 [(2,t157585),(3,t157586),(6,t157587),(8,t157588)])
theorem t117654_ok : checkTreeNode 12 85 11 [2,8,0,0,5,1,0,9,0,4,3] [] [] t117654 = true := by
  dsimp only [t117654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157584_ok,t157585_ok,t157586_ok,t157587_ok,t157588_ok]
  decide +kernel
def t117653 : CertTree := (.branch false t157579 [(3,t157580),(6,t157581),(7,t157582),(8,t157583)])
theorem t117653_ok : checkTreeNode 12 85 11 [2,8,9,0,5,1,0,0,0,4,3] [] [] t117653 = true := by
  dsimp only [t117653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157579_ok,t157580_ok,t157581_ok,t157582_ok,t157583_ok]
  decide +kernel
def t117652 : CertTree := (.branch false t157575 [(2,t157576),(4,t157577),(6,t157578)])
theorem t117652_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,10,9,4,3] [] [] t117652 = true := by
  dsimp only [t117652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157575_ok,t157576_ok,t157577_ok,t157578_ok]
  decide +kernel
def t117651 : CertTree := (.advance 5 7 t157574)
theorem t117651_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,10,0,9,4,3] [] [] t117651 = true := by
  dsimp only [t117651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157574_ok]
  decide +kernel
def t117650 : CertTree := (.conflictDup 3 6 8 11)
theorem t117650_ok : checkTreeNode 12 85 11 [2,6,0,5,10,1,0,0,9,4,3] [] [] t117650 = true := by
  decide +kernel
def t117649 : CertTree := (.conflictDup 1 3 8 11)
theorem t117649_ok : checkTreeNode 12 85 11 [2,6,10,5,0,1,0,0,9,4,3] [] [] t117649 = true := by
  decide +kernel
def t117648 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117648_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,0,9,4,3] [10] [] t117648 = true := by
  decide +kernel
def t117647 : CertTree := (.branch false t157570 [(2,t157571),(4,t157572),(6,t157573)])
theorem t117647_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,9,10,4,3] [] [] t117647 = true := by
  dsimp only [t117647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157570_ok,t157571_ok,t157572_ok,t157573_ok]
  decide +kernel
def t117646 : CertTree := (.advance 5 7 t157569)
theorem t117646_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,10,9,0,4,3] [] [] t117646 = true := by
  dsimp only [t117646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157569_ok]
  decide +kernel
def t117645 : CertTree := (.advance 4 6 t157568)
theorem t117645_ok : checkTreeNode 12 85 11 [2,6,0,5,10,1,0,9,0,4,3] [] [] t117645 = true := by
  dsimp only [t117645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157568_ok]
  decide +kernel
def t117644 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117644_ok : checkTreeNode 12 85 11 [2,6,10,5,0,1,0,9,0,4,3] [] [] t117644 = true := by
  decide +kernel
def t117643 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117643_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,0,9,0,4,3] [10] [] t117643 = true := by
  decide +kernel
def t117642 : CertTree := (.branch false t157563 [(2,t157564),(4,t157565),(7,t157566),(8,t157567)])
theorem t117642_ok : checkTreeNode 12 85 11 [2,6,0,5,0,1,9,0,0,4,3] [] [] t117642 = true := by
  dsimp only [t117642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157563_ok,t157564_ok,t157565_ok,t157566_ok,t157567_ok]
  decide +kernel
def t78790 : CertTree := (.dual 10004 [(690,p 0x5cb41c5a0c44f1c83122082),(1034,p 0x42103c910830e1882),(1035,p 0x42101084)] [])
theorem t78790_ok : checkTreeNode 12 85 10 [2,0,8,0,0,1,5,0,9,4,3] [] [] t78790 = true := by
  decide +kernel
def t78789 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c44f1883122082),(2500,p 0xb10840a1082)] [])
theorem t78789_ok : checkTreeNode 12 85 10 [2,0,8,0,0,1,5,9,0,4,3] [] [] t78789 = true := by
  decide +kernel
def t78788 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682911c831e3082),(159,p 0x2e890838d14830e1882),(794,p 0xba2420e14840e1882)] [])
theorem t78788_ok : checkTreeNode 12 85 10 [2,0,8,0,9,1,5,0,0,4,3] [] [] t78788 = true := by
  decide +kernel
def t78787 : CertTree := (.branch false t117661 [(1,t117662),(4,t117663),(7,t117664),(8,t117665)])
theorem t78787_ok : checkTreeNode 12 85 10 [2,0,8,9,0,1,5,0,0,4,3] [] [] t78787 = true := by
  dsimp only [t78787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117661_ok,t117662_ok,t117663_ok,t117664_ok,t117665_ok]
  decide +kernel
def t78786 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t78786_ok : checkTreeNode 12 85 10 [2,9,8,0,0,1,5,0,0,4,3] [] [] t78786 = true := by
  decide +kernel
def t78785 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t78785_ok : checkTreeNode 12 85 10 [2,0,8,0,0,1,5,0,0,4,3] [9] [] t78785 = true := by
  decide +kernel
def t78784 : CertTree := (.dual 10005 [(541,p 0x5cb41c5a0c44f34418820c2),(270,p 0x44841c420c3c924318818c2),(2162,p 0x842069218c6),(2432,p 0x1218c6)] [])
theorem t78784_ok : checkTreeNode 12 85 10 [2,8,0,0,0,1,5,0,9,4,3] [] [] t78784 = true := by
  decide +kernel
def t78783 : CertTree := (.dual 9998 [(714,p 0xb96940b49c5a4c45134418820c2),(1429,p 0x25291a48e18c4),(1428,p 0x1218c6)] [])
theorem t78783_ok : checkTreeNode 12 85 10 [2,8,0,0,0,1,5,9,0,4,3] [] [] t78783 = true := by
  decide +kernel
def t78782 : CertTree := (.conflictDup 0 2 4 6)
theorem t78782_ok : checkTreeNode 12 85 10 [2,8,0,0,9,1,5,0,0,4,3] [] [] t78782 = true := by
  decide +kernel
def t78781 : CertTree := (.advance 0 2 t117660)
theorem t78781_ok : checkTreeNode 12 85 10 [2,8,0,9,0,1,5,0,0,4,3] [] [] t78781 = true := by
  dsimp only [t78781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117660_ok]
  decide +kernel
def t78780 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t78780_ok : checkTreeNode 12 85 10 [2,8,9,0,0,1,5,0,0,4,3] [] [] t78780 = true := by
  decide +kernel
def t78779 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t78779_ok : checkTreeNode 12 85 10 [2,8,0,0,0,1,5,0,0,4,3] [9] [] t78779 = true := by
  decide +kernel
def t78778 : CertTree := (.dual 10002 [(345,p 0x5d72ce61672911c831a3082),(345,p 0x5d120e60e728d18830e1882),(689,p 0x54f1ce60e728d10830e1882)] [])
theorem t78778_ok : checkTreeNode 12 85 10 [2,0,8,0,5,1,0,0,9,4,3] [] [] t78778 = true := by
  decide +kernel
def t78777 : CertTree := (.dual 33 [(1,p 0xb9694172ce61672911c831a3082),(3,p 0xb96941120e60e728d18830e1882)] [])
theorem t78777_ok : checkTreeNode 12 85 10 [2,0,8,0,5,1,0,9,0,4,3] [] [] t78777 = true := by
  decide +kernel
def t78776 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682911c831e3082),(159,p 0x2e890838d14830e1882),(794,p 0xba2420e14840e1882)] [])
theorem t78776_ok : checkTreeNode 12 85 10 [2,0,8,0,5,1,9,0,0,4,3] [] [] t78776 = true := by
  decide +kernel
def t78775 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t78775_ok : checkTreeNode 12 85 10 [2,0,8,9,5,1,0,0,0,4,3] [] [] t78775 = true := by
  decide +kernel
def t78774 : CertTree := (.branch false t117655 [(3,t117656),(6,t117657),(7,t117658),(8,t117659)])
theorem t78774_ok : checkTreeNode 12 85 10 [2,9,8,0,5,1,0,0,0,4,3] [] [] t78774 = true := by
  dsimp only [t78774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117655_ok,t117656_ok,t117657_ok,t117658_ok,t117659_ok]
  decide +kernel
def t78773 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t78773_ok : checkTreeNode 12 85 10 [2,0,8,0,5,1,0,0,0,4,3] [9] [] t78773 = true := by
  decide +kernel
def t78772 : CertTree := (.dual 2 [(1,p 0x44f1ce61218c6),(1,p 0x21081218c6)] [])
theorem t78772_ok : checkTreeNode 12 85 10 [2,8,0,0,5,1,0,0,9,4,3] [] [] t78772 = true := by
  decide +kernel
def t78771 : CertTree := (.advance 0 2 t117654)
theorem t78771_ok : checkTreeNode 12 85 10 [2,8,0,0,5,1,0,9,0,4,3] [] [] t78771 = true := by
  dsimp only [t78771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117654_ok]
  decide +kernel
def t78770 : CertTree := (.conflictDup 0 2 5 7)
theorem t78770_ok : checkTreeNode 12 85 10 [2,8,0,0,5,1,9,0,0,4,3] [] [] t78770 = true := by
  decide +kernel
def t78769 : CertTree := (.dual 10 [(1,p 0xbae890730739439c834418820c2),(2,p 0x5513c739818c6),(2,p 0x4210)] [])
theorem t78769_ok : checkTreeNode 12 85 10 [2,8,0,9,5,1,0,0,0,4,3] [] [] t78769 = true := by
  decide +kernel
def t78768 : CertTree := (.advance 0 2 t117653)
theorem t78768_ok : checkTreeNode 12 85 10 [2,8,9,0,5,1,0,0,0,4,3] [] [] t78768 = true := by
  dsimp only [t78768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117653_ok]
  decide +kernel
def t78767 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78767_ok : checkTreeNode 12 85 10 [2,8,0,0,5,1,0,0,0,4,3] [9] [] t78767 = true := by
  decide +kernel
def t78766 : CertTree := (.dual 4 [(1,p 0x890730d18a41220c4)] [])
theorem t78766_ok : checkTreeNode 12 85 10 [2,8,0,5,0,1,0,6,9,4,3] [] [] t78766 = true := by
  decide +kernel
def t78765 : CertTree := (.conflictDup 0 2 5 7)
theorem t78765_ok : checkTreeNode 12 85 10 [2,8,0,5,0,1,9,6,0,4,3] [] [] t78765 = true := by
  decide +kernel
def t78764 : CertTree := (.conflictDup 0 2 4 6)
theorem t78764_ok : checkTreeNode 12 85 10 [2,8,0,5,9,1,0,6,0,4,3] [] [] t78764 = true := by
  decide +kernel
def t78763 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t78763_ok : checkTreeNode 12 85 10 [2,8,9,5,0,1,0,6,0,4,3] [] [] t78763 = true := by
  decide +kernel
def t78762 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78762_ok : checkTreeNode 12 85 10 [2,8,0,5,0,1,0,6,0,4,3] [9] [] t78762 = true := by
  decide +kernel
def t78761 : CertTree := (.branch false t117648 [(2,t117649),(4,t117650),(6,t117651),(7,t117652)])
theorem t78761_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,0,9,4,3] [] [] t78761 = true := by
  dsimp only [t78761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117648_ok,t117649_ok,t117650_ok,t117651_ok,t117652_ok]
  decide +kernel
def t78760 : CertTree := (.branch false t117643 [(2,t117644),(4,t117645),(6,t117646),(8,t117647)])
theorem t78760_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,9,0,4,3] [] [] t78760 = true := by
  dsimp only [t78760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117643_ok,t117644_ok,t117645_ok,t117646_ok,t117647_ok]
  decide +kernel
def t78759 : CertTree := (.advance 5 7 t117642)
theorem t78759_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,9,0,0,4,3] [] [] t78759 = true := by
  dsimp only [t78759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117642_ok]
  decide +kernel
def t78758 : CertTree := (.dual 10 [(1,p 0xbae890730739439c834418820c2),(2,p 0x5513c739818c6),(2,p 0x4210)] [])
theorem t78758_ok : checkTreeNode 12 85 10 [2,6,0,5,9,1,0,0,0,4,3] [] [] t78758 = true := by
  decide +kernel
def t78757 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t78757_ok : checkTreeNode 12 85 10 [2,6,9,5,0,1,0,0,0,4,3] [] [] t78757 = true := by
  decide +kernel
def t78756 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78756_ok : checkTreeNode 12 85 10 [2,6,0,5,0,1,0,0,0,4,3] [9] [] t78756 = true := by
  decide +kernel
def t42905 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(715,p 0x842069238a1082),(714,p 0x69238a1082),(1428,p 0x1238a1082)] [])
theorem t42905_ok : checkTreeNode 12 85 9 [2,0,0,0,0,1,5,0,8,4,3] [] [] t42905 = true := by
  decide +kernel
def t42904 : CertTree := (.dual 25 [(2,p 0x172d2816938b4988a27922082),(1,p 0x94a479238e1082),(2,p 0x1238a1082)] [])
theorem t42904_ok : checkTreeNode 12 85 9 [2,0,0,0,0,1,5,8,0,4,3] [] [] t42904 = true := by
  decide +kernel
def t42903 : CertTree := (.dual 41 [(2,p 0x175cb41c5a0c2d052679e3082),(1,p 0x5d121071a38e1882),(1,p 0x5d121071638e1882),(1,p 0x1721081638a1082)] [])
theorem t42903_ok : checkTreeNode 12 85 9 [2,0,0,0,8,1,5,0,0,4,3] [] [] t42903 = true := by
  decide +kernel
def t42902 : CertTree := (.dual 9997 [(545,p 0x175cb41c5a0c44829079a3082),(182,p 0x175cb41c5a0c4472907922082),(1273,p 0x94a438a1082)] [])
theorem t42902_ok : checkTreeNode 12 85 9 [2,0,0,8,0,1,5,0,0,4,3] [] [] t42902 = true := by
  decide +kernel
def t42901 : CertTree := (.branch false t78785 [(1,t78786),(3,t78787),(4,t78788),(7,t78789),(8,t78790)])
theorem t42901_ok : checkTreeNode 12 85 9 [2,0,8,0,0,1,5,0,0,4,3] [] [] t42901 = true := by
  dsimp only [t42901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78785_ok,t78786_ok,t78787_ok,t78788_ok,t78789_ok,t78790_ok]
  decide +kernel
def t42900 : CertTree := (.branch false t78779 [(2,t78780),(3,t78781),(4,t78782),(7,t78783),(8,t78784)])
theorem t42900_ok : checkTreeNode 12 85 9 [2,8,0,0,0,1,5,0,0,4,3] [] [] t42900 = true := by
  dsimp only [t42900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78779_ok,t78780_ok,t78781_ok,t78782_ok,t78783_ok,t78784_ok]
  decide +kernel
def t42899 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t42899_ok : checkTreeNode 12 85 9 [2,0,0,0,0,1,5,0,0,4,3] [8] [] t42899 = true := by
  decide +kernel
def t42898 : CertTree := (.dual 10001 [(417,p 0xba241cc20e51a58e1882),(416,p 0xba239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a38e1882),(833,p 0x99e39cc1ce51a38e1882)] [])
theorem t42898_ok : checkTreeNode 12 85 9 [2,0,0,0,5,1,0,0,8,4,3] [] [] t42898 = true := by
  decide +kernel
def t42897 : CertTree := (.dual 10000 [(161,p 0x172d282e59cc28e52279a3082),(807,p 0x172d282241cc20e51a6921882),(484,p 0x172d282241cc1ce51a48e1882),(322,p 0xe1084)] [])
theorem t42897_ok : checkTreeNode 12 85 9 [2,0,0,0,5,1,0,8,0,4,3] [] [] t42897 = true := by
  decide +kernel
def t42896 : CertTree := (.dual 41 [(2,p 0x175cb41c5a0c2d052679e3082),(1,p 0x5d121071a38e1882),(1,p 0x5d121071638e1882),(1,p 0x1721081638a1082)] [])
theorem t42896_ok : checkTreeNode 12 85 9 [2,0,0,0,5,1,8,0,0,4,3] [] [] t42896 = true := by
  decide +kernel
def t42895 : CertTree := (.dual 80 [(1,p 0x175d120e610728739069a3082),(9,p 0x175d120e61072873906921882),(5,p 0x5d33c739838a1082)] [])
theorem t42895_ok : checkTreeNode 12 85 9 [2,0,0,8,5,1,0,0,0,4,3] [] [] t42895 = true := by
  decide +kernel
def t42894 : CertTree := (.branch false t78773 [(1,t78774),(3,t78775),(6,t78776),(7,t78777),(8,t78778)])
theorem t42894_ok : checkTreeNode 12 85 9 [2,0,8,0,5,1,0,0,0,4,3] [] [] t42894 = true := by
  dsimp only [t42894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78773_ok,t78774_ok,t78775_ok,t78776_ok,t78777_ok,t78778_ok]
  decide +kernel
def t42893 : CertTree := (.branch false t78767 [(2,t78768),(3,t78769),(6,t78770),(7,t78771),(8,t78772)])
theorem t42893_ok : checkTreeNode 12 85 9 [2,8,0,0,5,1,0,0,0,4,3] [] [] t42893 = true := by
  dsimp only [t42893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78767_ok,t78768_ok,t78769_ok,t78770_ok,t78771_ok,t78772_ok]
  decide +kernel
def t42892 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t42892_ok : checkTreeNode 12 85 9 [2,0,0,0,5,1,0,0,0,4,3] [8] [] t42892 = true := by
  decide +kernel
def t42891 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t42891_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,0,8,6,4,3] [] [] t42891 = true := by
  decide +kernel
def t42890 : CertTree := (.dual 9998 [(833,p 0x5ca41c520c3c72906922082),(834,p 0x10840629448a1082),(833,p 0x10840629438a1082),(833,p 0x38a1082)] [])
theorem t42890_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,8,0,6,4,3] [] [] t42890 = true := by
  decide +kernel
def t42889 : CertTree := (.conflictDup 3 5 8 11)
theorem t42889_ok : checkTreeNode 12 85 9 [2,0,0,5,8,1,0,0,6,4,3] [] [] t42889 = true := by
  decide +kernel
def t42888 : CertTree := (.conflictDup 2 4 8 11)
theorem t42888_ok : checkTreeNode 12 85 9 [2,0,8,5,0,1,0,0,6,4,3] [] [] t42888 = true := by
  decide +kernel
def t42887 : CertTree := (.conflictDup 0 2 8 10)
theorem t42887_ok : checkTreeNode 12 85 9 [2,8,0,5,0,1,0,0,6,4,3] [] [] t42887 = true := by
  decide +kernel
def t42886 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t42886_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,0,0,6,4,3] [8] [] t42886 = true := by
  decide +kernel
def t42885 : CertTree := (.dual 10003 [(179,p 0x2e59cc4482906962882),(1071,p 0x2641cc3c62905922082),(357,p 0x2239cc34629048a1082)] [])
theorem t42885_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,0,6,8,4,3] [] [] t42885 = true := by
  decide +kernel
def t42884 : CertTree := (.dual 33 [(2,p 0xb96940b49c5a4c4482907962882),(1,p 0xb96940a49c4a4c3c72905922082),(2,p 0x48a1082)] [])
theorem t42884_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,8,6,0,4,3] [] [] t42884 = true := by
  decide +kernel
def t42883 : CertTree := (.dual 10004 [(417,p 0xb96941728e610728839069a2882),(625,p 0xb96941320e60e72873906922082),(208,p 0xb94940739c48a1082)] [])
theorem t42883_ok : checkTreeNode 12 85 9 [2,0,0,5,8,1,0,6,0,4,3] [] [] t42883 = true := by
  decide +kernel
def t42882 : CertTree := (.dual 10003 [(278,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082)] [])
theorem t42882_ok : checkTreeNode 12 85 9 [2,0,8,5,0,1,0,6,0,4,3] [] [] t42882 = true := by
  decide +kernel
def t42881 : CertTree := (.branch false t78762 [(2,t78763),(4,t78764),(6,t78765),(8,t78766)])
theorem t42881_ok : checkTreeNode 12 85 9 [2,8,0,5,0,1,0,6,0,4,3] [] [] t42881 = true := by
  dsimp only [t42881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78762_ok,t78763_ok,t78764_ok,t78765_ok,t78766_ok]
  decide +kernel
def t42880 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42880_ok : checkTreeNode 12 85 9 [2,0,0,5,0,1,0,6,0,4,3] [8] [] t42880 = true := by
  decide +kernel
def t42879 : CertTree := (.branch false t78756 [(2,t78757),(4,t78758),(6,t78759),(7,t78760),(8,t78761)])
theorem t42879_ok : checkTreeNode 12 85 9 [2,6,0,5,0,1,0,0,0,4,3] [] [] t42879 = true := by
  dsimp only [t42879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78756_ok,t78757_ok,t78758_ok,t78759_ok,t78760_ok,t78761_ok]
  decide +kernel
def t21567 : CertTree := (.branch false t42899 [(1,t42900),(2,t42901),(3,t42902),(4,t42903),(7,t42904),(8,t42905)])
theorem t21567_ok : checkTreeNode 12 85 8 [2,0,0,0,0,1,5,0,0,4,3] [] [] t21567 = true := by
  dsimp only [t21567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42899_ok,t42900_ok,t42901_ok,t42902_ok,t42903_ok,t42904_ok,t42905_ok]
  decide +kernel
def t21566 : CertTree := (.branch false t42892 [(1,t42893),(2,t42894),(3,t42895),(6,t42896),(7,t42897),(8,t42898)])
theorem t21566_ok : checkTreeNode 12 85 8 [2,0,0,0,5,1,0,0,0,4,3] [] [] t21566 = true := by
  dsimp only [t21566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42892_ok,t42893_ok,t42894_ok,t42895_ok,t42896_ok,t42897_ok,t42898_ok]
  decide +kernel
def t21565 : CertTree := (.branch false t42886 [(1,t42887),(2,t42888),(4,t42889),(6,t42890),(7,t42891)])
theorem t21565_ok : checkTreeNode 12 85 8 [2,0,0,5,0,1,0,0,6,4,3] [] [] t21565 = true := by
  dsimp only [t21565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42886_ok,t42887_ok,t42888_ok,t42889_ok,t42890_ok,t42891_ok]
  decide +kernel
def t21564 : CertTree := (.branch false t42880 [(1,t42881),(2,t42882),(4,t42883),(6,t42884),(8,t42885)])
theorem t21564_ok : checkTreeNode 12 85 8 [2,0,0,5,0,1,0,6,0,4,3] [] [] t21564 = true := by
  dsimp only [t21564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42880_ok,t42881_ok,t42882_ok,t42883_ok,t42884_ok,t42885_ok]
  decide +kernel
def t21563 : CertTree := (.advance 0 2 t42879)
theorem t21563_ok : checkTreeNode 12 85 8 [2,6,0,5,0,1,0,0,0,4,3] [] [] t21563 = true := by
  dsimp only [t21563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42879_ok]
  decide +kernel
def t10421 : CertTree := (.advance 9 11 t21567)
theorem t10421_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,5,0,0,4,3] [] [] t10421 = true := by
  dsimp only [t10421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21567_ok]
  decide +kernel
def t10420 : CertTree := (.advance 9 11 t21566)
theorem t10420_ok : checkTreeNode 12 85 7 [2,0,0,0,5,1,0,0,0,4,3] [] [] t10420 = true := by
  dsimp only [t10420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21566_ok]
  decide +kernel
def t10419 : CertTree := (.advance 9 11 t21565)
theorem t10419_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,6,4,3] [] [] t10419 = true := by
  dsimp only [t10419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21565_ok]
  decide +kernel
def t10418 : CertTree := (.advance 9 11 t21564)
theorem t10418_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,6,0,4,3] [] [] t10418 = true := by
  dsimp only [t10418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21564_ok]
  decide +kernel
def t10417 : CertTree := (.conflictDup 5 7 9 11)
theorem t10417_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,6,0,0,4,3] [] [] t10417 = true := by
  decide +kernel
def t10416 : CertTree := (.conflictDup 4 6 9 11)
theorem t10416_ok : checkTreeNode 12 85 7 [2,0,0,5,6,1,0,0,0,4,3] [] [] t10416 = true := by
  decide +kernel
def t10415 : CertTree := (.dual 10003 [(455,p 0x175d324e61e394818a3122082),(909,p 0x175d120e61e314818a3122082),(909,p 0x1344f1ce60a1082)] [])
theorem t10415_ok : checkTreeNode 12 85 7 [2,0,6,5,0,1,0,0,0,4,3] [] [] t10415 = true := by
  decide +kernel
def t10414 : CertTree := (.advance 9 11 t21563)
theorem t10414_ok : checkTreeNode 12 85 7 [2,6,0,5,0,1,0,0,0,4,3] [] [] t10414 = true := by
  dsimp only [t10414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21563_ok]
  decide +kernel
def t10413 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t10413_ok : checkTreeNode 12 85 7 [2,0,0,5,0,1,0,0,0,4,3] [6] [] t10413 = true := by
  decide +kernel
def t4240 : CertTree := (.advance 5 7 t10421)
theorem t4240_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,0,0,4,3] [] [] t4240 = true := by
  dsimp only [t4240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10421_ok]
  decide +kernel
def t4239 : CertTree := (.advance 4 6 t10420)
theorem t4239_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,0,0,4,3] [] [] t4239 = true := by
  dsimp only [t4239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10420_ok]
  decide +kernel
def t4238 : CertTree := (.branch false t10413 [(1,t10414),(2,t10415),(4,t10416),(6,t10417),(7,t10418),(8,t10419)])
theorem t4238_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,0,0,4,3] [] [] t4238 = true := by
  dsimp only [t4238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10413_ok,t10414_ok,t10415_ok,t10416_ok,t10417_ok,t10418_ok,t10419_ok]
  decide +kernel
end Pure12L85
