import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206801 : CertTree := (.conflictDup 5 8 8 11)
theorem t206801_ok : checkTreeNode 12 85 15 [1,10,7,0,8,4,9,6,14,3,2] [] [] t206801 = true := by
  decide +kernel
def t206800 : CertTree := (.conflictDup 2 4 4 7)
theorem t206800_ok : checkTreeNode 12 85 15 [1,10,7,14,8,4,9,6,0,3,2] [] [] t206800 = true := by
  decide +kernel
def t206799 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206799_ok : checkTreeNode 12 85 15 [1,10,7,0,8,4,9,6,0,3,2] [14] [] t206799 = true := by
  decide +kernel
def t206798 : CertTree := (.conflictDup 5 8 8 11)
theorem t206798_ok : checkTreeNode 12 85 15 [1,7,10,11,12,4,9,6,14,3,2] [] [] t206798 = true := by
  decide +kernel
def t206797 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206797_ok : checkTreeNode 12 85 15 [1,7,10,11,12,4,9,6,0,3,2] [14] [] t206797 = true := by
  decide +kernel
def t206763 : CertTree := (.conflictDup 4 6 7 9)
theorem t206763_ok : checkTreeNode 12 85 15 [1,8,0,6,14,4,13,11,7,3,2] [] [] t206763 = true := by
  decide +kernel
def t206762 : CertTree := (.conflictDup 0 3 7 11)
theorem t206762_ok : checkTreeNode 12 85 15 [1,8,14,6,0,4,13,11,7,3,2] [] [] t206762 = true := by
  decide +kernel
def t206761 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206761_ok : checkTreeNode 12 85 15 [1,8,0,6,0,4,13,11,7,3,2] [14] [] t206761 = true := by
  decide +kernel
def t197866 : CertTree := (.conflictDup 5 8 8 11)
theorem t197866_ok : checkTreeNode 12 85 14 [1,9,7,0,11,4,8,6,13,3,2] [] [] t197866 = true := by
  decide +kernel
def t197865 : CertTree := (.conflictDup 1 4 4 8)
theorem t197865_ok : checkTreeNode 12 85 14 [1,9,7,13,11,4,8,6,0,3,2] [] [] t197865 = true := by
  decide +kernel
def t197864 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197864_ok : checkTreeNode 12 85 14 [1,9,7,0,11,4,8,6,0,3,2] [13] [] t197864 = true := by
  decide +kernel
def t197863 : CertTree := (.branch false t206799 [(3,t206800),(8,t206801)])
theorem t197863_ok : checkTreeNode 12 85 14 [1,10,7,0,8,4,9,6,0,3,2] [] [] t197863 = true := by
  dsimp only [t197863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206799_ok,t206800_ok,t206801_ok]
  decide +kernel
def t197862 : CertTree := (.conflictDup 2 4 8 11)
theorem t197862_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,0,6,13,3,2] [] [] t197862 = true := by
  decide +kernel
def t197861 : CertTree := (.conflictDup 3 5 6 8)
theorem t197861_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,13,6,0,3,2] [] [] t197861 = true := by
  decide +kernel
def t197860 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197860_ok : checkTreeNode 12 85 14 [1,9,7,11,8,4,0,6,0,3,2] [13] [] t197860 = true := by
  decide +kernel
def t197859 : CertTree := (.branch false t206797 [(8,t206798)])
theorem t197859_ok : checkTreeNode 12 85 14 [1,7,10,11,12,4,9,6,0,3,2] [] [] t197859 = true := by
  dsimp only [t197859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206797_ok,t206798_ok]
  decide +kernel
def t197773 : CertTree := (.branch false t206761 [(2,t206762),(4,t206763)])
theorem t197773_ok : checkTreeNode 12 85 14 [1,8,0,6,0,4,13,11,7,3,2] [] [] t197773 = true := by
  dsimp only [t197773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206761_ok,t206762_ok,t206763_ok]
  decide +kernel
def t197772 : CertTree := (.conflictDup 3 6 7 11)
theorem t197772_ok : checkTreeNode 12 85 14 [1,8,0,6,13,4,0,11,7,3,2] [] [] t197772 = true := by
  decide +kernel
def t197771 : CertTree := (.conflictDup 1 3 7 10)
theorem t197771_ok : checkTreeNode 12 85 14 [1,8,13,6,0,4,0,11,7,3,2] [] [] t197771 = true := by
  decide +kernel
def t197770 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t197770_ok : checkTreeNode 12 85 14 [1,8,0,6,0,4,0,11,7,3,2] [13] [] t197770 = true := by
  decide +kernel
def t197769 : CertTree := (.conflictDup 1 4 7 11)
theorem t197769_ok : checkTreeNode 12 85 14 [1,8,11,6,0,4,0,13,7,3,2] [] [] t197769 = true := by
  decide +kernel
def t197768 : CertTree := (.conflictDup 2 4 5 7)
theorem t197768_ok : checkTreeNode 12 85 14 [1,8,11,6,0,4,13,0,7,3,2] [] [] t197768 = true := by
  decide +kernel
def t197767 : CertTree := (.conflictDup 2 4 4 6)
theorem t197767_ok : checkTreeNode 12 85 14 [1,8,11,6,13,4,0,0,7,3,2] [] [] t197767 = true := by
  decide +kernel
def t197766 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t197766_ok : checkTreeNode 12 85 14 [1,8,11,6,0,4,0,0,7,3,2] [13] [] t197766 = true := by
  decide +kernel
def t197765 : CertTree := (.conflictDup 1 3 7 9)
theorem t197765_ok : checkTreeNode 12 85 14 [1,9,11,6,0,4,8,7,13,3,2] [] [] t197765 = true := by
  decide +kernel
def t197764 : CertTree := (.conflictDup 3 5 5 8)
theorem t197764_ok : checkTreeNode 12 85 14 [1,9,11,6,13,4,8,7,0,3,2] [] [] t197764 = true := by
  decide +kernel
def t197763 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197763_ok : checkTreeNode 12 85 14 [1,9,11,6,0,4,8,7,0,3,2] [13] [] t197763 = true := by
  decide +kernel
def t197762 : CertTree := (.conflictDup 3 6 8 11)
theorem t197762_ok : checkTreeNode 12 85 14 [1,9,11,6,8,4,0,7,13,3,2] [] [] t197762 = true := by
  decide +kernel
def t197761 : CertTree := (.conflictDup 1 3 6 8)
theorem t197761_ok : checkTreeNode 12 85 14 [1,9,11,6,8,4,13,7,0,3,2] [] [] t197761 = true := by
  decide +kernel
def t197760 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197760_ok : checkTreeNode 12 85 14 [1,9,11,6,8,4,0,7,0,3,2] [13] [] t197760 = true := by
  decide +kernel
def t178421 : CertTree := (.branch false t197864 [(3,t197865),(8,t197866)])
theorem t178421_ok : checkTreeNode 12 85 13 [1,9,7,0,11,4,8,6,0,3,2] [] [] t178421 = true := by
  dsimp only [t178421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197864_ok,t197865_ok,t197866_ok]
  decide +kernel
def t178420 : CertTree := (.advance 5 7 t197863)
theorem t178420_ok : checkTreeNode 12 85 13 [1,10,7,0,8,4,9,6,0,3,2] [] [] t178420 = true := by
  dsimp only [t178420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197863_ok]
  decide +kernel
def t178419 : CertTree := (.branch false t197860 [(6,t197861),(8,t197862)])
theorem t178419_ok : checkTreeNode 12 85 13 [1,9,7,11,8,4,0,6,0,3,2] [] [] t178419 = true := by
  dsimp only [t178419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197860_ok,t197861_ok,t197862_ok]
  decide +kernel
def t178418 : CertTree := (.conflictDup 1 3 8 10)
theorem t178418_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,0,6,12,3,2] [] [] t178418 = true := by
  decide +kernel
def t178417 : CertTree := (.conflictDup 2 4 6 8)
theorem t178417_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,12,6,0,3,2] [] [] t178417 = true := by
  decide +kernel
def t178416 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178416_ok : checkTreeNode 12 85 13 [1,8,7,11,10,4,0,6,0,3,2] [12] [] t178416 = true := by
  decide +kernel
def t178415 : CertTree := (.conflictDup 6 8 8 10)
theorem t178415_ok : checkTreeNode 12 85 13 [1,7,0,11,10,4,9,6,12,3,2] [] [] t178415 = true := by
  decide +kernel
def t178414 : CertTree := (.conflictDup 1 3 5 8)
theorem t178414_ok : checkTreeNode 12 85 13 [1,7,12,11,10,4,9,6,0,3,2] [] [] t178414 = true := by
  decide +kernel
def t178413 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178413_ok : checkTreeNode 12 85 13 [1,7,0,11,10,4,9,6,0,3,2] [12] [] t178413 = true := by
  decide +kernel
def t178412 : CertTree := (.conflictDup 1 3 8 11)
theorem t178412_ok : checkTreeNode 12 85 13 [1,7,10,11,0,4,9,6,12,3,2] [] [] t178412 = true := by
  decide +kernel
def t178411 : CertTree := (.advance 5 7 t197859)
theorem t178411_ok : checkTreeNode 12 85 13 [1,7,10,11,12,4,9,6,0,3,2] [] [] t178411 = true := by
  dsimp only [t178411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197859_ok]
  decide +kernel
def t178410 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178410_ok : checkTreeNode 12 85 13 [1,7,10,11,0,4,9,6,0,3,2] [12] [] t178410 = true := by
  decide +kernel
def t178409 : CertTree := (.conflictDup 4 7 7 11)
theorem t178409_ok : checkTreeNode 12 85 13 [1,7,11,0,9,4,10,6,12,3,2] [] [] t178409 = true := by
  decide +kernel
def t178408 : CertTree := (.conflictDup 2 4 4 7)
theorem t178408_ok : checkTreeNode 12 85 13 [1,7,11,12,9,4,10,6,0,3,2] [] [] t178408 = true := by
  decide +kernel
def t178407 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t178407_ok : checkTreeNode 12 85 13 [1,7,11,0,9,4,10,6,0,3,2] [12] [] t178407 = true := by
  decide +kernel
def t178406 : CertTree := (.conflictDup 5 7 8 11)
theorem t178406_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,12,6,11,3,2] [] [] t178406 = true := by
  decide +kernel
def t178405 : CertTree := (.conflictDup 2 4 7 11)
theorem t178405_ok : checkTreeNode 12 85 13 [1,7,12,10,9,4,0,6,11,3,2] [] [] t178405 = true := by
  decide +kernel
def t178404 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178404_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,0,6,11,3,2] [12] [] t178404 = true := by
  decide +kernel
def t178403 : CertTree := (.conflictDup 6 8 8 11)
theorem t178403_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,11,6,12,3,2] [] [] t178403 = true := by
  decide +kernel
def t178402 : CertTree := (.conflictDup 0 4 4 8)
theorem t178402_ok : checkTreeNode 12 85 13 [1,7,12,10,9,4,11,6,0,3,2] [] [] t178402 = true := by
  decide +kernel
def t178401 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178401_ok : checkTreeNode 12 85 13 [1,7,0,10,9,4,11,6,0,3,2] [12] [] t178401 = true := by
  decide +kernel
def t178400 : CertTree := (.conflictDup 1 3 8 11)
theorem t178400_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,0,6,12,3,2] [] [] t178400 = true := by
  decide +kernel
def t178399 : CertTree := (.conflictDup 0 3 6 8)
theorem t178399_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,12,6,0,3,2] [] [] t178399 = true := by
  decide +kernel
def t178398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178398_ok : checkTreeNode 12 85 13 [1,7,10,11,9,4,0,6,0,3,2] [12] [] t178398 = true := by
  decide +kernel
def t178397 : CertTree := (.conflictDup 6 8 8 11)
theorem t178397_ok : checkTreeNode 12 85 13 [1,7,0,9,10,4,11,6,12,3,2] [] [] t178397 = true := by
  decide +kernel
def t178396 : CertTree := (.conflictDup 2 4 5 8)
theorem t178396_ok : checkTreeNode 12 85 13 [1,7,12,9,10,4,11,6,0,3,2] [] [] t178396 = true := by
  decide +kernel
def t178395 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178395_ok : checkTreeNode 12 85 13 [1,7,0,9,10,4,11,6,0,3,2] [12] [] t178395 = true := by
  decide +kernel
def t178394 : CertTree := (.conflictDup 1 3 8 11)
theorem t178394_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,0,6,12,3,2] [] [] t178394 = true := by
  decide +kernel
def t178393 : CertTree := (.conflictDup 0 3 6 8)
theorem t178393_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,12,6,0,3,2] [] [] t178393 = true := by
  decide +kernel
def t178392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178392_ok : checkTreeNode 12 85 13 [1,7,10,9,11,4,0,6,0,3,2] [12] [] t178392 = true := by
  decide +kernel
def t178391 : CertTree := (.conflictDup 0 3 8 11)
theorem t178391_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,0,6,12,3,2] [] [] t178391 = true := by
  decide +kernel
def t178390 : CertTree := (.conflictDup 1 3 5 7)
theorem t178390_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,12,6,0,3,2] [] [] t178390 = true := by
  decide +kernel
def t178389 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178389_ok : checkTreeNode 12 85 13 [1,7,9,11,10,4,0,6,0,3,2] [12] [] t178389 = true := by
  decide +kernel
def t178388 : CertTree := (.conflictDup 0 3 8 11)
theorem t178388_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,0,6,12,3,2] [] [] t178388 = true := by
  decide +kernel
def t178387 : CertTree := (.conflictDup 1 3 5 7)
theorem t178387_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,12,6,0,3,2] [] [] t178387 = true := by
  decide +kernel
def t178386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178386_ok : checkTreeNode 12 85 13 [1,7,9,10,11,4,0,6,0,3,2] [12] [] t178386 = true := by
  decide +kernel
def t178240 : CertTree := (.branch false t197770 [(2,t197771),(4,t197772),(6,t197773)])
theorem t178240_ok : checkTreeNode 12 85 13 [1,8,0,6,0,4,0,11,7,3,2] [] [] t178240 = true := by
  dsimp only [t178240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197770_ok,t197771_ok,t197772_ok,t197773_ok]
  decide +kernel
def t178239 : CertTree := (.branch false t197766 [(4,t197767),(6,t197768),(7,t197769)])
theorem t178239_ok : checkTreeNode 12 85 13 [1,8,11,6,0,4,0,0,7,3,2] [] [] t178239 = true := by
  dsimp only [t178239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197766_ok,t197767_ok,t197768_ok,t197769_ok]
  decide +kernel
def t178238 : CertTree := (.branch false t197763 [(4,t197764),(8,t197765)])
theorem t178238_ok : checkTreeNode 12 85 13 [1,9,11,6,0,4,8,7,0,3,2] [] [] t178238 = true := by
  dsimp only [t178238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197763_ok,t197764_ok,t197765_ok]
  decide +kernel
def t178237 : CertTree := (.branch false t197760 [(6,t197761),(8,t197762)])
theorem t178237_ok : checkTreeNode 12 85 13 [1,9,11,6,8,4,0,7,0,3,2] [] [] t178237 = true := by
  dsimp only [t178237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197760_ok,t197761_ok,t197762_ok]
  decide +kernel
def t178236 : CertTree := (.conflictDup 1 4 7 11)
theorem t178236_ok : checkTreeNode 12 85 13 [1,10,8,6,0,4,9,7,12,3,2] [] [] t178236 = true := by
  decide +kernel
def t178235 : CertTree := (.conflictDup 4 6 6 8)
theorem t178235_ok : checkTreeNode 12 85 13 [1,10,8,6,12,4,9,7,0,3,2] [] [] t178235 = true := by
  decide +kernel
def t178234 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178234_ok : checkTreeNode 12 85 13 [1,10,8,6,0,4,9,7,0,3,2] [12] [] t178234 = true := by
  decide +kernel
def t178233 : CertTree := (.conflictDup 5 7 8 10)
theorem t178233_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,11,7,12,3,2] [] [] t178233 = true := by
  decide +kernel
def t178232 : CertTree := (.conflictDup 2 4 6 8)
theorem t178232_ok : checkTreeNode 12 85 13 [1,8,12,6,10,4,11,7,0,3,2] [] [] t178232 = true := by
  decide +kernel
def t178231 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178231_ok : checkTreeNode 12 85 13 [1,8,0,6,10,4,11,7,0,3,2] [12] [] t178231 = true := by
  decide +kernel
def t178230 : CertTree := (.conflictDup 3 5 8 11)
theorem t178230_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,7,12,3,2] [] [] t178230 = true := by
  decide +kernel
def t178229 : CertTree := (.conflictDup 0 3 6 8)
theorem t178229_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,12,7,0,3,2] [] [] t178229 = true := by
  decide +kernel
def t178228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178228_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,7,0,3,2] [12] [] t178228 = true := by
  decide +kernel
def t145730 : CertTree := (.conflictDup 1 3 8 11)
theorem t145730_ok : checkTreeNode 12 85 12 [1,9,7,0,0,4,8,6,11,3,2] [] [] t145730 = true := by
  decide +kernel
def t145729 : CertTree := (.advance 5 7 t178421)
theorem t145729_ok : checkTreeNode 12 85 12 [1,9,7,0,11,4,8,6,0,3,2] [] [] t145729 = true := by
  dsimp only [t145729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178421_ok]
  decide +kernel
def t145728 : CertTree := (.conflictDup 2 4 5 8)
theorem t145728_ok : checkTreeNode 12 85 12 [1,9,7,11,0,4,8,6,0,3,2] [] [] t145728 = true := by
  decide +kernel
def t145727 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145727_ok : checkTreeNode 12 85 12 [1,9,7,0,0,4,8,6,0,3,2] [11] [] t145727 = true := by
  decide +kernel
def t145726 : CertTree := (.advance 4 6 t178420)
theorem t145726_ok : checkTreeNode 12 85 12 [1,10,7,0,8,4,9,6,0,3,2] [] [] t145726 = true := by
  dsimp only [t145726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178420_ok]
  decide +kernel
def t145725 : CertTree := (.conflictDup 1 3 8 11)
theorem t145725_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,0,6,11,3,2] [] [] t145725 = true := by
  decide +kernel
def t145724 : CertTree := (.conflictDup 0 3 6 8)
theorem t145724_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,11,6,0,3,2] [] [] t145724 = true := by
  decide +kernel
def t145723 : CertTree := (.advance 4 6 t178419)
theorem t145723_ok : checkTreeNode 12 85 12 [1,9,7,11,8,4,0,6,0,3,2] [] [] t145723 = true := by
  dsimp only [t145723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178419_ok]
  decide +kernel
def t145722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145722_ok : checkTreeNode 12 85 12 [1,9,7,0,8,4,0,6,0,3,2] [11] [] t145722 = true := by
  decide +kernel
def t145721 : CertTree := (.conflictDup 1 3 8 11)
theorem t145721_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,0,6,11,3,2] [] [] t145721 = true := by
  decide +kernel
def t145720 : CertTree := (.conflictDup 0 3 6 8)
theorem t145720_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,11,6,0,3,2] [] [] t145720 = true := by
  decide +kernel
def t145719 : CertTree := (.conflictDup 2 4 4 6)
theorem t145719_ok : checkTreeNode 12 85 12 [1,9,7,8,11,4,0,6,0,3,2] [] [] t145719 = true := by
  decide +kernel
def t145718 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145718_ok : checkTreeNode 12 85 12 [1,9,7,8,0,4,0,6,0,3,2] [11] [] t145718 = true := by
  decide +kernel
def t145717 : CertTree := (.conflictDup 0 3 8 11)
theorem t145717_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,0,6,11,3,2] [] [] t145717 = true := by
  decide +kernel
def t145716 : CertTree := (.conflictDup 1 3 5 7)
theorem t145716_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,11,6,0,3,2] [] [] t145716 = true := by
  decide +kernel
def t145715 : CertTree := (.branch false t178416 [(6,t178417),(8,t178418)])
theorem t145715_ok : checkTreeNode 12 85 12 [1,8,7,11,10,4,0,6,0,3,2] [] [] t145715 = true := by
  dsimp only [t145715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178416_ok,t178417_ok,t178418_ok]
  decide +kernel
def t145714 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145714_ok : checkTreeNode 12 85 12 [1,8,7,0,10,4,0,6,0,3,2] [11] [] t145714 = true := by
  decide +kernel
def t145713 : CertTree := (.conflictDup 0 3 8 11)
theorem t145713_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,0,6,11,3,2] [] [] t145713 = true := by
  decide +kernel
def t145712 : CertTree := (.conflictDup 2 4 6 8)
theorem t145712_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,11,6,0,3,2] [] [] t145712 = true := by
  decide +kernel
def t145711 : CertTree := (.conflictDup 1 3 4 6)
theorem t145711_ok : checkTreeNode 12 85 12 [1,8,7,10,11,4,0,6,0,3,2] [] [] t145711 = true := by
  decide +kernel
def t145710 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145710_ok : checkTreeNode 12 85 12 [1,8,7,10,0,4,0,6,0,3,2] [11] [] t145710 = true := by
  decide +kernel
def t145709 : CertTree := (.conflictDup 4 6 8 10)
theorem t145709_ok : checkTreeNode 12 85 12 [1,7,0,0,10,4,9,6,11,3,2] [] [] t145709 = true := by
  decide +kernel
def t145708 : CertTree := (.branch false t178413 [(2,t178414),(8,t178415)])
theorem t145708_ok : checkTreeNode 12 85 12 [1,7,0,11,10,4,9,6,0,3,2] [] [] t145708 = true := by
  dsimp only [t145708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178413_ok,t178414_ok,t178415_ok]
  decide +kernel
def t145707 : CertTree := (.conflictDup 0 3 5 8)
theorem t145707_ok : checkTreeNode 12 85 12 [1,7,11,0,10,4,9,6,0,3,2] [] [] t145707 = true := by
  decide +kernel
def t145706 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145706_ok : checkTreeNode 12 85 12 [1,7,0,0,10,4,9,6,0,3,2] [11] [] t145706 = true := by
  decide +kernel
def t145705 : CertTree := (.dual 10 [(1,p 0x2239482c418820c2),(2,p 0x529418c6)] [])
theorem t145705_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,9,6,11,3,2] [] [] t145705 = true := by
  decide +kernel
def t145704 : CertTree := (.conflictDup 4 6 6 8)
theorem t145704_ok : checkTreeNode 12 85 12 [1,7,0,10,11,4,9,6,0,3,2] [] [] t145704 = true := by
  decide +kernel
def t145703 : CertTree := (.conflictDup 0 3 5 8)
theorem t145703_ok : checkTreeNode 12 85 12 [1,7,11,10,0,4,9,6,0,3,2] [] [] t145703 = true := by
  decide +kernel
def t145702 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145702_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,9,6,0,3,2] [11] [] t145702 = true := by
  decide +kernel
def t145701 : CertTree := (.conflictDup 1 3 7 9)
theorem t145701_ok : checkTreeNode 12 85 12 [1,7,10,0,0,4,9,6,11,3,2] [] [] t145701 = true := by
  decide +kernel
def t145700 : CertTree := (.conflictDup 4 6 6 8)
theorem t145700_ok : checkTreeNode 12 85 12 [1,7,10,0,11,4,9,6,0,3,2] [] [] t145700 = true := by
  decide +kernel
def t145699 : CertTree := (.branch false t178410 [(4,t178411),(8,t178412)])
theorem t145699_ok : checkTreeNode 12 85 12 [1,7,10,11,0,4,9,6,0,3,2] [] [] t145699 = true := by
  dsimp only [t145699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178410_ok,t178411_ok,t178412_ok]
  decide +kernel
def t145698 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145698_ok : checkTreeNode 12 85 12 [1,7,10,0,0,4,9,6,0,3,2] [11] [] t145698 = true := by
  decide +kernel
def t145697 : CertTree := (.conflictDup 6 8 8 11)
theorem t145697_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,10,6,11,3,2] [] [] t145697 = true := by
  decide +kernel
def t145696 : CertTree := (.conflictDup 3 5 5 8)
theorem t145696_ok : checkTreeNode 12 85 12 [1,7,0,11,9,4,10,6,0,3,2] [] [] t145696 = true := by
  decide +kernel
def t145695 : CertTree := (.branch false t178407 [(3,t178408),(8,t178409)])
theorem t145695_ok : checkTreeNode 12 85 12 [1,7,11,0,9,4,10,6,0,3,2] [] [] t145695 = true := by
  dsimp only [t145695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178407_ok,t178408_ok,t178409_ok]
  decide +kernel
def t145694 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145694_ok : checkTreeNode 12 85 12 [1,7,0,0,9,4,10,6,0,3,2] [11] [] t145694 = true := by
  decide +kernel
def t145693 : CertTree := (.branch false t178404 [(2,t178405),(6,t178406)])
theorem t145693_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,0,6,11,3,2] [] [] t145693 = true := by
  dsimp only [t145693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178404_ok,t178405_ok,t178406_ok]
  decide +kernel
def t145692 : CertTree := (.branch false t178401 [(2,t178402),(8,t178403)])
theorem t145692_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,11,6,0,3,2] [] [] t145692 = true := by
  dsimp only [t145692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178401_ok,t178402_ok,t178403_ok]
  decide +kernel
def t145691 : CertTree := (.conflictDup 0 3 3 5)
theorem t145691_ok : checkTreeNode 12 85 12 [1,7,11,10,9,4,0,6,0,3,2] [] [] t145691 = true := by
  decide +kernel
def t145690 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145690_ok : checkTreeNode 12 85 12 [1,7,0,10,9,4,0,6,0,3,2] [11] [] t145690 = true := by
  decide +kernel
def t145689 : CertTree := (.conflictDup 1 3 7 9)
theorem t145689_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,0,6,11,3,2] [] [] t145689 = true := by
  decide +kernel
def t145688 : CertTree := (.conflictDup 1 3 6 8)
theorem t145688_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,11,6,0,3,2] [] [] t145688 = true := by
  decide +kernel
def t145687 : CertTree := (.branch false t178398 [(6,t178399),(8,t178400)])
theorem t145687_ok : checkTreeNode 12 85 12 [1,7,10,11,9,4,0,6,0,3,2] [] [] t145687 = true := by
  dsimp only [t145687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178398_ok,t178399_ok,t178400_ok]
  decide +kernel
def t145686 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145686_ok : checkTreeNode 12 85 12 [1,7,10,0,9,4,0,6,0,3,2] [11] [] t145686 = true := by
  decide +kernel
def t145685 : CertTree := (.conflictDup 6 8 8 11)
theorem t145685_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,10,6,11,3,2] [] [] t145685 = true := by
  decide +kernel
def t145684 : CertTree := (.conflictDup 3 5 5 8)
theorem t145684_ok : checkTreeNode 12 85 12 [1,7,0,9,11,4,10,6,0,3,2] [] [] t145684 = true := by
  decide +kernel
def t145683 : CertTree := (.conflictDup 2 4 5 8)
theorem t145683_ok : checkTreeNode 12 85 12 [1,7,11,9,0,4,10,6,0,3,2] [] [] t145683 = true := by
  decide +kernel
def t145682 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145682_ok : checkTreeNode 12 85 12 [1,7,0,9,0,4,10,6,0,3,2] [11] [] t145682 = true := by
  decide +kernel
def t145681 : CertTree := (.conflictDup 4 6 8 10)
theorem t145681_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,0,6,11,3,2] [] [] t145681 = true := by
  decide +kernel
def t145680 : CertTree := (.branch false t178395 [(2,t178396),(8,t178397)])
theorem t145680_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,11,6,0,3,2] [] [] t145680 = true := by
  dsimp only [t145680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178395_ok,t178396_ok,t178397_ok]
  decide +kernel
def t145679 : CertTree := (.conflictDup 0 3 3 5)
theorem t145679_ok : checkTreeNode 12 85 12 [1,7,11,9,10,4,0,6,0,3,2] [] [] t145679 = true := by
  decide +kernel
def t145678 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145678_ok : checkTreeNode 12 85 12 [1,7,0,9,10,4,0,6,0,3,2] [11] [] t145678 = true := by
  decide +kernel
def t145677 : CertTree := (.conflictDup 1 3 7 9)
theorem t145677_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,0,6,11,3,2] [] [] t145677 = true := by
  decide +kernel
def t145676 : CertTree := (.conflictDup 1 3 6 8)
theorem t145676_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,11,6,0,3,2] [] [] t145676 = true := by
  decide +kernel
def t145675 : CertTree := (.branch false t178392 [(6,t178393),(8,t178394)])
theorem t145675_ok : checkTreeNode 12 85 12 [1,7,10,9,11,4,0,6,0,3,2] [] [] t145675 = true := by
  dsimp only [t145675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178392_ok,t178393_ok,t178394_ok]
  decide +kernel
def t145674 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145674_ok : checkTreeNode 12 85 12 [1,7,10,9,0,4,0,6,0,3,2] [11] [] t145674 = true := by
  decide +kernel
def t145673 : CertTree := (.conflictDup 1 3 8 11)
theorem t145673_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,0,6,11,3,2] [] [] t145673 = true := by
  decide +kernel
def t145672 : CertTree := (.conflictDup 0 3 6 8)
theorem t145672_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,11,6,0,3,2] [] [] t145672 = true := by
  decide +kernel
def t145671 : CertTree := (.branch false t178389 [(6,t178390),(8,t178391)])
theorem t145671_ok : checkTreeNode 12 85 12 [1,7,9,11,10,4,0,6,0,3,2] [] [] t145671 = true := by
  dsimp only [t145671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178389_ok,t178390_ok,t178391_ok]
  decide +kernel
def t145670 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145670_ok : checkTreeNode 12 85 12 [1,7,9,0,10,4,0,6,0,3,2] [11] [] t145670 = true := by
  decide +kernel
def t145669 : CertTree := (.conflictDup 1 3 8 11)
theorem t145669_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,0,6,11,3,2] [] [] t145669 = true := by
  decide +kernel
def t145668 : CertTree := (.conflictDup 0 3 6 8)
theorem t145668_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,11,6,0,3,2] [] [] t145668 = true := by
  decide +kernel
def t145667 : CertTree := (.branch false t178386 [(6,t178387),(8,t178388)])
theorem t145667_ok : checkTreeNode 12 85 12 [1,7,9,10,11,4,0,6,0,3,2] [] [] t145667 = true := by
  dsimp only [t145667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178386_ok,t178387_ok,t178388_ok]
  decide +kernel
def t145666 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145666_ok : checkTreeNode 12 85 12 [1,7,9,10,0,4,0,6,0,3,2] [11] [] t145666 = true := by
  decide +kernel
def t145557 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145557_ok : checkTreeNode 12 85 12 [1,0,8,6,0,4,9,11,7,3,2] [] [] t145557 = true := by
  decide +kernel
def t145556 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t145556_ok : checkTreeNode 12 85 12 [1,0,8,6,11,4,9,0,7,3,2] [] [] t145556 = true := by
  decide +kernel
def t145555 : CertTree := (.conflictDup 0 2 8 11)
theorem t145555_ok : checkTreeNode 12 85 12 [1,11,8,6,0,4,9,0,7,3,2] [] [] t145555 = true := by
  decide +kernel
def t145554 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t145554_ok : checkTreeNode 12 85 12 [1,0,8,6,0,4,9,0,7,3,2] [11] [] t145554 = true := by
  decide +kernel
def t145553 : CertTree := (.advance 8 11 t178240)
theorem t145553_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,0,11,7,3,2] [] [] t145553 = true := by
  dsimp only [t145553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178240_ok]
  decide +kernel
def t145552 : CertTree := (.dual 1 [(1,p 0x10840529418c6)] [])
theorem t145552_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,11,0,7,3,2] [] [] t145552 = true := by
  decide +kernel
def t145551 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t145551_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,0,0,7,3,2] [] [] t145551 = true := by
  decide +kernel
def t145550 : CertTree := (.advance 8 11 t178239)
theorem t145550_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,0,0,7,3,2] [] [] t145550 = true := by
  dsimp only [t145550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178239_ok]
  decide +kernel
def t145549 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t145549_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,0,0,7,3,2] [11] [] t145549 = true := by
  decide +kernel
def t145548 : CertTree := (.dual 10 [(1,p 0x2239482c418820c2),(2,p 0x529418c6)] [])
theorem t145548_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,8,7,11,3,2] [] [] t145548 = true := by
  decide +kernel
def t145547 : CertTree := (.conflictDup 4 6 6 8)
theorem t145547_ok : checkTreeNode 12 85 12 [1,9,0,6,11,4,8,7,0,3,2] [] [] t145547 = true := by
  decide +kernel
def t145546 : CertTree := (.advance 5 7 t178238)
theorem t145546_ok : checkTreeNode 12 85 12 [1,9,11,6,0,4,8,7,0,3,2] [] [] t145546 = true := by
  dsimp only [t145546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178238_ok]
  decide +kernel
def t145545 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145545_ok : checkTreeNode 12 85 12 [1,9,0,6,0,4,8,7,0,3,2] [11] [] t145545 = true := by
  decide +kernel
def t145544 : CertTree := (.conflictDup 3 5 8 10)
theorem t145544_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,7,11,3,2] [] [] t145544 = true := by
  decide +kernel
def t145543 : CertTree := (.conflictDup 3 6 6 8)
theorem t145543_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,11,7,0,3,2] [] [] t145543 = true := by
  decide +kernel
def t145542 : CertTree := (.advance 4 6 t178237)
theorem t145542_ok : checkTreeNode 12 85 12 [1,9,11,6,8,4,0,7,0,3,2] [] [] t145542 = true := by
  dsimp only [t145542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178237_ok]
  decide +kernel
def t145541 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145541_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,7,0,3,2] [11] [] t145541 = true := by
  decide +kernel
def t145540 : CertTree := (.branch false t178234 [(4,t178235),(8,t178236)])
theorem t145540_ok : checkTreeNode 12 85 12 [1,10,8,6,0,4,9,7,0,3,2] [] [] t145540 = true := by
  dsimp only [t145540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178234_ok,t178235_ok,t178236_ok]
  decide +kernel
def t145539 : CertTree := (.conflictDup 2 4 8 10)
theorem t145539_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,7,11,3,2] [] [] t145539 = true := by
  decide +kernel
def t145538 : CertTree := (.conflictDup 0 3 6 8)
theorem t145538_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,11,7,0,3,2] [] [] t145538 = true := by
  decide +kernel
def t145537 : CertTree := (.conflictDup 1 3 3 5)
theorem t145537_ok : checkTreeNode 12 85 12 [1,9,8,6,11,4,0,7,0,3,2] [] [] t145537 = true := by
  decide +kernel
def t145536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145536_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,7,0,3,2] [11] [] t145536 = true := by
  decide +kernel
def t145535 : CertTree := (.conflictDup 5 7 8 11)
theorem t145535_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,11,7,10,3,2] [] [] t145535 = true := by
  decide +kernel
def t145534 : CertTree := (.conflictDup 4 6 8 11)
theorem t145534_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,0,7,10,3,2] [] [] t145534 = true := by
  decide +kernel
def t145533 : CertTree := (.conflictDup 0 3 7 10)
theorem t145533_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,0,7,10,3,2] [] [] t145533 = true := by
  decide +kernel
def t145532 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145532_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,0,7,10,3,2] [11] [] t145532 = true := by
  decide +kernel
def t145531 : CertTree := (.conflictDup 5 7 8 10)
theorem t145531_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,7,11,3,2] [] [] t145531 = true := by
  decide +kernel
def t145530 : CertTree := (.conflictDup 3 5 6 8)
theorem t145530_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,10,7,0,3,2] [] [] t145530 = true := by
  decide +kernel
def t145529 : CertTree := (.conflictDup 2 4 6 8)
theorem t145529_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,10,7,0,3,2] [] [] t145529 = true := by
  decide +kernel
def t145528 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145528_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,7,0,3,2] [11] [] t145528 = true := by
  decide +kernel
def t145527 : CertTree := (.conflictDup 3 5 8 11)
theorem t145527_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,7,11,3,2] [] [] t145527 = true := by
  decide +kernel
def t145526 : CertTree := (.branch false t178231 [(2,t178232),(8,t178233)])
theorem t145526_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,11,7,0,3,2] [] [] t145526 = true := by
  dsimp only [t145526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178231_ok,t178232_ok,t178233_ok]
  decide +kernel
def t145525 : CertTree := (.conflictDup 0 3 3 6)
theorem t145525_ok : checkTreeNode 12 85 12 [1,8,11,6,10,4,0,7,0,3,2] [] [] t145525 = true := by
  decide +kernel
def t145524 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145524_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,7,0,3,2] [11] [] t145524 = true := by
  decide +kernel
def t145523 : CertTree := (.conflictDup 2 4 8 11)
theorem t145523_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,7,11,3,2] [] [] t145523 = true := by
  decide +kernel
def t145522 : CertTree := (.conflictDup 1 3 6 8)
theorem t145522_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,11,7,0,3,2] [] [] t145522 = true := by
  decide +kernel
def t145521 : CertTree := (.branch false t178228 [(6,t178229),(8,t178230)])
theorem t145521_ok : checkTreeNode 12 85 12 [1,8,10,6,11,4,0,7,0,3,2] [] [] t145521 = true := by
  dsimp only [t145521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178228_ok,t178229_ok,t178230_ok]
  decide +kernel
def t145520 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145520_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,7,0,3,2] [11] [] t145520 = true := by
  decide +kernel
def t106164 : CertTree := (.conflictDup 4 6 8 10)
theorem t106164_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,8,6,10,3,2] [] [] t106164 = true := by
  decide +kernel
def t106163 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106163_ok : checkTreeNode 12 85 11 [1,0,7,10,9,4,8,6,0,3,2] [] [] t106163 = true := by
  decide +kernel
def t106162 : CertTree := (.conflictDup 0 3 5 8)
theorem t106162_ok : checkTreeNode 12 85 11 [1,10,7,0,9,4,8,6,0,3,2] [] [] t106162 = true := by
  decide +kernel
def t106161 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106161_ok : checkTreeNode 12 85 11 [1,0,7,0,9,4,8,6,0,3,2] [10] [] t106161 = true := by
  decide +kernel
def t106160 : CertTree := (.conflictDup 2 4 7 9)
theorem t106160_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,8,6,10,3,2] [] [] t106160 = true := by
  decide +kernel
def t106159 : CertTree := (.conflictDup 4 6 6 8)
theorem t106159_ok : checkTreeNode 12 85 11 [1,0,7,9,10,4,8,6,0,3,2] [] [] t106159 = true := by
  decide +kernel
def t106158 : CertTree := (.conflictDup 0 3 5 8)
theorem t106158_ok : checkTreeNode 12 85 11 [1,10,7,9,0,4,8,6,0,3,2] [] [] t106158 = true := by
  decide +kernel
def t106157 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106157_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,8,6,0,3,2] [10] [] t106157 = true := by
  decide +kernel
def t106156 : CertTree := (.branch false t145727 [(3,t145728),(4,t145729),(8,t145730)])
theorem t106156_ok : checkTreeNode 12 85 11 [1,9,7,0,0,4,8,6,0,3,2] [] [] t106156 = true := by
  dsimp only [t106156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145727_ok,t145728_ok,t145729_ok,t145730_ok]
  decide +kernel
def t106155 : CertTree := (.conflictDup 6 8 8 11)
theorem t106155_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,9,6,10,3,2] [] [] t106155 = true := by
  decide +kernel
def t106154 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106154_ok : checkTreeNode 12 85 11 [1,0,7,10,8,4,9,6,0,3,2] [] [] t106154 = true := by
  decide +kernel
def t106153 : CertTree := (.advance 0 2 t145726)
theorem t106153_ok : checkTreeNode 12 85 11 [1,10,7,0,8,4,9,6,0,3,2] [] [] t106153 = true := by
  dsimp only [t106153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145726_ok]
  decide +kernel
def t106152 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106152_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,9,6,0,3,2] [10] [] t106152 = true := by
  decide +kernel
def t106151 : CertTree := (.branch false t145722 [(3,t145723),(6,t145724),(8,t145725)])
theorem t106151_ok : checkTreeNode 12 85 11 [1,9,7,0,8,4,0,6,0,3,2] [] [] t106151 = true := by
  dsimp only [t106151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145722_ok,t145723_ok,t145724_ok,t145725_ok]
  decide +kernel
def t106150 : CertTree := (.branch false t145718 [(4,t145719),(6,t145720),(8,t145721)])
theorem t106150_ok : checkTreeNode 12 85 11 [1,9,7,8,0,4,0,6,0,3,2] [] [] t106150 = true := by
  dsimp only [t106150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145718_ok,t145719_ok,t145720_ok,t145721_ok]
  decide +kernel
def t106149 : CertTree := (.conflictDup 1 3 8 11)
theorem t106149_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,0,6,10,3,2] [] [] t106149 = true := by
  decide +kernel
def t106148 : CertTree := (.conflictDup 0 3 6 8)
theorem t106148_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,10,6,0,3,2] [] [] t106148 = true := by
  decide +kernel
def t106147 : CertTree := (.branch false t145714 [(3,t145715),(6,t145716),(8,t145717)])
theorem t106147_ok : checkTreeNode 12 85 11 [1,8,7,0,10,4,0,6,0,3,2] [] [] t106147 = true := by
  dsimp only [t106147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145714_ok,t145715_ok,t145716_ok,t145717_ok]
  decide +kernel
def t106146 : CertTree := (.branch false t145710 [(4,t145711),(6,t145712),(8,t145713)])
theorem t106146_ok : checkTreeNode 12 85 11 [1,8,7,10,0,4,0,6,0,3,2] [] [] t106146 = true := by
  dsimp only [t106146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145710_ok,t145711_ok,t145712_ok,t145713_ok]
  decide +kernel
def t106145 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106145_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,0,6,0,3,2] [10] [] t106145 = true := by
  decide +kernel
def t106144 : CertTree := (.conflictDup 6 8 8 11)
theorem t106144_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,9,6,10,3,2] [] [] t106144 = true := by
  decide +kernel
def t106143 : CertTree := (.branch false t145706 [(2,t145707),(3,t145708),(8,t145709)])
theorem t106143_ok : checkTreeNode 12 85 11 [1,7,0,0,10,4,9,6,0,3,2] [] [] t106143 = true := by
  dsimp only [t106143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145706_ok,t145707_ok,t145708_ok,t145709_ok]
  decide +kernel
def t106142 : CertTree := (.branch false t145702 [(2,t145703),(4,t145704),(8,t145705)])
theorem t106142_ok : checkTreeNode 12 85 11 [1,7,0,10,0,4,9,6,0,3,2] [] [] t106142 = true := by
  dsimp only [t106142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145702_ok,t145703_ok,t145704_ok,t145705_ok]
  decide +kernel
def t106141 : CertTree := (.branch false t145698 [(3,t145699),(4,t145700),(8,t145701)])
theorem t106141_ok : checkTreeNode 12 85 11 [1,7,10,0,0,4,9,6,0,3,2] [] [] t106141 = true := by
  dsimp only [t106141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145698_ok,t145699_ok,t145700_ok,t145701_ok]
  decide +kernel
def t106140 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106140_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,9,6,0,3,2] [10] [] t106140 = true := by
  decide +kernel
def t106139 : CertTree := (.conflictDup 4 6 8 10)
theorem t106139_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,0,6,10,3,2] [] [] t106139 = true := by
  decide +kernel
def t106138 : CertTree := (.branch false t145694 [(2,t145695),(3,t145696),(8,t145697)])
theorem t106138_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,10,6,0,3,2] [] [] t106138 = true := by
  dsimp only [t106138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145694_ok,t145695_ok,t145696_ok,t145697_ok]
  decide +kernel
def t106137 : CertTree := (.branch false t145690 [(2,t145691),(6,t145692),(8,t145693)])
theorem t106137_ok : checkTreeNode 12 85 11 [1,7,0,10,9,4,0,6,0,3,2] [] [] t106137 = true := by
  dsimp only [t106137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145690_ok,t145691_ok,t145692_ok,t145693_ok]
  decide +kernel
def t106136 : CertTree := (.branch false t145686 [(3,t145687),(6,t145688),(8,t145689)])
theorem t106136_ok : checkTreeNode 12 85 11 [1,7,10,0,9,4,0,6,0,3,2] [] [] t106136 = true := by
  dsimp only [t106136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145686_ok,t145687_ok,t145688_ok,t145689_ok]
  decide +kernel
def t106135 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t106135_ok : checkTreeNode 12 85 11 [1,7,0,0,9,4,0,6,0,3,2] [10] [] t106135 = true := by
  decide +kernel
def t106134 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t106134_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,0,6,10,3,2] [] [] t106134 = true := by
  decide +kernel
def t106133 : CertTree := (.branch false t145682 [(2,t145683),(4,t145684),(8,t145685)])
theorem t106133_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,10,6,0,3,2] [] [] t106133 = true := by
  dsimp only [t106133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145682_ok,t145683_ok,t145684_ok,t145685_ok]
  decide +kernel
def t106132 : CertTree := (.branch false t145678 [(2,t145679),(6,t145680),(8,t145681)])
theorem t106132_ok : checkTreeNode 12 85 11 [1,7,0,9,10,4,0,6,0,3,2] [] [] t106132 = true := by
  dsimp only [t106132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145678_ok,t145679_ok,t145680_ok,t145681_ok]
  decide +kernel
def t106131 : CertTree := (.branch false t145674 [(4,t145675),(6,t145676),(8,t145677)])
theorem t106131_ok : checkTreeNode 12 85 11 [1,7,10,9,0,4,0,6,0,3,2] [] [] t106131 = true := by
  dsimp only [t106131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145674_ok,t145675_ok,t145676_ok,t145677_ok]
  decide +kernel
def t106130 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106130_ok : checkTreeNode 12 85 11 [1,7,0,9,0,4,0,6,0,3,2] [10] [] t106130 = true := by
  decide +kernel
def t106129 : CertTree := (.conflictDup 1 3 7 9)
theorem t106129_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,0,6,10,3,2] [] [] t106129 = true := by
  decide +kernel
def t106128 : CertTree := (.conflictDup 1 3 6 8)
theorem t106128_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,10,6,0,3,2] [] [] t106128 = true := by
  decide +kernel
def t106127 : CertTree := (.branch false t145670 [(3,t145671),(6,t145672),(8,t145673)])
theorem t106127_ok : checkTreeNode 12 85 11 [1,7,9,0,10,4,0,6,0,3,2] [] [] t106127 = true := by
  dsimp only [t106127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145670_ok,t145671_ok,t145672_ok,t145673_ok]
  decide +kernel
def t106126 : CertTree := (.branch false t145666 [(4,t145667),(6,t145668),(8,t145669)])
theorem t106126_ok : checkTreeNode 12 85 11 [1,7,9,10,0,4,0,6,0,3,2] [] [] t106126 = true := by
  dsimp only [t106126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145666_ok,t145667_ok,t145668_ok,t145669_ok]
  decide +kernel
def t106125 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106125_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,0,6,0,3,2] [10] [] t106125 = true := by
  decide +kernel
def t106099 : CertTree := (.branch false t145554 [(1,t145555),(4,t145556),(7,t145557)])
theorem t106099_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,0,7,3,2] [] [] t106099 = true := by
  dsimp only [t106099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145554_ok,t145555_ok,t145556_ok,t145557_ok]
  decide +kernel
def t106098 : CertTree := (.branch false t145549 [(2,t145550),(4,t145551),(6,t145552),(7,t145553)])
theorem t106098_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,0,7,3,2] [] [] t106098 = true := by
  dsimp only [t106098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145549_ok,t145550_ok,t145551_ok,t145552_ok,t145553_ok]
  decide +kernel
def t106097 : CertTree := (.branch false t145545 [(2,t145546),(4,t145547),(8,t145548)])
theorem t106097_ok : checkTreeNode 12 85 11 [1,9,0,6,0,4,8,7,0,3,2] [] [] t106097 = true := by
  dsimp only [t106097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145545_ok,t145546_ok,t145547_ok,t145548_ok]
  decide +kernel
def t106096 : CertTree := (.branch false t145541 [(2,t145542),(6,t145543),(8,t145544)])
theorem t106096_ok : checkTreeNode 12 85 11 [1,9,0,6,8,4,0,7,0,3,2] [] [] t106096 = true := by
  dsimp only [t106096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145541_ok,t145542_ok,t145543_ok,t145544_ok]
  decide +kernel
def t106095 : CertTree := (.conflictDup 5 7 8 10)
theorem t106095_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,7,10,3,2] [] [] t106095 = true := by
  decide +kernel
def t106094 : CertTree := (.conflictDup 3 5 6 8)
theorem t106094_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,9,7,0,3,2] [] [] t106094 = true := by
  decide +kernel
def t106093 : CertTree := (.advance 0 2 t145540)
theorem t106093_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,9,7,0,3,2] [] [] t106093 = true := by
  dsimp only [t106093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145540_ok]
  decide +kernel
def t106092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106092_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,7,0,3,2] [10] [] t106092 = true := by
  decide +kernel
def t106091 : CertTree := (.branch false t145536 [(4,t145537),(6,t145538),(8,t145539)])
theorem t106091_ok : checkTreeNode 12 85 11 [1,9,8,6,0,4,0,7,0,3,2] [] [] t106091 = true := by
  dsimp only [t106091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145536_ok,t145537_ok,t145538_ok,t145539_ok]
  decide +kernel
def t106090 : CertTree := (.branch false t145532 [(2,t145533),(4,t145534),(6,t145535)])
theorem t106090_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,7,10,3,2] [] [] t106090 = true := by
  dsimp only [t106090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145532_ok,t145533_ok,t145534_ok,t145535_ok]
  decide +kernel
def t106089 : CertTree := (.branch false t145528 [(2,t145529),(4,t145530),(8,t145531)])
theorem t106089_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,10,7,0,3,2] [] [] t106089 = true := by
  dsimp only [t106089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145528_ok,t145529_ok,t145530_ok,t145531_ok]
  decide +kernel
def t106088 : CertTree := (.branch false t145524 [(2,t145525),(6,t145526),(8,t145527)])
theorem t106088_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,0,7,0,3,2] [] [] t106088 = true := by
  dsimp only [t106088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145524_ok,t145525_ok,t145526_ok,t145527_ok]
  decide +kernel
def t106087 : CertTree := (.branch false t145520 [(4,t145521),(6,t145522),(8,t145523)])
theorem t106087_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,0,7,0,3,2] [] [] t106087 = true := by
  dsimp only [t106087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145520_ok,t145521_ok,t145522_ok,t145523_ok]
  decide +kernel
def t106086 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106086_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,7,0,3,2] [10] [] t106086 = true := by
  decide +kernel
def t68276 : CertTree := (.conflictDup 6 8 8 11)
theorem t68276_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,8,6,9,3,2] [] [] t68276 = true := by
  decide +kernel
def t68275 : CertTree := (.branch false t106161 [(1,t106162),(3,t106163),(8,t106164)])
theorem t68275_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,8,6,0,3,2] [] [] t68275 = true := by
  dsimp only [t68275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106161_ok,t106162_ok,t106163_ok,t106164_ok]
  decide +kernel
def t68274 : CertTree := (.branch false t106157 [(1,t106158),(4,t106159),(8,t106160)])
theorem t68274_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,8,6,0,3,2] [] [] t68274 = true := by
  dsimp only [t68274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106157_ok,t106158_ok,t106159_ok,t106160_ok]
  decide +kernel
def t68273 : CertTree := (.advance 0 2 t106156)
theorem t68273_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,8,6,0,3,2] [] [] t68273 = true := by
  dsimp only [t68273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106156_ok]
  decide +kernel
def t68272 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68272_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,8,6,0,3,2] [9] [] t68272 = true := by
  decide +kernel
def t68271 : CertTree := (.conflictDup 4 6 8 10)
theorem t68271_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,0,6,9,3,2] [] [] t68271 = true := by
  decide +kernel
def t68270 : CertTree := (.branch false t106152 [(1,t106153),(3,t106154),(8,t106155)])
theorem t68270_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,9,6,0,3,2] [] [] t68270 = true := by
  dsimp only [t68270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106152_ok,t106153_ok,t106154_ok,t106155_ok]
  decide +kernel
def t68269 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t68269_ok : checkTreeNode 12 85 10 [1,0,7,9,8,4,0,6,0,3,2] [] [] t68269 = true := by
  decide +kernel
def t68268 : CertTree := (.advance 0 2 t106151)
theorem t68268_ok : checkTreeNode 12 85 10 [1,9,7,0,8,4,0,6,0,3,2] [] [] t68268 = true := by
  dsimp only [t68268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106151_ok]
  decide +kernel
def t68267 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68267_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,0,6,0,3,2] [9] [] t68267 = true := by
  decide +kernel
def t68266 : CertTree := (.conflictDup 2 4 7 9)
theorem t68266_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,0,6,9,3,2] [] [] t68266 = true := by
  decide +kernel
def t68265 : CertTree := (.conflictDup 2 4 6 8)
theorem t68265_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,9,6,0,3,2] [] [] t68265 = true := by
  decide +kernel
def t68264 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68264_ok : checkTreeNode 12 85 10 [1,0,7,8,9,4,0,6,0,3,2] [] [] t68264 = true := by
  decide +kernel
def t68263 : CertTree := (.advance 0 2 t106150)
theorem t68263_ok : checkTreeNode 12 85 10 [1,9,7,8,0,4,0,6,0,3,2] [] [] t68263 = true := by
  dsimp only [t68263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106150_ok]
  decide +kernel
def t68262 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68262_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,0,6,0,3,2] [9] [] t68262 = true := by
  decide +kernel
def t68261 : CertTree := (.branch false t106145 [(3,t106146),(4,t106147),(6,t106148),(8,t106149)])
theorem t68261_ok : checkTreeNode 12 85 10 [1,8,7,0,0,4,0,6,0,3,2] [] [] t68261 = true := by
  dsimp only [t68261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106145_ok,t106146_ok,t106147_ok,t106148_ok,t106149_ok]
  decide +kernel
def t68260 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t68260_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,0,6,9,3,2] [] [] t68260 = true := by
  decide +kernel
def t68259 : CertTree := (.branch false t106140 [(2,t106141),(3,t106142),(4,t106143),(8,t106144)])
theorem t68259_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,9,6,0,3,2] [] [] t68259 = true := by
  dsimp only [t68259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106140_ok,t106141_ok,t106142_ok,t106143_ok,t106144_ok]
  decide +kernel
def t68258 : CertTree := (.branch false t106135 [(2,t106136),(3,t106137),(6,t106138),(8,t106139)])
theorem t68258_ok : checkTreeNode 12 85 10 [1,7,0,0,9,4,0,6,0,3,2] [] [] t68258 = true := by
  dsimp only [t68258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106135_ok,t106136_ok,t106137_ok,t106138_ok,t106139_ok]
  decide +kernel
def t68257 : CertTree := (.branch false t106130 [(2,t106131),(4,t106132),(6,t106133),(8,t106134)])
theorem t68257_ok : checkTreeNode 12 85 10 [1,7,0,9,0,4,0,6,0,3,2] [] [] t68257 = true := by
  dsimp only [t68257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106130_ok,t106131_ok,t106132_ok,t106133_ok,t106134_ok]
  decide +kernel
def t68256 : CertTree := (.branch false t106125 [(3,t106126),(4,t106127),(6,t106128),(8,t106129)])
theorem t68256_ok : checkTreeNode 12 85 10 [1,7,9,0,0,4,0,6,0,3,2] [] [] t68256 = true := by
  dsimp only [t68256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106125_ok,t106126_ok,t106127_ok,t106128_ok,t106129_ok]
  decide +kernel
def t68255 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t68255_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,0,6,0,3,2] [9] [] t68255 = true := by
  decide +kernel
def t68146 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68146_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,9,7,3,2] [] [] t68146 = true := by
  decide +kernel
def t68145 : CertTree := (.advance 8 10 t106099)
theorem t68145_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,9,0,7,3,2] [] [] t68145 = true := by
  dsimp only [t68145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106099_ok]
  decide +kernel
def t68144 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(833,p 0x99e39cc1ce50e1882),(833,p 0x39ce)] [])
theorem t68144_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,0,0,7,3,2] [] [] t68144 = true := by
  decide +kernel
def t68143 : CertTree := (.conflictDup 0 2 8 10)
theorem t68143_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,0,0,7,3,2] [] [] t68143 = true := by
  decide +kernel
def t68142 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t68142_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,0,7,3,2] [9] [] t68142 = true := by
  decide +kernel
def t68141 : CertTree := (.advance 8 10 t106098)
theorem t68141_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,0,0,7,3,2] [] [] t68141 = true := by
  dsimp only [t68141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106098_ok]
  decide +kernel
def t68140 : CertTree := (.conflictDup 5 7 8 10)
theorem t68140_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,8,7,9,3,2] [] [] t68140 = true := by
  decide +kernel
def t68139 : CertTree := (.conflictDup 3 5 6 8)
theorem t68139_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,8,7,0,3,2] [] [] t68139 = true := by
  decide +kernel
def t68138 : CertTree := (.conflictDup 2 4 6 8)
theorem t68138_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,8,7,0,3,2] [] [] t68138 = true := by
  decide +kernel
def t68137 : CertTree := (.advance 0 2 t106097)
theorem t68137_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,8,7,0,3,2] [] [] t68137 = true := by
  dsimp only [t68137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106097_ok]
  decide +kernel
def t68136 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68136_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,8,7,0,3,2] [9] [] t68136 = true := by
  decide +kernel
def t68135 : CertTree := (.conflictDup 3 5 8 11)
theorem t68135_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,7,9,3,2] [] [] t68135 = true := by
  decide +kernel
def t68134 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68134_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,9,7,0,3,2] [] [] t68134 = true := by
  decide +kernel
def t68133 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t68133_ok : checkTreeNode 12 85 10 [1,0,9,6,8,4,0,7,0,3,2] [] [] t68133 = true := by
  decide +kernel
def t68132 : CertTree := (.advance 0 2 t106096)
theorem t68132_ok : checkTreeNode 12 85 10 [1,9,0,6,8,4,0,7,0,3,2] [] [] t68132 = true := by
  dsimp only [t68132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106096_ok]
  decide +kernel
def t68131 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68131_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,7,0,3,2] [9] [] t68131 = true := by
  decide +kernel
def t68130 : CertTree := (.conflictDup 2 4 8 11)
theorem t68130_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,7,9,3,2] [] [] t68130 = true := by
  decide +kernel
def t68129 : CertTree := (.branch false t106092 [(1,t106093),(4,t106094),(8,t106095)])
theorem t68129_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,9,7,0,3,2] [] [] t68129 = true := by
  dsimp only [t68129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106092_ok,t106093_ok,t106094_ok,t106095_ok]
  decide +kernel
def t68128 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t68128_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,0,7,0,3,2] [] [] t68128 = true := by
  decide +kernel
def t68127 : CertTree := (.advance 0 2 t106091)
theorem t68127_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,0,7,0,3,2] [] [] t68127 = true := by
  dsimp only [t68127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106091_ok]
  decide +kernel
def t68126 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68126_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,7,0,3,2] [9] [] t68126 = true := by
  decide +kernel
def t68125 : CertTree := (.branch false t106086 [(2,t106087),(4,t106088),(6,t106089),(8,t106090)])
theorem t68125_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,0,7,0,3,2] [] [] t68125 = true := by
  dsimp only [t68125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106086_ok,t106087_ok,t106088_ok,t106089_ok,t106090_ok]
  decide +kernel
def t36657 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36657_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,6,8,3,2] [] [] t36657 = true := by
  decide +kernel
def t36656 : CertTree := (.branch false t68272 [(1,t68273),(3,t68274),(4,t68275),(8,t68276)])
theorem t36656_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,8,6,0,3,2] [] [] t36656 = true := by
  dsimp only [t36656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68272_ok,t68273_ok,t68274_ok,t68275_ok,t68276_ok]
  decide +kernel
def t36655 : CertTree := (.branch false t68267 [(1,t68268),(3,t68269),(6,t68270),(8,t68271)])
theorem t36655_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,0,6,0,3,2] [] [] t36655 = true := by
  dsimp only [t36655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68267_ok,t68268_ok,t68269_ok,t68270_ok,t68271_ok]
  decide +kernel
def t36654 : CertTree := (.branch false t68262 [(1,t68263),(4,t68264),(6,t68265),(8,t68266)])
theorem t36654_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,0,6,0,3,2] [] [] t36654 = true := by
  dsimp only [t36654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68262_ok,t68263_ok,t68264_ok,t68265_ok,t68266_ok]
  decide +kernel
def t36653 : CertTree := (.advance 0 2 t68261)
theorem t36653_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,0,6,0,3,2] [] [] t36653 = true := by
  dsimp only [t36653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68261_ok]
  decide +kernel
def t36652 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36652_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,6,0,3,2] [8] [] t36652 = true := by
  decide +kernel
def t36651 : CertTree := (.branch false t68255 [(2,t68256),(3,t68257),(4,t68258),(6,t68259),(8,t68260)])
theorem t36651_ok : checkTreeNode 12 85 9 [1,7,0,0,0,4,0,6,0,3,2] [] [] t36651 = true := by
  dsimp only [t36651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68255_ok,t68256_ok,t68257_ok,t68258_ok,t68259_ok,t68260_ok]
  decide +kernel
def t36600 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36600_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,8,7,3,2] [] [] t36600 = true := by
  decide +kernel
def t36599 : CertTree := (.conflictDup 5 7 8 11)
theorem t36599_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,0,7,3,2] [] [] t36599 = true := by
  decide +kernel
def t36598 : CertTree := (.conflictDup 4 6 8 11)
theorem t36598_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,0,7,3,2] [] [] t36598 = true := by
  decide +kernel
def t36597 : CertTree := (.branch false t68142 [(1,t68143),(4,t68144),(6,t68145),(7,t68146)])
theorem t36597_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,0,7,3,2] [] [] t36597 = true := by
  dsimp only [t36597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68142_ok,t68143_ok,t68144_ok,t68145_ok,t68146_ok]
  decide +kernel
def t36596 : CertTree := (.advance 0 2 t68141)
theorem t36596_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,0,7,3,2] [] [] t36596 = true := by
  dsimp only [t36596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68141_ok]
  decide +kernel
def t36595 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36595_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,0,7,3,2] [8] [] t36595 = true := by
  decide +kernel
def t36594 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36594_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,7,8,3,2] [] [] t36594 = true := by
  decide +kernel
def t36593 : CertTree := (.branch false t68136 [(1,t68137),(2,t68138),(4,t68139),(8,t68140)])
theorem t36593_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,7,0,3,2] [] [] t36593 = true := by
  dsimp only [t36593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68136_ok,t68137_ok,t68138_ok,t68139_ok,t68140_ok]
  decide +kernel
def t36592 : CertTree := (.branch false t68131 [(1,t68132),(2,t68133),(6,t68134),(8,t68135)])
theorem t36592_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,7,0,3,2] [] [] t36592 = true := by
  dsimp only [t36592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68131_ok,t68132_ok,t68133_ok,t68134_ok,t68135_ok]
  decide +kernel
def t36591 : CertTree := (.branch false t68126 [(1,t68127),(4,t68128),(6,t68129),(8,t68130)])
theorem t36591_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,7,0,3,2] [] [] t36591 = true := by
  dsimp only [t36591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68126_ok,t68127_ok,t68128_ok,t68129_ok,t68130_ok]
  decide +kernel
def t36590 : CertTree := (.advance 0 2 t68125)
theorem t36590_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,7,0,3,2] [] [] t36590 = true := by
  dsimp only [t36590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68125_ok]
  decide +kernel
def t36589 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36589_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,7,0,3,2] [8] [] t36589 = true := by
  decide +kernel
def t18525 : CertTree := (.branch false t36652 [(1,t36653),(3,t36654),(4,t36655),(6,t36656),(8,t36657)])
theorem t18525_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,0,6,0,3,2] [] [] t18525 = true := by
  dsimp only [t18525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36652_ok,t36653_ok,t36654_ok,t36655_ok,t36656_ok,t36657_ok]
  decide +kernel
def t18524 : CertTree := (.advance 0 2 t36651)
theorem t18524_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,0,6,0,3,2] [] [] t18524 = true := by
  dsimp only [t18524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36651_ok]
  decide +kernel
def t18523 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t18523_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,6,0,3,2] [7] [] t18523 = true := by
  decide +kernel
def t18508 : CertTree := (.branch false t36595 [(1,t36596),(2,t36597),(4,t36598),(6,t36599),(7,t36600)])
theorem t18508_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,0,7,3,2] [] [] t18508 = true := by
  dsimp only [t18508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36595_ok,t36596_ok,t36597_ok,t36598_ok,t36599_ok,t36600_ok]
  decide +kernel
def t18507 : CertTree := (.branch false t36589 [(1,t36590),(2,t36591),(4,t36592),(6,t36593),(8,t36594)])
theorem t18507_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,7,0,3,2] [] [] t18507 = true := by
  dsimp only [t18507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36589_ok,t36590_ok,t36591_ok,t36592_ok,t36593_ok,t36594_ok]
  decide +kernel
end Pure12L85
