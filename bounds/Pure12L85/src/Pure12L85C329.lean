import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t195327 : CertTree := (.conflictDup 5 7 8 10)
theorem t195327_ok : checkTreeNode 12 85 14 [1,9,5,0,8,3,13,7,12,4,2] [] [] t195327 = true := by
  decide +kernel
def t195326 : CertTree := (.conflictDup 2 4 8 11)
theorem t195326_ok : checkTreeNode 12 85 14 [1,9,5,13,8,3,0,7,12,4,2] [] [] t195326 = true := by
  decide +kernel
def t195325 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195325_ok : checkTreeNode 12 85 14 [1,9,5,0,8,3,0,7,12,4,2] [13] [] t195325 = true := by
  decide +kernel
def t195324 : CertTree := (.conflictDup 2 4 8 10)
theorem t195324_ok : checkTreeNode 12 85 14 [1,9,5,12,8,3,0,7,13,4,2] [] [] t195324 = true := by
  decide +kernel
def t195323 : CertTree := (.conflictDup 3 5 6 8)
theorem t195323_ok : checkTreeNode 12 85 14 [1,9,5,12,8,3,13,7,0,4,2] [] [] t195323 = true := by
  decide +kernel
def t195322 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195322_ok : checkTreeNode 12 85 14 [1,9,5,12,8,3,0,7,0,4,2] [13] [] t195322 = true := by
  decide +kernel
def t195321 : CertTree := (.conflictDup 0 3 8 10)
theorem t195321_ok : checkTreeNode 12 85 14 [1,11,5,9,0,3,7,8,13,4,2] [] [] t195321 = true := by
  decide +kernel
def t195320 : CertTree := (.conflictDup 1 3 4 6)
theorem t195320_ok : checkTreeNode 12 85 14 [1,11,5,9,13,3,7,8,0,4,2] [] [] t195320 = true := by
  decide +kernel
def t195319 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195319_ok : checkTreeNode 12 85 14 [1,11,5,9,0,3,7,8,0,4,2] [13] [] t195319 = true := by
  decide +kernel
def t174476 : CertTree := (.branch false t195325 [(3,t195326),(6,t195327)])
theorem t174476_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,0,7,12,4,2] [] [] t174476 = true := by
  dsimp only [t174476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195325_ok,t195326_ok,t195327_ok]
  decide +kernel
def t174475 : CertTree := (.conflictDup 0 3 5 7)
theorem t174475_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,12,7,0,4,2] [] [] t174475 = true := by
  decide +kernel
def t174474 : CertTree := (.branch false t195322 [(6,t195323),(8,t195324)])
theorem t174474_ok : checkTreeNode 12 85 13 [1,9,5,12,8,3,0,7,0,4,2] [] [] t174474 = true := by
  dsimp only [t174474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195322_ok,t195323_ok,t195324_ok]
  decide +kernel
def t174473 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174473_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,0,7,0,4,2] [12] [] t174473 = true := by
  decide +kernel
def t174472 : CertTree := (.branch false t195319 [(4,t195320),(8,t195321)])
theorem t174472_ok : checkTreeNode 12 85 13 [1,11,5,9,0,3,7,8,0,4,2] [] [] t174472 = true := by
  dsimp only [t174472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195319_ok,t195320_ok,t195321_ok]
  decide +kernel
def t174471 : CertTree := (.dual 10000 [(1111,p 0xf1883122082),(1667,p 0xa1082)] [])
theorem t174471_ok : checkTreeNode 12 85 13 [1,0,5,0,8,3,7,12,9,4,2] [] [] t174471 = true := by
  decide +kernel
def t174470 : CertTree := (.dual 5000 [(326,p 0x5cb41c5a0c25051a3082),(435,p 0x21080e1882)] [])
theorem t174470_ok : checkTreeNode 12 85 13 [1,0,5,12,8,3,7,0,9,4,2] [] [] t174470 = true := by
  decide +kernel
def t174469 : CertTree := (.conflictDup 0 2 8 10)
theorem t174469_ok : checkTreeNode 12 85 13 [1,12,5,0,8,3,7,0,9,4,2] [] [] t174469 = true := by
  decide +kernel
def t174468 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t174468_ok : checkTreeNode 12 85 13 [1,0,5,0,8,3,7,0,9,4,2] [12] [] t174468 = true := by
  decide +kernel
def t174467 : CertTree := (.conflictDup 4 7 8 11)
theorem t174467_ok : checkTreeNode 12 85 13 [1,0,5,0,8,3,7,9,12,4,2] [] [] t174467 = true := by
  decide +kernel
def t174466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t174466_ok : checkTreeNode 12 85 13 [1,0,5,12,8,3,7,9,0,4,2] [] [] t174466 = true := by
  decide +kernel
def t174465 : CertTree := (.conflictDup 0 3 4 7)
theorem t174465_ok : checkTreeNode 12 85 13 [1,12,5,0,8,3,7,9,0,4,2] [] [] t174465 = true := by
  decide +kernel
def t174464 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t174464_ok : checkTreeNode 12 85 13 [1,0,5,0,8,3,7,9,0,4,2] [12] [] t174464 = true := by
  decide +kernel
def t174463 : CertTree := (.dual 10000 [(1111,p 0xf1883122082),(1667,p 0xa1082)] [])
theorem t174463_ok : checkTreeNode 12 85 13 [1,0,5,0,7,3,8,12,9,4,2] [] [] t174463 = true := by
  decide +kernel
def t174462 : CertTree := (.dual 4 [(1,p 0x26420e21060e1882)] [])
theorem t174462_ok : checkTreeNode 12 85 13 [1,0,5,12,7,3,8,0,9,4,2] [] [] t174462 = true := by
  decide +kernel
def t174461 : CertTree := (.conflictDup 0 2 8 10)
theorem t174461_ok : checkTreeNode 12 85 13 [1,12,5,0,7,3,8,0,9,4,2] [] [] t174461 = true := by
  decide +kernel
def t174460 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t174460_ok : checkTreeNode 12 85 13 [1,0,5,0,7,3,8,0,9,4,2] [12] [] t174460 = true := by
  decide +kernel
def t174459 : CertTree := (.conflictDup 4 7 8 11)
theorem t174459_ok : checkTreeNode 12 85 13 [1,0,5,0,7,3,8,9,12,4,2] [] [] t174459 = true := by
  decide +kernel
def t174458 : CertTree := (.conflictDup 2 4 6 8)
theorem t174458_ok : checkTreeNode 12 85 13 [1,0,5,12,7,3,8,9,0,4,2] [] [] t174458 = true := by
  decide +kernel
def t174457 : CertTree := (.conflictDup 1 3 6 8)
theorem t174457_ok : checkTreeNode 12 85 13 [1,12,5,0,7,3,8,9,0,4,2] [] [] t174457 = true := by
  decide +kernel
def t174456 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t174456_ok : checkTreeNode 12 85 13 [1,0,5,0,7,3,8,9,0,4,2] [12] [] t174456 = true := by
  decide +kernel
def t174455 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174455_ok : checkTreeNode 12 85 13 [1,8,5,0,7,3,0,11,12,4,2] [] [] t174455 = true := by
  decide +kernel
def t174454 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t174454_ok : checkTreeNode 12 85 13 [1,8,5,0,7,3,12,11,0,4,2] [] [] t174454 = true := by
  decide +kernel
def t174453 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t174453_ok : checkTreeNode 12 85 13 [1,8,5,12,7,3,0,11,0,4,2] [] [] t174453 = true := by
  decide +kernel
def t174452 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174452_ok : checkTreeNode 12 85 13 [1,8,5,0,7,3,0,11,0,4,2] [12] [] t174452 = true := by
  decide +kernel
def t140678 : CertTree := (.branch false t174473 [(3,t174474),(6,t174475),(8,t174476)])
theorem t140678_ok : checkTreeNode 12 85 12 [1,9,5,0,8,3,0,7,0,4,2] [] [] t140678 = true := by
  dsimp only [t140678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174473_ok,t174474_ok,t174475_ok,t174476_ok]
  decide +kernel
def t140677 : CertTree := (.conflictDup 0 3 8 10)
theorem t140677_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,0,7,11,4,2] [] [] t140677 = true := by
  decide +kernel
def t140676 : CertTree := (.conflictDup 1 3 5 7)
theorem t140676_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,11,7,0,4,2] [] [] t140676 = true := by
  decide +kernel
def t140675 : CertTree := (.conflictDup 1 3 4 6)
theorem t140675_ok : checkTreeNode 12 85 12 [1,9,5,8,11,3,0,7,0,4,2] [] [] t140675 = true := by
  decide +kernel
def t140674 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140674_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,0,7,0,4,2] [11] [] t140674 = true := by
  decide +kernel
def t140673 : CertTree := (.conflictDup 2 4 8 10)
theorem t140673_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,0,7,11,4,2] [] [] t140673 = true := by
  decide +kernel
def t140672 : CertTree := (.conflictDup 0 3 5 7)
theorem t140672_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,11,7,0,4,2] [] [] t140672 = true := by
  decide +kernel
def t140671 : CertTree := (.conflictDup 0 3 4 6)
theorem t140671_ok : checkTreeNode 12 85 12 [1,8,5,10,11,3,0,7,0,4,2] [] [] t140671 = true := by
  decide +kernel
def t140670 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140670_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,0,7,0,4,2] [11] [] t140670 = true := by
  decide +kernel
def t140669 : CertTree := (.conflictDup 6 8 8 10)
theorem t140669_ok : checkTreeNode 12 85 12 [1,0,5,0,9,3,7,8,11,4,2] [] [] t140669 = true := by
  decide +kernel
def t140668 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t140668_ok : checkTreeNode 12 85 12 [1,0,5,11,9,3,7,8,0,4,2] [] [] t140668 = true := by
  decide +kernel
def t140667 : CertTree := (.conflictDup 0 2 4 6)
theorem t140667_ok : checkTreeNode 12 85 12 [1,11,5,0,9,3,7,8,0,4,2] [] [] t140667 = true := by
  decide +kernel
def t140666 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t140666_ok : checkTreeNode 12 85 12 [1,0,5,0,9,3,7,8,0,4,2] [11] [] t140666 = true := by
  decide +kernel
def t140665 : CertTree := (.conflictDup 6 8 8 10)
theorem t140665_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,7,8,11,4,2] [] [] t140665 = true := by
  decide +kernel
def t140664 : CertTree := (.conflictDup 2 4 4 6)
theorem t140664_ok : checkTreeNode 12 85 12 [1,0,5,9,11,3,7,8,0,4,2] [] [] t140664 = true := by
  decide +kernel
def t140663 : CertTree := (.advance 0 2 t174472)
theorem t140663_ok : checkTreeNode 12 85 12 [1,11,5,9,0,3,7,8,0,4,2] [] [] t140663 = true := by
  dsimp only [t140663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174472_ok]
  decide +kernel
def t140662 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140662_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,7,8,0,4,2] [11] [] t140662 = true := by
  decide +kernel
def t140661 : CertTree := (.branch false t174468 [(1,t174469),(3,t174470),(7,t174471)])
theorem t140661_ok : checkTreeNode 12 85 12 [1,0,5,0,8,3,7,0,9,4,2] [] [] t140661 = true := by
  dsimp only [t140661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174468_ok,t174469_ok,t174470_ok,t174471_ok]
  decide +kernel
def t140660 : CertTree := (.branch false t174464 [(1,t174465),(3,t174466),(8,t174467)])
theorem t140660_ok : checkTreeNode 12 85 12 [1,0,5,0,8,3,7,9,0,4,2] [] [] t140660 = true := by
  dsimp only [t140660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174464_ok,t174465_ok,t174466_ok,t174467_ok]
  decide +kernel
def t140659 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t140659_ok : checkTreeNode 12 85 12 [1,0,5,8,0,3,7,9,11,4,2] [] [] t140659 = true := by
  decide +kernel
def t140658 : CertTree := (.conflictDup 3 5 5 8)
theorem t140658_ok : checkTreeNode 12 85 12 [1,0,5,8,11,3,7,9,0,4,2] [] [] t140658 = true := by
  decide +kernel
def t140657 : CertTree := (.conflictDup 1 3 6 8)
theorem t140657_ok : checkTreeNode 12 85 12 [1,11,5,8,0,3,7,9,0,4,2] [] [] t140657 = true := by
  decide +kernel
def t140656 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140656_ok : checkTreeNode 12 85 12 [1,0,5,8,0,3,7,9,0,4,2] [11] [] t140656 = true := by
  decide +kernel
def t140655 : CertTree := (.conflictDup 5 7 8 11)
theorem t140655_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,11,9,8,4,2] [] [] t140655 = true := by
  decide +kernel
def t140654 : CertTree := (.conflictDup 2 5 7 11)
theorem t140654_ok : checkTreeNode 12 85 12 [1,0,5,11,7,3,0,9,8,4,2] [] [] t140654 = true := by
  decide +kernel
def t140653 : CertTree := (.conflictDup 0 2 8 10)
theorem t140653_ok : checkTreeNode 12 85 12 [1,11,5,0,7,3,0,9,8,4,2] [] [] t140653 = true := by
  decide +kernel
def t140652 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140652_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,0,9,8,4,2] [11] [] t140652 = true := by
  decide +kernel
def t140651 : CertTree := (.conflictDup 4 7 7 10)
theorem t140651_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,11,8,9,4,2] [] [] t140651 = true := by
  decide +kernel
def t140650 : CertTree := (.conflictDup 2 5 7 11)
theorem t140650_ok : checkTreeNode 12 85 12 [1,0,5,11,7,3,0,8,9,4,2] [] [] t140650 = true := by
  decide +kernel
def t140649 : CertTree := (.conflictDup 0 3 7 9)
theorem t140649_ok : checkTreeNode 12 85 12 [1,11,5,0,7,3,0,8,9,4,2] [] [] t140649 = true := by
  decide +kernel
def t140648 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140648_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,0,8,9,4,2] [11] [] t140648 = true := by
  decide +kernel
def t140647 : CertTree := (.conflictDup 6 8 8 11)
theorem t140647_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,9,8,11,4,2] [] [] t140647 = true := by
  decide +kernel
def t140646 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t140646_ok : checkTreeNode 12 85 12 [1,0,5,11,7,3,9,8,0,4,2] [] [] t140646 = true := by
  decide +kernel
def t140645 : CertTree := (.conflictDup 0 3 6 8)
theorem t140645_ok : checkTreeNode 12 85 12 [1,11,5,0,7,3,9,8,0,4,2] [] [] t140645 = true := by
  decide +kernel
def t140644 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t140644_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,9,8,0,4,2] [11] [] t140644 = true := by
  decide +kernel
def t140643 : CertTree := (.branch false t174460 [(1,t174461),(3,t174462),(7,t174463)])
theorem t140643_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,8,0,9,4,2] [] [] t140643 = true := by
  dsimp only [t140643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174460_ok,t174461_ok,t174462_ok,t174463_ok]
  decide +kernel
def t140642 : CertTree := (.branch false t174456 [(1,t174457),(3,t174458),(8,t174459)])
theorem t140642_ok : checkTreeNode 12 85 12 [1,0,5,0,7,3,8,9,0,4,2] [] [] t140642 = true := by
  dsimp only [t140642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174456_ok,t174457_ok,t174458_ok,t174459_ok]
  decide +kernel
def t140641 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t140641_ok : checkTreeNode 12 85 12 [1,8,5,0,7,3,0,0,11,4,2] [] [] t140641 = true := by
  decide +kernel
def t140640 : CertTree := (.branch false t174452 [(3,t174453),(6,t174454),(8,t174455)])
theorem t140640_ok : checkTreeNode 12 85 12 [1,8,5,0,7,3,0,11,0,4,2] [] [] t140640 = true := by
  dsimp only [t140640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174452_ok,t174453_ok,t174454_ok,t174455_ok]
  decide +kernel
def t140639 : CertTree := (.conflictDup 0 3 5 7)
theorem t140639_ok : checkTreeNode 12 85 12 [1,8,5,0,7,3,11,0,0,4,2] [] [] t140639 = true := by
  decide +kernel
def t140638 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t140638_ok : checkTreeNode 12 85 12 [1,8,5,11,7,3,0,0,0,4,2] [] [] t140638 = true := by
  decide +kernel
def t140637 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t140637_ok : checkTreeNode 12 85 12 [1,8,5,0,7,3,0,0,0,4,2] [11] [] t140637 = true := by
  decide +kernel
def t140636 : CertTree := (.conflictDup 0 3 8 10)
theorem t140636_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,0,8,11,4,2] [] [] t140636 = true := by
  decide +kernel
def t140635 : CertTree := (.conflictDup 0 4 5 8)
theorem t140635_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,11,8,0,4,2] [] [] t140635 = true := by
  decide +kernel
def t140634 : CertTree := (.conflictDup 1 3 4 6)
theorem t140634_ok : checkTreeNode 12 85 12 [1,9,5,7,11,3,0,8,0,4,2] [] [] t140634 = true := by
  decide +kernel
def t140633 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140633_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,0,8,0,4,2] [11] [] t140633 = true := by
  decide +kernel
def t140632 : CertTree := (.conflictDup 2 4 8 10)
theorem t140632_ok : checkTreeNode 12 85 12 [1,7,5,10,0,3,0,9,11,4,2] [] [] t140632 = true := by
  decide +kernel
def t140631 : CertTree := (.conflictDup 0 4 5 8)
theorem t140631_ok : checkTreeNode 12 85 12 [1,7,5,10,0,3,11,9,0,4,2] [] [] t140631 = true := by
  decide +kernel
def t140630 : CertTree := (.dual 1 [(1,p 0x94a439ce)] [])
theorem t140630_ok : checkTreeNode 12 85 12 [1,7,5,10,11,3,0,9,0,4,2] [] [] t140630 = true := by
  decide +kernel
def t140629 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140629_ok : checkTreeNode 12 85 12 [1,7,5,10,0,3,0,9,0,4,2] [11] [] t140629 = true := by
  decide +kernel
def t140628 : CertTree := (.conflictDup 1 4 7 9)
theorem t140628_ok : checkTreeNode 12 85 12 [1,7,5,9,0,3,0,10,11,4,2] [] [] t140628 = true := by
  decide +kernel
def t140627 : CertTree := (.conflictDup 1 4 6 8)
theorem t140627_ok : checkTreeNode 12 85 12 [1,7,5,9,0,3,11,10,0,4,2] [] [] t140627 = true := by
  decide +kernel
def t140626 : CertTree := (.conflictDup 2 4 4 6)
theorem t140626_ok : checkTreeNode 12 85 12 [1,7,5,9,11,3,0,10,0,4,2] [] [] t140626 = true := by
  decide +kernel
def t140625 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140625_ok : checkTreeNode 12 85 12 [1,7,5,9,0,3,0,10,0,4,2] [11] [] t140625 = true := by
  decide +kernel
def t101833 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t101833_ok : checkTreeNode 12 85 11 [1,0,5,0,9,3,8,7,10,4,2] [] [] t101833 = true := by
  decide +kernel
def t101832 : CertTree := (.conflictDup 2 4 6 8)
theorem t101832_ok : checkTreeNode 12 85 11 [1,0,5,10,9,3,8,7,0,4,2] [] [] t101832 = true := by
  decide +kernel
def t101831 : CertTree := (.conflictDup 1 3 6 8)
theorem t101831_ok : checkTreeNode 12 85 11 [1,10,5,0,9,3,8,7,0,4,2] [] [] t101831 = true := by
  decide +kernel
def t101830 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t101830_ok : checkTreeNode 12 85 11 [1,0,5,0,9,3,8,7,0,4,2] [10] [] t101830 = true := by
  decide +kernel
def t101829 : CertTree := (.conflictDup 2 4 8 10)
theorem t101829_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,8,7,10,4,2] [] [] t101829 = true := by
  decide +kernel
def t101828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t101828_ok : checkTreeNode 12 85 11 [1,0,5,9,10,3,8,7,0,4,2] [] [] t101828 = true := by
  decide +kernel
def t101827 : CertTree := (.conflictDup 1 3 6 8)
theorem t101827_ok : checkTreeNode 12 85 11 [1,10,5,9,0,3,8,7,0,4,2] [] [] t101827 = true := by
  decide +kernel
def t101826 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101826_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,8,7,0,4,2] [10] [] t101826 = true := by
  decide +kernel
def t101825 : CertTree := (.conflictDup 6 8 8 11)
theorem t101825_ok : checkTreeNode 12 85 11 [1,0,5,0,8,3,9,7,10,4,2] [] [] t101825 = true := by
  decide +kernel
def t101824 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t101824_ok : checkTreeNode 12 85 11 [1,0,5,10,8,3,9,7,0,4,2] [] [] t101824 = true := by
  decide +kernel
def t101823 : CertTree := (.conflictDup 0 3 6 8)
theorem t101823_ok : checkTreeNode 12 85 11 [1,10,5,0,8,3,9,7,0,4,2] [] [] t101823 = true := by
  decide +kernel
def t101822 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t101822_ok : checkTreeNode 12 85 11 [1,0,5,0,8,3,9,7,0,4,2] [10] [] t101822 = true := by
  decide +kernel
def t101821 : CertTree := (.advance 4 6 t140678)
theorem t101821_ok : checkTreeNode 12 85 11 [1,9,5,0,8,3,0,7,0,4,2] [] [] t101821 = true := by
  dsimp only [t101821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140678_ok]
  decide +kernel
def t101820 : CertTree := (.conflictDup 6 8 8 11)
theorem t101820_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,9,7,10,4,2] [] [] t101820 = true := by
  decide +kernel
def t101819 : CertTree := (.conflictDup 2 4 4 6)
theorem t101819_ok : checkTreeNode 12 85 11 [1,0,5,8,10,3,9,7,0,4,2] [] [] t101819 = true := by
  decide +kernel
def t101818 : CertTree := (.conflictDup 0 3 6 8)
theorem t101818_ok : checkTreeNode 12 85 11 [1,10,5,8,0,3,9,7,0,4,2] [] [] t101818 = true := by
  decide +kernel
def t101817 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101817_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,9,7,0,4,2] [10] [] t101817 = true := by
  decide +kernel
def t101816 : CertTree := (.branch false t140674 [(4,t140675),(6,t140676),(8,t140677)])
theorem t101816_ok : checkTreeNode 12 85 11 [1,9,5,8,0,3,0,7,0,4,2] [] [] t101816 = true := by
  dsimp only [t101816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140674_ok,t140675_ok,t140676_ok,t140677_ok]
  decide +kernel
def t101815 : CertTree := (.conflictDup 0 3 8 10)
theorem t101815_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,0,7,10,4,2] [] [] t101815 = true := by
  decide +kernel
def t101814 : CertTree := (.conflictDup 1 3 5 7)
theorem t101814_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,10,7,0,4,2] [] [] t101814 = true := by
  decide +kernel
def t101813 : CertTree := (.conflictDup 1 3 4 6)
theorem t101813_ok : checkTreeNode 12 85 11 [1,8,5,0,10,3,0,7,0,4,2] [] [] t101813 = true := by
  decide +kernel
def t101812 : CertTree := (.branch false t140670 [(4,t140671),(6,t140672),(8,t140673)])
theorem t101812_ok : checkTreeNode 12 85 11 [1,8,5,10,0,3,0,7,0,4,2] [] [] t101812 = true := by
  dsimp only [t101812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140670_ok,t140671_ok,t140672_ok,t140673_ok]
  decide +kernel
def t101811 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101811_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,0,7,0,4,2] [10] [] t101811 = true := by
  decide +kernel
def t101810 : CertTree := (.branch false t140666 [(1,t140667),(3,t140668),(8,t140669)])
theorem t101810_ok : checkTreeNode 12 85 11 [1,0,5,0,9,3,7,8,0,4,2] [] [] t101810 = true := by
  dsimp only [t101810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140666_ok,t140667_ok,t140668_ok,t140669_ok]
  decide +kernel
def t101809 : CertTree := (.branch false t140662 [(1,t140663),(4,t140664),(8,t140665)])
theorem t101809_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,7,8,0,4,2] [] [] t101809 = true := by
  dsimp only [t101809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140662_ok,t140663_ok,t140664_ok,t140665_ok]
  decide +kernel
def t101808 : CertTree := (.advance 4 6 t140661)
theorem t101808_ok : checkTreeNode 12 85 11 [1,0,5,0,8,3,7,0,9,4,2] [] [] t101808 = true := by
  dsimp only [t101808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140661_ok]
  decide +kernel
def t101807 : CertTree := (.advance 4 6 t140660)
theorem t101807_ok : checkTreeNode 12 85 11 [1,0,5,0,8,3,7,9,0,4,2] [] [] t101807 = true := by
  dsimp only [t101807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140660_ok]
  decide +kernel
def t101806 : CertTree := (.branch false t140656 [(1,t140657),(4,t140658),(8,t140659)])
theorem t101806_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,7,9,0,4,2] [] [] t101806 = true := by
  dsimp only [t101806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140656_ok,t140657_ok,t140658_ok,t140659_ok]
  decide +kernel
def t101805 : CertTree := (.branch false t140652 [(1,t140653),(3,t140654),(6,t140655)])
theorem t101805_ok : checkTreeNode 12 85 11 [1,0,5,0,7,3,0,9,8,4,2] [] [] t101805 = true := by
  dsimp only [t101805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140652_ok,t140653_ok,t140654_ok,t140655_ok]
  decide +kernel
def t101804 : CertTree := (.branch false t140648 [(1,t140649),(3,t140650),(6,t140651)])
theorem t101804_ok : checkTreeNode 12 85 11 [1,0,5,0,7,3,0,8,9,4,2] [] [] t101804 = true := by
  dsimp only [t101804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140648_ok,t140649_ok,t140650_ok,t140651_ok]
  decide +kernel
def t101803 : CertTree := (.branch false t140644 [(1,t140645),(3,t140646),(8,t140647)])
theorem t101803_ok : checkTreeNode 12 85 11 [1,0,5,0,7,3,9,8,0,4,2] [] [] t101803 = true := by
  dsimp only [t101803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140644_ok,t140645_ok,t140646_ok,t140647_ok]
  decide +kernel
def t101802 : CertTree := (.advance 5 7 t140643)
theorem t101802_ok : checkTreeNode 12 85 11 [1,0,5,0,7,3,8,0,9,4,2] [] [] t101802 = true := by
  dsimp only [t101802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140643_ok]
  decide +kernel
def t101801 : CertTree := (.advance 5 7 t140642)
theorem t101801_ok : checkTreeNode 12 85 11 [1,0,5,0,7,3,8,9,0,4,2] [] [] t101801 = true := by
  dsimp only [t101801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140642_ok]
  decide +kernel
def t101800 : CertTree := (.branch false t140637 [(3,t140638),(6,t140639),(7,t140640),(8,t140641)])
theorem t101800_ok : checkTreeNode 12 85 11 [1,8,5,0,7,3,0,0,0,4,2] [] [] t101800 = true := by
  dsimp only [t101800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140637_ok,t140638_ok,t140639_ok,t140640_ok,t140641_ok]
  decide +kernel
def t101799 : CertTree := (.branch false t140633 [(4,t140634),(6,t140635),(8,t140636)])
theorem t101799_ok : checkTreeNode 12 85 11 [1,9,5,7,0,3,0,8,0,4,2] [] [] t101799 = true := by
  dsimp only [t101799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140633_ok,t140634_ok,t140635_ok,t140636_ok]
  decide +kernel
def t101798 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101798_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,10,9,4,2] [] [] t101798 = true := by
  decide +kernel
def t101797 : CertTree := (.conflictDup 4 6 8 10)
theorem t101797_ok : checkTreeNode 12 85 11 [1,0,5,7,10,3,8,0,9,4,2] [] [] t101797 = true := by
  decide +kernel
def t101796 : CertTree := (.conflictDup 1 3 8 11)
theorem t101796_ok : checkTreeNode 12 85 11 [1,10,5,7,0,3,8,0,9,4,2] [] [] t101796 = true := by
  decide +kernel
def t101795 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101795_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,0,9,4,2] [10] [] t101795 = true := by
  decide +kernel
def t101794 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101794_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,9,10,4,2] [] [] t101794 = true := by
  decide +kernel
def t101793 : CertTree := (.conflictDup 3 5 6 8)
theorem t101793_ok : checkTreeNode 12 85 11 [1,0,5,7,10,3,8,9,0,4,2] [] [] t101793 = true := by
  decide +kernel
def t101792 : CertTree := (.conflictDup 0 2 5 7)
theorem t101792_ok : checkTreeNode 12 85 11 [1,10,5,7,0,3,8,9,0,4,2] [] [] t101792 = true := by
  decide +kernel
def t101791 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101791_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,9,0,4,2] [10] [] t101791 = true := by
  decide +kernel
def t101790 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t101790_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,0,9,10,4,2] [] [] t101790 = true := by
  decide +kernel
def t101789 : CertTree := (.conflictDup 0 3 5 7)
theorem t101789_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,10,9,0,4,2] [] [] t101789 = true := by
  decide +kernel
def t101788 : CertTree := (.conflictDup 0 3 4 6)
theorem t101788_ok : checkTreeNode 12 85 11 [1,7,5,0,10,3,0,9,0,4,2] [] [] t101788 = true := by
  decide +kernel
def t101787 : CertTree := (.branch false t140629 [(4,t140630),(6,t140631),(8,t140632)])
theorem t101787_ok : checkTreeNode 12 85 11 [1,7,5,10,0,3,0,9,0,4,2] [] [] t101787 = true := by
  dsimp only [t101787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140629_ok,t140630_ok,t140631_ok,t140632_ok]
  decide +kernel
def t101786 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101786_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,0,9,0,4,2] [10] [] t101786 = true := by
  decide +kernel
def t101785 : CertTree := (.conflictDup 2 4 8 10)
theorem t101785_ok : checkTreeNode 12 85 11 [1,7,5,9,0,3,0,0,10,4,2] [] [] t101785 = true := by
  decide +kernel
def t101784 : CertTree := (.branch false t140625 [(4,t140626),(6,t140627),(8,t140628)])
theorem t101784_ok : checkTreeNode 12 85 11 [1,7,5,9,0,3,0,10,0,4,2] [] [] t101784 = true := by
  dsimp only [t101784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140625_ok,t140626_ok,t140627_ok,t140628_ok]
  decide +kernel
def t101783 : CertTree := (.conflictDup 0 3 5 7)
theorem t101783_ok : checkTreeNode 12 85 11 [1,7,5,9,0,3,10,0,0,4,2] [] [] t101783 = true := by
  decide +kernel
def t101782 : CertTree := (.conflictDup 0 3 4 6)
theorem t101782_ok : checkTreeNode 12 85 11 [1,7,5,9,10,3,0,0,0,4,2] [] [] t101782 = true := by
  decide +kernel
def t101781 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t101781_ok : checkTreeNode 12 85 11 [1,7,5,9,0,3,0,0,0,4,2] [10] [] t101781 = true := by
  decide +kernel
def t63874 : CertTree := (.conflictDup 6 8 8 11)
theorem t63874_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,8,7,9,4,2] [] [] t63874 = true := by
  decide +kernel
def t63873 : CertTree := (.branch false t101830 [(1,t101831),(3,t101832),(8,t101833)])
theorem t63873_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,8,7,0,4,2] [] [] t63873 = true := by
  dsimp only [t63873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101830_ok,t101831_ok,t101832_ok,t101833_ok]
  decide +kernel
def t63872 : CertTree := (.branch false t101826 [(1,t101827),(4,t101828),(8,t101829)])
theorem t63872_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,8,7,0,4,2] [] [] t63872 = true := by
  dsimp only [t63872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101826_ok,t101827_ok,t101828_ok,t101829_ok]
  decide +kernel
def t63871 : CertTree := (.conflictDup 0 3 6 8)
theorem t63871_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,8,7,0,4,2] [] [] t63871 = true := by
  decide +kernel
def t63870 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63870_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,8,7,0,4,2] [9] [] t63870 = true := by
  decide +kernel
def t63869 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t63869_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,0,7,9,4,2] [] [] t63869 = true := by
  decide +kernel
def t63868 : CertTree := (.branch false t101822 [(1,t101823),(3,t101824),(8,t101825)])
theorem t63868_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,9,7,0,4,2] [] [] t63868 = true := by
  dsimp only [t63868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101822_ok,t101823_ok,t101824_ok,t101825_ok]
  decide +kernel
def t63867 : CertTree := (.dual 6 [(1,p 0x172d282241cc1ce5122082)] [])
theorem t63867_ok : checkTreeNode 12 85 10 [1,0,5,9,8,3,0,7,0,4,2] [] [] t63867 = true := by
  decide +kernel
def t63866 : CertTree := (.advance 0 2 t101821)
theorem t63866_ok : checkTreeNode 12 85 10 [1,9,5,0,8,3,0,7,0,4,2] [] [] t63866 = true := by
  dsimp only [t63866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101821_ok]
  decide +kernel
def t63865 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63865_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,0,7,0,4,2] [9] [] t63865 = true := by
  decide +kernel
def t63864 : CertTree := (.conflictDup 2 4 8 10)
theorem t63864_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,0,7,9,4,2] [] [] t63864 = true := by
  decide +kernel
def t63863 : CertTree := (.branch false t101817 [(1,t101818),(4,t101819),(8,t101820)])
theorem t63863_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,9,7,0,4,2] [] [] t63863 = true := by
  dsimp only [t63863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101817_ok,t101818_ok,t101819_ok,t101820_ok]
  decide +kernel
def t63862 : CertTree := (.dual 6 [(1,p 0x172d282241cc1ce5122082)] [])
theorem t63862_ok : checkTreeNode 12 85 10 [1,0,5,8,9,3,0,7,0,4,2] [] [] t63862 = true := by
  decide +kernel
def t63861 : CertTree := (.advance 0 2 t101816)
theorem t63861_ok : checkTreeNode 12 85 10 [1,9,5,8,0,3,0,7,0,4,2] [] [] t63861 = true := by
  dsimp only [t63861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101816_ok]
  decide +kernel
def t63860 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63860_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,0,7,0,4,2] [9] [] t63860 = true := by
  decide +kernel
def t63859 : CertTree := (.branch false t101811 [(3,t101812),(4,t101813),(6,t101814),(8,t101815)])
theorem t63859_ok : checkTreeNode 12 85 10 [1,8,5,0,0,3,0,7,0,4,2] [] [] t63859 = true := by
  dsimp only [t63859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101811_ok,t101812_ok,t101813_ok,t101814_ok,t101815_ok]
  decide +kernel
def t63858 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t63858_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,9,8,4,2] [] [] t63858 = true := by
  decide +kernel
def t63857 : CertTree := (.conflictDup 4 6 8 10)
theorem t63857_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,7,0,8,4,2] [] [] t63857 = true := by
  decide +kernel
def t63856 : CertTree := (.conflictDup 2 4 8 11)
theorem t63856_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,7,0,8,4,2] [] [] t63856 = true := by
  decide +kernel
def t63855 : CertTree := (.conflictDup 1 3 8 11)
theorem t63855_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,7,0,8,4,2] [] [] t63855 = true := by
  decide +kernel
def t63854 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t63854_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,0,8,4,2] [9] [] t63854 = true := by
  decide +kernel
def t63853 : CertTree := (.conflictDup 6 8 8 11)
theorem t63853_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,8,9,4,2] [] [] t63853 = true := by
  decide +kernel
def t63852 : CertTree := (.advance 5 7 t101810)
theorem t63852_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,7,8,0,4,2] [] [] t63852 = true := by
  dsimp only [t63852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101810_ok]
  decide +kernel
def t63851 : CertTree := (.advance 5 7 t101809)
theorem t63851_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,7,8,0,4,2] [] [] t63851 = true := by
  dsimp only [t63851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101809_ok]
  decide +kernel
def t63850 : CertTree := (.conflictDup 0 3 6 8)
theorem t63850_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,7,8,0,4,2] [] [] t63850 = true := by
  decide +kernel
def t63849 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63849_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,8,0,4,2] [9] [] t63849 = true := by
  decide +kernel
def t63848 : CertTree := (.advance 5 7 t101808)
theorem t63848_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,7,0,9,4,2] [] [] t63848 = true := by
  dsimp only [t63848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101808_ok]
  decide +kernel
def t63847 : CertTree := (.advance 5 7 t101807)
theorem t63847_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,7,9,0,4,2] [] [] t63847 = true := by
  dsimp only [t63847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101807_ok]
  decide +kernel
def t63846 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63846_ok : checkTreeNode 12 85 10 [1,0,5,9,8,3,7,0,0,4,2] [] [] t63846 = true := by
  decide +kernel
def t63845 : CertTree := (.conflictDup 0 2 5 7)
theorem t63845_ok : checkTreeNode 12 85 10 [1,9,5,0,8,3,7,0,0,4,2] [] [] t63845 = true := by
  decide +kernel
def t63844 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t63844_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,7,0,0,4,2] [9] [] t63844 = true := by
  decide +kernel
def t63843 : CertTree := (.conflictDup 2 4 8 10)
theorem t63843_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,0,9,4,2] [] [] t63843 = true := by
  decide +kernel
def t63842 : CertTree := (.advance 5 7 t101806)
theorem t63842_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,9,0,4,2] [] [] t63842 = true := by
  dsimp only [t63842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101806_ok]
  decide +kernel
def t63841 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63841_ok : checkTreeNode 12 85 10 [1,0,5,8,9,3,7,0,0,4,2] [] [] t63841 = true := by
  decide +kernel
def t63840 : CertTree := (.conflictDup 0 2 5 7)
theorem t63840_ok : checkTreeNode 12 85 10 [1,9,5,8,0,3,7,0,0,4,2] [] [] t63840 = true := by
  decide +kernel
def t63839 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63839_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,0,0,4,2] [9] [] t63839 = true := by
  decide +kernel
def t63838 : CertTree := (.advance 4 6 t101805)
theorem t63838_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,9,8,4,2] [] [] t63838 = true := by
  dsimp only [t63838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101805_ok]
  decide +kernel
def t63837 : CertTree := (.conflictDup 5 7 8 10)
theorem t63837_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,9,0,8,4,2] [] [] t63837 = true := by
  decide +kernel
def t63836 : CertTree := (.conflictDup 2 4 8 11)
theorem t63836_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,0,0,8,4,2] [] [] t63836 = true := by
  decide +kernel
def t63835 : CertTree := (.conflictDup 1 3 8 11)
theorem t63835_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,0,0,8,4,2] [] [] t63835 = true := by
  decide +kernel
def t63834 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63834_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,0,8,4,2] [9] [] t63834 = true := by
  decide +kernel
def t63833 : CertTree := (.advance 4 6 t101804)
theorem t63833_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,8,9,4,2] [] [] t63833 = true := by
  dsimp only [t63833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101804_ok]
  decide +kernel
def t63832 : CertTree := (.advance 4 6 t101803)
theorem t63832_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,9,8,0,4,2] [] [] t63832 = true := by
  dsimp only [t63832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101803_ok]
  decide +kernel
def t63831 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t63831_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,0,8,0,4,2] [] [] t63831 = true := by
  decide +kernel
def t63830 : CertTree := (.conflictDup 0 2 4 6)
theorem t63830_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,0,8,0,4,2] [] [] t63830 = true := by
  decide +kernel
def t63829 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63829_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,8,0,4,2] [9] [] t63829 = true := by
  decide +kernel
def t63828 : CertTree := (.advance 4 6 t101802)
theorem t63828_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,0,9,4,2] [] [] t63828 = true := by
  dsimp only [t63828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101802_ok]
  decide +kernel
def t63827 : CertTree := (.advance 4 6 t101801)
theorem t63827_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,9,0,4,2] [] [] t63827 = true := by
  dsimp only [t63827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101801_ok]
  decide +kernel
def t63826 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63826_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,8,0,0,4,2] [] [] t63826 = true := by
  decide +kernel
def t63825 : CertTree := (.conflictDup 0 2 4 6)
theorem t63825_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,8,0,0,4,2] [] [] t63825 = true := by
  decide +kernel
def t63824 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t63824_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,0,0,4,2] [9] [] t63824 = true := by
  decide +kernel
def t63823 : CertTree := (.advance 4 6 t101800)
theorem t63823_ok : checkTreeNode 12 85 10 [1,8,5,0,7,3,0,0,0,4,2] [] [] t63823 = true := by
  dsimp only [t63823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101800_ok]
  decide +kernel
def t63822 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63822_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,8,9,4,2] [] [] t63822 = true := by
  decide +kernel
def t63821 : CertTree := (.conflictDup 2 4 5 7)
theorem t63821_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,9,8,0,4,2] [] [] t63821 = true := by
  decide +kernel
def t63820 : CertTree := (.conflictDup 2 4 4 6)
theorem t63820_ok : checkTreeNode 12 85 10 [1,0,5,7,9,3,0,8,0,4,2] [] [] t63820 = true := by
  decide +kernel
def t63819 : CertTree := (.advance 0 2 t101799)
theorem t63819_ok : checkTreeNode 12 85 10 [1,9,5,7,0,3,0,8,0,4,2] [] [] t63819 = true := by
  dsimp only [t63819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101799_ok]
  decide +kernel
def t63818 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63818_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,8,0,4,2] [9] [] t63818 = true := by
  decide +kernel
def t63817 : CertTree := (.branch false t101795 [(1,t101796),(4,t101797),(7,t101798)])
theorem t63817_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,0,9,4,2] [] [] t63817 = true := by
  dsimp only [t63817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101795_ok,t101796_ok,t101797_ok,t101798_ok]
  decide +kernel
def t63816 : CertTree := (.branch false t101791 [(1,t101792),(4,t101793),(8,t101794)])
theorem t63816_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,9,0,4,2] [] [] t63816 = true := by
  dsimp only [t63816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101791_ok,t101792_ok,t101793_ok,t101794_ok]
  decide +kernel
def t63815 : CertTree := (.conflictDup 2 4 4 6)
theorem t63815_ok : checkTreeNode 12 85 10 [1,0,5,7,9,3,8,0,0,4,2] [] [] t63815 = true := by
  decide +kernel
def t63814 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t63814_ok : checkTreeNode 12 85 10 [1,9,5,7,0,3,8,0,0,4,2] [] [] t63814 = true := by
  decide +kernel
def t63813 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63813_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,0,0,4,2] [9] [] t63813 = true := by
  decide +kernel
def t63812 : CertTree := (.conflictDup 0 3 8 10)
theorem t63812_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,0,0,9,4,2] [] [] t63812 = true := by
  decide +kernel
def t63811 : CertTree := (.branch false t101786 [(3,t101787),(4,t101788),(6,t101789),(8,t101790)])
theorem t63811_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,0,9,0,4,2] [] [] t63811 = true := by
  dsimp only [t63811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101786_ok,t101787_ok,t101788_ok,t101789_ok,t101790_ok]
  decide +kernel
def t63810 : CertTree := (.conflictDup 1 3 5 7)
theorem t63810_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,9,0,0,4,2] [] [] t63810 = true := by
  decide +kernel
def t63809 : CertTree := (.conflictDup 1 3 4 6)
theorem t63809_ok : checkTreeNode 12 85 10 [1,7,5,0,9,3,0,0,0,4,2] [] [] t63809 = true := by
  decide +kernel
def t63808 : CertTree := (.branch false t101781 [(4,t101782),(6,t101783),(7,t101784),(8,t101785)])
theorem t63808_ok : checkTreeNode 12 85 10 [1,7,5,9,0,3,0,0,0,4,2] [] [] t63808 = true := by
  dsimp only [t63808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101781_ok,t101782_ok,t101783_ok,t101784_ok,t101785_ok]
  decide +kernel
def t63807 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t63807_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,0,0,0,4,2] [9] [] t63807 = true := by
  decide +kernel
def t34097 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t34097_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,8,7,4,2] [] [] t34097 = true := by
  decide +kernel
def t34096 : CertTree := (.conflictDup 5 7 8 10)
theorem t34096_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,8,0,7,4,2] [] [] t34096 = true := by
  decide +kernel
def t34095 : CertTree := (.conflictDup 4 6 8 10)
theorem t34095_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,0,0,7,4,2] [] [] t34095 = true := by
  decide +kernel
def t34094 : CertTree := (.conflictDup 2 4 8 11)
theorem t34094_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,0,0,7,4,2] [] [] t34094 = true := by
  decide +kernel
def t34093 : CertTree := (.conflictDup 1 3 8 11)
theorem t34093_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,0,0,7,4,2] [] [] t34093 = true := by
  decide +kernel
def t34092 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t34092_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,0,7,4,2] [8] [] t34092 = true := by
  decide +kernel
def t34091 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t34091_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,7,8,4,2] [] [] t34091 = true := by
  decide +kernel
def t34090 : CertTree := (.branch false t63870 [(1,t63871),(3,t63872),(4,t63873),(8,t63874)])
theorem t34090_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,8,7,0,4,2] [] [] t34090 = true := by
  dsimp only [t34090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63870_ok,t63871_ok,t63872_ok,t63873_ok,t63874_ok]
  decide +kernel
def t34089 : CertTree := (.branch false t63865 [(1,t63866),(3,t63867),(6,t63868),(8,t63869)])
theorem t34089_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,0,7,0,4,2] [] [] t34089 = true := by
  dsimp only [t34089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63865_ok,t63866_ok,t63867_ok,t63868_ok,t63869_ok]
  decide +kernel
def t34088 : CertTree := (.branch false t63860 [(1,t63861),(4,t63862),(6,t63863),(8,t63864)])
theorem t34088_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,0,7,0,4,2] [] [] t34088 = true := by
  dsimp only [t34088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63860_ok,t63861_ok,t63862_ok,t63863_ok,t63864_ok]
  decide +kernel
def t34087 : CertTree := (.advance 0 2 t63859)
theorem t34087_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,0,7,0,4,2] [] [] t34087 = true := by
  dsimp only [t34087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63859_ok]
  decide +kernel
def t34086 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34086_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,7,0,4,2] [8] [] t34086 = true := by
  decide +kernel
def t34085 : CertTree := (.branch false t63854 [(1,t63855),(3,t63856),(4,t63857),(7,t63858)])
theorem t34085_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,0,8,4,2] [] [] t34085 = true := by
  dsimp only [t34085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63854_ok,t63855_ok,t63856_ok,t63857_ok,t63858_ok]
  decide +kernel
def t34084 : CertTree := (.branch false t63849 [(1,t63850),(3,t63851),(4,t63852),(8,t63853)])
theorem t34084_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,8,0,4,2] [] [] t34084 = true := by
  dsimp only [t34084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63849_ok,t63850_ok,t63851_ok,t63852_ok,t63853_ok]
  decide +kernel
def t34083 : CertTree := (.branch false t63844 [(1,t63845),(3,t63846),(7,t63847),(8,t63848)])
theorem t34083_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,7,0,0,4,2] [] [] t34083 = true := by
  dsimp only [t34083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63844_ok,t63845_ok,t63846_ok,t63847_ok,t63848_ok]
  decide +kernel
def t34082 : CertTree := (.branch false t63839 [(1,t63840),(4,t63841),(7,t63842),(8,t63843)])
theorem t34082_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,7,0,0,4,2] [] [] t34082 = true := by
  dsimp only [t34082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63839_ok,t63840_ok,t63841_ok,t63842_ok,t63843_ok]
  decide +kernel
def t34081 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t34081_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,7,0,0,4,2] [] [] t34081 = true := by
  decide +kernel
def t34080 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t34080_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,0,0,4,2] [8] [] t34080 = true := by
  decide +kernel
def t34079 : CertTree := (.branch false t63834 [(1,t63835),(3,t63836),(6,t63837),(7,t63838)])
theorem t34079_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,0,8,4,2] [] [] t34079 = true := by
  dsimp only [t34079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63834_ok,t63835_ok,t63836_ok,t63837_ok,t63838_ok]
  decide +kernel
def t34078 : CertTree := (.branch false t63829 [(1,t63830),(3,t63831),(6,t63832),(8,t63833)])
theorem t34078_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,8,0,4,2] [] [] t34078 = true := by
  dsimp only [t34078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63829_ok,t63830_ok,t63831_ok,t63832_ok,t63833_ok]
  decide +kernel
def t34077 : CertTree := (.branch false t63824 [(1,t63825),(3,t63826),(7,t63827),(8,t63828)])
theorem t34077_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,8,0,0,4,2] [] [] t34077 = true := by
  dsimp only [t34077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63824_ok,t63825_ok,t63826_ok,t63827_ok,t63828_ok]
  decide +kernel
def t34076 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t34076_ok : checkTreeNode 12 85 9 [1,0,5,8,7,3,0,0,0,4,2] [] [] t34076 = true := by
  decide +kernel
def t34075 : CertTree := (.advance 0 2 t63823)
theorem t34075_ok : checkTreeNode 12 85 9 [1,8,5,0,7,3,0,0,0,4,2] [] [] t34075 = true := by
  dsimp only [t34075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63823_ok]
  decide +kernel
def t34074 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t34074_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,0,0,4,2] [8] [] t34074 = true := by
  decide +kernel
def t34073 : CertTree := (.conflictDup 2 4 8 10)
theorem t34073_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,0,8,4,2] [] [] t34073 = true := by
  decide +kernel
def t34072 : CertTree := (.branch false t63818 [(1,t63819),(4,t63820),(6,t63821),(8,t63822)])
theorem t34072_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,8,0,4,2] [] [] t34072 = true := by
  dsimp only [t34072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63818_ok,t63819_ok,t63820_ok,t63821_ok,t63822_ok]
  decide +kernel
def t34071 : CertTree := (.branch false t63813 [(1,t63814),(4,t63815),(7,t63816),(8,t63817)])
theorem t34071_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,8,0,0,4,2] [] [] t34071 = true := by
  dsimp only [t34071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63813_ok,t63814_ok,t63815_ok,t63816_ok,t63817_ok]
  decide +kernel
def t34070 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t34070_ok : checkTreeNode 12 85 9 [1,0,5,7,8,3,0,0,0,4,2] [] [] t34070 = true := by
  decide +kernel
def t34069 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t34069_ok : checkTreeNode 12 85 9 [1,8,5,7,0,3,0,0,0,4,2] [] [] t34069 = true := by
  decide +kernel
def t34068 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t34068_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,0,0,4,2] [8] [] t34068 = true := by
  decide +kernel
def t34067 : CertTree := (.branch false t63807 [(3,t63808),(4,t63809),(6,t63810),(7,t63811),(8,t63812)])
theorem t34067_ok : checkTreeNode 12 85 9 [1,7,5,0,0,3,0,0,0,4,2] [] [] t34067 = true := by
  dsimp only [t34067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63807_ok,t63808_ok,t63809_ok,t63810_ok,t63811_ok,t63812_ok]
  decide +kernel
def t17206 : CertTree := (.branch false t34092 [(1,t34093),(3,t34094),(4,t34095),(6,t34096),(7,t34097)])
theorem t17206_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,0,7,4,2] [] [] t17206 = true := by
  dsimp only [t17206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34092_ok,t34093_ok,t34094_ok,t34095_ok,t34096_ok,t34097_ok]
  decide +kernel
def t17205 : CertTree := (.branch false t34086 [(1,t34087),(3,t34088),(4,t34089),(6,t34090),(8,t34091)])
theorem t17205_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,7,0,4,2] [] [] t17205 = true := by
  dsimp only [t17205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34086_ok,t34087_ok,t34088_ok,t34089_ok,t34090_ok,t34091_ok]
  decide +kernel
def t17204 : CertTree := (.branch false t34080 [(1,t34081),(3,t34082),(4,t34083),(7,t34084),(8,t34085)])
theorem t17204_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,7,0,0,4,2] [] [] t17204 = true := by
  dsimp only [t17204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34080_ok,t34081_ok,t34082_ok,t34083_ok,t34084_ok,t34085_ok]
  decide +kernel
def t17203 : CertTree := (.branch false t34074 [(1,t34075),(3,t34076),(6,t34077),(7,t34078),(8,t34079)])
theorem t17203_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,0,0,0,4,2] [] [] t17203 = true := by
  dsimp only [t17203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34074_ok,t34075_ok,t34076_ok,t34077_ok,t34078_ok,t34079_ok]
  decide +kernel
def t17202 : CertTree := (.branch false t34068 [(1,t34069),(4,t34070),(6,t34071),(7,t34072),(8,t34073)])
theorem t17202_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,0,0,0,4,2] [] [] t17202 = true := by
  dsimp only [t17202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34068_ok,t34069_ok,t34070_ok,t34071_ok,t34072_ok,t34073_ok]
  decide +kernel
def t17201 : CertTree := (.advance 0 2 t34067)
theorem t17201_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,0,0,0,4,2] [] [] t17201 = true := by
  dsimp only [t17201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34067_ok]
  decide +kernel
def t17200 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t17200_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,0,0,4,2] [7] [] t17200 = true := by
  decide +kernel
def t8029 : CertTree := (.branch false t17200 [(1,t17201),(3,t17202),(4,t17203),(6,t17204),(7,t17205),(8,t17206)])
theorem t8029_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,0,0,4,2] [] [] t8029 = true := by
  dsimp only [t8029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17200_ok,t17201_ok,t17202_ok,t17203_ok,t17204_ok,t17205_ok,t17206_ok]
  decide +kernel
def t3061 : CertTree := (.advance 9 11 t8029)
theorem t3061_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,0,0,4,2] [] [] t3061 = true := by
  dsimp only [t3061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8029_ok]
  decide +kernel
end Pure12L85
