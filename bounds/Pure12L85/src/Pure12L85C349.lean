import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211050 : CertTree := (.conflictDup 3 6 7 11)
theorem t211050_ok : checkTreeNode 12 85 18 [1,14,8,12,6,10,3,17,4,5,2] [] [] t211050 = true := by
  decide +kernel
def t211049 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211049_ok : checkTreeNode 12 85 18 [1,14,8,12,6,10,3,0,4,5,2] [17] [] t211049 = true := by
  decide +kernel
def t210666 : CertTree := (.branch false t211049 [(7,t211050)])
theorem t210666_ok : checkTreeNode 12 85 17 [1,14,8,12,6,10,3,0,4,5,2] [] [] t210666 = true := by
  dsimp only [t210666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211049_ok,t211050_ok]
  decide +kernel
def t209560 : CertTree := (.conflictDup 2 5 7 10)
theorem t209560_ok : checkTreeNode 12 85 16 [1,12,10,8,6,0,3,15,4,5,2] [] [] t209560 = true := by
  decide +kernel
def t209559 : CertTree := (.conflictDup 2 4 5 7)
theorem t209559_ok : checkTreeNode 12 85 16 [1,12,10,8,6,15,3,0,4,5,2] [] [] t209559 = true := by
  decide +kernel
def t209558 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209558_ok : checkTreeNode 12 85 16 [1,12,10,8,6,0,3,0,4,5,2] [15] [] t209558 = true := by
  decide +kernel
def t209557 : CertTree := (.advance 4 6 t210666)
theorem t209557_ok : checkTreeNode 12 85 16 [1,14,8,12,6,10,3,0,4,5,2] [] [] t209557 = true := by
  dsimp only [t209557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210666_ok]
  decide +kernel
def t205802 : CertTree := (.branch false t209558 [(5,t209559),(7,t209560)])
theorem t205802_ok : checkTreeNode 12 85 15 [1,12,10,8,6,0,3,0,4,5,2] [] [] t205802 = true := by
  dsimp only [t205802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209558_ok,t209559_ok,t209560_ok]
  decide +kernel
def t205801 : CertTree := (.conflictDup 3 5 7 9)
theorem t205801_ok : checkTreeNode 12 85 15 [1,0,8,12,6,10,3,14,4,5,2] [] [] t205801 = true := by
  decide +kernel
def t205800 : CertTree := (.advance 0 2 t209557)
theorem t205800_ok : checkTreeNode 12 85 15 [1,14,8,12,6,10,3,0,4,5,2] [] [] t205800 = true := by
  dsimp only [t205800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209557_ok]
  decide +kernel
def t205799 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t205799_ok : checkTreeNode 12 85 15 [1,0,8,12,6,10,3,0,4,5,2] [14] [] t205799 = true := by
  decide +kernel
def t205798 : CertTree := (.conflictDup 2 4 7 9)
theorem t205798_ok : checkTreeNode 12 85 15 [1,12,8,10,6,0,3,14,4,5,2] [] [] t205798 = true := by
  decide +kernel
def t205797 : CertTree := (.conflictDup 1 3 4 6)
theorem t205797_ok : checkTreeNode 12 85 15 [1,12,8,10,6,14,3,0,4,5,2] [] [] t205797 = true := by
  decide +kernel
def t205796 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205796_ok : checkTreeNode 12 85 15 [1,12,8,10,6,0,3,0,4,5,2] [14] [] t205796 = true := by
  decide +kernel
def t205795 : CertTree := (.conflictDup 3 6 7 10)
theorem t205795_ok : checkTreeNode 12 85 15 [1,6,0,10,12,5,3,14,4,9,2] [] [] t205795 = true := by
  decide +kernel
def t205794 : CertTree := (.conflictDup 1 3 4 7)
theorem t205794_ok : checkTreeNode 12 85 15 [1,6,14,10,12,5,3,0,4,9,2] [] [] t205794 = true := by
  decide +kernel
def t205793 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205793_ok : checkTreeNode 12 85 15 [1,6,0,10,12,5,3,0,4,9,2] [14] [] t205793 = true := by
  decide +kernel
def t205792 : CertTree := (.conflictDup 0 4 7 11)
theorem t205792_ok : checkTreeNode 12 85 15 [1,6,12,10,0,5,3,14,4,9,2] [] [] t205792 = true := by
  decide +kernel
def t205791 : CertTree := (.conflictDup 2 4 4 7)
theorem t205791_ok : checkTreeNode 12 85 15 [1,6,12,10,14,5,3,0,4,9,2] [] [] t205791 = true := by
  decide +kernel
def t205790 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205790_ok : checkTreeNode 12 85 15 [1,6,12,10,0,5,3,0,4,9,2] [14] [] t205790 = true := by
  decide +kernel
def t205789 : CertTree := (.conflictDup 0 4 7 11)
theorem t205789_ok : checkTreeNode 12 85 15 [1,6,10,12,0,5,3,14,4,9,2] [] [] t205789 = true := by
  decide +kernel
def t205788 : CertTree := (.conflictDup 2 4 4 7)
theorem t205788_ok : checkTreeNode 12 85 15 [1,6,10,12,14,5,3,0,4,9,2] [] [] t205788 = true := by
  decide +kernel
def t205787 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205787_ok : checkTreeNode 12 85 15 [1,6,10,12,0,5,3,0,4,9,2] [14] [] t205787 = true := by
  decide +kernel
def t195895 : CertTree := (.advance 3 5 t205802)
theorem t195895_ok : checkTreeNode 12 85 14 [1,12,10,8,6,0,3,0,4,5,2] [] [] t195895 = true := by
  dsimp only [t195895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205802_ok]
  decide +kernel
def t195894 : CertTree := (.branch false t205799 [(1,t205800),(7,t205801)])
theorem t195894_ok : checkTreeNode 12 85 14 [1,0,8,12,6,10,3,0,4,5,2] [] [] t195894 = true := by
  dsimp only [t195894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205799_ok,t205800_ok,t205801_ok]
  decide +kernel
def t195893 : CertTree := (.branch false t205796 [(5,t205797),(7,t205798)])
theorem t195893_ok : checkTreeNode 12 85 14 [1,12,8,10,6,0,3,0,4,5,2] [] [] t195893 = true := by
  dsimp only [t195893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205796_ok,t205797_ok,t205798_ok]
  decide +kernel
def t195892 : CertTree := (.conflictDup 2 5 7 11)
theorem t195892_ok : checkTreeNode 12 85 14 [1,0,6,10,8,12,3,13,4,5,2] [] [] t195892 = true := by
  decide +kernel
def t195891 : CertTree := (.conflictDup 0 3 4 6)
theorem t195891_ok : checkTreeNode 12 85 14 [1,13,6,10,8,12,3,0,4,5,2] [] [] t195891 = true := by
  decide +kernel
def t195890 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t195890_ok : checkTreeNode 12 85 14 [1,0,6,10,8,12,3,0,4,5,2] [13] [] t195890 = true := by
  decide +kernel
def t195889 : CertTree := (.conflictDup 2 5 7 11)
theorem t195889_ok : checkTreeNode 12 85 14 [1,0,6,8,10,12,3,13,4,5,2] [] [] t195889 = true := by
  decide +kernel
def t195888 : CertTree := (.conflictDup 0 2 2 4)
theorem t195888_ok : checkTreeNode 12 85 14 [1,13,6,8,10,12,3,0,4,5,2] [] [] t195888 = true := by
  decide +kernel
def t195887 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t195887_ok : checkTreeNode 12 85 14 [1,0,6,8,10,12,3,0,4,5,2] [13] [] t195887 = true := by
  decide +kernel
def t195886 : CertTree := (.branch false t205793 [(2,t205794),(7,t205795)])
theorem t195886_ok : checkTreeNode 12 85 14 [1,6,0,10,12,5,3,0,4,9,2] [] [] t195886 = true := by
  dsimp only [t195886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205793_ok,t205794_ok,t205795_ok]
  decide +kernel
def t195885 : CertTree := (.branch false t205790 [(4,t205791),(7,t205792)])
theorem t195885_ok : checkTreeNode 12 85 14 [1,6,12,10,0,5,3,0,4,9,2] [] [] t195885 = true := by
  dsimp only [t195885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205790_ok,t205791_ok,t205792_ok]
  decide +kernel
def t195884 : CertTree := (.branch false t205787 [(4,t205788),(7,t205789)])
theorem t195884_ok : checkTreeNode 12 85 14 [1,6,10,12,0,5,3,0,4,9,2] [] [] t195884 = true := by
  dsimp only [t195884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205787_ok,t205788_ok,t205789_ok]
  decide +kernel
def t195883 : CertTree := (.conflictDup 6 8 8 11)
theorem t195883_ok : checkTreeNode 12 85 14 [1,6,11,9,0,5,3,13,4,10,2] [] [] t195883 = true := by
  decide +kernel
def t195882 : CertTree := (.conflictDup 0 3 4 6)
theorem t195882_ok : checkTreeNode 12 85 14 [1,6,11,9,13,5,3,0,4,10,2] [] [] t195882 = true := by
  decide +kernel
def t195881 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t195881_ok : checkTreeNode 12 85 14 [1,6,11,9,0,5,3,0,4,10,2] [13] [] t195881 = true := by
  decide +kernel
def t175469 : CertTree := (.conflictDup 2 5 6 10)
theorem t175469_ok : checkTreeNode 12 85 13 [1,0,10,8,6,0,3,12,4,5,2] [] [] t175469 = true := by
  decide +kernel
def t175468 : CertTree := (.conflictDup 2 4 4 6)
theorem t175468_ok : checkTreeNode 12 85 13 [1,0,10,8,6,12,3,0,4,5,2] [] [] t175468 = true := by
  decide +kernel
def t175467 : CertTree := (.advance 0 2 t195895)
theorem t175467_ok : checkTreeNode 12 85 13 [1,12,10,8,6,0,3,0,4,5,2] [] [] t175467 = true := by
  dsimp only [t175467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195895_ok]
  decide +kernel
def t175466 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175466_ok : checkTreeNode 12 85 13 [1,0,10,8,6,0,3,0,4,5,2] [12] [] t175466 = true := by
  decide +kernel
def t175465 : CertTree := (.conflictDup 4 6 7 9)
theorem t175465_ok : checkTreeNode 12 85 13 [1,0,8,0,6,10,3,12,4,5,2] [] [] t175465 = true := by
  decide +kernel
def t175464 : CertTree := (.advance 5 7 t195894)
theorem t175464_ok : checkTreeNode 12 85 13 [1,0,8,12,6,10,3,0,4,5,2] [] [] t175464 = true := by
  dsimp only [t175464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195894_ok]
  decide +kernel
def t175463 : CertTree := (.conflictDup 0 2 5 7)
theorem t175463_ok : checkTreeNode 12 85 13 [1,12,8,0,6,10,3,0,4,5,2] [] [] t175463 = true := by
  decide +kernel
def t175462 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t175462_ok : checkTreeNode 12 85 13 [1,0,8,0,6,10,3,0,4,5,2] [12] [] t175462 = true := by
  decide +kernel
def t175461 : CertTree := (.conflictDup 3 5 7 9)
theorem t175461_ok : checkTreeNode 12 85 13 [1,0,8,10,6,0,3,12,4,5,2] [] [] t175461 = true := by
  decide +kernel
def t175460 : CertTree := (.conflictDup 2 4 4 6)
theorem t175460_ok : checkTreeNode 12 85 13 [1,0,8,10,6,12,3,0,4,5,2] [] [] t175460 = true := by
  decide +kernel
def t175459 : CertTree := (.advance 0 2 t195893)
theorem t175459_ok : checkTreeNode 12 85 13 [1,12,8,10,6,0,3,0,4,5,2] [] [] t175459 = true := by
  dsimp only [t175459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195893_ok]
  decide +kernel
def t175458 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175458_ok : checkTreeNode 12 85 13 [1,0,8,10,6,0,3,0,4,5,2] [12] [] t175458 = true := by
  decide +kernel
def t175457 : CertTree := (.conflictDup 2 4 7 9)
theorem t175457_ok : checkTreeNode 12 85 13 [1,0,10,6,8,0,3,12,4,5,2] [] [] t175457 = true := by
  decide +kernel
def t175456 : CertTree := (.dual 10000 [(1111,p 0x2e5a0e2106122082),(1667,p 0xa1082)] [])
theorem t175456_ok : checkTreeNode 12 85 13 [1,0,10,6,8,12,3,0,4,5,2] [] [] t175456 = true := by
  decide +kernel
def t175455 : CertTree := (.dual 8 [(1,p 0x2e5a0e3c73143988),(2,p 0x318c)] [])
theorem t175455_ok : checkTreeNode 12 85 13 [1,12,10,6,8,0,3,0,4,5,2] [] [] t175455 = true := by
  decide +kernel
def t175454 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175454_ok : checkTreeNode 12 85 13 [1,0,10,6,8,0,3,0,4,5,2] [12] [] t175454 = true := by
  decide +kernel
def t175453 : CertTree := (.conflictDup 3 5 7 9)
theorem t175453_ok : checkTreeNode 12 85 13 [1,0,8,6,10,0,3,12,4,5,2] [] [] t175453 = true := by
  decide +kernel
def t175452 : CertTree := (.dual 10000 [(1111,p 0x2e5a0e2106122082),(1667,p 0xa1082)] [])
theorem t175452_ok : checkTreeNode 12 85 13 [1,0,8,6,10,12,3,0,4,5,2] [] [] t175452 = true := by
  decide +kernel
def t175451 : CertTree := (.dual 8 [(1,p 0x2e5a0e3c73143988),(2,p 0x318c)] [])
theorem t175451_ok : checkTreeNode 12 85 13 [1,12,8,6,10,0,3,0,4,5,2] [] [] t175451 = true := by
  decide +kernel
def t175450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175450_ok : checkTreeNode 12 85 13 [1,0,8,6,10,0,3,0,4,5,2] [12] [] t175450 = true := by
  decide +kernel
def t175449 : CertTree := (.conflictDup 4 7 7 10)
theorem t175449_ok : checkTreeNode 12 85 13 [1,0,6,0,8,10,3,12,4,5,2] [] [] t175449 = true := by
  decide +kernel
def t175448 : CertTree := (.conflictDup 2 4 4 6)
theorem t175448_ok : checkTreeNode 12 85 13 [1,0,6,12,8,10,3,0,4,5,2] [] [] t175448 = true := by
  decide +kernel
def t175447 : CertTree := (.conflictDup 0 2 5 7)
theorem t175447_ok : checkTreeNode 12 85 13 [1,12,6,0,8,10,3,0,4,5,2] [] [] t175447 = true := by
  decide +kernel
def t175446 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t175446_ok : checkTreeNode 12 85 13 [1,0,6,0,8,10,3,0,4,5,2] [12] [] t175446 = true := by
  decide +kernel
def t175445 : CertTree := (.conflictDup 2 4 7 9)
theorem t175445_ok : checkTreeNode 12 85 13 [1,0,6,10,8,0,3,12,4,5,2] [] [] t175445 = true := by
  decide +kernel
def t175444 : CertTree := (.branch false t195890 [(1,t195891),(7,t195892)])
theorem t175444_ok : checkTreeNode 12 85 13 [1,0,6,10,8,12,3,0,4,5,2] [] [] t175444 = true := by
  dsimp only [t175444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195890_ok,t195891_ok,t195892_ok]
  decide +kernel
def t175443 : CertTree := (.conflictDup 1 3 3 5)
theorem t175443_ok : checkTreeNode 12 85 13 [1,12,6,10,8,0,3,0,4,5,2] [] [] t175443 = true := by
  decide +kernel
def t175442 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175442_ok : checkTreeNode 12 85 13 [1,0,6,10,8,0,3,0,4,5,2] [12] [] t175442 = true := by
  decide +kernel
def t175441 : CertTree := (.conflictDup 2 5 6 10)
theorem t175441_ok : checkTreeNode 12 85 13 [1,0,6,8,10,0,3,12,4,5,2] [] [] t175441 = true := by
  decide +kernel
def t175440 : CertTree := (.branch false t195887 [(1,t195888),(7,t195889)])
theorem t175440_ok : checkTreeNode 12 85 13 [1,0,6,8,10,12,3,0,4,5,2] [] [] t175440 = true := by
  dsimp only [t175440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195887_ok,t195888_ok,t195889_ok]
  decide +kernel
def t175439 : CertTree := (.conflictDup 1 3 3 5)
theorem t175439_ok : checkTreeNode 12 85 13 [1,12,6,8,10,0,3,0,4,5,2] [] [] t175439 = true := by
  decide +kernel
def t175438 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t175438_ok : checkTreeNode 12 85 13 [1,0,6,8,10,0,3,0,4,5,2] [12] [] t175438 = true := by
  decide +kernel
def t175437 : CertTree := (.conflictDup 6 8 8 11)
theorem t175437_ok : checkTreeNode 12 85 13 [1,6,0,10,0,5,3,12,4,9,2] [] [] t175437 = true := by
  decide +kernel
def t175436 : CertTree := (.advance 8 10 t195886)
theorem t175436_ok : checkTreeNode 12 85 13 [1,6,0,10,12,5,3,0,4,9,2] [] [] t175436 = true := by
  dsimp only [t175436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195886_ok]
  decide +kernel
def t175435 : CertTree := (.advance 8 10 t195885)
theorem t175435_ok : checkTreeNode 12 85 13 [1,6,12,10,0,5,3,0,4,9,2] [] [] t175435 = true := by
  dsimp only [t175435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195885_ok]
  decide +kernel
def t175434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175434_ok : checkTreeNode 12 85 13 [1,6,0,10,0,5,3,0,4,9,2] [12] [] t175434 = true := by
  decide +kernel
def t175433 : CertTree := (.conflictDup 6 8 8 11)
theorem t175433_ok : checkTreeNode 12 85 13 [1,6,10,0,0,5,3,12,4,9,2] [] [] t175433 = true := by
  decide +kernel
def t175432 : CertTree := (.conflictDup 0 3 4 6)
theorem t175432_ok : checkTreeNode 12 85 13 [1,6,10,0,12,5,3,0,4,9,2] [] [] t175432 = true := by
  decide +kernel
def t175431 : CertTree := (.advance 8 10 t195884)
theorem t175431_ok : checkTreeNode 12 85 13 [1,6,10,12,0,5,3,0,4,9,2] [] [] t175431 = true := by
  dsimp only [t175431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195884_ok]
  decide +kernel
def t175430 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t175430_ok : checkTreeNode 12 85 13 [1,6,10,0,0,5,3,0,4,9,2] [12] [] t175430 = true := by
  decide +kernel
def t175429 : CertTree := (.branch false t195881 [(4,t195882),(7,t195883)])
theorem t175429_ok : checkTreeNode 12 85 13 [1,6,11,9,0,5,3,0,4,10,2] [] [] t175429 = true := by
  dsimp only [t175429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195881_ok,t195882_ok,t195883_ok]
  decide +kernel
def t141741 : CertTree := (.branch false t175466 [(1,t175467),(5,t175468),(7,t175469)])
theorem t141741_ok : checkTreeNode 12 85 12 [1,0,10,8,6,0,3,0,4,5,2] [] [] t141741 = true := by
  dsimp only [t141741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175466_ok,t175467_ok,t175468_ok,t175469_ok]
  decide +kernel
def t141740 : CertTree := (.branch false t175462 [(1,t175463),(3,t175464),(7,t175465)])
theorem t141740_ok : checkTreeNode 12 85 12 [1,0,8,0,6,10,3,0,4,5,2] [] [] t141740 = true := by
  dsimp only [t141740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175462_ok,t175463_ok,t175464_ok,t175465_ok]
  decide +kernel
def t141739 : CertTree := (.branch false t175458 [(1,t175459),(5,t175460),(7,t175461)])
theorem t141739_ok : checkTreeNode 12 85 12 [1,0,8,10,6,0,3,0,4,5,2] [] [] t141739 = true := by
  dsimp only [t141739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175458_ok,t175459_ok,t175460_ok,t175461_ok]
  decide +kernel
def t141738 : CertTree := (.branch false t175454 [(1,t175455),(5,t175456),(7,t175457)])
theorem t141738_ok : checkTreeNode 12 85 12 [1,0,10,6,8,0,3,0,4,5,2] [] [] t141738 = true := by
  dsimp only [t141738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175454_ok,t175455_ok,t175456_ok,t175457_ok]
  decide +kernel
def t141737 : CertTree := (.branch false t175450 [(1,t175451),(5,t175452),(7,t175453)])
theorem t141737_ok : checkTreeNode 12 85 12 [1,0,8,6,10,0,3,0,4,5,2] [] [] t141737 = true := by
  dsimp only [t141737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175450_ok,t175451_ok,t175452_ok,t175453_ok]
  decide +kernel
def t141736 : CertTree := (.branch false t175446 [(1,t175447),(3,t175448),(7,t175449)])
theorem t141736_ok : checkTreeNode 12 85 12 [1,0,6,0,8,10,3,0,4,5,2] [] [] t141736 = true := by
  dsimp only [t141736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175446_ok,t175447_ok,t175448_ok,t175449_ok]
  decide +kernel
def t141735 : CertTree := (.branch false t175442 [(1,t175443),(5,t175444),(7,t175445)])
theorem t141735_ok : checkTreeNode 12 85 12 [1,0,6,10,8,0,3,0,4,5,2] [] [] t141735 = true := by
  dsimp only [t141735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175442_ok,t175443_ok,t175444_ok,t175445_ok]
  decide +kernel
def t141734 : CertTree := (.branch false t175438 [(1,t175439),(5,t175440),(7,t175441)])
theorem t141734_ok : checkTreeNode 12 85 12 [1,0,6,8,10,0,3,0,4,5,2] [] [] t141734 = true := by
  dsimp only [t141734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175438_ok,t175439_ok,t175440_ok,t175441_ok]
  decide +kernel
def t141733 : CertTree := (.branch false t175434 [(2,t175435),(4,t175436),(7,t175437)])
theorem t141733_ok : checkTreeNode 12 85 12 [1,6,0,10,0,5,3,0,4,9,2] [] [] t141733 = true := by
  dsimp only [t141733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175434_ok,t175435_ok,t175436_ok,t175437_ok]
  decide +kernel
def t141732 : CertTree := (.branch false t175430 [(3,t175431),(4,t175432),(7,t175433)])
theorem t141732_ok : checkTreeNode 12 85 12 [1,6,10,0,0,5,3,0,4,9,2] [] [] t141732 = true := by
  dsimp only [t141732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175430_ok,t175431_ok,t175432_ok,t175433_ok]
  decide +kernel
def t141731 : CertTree := (.conflictDup 4 7 8 11)
theorem t141731_ok : checkTreeNode 12 85 12 [1,6,0,10,9,5,3,0,4,11,2] [] [] t141731 = true := by
  decide +kernel
def t141730 : CertTree := (.conflictDup 4 6 6 8)
theorem t141730_ok : checkTreeNode 12 85 12 [1,6,0,10,9,5,3,11,4,0,2] [] [] t141730 = true := by
  decide +kernel
def t141729 : CertTree := (.conflictDup 1 3 4 7)
theorem t141729_ok : checkTreeNode 12 85 12 [1,6,11,10,9,5,3,0,4,0,2] [] [] t141729 = true := by
  decide +kernel
def t141728 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141728_ok : checkTreeNode 12 85 12 [1,6,0,10,9,5,3,0,4,0,2] [11] [] t141728 = true := by
  decide +kernel
def t141727 : CertTree := (.conflictDup 6 8 8 10)
theorem t141727_ok : checkTreeNode 12 85 12 [1,6,0,9,0,5,3,11,4,10,2] [] [] t141727 = true := by
  decide +kernel
def t141726 : CertTree := (.conflictDup 4 6 8 11)
theorem t141726_ok : checkTreeNode 12 85 12 [1,6,0,9,11,5,3,0,4,10,2] [] [] t141726 = true := by
  decide +kernel
def t141725 : CertTree := (.advance 9 11 t175429)
theorem t141725_ok : checkTreeNode 12 85 12 [1,6,11,9,0,5,3,0,4,10,2] [] [] t141725 = true := by
  dsimp only [t141725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175429_ok]
  decide +kernel
def t141724 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141724_ok : checkTreeNode 12 85 12 [1,6,0,9,0,5,3,0,4,10,2] [11] [] t141724 = true := by
  decide +kernel
def t141723 : CertTree := (.conflictDup 4 6 8 10)
theorem t141723_ok : checkTreeNode 12 85 12 [1,6,0,9,10,5,3,0,4,11,2] [] [] t141723 = true := by
  decide +kernel
def t141722 : CertTree := (.conflictDup 4 6 7 9)
theorem t141722_ok : checkTreeNode 12 85 12 [1,6,0,9,10,5,3,11,4,0,2] [] [] t141722 = true := by
  decide +kernel
def t141721 : CertTree := (.conflictDup 0 3 4 7)
theorem t141721_ok : checkTreeNode 12 85 12 [1,6,11,9,10,5,3,0,4,0,2] [] [] t141721 = true := by
  decide +kernel
def t141720 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141720_ok : checkTreeNode 12 85 12 [1,6,0,9,10,5,3,0,4,0,2] [11] [] t141720 = true := by
  decide +kernel
def t141719 : CertTree := (.conflictDup 0 3 8 11)
theorem t141719_ok : checkTreeNode 12 85 12 [1,6,10,9,0,5,3,0,4,11,2] [] [] t141719 = true := by
  decide +kernel
def t141718 : CertTree := (.conflictDup 2 4 5 8)
theorem t141718_ok : checkTreeNode 12 85 12 [1,6,10,9,0,5,3,11,4,0,2] [] [] t141718 = true := by
  decide +kernel
def t141717 : CertTree := (.conflictDup 2 4 4 7)
theorem t141717_ok : checkTreeNode 12 85 12 [1,6,10,9,11,5,3,0,4,0,2] [] [] t141717 = true := by
  decide +kernel
def t141716 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141716_ok : checkTreeNode 12 85 12 [1,6,10,9,0,5,3,0,4,0,2] [11] [] t141716 = true := by
  decide +kernel
def t141715 : CertTree := (.conflictDup 1 3 8 10)
theorem t141715_ok : checkTreeNode 12 85 12 [1,6,9,10,0,5,3,0,4,11,2] [] [] t141715 = true := by
  decide +kernel
def t141714 : CertTree := (.conflictDup 1 3 7 9)
theorem t141714_ok : checkTreeNode 12 85 12 [1,6,9,10,0,5,3,11,4,0,2] [] [] t141714 = true := by
  decide +kernel
def t141713 : CertTree := (.conflictDup 2 4 4 7)
theorem t141713_ok : checkTreeNode 12 85 12 [1,6,9,10,11,5,3,0,4,0,2] [] [] t141713 = true := by
  decide +kernel
def t141712 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t141712_ok : checkTreeNode 12 85 12 [1,6,9,10,0,5,3,0,4,0,2] [11] [] t141712 = true := by
  decide +kernel
def t102860 : CertTree := (.conflictDup 3 5 7 9)
theorem t102860_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,3,10,4,5,2] [] [] t102860 = true := by
  decide +kernel
def t102859 : CertTree := (.dual 10 [(1,p 0xb9683894186922082),(2,p 0x38a1082)] [])
theorem t102859_ok : checkTreeNode 12 85 11 [1,0,0,8,6,10,3,0,4,5,2] [] [] t102859 = true := by
  decide +kernel
def t102858 : CertTree := (.advance 8 11 t141741)
theorem t102858_ok : checkTreeNode 12 85 11 [1,0,10,8,6,0,3,0,4,5,2] [] [] t102858 = true := by
  dsimp only [t102858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141741_ok]
  decide +kernel
def t102857 : CertTree := (.conflictDup 0 2 8 11)
theorem t102857_ok : checkTreeNode 12 85 11 [1,10,0,8,6,0,3,0,4,5,2] [] [] t102857 = true := by
  decide +kernel
def t102856 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t102856_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,3,0,4,5,2] [10] [] t102856 = true := by
  decide +kernel
def t102855 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102855_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,3,10,4,5,2] [] [] t102855 = true := by
  decide +kernel
def t102854 : CertTree := (.advance 8 11 t141740)
theorem t102854_ok : checkTreeNode 12 85 11 [1,0,8,0,6,10,3,0,4,5,2] [] [] t102854 = true := by
  dsimp only [t102854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141740_ok]
  decide +kernel
def t102853 : CertTree := (.advance 8 11 t141739)
theorem t102853_ok : checkTreeNode 12 85 11 [1,0,8,10,6,0,3,0,4,5,2] [] [] t102853 = true := by
  dsimp only [t102853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141739_ok]
  decide +kernel
def t102852 : CertTree := (.conflictDup 0 2 8 11)
theorem t102852_ok : checkTreeNode 12 85 11 [1,10,8,0,6,0,3,0,4,5,2] [] [] t102852 = true := by
  decide +kernel
def t102851 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t102851_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,3,0,4,5,2] [10] [] t102851 = true := by
  decide +kernel
def t102850 : CertTree := (.conflictDup 3 5 7 9)
theorem t102850_ok : checkTreeNode 12 85 11 [1,0,0,6,8,0,3,10,4,5,2] [] [] t102850 = true := by
  decide +kernel
def t102849 : CertTree := (.dual 10 [(1,p 0xb9683894186922082),(2,p 0x38a1082)] [])
theorem t102849_ok : checkTreeNode 12 85 11 [1,0,0,6,8,10,3,0,4,5,2] [] [] t102849 = true := by
  decide +kernel
def t102848 : CertTree := (.advance 8 11 t141738)
theorem t102848_ok : checkTreeNode 12 85 11 [1,0,10,6,8,0,3,0,4,5,2] [] [] t102848 = true := by
  dsimp only [t102848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141738_ok]
  decide +kernel
def t102847 : CertTree := (.conflictDup 0 2 8 11)
theorem t102847_ok : checkTreeNode 12 85 11 [1,10,0,6,8,0,3,0,4,5,2] [] [] t102847 = true := by
  decide +kernel
def t102846 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t102846_ok : checkTreeNode 12 85 11 [1,0,0,6,8,0,3,0,4,5,2] [10] [] t102846 = true := by
  decide +kernel
def t102845 : CertTree := (.conflictDup 2 4 7 9)
theorem t102845_ok : checkTreeNode 12 85 11 [1,0,8,6,0,0,3,10,4,5,2] [] [] t102845 = true := by
  decide +kernel
def t102844 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t102844_ok : checkTreeNode 12 85 11 [1,0,8,6,0,10,3,0,4,5,2] [] [] t102844 = true := by
  decide +kernel
def t102843 : CertTree := (.advance 8 11 t141737)
theorem t102843_ok : checkTreeNode 12 85 11 [1,0,8,6,10,0,3,0,4,5,2] [] [] t102843 = true := by
  dsimp only [t102843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141737_ok]
  decide +kernel
def t102842 : CertTree := (.conflictDup 0 2 8 11)
theorem t102842_ok : checkTreeNode 12 85 11 [1,10,8,6,0,0,3,0,4,5,2] [] [] t102842 = true := by
  decide +kernel
def t102841 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t102841_ok : checkTreeNode 12 85 11 [1,0,8,6,0,0,3,0,4,5,2] [10] [] t102841 = true := by
  decide +kernel
def t102840 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102840_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,3,10,4,5,2] [] [] t102840 = true := by
  decide +kernel
def t102839 : CertTree := (.advance 8 11 t141736)
theorem t102839_ok : checkTreeNode 12 85 11 [1,0,6,0,8,10,3,0,4,5,2] [] [] t102839 = true := by
  dsimp only [t102839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141736_ok]
  decide +kernel
def t102838 : CertTree := (.advance 8 11 t141735)
theorem t102838_ok : checkTreeNode 12 85 11 [1,0,6,10,8,0,3,0,4,5,2] [] [] t102838 = true := by
  dsimp only [t102838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141735_ok]
  decide +kernel
def t102837 : CertTree := (.conflictDup 0 2 8 11)
theorem t102837_ok : checkTreeNode 12 85 11 [1,10,6,0,8,0,3,0,4,5,2] [] [] t102837 = true := by
  decide +kernel
def t102836 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t102836_ok : checkTreeNode 12 85 11 [1,0,6,0,8,0,3,0,4,5,2] [10] [] t102836 = true := by
  decide +kernel
def t102835 : CertTree := (.conflictDup 2 4 7 9)
theorem t102835_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,3,10,4,5,2] [] [] t102835 = true := by
  decide +kernel
def t102834 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t102834_ok : checkTreeNode 12 85 11 [1,0,6,8,0,10,3,0,4,5,2] [] [] t102834 = true := by
  decide +kernel
def t102833 : CertTree := (.advance 8 11 t141734)
theorem t102833_ok : checkTreeNode 12 85 11 [1,0,6,8,10,0,3,0,4,5,2] [] [] t102833 = true := by
  dsimp only [t102833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141734_ok]
  decide +kernel
def t102832 : CertTree := (.conflictDup 0 2 8 11)
theorem t102832_ok : checkTreeNode 12 85 11 [1,10,6,8,0,0,3,0,4,5,2] [] [] t102832 = true := by
  decide +kernel
def t102831 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t102831_ok : checkTreeNode 12 85 11 [1,0,6,8,0,0,3,0,4,5,2] [10] [] t102831 = true := by
  decide +kernel
def t102830 : CertTree := (.conflictDup 6 8 8 11)
theorem t102830_ok : checkTreeNode 12 85 11 [1,0,6,0,0,5,3,10,4,7,2] [] [] t102830 = true := by
  decide +kernel
def t102829 : CertTree := (.dual 16 [(1,p 0x2e5a0e2d0612828f1c83162882),(2,p 0x421010840a1082),(2,p 0x10840a1082)] [])
theorem t102829_ok : checkTreeNode 12 85 11 [1,0,6,0,10,5,3,0,4,7,2] [] [] t102829 = true := by
  decide +kernel
def t102828 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2d061e39481ca3122082),(2500,p 0x14a50a1082)] [])
theorem t102828_ok : checkTreeNode 12 85 11 [1,0,6,10,0,5,3,0,4,7,2] [] [] t102828 = true := by
  decide +kernel
def t102827 : CertTree := (.conflictDup 0 2 8 10)
theorem t102827_ok : checkTreeNode 12 85 11 [1,10,6,0,0,5,3,0,4,7,2] [] [] t102827 = true := by
  decide +kernel
def t102826 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t102826_ok : checkTreeNode 12 85 11 [1,0,6,0,0,5,3,0,4,7,2] [10] [] t102826 = true := by
  decide +kernel
def t102825 : CertTree := (.conflictDup 6 8 8 10)
theorem t102825_ok : checkTreeNode 12 85 11 [1,6,0,0,0,5,3,10,4,9,2] [] [] t102825 = true := by
  decide +kernel
def t102824 : CertTree := (.conflictDup 4 6 8 11)
theorem t102824_ok : checkTreeNode 12 85 11 [1,6,0,0,10,5,3,0,4,9,2] [] [] t102824 = true := by
  decide +kernel
def t102823 : CertTree := (.advance 9 11 t141733)
theorem t102823_ok : checkTreeNode 12 85 11 [1,6,0,10,0,5,3,0,4,9,2] [] [] t102823 = true := by
  dsimp only [t102823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141733_ok]
  decide +kernel
def t102822 : CertTree := (.advance 9 11 t141732)
theorem t102822_ok : checkTreeNode 12 85 11 [1,6,10,0,0,5,3,0,4,9,2] [] [] t102822 = true := by
  dsimp only [t102822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141732_ok]
  decide +kernel
def t102821 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t102821_ok : checkTreeNode 12 85 11 [1,6,0,0,0,5,3,0,4,9,2] [10] [] t102821 = true := by
  decide +kernel
def t102820 : CertTree := (.conflictDup 4 6 8 10)
theorem t102820_ok : checkTreeNode 12 85 11 [1,6,0,0,9,5,3,0,4,10,2] [] [] t102820 = true := by
  decide +kernel
def t102819 : CertTree := (.conflictDup 4 6 7 9)
theorem t102819_ok : checkTreeNode 12 85 11 [1,6,0,0,9,5,3,10,4,0,2] [] [] t102819 = true := by
  decide +kernel
def t102818 : CertTree := (.branch false t141728 [(2,t141729),(7,t141730),(9,t141731)])
theorem t102818_ok : checkTreeNode 12 85 11 [1,6,0,10,9,5,3,0,4,0,2] [] [] t102818 = true := by
  dsimp only [t102818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141728_ok,t141729_ok,t141730_ok,t141731_ok]
  decide +kernel
def t102817 : CertTree := (.conflictDup 0 3 4 7)
theorem t102817_ok : checkTreeNode 12 85 11 [1,6,10,0,9,5,3,0,4,0,2] [] [] t102817 = true := by
  decide +kernel
def t102816 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t102816_ok : checkTreeNode 12 85 11 [1,6,0,0,9,5,3,0,4,0,2] [10] [] t102816 = true := by
  decide +kernel
def t102815 : CertTree := (.branch false t141724 [(2,t141725),(4,t141726),(7,t141727)])
theorem t102815_ok : checkTreeNode 12 85 11 [1,6,0,9,0,5,3,0,4,10,2] [] [] t102815 = true := by
  dsimp only [t102815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141724_ok,t141725_ok,t141726_ok,t141727_ok]
  decide +kernel
def t102814 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102814_ok : checkTreeNode 12 85 11 [1,6,0,9,0,5,3,10,4,0,2] [] [] t102814 = true := by
  decide +kernel
def t102813 : CertTree := (.branch false t141720 [(2,t141721),(7,t141722),(9,t141723)])
theorem t102813_ok : checkTreeNode 12 85 11 [1,6,0,9,10,5,3,0,4,0,2] [] [] t102813 = true := by
  dsimp only [t102813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141720_ok,t141721_ok,t141722_ok,t141723_ok]
  decide +kernel
def t102812 : CertTree := (.branch false t141716 [(4,t141717),(7,t141718),(9,t141719)])
theorem t102812_ok : checkTreeNode 12 85 11 [1,6,10,9,0,5,3,0,4,0,2] [] [] t102812 = true := by
  dsimp only [t102812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141716_ok,t141717_ok,t141718_ok,t141719_ok]
  decide +kernel
def t102811 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t102811_ok : checkTreeNode 12 85 11 [1,6,0,9,0,5,3,0,4,0,2] [10] [] t102811 = true := by
  decide +kernel
def t102810 : CertTree := (.conflictDup 0 3 8 11)
theorem t102810_ok : checkTreeNode 12 85 11 [1,6,9,0,0,5,3,0,4,10,2] [] [] t102810 = true := by
  decide +kernel
def t102809 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t102809_ok : checkTreeNode 12 85 11 [1,6,9,0,0,5,3,10,4,0,2] [] [] t102809 = true := by
  decide +kernel
def t102808 : CertTree := (.conflictDup 1 3 4 6)
theorem t102808_ok : checkTreeNode 12 85 11 [1,6,9,0,10,5,3,0,4,0,2] [] [] t102808 = true := by
  decide +kernel
def t102807 : CertTree := (.branch false t141712 [(4,t141713),(7,t141714),(9,t141715)])
theorem t102807_ok : checkTreeNode 12 85 11 [1,6,9,10,0,5,3,0,4,0,2] [] [] t102807 = true := by
  dsimp only [t102807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141712_ok,t141713_ok,t141714_ok,t141715_ok]
  decide +kernel
def t102806 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102806_ok : checkTreeNode 12 85 11 [1,6,9,0,0,5,3,0,4,0,2] [10] [] t102806 = true := by
  decide +kernel
def t64917 : CertTree := (.branch false t102856 [(1,t102857),(2,t102858),(5,t102859),(7,t102860)])
theorem t64917_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,3,0,4,5,2] [] [] t64917 = true := by
  dsimp only [t64917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102856_ok,t102857_ok,t102858_ok,t102859_ok,t102860_ok]
  decide +kernel
def t64916 : CertTree := (.branch false t102851 [(1,t102852),(3,t102853),(5,t102854),(7,t102855)])
theorem t64916_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,3,0,4,5,2] [] [] t64916 = true := by
  dsimp only [t64916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102851_ok,t102852_ok,t102853_ok,t102854_ok,t102855_ok]
  decide +kernel
def t64915 : CertTree := (.branch false t102846 [(1,t102847),(2,t102848),(5,t102849),(7,t102850)])
theorem t64915_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,3,0,4,5,2] [] [] t64915 = true := by
  dsimp only [t64915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102846_ok,t102847_ok,t102848_ok,t102849_ok,t102850_ok]
  decide +kernel
def t64914 : CertTree := (.branch false t102841 [(1,t102842),(4,t102843),(5,t102844),(7,t102845)])
theorem t64914_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,3,0,4,5,2] [] [] t64914 = true := by
  dsimp only [t64914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102841_ok,t102842_ok,t102843_ok,t102844_ok,t102845_ok]
  decide +kernel
def t64913 : CertTree := (.branch false t102836 [(1,t102837),(3,t102838),(5,t102839),(7,t102840)])
theorem t64913_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,3,0,4,5,2] [] [] t64913 = true := by
  dsimp only [t64913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102836_ok,t102837_ok,t102838_ok,t102839_ok,t102840_ok]
  decide +kernel
def t64912 : CertTree := (.branch false t102831 [(1,t102832),(4,t102833),(5,t102834),(7,t102835)])
theorem t64912_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,3,0,4,5,2] [] [] t64912 = true := by
  dsimp only [t64912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102831_ok,t102832_ok,t102833_ok,t102834_ok,t102835_ok]
  decide +kernel
def t64911 : CertTree := (.conflictDup 2 4 8 10)
theorem t64911_ok : checkTreeNode 12 85 10 [1,0,7,6,0,5,3,0,4,9,2] [] [] t64911 = true := by
  decide +kernel
def t64910 : CertTree := (.conflictDup 2 4 7 9)
theorem t64910_ok : checkTreeNode 12 85 10 [1,0,7,6,0,5,3,9,4,0,2] [] [] t64910 = true := by
  decide +kernel
def t64909 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t64909_ok : checkTreeNode 12 85 10 [1,0,7,6,9,5,3,0,4,0,2] [] [] t64909 = true := by
  decide +kernel
def t64908 : CertTree := (.dual 10002 [(1111,p 0x2e5a924c941c4a0c3c72902946),(556,p 0x172d49264a0e25061e2948),(3333,p 0x5294)] [])
theorem t64908_ok : checkTreeNode 12 85 10 [1,9,7,6,0,5,3,0,4,0,2] [] [] t64908 = true := by
  decide +kernel
def t64907 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64907_ok : checkTreeNode 12 85 10 [1,0,7,6,0,5,3,0,4,0,2] [9] [] t64907 = true := by
  decide +kernel
def t64906 : CertTree := (.branch false t102826 [(1,t102827),(3,t102828),(4,t102829),(7,t102830)])
theorem t64906_ok : checkTreeNode 12 85 10 [1,0,6,0,0,5,3,0,4,7,2] [] [] t64906 = true := by
  dsimp only [t64906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102826_ok,t102827_ok,t102828_ok,t102829_ok,t102830_ok]
  decide +kernel
def t64905 : CertTree := (.conflictDup 2 4 8 10)
theorem t64905_ok : checkTreeNode 12 85 10 [1,0,6,7,0,5,3,0,4,9,2] [] [] t64905 = true := by
  decide +kernel
def t64904 : CertTree := (.conflictDup 2 4 7 9)
theorem t64904_ok : checkTreeNode 12 85 10 [1,0,6,7,0,5,3,9,4,0,2] [] [] t64904 = true := by
  decide +kernel
def t64903 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t64903_ok : checkTreeNode 12 85 10 [1,0,6,7,9,5,3,0,4,0,2] [] [] t64903 = true := by
  decide +kernel
def t64902 : CertTree := (.dual 10002 [(1111,p 0x2e5a924c941c4a0c3c72902946),(556,p 0x172d49264a0e25061e2948),(3333,p 0x5294)] [])
theorem t64902_ok : checkTreeNode 12 85 10 [1,9,6,7,0,5,3,0,4,0,2] [] [] t64902 = true := by
  decide +kernel
def t64901 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t64901_ok : checkTreeNode 12 85 10 [1,0,6,7,0,5,3,0,4,0,2] [9] [] t64901 = true := by
  decide +kernel
def t64900 : CertTree := (.branch false t102821 [(2,t102822),(3,t102823),(4,t102824),(7,t102825)])
theorem t64900_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,0,4,9,2] [] [] t64900 = true := by
  dsimp only [t64900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102821_ok,t102822_ok,t102823_ok,t102824_ok,t102825_ok]
  decide +kernel
def t64899 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t64899_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,9,4,0,2] [] [] t64899 = true := by
  decide +kernel
def t64898 : CertTree := (.branch false t102816 [(2,t102817),(3,t102818),(7,t102819),(9,t102820)])
theorem t64898_ok : checkTreeNode 12 85 10 [1,6,0,0,9,5,3,0,4,0,2] [] [] t64898 = true := by
  dsimp only [t64898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102816_ok,t102817_ok,t102818_ok,t102819_ok,t102820_ok]
  decide +kernel
def t64897 : CertTree := (.branch false t102811 [(2,t102812),(4,t102813),(7,t102814),(9,t102815)])
theorem t64897_ok : checkTreeNode 12 85 10 [1,6,0,9,0,5,3,0,4,0,2] [] [] t64897 = true := by
  dsimp only [t64897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102811_ok,t102812_ok,t102813_ok,t102814_ok,t102815_ok]
  decide +kernel
def t64896 : CertTree := (.branch false t102806 [(3,t102807),(4,t102808),(7,t102809),(9,t102810)])
theorem t64896_ok : checkTreeNode 12 85 10 [1,6,9,0,0,5,3,0,4,0,2] [] [] t64896 = true := by
  dsimp only [t64896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102806_ok,t102807_ok,t102808_ok,t102809_ok,t102810_ok]
  decide +kernel
def t64895 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t64895_ok : checkTreeNode 12 85 10 [1,6,0,0,0,5,3,0,4,0,2] [9] [] t64895 = true := by
  decide +kernel
def t34772 : CertTree := (.conflictDup 6 8 8 11)
theorem t34772_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,3,8,4,5,2] [] [] t34772 = true := by
  decide +kernel
def t34771 : CertTree := (.conflictDup 5 7 8 11)
theorem t34771_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,3,0,4,5,2] [] [] t34771 = true := by
  decide +kernel
def t34770 : CertTree := (.advance 8 10 t64917)
theorem t34770_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,3,0,4,5,2] [] [] t34770 = true := by
  dsimp only [t34770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64917_ok]
  decide +kernel
def t34769 : CertTree := (.advance 8 10 t64916)
theorem t34769_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,3,0,4,5,2] [] [] t34769 = true := by
  dsimp only [t34769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64916_ok]
  decide +kernel
def t34768 : CertTree := (.conflictDup 0 2 8 10)
theorem t34768_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,3,0,4,5,2] [] [] t34768 = true := by
  decide +kernel
def t34767 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34767_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,3,0,4,5,2] [8] [] t34767 = true := by
  decide +kernel
def t34766 : CertTree := (.conflictDup 6 8 8 11)
theorem t34766_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,3,8,4,5,2] [] [] t34766 = true := by
  decide +kernel
def t34765 : CertTree := (.conflictDup 5 7 8 11)
theorem t34765_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,3,0,4,5,2] [] [] t34765 = true := by
  decide +kernel
def t34764 : CertTree := (.advance 8 10 t64915)
theorem t34764_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,3,0,4,5,2] [] [] t34764 = true := by
  dsimp only [t34764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64915_ok]
  decide +kernel
def t34763 : CertTree := (.advance 8 10 t64914)
theorem t34763_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,3,0,4,5,2] [] [] t34763 = true := by
  dsimp only [t34763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64914_ok]
  decide +kernel
def t34762 : CertTree := (.conflictDup 0 2 8 10)
theorem t34762_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,3,0,4,5,2] [] [] t34762 = true := by
  decide +kernel
def t34761 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34761_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,3,0,4,5,2] [8] [] t34761 = true := by
  decide +kernel
def t34760 : CertTree := (.conflictDup 6 8 8 11)
theorem t34760_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,3,8,4,5,2] [] [] t34760 = true := by
  decide +kernel
def t34759 : CertTree := (.conflictDup 5 7 8 11)
theorem t34759_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,3,0,4,5,2] [] [] t34759 = true := by
  decide +kernel
def t34758 : CertTree := (.advance 8 10 t64913)
theorem t34758_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,3,0,4,5,2] [] [] t34758 = true := by
  dsimp only [t34758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64913_ok]
  decide +kernel
def t34757 : CertTree := (.advance 8 10 t64912)
theorem t34757_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,3,0,4,5,2] [] [] t34757 = true := by
  dsimp only [t34757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64912_ok]
  decide +kernel
def t34756 : CertTree := (.conflictDup 0 2 8 10)
theorem t34756_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,3,0,4,5,2] [] [] t34756 = true := by
  decide +kernel
def t34755 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t34755_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,3,0,4,5,2] [8] [] t34755 = true := by
  decide +kernel
def t34754 : CertTree := (.branch false t64907 [(1,t64908),(4,t64909),(7,t64910),(9,t64911)])
theorem t34754_ok : checkTreeNode 12 85 9 [1,0,7,6,0,5,3,0,4,0,2] [] [] t34754 = true := by
  dsimp only [t34754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64907_ok,t64908_ok,t64909_ok,t64910_ok,t64911_ok]
  decide +kernel
def t34753 : CertTree := (.advance 9 11 t64906)
theorem t34753_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,3,0,4,7,2] [] [] t34753 = true := by
  dsimp only [t34753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64906_ok]
  decide +kernel
def t34752 : CertTree := (.branch false t64901 [(1,t64902),(4,t64903),(7,t64904),(9,t64905)])
theorem t34752_ok : checkTreeNode 12 85 9 [1,0,6,7,0,5,3,0,4,0,2] [] [] t34752 = true := by
  dsimp only [t34752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64901_ok,t64902_ok,t64903_ok,t64904_ok,t64905_ok]
  decide +kernel
def t34751 : CertTree := (.branch false t64895 [(2,t64896),(3,t64897),(4,t64898),(7,t64899),(9,t64900)])
theorem t34751_ok : checkTreeNode 12 85 9 [1,6,0,0,0,5,3,0,4,0,2] [] [] t34751 = true := by
  dsimp only [t34751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64895_ok,t64896_ok,t64897_ok,t64898_ok,t64899_ok,t64900_ok]
  decide +kernel
def t17613 : CertTree := (.branch false t34767 [(1,t34768),(2,t34769),(3,t34770),(5,t34771),(7,t34772)])
theorem t17613_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,3,0,4,5,2] [] [] t17613 = true := by
  dsimp only [t17613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34767_ok,t34768_ok,t34769_ok,t34770_ok,t34771_ok,t34772_ok]
  decide +kernel
def t17612 : CertTree := (.branch false t34761 [(1,t34762),(2,t34763),(4,t34764),(5,t34765),(7,t34766)])
theorem t17612_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,3,0,4,5,2] [] [] t17612 = true := by
  dsimp only [t17612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34761_ok,t34762_ok,t34763_ok,t34764_ok,t34765_ok,t34766_ok]
  decide +kernel
def t17611 : CertTree := (.branch false t34755 [(1,t34756),(3,t34757),(4,t34758),(5,t34759),(7,t34760)])
theorem t17611_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,3,0,4,5,2] [] [] t17611 = true := by
  dsimp only [t17611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34755_ok,t34756_ok,t34757_ok,t34758_ok,t34759_ok,t34760_ok]
  decide +kernel
def t17610 : CertTree := (.dual 10000 [(455,p 0x5cb41c520c3c72907922082),(454,p 0x5cb41c520c3c72906922082),(2273,p 0x529438a1082)] [])
theorem t17610_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,3,0,4,7,2] [] [] t17610 = true := by
  decide +kernel
def t17609 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17609_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,3,7,4,0,2] [] [] t17609 = true := by
  decide +kernel
def t17608 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17608_ok : checkTreeNode 12 85 8 [1,0,0,6,7,5,3,0,4,0,2] [] [] t17608 = true := by
  decide +kernel
def t17607 : CertTree := (.advance 5 7 t34754)
theorem t17607_ok : checkTreeNode 12 85 8 [1,0,7,6,0,5,3,0,4,0,2] [] [] t17607 = true := by
  dsimp only [t17607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34754_ok]
  decide +kernel
def t17606 : CertTree := (.conflictDup 0 2 5 7)
theorem t17606_ok : checkTreeNode 12 85 8 [1,7,0,6,0,5,3,0,4,0,2] [] [] t17606 = true := by
  decide +kernel
def t17605 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17605_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,3,0,4,0,2] [7] [] t17605 = true := by
  decide +kernel
def t17604 : CertTree := (.advance 5 7 t34753)
theorem t17604_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,3,0,4,7,2] [] [] t17604 = true := by
  dsimp only [t17604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34753_ok]
  decide +kernel
def t17603 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17603_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,3,7,4,0,2] [] [] t17603 = true := by
  decide +kernel
def t17602 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17602_ok : checkTreeNode 12 85 8 [1,0,6,0,7,5,3,0,4,0,2] [] [] t17602 = true := by
  decide +kernel
def t17601 : CertTree := (.advance 5 7 t34752)
theorem t17601_ok : checkTreeNode 12 85 8 [1,0,6,7,0,5,3,0,4,0,2] [] [] t17601 = true := by
  dsimp only [t17601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34752_ok]
  decide +kernel
def t17600 : CertTree := (.conflictDup 0 2 5 7)
theorem t17600_ok : checkTreeNode 12 85 8 [1,7,6,0,0,5,3,0,4,0,2] [] [] t17600 = true := by
  decide +kernel
def t17599 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17599_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,3,0,4,0,2] [7] [] t17599 = true := by
  decide +kernel
def t17598 : CertTree := (.advance 5 7 t34751)
theorem t17598_ok : checkTreeNode 12 85 8 [1,6,0,0,0,5,3,0,4,0,2] [] [] t17598 = true := by
  dsimp only [t17598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34751_ok]
  decide +kernel
def t8230 : CertTree := (.conflictDup 6 8 8 10)
theorem t8230_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,3,6,4,5,2] [] [] t8230 = true := by
  decide +kernel
def t8229 : CertTree := (.conflictDup 5 7 8 10)
theorem t8229_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,3,0,4,5,2] [] [] t8229 = true := by
  decide +kernel
def t8228 : CertTree := (.advance 9 11 t17613)
theorem t8228_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,3,0,4,5,2] [] [] t8228 = true := by
  dsimp only [t8228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17613_ok]
  decide +kernel
def t8227 : CertTree := (.advance 9 11 t17612)
theorem t8227_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,3,0,4,5,2] [] [] t8227 = true := by
  dsimp only [t8227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17612_ok]
  decide +kernel
def t8226 : CertTree := (.advance 9 11 t17611)
theorem t8226_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,3,0,4,5,2] [] [] t8226 = true := by
  dsimp only [t8226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17611_ok]
  decide +kernel
def t8225 : CertTree := (.conflictDup 0 2 9 11)
theorem t8225_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,3,0,4,5,2] [] [] t8225 = true := by
  decide +kernel
def t8224 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t8224_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,3,0,4,5,2] [6] [] t8224 = true := by
  decide +kernel
def t8223 : CertTree := (.conflictDup 5 7 9 11)
theorem t8223_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,4,6,2] [] [] t8223 = true := by
  decide +kernel
def t8222 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t8222_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,6,4,0,2] [] [] t8222 = true := by
  decide +kernel
def t8221 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8221_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,3,0,4,0,2] [] [] t8221 = true := by
  decide +kernel
def t8220 : CertTree := (.branch false t17605 [(1,t17606),(2,t17607),(4,t17608),(7,t17609),(9,t17610)])
theorem t8220_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,3,0,4,0,2] [] [] t8220 = true := by
  dsimp only [t8220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17605_ok,t17606_ok,t17607_ok,t17608_ok,t17609_ok,t17610_ok]
  decide +kernel
def t8219 : CertTree := (.branch false t17599 [(1,t17600),(3,t17601),(4,t17602),(7,t17603),(9,t17604)])
theorem t8219_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,3,0,4,0,2] [] [] t8219 = true := by
  dsimp only [t8219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17599_ok,t17600_ok,t17601_ok,t17602_ok,t17603_ok,t17604_ok]
  decide +kernel
def t8218 : CertTree := (.advance 0 2 t17598)
theorem t8218_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,3,0,4,0,2] [] [] t8218 = true := by
  dsimp only [t8218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17598_ok]
  decide +kernel
def t8217 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8217_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,3,0,4,0,2] [6] [] t8217 = true := by
  decide +kernel
def t3117 : CertTree := (.conflictDup 0 2 9 11)
theorem t3117_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,3,0,0,4,2] [] [] t3117 = true := by
  decide +kernel
def t3116 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t3116_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,0,4,2] [5] [] t3116 = true := by
  decide +kernel
def t3115 : CertTree := (.branch false t8224 [(1,t8225),(2,t8226),(3,t8227),(4,t8228),(5,t8229),(7,t8230)])
theorem t3115_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,0,4,5,2] [] [] t3115 = true := by
  dsimp only [t3115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8224_ok,t8225_ok,t8226_ok,t8227_ok,t8228_ok,t8229_ok,t8230_ok]
  decide +kernel
def t3114 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e6962882),(1,p 0x2e5a922d482279a5922082),(2,p 0x2e5a922d482279a4922082),(3,p 0x172d491e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3114_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,3,5,4,0,2] [] [] t3114 = true := by
  decide +kernel
def t3113 : CertTree := (.branch false t8217 [(1,t8218),(2,t8219),(3,t8220),(4,t8221),(7,t8222),(9,t8223)])
theorem t3113_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,3,0,4,0,2] [] [] t3113 = true := by
  dsimp only [t3113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8217_ok,t8218_ok,t8219_ok,t8220_ok,t8221_ok,t8222_ok,t8223_ok]
  decide +kernel
end Pure12L85
