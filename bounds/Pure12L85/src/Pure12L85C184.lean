import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188584 : CertTree := (.conflictDup 4 7 8 11)
theorem t188584_ok : checkTreeNode 12 85 14 [1,10,5,0,6,2,12,9,13,3,4] [] [] t188584 = true := by
  decide +kernel
def t188583 : CertTree := (.conflictDup 3 6 6 8)
theorem t188583_ok : checkTreeNode 12 85 14 [1,10,5,13,6,2,12,9,0,3,4] [] [] t188583 = true := by
  decide +kernel
def t188582 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188582_ok : checkTreeNode 12 85 14 [1,10,5,0,6,2,12,9,0,3,4] [13] [] t188582 = true := by
  decide +kernel
def t161679 : CertTree := (.conflictDup 1 3 8 10)
theorem t161679_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,0,12,3,4] [] [] t161679 = true := by
  decide +kernel
def t161678 : CertTree := (.dual 2 [(1,p 0xa4a4314a)] [])
theorem t161678_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,12,0,3,4] [] [] t161678 = true := by
  decide +kernel
def t161677 : CertTree := (.conflictDup 2 4 4 6)
theorem t161677_ok : checkTreeNode 12 85 13 [1,10,5,9,12,2,6,0,0,3,4] [] [] t161677 = true := by
  decide +kernel
def t161676 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161676_ok : checkTreeNode 12 85 13 [1,10,5,9,0,2,6,0,0,3,4] [12] [] t161676 = true := by
  decide +kernel
def t161675 : CertTree := (.conflictDup 1 3 8 10)
theorem t161675_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,0,9,12,3,4] [] [] t161675 = true := by
  decide +kernel
def t161674 : CertTree := (.branch false t188582 [(3,t188583),(8,t188584)])
theorem t161674_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,12,9,0,3,4] [] [] t161674 = true := by
  dsimp only [t161674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188582_ok,t188583_ok,t188584_ok]
  decide +kernel
def t161673 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161673_ok : checkTreeNode 12 85 13 [1,10,5,12,6,2,0,9,0,3,4] [] [] t161673 = true := by
  decide +kernel
def t161672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161672_ok : checkTreeNode 12 85 13 [1,10,5,0,6,2,0,9,0,3,4] [12] [] t161672 = true := by
  decide +kernel
def t161671 : CertTree := (.conflictDup 0 3 8 10)
theorem t161671_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,0,11,12,3,4] [] [] t161671 = true := by
  decide +kernel
def t161670 : CertTree := (.conflictDup 1 3 5 7)
theorem t161670_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,12,11,0,3,4] [] [] t161670 = true := by
  decide +kernel
def t161669 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161669_ok : checkTreeNode 12 85 13 [1,9,5,12,6,2,0,11,0,3,4] [] [] t161669 = true := by
  decide +kernel
def t161668 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161668_ok : checkTreeNode 12 85 13 [1,9,5,0,6,2,0,11,0,3,4] [12] [] t161668 = true := by
  decide +kernel
def t123508 : CertTree := (.conflictDup 0 3 8 10)
theorem t123508_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,0,6,11,3,4] [] [] t123508 = true := by
  decide +kernel
def t123507 : CertTree := (.conflictDup 1 3 5 7)
theorem t123507_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,11,6,0,3,4] [] [] t123507 = true := by
  decide +kernel
def t123506 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123506_ok : checkTreeNode 12 85 12 [1,8,5,11,10,2,0,6,0,3,4] [] [] t123506 = true := by
  decide +kernel
def t123505 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123505_ok : checkTreeNode 12 85 12 [1,8,5,0,10,2,0,6,0,3,4] [11] [] t123505 = true := by
  decide +kernel
def t123504 : CertTree := (.conflictDup 0 3 8 10)
theorem t123504_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,0,6,11,3,4] [] [] t123504 = true := by
  decide +kernel
def t123503 : CertTree := (.conflictDup 1 3 5 7)
theorem t123503_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,11,6,0,3,4] [] [] t123503 = true := by
  decide +kernel
def t123502 : CertTree := (.conflictDup 1 3 4 6)
theorem t123502_ok : checkTreeNode 12 85 12 [1,8,5,10,11,2,0,6,0,3,4] [] [] t123502 = true := by
  decide +kernel
def t123501 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123501_ok : checkTreeNode 12 85 12 [1,8,5,10,0,2,0,6,0,3,4] [11] [] t123501 = true := by
  decide +kernel
def t123500 : CertTree := (.conflictDup 6 8 8 11)
theorem t123500_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,6,11,10,3,4] [] [] t123500 = true := by
  decide +kernel
def t123499 : CertTree := (.conflictDup 4 6 8 10)
theorem t123499_ok : checkTreeNode 12 85 12 [1,0,5,9,11,2,6,0,10,3,4] [] [] t123499 = true := by
  decide +kernel
def t123498 : CertTree := (.conflictDup 0 3 8 11)
theorem t123498_ok : checkTreeNode 12 85 12 [1,11,5,9,0,2,6,0,10,3,4] [] [] t123498 = true := by
  decide +kernel
def t123497 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123497_ok : checkTreeNode 12 85 12 [1,0,5,9,0,2,6,0,10,3,4] [11] [] t123497 = true := by
  decide +kernel
def t123496 : CertTree := (.branch false t161676 [(4,t161677),(7,t161678),(8,t161679)])
theorem t123496_ok : checkTreeNode 12 85 12 [1,10,5,9,0,2,6,0,0,3,4] [] [] t123496 = true := by
  dsimp only [t123496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161676_ok,t161677_ok,t161678_ok,t161679_ok]
  decide +kernel
def t123495 : CertTree := (.branch false t161672 [(3,t161673),(6,t161674),(8,t161675)])
theorem t123495_ok : checkTreeNode 12 85 12 [1,10,5,0,6,2,0,9,0,3,4] [] [] t123495 = true := by
  dsimp only [t123495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161672_ok,t161673_ok,t161674_ok,t161675_ok]
  decide +kernel
def t123494 : CertTree := (.conflictDup 1 3 8 10)
theorem t123494_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,0,11,3,4] [] [] t123494 = true := by
  decide +kernel
def t123493 : CertTree := (.branch false t161668 [(3,t161669),(6,t161670),(8,t161671)])
theorem t123493_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,11,0,3,4] [] [] t123493 = true := by
  dsimp only [t123493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161668_ok,t161669_ok,t161670_ok,t161671_ok]
  decide +kernel
def t123492 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t123492_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,11,0,0,3,4] [] [] t123492 = true := by
  decide +kernel
def t123491 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t123491_ok : checkTreeNode 12 85 12 [1,9,5,11,6,2,0,0,0,3,4] [] [] t123491 = true := by
  decide +kernel
def t123490 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t123490_ok : checkTreeNode 12 85 12 [1,9,5,0,6,2,0,0,0,3,4] [11] [] t123490 = true := by
  decide +kernel
def t86477 : CertTree := (.conflictDup 5 8 8 11)
theorem t86477_ok : checkTreeNode 12 85 11 [1,0,5,8,0,2,9,6,10,3,4] [] [] t86477 = true := by
  decide +kernel
def t86476 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t86476_ok : checkTreeNode 12 85 11 [1,0,5,8,10,2,9,6,0,3,4] [] [] t86476 = true := by
  decide +kernel
def t86475 : CertTree := (.conflictDup 1 3 6 8)
theorem t86475_ok : checkTreeNode 12 85 11 [1,10,5,8,0,2,9,6,0,3,4] [] [] t86475 = true := by
  decide +kernel
def t86474 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86474_ok : checkTreeNode 12 85 11 [1,0,5,8,0,2,9,6,0,3,4] [10] [] t86474 = true := by
  decide +kernel
def t86473 : CertTree := (.conflictDup 1 3 8 10)
theorem t86473_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,0,6,10,3,4] [] [] t86473 = true := by
  decide +kernel
def t86472 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t86472_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,10,6,0,3,4] [] [] t86472 = true := by
  decide +kernel
def t86471 : CertTree := (.branch false t123505 [(3,t123506),(6,t123507),(8,t123508)])
theorem t86471_ok : checkTreeNode 12 85 11 [1,8,5,0,10,2,0,6,0,3,4] [] [] t86471 = true := by
  dsimp only [t86471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123505_ok,t123506_ok,t123507_ok,t123508_ok]
  decide +kernel
def t86470 : CertTree := (.branch false t123501 [(4,t123502),(6,t123503),(8,t123504)])
theorem t86470_ok : checkTreeNode 12 85 11 [1,8,5,10,0,2,0,6,0,3,4] [] [] t86470 = true := by
  dsimp only [t86470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123501_ok,t123502_ok,t123503_ok,t123504_ok]
  decide +kernel
def t86469 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86469_ok : checkTreeNode 12 85 11 [1,8,5,0,0,2,0,6,0,3,4] [10] [] t86469 = true := by
  decide +kernel
def t86468 : CertTree := (.branch false t123497 [(1,t123498),(4,t123499),(7,t123500)])
theorem t86468_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,0,10,3,4] [] [] t86468 = true := by
  dsimp only [t86468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123497_ok,t123498_ok,t123499_ok,t123500_ok]
  decide +kernel
def t86467 : CertTree := (.dual 10000 [(312,p 0x5cb4a05a4e2d262241481ca31a3082),(313,p 0x5cb4a05a4e2d2622394818a3122082),(1250,p 0x525218a50e1882)] [])
theorem t86467_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,10,0,3,4] [] [] t86467 = true := by
  decide +kernel
def t86466 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t86466_ok : checkTreeNode 12 85 11 [1,0,5,9,10,2,6,0,0,3,4] [] [] t86466 = true := by
  decide +kernel
def t86465 : CertTree := (.advance 0 2 t123496)
theorem t86465_ok : checkTreeNode 12 85 11 [1,10,5,9,0,2,6,0,0,3,4] [] [] t86465 = true := by
  dsimp only [t86465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123496_ok]
  decide +kernel
def t86464 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86464_ok : checkTreeNode 12 85 11 [1,0,5,9,0,2,6,0,0,3,4] [10] [] t86464 = true := by
  decide +kernel
def t86463 : CertTree := (.dual 20 [(1,p 0x1120e60e728d1883122082),(3,p 0x1120e60e728d10830e1882)] [])
theorem t86463_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,9,10,3,4] [] [] t86463 = true := by
  decide +kernel
def t86462 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86462_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,10,9,0,3,4] [] [] t86462 = true := by
  decide +kernel
def t86461 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86461_ok : checkTreeNode 12 85 11 [1,0,5,10,6,2,0,9,0,3,4] [] [] t86461 = true := by
  decide +kernel
def t86460 : CertTree := (.advance 0 2 t123495)
theorem t86460_ok : checkTreeNode 12 85 11 [1,10,5,0,6,2,0,9,0,3,4] [] [] t86460 = true := by
  dsimp only [t86460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123495_ok]
  decide +kernel
def t86459 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86459_ok : checkTreeNode 12 85 11 [1,0,5,0,6,2,0,9,0,3,4] [10] [] t86459 = true := by
  decide +kernel
def t86458 : CertTree := (.branch false t123490 [(3,t123491),(6,t123492),(7,t123493),(8,t123494)])
theorem t86458_ok : checkTreeNode 12 85 11 [1,9,5,0,6,2,0,0,0,3,4] [] [] t86458 = true := by
  dsimp only [t86458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123490_ok,t123491_ok,t123492_ok,t123493_ok,t123494_ok]
  decide +kernel
def t50583 : CertTree := (.dual 5000 [(64,p 0x172ce614728f1c831a3082),(577,p 0x1120e60e728d18830e1882),(64,p 0xf1ce60e728b10830e1882),(449,p 0x1e39cc10840e1882)] [])
theorem t50583_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,0,6,9,3,4] [] [] t50583 = true := by
  decide +kernel
def t50582 : CertTree := (.dual 9998 [(161,p 0x2e5a502d271693111c831a3082),(484,p 0x2e5a502d2714930f1c83122082),(1371,p 0x14948910830e1882)] [])
theorem t50582_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,9,6,0,3,4] [] [] t50582 = true := by
  decide +kernel
def t50581 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t50581_ok : checkTreeNode 12 85 10 [1,0,5,9,8,2,0,6,0,3,4] [] [] t50581 = true := by
  decide +kernel
def t50580 : CertTree := (.conflictDup 0 2 4 6)
theorem t50580_ok : checkTreeNode 12 85 10 [1,9,5,0,8,2,0,6,0,3,4] [] [] t50580 = true := by
  decide +kernel
def t50579 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50579_ok : checkTreeNode 12 85 10 [1,0,5,0,8,2,0,6,0,3,4] [9] [] t50579 = true := by
  decide +kernel
def t50578 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t50578_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,0,6,9,3,4] [] [] t50578 = true := by
  decide +kernel
def t50577 : CertTree := (.branch false t86474 [(1,t86475),(4,t86476),(8,t86477)])
theorem t50577_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,9,6,0,3,4] [] [] t50577 = true := by
  dsimp only [t50577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86474_ok,t86475_ok,t86476_ok,t86477_ok]
  decide +kernel
def t50576 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50576_ok : checkTreeNode 12 85 10 [1,0,5,8,9,2,0,6,0,3,4] [] [] t50576 = true := by
  decide +kernel
def t50575 : CertTree := (.dual 10001 [(667,p 0x1729282241cc3c62903146),(1333,p 0xb94941120e61a3148),(1333,p 0x39ce)] [])
theorem t50575_ok : checkTreeNode 12 85 10 [1,9,5,8,0,2,0,6,0,3,4] [] [] t50575 = true := by
  decide +kernel
def t50574 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t50574_ok : checkTreeNode 12 85 10 [1,0,5,8,0,2,0,6,0,3,4] [9] [] t50574 = true := by
  decide +kernel
def t50573 : CertTree := (.branch false t86469 [(3,t86470),(4,t86471),(6,t86472),(8,t86473)])
theorem t50573_ok : checkTreeNode 12 85 10 [1,8,5,0,0,2,0,6,0,3,4] [] [] t50573 = true := by
  dsimp only [t50573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86469_ok,t86470_ok,t86471_ok,t86472_ok,t86473_ok]
  decide +kernel
def t50572 : CertTree := (.dual 10000 [(652,p 0x5cb41c5a0c44f1c83122082),(435,p 0x42103c910830e1882),(1087,p 0x421034910830e1882)] [])
theorem t50572_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,0,9,3,4] [] [] t50572 = true := by
  decide +kernel
def t50571 : CertTree := (.dual 9998 [(161,p 0xb96940b49c5a4c4511c831a3082),(484,p 0xb96940b49c524c44f1c83122082),(1371,p 0x525234910830e1882)] [])
theorem t50571_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,9,0,3,4] [] [] t50571 = true := by
  decide +kernel
def t50570 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d0616829120831e3882),(2,p 0x2a421010840e1882)] [])
theorem t50570_ok : checkTreeNode 12 85 10 [1,0,5,0,9,2,6,0,0,3,4] [] [] t50570 = true := by
  decide +kernel
def t50569 : CertTree := (.branch false t86464 [(1,t86465),(4,t86466),(7,t86467),(8,t86468)])
theorem t50569_ok : checkTreeNode 12 85 10 [1,0,5,9,0,2,6,0,0,3,4] [] [] t50569 = true := by
  dsimp only [t50569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86464_ok,t86465_ok,t86466_ok,t86467_ok,t86468_ok]
  decide +kernel
def t50568 : CertTree := (.dual 3 [(1,p 0x2e89083884187922106)] [])
theorem t50568_ok : checkTreeNode 12 85 10 [1,9,5,0,0,2,6,0,0,3,4] [] [] t50568 = true := by
  decide +kernel
def t50567 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t50567_ok : checkTreeNode 12 85 10 [1,0,5,0,0,2,6,0,0,3,4] [9] [] t50567 = true := by
  decide +kernel
def t50566 : CertTree := (.dual 5000 [(64,p 0x5d72ce614728f1c831a3082),(577,p 0x5d120e60e728d18830e1882),(64,p 0x4cf1ce60e728b10830e1882),(449,p 0x89e39cc10840e1882)] [])
theorem t50566_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,0,9,3,4] [] [] t50566 = true := by
  decide +kernel
def t50565 : CertTree := (.branch false t86459 [(1,t86460),(3,t86461),(6,t86462),(8,t86463)])
theorem t50565_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,9,0,3,4] [] [] t50565 = true := by
  dsimp only [t50565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86459_ok,t86460_ok,t86461_ok,t86462_ok,t86463_ok]
  decide +kernel
def t50564 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d0616829120831e3882),(2,p 0x2a421010840e1882)] [])
theorem t50564_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,9,0,0,3,4] [] [] t50564 = true := by
  decide +kernel
def t50563 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t50563_ok : checkTreeNode 12 85 10 [1,0,5,9,6,2,0,0,0,3,4] [] [] t50563 = true := by
  decide +kernel
def t50562 : CertTree := (.advance 0 2 t86458)
theorem t50562_ok : checkTreeNode 12 85 10 [1,9,5,0,6,2,0,0,0,3,4] [] [] t50562 = true := by
  dsimp only [t50562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86458_ok]
  decide +kernel
def t50561 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50561_ok : checkTreeNode 12 85 10 [1,0,5,0,6,2,0,0,0,3,4] [9] [] t50561 = true := by
  decide +kernel
def t50560 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t50560_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,0,9,3,4] [] [] t50560 = true := by
  decide +kernel
def t50559 : CertTree := (.dual 10000 [(638,p 0x5cb4a05a4e2d262241481ca3162882),(213,p 0x5cb4a05a4e29261e394818a3122082),(1809,p 0xa1082)] [])
theorem t50559_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,9,0,3,4] [] [] t50559 = true := by
  decide +kernel
def t50558 : CertTree := (.conflictDup 2 4 4 6)
theorem t50558_ok : checkTreeNode 12 85 10 [1,0,5,6,9,2,8,0,0,3,4] [] [] t50558 = true := by
  decide +kernel
def t50557 : CertTree := (.conflictDup 0 2 5 7)
theorem t50557_ok : checkTreeNode 12 85 10 [1,9,5,6,0,2,8,0,0,3,4] [] [] t50557 = true := by
  decide +kernel
def t50556 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t50556_ok : checkTreeNode 12 85 10 [1,0,5,6,0,2,8,0,0,3,4] [9] [] t50556 = true := by
  decide +kernel
def t26378 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t26378_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,8,6,3,4] [] [] t26378 = true := by
  decide +kernel
def t26377 : CertTree := (.dual 10004 [(667,p 0x5cb41c5a0c44f1c83122082),(1333,p 0x421034910830e1882),(333,p 0x34910830a1082)] [])
theorem t26377_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,8,0,6,3,4] [] [] t26377 = true := by
  decide +kernel
def t26376 : CertTree := (.dual 4 [(1,p 0x5511ce60e728d10830e1882)] [])
theorem t26376_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,0,0,6,3,4] [] [] t26376 = true := by
  decide +kernel
def t26375 : CertTree := (.conflictDup 2 4 8 11)
theorem t26375_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,0,0,6,3,4] [] [] t26375 = true := by
  decide +kernel
def t26374 : CertTree := (.conflictDup 1 3 8 11)
theorem t26374_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,0,0,6,3,4] [] [] t26374 = true := by
  decide +kernel
def t26373 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t26373_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,0,6,3,4] [8] [] t26373 = true := by
  decide +kernel
def t26372 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t26372_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,6,8,3,4] [] [] t26372 = true := by
  decide +kernel
def t26371 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t26371_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,8,6,0,3,4] [] [] t26371 = true := by
  decide +kernel
def t26370 : CertTree := (.branch false t50579 [(1,t50580),(3,t50581),(6,t50582),(8,t50583)])
theorem t26370_ok : checkTreeNode 12 85 9 [1,0,5,0,8,2,0,6,0,3,4] [] [] t26370 = true := by
  dsimp only [t26370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50579_ok,t50580_ok,t50581_ok,t50582_ok,t50583_ok]
  decide +kernel
def t26369 : CertTree := (.branch false t50574 [(1,t50575),(4,t50576),(6,t50577),(8,t50578)])
theorem t26369_ok : checkTreeNode 12 85 9 [1,0,5,8,0,2,0,6,0,3,4] [] [] t26369 = true := by
  dsimp only [t26369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50574_ok,t50575_ok,t50576_ok,t50577_ok,t50578_ok]
  decide +kernel
def t26368 : CertTree := (.advance 0 2 t50573)
theorem t26368_ok : checkTreeNode 12 85 9 [1,8,5,0,0,2,0,6,0,3,4] [] [] t26368 = true := by
  dsimp only [t26368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50573_ok]
  decide +kernel
def t26367 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t26367_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,0,6,0,3,4] [8] [] t26367 = true := by
  decide +kernel
def t26366 : CertTree := (.branch false t50567 [(1,t50568),(3,t50569),(4,t50570),(7,t50571),(8,t50572)])
theorem t26366_ok : checkTreeNode 12 85 9 [1,0,5,0,0,2,6,0,0,3,4] [] [] t26366 = true := by
  dsimp only [t26366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50567_ok,t50568_ok,t50569_ok,t50570_ok,t50571_ok,t50572_ok]
  decide +kernel
def t26365 : CertTree := (.branch false t50561 [(1,t50562),(3,t50563),(6,t50564),(7,t50565),(8,t50566)])
theorem t26365_ok : checkTreeNode 12 85 9 [1,0,5,0,6,2,0,0,0,3,4] [] [] t26365 = true := by
  dsimp only [t26365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50561_ok,t50562_ok,t50563_ok,t50564_ok,t50565_ok,t50566_ok]
  decide +kernel
def t26364 : CertTree := (.conflictDup 2 4 8 10)
theorem t26364_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,0,8,3,4] [] [] t26364 = true := by
  decide +kernel
def t26363 : CertTree := (.dual 10002 [(294,p 0xb9694172ce62241481ca31a3082),(294,p 0xb96941320e61e314818a3122082),(883,p 0x5ca4a0890730d18a4122082)] [])
theorem t26363_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,8,0,3,4] [] [] t26363 = true := by
  decide +kernel
def t26362 : CertTree := (.branch false t50556 [(1,t50557),(4,t50558),(7,t50559),(8,t50560)])
theorem t26362_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,8,0,0,3,4] [] [] t26362 = true := by
  dsimp only [t26362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50556_ok,t50557_ok,t50558_ok,t50559_ok,t50560_ok]
  decide +kernel
def t26361 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26361_ok : checkTreeNode 12 85 9 [1,0,5,6,8,2,0,0,0,3,4] [] [] t26361 = true := by
  decide +kernel
def t26360 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26360_ok : checkTreeNode 12 85 9 [1,8,5,6,0,2,0,0,0,3,4] [] [] t26360 = true := by
  decide +kernel
def t26359 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t26359_ok : checkTreeNode 12 85 9 [1,0,5,6,0,2,0,0,0,3,4] [8] [] t26359 = true := by
  decide +kernel
def t13078 : CertTree := (.branch false t26373 [(1,t26374),(3,t26375),(4,t26376),(6,t26377),(7,t26378)])
theorem t13078_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,0,6,3,4] [] [] t13078 = true := by
  dsimp only [t13078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26373_ok,t26374_ok,t26375_ok,t26376_ok,t26377_ok,t26378_ok]
  decide +kernel
def t13077 : CertTree := (.branch false t26367 [(1,t26368),(3,t26369),(4,t26370),(6,t26371),(8,t26372)])
theorem t13077_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,6,0,3,4] [] [] t13077 = true := by
  dsimp only [t13077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26367_ok,t26368_ok,t26369_ok,t26370_ok,t26371_ok,t26372_ok]
  decide +kernel
def t13076 : CertTree := (.advance 5 7 t26366)
theorem t13076_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,6,0,0,3,4] [] [] t13076 = true := by
  dsimp only [t13076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26366_ok]
  decide +kernel
def t13075 : CertTree := (.advance 4 6 t26365)
theorem t13075_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,0,0,0,3,4] [] [] t13075 = true := by
  dsimp only [t13075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26365_ok]
  decide +kernel
def t13074 : CertTree := (.branch false t26359 [(1,t26360),(4,t26361),(6,t26362),(7,t26363),(8,t26364)])
theorem t13074_ok : checkTreeNode 12 85 8 [1,0,5,6,0,2,0,0,0,3,4] [] [] t13074 = true := by
  dsimp only [t13074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26359_ok,t26360_ok,t26361_ok,t26362_ok,t26363_ok,t26364_ok]
  decide +kernel
def t5753 : CertTree := (.advance 9 11 t13078)
theorem t5753_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,6,3,4] [] [] t5753 = true := by
  dsimp only [t5753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13078_ok]
  decide +kernel
def t5752 : CertTree := (.advance 9 11 t13077)
theorem t5752_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,6,0,3,4] [] [] t5752 = true := by
  dsimp only [t5752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13077_ok]
  decide +kernel
def t5751 : CertTree := (.advance 9 11 t13076)
theorem t5751_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,6,0,0,3,4] [] [] t5751 = true := by
  dsimp only [t5751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13076_ok]
  decide +kernel
def t5750 : CertTree := (.advance 9 11 t13075)
theorem t5750_ok : checkTreeNode 12 85 7 [1,0,5,0,6,2,0,0,0,3,4] [] [] t5750 = true := by
  dsimp only [t5750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13075_ok]
  decide +kernel
def t5749 : CertTree := (.advance 9 11 t13074)
theorem t5749_ok : checkTreeNode 12 85 7 [1,0,5,6,0,2,0,0,0,3,4] [] [] t5749 = true := by
  dsimp only [t5749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13074_ok]
  decide +kernel
def t5748 : CertTree := (.conflictDup 0 2 9 11)
theorem t5748_ok : checkTreeNode 12 85 7 [1,6,5,0,0,2,0,0,0,3,4] [] [] t5748 = true := by
  decide +kernel
def t5747 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5747_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,0,3,4] [6] [] t5747 = true := by
  decide +kernel
def t2122 : CertTree := (.branch false t5747 [(1,t5748),(3,t5749),(4,t5750),(6,t5751),(7,t5752),(8,t5753)])
theorem t2122_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,0,0,3,4] [] [] t2122 = true := by
  dsimp only [t2122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5747_ok,t5748_ok,t5749_ok,t5750_ok,t5751_ok,t5752_ok,t5753_ok]
  decide +kernel
end Pure12L85
