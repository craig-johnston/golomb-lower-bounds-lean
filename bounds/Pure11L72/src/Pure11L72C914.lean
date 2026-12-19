import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229766 : CertTree := (.conflictDup 0 6 6 10)
theorem t229766_ok : checkTreeNode 11 72 17 [3,2,12,10,1,7,16,6,9,4] [] [] t229766 = true := by
  decide +kernel
def t229765 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229765_ok : checkTreeNode 11 72 17 [3,2,12,10,1,7,0,6,9,4] [16] [] t229765 = true := by
  decide +kernel
def t228342 : CertTree := (.branch false t229765 [(6,t229766)])
theorem t228342_ok : checkTreeNode 11 72 16 [3,2,12,10,1,7,0,6,9,4] [] [] t228342 = true := by
  dsimp only [t228342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229765_ok,t229766_ok]
  decide +kernel
def t225505 : CertTree := (.advance 7 9 t228342)
theorem t225505_ok : checkTreeNode 11 72 15 [3,2,12,10,1,7,0,6,9,4] [] [] t225505 = true := by
  dsimp only [t225505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228342_ok]
  decide +kernel
def t219598 : CertTree := (.advance 1 3 t225505)
theorem t219598_ok : checkTreeNode 11 72 14 [3,2,12,10,1,7,0,6,9,4] [] [] t219598 = true := by
  dsimp only [t219598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225505_ok]
  decide +kernel
def t219597 : CertTree := (.conflictDup 4 7 7 9)
theorem t219597_ok : checkTreeNode 11 72 14 [3,2,7,0,1,10,8,6,13,4] [] [] t219597 = true := by
  decide +kernel
def t219596 : CertTree := (.conflictDup 3 5 6 8)
theorem t219596_ok : checkTreeNode 11 72 14 [3,2,7,13,1,10,8,6,0,4] [] [] t219596 = true := by
  decide +kernel
def t219595 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219595_ok : checkTreeNode 11 72 14 [3,2,7,0,1,10,8,6,0,4] [13] [] t219595 = true := by
  decide +kernel
def t219594 : CertTree := (.conflictDup 4 7 8 10)
theorem t219594_ok : checkTreeNode 11 72 14 [3,2,7,0,1,10,6,8,13,4] [] [] t219594 = true := by
  decide +kernel
def t219593 : CertTree := (.conflictDup 3 5 6 8)
theorem t219593_ok : checkTreeNode 11 72 14 [3,2,7,13,1,10,6,8,0,4] [] [] t219593 = true := by
  decide +kernel
def t219592 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219592_ok : checkTreeNode 11 72 14 [3,2,7,0,1,10,6,8,0,4] [13] [] t219592 = true := by
  decide +kernel
def t206495 : CertTree := (.conflictDup 4 6 7 9)
theorem t206495_ok : checkTreeNode 11 72 13 [3,2,0,9,1,12,8,6,7,4] [] [] t206495 = true := by
  decide +kernel
def t206494 : CertTree := (.conflictDup 0 3 7 10)
theorem t206494_ok : checkTreeNode 11 72 13 [3,2,12,9,1,0,8,6,7,4] [] [] t206494 = true := by
  decide +kernel
def t206493 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206493_ok : checkTreeNode 11 72 13 [3,2,0,9,1,0,8,6,7,4] [12] [] t206493 = true := by
  decide +kernel
def t206492 : CertTree := (.conflictDup 3 5 7 9)
theorem t206492_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,10,6,7,4] [] [] t206492 = true := by
  decide +kernel
def t206491 : CertTree := (.conflictDup 0 3 7 10)
theorem t206491_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,10,6,7,4] [] [] t206491 = true := by
  decide +kernel
def t206490 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206490_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,10,6,7,4] [12] [] t206490 = true := by
  decide +kernel
def t206489 : CertTree := (.conflictDup 4 6 7 9)
theorem t206489_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,10,6,7,4] [] [] t206489 = true := by
  decide +kernel
def t206488 : CertTree := (.conflictDup 0 3 7 10)
theorem t206488_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,10,6,7,4] [] [] t206488 = true := by
  decide +kernel
def t206487 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206487_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,10,6,7,4] [12] [] t206487 = true := by
  decide +kernel
def t206486 : CertTree := (.conflictDup 5 7 7 10)
theorem t206486_ok : checkTreeNode 11 72 13 [3,2,0,10,1,7,12,6,9,4] [] [] t206486 = true := by
  decide +kernel
def t206485 : CertTree := (.advance 8 10 t219598)
theorem t206485_ok : checkTreeNode 11 72 13 [3,2,12,10,1,7,0,6,9,4] [] [] t206485 = true := by
  dsimp only [t206485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219598_ok]
  decide +kernel
def t206484 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t206484_ok : checkTreeNode 11 72 13 [3,2,0,10,1,7,0,6,9,4] [12] [] t206484 = true := by
  decide +kernel
def t206483 : CertTree := (.conflictDup 6 8 8 10)
theorem t206483_ok : checkTreeNode 11 72 13 [3,2,9,0,1,7,10,6,12,4] [] [] t206483 = true := by
  decide +kernel
def t206482 : CertTree := (.conflictDup 1 4 5 8)
theorem t206482_ok : checkTreeNode 11 72 13 [3,2,9,12,1,7,10,6,0,4] [] [] t206482 = true := by
  decide +kernel
def t206481 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206481_ok : checkTreeNode 11 72 13 [3,2,9,0,1,7,10,6,0,4] [12] [] t206481 = true := by
  decide +kernel
def t206480 : CertTree := (.conflictDup 3 6 6 8)
theorem t206480_ok : checkTreeNode 11 72 13 [3,2,0,7,1,10,12,6,9,4] [] [] t206480 = true := by
  decide +kernel
def t206479 : CertTree := (.conflictDup 2 4 7 10)
theorem t206479_ok : checkTreeNode 11 72 13 [3,2,12,7,1,10,0,6,9,4] [] [] t206479 = true := by
  decide +kernel
def t206478 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t206478_ok : checkTreeNode 11 72 13 [3,2,0,7,1,10,0,6,9,4] [12] [] t206478 = true := by
  decide +kernel
def t206477 : CertTree := (.branch false t219595 [(3,t219596),(8,t219597)])
theorem t206477_ok : checkTreeNode 11 72 13 [3,2,7,0,1,10,8,6,0,4] [] [] t206477 = true := by
  dsimp only [t206477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219595_ok,t219596_ok,t219597_ok]
  decide +kernel
def t206476 : CertTree := (.conflictDup 4 7 7 10)
theorem t206476_ok : checkTreeNode 11 72 13 [3,2,0,9,1,12,6,8,7,4] [] [] t206476 = true := by
  decide +kernel
def t206475 : CertTree := (.conflictDup 2 4 6 9)
theorem t206475_ok : checkTreeNode 11 72 13 [3,2,12,9,1,0,6,8,7,4] [] [] t206475 = true := by
  decide +kernel
def t206474 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206474_ok : checkTreeNode 11 72 13 [3,2,0,9,1,0,6,8,7,4] [12] [] t206474 = true := by
  decide +kernel
def t206473 : CertTree := (.conflictDup 3 6 7 10)
theorem t206473_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,6,10,7,4] [] [] t206473 = true := by
  decide +kernel
def t206472 : CertTree := (.conflictDup 0 3 7 9)
theorem t206472_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,6,10,7,4] [] [] t206472 = true := by
  decide +kernel
def t206471 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206471_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,6,10,7,4] [12] [] t206471 = true := by
  decide +kernel
def t206470 : CertTree := (.conflictDup 3 6 7 10)
theorem t206470_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,6,10,7,4] [] [] t206470 = true := by
  decide +kernel
def t206469 : CertTree := (.conflictDup 2 5 7 10)
theorem t206469_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,6,10,7,4] [] [] t206469 = true := by
  decide +kernel
def t206468 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206468_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,6,10,7,4] [12] [] t206468 = true := by
  decide +kernel
def t206467 : CertTree := (.conflictDup 0 3 4 6)
theorem t206467_ok : checkTreeNode 11 72 13 [3,2,8,0,1,12,6,9,7,4] [] [] t206467 = true := by
  decide +kernel
def t206466 : CertTree := (.conflictDup 2 4 7 10)
theorem t206466_ok : checkTreeNode 11 72 13 [3,2,8,12,1,0,6,9,7,4] [] [] t206466 = true := by
  decide +kernel
def t206465 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206465_ok : checkTreeNode 11 72 13 [3,2,8,0,1,0,6,9,7,4] [12] [] t206465 = true := by
  decide +kernel
def t206464 : CertTree := (.conflictDup 3 6 6 8)
theorem t206464_ok : checkTreeNode 11 72 13 [3,2,0,7,1,10,6,12,9,4] [] [] t206464 = true := by
  decide +kernel
def t206463 : CertTree := (.conflictDup 0 3 4 7)
theorem t206463_ok : checkTreeNode 11 72 13 [3,2,12,7,1,10,6,0,9,4] [] [] t206463 = true := by
  decide +kernel
def t206462 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206462_ok : checkTreeNode 11 72 13 [3,2,0,7,1,10,6,0,9,4] [12] [] t206462 = true := by
  decide +kernel
def t206461 : CertTree := (.branch false t219592 [(3,t219593),(8,t219594)])
theorem t206461_ok : checkTreeNode 11 72 13 [3,2,7,0,1,10,6,8,0,4] [] [] t206461 = true := by
  dsimp only [t206461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219592_ok,t219593_ok,t219594_ok]
  decide +kernel
def t181805 : CertTree := (.branch false t206493 [(2,t206494),(5,t206495)])
theorem t181805_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,8,6,7,4] [] [] t181805 = true := by
  dsimp only [t181805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206493_ok,t206494_ok,t206495_ok]
  decide +kernel
def t181804 : CertTree := (.branch false t206490 [(2,t206491),(3,t206492)])
theorem t181804_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,10,6,7,4] [] [] t181804 = true := by
  dsimp only [t181804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206490_ok,t206491_ok,t206492_ok]
  decide +kernel
def t181803 : CertTree := (.branch false t206487 [(2,t206488),(5,t206489)])
theorem t181803_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,10,6,7,4] [] [] t181803 = true := by
  dsimp only [t181803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206487_ok,t206488_ok,t206489_ok]
  decide +kernel
def t181802 : CertTree := (.conflictDup 4 6 8 10)
theorem t181802_ok : checkTreeNode 11 72 12 [3,2,0,9,1,11,7,6,8,4] [] [] t181802 = true := by
  decide +kernel
def t181801 : CertTree := (.conflictDup 0 4 6 10)
theorem t181801_ok : checkTreeNode 11 72 12 [3,2,11,9,1,0,7,6,8,4] [] [] t181801 = true := by
  decide +kernel
def t181800 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181800_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,7,6,8,4] [11] [] t181800 = true := by
  decide +kernel
def t181799 : CertTree := (.conflictDup 3 6 7 10)
theorem t181799_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,7,6,10,4] [] [] t181799 = true := by
  decide +kernel
def t181798 : CertTree := (.conflictDup 2 5 7 10)
theorem t181798_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,7,6,10,4] [] [] t181798 = true := by
  decide +kernel
def t181797 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181797_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,7,6,10,4] [11] [] t181797 = true := by
  decide +kernel
def t181796 : CertTree := (.conflictDup 3 6 7 10)
theorem t181796_ok : checkTreeNode 11 72 12 [3,2,0,11,1,7,10,6,9,4] [] [] t181796 = true := by
  decide +kernel
def t181795 : CertTree := (.conflictDup 1 3 8 10)
theorem t181795_ok : checkTreeNode 11 72 12 [3,2,11,0,1,7,10,6,9,4] [] [] t181795 = true := by
  decide +kernel
def t181794 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181794_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,10,6,9,4] [11] [] t181794 = true := by
  decide +kernel
def t181793 : CertTree := (.branch false t206484 [(2,t206485),(6,t206486)])
theorem t181793_ok : checkTreeNode 11 72 12 [3,2,0,10,1,7,0,6,9,4] [] [] t181793 = true := by
  dsimp only [t181793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206484_ok,t206485_ok,t206486_ok]
  decide +kernel
def t181792 : CertTree := (.conflictDup 3 6 7 9)
theorem t181792_ok : checkTreeNode 11 72 12 [3,2,0,9,1,7,0,6,11,4] [] [] t181792 = true := by
  decide +kernel
def t181791 : CertTree := (.conflictDup 3 6 6 8)
theorem t181791_ok : checkTreeNode 11 72 12 [3,2,0,9,1,7,11,6,0,4] [] [] t181791 = true := by
  decide +kernel
def t181790 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t181790_ok : checkTreeNode 11 72 12 [3,2,11,9,1,7,0,6,0,4] [] [] t181790 = true := by
  decide +kernel
def t181789 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181789_ok : checkTreeNode 11 72 12 [3,2,0,9,1,7,0,6,0,4] [11] [] t181789 = true := by
  decide +kernel
def t181788 : CertTree := (.branch false t206481 [(3,t206482),(8,t206483)])
theorem t181788_ok : checkTreeNode 11 72 12 [3,2,9,0,1,7,10,6,0,4] [] [] t181788 = true := by
  dsimp only [t181788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206481_ok,t206482_ok,t206483_ok]
  decide +kernel
def t181787 : CertTree := (.conflictDup 3 6 7 10)
theorem t181787_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,10,6,9,4] [] [] t181787 = true := by
  decide +kernel
def t181786 : CertTree := (.conflictDup 1 3 8 10)
theorem t181786_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,10,6,9,4] [] [] t181786 = true := by
  decide +kernel
def t181785 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181785_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,10,6,9,4] [11] [] t181785 = true := by
  decide +kernel
def t181784 : CertTree := (.branch false t206478 [(2,t206479),(6,t206480)])
theorem t181784_ok : checkTreeNode 11 72 12 [3,2,0,7,1,10,0,6,9,4] [] [] t181784 = true := by
  dsimp only [t181784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206478_ok,t206479_ok,t206480_ok]
  decide +kernel
def t181783 : CertTree := (.conflictDup 5 7 7 10)
theorem t181783_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,9,6,10,4] [] [] t181783 = true := by
  decide +kernel
def t181782 : CertTree := (.conflictDup 1 4 7 10)
theorem t181782_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,9,6,10,4] [] [] t181782 = true := by
  decide +kernel
def t181781 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181781_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,9,6,10,4] [11] [] t181781 = true := by
  decide +kernel
def t181780 : CertTree := (.conflictDup 3 6 7 9)
theorem t181780_ok : checkTreeNode 11 72 12 [3,2,0,7,1,9,0,6,11,4] [] [] t181780 = true := by
  decide +kernel
def t181779 : CertTree := (.conflictDup 3 6 6 8)
theorem t181779_ok : checkTreeNode 11 72 12 [3,2,0,7,1,9,11,6,0,4] [] [] t181779 = true := by
  decide +kernel
def t181778 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t181778_ok : checkTreeNode 11 72 12 [3,2,11,7,1,9,0,6,0,4] [] [] t181778 = true := by
  decide +kernel
def t181777 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t181777_ok : checkTreeNode 11 72 12 [3,2,0,7,1,9,0,6,0,4] [11] [] t181777 = true := by
  decide +kernel
def t181776 : CertTree := (.advance 0 3 t206477)
theorem t181776_ok : checkTreeNode 11 72 12 [3,2,7,0,1,10,8,6,0,4] [] [] t181776 = true := by
  dsimp only [t181776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206477_ok]
  decide +kernel
def t181775 : CertTree := (.branch false t206474 [(2,t206475),(5,t206476)])
theorem t181775_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,6,8,7,4] [] [] t181775 = true := by
  dsimp only [t181775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206474_ok,t206475_ok,t206476_ok]
  decide +kernel
def t181774 : CertTree := (.branch false t206471 [(2,t206472),(3,t206473)])
theorem t181774_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,6,10,7,4] [] [] t181774 = true := by
  dsimp only [t181774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206471_ok,t206472_ok,t206473_ok]
  decide +kernel
def t181773 : CertTree := (.branch false t206468 [(2,t206469),(5,t206470)])
theorem t181773_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,6,10,7,4] [] [] t181773 = true := by
  dsimp only [t181773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206468_ok,t206469_ok,t206470_ok]
  decide +kernel
def t181772 : CertTree := (.branch false t206465 [(3,t206466),(5,t206467)])
theorem t181772_ok : checkTreeNode 11 72 12 [3,2,8,0,1,0,6,9,7,4] [] [] t181772 = true := by
  dsimp only [t181772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206465_ok,t206466_ok,t206467_ok]
  decide +kernel
def t181771 : CertTree := (.conflictDup 4 6 8 10)
theorem t181771_ok : checkTreeNode 11 72 12 [3,2,0,9,1,11,6,7,8,4] [] [] t181771 = true := by
  decide +kernel
def t181770 : CertTree := (.conflictDup 0 4 6 10)
theorem t181770_ok : checkTreeNode 11 72 12 [3,2,11,9,1,0,6,7,8,4] [] [] t181770 = true := by
  decide +kernel
def t181769 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181769_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,6,7,8,4] [11] [] t181769 = true := by
  decide +kernel
def t181768 : CertTree := (.conflictDup 5 7 7 9)
theorem t181768_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,6,7,10,4] [] [] t181768 = true := by
  decide +kernel
def t181767 : CertTree := (.conflictDup 1 4 7 10)
theorem t181767_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,6,7,10,4] [] [] t181767 = true := by
  decide +kernel
def t181766 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181766_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,6,7,10,4] [11] [] t181766 = true := by
  decide +kernel
def t181765 : CertTree := (.conflictDup 3 6 7 9)
theorem t181765_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,6,10,9,4] [] [] t181765 = true := by
  decide +kernel
def t181764 : CertTree := (.conflictDup 1 3 8 10)
theorem t181764_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,6,10,9,4] [] [] t181764 = true := by
  decide +kernel
def t181763 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181763_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,6,10,9,4] [11] [] t181763 = true := by
  decide +kernel
def t181762 : CertTree := (.branch false t206462 [(2,t206463),(7,t206464)])
theorem t181762_ok : checkTreeNode 11 72 12 [3,2,0,7,1,10,6,0,9,4] [] [] t181762 = true := by
  dsimp only [t181762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206462_ok,t206463_ok,t206464_ok]
  decide +kernel
def t181761 : CertTree := (.conflictDup 3 6 7 9)
theorem t181761_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,6,9,10,4] [] [] t181761 = true := by
  decide +kernel
def t181760 : CertTree := (.conflictDup 0 4 7 10)
theorem t181760_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,6,9,10,4] [] [] t181760 = true := by
  decide +kernel
def t181759 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181759_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,6,9,10,4] [11] [] t181759 = true := by
  decide +kernel
def t181758 : CertTree := (.advance 0 3 t206461)
theorem t181758_ok : checkTreeNode 11 72 12 [3,2,7,0,1,10,6,8,0,4] [] [] t181758 = true := by
  dsimp only [t181758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206461_ok]
  decide +kernel
def t148478 : CertTree := (.advance 8 10 t181805)
theorem t148478_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,8,6,7,4] [] [] t148478 = true := by
  dsimp only [t148478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181805_ok]
  decide +kernel
def t148477 : CertTree := (.advance 8 10 t181804)
theorem t148477_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,10,6,7,4] [] [] t148477 = true := by
  dsimp only [t148477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181804_ok]
  decide +kernel
def t148476 : CertTree := (.conflictDup 3 5 8 10)
theorem t148476_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,0,6,7,4] [] [] t148476 = true := by
  decide +kernel
def t148475 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t148475_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,0,6,7,4] [] [] t148475 = true := by
  decide +kernel
def t148474 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148474_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,6,7,4] [10] [] t148474 = true := by
  decide +kernel
def t148473 : CertTree := (.advance 8 10 t181803)
theorem t148473_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,10,6,7,4] [] [] t148473 = true := by
  dsimp only [t148473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181803_ok]
  decide +kernel
def t148472 : CertTree := (.conflictDup 4 6 8 10)
theorem t148472_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,0,6,7,4] [] [] t148472 = true := by
  decide +kernel
def t148471 : CertTree := (.dual 10000 [(3333,p 0x79a318a),(3334,p 0x1e318c)] [])
theorem t148471_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,0,6,7,4] [] [] t148471 = true := by
  decide +kernel
def t148470 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148470_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,6,7,4] [10] [] t148470 = true := by
  decide +kernel
def t148469 : CertTree := (.branch false t181800 [(2,t181801),(5,t181802)])
theorem t148469_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,7,6,8,4] [] [] t148469 = true := by
  dsimp only [t148469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181800_ok,t181801_ok,t181802_ok]
  decide +kernel
def t148468 : CertTree := (.conflictDup 4 7 7 9)
theorem t148468_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,7,6,10,4] [] [] t148468 = true := by
  decide +kernel
def t148467 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t148467_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,7,6,0,4] [] [] t148467 = true := by
  decide +kernel
def t148466 : CertTree := (.conflictDup 0 3 5 7)
theorem t148466_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,7,6,0,4] [] [] t148466 = true := by
  decide +kernel
def t148465 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148465_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,7,6,0,4] [10] [] t148465 = true := by
  decide +kernel
def t148464 : CertTree := (.branch false t181797 [(2,t181798),(5,t181799)])
theorem t148464_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,7,6,10,4] [] [] t148464 = true := by
  dsimp only [t148464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181797_ok,t181798_ok,t181799_ok]
  decide +kernel
def t148463 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148463_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,7,6,0,4] [] [] t148463 = true := by
  decide +kernel
def t148462 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t148462_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,7,6,0,4] [] [] t148462 = true := by
  decide +kernel
def t148461 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148461_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,7,6,0,4] [10] [] t148461 = true := by
  decide +kernel
def t148460 : CertTree := (.branch false t181794 [(2,t181795),(3,t181796)])
theorem t148460_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,10,6,9,4] [] [] t148460 = true := by
  dsimp only [t148460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181794_ok,t181795_ok,t181796_ok]
  decide +kernel
def t148459 : CertTree := (.advance 3 5 t181793)
theorem t148459_ok : checkTreeNode 11 72 11 [3,2,0,10,1,7,0,6,9,4] [] [] t148459 = true := by
  dsimp only [t148459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181793_ok]
  decide +kernel
def t148458 : CertTree := (.conflictDup 0 3 7 9)
theorem t148458_ok : checkTreeNode 11 72 11 [3,2,10,0,1,7,0,6,9,4] [] [] t148458 = true := by
  decide +kernel
def t148457 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148457_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,0,6,9,4] [10] [] t148457 = true := by
  decide +kernel
def t148456 : CertTree := (.conflictDup 5 7 7 9)
theorem t148456_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,9,6,10,4] [] [] t148456 = true := by
  decide +kernel
def t148455 : CertTree := (.dual 11 [(1,p 0x15292814938a498524a34618828c2)] [])
theorem t148455_ok : checkTreeNode 11 72 11 [3,2,0,10,1,7,9,6,0,4] [] [] t148455 = true := by
  decide +kernel
def t148454 : CertTree := (.conflictDup 0 3 6 8)
theorem t148454_ok : checkTreeNode 11 72 11 [3,2,10,0,1,7,9,6,0,4] [] [] t148454 = true := by
  decide +kernel
def t148453 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148453_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,9,6,0,4] [10] [] t148453 = true := by
  decide +kernel
def t148452 : CertTree := (.branch false t181789 [(2,t181790),(6,t181791),(8,t181792)])
theorem t148452_ok : checkTreeNode 11 72 11 [3,2,0,9,1,7,0,6,0,4] [] [] t148452 = true := by
  dsimp only [t148452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181789_ok,t181790_ok,t181791_ok,t181792_ok]
  decide +kernel
def t148451 : CertTree := (.conflictDup 0 3 8 10)
theorem t148451_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,0,6,10,4] [] [] t148451 = true := by
  decide +kernel
def t148450 : CertTree := (.advance 1 3 t181788)
theorem t148450_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,10,6,0,4] [] [] t148450 = true := by
  dsimp only [t148450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181788_ok]
  decide +kernel
def t148449 : CertTree := (.conflictDup 1 3 3 5)
theorem t148449_ok : checkTreeNode 11 72 11 [3,2,9,10,1,7,0,6,0,4] [] [] t148449 = true := by
  decide +kernel
def t148448 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148448_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,0,6,0,4] [10] [] t148448 = true := by
  decide +kernel
def t148447 : CertTree := (.branch false t181785 [(2,t181786),(5,t181787)])
theorem t148447_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,10,6,9,4] [] [] t148447 = true := by
  dsimp only [t148447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181785_ok,t181786_ok,t181787_ok]
  decide +kernel
def t148446 : CertTree := (.advance 4 6 t181784)
theorem t148446_ok : checkTreeNode 11 72 11 [3,2,0,7,1,10,0,6,9,4] [] [] t148446 = true := by
  dsimp only [t148446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181784_ok]
  decide +kernel
def t148445 : CertTree := (.conflictDup 1 4 7 10)
theorem t148445_ok : checkTreeNode 11 72 11 [3,2,10,7,1,0,0,6,9,4] [] [] t148445 = true := by
  decide +kernel
def t148444 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148444_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,0,6,9,4] [10] [] t148444 = true := by
  decide +kernel
def t148443 : CertTree := (.branch false t181781 [(2,t181782),(5,t181783)])
theorem t148443_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,9,6,10,4] [] [] t148443 = true := by
  dsimp only [t148443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181781_ok,t181782_ok,t181783_ok]
  decide +kernel
def t148442 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148442_ok : checkTreeNode 11 72 11 [3,2,0,7,1,10,9,6,0,4] [] [] t148442 = true := by
  decide +kernel
def t148441 : CertTree := (.conflictDup 0 3 6 8)
theorem t148441_ok : checkTreeNode 11 72 11 [3,2,10,7,1,0,9,6,0,4] [] [] t148441 = true := by
  decide +kernel
def t148440 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148440_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,9,6,0,4] [10] [] t148440 = true := by
  decide +kernel
def t148439 : CertTree := (.branch false t181777 [(2,t181778),(6,t181779),(8,t181780)])
theorem t148439_ok : checkTreeNode 11 72 11 [3,2,0,7,1,9,0,6,0,4] [] [] t148439 = true := by
  dsimp only [t148439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181777_ok,t181778_ok,t181779_ok,t181780_ok]
  decide +kernel
def t148438 : CertTree := (.conflictDup 6 8 8 10)
theorem t148438_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,8,6,10,4] [] [] t148438 = true := by
  decide +kernel
def t148437 : CertTree := (.advance 4 6 t181776)
theorem t148437_ok : checkTreeNode 11 72 11 [3,2,7,0,1,10,8,6,0,4] [] [] t148437 = true := by
  dsimp only [t148437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181776_ok]
  decide +kernel
def t148436 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t148436_ok : checkTreeNode 11 72 11 [3,2,7,10,1,0,8,6,0,4] [] [] t148436 = true := by
  decide +kernel
def t148435 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148435_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,8,6,0,4] [10] [] t148435 = true := by
  decide +kernel
def t148434 : CertTree := (.advance 8 10 t181775)
theorem t148434_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,6,8,7,4] [] [] t148434 = true := by
  dsimp only [t148434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181775_ok]
  decide +kernel
def t148433 : CertTree := (.advance 8 10 t181774)
theorem t148433_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,10,7,4] [] [] t148433 = true := by
  dsimp only [t148433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181774_ok]
  decide +kernel
def t148432 : CertTree := (.conflictDup 3 5 8 10)
theorem t148432_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,6,0,7,4] [] [] t148432 = true := by
  decide +kernel
def t148431 : CertTree := (.conflictDup 0 3 4 7)
theorem t148431_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,6,0,7,4] [] [] t148431 = true := by
  decide +kernel
def t148430 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t148430_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,0,7,4] [10] [] t148430 = true := by
  decide +kernel
def t148429 : CertTree := (.advance 8 10 t181773)
theorem t148429_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,10,7,4] [] [] t148429 = true := by
  dsimp only [t148429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181773_ok]
  decide +kernel
def t148428 : CertTree := (.conflictDup 4 6 8 10)
theorem t148428_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,6,0,7,4] [] [] t148428 = true := by
  decide +kernel
def t148427 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148427_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,6,0,7,4] [] [] t148427 = true := by
  decide +kernel
def t148426 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148426_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,0,7,4] [10] [] t148426 = true := by
  decide +kernel
def t148425 : CertTree := (.advance 8 10 t181772)
theorem t148425_ok : checkTreeNode 11 72 11 [3,2,8,0,1,0,6,9,7,4] [] [] t148425 = true := by
  dsimp only [t148425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181772_ok]
  decide +kernel
def t148424 : CertTree := (.branch false t181769 [(2,t181770),(5,t181771)])
theorem t148424_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,6,7,8,4] [] [] t148424 = true := by
  dsimp only [t148424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181769_ok,t181770_ok,t181771_ok]
  decide +kernel
def t148423 : CertTree := (.conflictDup 1 3 4 6)
theorem t148423_ok : checkTreeNode 11 72 11 [3,2,9,0,1,10,6,7,8,4] [] [] t148423 = true := by
  decide +kernel
def t148422 : CertTree := (.conflictDup 2 4 7 10)
theorem t148422_ok : checkTreeNode 11 72 11 [3,2,9,10,1,0,6,7,8,4] [] [] t148422 = true := by
  decide +kernel
def t148421 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t148421_ok : checkTreeNode 11 72 11 [3,2,9,0,1,0,6,7,8,4] [10] [] t148421 = true := by
  decide +kernel
def t148420 : CertTree := (.conflictDup 5 7 8 10)
theorem t148420_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,7,10,4] [] [] t148420 = true := by
  decide +kernel
def t148419 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t148419_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,6,7,0,4] [] [] t148419 = true := by
  decide +kernel
def t148418 : CertTree := (.conflictDup 0 3 4 7)
theorem t148418_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,6,7,0,4] [] [] t148418 = true := by
  decide +kernel
def t148417 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148417_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,7,0,4] [10] [] t148417 = true := by
  decide +kernel
def t148416 : CertTree := (.branch false t181766 [(2,t181767),(5,t181768)])
theorem t148416_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,7,10,4] [] [] t148416 = true := by
  dsimp only [t148416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181766_ok,t181767_ok,t181768_ok]
  decide +kernel
def t148415 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148415_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,6,7,0,4] [] [] t148415 = true := by
  decide +kernel
def t148414 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t148414_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,6,7,0,4] [] [] t148414 = true := by
  decide +kernel
def t148413 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148413_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,7,0,4] [10] [] t148413 = true := by
  decide +kernel
def t148412 : CertTree := (.conflictDup 4 7 8 10)
theorem t148412_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,6,9,10,4] [] [] t148412 = true := by
  decide +kernel
def t148411 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t148411_ok : checkTreeNode 11 72 11 [3,2,0,10,1,7,6,9,0,4] [] [] t148411 = true := by
  decide +kernel
def t148410 : CertTree := (.conflictDup 0 3 6 8)
theorem t148410_ok : checkTreeNode 11 72 11 [3,2,10,0,1,7,6,9,0,4] [] [] t148410 = true := by
  decide +kernel
def t148409 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t148409_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,6,9,0,4] [10] [] t148409 = true := by
  decide +kernel
def t148408 : CertTree := (.branch false t181763 [(2,t181764),(5,t181765)])
theorem t148408_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,6,10,9,4] [] [] t148408 = true := by
  dsimp only [t148408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181763_ok,t181764_ok,t181765_ok]
  decide +kernel
def t148407 : CertTree := (.advance 4 6 t181762)
theorem t148407_ok : checkTreeNode 11 72 11 [3,2,0,7,1,10,6,0,9,4] [] [] t148407 = true := by
  dsimp only [t148407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181762_ok]
  decide +kernel
def t148406 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t148406_ok : checkTreeNode 11 72 11 [3,2,10,7,1,0,6,0,9,4] [] [] t148406 = true := by
  decide +kernel
def t148405 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148405_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,6,0,9,4] [10] [] t148405 = true := by
  decide +kernel
def t148404 : CertTree := (.branch false t181759 [(2,t181760),(5,t181761)])
theorem t148404_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,6,9,10,4] [] [] t148404 = true := by
  dsimp only [t148404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181759_ok,t181760_ok,t181761_ok]
  decide +kernel
def t148403 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148403_ok : checkTreeNode 11 72 11 [3,2,0,7,1,10,6,9,0,4] [] [] t148403 = true := by
  decide +kernel
def t148402 : CertTree := (.conflictDup 0 3 6 8)
theorem t148402_ok : checkTreeNode 11 72 11 [3,2,10,7,1,0,6,9,0,4] [] [] t148402 = true := by
  decide +kernel
def t148401 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148401_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,6,9,0,4] [10] [] t148401 = true := by
  decide +kernel
def t148400 : CertTree := (.conflictDup 6 8 8 10)
theorem t148400_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,6,8,10,4] [] [] t148400 = true := by
  decide +kernel
def t148399 : CertTree := (.advance 4 6 t181758)
theorem t148399_ok : checkTreeNode 11 72 11 [3,2,7,0,1,10,6,8,0,4] [] [] t148399 = true := by
  dsimp only [t148399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181758_ok]
  decide +kernel
def t148398 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t148398_ok : checkTreeNode 11 72 11 [3,2,7,10,1,0,6,8,0,4] [] [] t148398 = true := by
  decide +kernel
def t148397 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148397_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,6,8,0,4] [10] [] t148397 = true := by
  decide +kernel
def t109118 : CertTree := (.conflictDup 5 7 7 10)
theorem t109118_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,6,7,4] [] [] t109118 = true := by
  decide +kernel
def t109117 : CertTree := (.advance 3 5 t148478)
theorem t109117_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,6,7,4] [] [] t109117 = true := by
  dsimp only [t109117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148478_ok]
  decide +kernel
def t109116 : CertTree := (.conflictDup 1 3 8 10)
theorem t109116_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,6,7,4] [] [] t109116 = true := by
  decide +kernel
def t109115 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109115_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,6,7,4] [9] [] t109115 = true := by
  decide +kernel
def t109114 : CertTree := (.branch false t148474 [(2,t148475),(3,t148476),(6,t148477)])
theorem t109114_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,6,7,4] [] [] t109114 = true := by
  dsimp only [t109114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148474_ok,t148475_ok,t148476_ok,t148477_ok]
  decide +kernel
def t109113 : CertTree := (.branch false t148470 [(2,t148471),(5,t148472),(6,t148473)])
theorem t109113_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,6,7,4] [] [] t109113 = true := by
  dsimp only [t109113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148470_ok,t148471_ok,t148472_ok,t148473_ok]
  decide +kernel
def t109112 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t109112_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,7,6,8,4] [] [] t109112 = true := by
  decide +kernel
def t109111 : CertTree := (.advance 3 5 t148469)
theorem t109111_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,7,6,8,4] [] [] t109111 = true := by
  dsimp only [t109111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148469_ok]
  decide +kernel
def t109110 : CertTree := (.conflictDup 0 3 7 9)
theorem t109110_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,7,6,8,4] [] [] t109110 = true := by
  decide +kernel
def t109109 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109109_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,7,6,8,4] [9] [] t109109 = true := by
  decide +kernel
def t109108 : CertTree := (.branch false t148465 [(2,t148466),(3,t148467),(8,t148468)])
theorem t109108_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,7,6,0,4] [] [] t109108 = true := by
  dsimp only [t109108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148465_ok,t148466_ok,t148467_ok,t148468_ok]
  decide +kernel
def t109107 : CertTree := (.branch false t148461 [(2,t148462),(5,t148463),(8,t148464)])
theorem t109107_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,7,6,0,4] [] [] t109107 = true := by
  dsimp only [t109107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148461_ok,t148462_ok,t148463_ok,t148464_ok]
  decide +kernel
def t109106 : CertTree := (.branch false t148457 [(2,t148458),(3,t148459),(6,t148460)])
theorem t109106_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,6,9,4] [] [] t109106 = true := by
  dsimp only [t109106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148457_ok,t148458_ok,t148459_ok,t148460_ok]
  decide +kernel
def t109105 : CertTree := (.branch false t148453 [(2,t148454),(3,t148455),(8,t148456)])
theorem t109105_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,9,6,0,4] [] [] t109105 = true := by
  dsimp only [t109105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148453_ok,t148454_ok,t148455_ok,t148456_ok]
  decide +kernel
def t109104 : CertTree := (.advance 3 5 t148452)
theorem t109104_ok : checkTreeNode 11 72 10 [3,2,0,9,1,7,0,6,0,4] [] [] t109104 = true := by
  dsimp only [t109104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148452_ok]
  decide +kernel
def t109103 : CertTree := (.branch false t148448 [(3,t148449),(6,t148450),(8,t148451)])
theorem t109103_ok : checkTreeNode 11 72 10 [3,2,9,0,1,7,0,6,0,4] [] [] t109103 = true := by
  dsimp only [t109103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148448_ok,t148449_ok,t148450_ok,t148451_ok]
  decide +kernel
def t109102 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t109102_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,6,0,4] [9] [] t109102 = true := by
  decide +kernel
def t109101 : CertTree := (.branch false t148444 [(2,t148445),(5,t148446),(6,t148447)])
theorem t109101_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,6,9,4] [] [] t109101 = true := by
  dsimp only [t109101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148444_ok,t148445_ok,t148446_ok,t148447_ok]
  decide +kernel
def t109100 : CertTree := (.branch false t148440 [(2,t148441),(5,t148442),(8,t148443)])
theorem t109100_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,9,6,0,4] [] [] t109100 = true := by
  dsimp only [t109100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148440_ok,t148441_ok,t148442_ok,t148443_ok]
  decide +kernel
def t109099 : CertTree := (.advance 4 6 t148439)
theorem t109099_ok : checkTreeNode 11 72 10 [3,2,0,7,1,9,0,6,0,4] [] [] t109099 = true := by
  dsimp only [t109099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148439_ok]
  decide +kernel
def t109098 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109098_ok : checkTreeNode 11 72 10 [3,2,9,7,1,0,0,6,0,4] [] [] t109098 = true := by
  decide +kernel
def t109097 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t109097_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,6,0,4] [9] [] t109097 = true := by
  decide +kernel
def t109096 : CertTree := (.branch false t148435 [(3,t148436),(5,t148437),(8,t148438)])
theorem t109096_ok : checkTreeNode 11 72 10 [3,2,7,0,1,0,8,6,0,4] [] [] t109096 = true := by
  dsimp only [t109096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148435_ok,t148436_ok,t148437_ok,t148438_ok]
  decide +kernel
def t109095 : CertTree := (.conflictDup 5 7 7 9)
theorem t109095_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,6,8,7,4] [] [] t109095 = true := by
  decide +kernel
def t109094 : CertTree := (.advance 3 5 t148434)
theorem t109094_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,6,8,7,4] [] [] t109094 = true := by
  dsimp only [t109094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148434_ok]
  decide +kernel
def t109093 : CertTree := (.conflictDup 1 3 8 10)
theorem t109093_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,6,8,7,4] [] [] t109093 = true := by
  decide +kernel
def t109092 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109092_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,6,8,7,4] [9] [] t109092 = true := by
  decide +kernel
def t109091 : CertTree := (.branch false t148430 [(2,t148431),(3,t148432),(7,t148433)])
theorem t109091_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,6,0,7,4] [] [] t109091 = true := by
  dsimp only [t109091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148430_ok,t148431_ok,t148432_ok,t148433_ok]
  decide +kernel
def t109090 : CertTree := (.branch false t148426 [(2,t148427),(5,t148428),(7,t148429)])
theorem t109090_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,6,0,7,4] [] [] t109090 = true := by
  dsimp only [t109090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148426_ok,t148427_ok,t148428_ok,t148429_ok]
  decide +kernel
def t109089 : CertTree := (.advance 1 3 t148425)
theorem t109089_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,6,9,7,4] [] [] t109089 = true := by
  dsimp only [t109089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148425_ok]
  decide +kernel
def t109088 : CertTree := (.conflictDup 1 3 4 6)
theorem t109088_ok : checkTreeNode 11 72 10 [3,2,8,0,1,9,6,0,7,4] [] [] t109088 = true := by
  decide +kernel
def t109087 : CertTree := (.conflictDup 1 3 3 5)
theorem t109087_ok : checkTreeNode 11 72 10 [3,2,8,9,1,0,6,0,7,4] [] [] t109087 = true := by
  decide +kernel
def t109086 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109086_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,6,0,7,4] [9] [] t109086 = true := by
  decide +kernel
def t109085 : CertTree := (.conflictDup 5 7 7 9)
theorem t109085_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,6,7,8,4] [] [] t109085 = true := by
  decide +kernel
def t109084 : CertTree := (.advance 3 5 t148424)
theorem t109084_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,6,7,8,4] [] [] t109084 = true := by
  dsimp only [t109084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148424_ok]
  decide +kernel
def t109083 : CertTree := (.branch false t148421 [(3,t148422),(5,t148423)])
theorem t109083_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,6,7,8,4] [] [] t109083 = true := by
  dsimp only [t109083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148421_ok,t148422_ok,t148423_ok]
  decide +kernel
def t109082 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109082_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,6,7,8,4] [9] [] t109082 = true := by
  decide +kernel
def t109081 : CertTree := (.branch false t148417 [(2,t148418),(3,t148419),(8,t148420)])
theorem t109081_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,6,7,0,4] [] [] t109081 = true := by
  dsimp only [t109081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148417_ok,t148418_ok,t148419_ok,t148420_ok]
  decide +kernel
def t109080 : CertTree := (.branch false t148413 [(2,t148414),(5,t148415),(8,t148416)])
theorem t109080_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,6,7,0,4] [] [] t109080 = true := by
  dsimp only [t109080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148413_ok,t148414_ok,t148415_ok,t148416_ok]
  decide +kernel
def t109079 : CertTree := (.conflictDup 5 7 8 10)
theorem t109079_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,6,0,9,4] [] [] t109079 = true := by
  decide +kernel
def t109078 : CertTree := (.branch false t148409 [(2,t148410),(3,t148411),(8,t148412)])
theorem t109078_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,6,9,0,4] [] [] t109078 = true := by
  dsimp only [t109078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148409_ok,t148410_ok,t148411_ok,t148412_ok]
  decide +kernel
def t109077 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t109077_ok : checkTreeNode 11 72 10 [3,2,0,9,1,7,6,0,0,4] [] [] t109077 = true := by
  decide +kernel
def t109076 : CertTree := (.conflictDup 0 3 4 7)
theorem t109076_ok : checkTreeNode 11 72 10 [3,2,9,0,1,7,6,0,0,4] [] [] t109076 = true := by
  decide +kernel
def t109075 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t109075_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,6,0,0,4] [9] [] t109075 = true := by
  decide +kernel
def t109074 : CertTree := (.branch false t148405 [(2,t148406),(5,t148407),(7,t148408)])
theorem t109074_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,6,0,9,4] [] [] t109074 = true := by
  dsimp only [t109074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148405_ok,t148406_ok,t148407_ok,t148408_ok]
  decide +kernel
def t109073 : CertTree := (.branch false t148401 [(2,t148402),(5,t148403),(8,t148404)])
theorem t109073_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,6,9,0,4] [] [] t109073 = true := by
  dsimp only [t109073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148401_ok,t148402_ok,t148403_ok,t148404_ok]
  decide +kernel
def t109072 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t109072_ok : checkTreeNode 11 72 10 [3,2,0,7,1,9,6,0,0,4] [] [] t109072 = true := by
  decide +kernel
def t109071 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t109071_ok : checkTreeNode 11 72 10 [3,2,9,7,1,0,6,0,0,4] [] [] t109071 = true := by
  decide +kernel
def t109070 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t109070_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,6,0,0,4] [9] [] t109070 = true := by
  decide +kernel
def t109069 : CertTree := (.branch false t148397 [(3,t148398),(5,t148399),(8,t148400)])
theorem t109069_ok : checkTreeNode 11 72 10 [3,2,7,0,1,0,6,8,0,4] [] [] t109069 = true := by
  dsimp only [t109069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148397_ok,t148398_ok,t148399_ok,t148400_ok]
  decide +kernel
def t69521 : CertTree := (.branch false t109115 [(2,t109116),(3,t109117),(5,t109118)])
theorem t69521_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,6,7,4] [] [] t69521 = true := by
  dsimp only [t69521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109115_ok,t109116_ok,t109117_ok,t109118_ok]
  decide +kernel
def t69520 : CertTree := (.advance 4 6 t109114)
theorem t69520_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,6,7,4] [] [] t69520 = true := by
  dsimp only [t69520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109114_ok]
  decide +kernel
def t69519 : CertTree := (.advance 3 5 t109113)
theorem t69519_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,6,7,4] [] [] t69519 = true := by
  dsimp only [t69519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109113_ok]
  decide +kernel
def t69518 : CertTree := (.conflictDup 0 3 7 9)
theorem t69518_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,6,7,4] [] [] t69518 = true := by
  decide +kernel
def t69517 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69517_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,6,7,4] [8] [] t69517 = true := by
  decide +kernel
def t69516 : CertTree := (.branch false t109109 [(2,t109110),(3,t109111),(5,t109112)])
theorem t69516_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,6,8,4] [] [] t69516 = true := by
  dsimp only [t69516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109109_ok,t109110_ok,t109111_ok,t109112_ok]
  decide +kernel
def t69515 : CertTree := (.advance 4 6 t109108)
theorem t69515_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,7,6,0,4] [] [] t69515 = true := by
  dsimp only [t69515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109108_ok]
  decide +kernel
def t69514 : CertTree := (.advance 3 5 t109107)
theorem t69514_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,7,6,0,4] [] [] t69514 = true := by
  dsimp only [t69514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109107_ok]
  decide +kernel
def t69513 : CertTree := (.conflictDup 0 3 6 8)
theorem t69513_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,7,6,0,4] [] [] t69513 = true := by
  decide +kernel
def t69512 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69512_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,6,0,4] [8] [] t69512 = true := by
  decide +kernel
def t69511 : CertTree := (.branch false t109102 [(2,t109103),(3,t109104),(6,t109105),(8,t109106)])
theorem t69511_ok : checkTreeNode 11 72 9 [3,2,0,0,1,7,0,6,0,4] [] [] t69511 = true := by
  dsimp only [t69511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109102_ok,t109103_ok,t109104_ok,t109105_ok,t109106_ok]
  decide +kernel
def t69510 : CertTree := (.branch false t109097 [(2,t109098),(5,t109099),(6,t109100),(8,t109101)])
theorem t69510_ok : checkTreeNode 11 72 9 [3,2,0,7,1,0,0,6,0,4] [] [] t69510 = true := by
  dsimp only [t69510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109097_ok,t109098_ok,t109099_ok,t109100_ok,t109101_ok]
  decide +kernel
def t69509 : CertTree := (.conflictDup 0 3 8 10)
theorem t69509_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,6,8,4] [] [] t69509 = true := by
  decide +kernel
def t69508 : CertTree := (.advance 1 3 t109096)
theorem t69508_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,8,6,0,4] [] [] t69508 = true := by
  dsimp only [t69508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109096_ok]
  decide +kernel
def t69507 : CertTree := (.conflictDup 1 3 4 6)
theorem t69507_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,0,6,0,4] [] [] t69507 = true := by
  decide +kernel
def t69506 : CertTree := (.conflictDup 1 3 3 5)
theorem t69506_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,0,6,0,4] [] [] t69506 = true := by
  decide +kernel
def t69505 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69505_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,6,0,4] [8] [] t69505 = true := by
  decide +kernel
def t69504 : CertTree := (.branch false t109092 [(2,t109093),(3,t109094),(5,t109095)])
theorem t69504_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,8,7,4] [] [] t69504 = true := by
  dsimp only [t69504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109092_ok,t109093_ok,t109094_ok,t109095_ok]
  decide +kernel
def t69503 : CertTree := (.advance 4 6 t109091)
theorem t69503_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,6,0,7,4] [] [] t69503 = true := by
  dsimp only [t69503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109091_ok]
  decide +kernel
def t69502 : CertTree := (.advance 3 5 t109090)
theorem t69502_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,6,0,7,4] [] [] t69502 = true := by
  dsimp only [t69502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109090_ok]
  decide +kernel
def t69501 : CertTree := (.branch false t109086 [(3,t109087),(5,t109088),(7,t109089)])
theorem t69501_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,6,0,7,4] [] [] t69501 = true := by
  dsimp only [t69501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109086_ok,t109087_ok,t109088_ok,t109089_ok]
  decide +kernel
def t69500 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69500_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,0,7,4] [8] [] t69500 = true := by
  decide +kernel
def t69499 : CertTree := (.branch false t109082 [(2,t109083),(3,t109084),(5,t109085)])
theorem t69499_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,7,8,4] [] [] t69499 = true := by
  dsimp only [t69499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109082_ok,t109083_ok,t109084_ok,t109085_ok]
  decide +kernel
def t69498 : CertTree := (.advance 4 6 t109081)
theorem t69498_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,6,7,0,4] [] [] t69498 = true := by
  dsimp only [t69498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109081_ok]
  decide +kernel
def t69497 : CertTree := (.advance 3 5 t109080)
theorem t69497_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,6,7,0,4] [] [] t69497 = true := by
  dsimp only [t69497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109080_ok]
  decide +kernel
def t69496 : CertTree := (.conflictDup 0 3 6 8)
theorem t69496_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,6,7,0,4] [] [] t69496 = true := by
  decide +kernel
def t69495 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69495_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,7,0,4] [8] [] t69495 = true := by
  decide +kernel
def t69494 : CertTree := (.branch false t109075 [(2,t109076),(3,t109077),(7,t109078),(8,t109079)])
theorem t69494_ok : checkTreeNode 11 72 9 [3,2,0,0,1,7,6,0,0,4] [] [] t69494 = true := by
  dsimp only [t69494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109075_ok,t109076_ok,t109077_ok,t109078_ok,t109079_ok]
  decide +kernel
def t69493 : CertTree := (.branch false t109070 [(2,t109071),(5,t109072),(7,t109073),(8,t109074)])
theorem t69493_ok : checkTreeNode 11 72 9 [3,2,0,7,1,0,6,0,0,4] [] [] t69493 = true := by
  dsimp only [t69493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109070_ok,t109071_ok,t109072_ok,t109073_ok,t109074_ok]
  decide +kernel
def t69492 : CertTree := (.conflictDup 0 3 8 10)
theorem t69492_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,0,8,4] [] [] t69492 = true := by
  decide +kernel
def t69491 : CertTree := (.advance 1 3 t109069)
theorem t69491_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,8,0,4] [] [] t69491 = true := by
  dsimp only [t69491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109069_ok]
  decide +kernel
def t69490 : CertTree := (.conflictDup 1 3 4 6)
theorem t69490_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,6,0,0,4] [] [] t69490 = true := by
  decide +kernel
def t69489 : CertTree := (.conflictDup 1 3 3 5)
theorem t69489_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,6,0,0,4] [] [] t69489 = true := by
  decide +kernel
def t69488 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69488_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,0,0,4] [8] [] t69488 = true := by
  decide +kernel
def t37658 : CertTree := (.branch false t69517 [(2,t69518),(3,t69519),(5,t69520),(6,t69521)])
theorem t37658_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,6,7,4] [] [] t37658 = true := by
  dsimp only [t37658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69517_ok,t69518_ok,t69519_ok,t69520_ok,t69521_ok]
  decide +kernel
def t37657 : CertTree := (.branch false t69512 [(2,t69513),(3,t69514),(5,t69515),(8,t69516)])
theorem t37657_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,6,0,4] [] [] t37657 = true := by
  dsimp only [t37657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69512_ok,t69513_ok,t69514_ok,t69515_ok,t69516_ok]
  decide +kernel
def t37656 : CertTree := (.advance 4 6 t69511)
theorem t37656_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,6,0,4] [] [] t37656 = true := by
  dsimp only [t37656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69511_ok]
  decide +kernel
def t37655 : CertTree := (.advance 3 5 t69510)
theorem t37655_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,6,0,4] [] [] t37655 = true := by
  dsimp only [t37655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69510_ok]
  decide +kernel
def t37654 : CertTree := (.branch false t69505 [(3,t69506),(5,t69507),(6,t69508),(8,t69509)])
theorem t37654_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,6,0,4] [] [] t37654 = true := by
  dsimp only [t37654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69505_ok,t69506_ok,t69507_ok,t69508_ok,t69509_ok]
  decide +kernel
def t37653 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t37653_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,6,0,4] [7] [] t37653 = true := by
  decide +kernel
def t37652 : CertTree := (.branch false t69500 [(2,t69501),(3,t69502),(5,t69503),(7,t69504)])
theorem t37652_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,0,7,4] [] [] t37652 = true := by
  dsimp only [t37652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69500_ok,t69501_ok,t69502_ok,t69503_ok,t69504_ok]
  decide +kernel
def t37651 : CertTree := (.branch false t69495 [(2,t69496),(3,t69497),(5,t69498),(8,t69499)])
theorem t37651_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,7,0,4] [] [] t37651 = true := by
  dsimp only [t37651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69495_ok,t69496_ok,t69497_ok,t69498_ok,t69499_ok]
  decide +kernel
def t37650 : CertTree := (.advance 4 6 t69494)
theorem t37650_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,6,0,0,4] [] [] t37650 = true := by
  dsimp only [t37650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69494_ok]
  decide +kernel
def t37649 : CertTree := (.advance 3 5 t69493)
theorem t37649_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,6,0,0,4] [] [] t37649 = true := by
  dsimp only [t37649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69493_ok]
  decide +kernel
def t37648 : CertTree := (.branch false t69488 [(3,t69489),(5,t69490),(7,t69491),(8,t69492)])
theorem t37648_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,6,0,0,4] [] [] t37648 = true := by
  dsimp only [t37648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69488_ok,t69489_ok,t69490_ok,t69491_ok,t69492_ok]
  decide +kernel
def t37647 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37647_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,0,0,4] [7] [] t37647 = true := by
  decide +kernel
def t17667 : CertTree := (.branch false t37653 [(2,t37654),(3,t37655),(5,t37656),(6,t37657),(8,t37658)])
theorem t17667_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,6,0,4] [] [] t17667 = true := by
  dsimp only [t17667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37653_ok,t37654_ok,t37655_ok,t37656_ok,t37657_ok,t37658_ok]
  decide +kernel
def t17666 : CertTree := (.branch false t37647 [(2,t37648),(3,t37649),(5,t37650),(7,t37651),(8,t37652)])
theorem t17666_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,6,0,0,4] [] [] t17666 = true := by
  dsimp only [t17666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37647_ok,t37648_ok,t37649_ok,t37650_ok,t37651_ok,t37652_ok]
  decide +kernel
end Pure11L72
