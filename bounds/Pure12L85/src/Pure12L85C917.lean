import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208524 : CertTree := (.conflictDup 2 4 8 10)
theorem t208524_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,0,9,15,4,3] [] [] t208524 = true := by
  decide +kernel
def t208523 : CertTree := (.conflictDup 1 4 6 8)
theorem t208523_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,15,9,0,4,3] [] [] t208523 = true := by
  decide +kernel
def t208522 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t208522_ok : checkTreeNode 12 85 16 [1,5,8,11,10,2,0,9,0,4,3] [15] [] t208522 = true := by
  decide +kernel
def t202480 : CertTree := (.conflictDup 4 6 8 11)
theorem t202480_ok : checkTreeNode 12 85 15 [1,5,0,8,14,2,10,11,9,4,3] [] [] t202480 = true := by
  decide +kernel
def t202479 : CertTree := (.conflictDup 1 4 7 11)
theorem t202479_ok : checkTreeNode 12 85 15 [1,5,14,8,0,2,10,11,9,4,3] [] [] t202479 = true := by
  decide +kernel
def t202478 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202478_ok : checkTreeNode 12 85 15 [1,5,0,8,0,2,10,11,9,4,3] [14] [] t202478 = true := by
  decide +kernel
def t202477 : CertTree := (.conflictDup 4 7 8 11)
theorem t202477_ok : checkTreeNode 12 85 15 [1,5,0,8,10,2,9,13,14,4,3] [] [] t202477 = true := by
  decide +kernel
def t202476 : CertTree := (.conflictDup 2 4 6 8)
theorem t202476_ok : checkTreeNode 12 85 15 [1,5,14,8,10,2,9,13,0,4,3] [] [] t202476 = true := by
  decide +kernel
def t202475 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202475_ok : checkTreeNode 12 85 15 [1,5,0,8,10,2,9,13,0,4,3] [14] [] t202475 = true := by
  decide +kernel
def t202474 : CertTree := (.conflictDup 4 7 8 11)
theorem t202474_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,13,14,4,3] [] [] t202474 = true := by
  decide +kernel
def t202473 : CertTree := (.conflictDup 1 3 3 6)
theorem t202473_ok : checkTreeNode 12 85 15 [1,5,14,8,9,2,10,13,0,4,3] [] [] t202473 = true := by
  decide +kernel
def t202472 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202472_ok : checkTreeNode 12 85 15 [1,5,0,8,9,2,10,13,0,4,3] [14] [] t202472 = true := by
  decide +kernel
def t202471 : CertTree := (.branch false t208522 [(6,t208523),(8,t208524)])
theorem t202471_ok : checkTreeNode 12 85 15 [1,5,8,11,10,2,0,9,0,4,3] [] [] t202471 = true := by
  dsimp only [t202471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208522_ok,t208523_ok,t208524_ok]
  decide +kernel
def t202395 : CertTree := (.conflictDup 4 7 8 11)
theorem t202395_ok : checkTreeNode 12 85 15 [1,5,0,13,10,2,9,8,14,3,4] [] [] t202395 = true := by
  decide +kernel
def t202394 : CertTree := (.conflictDup 1 3 5 8)
theorem t202394_ok : checkTreeNode 12 85 15 [1,5,14,13,10,2,9,8,0,3,4] [] [] t202394 = true := by
  decide +kernel
def t202393 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202393_ok : checkTreeNode 12 85 15 [1,5,0,13,10,2,9,8,0,3,4] [14] [] t202393 = true := by
  decide +kernel
def t202392 : CertTree := (.conflictDup 4 7 8 11)
theorem t202392_ok : checkTreeNode 12 85 15 [1,5,0,13,9,2,10,8,14,3,4] [] [] t202392 = true := by
  decide +kernel
def t202391 : CertTree := (.conflictDup 0 3 5 8)
theorem t202391_ok : checkTreeNode 12 85 15 [1,5,14,13,9,2,10,8,0,3,4] [] [] t202391 = true := by
  decide +kernel
def t202390 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202390_ok : checkTreeNode 12 85 15 [1,5,0,13,9,2,10,8,0,3,4] [14] [] t202390 = true := by
  decide +kernel
def t188857 : CertTree := (.branch false t202478 [(2,t202479),(4,t202480)])
theorem t188857_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,10,11,9,4,3] [] [] t188857 = true := by
  dsimp only [t188857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202478_ok,t202479_ok,t202480_ok]
  decide +kernel
def t188856 : CertTree := (.conflictDup 4 6 8 10)
theorem t188856_ok : checkTreeNode 12 85 14 [1,5,0,8,13,2,10,9,11,4,3] [] [] t188856 = true := by
  decide +kernel
def t188855 : CertTree := (.conflictDup 1 3 8 11)
theorem t188855_ok : checkTreeNode 12 85 14 [1,5,13,8,0,2,10,9,11,4,3] [] [] t188855 = true := by
  decide +kernel
def t188854 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188854_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,10,9,11,4,3] [13] [] t188854 = true := by
  decide +kernel
def t188853 : CertTree := (.conflictDup 3 6 8 11)
theorem t188853_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,0,9,13,4,3] [] [] t188853 = true := by
  decide +kernel
def t188852 : CertTree := (.conflictDup 1 4 5 8)
theorem t188852_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,13,9,0,4,3] [] [] t188852 = true := by
  decide +kernel
def t188851 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188851_ok : checkTreeNode 12 85 14 [1,5,11,8,10,2,0,9,0,4,3] [13] [] t188851 = true := by
  decide +kernel
def t188850 : CertTree := (.conflictDup 3 5 6 8)
theorem t188850_ok : checkTreeNode 12 85 14 [1,5,0,8,13,2,9,12,10,4,3] [] [] t188850 = true := by
  decide +kernel
def t188849 : CertTree := (.conflictDup 1 4 7 10)
theorem t188849_ok : checkTreeNode 12 85 14 [1,5,13,8,0,2,9,12,10,4,3] [] [] t188849 = true := by
  decide +kernel
def t188848 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188848_ok : checkTreeNode 12 85 14 [1,5,0,8,0,2,9,12,10,4,3] [13] [] t188848 = true := by
  decide +kernel
def t188847 : CertTree := (.conflictDup 3 5 8 11)
theorem t188847_ok : checkTreeNode 12 85 14 [1,5,0,8,12,2,9,10,13,4,3] [] [] t188847 = true := by
  decide +kernel
def t188846 : CertTree := (.conflictDup 0 3 6 8)
theorem t188846_ok : checkTreeNode 12 85 14 [1,5,13,8,12,2,9,10,0,4,3] [] [] t188846 = true := by
  decide +kernel
def t188845 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188845_ok : checkTreeNode 12 85 14 [1,5,0,8,12,2,9,10,0,4,3] [13] [] t188845 = true := by
  decide +kernel
def t188844 : CertTree := (.conflictDup 2 4 8 11)
theorem t188844_ok : checkTreeNode 12 85 14 [1,5,12,8,0,2,9,10,13,4,3] [] [] t188844 = true := by
  decide +kernel
def t188843 : CertTree := (.conflictDup 3 5 5 8)
theorem t188843_ok : checkTreeNode 12 85 14 [1,5,12,8,13,2,9,10,0,4,3] [] [] t188843 = true := by
  decide +kernel
def t188842 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188842_ok : checkTreeNode 12 85 14 [1,5,12,8,0,2,9,10,0,4,3] [13] [] t188842 = true := by
  decide +kernel
def t188841 : CertTree := (.conflictDup 3 6 8 11)
theorem t188841_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,0,13,4,3] [] [] t188841 = true := by
  decide +kernel
def t188840 : CertTree := (.branch false t202475 [(2,t202476),(8,t202477)])
theorem t188840_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,13,0,4,3] [] [] t188840 = true := by
  dsimp only [t188840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202475_ok,t202476_ok,t202477_ok]
  decide +kernel
def t188839 : CertTree := (.conflictDup 2 4 4 7)
theorem t188839_ok : checkTreeNode 12 85 14 [1,5,13,8,10,2,9,0,0,4,3] [] [] t188839 = true := by
  decide +kernel
def t188838 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188838_ok : checkTreeNode 12 85 14 [1,5,0,8,10,2,9,0,0,4,3] [13] [] t188838 = true := by
  decide +kernel
def t188837 : CertTree := (.conflictDup 3 5 8 10)
theorem t188837_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,12,10,13,4,3] [] [] t188837 = true := by
  decide +kernel
def t188836 : CertTree := (.conflictDup 0 3 3 6)
theorem t188836_ok : checkTreeNode 12 85 14 [1,5,13,8,9,2,12,10,0,4,3] [] [] t188836 = true := by
  decide +kernel
def t188835 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188835_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,12,10,0,4,3] [13] [] t188835 = true := by
  decide +kernel
def t188834 : CertTree := (.conflictDup 3 5 8 10)
theorem t188834_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,0,13,4,3] [] [] t188834 = true := by
  decide +kernel
def t188833 : CertTree := (.branch false t202472 [(2,t202473),(8,t202474)])
theorem t188833_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,13,0,4,3] [] [] t188833 = true := by
  dsimp only [t188833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202472_ok,t202473_ok,t202474_ok]
  decide +kernel
def t188832 : CertTree := (.conflictDup 2 4 4 7)
theorem t188832_ok : checkTreeNode 12 85 14 [1,5,13,8,9,2,10,0,0,4,3] [] [] t188832 = true := by
  decide +kernel
def t188831 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t188831_ok : checkTreeNode 12 85 14 [1,5,0,8,9,2,10,0,0,4,3] [13] [] t188831 = true := by
  decide +kernel
def t188830 : CertTree := (.advance 0 3 t202471)
theorem t188830_ok : checkTreeNode 12 85 14 [1,5,8,11,10,2,0,9,0,4,3] [] [] t188830 = true := by
  dsimp only [t188830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202471_ok]
  decide +kernel
def t188581 : CertTree := (.conflictDup 4 6 8 11)
theorem t188581_ok : checkTreeNode 12 85 14 [1,5,0,9,13,2,12,10,8,3,4] [] [] t188581 = true := by
  decide +kernel
def t188580 : CertTree := (.conflictDup 1 3 7 9)
theorem t188580_ok : checkTreeNode 12 85 14 [1,5,13,9,0,2,12,10,8,3,4] [] [] t188580 = true := by
  decide +kernel
def t188579 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188579_ok : checkTreeNode 12 85 14 [1,5,0,9,0,2,12,10,8,3,4] [13] [] t188579 = true := by
  decide +kernel
def t188578 : CertTree := (.conflictDup 4 7 7 9)
theorem t188578_ok : checkTreeNode 12 85 14 [1,5,0,0,10,2,9,8,13,3,4] [] [] t188578 = true := by
  decide +kernel
def t188577 : CertTree := (.branch false t202393 [(2,t202394),(8,t202395)])
theorem t188577_ok : checkTreeNode 12 85 14 [1,5,0,13,10,2,9,8,0,3,4] [] [] t188577 = true := by
  dsimp only [t188577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202393_ok,t202394_ok,t202395_ok]
  decide +kernel
def t188576 : CertTree := (.conflictDup 0 3 5 8)
theorem t188576_ok : checkTreeNode 12 85 14 [1,5,13,0,10,2,9,8,0,3,4] [] [] t188576 = true := by
  decide +kernel
def t188575 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t188575_ok : checkTreeNode 12 85 14 [1,5,0,0,10,2,9,8,0,3,4] [13] [] t188575 = true := by
  decide +kernel
def t188574 : CertTree := (.conflictDup 3 6 7 10)
theorem t188574_ok : checkTreeNode 12 85 14 [1,5,0,10,12,2,9,8,13,3,4] [] [] t188574 = true := by
  decide +kernel
def t188573 : CertTree := (.conflictDup 0 3 5 8)
theorem t188573_ok : checkTreeNode 12 85 14 [1,5,13,10,12,2,9,8,0,3,4] [] [] t188573 = true := by
  decide +kernel
def t188572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188572_ok : checkTreeNode 12 85 14 [1,5,0,10,12,2,9,8,0,3,4] [13] [] t188572 = true := by
  decide +kernel
def t188571 : CertTree := (.conflictDup 0 3 8 10)
theorem t188571_ok : checkTreeNode 12 85 14 [1,5,10,12,0,2,9,8,13,3,4] [] [] t188571 = true := by
  decide +kernel
def t188570 : CertTree := (.conflictDup 1 3 4 6)
theorem t188570_ok : checkTreeNode 12 85 14 [1,5,10,12,13,2,9,8,0,3,4] [] [] t188570 = true := by
  decide +kernel
def t188569 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188569_ok : checkTreeNode 12 85 14 [1,5,10,12,0,2,9,8,0,3,4] [13] [] t188569 = true := by
  decide +kernel
def t188568 : CertTree := (.conflictDup 5 8 8 11)
theorem t188568_ok : checkTreeNode 12 85 14 [1,5,0,0,9,2,10,8,13,3,4] [] [] t188568 = true := by
  decide +kernel
def t188567 : CertTree := (.branch false t202390 [(2,t202391),(8,t202392)])
theorem t188567_ok : checkTreeNode 12 85 14 [1,5,0,13,9,2,10,8,0,3,4] [] [] t188567 = true := by
  dsimp only [t188567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202390_ok,t202391_ok,t202392_ok]
  decide +kernel
def t188566 : CertTree := (.conflictDup 1 3 6 8)
theorem t188566_ok : checkTreeNode 12 85 14 [1,5,13,0,9,2,10,8,0,3,4] [] [] t188566 = true := by
  decide +kernel
def t188565 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t188565_ok : checkTreeNode 12 85 14 [1,5,0,0,9,2,10,8,0,3,4] [13] [] t188565 = true := by
  decide +kernel
def t188564 : CertTree := (.conflictDup 6 8 8 11)
theorem t188564_ok : checkTreeNode 12 85 14 [1,5,0,10,9,2,12,8,13,3,4] [] [] t188564 = true := by
  decide +kernel
def t188563 : CertTree := (.conflictDup 2 4 4 7)
theorem t188563_ok : checkTreeNode 12 85 14 [1,5,13,10,9,2,12,8,0,3,4] [] [] t188563 = true := by
  decide +kernel
def t188562 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188562_ok : checkTreeNode 12 85 14 [1,5,0,10,9,2,12,8,0,3,4] [13] [] t188562 = true := by
  decide +kernel
def t188561 : CertTree := (.conflictDup 0 4 7 11)
theorem t188561_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,0,8,13,3,4] [] [] t188561 = true := by
  decide +kernel
def t188560 : CertTree := (.conflictDup 3 6 6 8)
theorem t188560_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,13,8,0,3,4] [] [] t188560 = true := by
  decide +kernel
def t188559 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188559_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,0,8,0,3,4] [13] [] t188559 = true := by
  decide +kernel
def t188558 : CertTree := (.conflictDup 6 8 8 11)
theorem t188558_ok : checkTreeNode 12 85 14 [1,5,10,0,9,2,12,8,13,3,4] [] [] t188558 = true := by
  decide +kernel
def t188557 : CertTree := (.conflictDup 3 5 5 8)
theorem t188557_ok : checkTreeNode 12 85 14 [1,5,10,13,9,2,12,8,0,3,4] [] [] t188557 = true := by
  decide +kernel
def t188556 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188556_ok : checkTreeNode 12 85 14 [1,5,10,0,9,2,12,8,0,3,4] [13] [] t188556 = true := by
  decide +kernel
def t188555 : CertTree := (.conflictDup 0 3 8 10)
theorem t188555_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,0,8,13,3,4] [] [] t188555 = true := by
  decide +kernel
def t188554 : CertTree := (.conflictDup 3 5 6 8)
theorem t188554_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,13,8,0,3,4] [] [] t188554 = true := by
  decide +kernel
def t188553 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188553_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,0,8,0,3,4] [13] [] t188553 = true := by
  decide +kernel
def t188552 : CertTree := (.conflictDup 2 4 8 11)
theorem t188552_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,0,8,13,3,4] [] [] t188552 = true := by
  decide +kernel
def t188551 : CertTree := (.conflictDup 3 6 6 8)
theorem t188551_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,13,8,0,3,4] [] [] t188551 = true := by
  decide +kernel
def t188550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188550_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,0,8,0,3,4] [13] [] t188550 = true := by
  decide +kernel
def t188549 : CertTree := (.conflictDup 2 4 8 11)
theorem t188549_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,0,8,13,3,4] [] [] t188549 = true := by
  decide +kernel
def t188548 : CertTree := (.conflictDup 3 5 6 8)
theorem t188548_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,13,8,0,3,4] [] [] t188548 = true := by
  decide +kernel
def t188547 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188547_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,0,8,0,3,4] [13] [] t188547 = true := by
  decide +kernel
def t162125 : CertTree := (.advance 8 10 t188857)
theorem t162125_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,10,11,9,4,3] [] [] t162125 = true := by
  dsimp only [t162125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188857_ok]
  decide +kernel
def t162124 : CertTree := (.conflictDup 4 6 8 10)
theorem t162124_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,11,9,10,4,3] [] [] t162124 = true := by
  decide +kernel
def t162123 : CertTree := (.conflictDup 1 3 8 11)
theorem t162123_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,11,9,10,4,3] [] [] t162123 = true := by
  decide +kernel
def t162122 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162122_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,11,9,10,4,3] [12] [] t162122 = true := by
  decide +kernel
def t162121 : CertTree := (.branch false t188854 [(2,t188855),(4,t188856)])
theorem t162121_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,10,9,11,4,3] [] [] t162121 = true := by
  dsimp only [t162121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188854_ok,t188855_ok,t188856_ok]
  decide +kernel
def t162120 : CertTree := (.branch false t188851 [(6,t188852),(8,t188853)])
theorem t162120_ok : checkTreeNode 12 85 13 [1,5,11,8,10,2,0,9,0,4,3] [] [] t162120 = true := by
  dsimp only [t162120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188851_ok,t188852_ok,t188853_ok]
  decide +kernel
def t162119 : CertTree := (.conflictDup 0 3 8 10)
theorem t162119_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,11,9,12,4,3] [] [] t162119 = true := by
  decide +kernel
def t162118 : CertTree := (.conflictDup 3 5 6 8)
theorem t162118_ok : checkTreeNode 12 85 13 [1,5,10,8,12,2,11,9,0,4,3] [] [] t162118 = true := by
  decide +kernel
def t162117 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t162117_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,11,9,0,4,3] [12] [] t162117 = true := by
  decide +kernel
def t162116 : CertTree := (.conflictDup 3 5 8 11)
theorem t162116_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,0,9,12,4,3] [] [] t162116 = true := by
  decide +kernel
def t162115 : CertTree := (.conflictDup 3 6 6 8)
theorem t162115_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,12,9,0,4,3] [] [] t162115 = true := by
  decide +kernel
def t162114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162114_ok : checkTreeNode 12 85 13 [1,5,10,8,11,2,0,9,0,4,3] [12] [] t162114 = true := by
  decide +kernel
def t162113 : CertTree := (.branch false t188848 [(2,t188849),(4,t188850)])
theorem t162113_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,12,10,4,3] [] [] t162113 = true := by
  dsimp only [t162113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188848_ok,t188849_ok,t188850_ok]
  decide +kernel
def t162112 : CertTree := (.conflictDup 4 6 8 10)
theorem t162112_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,9,0,10,4,3] [] [] t162112 = true := by
  decide +kernel
def t162111 : CertTree := (.conflictDup 1 3 8 11)
theorem t162111_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,9,0,10,4,3] [] [] t162111 = true := by
  decide +kernel
def t162110 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162110_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,0,10,4,3] [12] [] t162110 = true := by
  decide +kernel
def t162109 : CertTree := (.conflictDup 6 8 8 11)
theorem t162109_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,10,12,4,3] [] [] t162109 = true := by
  decide +kernel
def t162108 : CertTree := (.branch false t188845 [(2,t188846),(8,t188847)])
theorem t162108_ok : checkTreeNode 12 85 13 [1,5,0,8,12,2,9,10,0,4,3] [] [] t162108 = true := by
  dsimp only [t162108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188845_ok,t188846_ok,t188847_ok]
  decide +kernel
def t162107 : CertTree := (.branch false t188842 [(4,t188843),(8,t188844)])
theorem t162107_ok : checkTreeNode 12 85 13 [1,5,12,8,0,2,9,10,0,4,3] [] [] t162107 = true := by
  dsimp only [t162107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188842_ok,t188843_ok,t188844_ok]
  decide +kernel
def t162106 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162106_ok : checkTreeNode 12 85 13 [1,5,0,8,0,2,9,10,0,4,3] [12] [] t162106 = true := by
  decide +kernel
def t162105 : CertTree := (.branch false t188838 [(2,t188839),(7,t188840),(8,t188841)])
theorem t162105_ok : checkTreeNode 12 85 13 [1,5,0,8,10,2,9,0,0,4,3] [] [] t162105 = true := by
  dsimp only [t162105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188838_ok,t188839_ok,t188840_ok,t188841_ok]
  decide +kernel
def t162104 : CertTree := (.conflictDup 0 3 8 10)
theorem t162104_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,0,12,4,3] [] [] t162104 = true := by
  decide +kernel
def t162103 : CertTree := (.conflictDup 1 4 5 8)
theorem t162103_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,12,0,4,3] [] [] t162103 = true := by
  decide +kernel
def t162102 : CertTree := (.conflictDup 1 4 4 7)
theorem t162102_ok : checkTreeNode 12 85 13 [1,5,10,8,12,2,9,0,0,4,3] [] [] t162102 = true := by
  decide +kernel
def t162101 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162101_ok : checkTreeNode 12 85 13 [1,5,10,8,0,2,9,0,0,4,3] [12] [] t162101 = true := by
  decide +kernel
def t162100 : CertTree := (.conflictDup 3 6 8 11)
theorem t162100_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,10,12,4,3] [] [] t162100 = true := by
  decide +kernel
def t162099 : CertTree := (.branch false t188835 [(2,t188836),(8,t188837)])
theorem t162099_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,12,10,0,4,3] [] [] t162099 = true := by
  dsimp only [t162099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188835_ok,t188836_ok,t188837_ok]
  decide +kernel
def t162098 : CertTree := (.conflictDup 1 3 3 5)
theorem t162098_ok : checkTreeNode 12 85 13 [1,5,12,8,9,2,0,10,0,4,3] [] [] t162098 = true := by
  decide +kernel
def t162097 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162097_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,0,10,0,4,3] [12] [] t162097 = true := by
  decide +kernel
def t162096 : CertTree := (.branch false t188831 [(2,t188832),(7,t188833),(8,t188834)])
theorem t162096_ok : checkTreeNode 12 85 13 [1,5,0,8,9,2,10,0,0,4,3] [] [] t162096 = true := by
  dsimp only [t162096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188831_ok,t188832_ok,t188833_ok,t188834_ok]
  decide +kernel
def t162095 : CertTree := (.advance 1 3 t188830)
theorem t162095_ok : checkTreeNode 12 85 13 [1,5,8,11,10,2,0,9,0,4,3] [] [] t162095 = true := by
  dsimp only [t162095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188830_ok]
  decide +kernel
def t161667 : CertTree := (.branch false t188579 [(2,t188580),(4,t188581)])
theorem t161667_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,12,10,8,3,4] [] [] t161667 = true := by
  dsimp only [t161667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188579_ok,t188580_ok,t188581_ok]
  decide +kernel
def t161666 : CertTree := (.conflictDup 3 5 7 10)
theorem t161666_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,0,10,8,3,4] [] [] t161666 = true := by
  decide +kernel
def t161665 : CertTree := (.conflictDup 2 4 7 10)
theorem t161665_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,0,10,8,3,4] [] [] t161665 = true := by
  decide +kernel
def t161664 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161664_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,0,10,8,3,4] [12] [] t161664 = true := by
  decide +kernel
def t161663 : CertTree := (.branch false t188575 [(2,t188576),(3,t188577),(8,t188578)])
theorem t161663_ok : checkTreeNode 12 85 13 [1,5,0,0,10,2,9,8,0,3,4] [] [] t161663 = true := by
  dsimp only [t161663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188575_ok,t188576_ok,t188577_ok,t188578_ok]
  decide +kernel
def t161662 : CertTree := (.conflictDup 5 8 8 11)
theorem t161662_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,9,8,12,3,4] [] [] t161662 = true := by
  decide +kernel
def t161661 : CertTree := (.branch false t188572 [(2,t188573),(8,t188574)])
theorem t161661_ok : checkTreeNode 12 85 13 [1,5,0,10,12,2,9,8,0,3,4] [] [] t161661 = true := by
  dsimp only [t161661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188572_ok,t188573_ok,t188574_ok]
  decide +kernel
def t161660 : CertTree := (.conflictDup 1 3 6 8)
theorem t161660_ok : checkTreeNode 12 85 13 [1,5,12,10,0,2,9,8,0,3,4] [] [] t161660 = true := by
  decide +kernel
def t161659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161659_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,9,8,0,3,4] [12] [] t161659 = true := by
  decide +kernel
def t161658 : CertTree := (.conflictDup 5 8 8 11)
theorem t161658_ok : checkTreeNode 12 85 13 [1,5,10,0,0,2,9,8,12,3,4] [] [] t161658 = true := by
  decide +kernel
def t161657 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t161657_ok : checkTreeNode 12 85 13 [1,5,10,0,12,2,9,8,0,3,4] [] [] t161657 = true := by
  decide +kernel
def t161656 : CertTree := (.branch false t188569 [(4,t188570),(8,t188571)])
theorem t161656_ok : checkTreeNode 12 85 13 [1,5,10,12,0,2,9,8,0,3,4] [] [] t161656 = true := by
  dsimp only [t161656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188569_ok,t188570_ok,t188571_ok]
  decide +kernel
def t161655 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t161655_ok : checkTreeNode 12 85 13 [1,5,10,0,0,2,9,8,0,3,4] [12] [] t161655 = true := by
  decide +kernel
def t161654 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t161654_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,12,8,10,3,4] [] [] t161654 = true := by
  decide +kernel
def t161653 : CertTree := (.conflictDup 3 5 7 10)
theorem t161653_ok : checkTreeNode 12 85 13 [1,5,0,12,9,2,0,8,10,3,4] [] [] t161653 = true := by
  decide +kernel
def t161652 : CertTree := (.conflictDup 1 3 8 11)
theorem t161652_ok : checkTreeNode 12 85 13 [1,5,12,0,9,2,0,8,10,3,4] [] [] t161652 = true := by
  decide +kernel
def t161651 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161651_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,0,8,10,3,4] [12] [] t161651 = true := by
  decide +kernel
def t161650 : CertTree := (.branch false t188565 [(2,t188566),(3,t188567),(8,t188568)])
theorem t161650_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,10,8,0,3,4] [] [] t161650 = true := by
  dsimp only [t161650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188565_ok,t188566_ok,t188567_ok,t188568_ok]
  decide +kernel
def t161649 : CertTree := (.conflictDup 3 5 8 11)
theorem t161649_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,0,8,12,3,4] [] [] t161649 = true := by
  decide +kernel
def t161648 : CertTree := (.branch false t188562 [(2,t188563),(8,t188564)])
theorem t161648_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,12,8,0,3,4] [] [] t161648 = true := by
  dsimp only [t161648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188562_ok,t188563_ok,t188564_ok]
  decide +kernel
def t161647 : CertTree := (.branch false t188559 [(6,t188560),(8,t188561)])
theorem t161647_ok : checkTreeNode 12 85 13 [1,5,12,10,9,2,0,8,0,3,4] [] [] t161647 = true := by
  dsimp only [t161647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188559_ok,t188560_ok,t188561_ok]
  decide +kernel
def t161646 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161646_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,0,8,0,3,4] [12] [] t161646 = true := by
  decide +kernel
def t161645 : CertTree := (.conflictDup 1 3 8 10)
theorem t161645_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,0,8,12,3,4] [] [] t161645 = true := by
  decide +kernel
def t161644 : CertTree := (.branch false t188556 [(3,t188557),(8,t188558)])
theorem t161644_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,12,8,0,3,4] [] [] t161644 = true := by
  dsimp only [t161644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188556_ok,t188557_ok,t188558_ok]
  decide +kernel
def t161643 : CertTree := (.branch false t188553 [(6,t188554),(8,t188555)])
theorem t161643_ok : checkTreeNode 12 85 13 [1,5,10,12,9,2,0,8,0,3,4] [] [] t161643 = true := by
  dsimp only [t161643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188553_ok,t188554_ok,t188555_ok]
  decide +kernel
def t161642 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161642_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,0,8,0,3,4] [12] [] t161642 = true := by
  decide +kernel
def t161641 : CertTree := (.branch false t188550 [(6,t188551),(8,t188552)])
theorem t161641_ok : checkTreeNode 12 85 13 [1,5,11,9,10,2,0,8,0,3,4] [] [] t161641 = true := by
  dsimp only [t161641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188550_ok,t188551_ok,t188552_ok]
  decide +kernel
def t161640 : CertTree := (.conflictDup 2 4 8 11)
theorem t161640_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,0,8,12,3,4] [] [] t161640 = true := by
  decide +kernel
def t161639 : CertTree := (.conflictDup 3 5 6 8)
theorem t161639_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,12,8,0,3,4] [] [] t161639 = true := by
  decide +kernel
def t161638 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161638_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,0,8,0,3,4] [12] [] t161638 = true := by
  decide +kernel
def t161637 : CertTree := (.branch false t188547 [(6,t188548),(8,t188549)])
theorem t161637_ok : checkTreeNode 12 85 13 [1,5,9,11,10,2,0,8,0,3,4] [] [] t161637 = true := by
  dsimp only [t161637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188547_ok,t188548_ok,t188549_ok]
  decide +kernel
def t161636 : CertTree := (.conflictDup 2 4 8 11)
theorem t161636_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,0,8,12,3,4] [] [] t161636 = true := by
  decide +kernel
def t161635 : CertTree := (.conflictDup 1 3 5 7)
theorem t161635_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,12,8,0,3,4] [] [] t161635 = true := by
  decide +kernel
def t161634 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161634_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,0,8,0,3,4] [12] [] t161634 = true := by
  decide +kernel
def t124162 : CertTree := (.conflictDup 5 7 8 10)
theorem t124162_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,11,10,9,4,3] [] [] t124162 = true := by
  decide +kernel
def t124161 : CertTree := (.conflictDup 4 6 8 10)
theorem t124161_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,0,10,9,4,3] [] [] t124161 = true := by
  decide +kernel
def t124160 : CertTree := (.conflictDup 1 3 8 11)
theorem t124160_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,0,10,9,4,3] [] [] t124160 = true := by
  decide +kernel
def t124159 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124159_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,0,10,9,4,3] [11] [] t124159 = true := by
  decide +kernel
def t124158 : CertTree := (.advance 5 7 t162125)
theorem t124158_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,11,9,4,3] [] [] t124158 = true := by
  dsimp only [t124158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162125_ok]
  decide +kernel
def t124157 : CertTree := (.conflictDup 4 6 8 10)
theorem t124157_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,10,0,9,4,3] [] [] t124157 = true := by
  decide +kernel
def t124156 : CertTree := (.conflictDup 1 3 8 11)
theorem t124156_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,10,0,9,4,3] [] [] t124156 = true := by
  decide +kernel
def t124155 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124155_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,0,9,4,3] [11] [] t124155 = true := by
  decide +kernel
def t124154 : CertTree := (.conflictDup 3 6 7 9)
theorem t124154_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,11,9,4,3] [] [] t124154 = true := by
  decide +kernel
def t124153 : CertTree := (.conflictDup 5 7 8 10)
theorem t124153_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,11,0,9,4,3] [] [] t124153 = true := by
  decide +kernel
def t124152 : CertTree := (.conflictDup 1 3 8 11)
theorem t124152_ok : checkTreeNode 12 85 12 [1,5,11,8,10,2,0,0,9,4,3] [] [] t124152 = true := by
  decide +kernel
def t124151 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t124151_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,0,9,4,3] [11] [] t124151 = true := by
  decide +kernel
def t124150 : CertTree := (.branch false t162122 [(2,t162123),(4,t162124)])
theorem t124150_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,11,9,10,4,3] [] [] t124150 = true := by
  dsimp only [t124150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162122_ok,t162123_ok,t162124_ok]
  decide +kernel
def t124149 : CertTree := (.conflictDup 3 5 7 9)
theorem t124149_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,0,9,10,4,3] [] [] t124149 = true := by
  decide +kernel
def t124148 : CertTree := (.conflictDup 0 3 8 11)
theorem t124148_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,0,9,10,4,3] [] [] t124148 = true := by
  decide +kernel
def t124147 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124147_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,0,9,10,4,3] [11] [] t124147 = true := by
  decide +kernel
def t124146 : CertTree := (.advance 5 7 t162121)
theorem t124146_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,9,11,4,3] [] [] t124146 = true := by
  dsimp only [t124146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162121_ok]
  decide +kernel
def t124145 : CertTree := (.conflictDup 3 5 6 8)
theorem t124145_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,10,9,0,4,3] [] [] t124145 = true := by
  decide +kernel
def t124144 : CertTree := (.conflictDup 2 4 6 8)
theorem t124144_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,10,9,0,4,3] [] [] t124144 = true := by
  decide +kernel
def t124143 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124143_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,10,9,0,4,3] [11] [] t124143 = true := by
  decide +kernel
def t124142 : CertTree := (.conflictDup 3 5 8 11)
theorem t124142_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,9,11,4,3] [] [] t124142 = true := by
  decide +kernel
def t124141 : CertTree := (.conflictDup 3 6 6 8)
theorem t124141_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,11,9,0,4,3] [] [] t124141 = true := by
  decide +kernel
def t124140 : CertTree := (.advance 4 6 t162120)
theorem t124140_ok : checkTreeNode 12 85 12 [1,5,11,8,10,2,0,9,0,4,3] [] [] t124140 = true := by
  dsimp only [t124140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162120_ok]
  decide +kernel
def t124139 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124139_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,0,9,0,4,3] [11] [] t124139 = true := by
  decide +kernel
def t124138 : CertTree := (.conflictDup 2 4 8 11)
theorem t124138_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,0,9,11,4,3] [] [] t124138 = true := by
  decide +kernel
def t124137 : CertTree := (.branch false t162117 [(4,t162118),(8,t162119)])
theorem t124137_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,11,9,0,4,3] [] [] t124137 = true := by
  dsimp only [t124137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162117_ok,t162118_ok,t162119_ok]
  decide +kernel
def t124136 : CertTree := (.branch false t162114 [(6,t162115),(8,t162116)])
theorem t124136_ok : checkTreeNode 12 85 12 [1,5,10,8,11,2,0,9,0,4,3] [] [] t124136 = true := by
  dsimp only [t124136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162114_ok,t162115_ok,t162116_ok]
  decide +kernel
def t124135 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124135_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,0,9,0,4,3] [11] [] t124135 = true := by
  decide +kernel
def t124134 : CertTree := (.branch false t162110 [(2,t162111),(4,t162112),(7,t162113)])
theorem t124134_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,9,0,10,4,3] [] [] t124134 = true := by
  dsimp only [t124134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162110_ok,t162111_ok,t162112_ok,t162113_ok]
  decide +kernel
def t124133 : CertTree := (.branch false t162106 [(2,t162107),(4,t162108),(8,t162109)])
theorem t124133_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,9,10,0,4,3] [] [] t124133 = true := by
  dsimp only [t124133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162106_ok,t162107_ok,t162108_ok,t162109_ok]
  decide +kernel
def t124132 : CertTree := (.advance 4 6 t162105)
theorem t124132_ok : checkTreeNode 12 85 12 [1,5,0,8,10,2,9,0,0,4,3] [] [] t124132 = true := by
  dsimp only [t124132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162105_ok]
  decide +kernel
def t124131 : CertTree := (.branch false t162101 [(4,t162102),(7,t162103),(8,t162104)])
theorem t124131_ok : checkTreeNode 12 85 12 [1,5,10,8,0,2,9,0,0,4,3] [] [] t124131 = true := by
  dsimp only [t124131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162101_ok,t162102_ok,t162103_ok,t162104_ok]
  decide +kernel
def t124130 : CertTree := (.branch false t162097 [(2,t162098),(6,t162099),(8,t162100)])
theorem t124130_ok : checkTreeNode 12 85 12 [1,5,0,8,9,2,0,10,0,4,3] [] [] t124130 = true := by
  dsimp only [t124130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162097_ok,t162098_ok,t162099_ok,t162100_ok]
  decide +kernel
def t124129 : CertTree := (.advance 5 7 t162096)
theorem t124129_ok : checkTreeNode 12 85 12 [1,5,0,8,9,2,10,0,0,4,3] [] [] t124129 = true := by
  dsimp only [t124129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162096_ok]
  decide +kernel
def t124128 : CertTree := (.conflictDup 0 3 8 10)
theorem t124128_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,10,11,4,3] [] [] t124128 = true := by
  decide +kernel
def t124127 : CertTree := (.conflictDup 0 4 5 8)
theorem t124127_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,11,10,0,4,3] [] [] t124127 = true := by
  decide +kernel
def t124126 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t124126_ok : checkTreeNode 12 85 12 [1,5,9,8,11,2,0,10,0,4,3] [] [] t124126 = true := by
  decide +kernel
def t124125 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124125_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,0,10,0,4,3] [11] [] t124125 = true := by
  decide +kernel
def t124124 : CertTree := (.conflictDup 0 3 8 10)
theorem t124124_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,0,11,4,3] [] [] t124124 = true := by
  decide +kernel
def t124123 : CertTree := (.conflictDup 0 4 5 8)
theorem t124123_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,11,0,4,3] [] [] t124123 = true := by
  decide +kernel
def t124122 : CertTree := (.conflictDup 0 4 4 7)
theorem t124122_ok : checkTreeNode 12 85 12 [1,5,9,8,11,2,10,0,0,4,3] [] [] t124122 = true := by
  decide +kernel
def t124121 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t124121_ok : checkTreeNode 12 85 12 [1,5,9,8,0,2,10,0,0,4,3] [11] [] t124121 = true := by
  decide +kernel
def t124120 : CertTree := (.dual 9 [(1,p 0x1e68841842082102),(2,p 0x1a2108)] [])
theorem t124120_ok : checkTreeNode 12 85 12 [1,5,8,0,0,2,10,9,11,4,3] [] [] t124120 = true := by
  decide +kernel
def t124119 : CertTree := (.conflictDup 1 3 4 6)
theorem t124119_ok : checkTreeNode 12 85 12 [1,5,8,0,11,2,10,9,0,4,3] [] [] t124119 = true := by
  decide +kernel
def t124118 : CertTree := (.conflictDup 2 4 6 8)
theorem t124118_ok : checkTreeNode 12 85 12 [1,5,8,11,0,2,10,9,0,4,3] [] [] t124118 = true := by
  decide +kernel
def t124117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t124117_ok : checkTreeNode 12 85 12 [1,5,8,0,0,2,10,9,0,4,3] [11] [] t124117 = true := by
  decide +kernel
def t124116 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t124116_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,0,9,11,4,3] [] [] t124116 = true := by
  decide +kernel
def t124115 : CertTree := (.conflictDup 1 3 5 7)
theorem t124115_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,11,9,0,4,3] [] [] t124115 = true := by
  decide +kernel
def t124114 : CertTree := (.advance 4 6 t162095)
theorem t124114_ok : checkTreeNode 12 85 12 [1,5,8,11,10,2,0,9,0,4,3] [] [] t124114 = true := by
  dsimp only [t124114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162095_ok]
  decide +kernel
def t124113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t124113_ok : checkTreeNode 12 85 12 [1,5,8,0,10,2,0,9,0,4,3] [11] [] t124113 = true := by
  decide +kernel
def t124112 : CertTree := (.conflictDup 2 4 8 11)
theorem t124112_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,0,9,11,4,3] [] [] t124112 = true := by
  decide +kernel
def t124111 : CertTree := (.conflictDup 1 3 5 7)
theorem t124111_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,11,9,0,4,3] [] [] t124111 = true := by
  decide +kernel
def t124110 : CertTree := (.conflictDup 1 3 4 6)
theorem t124110_ok : checkTreeNode 12 85 12 [1,5,8,10,11,2,0,9,0,4,3] [] [] t124110 = true := by
  decide +kernel
def t124109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124109_ok : checkTreeNode 12 85 12 [1,5,8,10,0,2,0,9,0,4,3] [11] [] t124109 = true := by
  decide +kernel
def t124108 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t124108_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,10,11,4,3] [] [] t124108 = true := by
  decide +kernel
def t124107 : CertTree := (.conflictDup 0 4 5 8)
theorem t124107_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,11,10,0,4,3] [] [] t124107 = true := by
  decide +kernel
def t124106 : CertTree := (.conflictDup 1 3 4 6)
theorem t124106_ok : checkTreeNode 12 85 12 [1,5,8,9,11,2,0,10,0,4,3] [] [] t124106 = true := by
  decide +kernel
def t124105 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124105_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,0,10,0,4,3] [11] [] t124105 = true := by
  decide +kernel
def t124104 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t124104_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,10,0,11,4,3] [] [] t124104 = true := by
  decide +kernel
def t124103 : CertTree := (.conflictDup 0 4 5 8)
theorem t124103_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,10,11,0,4,3] [] [] t124103 = true := by
  decide +kernel
def t124102 : CertTree := (.conflictDup 0 4 4 7)
theorem t124102_ok : checkTreeNode 12 85 12 [1,5,8,9,11,2,10,0,0,4,3] [] [] t124102 = true := by
  decide +kernel
def t124101 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t124101_ok : checkTreeNode 12 85 12 [1,5,8,9,0,2,10,0,0,4,3] [11] [] t124101 = true := by
  decide +kernel
def t123489 : CertTree := (.branch false t161664 [(2,t161665),(4,t161666),(6,t161667)])
theorem t123489_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,0,10,8,3,4] [] [] t123489 = true := by
  dsimp only [t123489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161664_ok,t161665_ok,t161666_ok,t161667_ok]
  decide +kernel
def t123488 : CertTree := (.advance 4 6 t161663)
theorem t123488_ok : checkTreeNode 12 85 12 [1,5,0,0,10,2,9,8,0,3,4] [] [] t123488 = true := by
  dsimp only [t123488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161663_ok]
  decide +kernel
def t123487 : CertTree := (.branch false t161659 [(2,t161660),(4,t161661),(8,t161662)])
theorem t123487_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,9,8,0,3,4] [] [] t123487 = true := by
  dsimp only [t123487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161659_ok,t161660_ok,t161661_ok,t161662_ok]
  decide +kernel
def t123486 : CertTree := (.branch false t161655 [(3,t161656),(4,t161657),(8,t161658)])
theorem t123486_ok : checkTreeNode 12 85 12 [1,5,10,0,0,2,9,8,0,3,4] [] [] t123486 = true := by
  dsimp only [t123486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161655_ok,t161656_ok,t161657_ok,t161658_ok]
  decide +kernel
def t123485 : CertTree := (.branch false t161651 [(2,t161652),(3,t161653),(6,t161654)])
theorem t123485_ok : checkTreeNode 12 85 12 [1,5,0,0,9,2,0,8,10,3,4] [] [] t123485 = true := by
  dsimp only [t123485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161651_ok,t161652_ok,t161653_ok,t161654_ok]
  decide +kernel
def t123484 : CertTree := (.advance 5 7 t161650)
theorem t123484_ok : checkTreeNode 12 85 12 [1,5,0,0,9,2,10,8,0,3,4] [] [] t123484 = true := by
  dsimp only [t123484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161650_ok]
  decide +kernel
def t123483 : CertTree := (.branch false t161646 [(2,t161647),(6,t161648),(8,t161649)])
theorem t123483_ok : checkTreeNode 12 85 12 [1,5,0,10,9,2,0,8,0,3,4] [] [] t123483 = true := by
  dsimp only [t123483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161646_ok,t161647_ok,t161648_ok,t161649_ok]
  decide +kernel
def t123482 : CertTree := (.branch false t161642 [(3,t161643),(6,t161644),(8,t161645)])
theorem t123482_ok : checkTreeNode 12 85 12 [1,5,10,0,9,2,0,8,0,3,4] [] [] t123482 = true := by
  dsimp only [t123482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161642_ok,t161643_ok,t161644_ok,t161645_ok]
  decide +kernel
def t123481 : CertTree := (.conflictDup 5 7 8 10)
theorem t123481_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,11,8,10,3,4] [] [] t123481 = true := by
  decide +kernel
def t123480 : CertTree := (.conflictDup 4 6 8 10)
theorem t123480_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,0,8,10,3,4] [] [] t123480 = true := by
  decide +kernel
def t123479 : CertTree := (.conflictDup 0 3 8 11)
theorem t123479_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,0,8,10,3,4] [] [] t123479 = true := by
  decide +kernel
def t123478 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123478_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,0,8,10,3,4] [11] [] t123478 = true := by
  decide +kernel
def t123477 : CertTree := (.conflictDup 6 8 8 11)
theorem t123477_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,10,8,11,3,4] [] [] t123477 = true := by
  decide +kernel
def t123476 : CertTree := (.conflictDup 3 5 5 8)
theorem t123476_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,10,8,0,3,4] [] [] t123476 = true := by
  decide +kernel
def t123475 : CertTree := (.conflictDup 2 4 5 8)
theorem t123475_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,10,8,0,3,4] [] [] t123475 = true := by
  decide +kernel
def t123474 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123474_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,10,8,0,3,4] [11] [] t123474 = true := by
  decide +kernel
def t123473 : CertTree := (.conflictDup 3 5 7 9)
theorem t123473_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,0,8,11,3,4] [] [] t123473 = true := by
  decide +kernel
def t123472 : CertTree := (.conflictDup 3 5 6 8)
theorem t123472_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,11,8,0,3,4] [] [] t123472 = true := by
  decide +kernel
def t123471 : CertTree := (.advance 4 6 t161641)
theorem t123471_ok : checkTreeNode 12 85 12 [1,5,11,9,10,2,0,8,0,3,4] [] [] t123471 = true := by
  dsimp only [t123471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161641_ok]
  decide +kernel
def t123470 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123470_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,0,8,0,3,4] [11] [] t123470 = true := by
  decide +kernel
def t123469 : CertTree := (.conflictDup 2 4 7 9)
theorem t123469_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,0,8,11,3,4] [] [] t123469 = true := by
  decide +kernel
def t123468 : CertTree := (.conflictDup 2 4 6 8)
theorem t123468_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,11,8,0,3,4] [] [] t123468 = true := by
  decide +kernel
def t123467 : CertTree := (.branch false t161638 [(6,t161639),(8,t161640)])
theorem t123467_ok : checkTreeNode 12 85 12 [1,5,10,9,11,2,0,8,0,3,4] [] [] t123467 = true := by
  dsimp only [t123467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161638_ok,t161639_ok,t161640_ok]
  decide +kernel
def t123466 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123466_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,0,8,0,3,4] [11] [] t123466 = true := by
  decide +kernel
def t123465 : CertTree := (.conflictDup 6 8 8 11)
theorem t123465_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,10,8,11,3,4] [] [] t123465 = true := by
  decide +kernel
def t123464 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t123464_ok : checkTreeNode 12 85 12 [1,5,9,0,11,2,10,8,0,3,4] [] [] t123464 = true := by
  decide +kernel
def t123463 : CertTree := (.conflictDup 2 4 5 8)
theorem t123463_ok : checkTreeNode 12 85 12 [1,5,9,11,0,2,10,8,0,3,4] [] [] t123463 = true := by
  decide +kernel
def t123462 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t123462_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,10,8,0,3,4] [11] [] t123462 = true := by
  decide +kernel
def t123461 : CertTree := (.conflictDup 1 3 8 10)
theorem t123461_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,0,8,11,3,4] [] [] t123461 = true := by
  decide +kernel
def t123460 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t123460_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,11,8,0,3,4] [] [] t123460 = true := by
  decide +kernel
def t123459 : CertTree := (.advance 4 6 t161637)
theorem t123459_ok : checkTreeNode 12 85 12 [1,5,9,11,10,2,0,8,0,3,4] [] [] t123459 = true := by
  dsimp only [t123459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161637_ok]
  decide +kernel
def t123458 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123458_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,0,8,0,3,4] [11] [] t123458 = true := by
  decide +kernel
def t123457 : CertTree := (.conflictDup 1 3 8 10)
theorem t123457_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,0,8,11,3,4] [] [] t123457 = true := by
  decide +kernel
def t123456 : CertTree := (.conflictDup 2 4 6 8)
theorem t123456_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,11,8,0,3,4] [] [] t123456 = true := by
  decide +kernel
def t123455 : CertTree := (.branch false t161634 [(6,t161635),(8,t161636)])
theorem t123455_ok : checkTreeNode 12 85 12 [1,5,9,10,11,2,0,8,0,3,4] [] [] t123455 = true := by
  dsimp only [t123455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161634_ok,t161635_ok,t161636_ok]
  decide +kernel
def t123454 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123454_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,0,8,0,3,4] [11] [] t123454 = true := by
  decide +kernel
def t87110 : CertTree := (.branch false t124159 [(2,t124160),(4,t124161),(6,t124162)])
theorem t87110_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,10,9,4,3] [] [] t87110 = true := by
  dsimp only [t87110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124159_ok,t124160_ok,t124161_ok,t124162_ok]
  decide +kernel
def t87109 : CertTree := (.branch false t124155 [(2,t124156),(4,t124157),(7,t124158)])
theorem t87109_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,10,0,9,4,3] [] [] t87109 = true := by
  dsimp only [t87109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124155_ok,t124156_ok,t124157_ok,t124158_ok]
  decide +kernel
def t87108 : CertTree := (.branch false t124151 [(2,t124152),(6,t124153),(7,t124154)])
theorem t87108_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,0,0,9,4,3] [] [] t87108 = true := by
  dsimp only [t87108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124151_ok,t124152_ok,t124153_ok,t124154_ok]
  decide +kernel
def t87107 : CertTree := (.conflictDup 0 3 8 11)
theorem t87107_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,0,0,9,4,3] [] [] t87107 = true := by
  decide +kernel
def t87106 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t87106_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,0,9,4,3] [10] [] t87106 = true := by
  decide +kernel
def t87105 : CertTree := (.branch false t124147 [(2,t124148),(4,t124149),(6,t124150)])
theorem t87105_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,9,10,4,3] [] [] t87105 = true := by
  dsimp only [t87105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124147_ok,t124148_ok,t124149_ok,t124150_ok]
  decide +kernel
def t87104 : CertTree := (.branch false t124143 [(2,t124144),(4,t124145),(8,t124146)])
theorem t87104_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,10,9,0,4,3] [] [] t87104 = true := by
  dsimp only [t87104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124143_ok,t124144_ok,t124145_ok,t124146_ok]
  decide +kernel
def t87103 : CertTree := (.branch false t124139 [(2,t124140),(6,t124141),(8,t124142)])
theorem t87103_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,0,9,0,4,3] [] [] t87103 = true := by
  dsimp only [t87103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124139_ok,t124140_ok,t124141_ok,t124142_ok]
  decide +kernel
def t87102 : CertTree := (.branch false t124135 [(4,t124136),(6,t124137),(8,t124138)])
theorem t87102_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,0,9,0,4,3] [] [] t87102 = true := by
  dsimp only [t87102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124135_ok,t124136_ok,t124137_ok,t124138_ok]
  decide +kernel
def t87101 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87101_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,0,9,0,4,3] [10] [] t87101 = true := by
  decide +kernel
def t87100 : CertTree := (.advance 5 7 t124134)
theorem t87100_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,0,10,4,3] [] [] t87100 = true := by
  dsimp only [t87100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124134_ok]
  decide +kernel
def t87099 : CertTree := (.advance 5 7 t124133)
theorem t87099_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,10,0,4,3] [] [] t87099 = true := by
  dsimp only [t87099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124133_ok]
  decide +kernel
def t87098 : CertTree := (.advance 5 7 t124132)
theorem t87098_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,9,0,0,4,3] [] [] t87098 = true := by
  dsimp only [t87098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124132_ok]
  decide +kernel
def t87097 : CertTree := (.advance 5 7 t124131)
theorem t87097_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,9,0,0,4,3] [] [] t87097 = true := by
  dsimp only [t87097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124131_ok]
  decide +kernel
def t87096 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87096_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,9,0,0,4,3] [10] [] t87096 = true := by
  decide +kernel
def t87095 : CertTree := (.conflictDup 3 5 8 11)
theorem t87095_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,0,10,4,3] [] [] t87095 = true := by
  decide +kernel
def t87094 : CertTree := (.advance 4 6 t124130)
theorem t87094_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,10,0,4,3] [] [] t87094 = true := by
  dsimp only [t87094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124130_ok]
  decide +kernel
def t87093 : CertTree := (.advance 4 6 t124129)
theorem t87093_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,10,0,0,4,3] [] [] t87093 = true := by
  dsimp only [t87093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124129_ok]
  decide +kernel
def t87092 : CertTree := (.dual 10 [(1,p 0xbae890730739439c8),(2,p 0x2a89e39cc),(2,p 0x4210)] [])
theorem t87092_ok : checkTreeNode 12 85 11 [1,5,10,8,9,2,0,0,0,4,3] [] [] t87092 = true := by
  decide +kernel
def t87091 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t87091_ok : checkTreeNode 12 85 11 [1,5,0,8,9,2,0,0,0,4,3] [10] [] t87091 = true := by
  decide +kernel
def t87090 : CertTree := (.conflictDup 2 4 8 11)
theorem t87090_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,0,10,4,3] [] [] t87090 = true := by
  decide +kernel
def t87089 : CertTree := (.branch false t124125 [(4,t124126),(6,t124127),(8,t124128)])
theorem t87089_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,10,0,4,3] [] [] t87089 = true := by
  dsimp only [t87089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124125_ok,t124126_ok,t124127_ok,t124128_ok]
  decide +kernel
def t87088 : CertTree := (.branch false t124121 [(4,t124122),(7,t124123),(8,t124124)])
theorem t87088_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,10,0,0,4,3] [] [] t87088 = true := by
  dsimp only [t87088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124121_ok,t124122_ok,t124123_ok,t124124_ok]
  decide +kernel
def t87087 : CertTree := (.dual 10 [(1,p 0xbae890730739439c8),(2,p 0x2a89e39cc),(2,p 0x4210)] [])
theorem t87087_ok : checkTreeNode 12 85 11 [1,5,9,8,10,2,0,0,0,4,3] [] [] t87087 = true := by
  decide +kernel
def t87086 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t87086_ok : checkTreeNode 12 85 11 [1,5,9,8,0,2,0,0,0,4,3] [10] [] t87086 = true := by
  decide +kernel
def t87085 : CertTree := (.conflictDup 0 3 8 10)
theorem t87085_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,0,9,10,4,3] [] [] t87085 = true := by
  decide +kernel
def t87084 : CertTree := (.branch false t124117 [(3,t124118),(4,t124119),(8,t124120)])
theorem t87084_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,10,9,0,4,3] [] [] t87084 = true := by
  dsimp only [t87084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124117_ok,t124118_ok,t124119_ok,t124120_ok]
  decide +kernel
def t87083 : CertTree := (.branch false t124113 [(3,t124114),(6,t124115),(8,t124116)])
theorem t87083_ok : checkTreeNode 12 85 11 [1,5,8,0,10,2,0,9,0,4,3] [] [] t87083 = true := by
  dsimp only [t87083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124113_ok,t124114_ok,t124115_ok,t124116_ok]
  decide +kernel
def t87082 : CertTree := (.branch false t124109 [(4,t124110),(6,t124111),(8,t124112)])
theorem t87082_ok : checkTreeNode 12 85 11 [1,5,8,10,0,2,0,9,0,4,3] [] [] t87082 = true := by
  dsimp only [t87082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124109_ok,t124110_ok,t124111_ok,t124112_ok]
  decide +kernel
def t87081 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t87081_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,0,9,0,4,3] [10] [] t87081 = true := by
  decide +kernel
def t87080 : CertTree := (.conflictDup 2 4 8 11)
theorem t87080_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,0,10,4,3] [] [] t87080 = true := by
  decide +kernel
def t87079 : CertTree := (.branch false t124105 [(4,t124106),(6,t124107),(8,t124108)])
theorem t87079_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,10,0,4,3] [] [] t87079 = true := by
  dsimp only [t87079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124105_ok,t124106_ok,t124107_ok,t124108_ok]
  decide +kernel
def t87078 : CertTree := (.branch false t124101 [(4,t124102),(7,t124103),(8,t124104)])
theorem t87078_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,10,0,0,4,3] [] [] t87078 = true := by
  dsimp only [t87078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124101_ok,t124102_ok,t124103_ok,t124104_ok]
  decide +kernel
def t87077 : CertTree := (.dual 10 [(1,p 0xbae890730739439c8),(2,p 0x2a89e39cc),(2,p 0x4210)] [])
theorem t87077_ok : checkTreeNode 12 85 11 [1,5,8,9,10,2,0,0,0,4,3] [] [] t87077 = true := by
  decide +kernel
def t87076 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t87076_ok : checkTreeNode 12 85 11 [1,5,8,9,0,2,0,0,0,4,3] [10] [] t87076 = true := by
  decide +kernel
def t86457 : CertTree := (.advance 8 10 t123489)
theorem t86457_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,10,8,3,4] [] [] t86457 = true := by
  dsimp only [t86457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123489_ok]
  decide +kernel
def t86456 : CertTree := (.dual 2 [(1,p 0x10840629418c6),(1,p 0x842018c6)] [])
theorem t86456_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,10,0,8,3,4] [] [] t86456 = true := by
  decide +kernel
def t86455 : CertTree := (.dual 10001 [(1667,p 0xa9e39cc24318818c2),(3333,p 0x113c739818c6),(1667,p 0x4210)] [])
theorem t86455_ok : checkTreeNode 12 85 11 [1,5,0,9,10,2,0,0,8,3,4] [] [] t86455 = true := by
  decide +kernel
def t86454 : CertTree := (.conflictDup 1 3 8 11)
theorem t86454_ok : checkTreeNode 12 85 11 [1,5,10,9,0,2,0,0,8,3,4] [] [] t86454 = true := by
  decide +kernel
def t86453 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86453_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,0,8,3,4] [10] [] t86453 = true := by
  decide +kernel
def t86452 : CertTree := (.conflictDup 6 8 8 11)
theorem t86452_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,9,8,10,3,4] [] [] t86452 = true := by
  decide +kernel
def t86451 : CertTree := (.advance 5 7 t123488)
theorem t86451_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,9,8,0,3,4] [] [] t86451 = true := by
  dsimp only [t86451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123488_ok]
  decide +kernel
def t86450 : CertTree := (.advance 5 7 t123487)
theorem t86450_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,9,8,0,3,4] [] [] t86450 = true := by
  dsimp only [t86450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123487_ok]
  decide +kernel
def t86449 : CertTree := (.advance 5 7 t123486)
theorem t86449_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,9,8,0,3,4] [] [] t86449 = true := by
  dsimp only [t86449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123486_ok]
  decide +kernel
def t86448 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t86448_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,9,8,0,3,4] [10] [] t86448 = true := by
  decide +kernel
def t86447 : CertTree := (.advance 4 6 t123485)
theorem t86447_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,0,8,10,3,4] [] [] t86447 = true := by
  dsimp only [t86447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123485_ok]
  decide +kernel
def t86446 : CertTree := (.advance 4 6 t123484)
theorem t86446_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,10,8,0,3,4] [] [] t86446 = true := by
  dsimp only [t86446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123484_ok]
  decide +kernel
def t86445 : CertTree := (.advance 4 6 t123483)
theorem t86445_ok : checkTreeNode 12 85 11 [1,5,0,10,9,2,0,8,0,3,4] [] [] t86445 = true := by
  dsimp only [t86445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123483_ok]
  decide +kernel
def t86444 : CertTree := (.advance 4 6 t123482)
theorem t86444_ok : checkTreeNode 12 85 11 [1,5,10,0,9,2,0,8,0,3,4] [] [] t86444 = true := by
  dsimp only [t86444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123482_ok]
  decide +kernel
def t86443 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86443_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,0,8,0,3,4] [10] [] t86443 = true := by
  decide +kernel
def t86442 : CertTree := (.branch false t123478 [(2,t123479),(4,t123480),(6,t123481)])
theorem t86442_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,8,10,3,4] [] [] t86442 = true := by
  dsimp only [t86442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123478_ok,t123479_ok,t123480_ok,t123481_ok]
  decide +kernel
def t86441 : CertTree := (.branch false t123474 [(2,t123475),(4,t123476),(8,t123477)])
theorem t86441_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,10,8,0,3,4] [] [] t86441 = true := by
  dsimp only [t86441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123474_ok,t123475_ok,t123476_ok,t123477_ok]
  decide +kernel
def t86440 : CertTree := (.branch false t123470 [(2,t123471),(6,t123472),(8,t123473)])
theorem t86440_ok : checkTreeNode 12 85 11 [1,5,0,9,10,2,0,8,0,3,4] [] [] t86440 = true := by
  dsimp only [t86440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123470_ok,t123471_ok,t123472_ok,t123473_ok]
  decide +kernel
def t86439 : CertTree := (.branch false t123466 [(4,t123467),(6,t123468),(8,t123469)])
theorem t86439_ok : checkTreeNode 12 85 11 [1,5,10,9,0,2,0,8,0,3,4] [] [] t86439 = true := by
  dsimp only [t86439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123466_ok,t123467_ok,t123468_ok,t123469_ok]
  decide +kernel
def t86438 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86438_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,8,0,3,4] [10] [] t86438 = true := by
  decide +kernel
def t86437 : CertTree := (.dual 2 [(1,p 0xf1ce61a2108)] [])
theorem t86437_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,0,8,10,3,4] [] [] t86437 = true := by
  decide +kernel
def t86436 : CertTree := (.branch false t123462 [(3,t123463),(4,t123464),(8,t123465)])
theorem t86436_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,10,8,0,3,4] [] [] t86436 = true := by
  dsimp only [t86436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123462_ok,t123463_ok,t123464_ok,t123465_ok]
  decide +kernel
def t86435 : CertTree := (.branch false t123458 [(3,t123459),(6,t123460),(8,t123461)])
theorem t86435_ok : checkTreeNode 12 85 11 [1,5,9,0,10,2,0,8,0,3,4] [] [] t86435 = true := by
  dsimp only [t86435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123458_ok,t123459_ok,t123460_ok,t123461_ok]
  decide +kernel
def t86434 : CertTree := (.branch false t123454 [(4,t123455),(6,t123456),(8,t123457)])
theorem t86434_ok : checkTreeNode 12 85 11 [1,5,9,10,0,2,0,8,0,3,4] [] [] t86434 = true := by
  dsimp only [t86434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123454_ok,t123455_ok,t123456_ok,t123457_ok]
  decide +kernel
def t86433 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86433_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,0,8,0,3,4] [10] [] t86433 = true := by
  decide +kernel
def t51178 : CertTree := (.branch false t87106 [(2,t87107),(4,t87108),(6,t87109),(7,t87110)])
theorem t51178_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,9,4,3] [] [] t51178 = true := by
  dsimp only [t51178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87106_ok,t87107_ok,t87108_ok,t87109_ok,t87110_ok]
  decide +kernel
def t51177 : CertTree := (.branch false t87101 [(2,t87102),(4,t87103),(6,t87104),(8,t87105)])
theorem t51177_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,9,0,4,3] [] [] t51177 = true := by
  dsimp only [t51177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87101_ok,t87102_ok,t87103_ok,t87104_ok,t87105_ok]
  decide +kernel
def t51176 : CertTree := (.branch false t87096 [(2,t87097),(4,t87098),(7,t87099),(8,t87100)])
theorem t51176_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,0,0,4,3] [] [] t51176 = true := by
  dsimp only [t51176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87096_ok,t87097_ok,t87098_ok,t87099_ok,t87100_ok]
  decide +kernel
def t51175 : CertTree := (.branch false t87091 [(2,t87092),(6,t87093),(7,t87094),(8,t87095)])
theorem t51175_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,0,0,4,3] [] [] t51175 = true := by
  dsimp only [t51175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87091_ok,t87092_ok,t87093_ok,t87094_ok,t87095_ok]
  decide +kernel
def t51174 : CertTree := (.branch false t87086 [(4,t87087),(6,t87088),(7,t87089),(8,t87090)])
theorem t51174_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,0,0,4,3] [] [] t51174 = true := by
  dsimp only [t51174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87086_ok,t87087_ok,t87088_ok,t87089_ok,t87090_ok]
  decide +kernel
def t51173 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t51173_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,0,4,3] [9] [] t51173 = true := by
  decide +kernel
def t51172 : CertTree := (.conflictDup 1 3 8 10)
theorem t51172_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,0,9,4,3] [] [] t51172 = true := by
  decide +kernel
def t51171 : CertTree := (.branch false t87081 [(3,t87082),(4,t87083),(6,t87084),(8,t87085)])
theorem t51171_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,9,0,4,3] [] [] t51171 = true := by
  dsimp only [t51171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87081_ok,t87082_ok,t87083_ok,t87084_ok,t87085_ok]
  decide +kernel
def t51170 : CertTree := (.dual 2 [(1,p 0x1321081a2108),(1,p 0x4c84202108)] [])
theorem t51170_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,9,0,0,4,3] [] [] t51170 = true := by
  decide +kernel
def t51169 : CertTree := (.dual 10000 [(3333,p 0x5513c73982108),(3334,p 0x1344739c2108),(3333,p 0x84202108)] [])
theorem t51169_ok : checkTreeNode 12 85 10 [1,5,8,0,9,2,0,0,0,4,3] [] [] t51169 = true := by
  decide +kernel
def t51168 : CertTree := (.branch false t87076 [(4,t87077),(6,t87078),(7,t87079),(8,t87080)])
theorem t51168_ok : checkTreeNode 12 85 10 [1,5,8,9,0,2,0,0,0,4,3] [] [] t51168 = true := by
  dsimp only [t51168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87076_ok,t87077_ok,t87078_ok,t87079_ok,t87080_ok]
  decide +kernel
def t51167 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t51167_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,0,0,0,4,3] [9] [] t51167 = true := by
  decide +kernel
def t50555 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t50555_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,9,8,3,4] [] [] t50555 = true := by
  decide +kernel
def t50554 : CertTree := (.conflictDup 5 7 8 10)
theorem t50554_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,9,0,8,3,4] [] [] t50554 = true := by
  decide +kernel
def t50553 : CertTree := (.conflictDup 4 6 8 10)
theorem t50553_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,0,0,8,3,4] [] [] t50553 = true := by
  decide +kernel
def t50552 : CertTree := (.branch false t86453 [(2,t86454),(4,t86455),(6,t86456),(7,t86457)])
theorem t50552_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,0,0,8,3,4] [] [] t50552 = true := by
  dsimp only [t50552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86453_ok,t86454_ok,t86455_ok,t86456_ok,t86457_ok]
  decide +kernel
def t50551 : CertTree := (.conflictDup 0 3 8 11)
theorem t50551_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,0,0,8,3,4] [] [] t50551 = true := by
  decide +kernel
def t50550 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t50550_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,0,8,3,4] [9] [] t50550 = true := by
  decide +kernel
def t50549 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t50549_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,8,9,3,4] [] [] t50549 = true := by
  decide +kernel
def t50548 : CertTree := (.branch false t86448 [(2,t86449),(3,t86450),(4,t86451),(8,t86452)])
theorem t50548_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,9,8,0,3,4] [] [] t50548 = true := by
  dsimp only [t50548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86448_ok,t86449_ok,t86450_ok,t86451_ok,t86452_ok]
  decide +kernel
def t50547 : CertTree := (.branch false t86443 [(2,t86444),(3,t86445),(6,t86446),(8,t86447)])
theorem t50547_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,0,8,0,3,4] [] [] t50547 = true := by
  dsimp only [t50547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86443_ok,t86444_ok,t86445_ok,t86446_ok,t86447_ok]
  decide +kernel
def t50546 : CertTree := (.branch false t86438 [(2,t86439),(4,t86440),(6,t86441),(8,t86442)])
theorem t50546_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,0,8,0,3,4] [] [] t50546 = true := by
  dsimp only [t50546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86438_ok,t86439_ok,t86440_ok,t86441_ok,t86442_ok]
  decide +kernel
def t50545 : CertTree := (.branch false t86433 [(3,t86434),(4,t86435),(6,t86436),(8,t86437)])
theorem t50545_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,0,8,0,3,4] [] [] t50545 = true := by
  dsimp only [t50545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86433_ok,t86434_ok,t86435_ok,t86436_ok,t86437_ok]
  decide +kernel
def t50544 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50544_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,8,0,3,4] [9] [] t50544 = true := by
  decide +kernel
def t26807 : CertTree := (.branch false t51173 [(2,t51174),(4,t51175),(6,t51176),(7,t51177),(8,t51178)])
theorem t26807_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,0,0,4,3] [] [] t26807 = true := by
  dsimp only [t26807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51173_ok,t51174_ok,t51175_ok,t51176_ok,t51177_ok,t51178_ok]
  decide +kernel
def t26806 : CertTree := (.branch false t51167 [(3,t51168),(4,t51169),(6,t51170),(7,t51171),(8,t51172)])
theorem t26806_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,0,0,4,3] [] [] t26806 = true := by
  dsimp only [t26806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51167_ok,t51168_ok,t51169_ok,t51170_ok,t51171_ok,t51172_ok]
  decide +kernel
def t26805 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26805_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,0,4,3] [8] [] t26805 = true := by
  decide +kernel
def t26358 : CertTree := (.branch false t50550 [(2,t50551),(3,t50552),(4,t50553),(6,t50554),(7,t50555)])
theorem t26358_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,8,3,4] [] [] t26358 = true := by
  dsimp only [t26358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50550_ok,t50551_ok,t50552_ok,t50553_ok,t50554_ok,t50555_ok]
  decide +kernel
def t26357 : CertTree := (.branch false t50544 [(2,t50545),(3,t50546),(4,t50547),(6,t50548),(8,t50549)])
theorem t26357_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,8,0,3,4] [] [] t26357 = true := by
  dsimp only [t26357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50544_ok,t50545_ok,t50546_ok,t50547_ok,t50548_ok,t50549_ok]
  decide +kernel
end Pure12L85
