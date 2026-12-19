import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208976 : CertTree := (.conflictDup 2 4 8 11)
theorem t208976_ok : checkTreeNode 12 85 16 [1,3,14,10,6,5,8,12,15,7,2] [] [] t208976 = true := by
  decide +kernel
def t208975 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208975_ok : checkTreeNode 12 85 16 [1,3,14,10,6,5,8,12,0,7,2] [15] [] t208975 = true := by
  decide +kernel
def t204250 : CertTree := (.conflictDup 1 3 8 11)
theorem t204250_ok : checkTreeNode 12 85 15 [1,3,14,10,6,5,13,12,8,7,2] [] [] t204250 = true := by
  decide +kernel
def t204249 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204249_ok : checkTreeNode 12 85 15 [1,3,0,10,6,5,13,12,8,7,2] [14] [] t204249 = true := by
  decide +kernel
def t204248 : CertTree := (.conflictDup 3 6 8 10)
theorem t204248_ok : checkTreeNode 12 85 15 [1,3,0,10,6,5,8,12,14,7,2] [] [] t204248 = true := by
  decide +kernel
def t204247 : CertTree := (.branch false t208975 [(8,t208976)])
theorem t204247_ok : checkTreeNode 12 85 15 [1,3,14,10,6,5,8,12,0,7,2] [] [] t204247 = true := by
  dsimp only [t204247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208975_ok,t208976_ok]
  decide +kernel
def t204246 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204246_ok : checkTreeNode 12 85 15 [1,3,0,10,6,5,8,12,0,7,2] [14] [] t204246 = true := by
  decide +kernel
def t192805 : CertTree := (.branch false t204249 [(2,t204250)])
theorem t192805_ok : checkTreeNode 12 85 14 [1,3,0,10,6,5,13,12,8,7,2] [] [] t192805 = true := by
  dsimp only [t192805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204249_ok,t204250_ok]
  decide +kernel
def t192804 : CertTree := (.conflictDup 0 3 8 11)
theorem t192804_ok : checkTreeNode 12 85 14 [1,3,13,10,6,5,0,12,8,7,2] [] [] t192804 = true := by
  decide +kernel
def t192803 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192803_ok : checkTreeNode 12 85 14 [1,3,0,10,6,5,0,12,8,7,2] [13] [] t192803 = true := by
  decide +kernel
def t192802 : CertTree := (.conflictDup 5 7 7 9)
theorem t192802_ok : checkTreeNode 12 85 14 [1,3,12,0,6,5,13,8,10,7,2] [] [] t192802 = true := by
  decide +kernel
def t192801 : CertTree := (.conflictDup 3 5 8 11)
theorem t192801_ok : checkTreeNode 12 85 14 [1,3,12,13,6,5,0,8,10,7,2] [] [] t192801 = true := by
  decide +kernel
def t192800 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t192800_ok : checkTreeNode 12 85 14 [1,3,12,0,6,5,0,8,10,7,2] [13] [] t192800 = true := by
  decide +kernel
def t192799 : CertTree := (.conflictDup 6 8 8 10)
theorem t192799_ok : checkTreeNode 12 85 14 [1,3,0,10,6,5,12,8,13,7,2] [] [] t192799 = true := by
  decide +kernel
def t192798 : CertTree := (.conflictDup 0 3 5 7)
theorem t192798_ok : checkTreeNode 12 85 14 [1,3,13,10,6,5,12,8,0,7,2] [] [] t192798 = true := by
  decide +kernel
def t192797 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192797_ok : checkTreeNode 12 85 14 [1,3,0,10,6,5,12,8,0,7,2] [13] [] t192797 = true := by
  decide +kernel
def t192796 : CertTree := (.branch false t204246 [(2,t204247),(8,t204248)])
theorem t192796_ok : checkTreeNode 12 85 14 [1,3,0,10,6,5,8,12,0,7,2] [] [] t192796 = true := by
  dsimp only [t192796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204246_ok,t204247_ok,t204248_ok]
  decide +kernel
def t192795 : CertTree := (.conflictDup 6 8 8 11)
theorem t192795_ok : checkTreeNode 12 85 14 [1,3,0,8,6,5,12,10,13,7,2] [] [] t192795 = true := by
  decide +kernel
def t192794 : CertTree := (.conflictDup 2 5 5 8)
theorem t192794_ok : checkTreeNode 12 85 14 [1,3,13,8,6,5,12,10,0,7,2] [] [] t192794 = true := by
  decide +kernel
def t192793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192793_ok : checkTreeNode 12 85 14 [1,3,0,8,6,5,12,10,0,7,2] [13] [] t192793 = true := by
  decide +kernel
def t192792 : CertTree := (.conflictDup 6 8 8 11)
theorem t192792_ok : checkTreeNode 12 85 14 [1,3,0,8,6,5,10,12,13,7,2] [] [] t192792 = true := by
  decide +kernel
def t192791 : CertTree := (.conflictDup 2 5 5 8)
theorem t192791_ok : checkTreeNode 12 85 14 [1,3,13,8,6,5,10,12,0,7,2] [] [] t192791 = true := by
  decide +kernel
def t192790 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192790_ok : checkTreeNode 12 85 14 [1,3,0,8,6,5,10,12,0,7,2] [13] [] t192790 = true := by
  decide +kernel
def t192789 : CertTree := (.conflictDup 4 7 7 10)
theorem t192789_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,13,9,7,8,2] [] [] t192789 = true := by
  decide +kernel
def t192788 : CertTree := (.conflictDup 0 3 8 11)
theorem t192788_ok : checkTreeNode 12 85 14 [1,3,13,12,6,5,0,9,7,8,2] [] [] t192788 = true := by
  decide +kernel
def t192787 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192787_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,0,9,7,8,2] [13] [] t192787 = true := by
  decide +kernel
def t192786 : CertTree := (.conflictDup 3 5 7 9)
theorem t192786_ok : checkTreeNode 12 85 14 [1,3,0,13,6,5,9,12,7,8,2] [] [] t192786 = true := by
  decide +kernel
def t192785 : CertTree := (.conflictDup 0 3 8 11)
theorem t192785_ok : checkTreeNode 12 85 14 [1,3,13,0,6,5,9,12,7,8,2] [] [] t192785 = true := by
  decide +kernel
def t192784 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192784_ok : checkTreeNode 12 85 14 [1,3,0,0,6,5,9,12,7,8,2] [13] [] t192784 = true := by
  decide +kernel
def t192783 : CertTree := (.conflictDup 4 7 7 9)
theorem t192783_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,9,13,7,8,2] [] [] t192783 = true := by
  decide +kernel
def t192782 : CertTree := (.conflictDup 0 3 8 11)
theorem t192782_ok : checkTreeNode 12 85 14 [1,3,13,12,6,5,9,0,7,8,2] [] [] t192782 = true := by
  decide +kernel
def t192781 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192781_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,9,0,7,8,2] [13] [] t192781 = true := by
  decide +kernel
def t192780 : CertTree := (.conflictDup 4 7 7 10)
theorem t192780_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,13,7,9,8,2] [] [] t192780 = true := by
  decide +kernel
def t192779 : CertTree := (.conflictDup 0 3 8 10)
theorem t192779_ok : checkTreeNode 12 85 14 [1,3,13,12,6,5,0,7,9,8,2] [] [] t192779 = true := by
  decide +kernel
def t192778 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192778_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,0,7,9,8,2] [13] [] t192778 = true := by
  decide +kernel
def t192777 : CertTree := (.conflictDup 3 6 8 11)
theorem t192777_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,9,7,13,8,2] [] [] t192777 = true := by
  decide +kernel
def t192776 : CertTree := (.conflictDup 1 3 6 8)
theorem t192776_ok : checkTreeNode 12 85 14 [1,3,13,12,6,5,9,7,0,8,2] [] [] t192776 = true := by
  decide +kernel
def t192775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192775_ok : checkTreeNode 12 85 14 [1,3,0,12,6,5,9,7,0,8,2] [13] [] t192775 = true := by
  decide +kernel
def t192774 : CertTree := (.conflictDup 4 7 8 11)
theorem t192774_ok : checkTreeNode 12 85 14 [1,3,0,9,6,5,12,7,13,8,2] [] [] t192774 = true := by
  decide +kernel
def t192773 : CertTree := (.conflictDup 0 3 5 7)
theorem t192773_ok : checkTreeNode 12 85 14 [1,3,13,9,6,5,12,7,0,8,2] [] [] t192773 = true := by
  decide +kernel
def t192772 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192772_ok : checkTreeNode 12 85 14 [1,3,0,9,6,5,12,7,0,8,2] [13] [] t192772 = true := by
  decide +kernel
def t169497 : CertTree := (.conflictDup 3 5 8 10)
theorem t169497_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,9,6,11,8,2] [] [] t169497 = true := by
  decide +kernel
def t169496 : CertTree := (.conflictDup 2 4 8 10)
theorem t169496_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,9,6,11,8,2] [] [] t169496 = true := by
  decide +kernel
def t169495 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169495_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,9,6,11,8,2] [12] [] t169495 = true := by
  decide +kernel
def t169494 : CertTree := (.conflictDup 5 8 8 10)
theorem t169494_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,6,12,8,2] [] [] t169494 = true := by
  decide +kernel
def t169493 : CertTree := (.conflictDup 1 3 6 8)
theorem t169493_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,9,6,0,8,2] [] [] t169493 = true := by
  decide +kernel
def t169492 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169492_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,6,0,8,2] [12] [] t169492 = true := by
  decide +kernel
def t169491 : CertTree := (.conflictDup 4 7 8 11)
theorem t169491_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,8,6,12,9,2] [] [] t169491 = true := by
  decide +kernel
def t169490 : CertTree := (.conflictDup 2 4 5 8)
theorem t169490_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,8,6,0,9,2] [] [] t169490 = true := by
  decide +kernel
def t169489 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169489_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,8,6,0,9,2] [12] [] t169489 = true := by
  decide +kernel
def t169488 : CertTree := (.conflictDup 4 7 7 10)
theorem t169488_ok : checkTreeNode 12 85 13 [1,3,0,7,8,5,12,6,10,9,2] [] [] t169488 = true := by
  decide +kernel
def t169487 : CertTree := (.conflictDup 2 4 8 10)
theorem t169487_ok : checkTreeNode 12 85 13 [1,3,12,7,8,5,0,6,10,9,2] [] [] t169487 = true := by
  decide +kernel
def t169486 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169486_ok : checkTreeNode 12 85 13 [1,3,0,7,8,5,0,6,10,9,2] [12] [] t169486 = true := by
  decide +kernel
def t169485 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169485_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,0,6,9,12,2] [] [] t169485 = true := by
  decide +kernel
def t169484 : CertTree := (.dual 20 [(1,p 0xb96a48b52078c41862083102),(7,p 0xb5282108)] [])
theorem t169484_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,12,6,9,0,2] [] [] t169484 = true := by
  decide +kernel
def t169483 : CertTree := (.dual 10000 [(714,p 0x5cb5245a904c939841ca),(1429,p 0x172d492239cc)] [])
theorem t169483_ok : checkTreeNode 12 85 13 [1,3,7,12,8,5,0,6,9,0,2] [] [] t169483 = true := by
  decide +kernel
def t169482 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169482_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,0,6,9,0,2] [12] [] t169482 = true := by
  decide +kernel
def t169414 : CertTree := (.conflictDup 5 7 8 11)
theorem t169414_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,12,10,8,7,2] [] [] t169414 = true := by
  decide +kernel
def t169413 : CertTree := (.conflictDup 3 5 7 9)
theorem t169413_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,0,10,8,7,2] [] [] t169413 = true := by
  decide +kernel
def t169412 : CertTree := (.conflictDup 1 3 8 10)
theorem t169412_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,0,10,8,7,2] [] [] t169412 = true := by
  decide +kernel
def t169411 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t169411_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,0,10,8,7,2] [12] [] t169411 = true := by
  decide +kernel
def t169410 : CertTree := (.branch false t192803 [(2,t192804),(6,t192805)])
theorem t169410_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,12,8,7,2] [] [] t169410 = true := by
  dsimp only [t169410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192803_ok,t192804_ok,t192805_ok]
  decide +kernel
def t169409 : CertTree := (.conflictDup 5 7 8 11)
theorem t169409_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,12,0,8,7,2] [] [] t169409 = true := by
  decide +kernel
def t169408 : CertTree := (.conflictDup 1 3 8 10)
theorem t169408_ok : checkTreeNode 12 85 13 [1,3,12,10,6,5,0,0,8,7,2] [] [] t169408 = true := by
  decide +kernel
def t169407 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t169407_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,0,8,7,2] [12] [] t169407 = true := by
  decide +kernel
def t169406 : CertTree := (.conflictDup 5 7 8 10)
theorem t169406_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,12,8,10,7,2] [] [] t169406 = true := by
  decide +kernel
def t169405 : CertTree := (.conflictDup 3 5 7 9)
theorem t169405_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,0,8,10,7,2] [] [] t169405 = true := by
  decide +kernel
def t169404 : CertTree := (.branch false t192800 [(3,t192801),(6,t192802)])
theorem t169404_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,0,8,10,7,2] [] [] t169404 = true := by
  dsimp only [t169404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192800_ok,t192801_ok,t192802_ok]
  decide +kernel
def t169403 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t169403_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,0,8,10,7,2] [12] [] t169403 = true := by
  decide +kernel
def t169402 : CertTree := (.conflictDup 4 7 8 11)
theorem t169402_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,10,8,12,7,2] [] [] t169402 = true := by
  decide +kernel
def t169401 : CertTree := (.conflictDup 3 5 6 8)
theorem t169401_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,10,8,0,7,2] [] [] t169401 = true := by
  decide +kernel
def t169400 : CertTree := (.conflictDup 1 3 5 7)
theorem t169400_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,10,8,0,7,2] [] [] t169400 = true := by
  decide +kernel
def t169399 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169399_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,10,8,0,7,2] [12] [] t169399 = true := by
  decide +kernel
def t169398 : CertTree := (.conflictDup 3 6 8 11)
theorem t169398_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,8,12,7,2] [] [] t169398 = true := by
  decide +kernel
def t169397 : CertTree := (.branch false t192797 [(2,t192798),(8,t192799)])
theorem t169397_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,12,8,0,7,2] [] [] t169397 = true := by
  dsimp only [t169397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192797_ok,t192798_ok,t192799_ok]
  decide +kernel
def t169396 : CertTree := (.conflictDup 0 3 3 5)
theorem t169396_ok : checkTreeNode 12 85 13 [1,3,12,10,6,5,0,8,0,7,2] [] [] t169396 = true := by
  decide +kernel
def t169395 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169395_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,0,8,0,7,2] [12] [] t169395 = true := by
  decide +kernel
def t169394 : CertTree := (.conflictDup 4 7 8 10)
theorem t169394_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,8,10,12,7,2] [] [] t169394 = true := by
  decide +kernel
def t169393 : CertTree := (.conflictDup 3 5 6 8)
theorem t169393_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,8,10,0,7,2] [] [] t169393 = true := by
  decide +kernel
def t169392 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t169392_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,8,10,0,7,2] [] [] t169392 = true := by
  decide +kernel
def t169391 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169391_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,8,10,0,7,2] [12] [] t169391 = true := by
  decide +kernel
def t169390 : CertTree := (.conflictDup 3 6 8 11)
theorem t169390_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,8,0,12,7,2] [] [] t169390 = true := by
  decide +kernel
def t169389 : CertTree := (.advance 5 7 t192796)
theorem t169389_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,8,12,0,7,2] [] [] t169389 = true := by
  dsimp only [t169389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192796_ok]
  decide +kernel
def t169388 : CertTree := (.conflictDup 0 3 3 5)
theorem t169388_ok : checkTreeNode 12 85 13 [1,3,12,10,6,5,8,0,0,7,2] [] [] t169388 = true := by
  decide +kernel
def t169387 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169387_ok : checkTreeNode 12 85 13 [1,3,0,10,6,5,8,0,0,7,2] [12] [] t169387 = true := by
  decide +kernel
def t169386 : CertTree := (.conflictDup 3 6 8 10)
theorem t169386_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,0,10,12,7,2] [] [] t169386 = true := by
  decide +kernel
def t169385 : CertTree := (.branch false t192793 [(2,t192794),(8,t192795)])
theorem t169385_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,12,10,0,7,2] [] [] t169385 = true := by
  dsimp only [t169385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192793_ok,t192794_ok,t192795_ok]
  decide +kernel
def t169384 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t169384_ok : checkTreeNode 12 85 13 [1,3,12,8,6,5,0,10,0,7,2] [] [] t169384 = true := by
  decide +kernel
def t169383 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169383_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,0,10,0,7,2] [12] [] t169383 = true := by
  decide +kernel
def t169382 : CertTree := (.conflictDup 4 7 8 11)
theorem t169382_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,10,0,12,7,2] [] [] t169382 = true := by
  decide +kernel
def t169381 : CertTree := (.branch false t192790 [(2,t192791),(8,t192792)])
theorem t169381_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,10,12,0,7,2] [] [] t169381 = true := by
  dsimp only [t169381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192790_ok,t192791_ok,t192792_ok]
  decide +kernel
def t169380 : CertTree := (.conflictDup 1 3 5 7)
theorem t169380_ok : checkTreeNode 12 85 13 [1,3,12,8,6,5,10,0,0,7,2] [] [] t169380 = true := by
  decide +kernel
def t169379 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169379_ok : checkTreeNode 12 85 13 [1,3,0,8,6,5,10,0,0,7,2] [12] [] t169379 = true := by
  decide +kernel
def t169378 : CertTree := (.conflictDup 5 7 8 11)
theorem t169378_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,12,9,7,8,2] [] [] t169378 = true := by
  decide +kernel
def t169377 : CertTree := (.branch false t192787 [(2,t192788),(6,t192789)])
theorem t169377_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,0,9,7,8,2] [] [] t169377 = true := by
  dsimp only [t169377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192787_ok,t192788_ok,t192789_ok]
  decide +kernel
def t169376 : CertTree := (.conflictDup 1 3 8 10)
theorem t169376_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,0,9,7,8,2] [] [] t169376 = true := by
  decide +kernel
def t169375 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t169375_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,0,9,7,8,2] [12] [] t169375 = true := by
  decide +kernel
def t169374 : CertTree := (.branch false t192784 [(2,t192785),(3,t192786)])
theorem t169374_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,9,12,7,8,2] [] [] t169374 = true := by
  dsimp only [t169374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192784_ok,t192785_ok,t192786_ok]
  decide +kernel
def t169373 : CertTree := (.branch false t192781 [(2,t192782),(7,t192783)])
theorem t169373_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,9,0,7,8,2] [] [] t169373 = true := by
  dsimp only [t169373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192781_ok,t192782_ok,t192783_ok]
  decide +kernel
def t169372 : CertTree := (.conflictDup 1 3 8 10)
theorem t169372_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,9,0,7,8,2] [] [] t169372 = true := by
  decide +kernel
def t169371 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t169371_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,9,0,7,8,2] [12] [] t169371 = true := by
  decide +kernel
def t169370 : CertTree := (.conflictDup 6 8 8 11)
theorem t169370_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,12,7,9,8,2] [] [] t169370 = true := by
  decide +kernel
def t169369 : CertTree := (.branch false t192778 [(2,t192779),(6,t192780)])
theorem t169369_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,0,7,9,8,2] [] [] t169369 = true := by
  dsimp only [t169369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192778_ok,t192779_ok,t192780_ok]
  decide +kernel
def t169368 : CertTree := (.conflictDup 0 3 7 9)
theorem t169368_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,0,7,9,8,2] [] [] t169368 = true := by
  decide +kernel
def t169367 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t169367_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,0,7,9,8,2] [12] [] t169367 = true := by
  decide +kernel
def t169366 : CertTree := (.conflictDup 4 7 8 10)
theorem t169366_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,9,7,12,8,2] [] [] t169366 = true := by
  decide +kernel
def t169365 : CertTree := (.branch false t192775 [(2,t192776),(8,t192777)])
theorem t169365_ok : checkTreeNode 12 85 13 [1,3,0,12,6,5,9,7,0,8,2] [] [] t169365 = true := by
  dsimp only [t169365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192775_ok,t192776_ok,t192777_ok]
  decide +kernel
def t169364 : CertTree := (.conflictDup 0 3 6 8)
theorem t169364_ok : checkTreeNode 12 85 13 [1,3,12,0,6,5,9,7,0,8,2] [] [] t169364 = true := by
  decide +kernel
def t169363 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169363_ok : checkTreeNode 12 85 13 [1,3,0,0,6,5,9,7,0,8,2] [12] [] t169363 = true := by
  decide +kernel
def t169362 : CertTree := (.conflictDup 3 6 8 10)
theorem t169362_ok : checkTreeNode 12 85 13 [1,3,0,9,6,5,0,7,12,8,2] [] [] t169362 = true := by
  decide +kernel
def t169361 : CertTree := (.branch false t192772 [(2,t192773),(8,t192774)])
theorem t169361_ok : checkTreeNode 12 85 13 [1,3,0,9,6,5,12,7,0,8,2] [] [] t169361 = true := by
  dsimp only [t169361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192772_ok,t192773_ok,t192774_ok]
  decide +kernel
def t169360 : CertTree := (.conflictDup 1 3 3 5)
theorem t169360_ok : checkTreeNode 12 85 13 [1,3,12,9,6,5,0,7,0,8,2] [] [] t169360 = true := by
  decide +kernel
def t169359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169359_ok : checkTreeNode 12 85 13 [1,3,0,9,6,5,0,7,0,8,2] [12] [] t169359 = true := by
  decide +kernel
def t134138 : CertTree := (.conflictDup 6 8 8 10)
theorem t134138_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,11,6,9,8,2] [] [] t134138 = true := by
  decide +kernel
def t134137 : CertTree := (.conflictDup 3 6 7 10)
theorem t134137_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,0,6,9,8,2] [] [] t134137 = true := by
  decide +kernel
def t134136 : CertTree := (.conflictDup 0 3 7 9)
theorem t134136_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,0,6,9,8,2] [] [] t134136 = true := by
  decide +kernel
def t134135 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134135_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,6,9,8,2] [11] [] t134135 = true := by
  decide +kernel
def t134134 : CertTree := (.branch false t169495 [(2,t169496),(4,t169497)])
theorem t134134_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,6,11,8,2] [] [] t134134 = true := by
  dsimp only [t134134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169495_ok,t169496_ok,t169497_ok]
  decide +kernel
def t134133 : CertTree := (.branch false t169492 [(2,t169493),(8,t169494)])
theorem t134133_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,9,6,0,8,2] [] [] t134133 = true := by
  dsimp only [t134133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169492_ok,t169493_ok,t169494_ok]
  decide +kernel
def t134132 : CertTree := (.conflictDup 0 3 6 8)
theorem t134132_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,9,6,0,8,2] [] [] t134132 = true := by
  decide +kernel
def t134131 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134131_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,6,0,8,2] [11] [] t134131 = true := by
  decide +kernel
def t134130 : CertTree := (.conflictDup 3 6 8 11)
theorem t134130_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,6,11,8,2] [] [] t134130 = true := by
  decide +kernel
def t134129 : CertTree := (.conflictDup 3 5 5 7)
theorem t134129_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,11,6,0,8,2] [] [] t134129 = true := by
  decide +kernel
def t134128 : CertTree := (.conflictDup 1 3 4 6)
theorem t134128_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,0,6,0,8,2] [] [] t134128 = true := by
  decide +kernel
def t134127 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134127_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,6,0,8,2] [11] [] t134127 = true := by
  decide +kernel
def t134126 : CertTree := (.branch false t169489 [(2,t169490),(8,t169491)])
theorem t134126_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,8,6,0,9,2] [] [] t134126 = true := by
  dsimp only [t134126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169489_ok,t169490_ok,t169491_ok]
  decide +kernel
def t134125 : CertTree := (.branch false t169486 [(2,t169487),(6,t169488)])
theorem t134125_ok : checkTreeNode 12 85 12 [1,3,0,7,8,5,0,6,10,9,2] [] [] t134125 = true := by
  dsimp only [t134125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169486_ok,t169487_ok,t169488_ok]
  decide +kernel
def t134124 : CertTree := (.branch false t169482 [(3,t169483),(6,t169484),(9,t169485)])
theorem t134124_ok : checkTreeNode 12 85 12 [1,3,7,0,8,5,0,6,9,0,2] [] [] t134124 = true := by
  dsimp only [t134124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169482_ok,t169483_ok,t169484_ok,t169485_ok]
  decide +kernel
def t134104 : CertTree := (.branch false t169411 [(2,t169412),(3,t169413),(6,t169414)])
theorem t134104_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,0,10,8,7,2] [] [] t134104 = true := by
  dsimp only [t134104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169411_ok,t169412_ok,t169413_ok,t169414_ok]
  decide +kernel
def t134103 : CertTree := (.branch false t169407 [(2,t169408),(6,t169409),(7,t169410)])
theorem t134103_ok : checkTreeNode 12 85 12 [1,3,0,10,6,5,0,0,8,7,2] [] [] t134103 = true := by
  dsimp only [t134103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169407_ok,t169408_ok,t169409_ok,t169410_ok]
  decide +kernel
def t134102 : CertTree := (.branch false t169403 [(2,t169404),(3,t169405),(6,t169406)])
theorem t134102_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,0,8,10,7,2] [] [] t134102 = true := by
  dsimp only [t134102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169403_ok,t169404_ok,t169405_ok,t169406_ok]
  decide +kernel
def t134101 : CertTree := (.branch false t169399 [(2,t169400),(3,t169401),(8,t169402)])
theorem t134101_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,10,8,0,7,2] [] [] t134101 = true := by
  dsimp only [t134101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169399_ok,t169400_ok,t169401_ok,t169402_ok]
  decide +kernel
def t134100 : CertTree := (.branch false t169395 [(2,t169396),(6,t169397),(8,t169398)])
theorem t134100_ok : checkTreeNode 12 85 12 [1,3,0,10,6,5,0,8,0,7,2] [] [] t134100 = true := by
  dsimp only [t134100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169395_ok,t169396_ok,t169397_ok,t169398_ok]
  decide +kernel
def t134099 : CertTree := (.branch false t169391 [(2,t169392),(3,t169393),(8,t169394)])
theorem t134099_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,8,10,0,7,2] [] [] t134099 = true := by
  dsimp only [t134099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169391_ok,t169392_ok,t169393_ok,t169394_ok]
  decide +kernel
def t134098 : CertTree := (.branch false t169387 [(2,t169388),(7,t169389),(8,t169390)])
theorem t134098_ok : checkTreeNode 12 85 12 [1,3,0,10,6,5,8,0,0,7,2] [] [] t134098 = true := by
  dsimp only [t134098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169387_ok,t169388_ok,t169389_ok,t169390_ok]
  decide +kernel
def t134097 : CertTree := (.branch false t169383 [(2,t169384),(6,t169385),(8,t169386)])
theorem t134097_ok : checkTreeNode 12 85 12 [1,3,0,8,6,5,0,10,0,7,2] [] [] t134097 = true := by
  dsimp only [t134097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169383_ok,t169384_ok,t169385_ok,t169386_ok]
  decide +kernel
def t134096 : CertTree := (.branch false t169379 [(2,t169380),(7,t169381),(8,t169382)])
theorem t134096_ok : checkTreeNode 12 85 12 [1,3,0,8,6,5,10,0,0,7,2] [] [] t134096 = true := by
  dsimp only [t134096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169379_ok,t169380_ok,t169381_ok,t169382_ok]
  decide +kernel
def t134095 : CertTree := (.branch false t169375 [(2,t169376),(3,t169377),(6,t169378)])
theorem t134095_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,0,9,7,8,2] [] [] t134095 = true := by
  dsimp only [t134095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169375_ok,t169376_ok,t169377_ok,t169378_ok]
  decide +kernel
def t134094 : CertTree := (.branch false t169371 [(2,t169372),(3,t169373),(7,t169374)])
theorem t134094_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,9,0,7,8,2] [] [] t134094 = true := by
  dsimp only [t134094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169371_ok,t169372_ok,t169373_ok,t169374_ok]
  decide +kernel
def t134093 : CertTree := (.branch false t169367 [(2,t169368),(3,t169369),(6,t169370)])
theorem t134093_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,0,7,9,8,2] [] [] t134093 = true := by
  dsimp only [t134093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169367_ok,t169368_ok,t169369_ok,t169370_ok]
  decide +kernel
def t134092 : CertTree := (.branch false t169363 [(2,t169364),(3,t169365),(8,t169366)])
theorem t134092_ok : checkTreeNode 12 85 12 [1,3,0,0,6,5,9,7,0,8,2] [] [] t134092 = true := by
  dsimp only [t134092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169363_ok,t169364_ok,t169365_ok,t169366_ok]
  decide +kernel
def t134091 : CertTree := (.branch false t169359 [(2,t169360),(6,t169361),(8,t169362)])
theorem t134091_ok : checkTreeNode 12 85 12 [1,3,0,9,6,5,0,7,0,8,2] [] [] t134091 = true := by
  dsimp only [t134091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169359_ok,t169360_ok,t169361_ok,t169362_ok]
  decide +kernel
def t95894 : CertTree := (.branch false t134135 [(2,t134136),(4,t134137),(6,t134138)])
theorem t95894_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,6,9,8,2] [] [] t95894 = true := by
  dsimp only [t95894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134135_ok,t134136_ok,t134137_ok,t134138_ok]
  decide +kernel
def t95893 : CertTree := (.branch false t134131 [(2,t134132),(4,t134133),(8,t134134)])
theorem t95893_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,6,0,8,2] [] [] t95893 = true := by
  dsimp only [t95893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134131_ok,t134132_ok,t134133_ok,t134134_ok]
  decide +kernel
def t95892 : CertTree := (.branch false t134127 [(2,t134128),(6,t134129),(8,t134130)])
theorem t95892_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,6,0,8,2] [] [] t95892 = true := by
  dsimp only [t95892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134127_ok,t134128_ok,t134129_ok,t134130_ok]
  decide +kernel
def t95891 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t95891_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,6,8,9,2] [] [] t95891 = true := by
  decide +kernel
def t95890 : CertTree := (.conflictDup 3 5 8 10)
theorem t95890_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,6,8,9,2] [] [] t95890 = true := by
  decide +kernel
def t95889 : CertTree := (.conflictDup 2 4 8 10)
theorem t95889_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,6,8,9,2] [] [] t95889 = true := by
  decide +kernel
def t95888 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95888_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,6,8,9,2] [10] [] t95888 = true := by
  decide +kernel
def t95887 : CertTree := (.conflictDup 5 8 8 10)
theorem t95887_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,6,10,9,2] [] [] t95887 = true := by
  decide +kernel
def t95886 : CertTree := (.advance 9 11 t134126)
theorem t95886_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,8,6,0,9,2] [] [] t95886 = true := by
  dsimp only [t95886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134126_ok]
  decide +kernel
def t95885 : CertTree := (.conflictDup 0 3 6 8)
theorem t95885_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,8,6,0,9,2] [] [] t95885 = true := by
  decide +kernel
def t95884 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t95884_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,6,0,9,2] [10] [] t95884 = true := by
  decide +kernel
def t95883 : CertTree := (.advance 9 11 t134125)
theorem t95883_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,0,6,10,9,2] [] [] t95883 = true := by
  dsimp only [t95883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134125_ok]
  decide +kernel
def t95882 : CertTree := (.conflictDup 3 5 5 7)
theorem t95882_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,10,6,0,9,2] [] [] t95882 = true := by
  decide +kernel
def t95881 : CertTree := (.conflictDup 1 3 4 6)
theorem t95881_ok : checkTreeNode 12 85 11 [1,3,10,7,8,5,0,6,0,9,2] [] [] t95881 = true := by
  decide +kernel
def t95880 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95880_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,0,6,0,9,2] [10] [] t95880 = true := by
  decide +kernel
def t95879 : CertTree := (.advance 0 3 t134124)
theorem t95879_ok : checkTreeNode 12 85 11 [1,3,7,0,8,5,0,6,9,0,2] [] [] t95879 = true := by
  dsimp only [t95879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134124_ok]
  decide +kernel
def t95816 : CertTree := (.advance 4 6 t134104)
theorem t95816_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,10,8,7,2] [] [] t95816 = true := by
  dsimp only [t95816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134104_ok]
  decide +kernel
def t95815 : CertTree := (.conflictDup 5 7 8 10)
theorem t95815_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,10,0,8,7,2] [] [] t95815 = true := by
  decide +kernel
def t95814 : CertTree := (.advance 4 6 t134103)
theorem t95814_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,0,0,8,7,2] [] [] t95814 = true := by
  dsimp only [t95814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134103_ok]
  decide +kernel
def t95813 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t95813_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,0,0,8,7,2] [] [] t95813 = true := by
  decide +kernel
def t95812 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t95812_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,0,8,7,2] [10] [] t95812 = true := by
  decide +kernel
def t95811 : CertTree := (.advance 4 6 t134102)
theorem t95811_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,8,10,7,2] [] [] t95811 = true := by
  dsimp only [t95811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134102_ok]
  decide +kernel
def t95810 : CertTree := (.advance 4 6 t134101)
theorem t95810_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,10,8,0,7,2] [] [] t95810 = true := by
  dsimp only [t95810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134101_ok]
  decide +kernel
def t95809 : CertTree := (.advance 4 6 t134100)
theorem t95809_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,0,8,0,7,2] [] [] t95809 = true := by
  dsimp only [t95809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134100_ok]
  decide +kernel
def t95808 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t95808_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,0,8,0,7,2] [] [] t95808 = true := by
  decide +kernel
def t95807 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95807_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,8,0,7,2] [10] [] t95807 = true := by
  decide +kernel
def t95806 : CertTree := (.conflictDup 4 7 8 11)
theorem t95806_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,8,0,10,7,2] [] [] t95806 = true := by
  decide +kernel
def t95805 : CertTree := (.advance 4 6 t134099)
theorem t95805_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,8,10,0,7,2] [] [] t95805 = true := by
  dsimp only [t95805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134099_ok]
  decide +kernel
def t95804 : CertTree := (.advance 4 6 t134098)
theorem t95804_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,8,0,0,7,2] [] [] t95804 = true := by
  dsimp only [t95804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134098_ok]
  decide +kernel
def t95803 : CertTree := (.conflictDup 1 3 5 7)
theorem t95803_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,8,0,0,7,2] [] [] t95803 = true := by
  decide +kernel
def t95802 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95802_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,8,0,0,7,2] [10] [] t95802 = true := by
  decide +kernel
def t95801 : CertTree := (.conflictDup 3 6 8 11)
theorem t95801_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,0,10,7,2] [] [] t95801 = true := by
  decide +kernel
def t95800 : CertTree := (.advance 4 6 t134097)
theorem t95800_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,10,0,7,2] [] [] t95800 = true := by
  dsimp only [t95800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134097_ok]
  decide +kernel
def t95799 : CertTree := (.advance 4 6 t134096)
theorem t95799_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,10,0,0,7,2] [] [] t95799 = true := by
  dsimp only [t95799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134096_ok]
  decide +kernel
def t95798 : CertTree := (.conflictDup 0 3 3 5)
theorem t95798_ok : checkTreeNode 12 85 11 [1,3,10,8,6,5,0,0,0,7,2] [] [] t95798 = true := by
  decide +kernel
def t95797 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95797_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,0,0,7,2] [10] [] t95797 = true := by
  decide +kernel
def t95796 : CertTree := (.advance 4 6 t134095)
theorem t95796_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,9,7,8,2] [] [] t95796 = true := by
  dsimp only [t95796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134095_ok]
  decide +kernel
def t95795 : CertTree := (.advance 4 6 t134094)
theorem t95795_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,0,7,8,2] [] [] t95795 = true := by
  dsimp only [t95795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134094_ok]
  decide +kernel
def t95794 : CertTree := (.conflictDup 6 8 8 10)
theorem t95794_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,8,7,10,2] [] [] t95794 = true := by
  decide +kernel
def t95793 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t95793_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,9,8,7,0,2] [] [] t95793 = true := by
  decide +kernel
def t95792 : CertTree := (.conflictDup 0 3 5 7)
theorem t95792_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,9,8,7,0,2] [] [] t95792 = true := by
  decide +kernel
def t95791 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95791_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,8,7,0,2] [10] [] t95791 = true := by
  decide +kernel
def t95790 : CertTree := (.conflictDup 1 3 9 11)
theorem t95790_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,0,8,7,10,2] [] [] t95790 = true := by
  decide +kernel
def t95789 : CertTree := (.conflictDup 5 7 7 9)
theorem t95789_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,10,8,7,0,2] [] [] t95789 = true := by
  decide +kernel
def t95788 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t95788_ok : checkTreeNode 12 85 11 [1,3,9,10,6,5,0,8,7,0,2] [] [] t95788 = true := by
  decide +kernel
def t95787 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95787_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,0,8,7,0,2] [10] [] t95787 = true := by
  decide +kernel
def t95786 : CertTree := (.conflictDup 4 7 8 11)
theorem t95786_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,8,9,7,10,2] [] [] t95786 = true := by
  decide +kernel
def t95785 : CertTree := (.conflictDup 3 5 7 9)
theorem t95785_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,8,9,7,0,2] [] [] t95785 = true := by
  decide +kernel
def t95784 : CertTree := (.conflictDup 1 3 5 7)
theorem t95784_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,8,9,7,0,2] [] [] t95784 = true := by
  decide +kernel
def t95783 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95783_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,8,9,7,0,2] [10] [] t95783 = true := by
  decide +kernel
def t95782 : CertTree := (.conflictDup 4 7 8 11)
theorem t95782_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,8,0,7,10,2] [] [] t95782 = true := by
  decide +kernel
def t95781 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95781_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,8,10,7,0,2] [] [] t95781 = true := by
  decide +kernel
def t95780 : CertTree := (.conflictDup 1 3 5 7)
theorem t95780_ok : checkTreeNode 12 85 11 [1,3,10,9,6,5,8,0,7,0,2] [] [] t95780 = true := by
  decide +kernel
def t95779 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95779_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,8,0,7,0,2] [10] [] t95779 = true := by
  decide +kernel
def t95778 : CertTree := (.conflictDup 3 6 8 11)
theorem t95778_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,9,7,10,2] [] [] t95778 = true := by
  decide +kernel
def t95777 : CertTree := (.conflictDup 3 6 6 8)
theorem t95777_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,10,9,7,0,2] [] [] t95777 = true := by
  decide +kernel
def t95776 : CertTree := (.conflictDup 0 3 3 5)
theorem t95776_ok : checkTreeNode 12 85 11 [1,3,10,8,6,5,0,9,7,0,2] [] [] t95776 = true := by
  decide +kernel
def t95775 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95775_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,9,7,0,2] [10] [] t95775 = true := by
  decide +kernel
def t95774 : CertTree := (.advance 4 6 t134093)
theorem t95774_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,0,7,9,8,2] [] [] t95774 = true := by
  dsimp only [t95774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134093_ok]
  decide +kernel
def t95773 : CertTree := (.advance 4 6 t134092)
theorem t95773_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,7,0,8,2] [] [] t95773 = true := by
  dsimp only [t95773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134092_ok]
  decide +kernel
def t95772 : CertTree := (.advance 4 6 t134091)
theorem t95772_ok : checkTreeNode 12 85 11 [1,3,0,9,6,5,0,7,0,8,2] [] [] t95772 = true := by
  dsimp only [t95772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134091_ok]
  decide +kernel
def t95771 : CertTree := (.conflictDup 4 7 8 11)
theorem t95771_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,7,8,10,2] [] [] t95771 = true := by
  decide +kernel
def t95770 : CertTree := (.conflictDup 3 5 6 8)
theorem t95770_ok : checkTreeNode 12 85 11 [1,3,0,10,6,5,9,7,8,0,2] [] [] t95770 = true := by
  decide +kernel
def t95769 : CertTree := (.conflictDup 0 3 5 7)
theorem t95769_ok : checkTreeNode 12 85 11 [1,3,10,0,6,5,9,7,8,0,2] [] [] t95769 = true := by
  decide +kernel
def t95768 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95768_ok : checkTreeNode 12 85 11 [1,3,0,0,6,5,9,7,8,0,2] [10] [] t95768 = true := by
  decide +kernel
def t95767 : CertTree := (.conflictDup 1 3 9 11)
theorem t95767_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,0,7,8,10,2] [] [] t95767 = true := by
  decide +kernel
def t95766 : CertTree := (.conflictDup 5 7 7 9)
theorem t95766_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,10,7,8,0,2] [] [] t95766 = true := by
  decide +kernel
def t95765 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t95765_ok : checkTreeNode 12 85 11 [1,3,9,10,6,5,0,7,8,0,2] [] [] t95765 = true := by
  decide +kernel
def t95764 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95764_ok : checkTreeNode 12 85 11 [1,3,9,0,6,5,0,7,8,0,2] [10] [] t95764 = true := by
  decide +kernel
def t95763 : CertTree := (.conflictDup 3 6 8 10)
theorem t95763_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,7,9,10,2] [] [] t95763 = true := by
  decide +kernel
def t95762 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95762_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,10,7,9,0,2] [] [] t95762 = true := by
  decide +kernel
def t95761 : CertTree := (.conflictDup 0 3 3 5)
theorem t95761_ok : checkTreeNode 12 85 11 [1,3,10,8,6,5,0,7,9,0,2] [] [] t95761 = true := by
  decide +kernel
def t95760 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95760_ok : checkTreeNode 12 85 11 [1,3,0,8,6,5,0,7,9,0,2] [10] [] t95760 = true := by
  decide +kernel
def t58600 : CertTree := (.advance 9 11 t95894)
theorem t58600_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,6,9,8,2] [] [] t58600 = true := by
  dsimp only [t58600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95894_ok]
  decide +kernel
def t58599 : CertTree := (.advance 9 11 t95893)
theorem t58599_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,6,0,8,2] [] [] t58599 = true := by
  dsimp only [t58599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95893_ok]
  decide +kernel
def t58598 : CertTree := (.advance 9 11 t95892)
theorem t58598_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,6,0,8,2] [] [] t58598 = true := by
  dsimp only [t58598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95892_ok]
  decide +kernel
def t58597 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t58597_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,6,0,8,2] [] [] t58597 = true := by
  decide +kernel
def t58596 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58596_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,6,0,8,2] [9] [] t58596 = true := by
  decide +kernel
def t58595 : CertTree := (.branch false t95888 [(2,t95889),(4,t95890),(6,t95891)])
theorem t58595_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,6,8,9,2] [] [] t58595 = true := by
  dsimp only [t58595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95888_ok,t95889_ok,t95890_ok,t95891_ok]
  decide +kernel
def t58594 : CertTree := (.conflictDup 5 7 7 9)
theorem t58594_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,6,8,0,2] [] [] t58594 = true := by
  decide +kernel
def t58593 : CertTree := (.conflictDup 4 6 7 9)
theorem t58593_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,6,8,0,2] [] [] t58593 = true := by
  decide +kernel
def t58592 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t58592_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,6,8,0,2] [] [] t58592 = true := by
  decide +kernel
def t58591 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58591_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,6,8,0,2] [9] [] t58591 = true := by
  decide +kernel
def t58590 : CertTree := (.branch false t95884 [(2,t95885),(4,t95886),(8,t95887)])
theorem t58590_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,6,0,9,2] [] [] t58590 = true := by
  dsimp only [t58590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95884_ok,t95885_ok,t95886_ok,t95887_ok]
  decide +kernel
def t58589 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58589_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,6,9,0,2] [] [] t58589 = true := by
  decide +kernel
def t58588 : CertTree := (.conflictDup 4 6 6 8)
theorem t58588_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,8,6,0,0,2] [] [] t58588 = true := by
  decide +kernel
def t58587 : CertTree := (.conflictDup 1 4 5 8)
theorem t58587_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,8,6,0,0,2] [] [] t58587 = true := by
  decide +kernel
def t58586 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58586_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,6,0,0,2] [9] [] t58586 = true := by
  decide +kernel
def t58585 : CertTree := (.branch false t95880 [(2,t95881),(6,t95882),(8,t95883)])
theorem t58585_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,6,0,9,2] [] [] t58585 = true := by
  dsimp only [t58585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95880_ok,t95881_ok,t95882_ok,t95883_ok]
  decide +kernel
def t58584 : CertTree := (.conflictDup 3 5 7 9)
theorem t58584_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,6,9,0,2] [] [] t58584 = true := by
  decide +kernel
def t58583 : CertTree := (.conflictDup 3 5 6 8)
theorem t58583_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,9,6,0,0,2] [] [] t58583 = true := by
  decide +kernel
def t58582 : CertTree := (.conflictDup 0 3 4 6)
theorem t58582_ok : checkTreeNode 12 85 10 [1,3,9,7,8,5,0,6,0,0,2] [] [] t58582 = true := by
  decide +kernel
def t58581 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58581_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,6,0,0,2] [9] [] t58581 = true := by
  decide +kernel
def t58580 : CertTree := (.conflictDup 0 3 9 11)
theorem t58580_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,0,6,8,9,2] [] [] t58580 = true := by
  decide +kernel
def t58579 : CertTree := (.conflictDup 5 7 7 9)
theorem t58579_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,9,6,8,0,2] [] [] t58579 = true := by
  decide +kernel
def t58578 : CertTree := (.conflictDup 4 6 7 9)
theorem t58578_ok : checkTreeNode 12 85 10 [1,3,7,0,9,5,0,6,8,0,2] [] [] t58578 = true := by
  decide +kernel
def t58577 : CertTree := (.dual 10000 [(1667,p 0xb96a4911ce61a2948),(1666,p 0x16a5111ce61a2948)] [])
theorem t58577_ok : checkTreeNode 12 85 10 [1,3,7,9,0,5,0,6,8,0,2] [] [] t58577 = true := by
  decide +kernel
def t58576 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t58576_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,0,6,8,0,2] [9] [] t58576 = true := by
  decide +kernel
def t58575 : CertTree := (.conflictDup 0 3 9 11)
theorem t58575_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,6,0,9,2] [] [] t58575 = true := by
  decide +kernel
def t58574 : CertTree := (.advance 1 3 t95879)
theorem t58574_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,6,9,0,2] [] [] t58574 = true := by
  dsimp only [t58574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95879_ok]
  decide +kernel
def t58573 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t58573_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,9,6,0,0,2] [] [] t58573 = true := by
  decide +kernel
def t58572 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t58572_ok : checkTreeNode 12 85 10 [1,3,7,9,8,5,0,6,0,0,2] [] [] t58572 = true := by
  decide +kernel
def t58571 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t58571_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,6,0,0,2] [9] [] t58571 = true := by
  decide +kernel
def t58501 : CertTree := (.branch false t95812 [(2,t95813),(3,t95814),(6,t95815),(7,t95816)])
theorem t58501_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,0,8,7,2] [] [] t58501 = true := by
  dsimp only [t58501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95812_ok,t95813_ok,t95814_ok,t95815_ok,t95816_ok]
  decide +kernel
def t58500 : CertTree := (.branch false t95807 [(2,t95808),(3,t95809),(6,t95810),(8,t95811)])
theorem t58500_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,8,0,7,2] [] [] t58500 = true := by
  dsimp only [t58500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95807_ok,t95808_ok,t95809_ok,t95810_ok,t95811_ok]
  decide +kernel
def t58499 : CertTree := (.branch false t95802 [(2,t95803),(3,t95804),(7,t95805),(8,t95806)])
theorem t58499_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,0,0,7,2] [] [] t58499 = true := by
  dsimp only [t58499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95802_ok,t95803_ok,t95804_ok,t95805_ok,t95806_ok]
  decide +kernel
def t58498 : CertTree := (.branch false t95797 [(2,t95798),(6,t95799),(7,t95800),(8,t95801)])
theorem t58498_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,0,0,7,2] [] [] t58498 = true := by
  dsimp only [t58498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95797_ok,t95798_ok,t95799_ok,t95800_ok,t95801_ok]
  decide +kernel
def t58497 : CertTree := (.advance 9 11 t95796)
theorem t58497_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,9,7,8,2] [] [] t58497 = true := by
  dsimp only [t58497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95796_ok]
  decide +kernel
def t58496 : CertTree := (.advance 9 11 t95795)
theorem t58496_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,9,0,7,8,2] [] [] t58496 = true := by
  dsimp only [t58496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95795_ok]
  decide +kernel
def t58495 : CertTree := (.conflictDup 3 5 8 10)
theorem t58495_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,0,0,7,8,2] [] [] t58495 = true := by
  decide +kernel
def t58494 : CertTree := (.dual 4 [(1,p 0x44739c2908),(2,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t58494_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,0,0,7,8,2] [] [] t58494 = true := by
  decide +kernel
def t58493 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58493_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,0,7,8,2] [9] [] t58493 = true := by
  decide +kernel
def t58492 : CertTree := (.conflictDup 4 6 9 11)
theorem t58492_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,8,7,9,2] [] [] t58492 = true := by
  decide +kernel
def t58491 : CertTree := (.branch false t95791 [(2,t95792),(3,t95793),(9,t95794)])
theorem t58491_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,9,8,7,0,2] [] [] t58491 = true := by
  dsimp only [t58491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95791_ok,t95792_ok,t95793_ok,t95794_ok]
  decide +kernel
def t58490 : CertTree := (.conflictDup 3 5 7 9)
theorem t58490_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,0,8,7,0,2] [] [] t58490 = true := by
  decide +kernel
def t58489 : CertTree := (.branch false t95787 [(3,t95788),(6,t95789),(9,t95790)])
theorem t58489_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,0,8,7,0,2] [] [] t58489 = true := by
  dsimp only [t58489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95787_ok,t95788_ok,t95789_ok,t95790_ok]
  decide +kernel
def t58488 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58488_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,8,7,0,2] [9] [] t58488 = true := by
  decide +kernel
def t58487 : CertTree := (.conflictDup 4 6 9 11)
theorem t58487_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,0,7,9,2] [] [] t58487 = true := by
  decide +kernel
def t58486 : CertTree := (.branch false t95783 [(2,t95784),(3,t95785),(9,t95786)])
theorem t58486_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,9,7,0,2] [] [] t58486 = true := by
  dsimp only [t58486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95783_ok,t95784_ok,t95785_ok,t95786_ok]
  decide +kernel
def t58485 : CertTree := (.branch false t95779 [(2,t95780),(7,t95781),(9,t95782)])
theorem t58485_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,8,0,7,0,2] [] [] t58485 = true := by
  dsimp only [t58485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95779_ok,t95780_ok,t95781_ok,t95782_ok]
  decide +kernel
def t58484 : CertTree := (.conflictDup 0 3 5 7)
theorem t58484_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,8,0,7,0,2] [] [] t58484 = true := by
  decide +kernel
def t58483 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58483_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,0,7,0,2] [9] [] t58483 = true := by
  decide +kernel
def t58482 : CertTree := (.conflictDup 4 6 9 11)
theorem t58482_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,0,7,9,2] [] [] t58482 = true := by
  decide +kernel
def t58481 : CertTree := (.branch false t95775 [(2,t95776),(6,t95777),(9,t95778)])
theorem t58481_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,9,7,0,2] [] [] t58481 = true := by
  dsimp only [t58481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95775_ok,t95776_ok,t95777_ok,t95778_ok]
  decide +kernel
def t58480 : CertTree := (.conflictDup 3 5 5 7)
theorem t58480_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,9,0,7,0,2] [] [] t58480 = true := by
  decide +kernel
def t58479 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t58479_ok : checkTreeNode 12 85 10 [1,3,9,8,6,5,0,0,7,0,2] [] [] t58479 = true := by
  decide +kernel
def t58478 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58478_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,0,7,0,2] [9] [] t58478 = true := by
  decide +kernel
def t58477 : CertTree := (.advance 9 11 t95774)
theorem t58477_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,9,8,2] [] [] t58477 = true := by
  dsimp only [t58477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95774_ok]
  decide +kernel
def t58476 : CertTree := (.advance 9 11 t95773)
theorem t58476_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,9,7,0,8,2] [] [] t58476 = true := by
  dsimp only [t58476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95773_ok]
  decide +kernel
def t58475 : CertTree := (.advance 9 11 t95772)
theorem t58475_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,0,7,0,8,2] [] [] t58475 = true := by
  dsimp only [t58475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95772_ok]
  decide +kernel
def t58474 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t58474_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,0,7,0,8,2] [] [] t58474 = true := by
  decide +kernel
def t58473 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58473_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,0,8,2] [9] [] t58473 = true := by
  decide +kernel
def t58472 : CertTree := (.conflictDup 4 6 9 11)
theorem t58472_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,8,9,2] [] [] t58472 = true := by
  decide +kernel
def t58471 : CertTree := (.branch false t95768 [(2,t95769),(3,t95770),(9,t95771)])
theorem t58471_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,9,7,8,0,2] [] [] t58471 = true := by
  dsimp only [t58471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95768_ok,t95769_ok,t95770_ok,t95771_ok]
  decide +kernel
def t58470 : CertTree := (.conflictDup 3 5 7 9)
theorem t58470_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,0,7,8,0,2] [] [] t58470 = true := by
  decide +kernel
def t58469 : CertTree := (.branch false t95764 [(3,t95765),(6,t95766),(9,t95767)])
theorem t58469_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,0,7,8,0,2] [] [] t58469 = true := by
  dsimp only [t58469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95764_ok,t95765_ok,t95766_ok,t95767_ok]
  decide +kernel
def t58468 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58468_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,0,7,8,0,2] [9] [] t58468 = true := by
  decide +kernel
def t58467 : CertTree := (.conflictDup 4 6 9 11)
theorem t58467_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,7,0,9,2] [] [] t58467 = true := by
  decide +kernel
def t58466 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58466_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,7,9,0,2] [] [] t58466 = true := by
  decide +kernel
def t58465 : CertTree := (.conflictDup 3 5 6 8)
theorem t58465_ok : checkTreeNode 12 85 10 [1,3,0,9,6,5,8,7,0,0,2] [] [] t58465 = true := by
  decide +kernel
def t58464 : CertTree := (.conflictDup 0 3 5 7)
theorem t58464_ok : checkTreeNode 12 85 10 [1,3,9,0,6,5,8,7,0,0,2] [] [] t58464 = true := by
  decide +kernel
def t58463 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58463_ok : checkTreeNode 12 85 10 [1,3,0,0,6,5,8,7,0,0,2] [9] [] t58463 = true := by
  decide +kernel
def t58462 : CertTree := (.conflictDup 4 6 9 11)
theorem t58462_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,7,0,9,2] [] [] t58462 = true := by
  decide +kernel
def t58461 : CertTree := (.branch false t95760 [(2,t95761),(6,t95762),(9,t95763)])
theorem t58461_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,7,9,0,2] [] [] t58461 = true := by
  dsimp only [t58461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95760_ok,t95761_ok,t95762_ok,t95763_ok]
  decide +kernel
def t58460 : CertTree := (.conflictDup 3 5 5 7)
theorem t58460_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,9,7,0,0,2] [] [] t58460 = true := by
  decide +kernel
def t58459 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t58459_ok : checkTreeNode 12 85 10 [1,3,9,8,6,5,0,7,0,0,2] [] [] t58459 = true := by
  decide +kernel
def t58458 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58458_ok : checkTreeNode 12 85 10 [1,3,0,8,6,5,0,7,0,0,2] [9] [] t58458 = true := by
  decide +kernel
def t31106 : CertTree := (.branch false t58596 [(2,t58597),(4,t58598),(6,t58599),(8,t58600)])
theorem t31106_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,6,0,8,2] [] [] t31106 = true := by
  dsimp only [t31106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58596_ok,t58597_ok,t58598_ok,t58599_ok,t58600_ok]
  decide +kernel
def t31105 : CertTree := (.branch false t58591 [(2,t58592),(4,t58593),(6,t58594),(9,t58595)])
theorem t31105_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,6,8,0,2] [] [] t31105 = true := by
  dsimp only [t31105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58591_ok,t58592_ok,t58593_ok,t58594_ok,t58595_ok]
  decide +kernel
def t31104 : CertTree := (.branch false t58586 [(2,t58587),(4,t58588),(8,t58589),(9,t58590)])
theorem t31104_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,8,6,0,0,2] [] [] t31104 = true := by
  dsimp only [t31104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58586_ok,t58587_ok,t58588_ok,t58589_ok,t58590_ok]
  decide +kernel
def t31103 : CertTree := (.branch false t58581 [(2,t58582),(6,t58583),(8,t58584),(9,t58585)])
theorem t31103_ok : checkTreeNode 12 85 9 [1,3,0,7,8,5,0,6,0,0,2] [] [] t31103 = true := by
  dsimp only [t31103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58581_ok,t58582_ok,t58583_ok,t58584_ok,t58585_ok]
  decide +kernel
def t31102 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31102_ok : checkTreeNode 12 85 9 [1,3,8,7,0,5,0,6,0,0,2] [] [] t31102 = true := by
  decide +kernel
def t31101 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t31101_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,6,0,0,2] [8] [] t31101 = true := by
  decide +kernel
def t31100 : CertTree := (.conflictDup 1 3 9 11)
theorem t31100_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,6,0,8,2] [] [] t31100 = true := by
  decide +kernel
def t31099 : CertTree := (.branch false t58576 [(3,t58577),(4,t58578),(6,t58579),(9,t58580)])
theorem t31099_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,6,8,0,2] [] [] t31099 = true := by
  dsimp only [t31099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58576_ok,t58577_ok,t58578_ok,t58579_ok,t58580_ok]
  decide +kernel
def t31098 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t31098_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,8,6,0,0,2] [] [] t31098 = true := by
  decide +kernel
def t31097 : CertTree := (.branch false t58571 [(3,t58572),(6,t58573),(8,t58574),(9,t58575)])
theorem t31097_ok : checkTreeNode 12 85 9 [1,3,7,0,8,5,0,6,0,0,2] [] [] t31097 = true := by
  dsimp only [t31097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58571_ok,t58572_ok,t58573_ok,t58574_ok,t58575_ok]
  decide +kernel
def t31096 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31096_ok : checkTreeNode 12 85 9 [1,3,7,8,0,5,0,6,0,0,2] [] [] t31096 = true := by
  decide +kernel
def t31095 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t31095_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,6,0,0,2] [8] [] t31095 = true := by
  decide +kernel
def t31064 : CertTree := (.advance 9 11 t58501)
theorem t31064_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,8,7,2] [] [] t31064 = true := by
  dsimp only [t31064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58501_ok]
  decide +kernel
def t31063 : CertTree := (.advance 9 11 t58500)
theorem t31063_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,8,0,7,2] [] [] t31063 = true := by
  dsimp only [t31063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58500_ok]
  decide +kernel
def t31062 : CertTree := (.advance 9 11 t58499)
theorem t31062_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,8,0,0,7,2] [] [] t31062 = true := by
  dsimp only [t31062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58499_ok]
  decide +kernel
def t31061 : CertTree := (.advance 9 11 t58498)
theorem t31061_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,0,0,0,7,2] [] [] t31061 = true := by
  dsimp only [t31061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58498_ok]
  decide +kernel
def t31060 : CertTree := (.conflictDup 1 3 4 6)
theorem t31060_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,0,0,0,7,2] [] [] t31060 = true := by
  decide +kernel
def t31059 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t31059_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,0,7,2] [8] [] t31059 = true := by
  decide +kernel
def t31058 : CertTree := (.branch false t58493 [(2,t58494),(3,t58495),(6,t58496),(7,t58497)])
theorem t31058_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,7,8,2] [] [] t31058 = true := by
  dsimp only [t31058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58493_ok,t58494_ok,t58495_ok,t58496_ok,t58497_ok]
  decide +kernel
def t31057 : CertTree := (.branch false t58488 [(2,t58489),(3,t58490),(6,t58491),(9,t58492)])
theorem t31057_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,8,7,0,2] [] [] t31057 = true := by
  dsimp only [t31057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58488_ok,t58489_ok,t58490_ok,t58491_ok,t58492_ok]
  decide +kernel
def t31056 : CertTree := (.branch false t58483 [(2,t58484),(3,t58485),(7,t58486),(9,t58487)])
theorem t31056_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,8,0,7,0,2] [] [] t31056 = true := by
  dsimp only [t31056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58483_ok,t58484_ok,t58485_ok,t58486_ok,t58487_ok]
  decide +kernel
def t31055 : CertTree := (.branch false t58478 [(2,t58479),(6,t58480),(7,t58481),(9,t58482)])
theorem t31055_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,0,0,7,0,2] [] [] t31055 = true := by
  dsimp only [t31055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58478_ok,t58479_ok,t58480_ok,t58481_ok,t58482_ok]
  decide +kernel
def t31054 : CertTree := (.conflictDup 1 3 4 6)
theorem t31054_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,0,0,7,0,2] [] [] t31054 = true := by
  decide +kernel
def t31053 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t31053_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,0,7,0,2] [8] [] t31053 = true := by
  decide +kernel
def t31052 : CertTree := (.branch false t58473 [(2,t58474),(3,t58475),(6,t58476),(8,t58477)])
theorem t31052_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,0,8,2] [] [] t31052 = true := by
  dsimp only [t31052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58473_ok,t58474_ok,t58475_ok,t58476_ok,t58477_ok]
  decide +kernel
def t31051 : CertTree := (.branch false t58468 [(2,t58469),(3,t58470),(6,t58471),(9,t58472)])
theorem t31051_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,8,0,2] [] [] t31051 = true := by
  dsimp only [t31051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58468_ok,t58469_ok,t58470_ok,t58471_ok,t58472_ok]
  decide +kernel
def t31050 : CertTree := (.branch false t58463 [(2,t58464),(3,t58465),(8,t58466),(9,t58467)])
theorem t31050_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,8,7,0,0,2] [] [] t31050 = true := by
  dsimp only [t31050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58463_ok,t58464_ok,t58465_ok,t58466_ok,t58467_ok]
  decide +kernel
def t31049 : CertTree := (.branch false t58458 [(2,t58459),(6,t58460),(8,t58461),(9,t58462)])
theorem t31049_ok : checkTreeNode 12 85 9 [1,3,0,8,6,5,0,7,0,0,2] [] [] t31049 = true := by
  dsimp only [t31049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58458_ok,t58459_ok,t58460_ok,t58461_ok,t58462_ok]
  decide +kernel
def t31048 : CertTree := (.conflictDup 1 3 4 6)
theorem t31048_ok : checkTreeNode 12 85 9 [1,3,8,0,6,5,0,7,0,0,2] [] [] t31048 = true := by
  decide +kernel
def t31047 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t31047_ok : checkTreeNode 12 85 9 [1,3,0,0,6,5,0,7,0,0,2] [8] [] t31047 = true := by
  decide +kernel
def t15556 : CertTree := (.branch false t31101 [(2,t31102),(4,t31103),(6,t31104),(8,t31105),(9,t31106)])
theorem t15556_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,6,0,0,2] [] [] t15556 = true := by
  dsimp only [t15556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31101_ok,t31102_ok,t31103_ok,t31104_ok,t31105_ok,t31106_ok]
  decide +kernel
def t15555 : CertTree := (.branch false t31095 [(3,t31096),(4,t31097),(6,t31098),(8,t31099),(9,t31100)])
theorem t15555_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,6,0,0,2] [] [] t15555 = true := by
  dsimp only [t15555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31095_ok,t31096_ok,t31097_ok,t31098_ok,t31099_ok,t31100_ok]
  decide +kernel
def t15554 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t15554_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,6,0,0,2] [7] [] t15554 = true := by
  decide +kernel
def t15546 : CertTree := (.branch false t31059 [(2,t31060),(3,t31061),(6,t31062),(7,t31063),(8,t31064)])
theorem t15546_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,0,7,2] [] [] t15546 = true := by
  dsimp only [t15546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31059_ok,t31060_ok,t31061_ok,t31062_ok,t31063_ok,t31064_ok]
  decide +kernel
def t15545 : CertTree := (.branch false t31053 [(2,t31054),(3,t31055),(6,t31056),(7,t31057),(9,t31058)])
theorem t15545_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,0,7,0,2] [] [] t15545 = true := by
  dsimp only [t15545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31053_ok,t31054_ok,t31055_ok,t31056_ok,t31057_ok,t31058_ok]
  decide +kernel
def t15544 : CertTree := (.branch false t31047 [(2,t31048),(3,t31049),(6,t31050),(8,t31051),(9,t31052)])
theorem t15544_ok : checkTreeNode 12 85 8 [1,3,0,0,6,5,0,7,0,0,2] [] [] t15544 = true := by
  dsimp only [t15544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31047_ok,t31048_ok,t31049_ok,t31050_ok,t31051_ok,t31052_ok]
  decide +kernel
end Pure12L85
