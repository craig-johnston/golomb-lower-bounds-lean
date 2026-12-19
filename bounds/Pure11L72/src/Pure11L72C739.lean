import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230607 : CertTree := (.conflictDup 2 4 6 9)
theorem t230607_ok : checkTreeNode 11 72 21 [1,3,20,6,8,5,10,7,9,2] [12] [] t230607 = true := by
  decide +kernel
def t230606 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230606_ok : checkTreeNode 11 72 21 [1,3,0,6,8,5,10,7,9,2] [20,12] [] t230606 = true := by
  decide +kernel
def t230581 : CertTree := (.branch false t230606 [(2,t230607)])
theorem t230581_ok : checkTreeNode 11 72 20 [1,3,0,6,8,5,10,7,9,2] [12] [] t230581 = true := by
  dsimp only [t230581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230606_ok,t230607_ok]
  decide +kernel
def t230423 : CertTree := (.advance 3 6 t230581)
theorem t230423_ok : checkTreeNode 11 72 19 [1,3,0,6,8,5,10,7,9,2] [12] [] t230423 = true := by
  dsimp only [t230423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230581_ok]
  decide +kernel
def t230007 : CertTree := (.advance 7 10 t230423)
theorem t230007_ok : checkTreeNode 11 72 18 [1,3,0,6,8,5,10,7,9,2] [12] [] t230007 = true := by
  dsimp only [t230007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230423_ok]
  decide +kernel
def t229020 : CertTree := (.conflictDup 0 3 7 10)
theorem t229020_ok : checkTreeNode 11 72 17 [1,3,16,6,8,5,10,11,7,2] [12] [] t229020 = true := by
  decide +kernel
def t229019 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229019_ok : checkTreeNode 11 72 17 [1,3,0,6,8,5,10,11,7,2] [16,12] [] t229019 = true := by
  decide +kernel
def t229018 : CertTree := (.conflictDup 3 5 7 10)
theorem t229018_ok : checkTreeNode 11 72 17 [1,3,8,6,16,5,10,13,7,2] [] [] t229018 = true := by
  decide +kernel
def t229017 : CertTree := (.dual 1 [] [])
theorem t229017_ok : checkTreeNode 11 72 17 [1,3,8,6,0,5,10,13,7,2] [16] [] t229017 = true := by
  decide +kernel
def t229016 : CertTree := (.advance 6 8 t230007)
theorem t229016_ok : checkTreeNode 11 72 17 [1,3,0,6,8,5,10,7,9,2] [12] [] t229016 = true := by
  dsimp only [t229016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230007_ok]
  decide +kernel
def t226804 : CertTree := (.branch false t229019 [(2,t229020)])
theorem t226804_ok : checkTreeNode 11 72 16 [1,3,0,6,8,5,10,11,7,2] [12] [] t226804 = true := by
  dsimp only [t226804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229019_ok,t229020_ok]
  decide +kernel
def t226803 : CertTree := (.conflictDup 1 3 7 9)
theorem t226803_ok : checkTreeNode 11 72 16 [1,3,15,6,8,5,12,11,7,2] [10] [] t226803 = true := by
  decide +kernel
def t226802 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226802_ok : checkTreeNode 11 72 16 [1,3,0,6,8,5,12,11,7,2] [15,10] [] t226802 = true := by
  decide +kernel
def t226801 : CertTree := (.branch false t229017 [(4,t229018)])
theorem t226801_ok : checkTreeNode 11 72 16 [1,3,8,6,0,5,10,13,7,2] [] [] t226801 = true := by
  dsimp only [t226801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229017_ok,t229018_ok]
  decide +kernel
def t226800 : CertTree := (.advance 7 9 t229016)
theorem t226800_ok : checkTreeNode 11 72 16 [1,3,0,6,8,5,10,7,9,2] [12] [] t226800 = true := by
  dsimp only [t226800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229016_ok]
  decide +kernel
def t226799 : CertTree := (.conflictDup 0 3 7 10)
theorem t226799_ok : checkTreeNode 11 72 16 [1,3,15,6,7,5,11,9,8,2] [14] [] t226799 = true := by
  decide +kernel
def t226798 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226798_ok : checkTreeNode 11 72 16 [1,3,0,6,7,5,11,9,8,2] [15,14] [] t226798 = true := by
  decide +kernel
def t222503 : CertTree := (.conflictDup 2 4 7 10)
theorem t222503_ok : checkTreeNode 11 72 15 [1,3,14,6,10,5,8,11,7,2] [12] [] t222503 = true := by
  decide +kernel
def t222502 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222502_ok : checkTreeNode 11 72 15 [1,3,0,6,10,5,8,11,7,2] [14,12] [] t222502 = true := by
  decide +kernel
def t222501 : CertTree := (.conflictDup 2 4 6 8)
theorem t222501_ok : checkTreeNode 11 72 15 [1,3,14,6,11,5,8,12,7,2] [10] [] t222501 = true := by
  decide +kernel
def t222500 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222500_ok : checkTreeNode 11 72 15 [1,3,0,6,11,5,8,12,7,2] [14,10] [] t222500 = true := by
  decide +kernel
def t222499 : CertTree := (.advance 5 7 t226804)
theorem t222499_ok : checkTreeNode 11 72 15 [1,3,0,6,8,5,10,11,7,2] [12] [] t222499 = true := by
  dsimp only [t222499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226804_ok]
  decide +kernel
def t222498 : CertTree := (.branch false t226802 [(2,t226803)])
theorem t222498_ok : checkTreeNode 11 72 15 [1,3,0,6,8,5,12,11,7,2] [10] [] t222498 = true := by
  dsimp only [t222498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226802_ok,t226803_ok]
  decide +kernel
def t222497 : CertTree := (.advance 5 7 t226801)
theorem t222497_ok : checkTreeNode 11 72 15 [1,3,8,6,0,5,10,13,7,2] [] [] t222497 = true := by
  dsimp only [t222497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226801_ok]
  decide +kernel
def t222496 : CertTree := (.advance 5 7 t226800)
theorem t222496_ok : checkTreeNode 11 72 15 [1,3,0,6,8,5,10,7,9,2] [12] [] t222496 = true := by
  dsimp only [t222496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226800_ok]
  decide +kernel
def t222495 : CertTree := (.conflictDup 1 3 7 9)
theorem t222495_ok : checkTreeNode 11 72 15 [1,3,14,6,7,5,11,9,8,2] [] [] t222495 = true := by
  decide +kernel
def t222494 : CertTree := (.branch false t226798 [(2,t226799)])
theorem t222494_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,11,9,8,2] [14] [] t222494 = true := by
  dsimp only [t222494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226798_ok,t226799_ok]
  decide +kernel
def t222493 : CertTree := (.conflictDup 5 7 7 10)
theorem t222493_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,14,9,8,2] [11] [] t222493 = true := by
  decide +kernel
def t222492 : CertTree := (.conflictDup 1 3 7 9)
theorem t222492_ok : checkTreeNode 11 72 15 [1,3,14,6,7,5,0,9,8,2] [11] [] t222492 = true := by
  decide +kernel
def t222491 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222491_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,0,9,8,2] [14,11] [] t222491 = true := by
  decide +kernel
def t222490 : CertTree := (.conflictDup 5 7 7 10)
theorem t222490_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,14,8,9,2] [10] [] t222490 = true := by
  decide +kernel
def t222489 : CertTree := (.conflictDup 1 3 7 9)
theorem t222489_ok : checkTreeNode 11 72 15 [1,3,14,6,7,5,0,8,9,2] [10] [] t222489 = true := by
  decide +kernel
def t222488 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222488_ok : checkTreeNode 11 72 15 [1,3,0,6,7,5,0,8,9,2] [14,10] [] t222488 = true := by
  decide +kernel
def t212474 : CertTree := (.branch false t222502 [(2,t222503)])
theorem t212474_ok : checkTreeNode 11 72 14 [1,3,0,6,10,5,8,11,7,2] [12] [] t212474 = true := by
  dsimp only [t212474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222502_ok,t222503_ok]
  decide +kernel
def t212473 : CertTree := (.branch false t222500 [(2,t222501)])
theorem t212473_ok : checkTreeNode 11 72 14 [1,3,0,6,11,5,8,12,7,2] [10] [] t212473 = true := by
  dsimp only [t212473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222500_ok,t222501_ok]
  decide +kernel
def t212472 : CertTree := (.advance 3 5 t222499)
theorem t212472_ok : checkTreeNode 11 72 14 [1,3,0,6,8,5,10,11,7,2] [12] [] t212472 = true := by
  dsimp only [t212472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222499_ok]
  decide +kernel
def t212471 : CertTree := (.advance 3 5 t222498)
theorem t212471_ok : checkTreeNode 11 72 14 [1,3,0,6,8,5,12,11,7,2] [10] [] t212471 = true := by
  dsimp only [t212471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222498_ok]
  decide +kernel
def t212470 : CertTree := (.advance 2 4 t222497)
theorem t212470_ok : checkTreeNode 11 72 14 [1,3,8,6,0,5,10,13,7,2] [] [] t212470 = true := by
  dsimp only [t212470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222497_ok]
  decide +kernel
def t212469 : CertTree := (.conflictDup 0 4 4 6)
theorem t212469_ok : checkTreeNode 11 72 14 [1,3,8,6,13,5,10,0,7,2] [] [] t212469 = true := by
  decide +kernel
def t212468 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t212468_ok : checkTreeNode 11 72 14 [1,3,8,6,0,5,10,0,7,2] [13] [] t212468 = true := by
  decide +kernel
def t212467 : CertTree := (.advance 3 5 t222496)
theorem t212467_ok : checkTreeNode 11 72 14 [1,3,0,6,8,5,10,7,9,2] [12] [] t212467 = true := by
  dsimp only [t212467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222496_ok]
  decide +kernel
def t212466 : CertTree := (.conflictDup 2 4 7 10)
theorem t212466_ok : checkTreeNode 11 72 14 [1,3,13,6,9,5,11,7,10,2] [8] [] t212466 = true := by
  decide +kernel
def t212465 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212465_ok : checkTreeNode 11 72 14 [1,3,0,6,9,5,11,7,10,2] [13,8] [] t212465 = true := by
  decide +kernel
def t212464 : CertTree := (.conflictDup 4 7 7 9)
theorem t212464_ok : checkTreeNode 11 72 14 [1,3,0,6,9,5,7,13,8,2] [11] [] t212464 = true := by
  decide +kernel
def t212463 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t212463_ok : checkTreeNode 11 72 14 [1,3,13,6,9,5,7,0,8,2] [11] [] t212463 = true := by
  decide +kernel
def t212462 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212462_ok : checkTreeNode 11 72 14 [1,3,0,6,9,5,7,0,8,2] [13,11] [] t212462 = true := by
  decide +kernel
def t212461 : CertTree := (.conflictDup 4 7 7 10)
theorem t212461_ok : checkTreeNode 11 72 14 [1,3,0,6,11,5,7,13,8,2] [9] [] t212461 = true := by
  decide +kernel
def t212460 : CertTree := (.conflictDup 0 4 4 7)
theorem t212460_ok : checkTreeNode 11 72 14 [1,3,13,6,11,5,7,0,8,2] [9] [] t212460 = true := by
  decide +kernel
def t212459 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212459_ok : checkTreeNode 11 72 14 [1,3,0,6,11,5,7,0,8,2] [13,9] [] t212459 = true := by
  decide +kernel
def t212458 : CertTree := (.conflictDup 4 7 7 9)
theorem t212458_ok : checkTreeNode 11 72 14 [1,3,0,6,10,5,7,13,9,2] [8] [] t212458 = true := by
  decide +kernel
def t212457 : CertTree := (.conflictDup 1 4 4 7)
theorem t212457_ok : checkTreeNode 11 72 14 [1,3,13,6,10,5,7,0,9,2] [8] [] t212457 = true := by
  decide +kernel
def t212456 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212456_ok : checkTreeNode 11 72 14 [1,3,0,6,10,5,7,0,9,2] [13,8] [] t212456 = true := by
  decide +kernel
def t212455 : CertTree := (.branch false t222494 [(2,t222495)])
theorem t212455_ok : checkTreeNode 11 72 14 [1,3,0,6,7,5,11,9,8,2] [] [] t212455 = true := by
  dsimp only [t212455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222494_ok,t222495_ok]
  decide +kernel
def t212454 : CertTree := (.branch false t222491 [(2,t222492),(6,t222493)])
theorem t212454_ok : checkTreeNode 11 72 14 [1,3,0,6,7,5,0,9,8,2] [11] [] t212454 = true := by
  dsimp only [t212454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222491_ok,t222492_ok,t222493_ok]
  decide +kernel
def t212453 : CertTree := (.branch false t222488 [(2,t222489),(6,t222490)])
theorem t212453_ok : checkTreeNode 11 72 14 [1,3,0,6,7,5,0,8,9,2] [10] [] t212453 = true := by
  dsimp only [t212453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222488_ok,t222489_ok,t222490_ok]
  decide +kernel
def t192704 : CertTree := (.conflictDup 4 6 7 10)
theorem t192704_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,11,8,7,2] [10] [] t192704 = true := by
  decide +kernel
def t192703 : CertTree := (.conflictDup 1 3 7 9)
theorem t192703_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,11,8,7,2] [10] [] t192703 = true := by
  decide +kernel
def t192702 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192702_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,11,8,7,2] [12,10] [] t192702 = true := by
  decide +kernel
def t192701 : CertTree := (.conflictDup 4 6 7 9)
theorem t192701_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,8,10,7,2] [11] [] t192701 = true := by
  decide +kernel
def t192700 : CertTree := (.conflictDup 2 4 6 8)
theorem t192700_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,8,10,7,2] [11] [] t192700 = true := by
  decide +kernel
def t192699 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192699_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,8,10,7,2] [12,11] [] t192699 = true := by
  decide +kernel
def t192698 : CertTree := (.conflictDup 2 4 7 9)
theorem t192698_ok : checkTreeNode 11 72 13 [1,3,12,6,10,5,8,11,7,2] [] [] t192698 = true := by
  decide +kernel
def t192697 : CertTree := (.advance 5 7 t212474)
theorem t192697_ok : checkTreeNode 11 72 13 [1,3,0,6,10,5,8,11,7,2] [12] [] t192697 = true := by
  dsimp only [t192697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212474_ok]
  decide +kernel
def t192696 : CertTree := (.conflictDup 3 6 7 10)
theorem t192696_ok : checkTreeNode 11 72 13 [1,3,0,6,10,5,8,12,7,2] [11] [] t192696 = true := by
  decide +kernel
def t192695 : CertTree := (.conflictDup 1 3 4 6)
theorem t192695_ok : checkTreeNode 11 72 13 [1,3,12,6,10,5,8,0,7,2] [11] [] t192695 = true := by
  decide +kernel
def t192694 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192694_ok : checkTreeNode 11 72 13 [1,3,0,6,10,5,8,0,7,2] [12,11] [] t192694 = true := by
  decide +kernel
def t192693 : CertTree := (.conflictDup 3 5 7 9)
theorem t192693_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,8,11,7,2] [10] [] t192693 = true := by
  decide +kernel
def t192692 : CertTree := (.conflictDup 2 4 7 9)
theorem t192692_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,8,11,7,2] [10] [] t192692 = true := by
  decide +kernel
def t192691 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192691_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,8,11,7,2] [12,10] [] t192691 = true := by
  decide +kernel
def t192690 : CertTree := (.advance 5 7 t212473)
theorem t192690_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,8,12,7,2] [10] [] t192690 = true := by
  dsimp only [t192690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212473_ok]
  decide +kernel
def t192689 : CertTree := (.conflictDup 0 3 4 6)
theorem t192689_ok : checkTreeNode 11 72 13 [1,3,12,6,11,5,8,0,7,2] [10] [] t192689 = true := by
  decide +kernel
def t192688 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192688_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,8,0,7,2] [12,10] [] t192688 = true := by
  decide +kernel
def t192687 : CertTree := (.conflictDup 2 4 7 9)
theorem t192687_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,10,11,7,2] [] [] t192687 = true := by
  decide +kernel
def t192686 : CertTree := (.advance 4 6 t212472)
theorem t192686_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,10,11,7,2] [12] [] t192686 = true := by
  dsimp only [t192686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212472_ok]
  decide +kernel
def t192685 : CertTree := (.conflictDup 3 6 7 9)
theorem t192685_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,10,12,7,2] [11] [] t192685 = true := by
  decide +kernel
def t192684 : CertTree := (.conflictDup 1 3 5 7)
theorem t192684_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,10,0,7,2] [11] [] t192684 = true := by
  decide +kernel
def t192683 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192683_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,10,0,7,2] [12,11] [] t192683 = true := by
  decide +kernel
def t192682 : CertTree := (.advance 4 6 t212471)
theorem t192682_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,12,11,7,2] [10] [] t192682 = true := by
  dsimp only [t192682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212471_ok]
  decide +kernel
def t192681 : CertTree := (.conflictDup 2 4 7 9)
theorem t192681_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,0,11,7,2] [10] [] t192681 = true := by
  decide +kernel
def t192680 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192680_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,0,11,7,2] [12,10] [] t192680 = true := by
  decide +kernel
def t192679 : CertTree := (.conflictDup 3 6 7 9)
theorem t192679_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,11,12,7,2] [10] [] t192679 = true := by
  decide +kernel
def t192678 : CertTree := (.conflictDup 0 3 5 7)
theorem t192678_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,11,0,7,2] [10] [] t192678 = true := by
  decide +kernel
def t192677 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192677_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,11,0,7,2] [12,10] [] t192677 = true := by
  decide +kernel
def t192676 : CertTree := (.branch false t212468 [(4,t212469),(7,t212470)])
theorem t192676_ok : checkTreeNode 11 72 13 [1,3,8,6,0,5,10,0,7,2] [] [] t192676 = true := by
  dsimp only [t192676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212468_ok,t212469_ok,t212470_ok]
  decide +kernel
def t192675 : CertTree := (.conflictDup 4 6 7 9)
theorem t192675_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,11,10,7,2] [8] [] t192675 = true := by
  decide +kernel
def t192674 : CertTree := (.conflictDup 1 4 6 8)
theorem t192674_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,11,10,7,2] [8] [] t192674 = true := by
  decide +kernel
def t192673 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192673_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,11,10,7,2] [12,8] [] t192673 = true := by
  decide +kernel
def t192672 : CertTree := (.conflictDup 3 5 7 9)
theorem t192672_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,10,11,7,2] [8] [] t192672 = true := by
  decide +kernel
def t192671 : CertTree := (.conflictDup 2 4 7 9)
theorem t192671_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,10,11,7,2] [8] [] t192671 = true := by
  decide +kernel
def t192670 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192670_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,10,11,7,2] [12,8] [] t192670 = true := by
  decide +kernel
def t192669 : CertTree := (.conflictDup 3 6 6 8)
theorem t192669_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,10,12,7,2] [8] [] t192669 = true := by
  decide +kernel
def t192668 : CertTree := (.conflictDup 1 3 5 7)
theorem t192668_ok : checkTreeNode 11 72 13 [1,3,12,6,11,5,10,0,7,2] [8] [] t192668 = true := by
  decide +kernel
def t192667 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192667_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,10,0,7,2] [12,8] [] t192667 = true := by
  decide +kernel
def t192666 : CertTree := (.conflictDup 4 6 7 10)
theorem t192666_ok : checkTreeNode 11 72 13 [1,3,0,6,12,5,11,7,8,2] [9] [] t192666 = true := by
  decide +kernel
def t192665 : CertTree := (.conflictDup 1 3 7 9)
theorem t192665_ok : checkTreeNode 11 72 13 [1,3,12,6,0,5,11,7,8,2] [9] [] t192665 = true := by
  decide +kernel
def t192664 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192664_ok : checkTreeNode 11 72 13 [1,3,0,6,0,5,11,7,8,2] [12,9] [] t192664 = true := by
  decide +kernel
def t192663 : CertTree := (.conflictDup 2 4 7 10)
theorem t192663_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,10,7,9,2] [] [] t192663 = true := by
  decide +kernel
def t192662 : CertTree := (.advance 4 6 t212467)
theorem t192662_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,10,7,9,2] [12] [] t192662 = true := by
  dsimp only [t192662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212467_ok]
  decide +kernel
def t192661 : CertTree := (.conflictDup 3 6 6 8)
theorem t192661_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,12,7,9,2] [10] [] t192661 = true := by
  decide +kernel
def t192660 : CertTree := (.conflictDup 2 4 7 10)
theorem t192660_ok : checkTreeNode 11 72 13 [1,3,12,6,8,5,0,7,9,2] [10] [] t192660 = true := by
  decide +kernel
def t192659 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192659_ok : checkTreeNode 11 72 13 [1,3,0,6,8,5,0,7,9,2] [12,10] [] t192659 = true := by
  decide +kernel
def t192658 : CertTree := (.branch false t212465 [(2,t212466)])
theorem t192658_ok : checkTreeNode 11 72 13 [1,3,0,6,9,5,11,7,10,2] [8] [] t192658 = true := by
  dsimp only [t192658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212465_ok,t212466_ok]
  decide +kernel
def t192657 : CertTree := (.branch false t212462 [(2,t212463),(7,t212464)])
theorem t192657_ok : checkTreeNode 11 72 13 [1,3,0,6,9,5,7,0,8,2] [11] [] t192657 = true := by
  dsimp only [t192657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212462_ok,t212463_ok,t212464_ok]
  decide +kernel
def t192656 : CertTree := (.branch false t212459 [(2,t212460),(7,t212461)])
theorem t192656_ok : checkTreeNode 11 72 13 [1,3,0,6,11,5,7,0,8,2] [9] [] t192656 = true := by
  dsimp only [t192656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212459_ok,t212460_ok,t212461_ok]
  decide +kernel
def t192655 : CertTree := (.branch false t212456 [(2,t212457),(7,t212458)])
theorem t192655_ok : checkTreeNode 11 72 13 [1,3,0,6,10,5,7,0,9,2] [8] [] t192655 = true := by
  dsimp only [t192655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212456_ok,t212457_ok,t212458_ok]
  decide +kernel
def t192654 : CertTree := (.advance 3 5 t212455)
theorem t192654_ok : checkTreeNode 11 72 13 [1,3,0,6,7,5,11,9,8,2] [] [] t192654 = true := by
  dsimp only [t192654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212455_ok]
  decide +kernel
def t192653 : CertTree := (.advance 3 5 t212454)
theorem t192653_ok : checkTreeNode 11 72 13 [1,3,0,6,7,5,0,9,8,2] [11] [] t192653 = true := by
  dsimp only [t192653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212454_ok]
  decide +kernel
def t192652 : CertTree := (.advance 3 5 t212453)
theorem t192652_ok : checkTreeNode 11 72 13 [1,3,0,6,7,5,0,8,9,2] [10] [] t192652 = true := by
  dsimp only [t192652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212453_ok]
  decide +kernel
def t163556 : CertTree := (.conflictDup 1 4 6 8)
theorem t163556_ok : checkTreeNode 11 72 12 [1,3,10,6,0,5,11,8,7,2] [] [] t163556 = true := by
  decide +kernel
def t163555 : CertTree := (.conflictDup 3 5 7 10)
theorem t163555_ok : checkTreeNode 11 72 12 [1,3,10,6,11,5,0,8,7,2] [] [] t163555 = true := by
  decide +kernel
def t163554 : CertTree := (.dual 2 [(1,p 0xf1ce6162948)] [])
theorem t163554_ok : checkTreeNode 11 72 12 [1,3,10,6,0,5,0,8,7,2] [11] [] t163554 = true := by
  decide +kernel
def t163553 : CertTree := (.branch false t192702 [(2,t192703),(4,t192704)])
theorem t163553_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,11,8,7,2] [10] [] t163553 = true := by
  dsimp only [t163553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192702_ok,t192703_ok,t192704_ok]
  decide +kernel
def t163552 : CertTree := (.conflictDup 3 5 7 10)
theorem t163552_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,0,8,7,2] [10] [] t163552 = true := by
  decide +kernel
def t163551 : CertTree := (.conflictDup 2 4 7 10)
theorem t163551_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,0,8,7,2] [10] [] t163551 = true := by
  decide +kernel
def t163550 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163550_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,0,8,7,2] [11,10] [] t163550 = true := by
  decide +kernel
def t163549 : CertTree := (.conflictDup 3 5 7 9)
theorem t163549_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,8,10,7,2] [] [] t163549 = true := by
  decide +kernel
def t163548 : CertTree := (.conflictDup 2 4 7 9)
theorem t163548_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,8,10,7,2] [] [] t163548 = true := by
  decide +kernel
def t163547 : CertTree := (.branch false t192699 [(2,t192700),(4,t192701)])
theorem t163547_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,8,10,7,2] [11] [] t163547 = true := by
  dsimp only [t163547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192699_ok,t192700_ok,t192701_ok]
  decide +kernel
def t163546 : CertTree := (.branch false t192697 [(2,t192698)])
theorem t163546_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,8,11,7,2] [] [] t163546 = true := by
  dsimp only [t163546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192697_ok,t192698_ok]
  decide +kernel
def t163545 : CertTree := (.conflictDup 0 3 4 6)
theorem t163545_ok : checkTreeNode 11 72 12 [1,3,11,6,10,5,8,0,7,2] [] [] t163545 = true := by
  decide +kernel
def t163544 : CertTree := (.branch false t192694 [(2,t192695),(7,t192696)])
theorem t163544_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,8,0,7,2] [11] [] t163544 = true := by
  dsimp only [t163544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192694_ok,t192695_ok,t192696_ok]
  decide +kernel
def t163543 : CertTree := (.branch false t192691 [(2,t192692),(4,t192693)])
theorem t163543_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,8,11,7,2] [10] [] t163543 = true := by
  dsimp only [t163543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192691_ok,t192692_ok,t192693_ok]
  decide +kernel
def t163542 : CertTree := (.branch false t192688 [(2,t192689),(7,t192690)])
theorem t163542_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,8,0,7,2] [10] [] t163542 = true := by
  dsimp only [t163542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192688_ok,t192689_ok,t192690_ok]
  decide +kernel
def t163541 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163541_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,8,0,7,2] [10] [] t163541 = true := by
  decide +kernel
def t163540 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163540_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,8,0,7,2] [11,10] [] t163540 = true := by
  decide +kernel
def t163539 : CertTree := (.branch false t192686 [(2,t192687)])
theorem t163539_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,11,7,2] [] [] t163539 = true := by
  dsimp only [t163539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192686_ok,t192687_ok]
  decide +kernel
def t163538 : CertTree := (.conflictDup 0 3 5 7)
theorem t163538_ok : checkTreeNode 11 72 12 [1,3,11,6,8,5,10,0,7,2] [] [] t163538 = true := by
  decide +kernel
def t163537 : CertTree := (.branch false t192683 [(2,t192684),(7,t192685)])
theorem t163537_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,0,7,2] [11] [] t163537 = true := by
  dsimp only [t163537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192683_ok,t192684_ok,t192685_ok]
  decide +kernel
def t163536 : CertTree := (.branch false t192680 [(2,t192681),(6,t192682)])
theorem t163536_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,0,11,7,2] [10] [] t163536 = true := by
  dsimp only [t163536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192680_ok,t192681_ok,t192682_ok]
  decide +kernel
def t163535 : CertTree := (.branch false t192677 [(2,t192678),(7,t192679)])
theorem t163535_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,11,0,7,2] [10] [] t163535 = true := by
  dsimp only [t163535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192677_ok,t192678_ok,t192679_ok]
  decide +kernel
def t163534 : CertTree := (.conflictDup 1 3 3 5)
theorem t163534_ok : checkTreeNode 11 72 12 [1,3,11,6,8,5,0,0,7,2] [10] [] t163534 = true := by
  decide +kernel
def t163533 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163533_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,0,0,7,2] [11,10] [] t163533 = true := by
  decide +kernel
def t163532 : CertTree := (.advance 0 3 t192676)
theorem t163532_ok : checkTreeNode 11 72 12 [1,3,8,6,0,5,10,0,7,2] [] [] t163532 = true := by
  dsimp only [t163532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192676_ok]
  decide +kernel
def t163531 : CertTree := (.branch false t192673 [(2,t192674),(4,t192675)])
theorem t163531_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,11,10,7,2] [8] [] t163531 = true := by
  dsimp only [t163531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192673_ok,t192674_ok,t192675_ok]
  decide +kernel
def t163530 : CertTree := (.conflictDup 3 5 7 9)
theorem t163530_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,0,10,7,2] [8] [] t163530 = true := by
  decide +kernel
def t163529 : CertTree := (.conflictDup 2 4 7 9)
theorem t163529_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,0,10,7,2] [8] [] t163529 = true := by
  decide +kernel
def t163528 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163528_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,0,10,7,2] [11,8] [] t163528 = true := by
  decide +kernel
def t163527 : CertTree := (.branch false t192670 [(2,t192671),(4,t192672)])
theorem t163527_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,10,11,7,2] [8] [] t163527 = true := by
  dsimp only [t163527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192670_ok,t192671_ok,t192672_ok]
  decide +kernel
def t163526 : CertTree := (.branch false t192667 [(2,t192668),(7,t192669)])
theorem t163526_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,10,0,7,2] [8] [] t163526 = true := by
  dsimp only [t163526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192667_ok,t192668_ok,t192669_ok]
  decide +kernel
def t163525 : CertTree := (.conflictDup 0 3 5 7)
theorem t163525_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,10,0,7,2] [8] [] t163525 = true := by
  decide +kernel
def t163524 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163524_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,10,0,7,2] [11,8] [] t163524 = true := by
  decide +kernel
def t163523 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t163523_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,0,11,7,2] [8] [] t163523 = true := by
  decide +kernel
def t163522 : CertTree := (.conflictDup 3 5 5 7)
theorem t163522_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,11,0,7,2] [8] [] t163522 = true := by
  decide +kernel
def t163521 : CertTree := (.conflictDup 0 3 4 6)
theorem t163521_ok : checkTreeNode 11 72 12 [1,3,11,6,10,5,0,0,7,2] [8] [] t163521 = true := by
  decide +kernel
def t163520 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163520_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,0,0,7,2] [11,8] [] t163520 = true := by
  decide +kernel
def t163519 : CertTree := (.conflictDup 3 5 7 10)
theorem t163519_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,9,7,8,2] [] [] t163519 = true := by
  decide +kernel
def t163518 : CertTree := (.conflictDup 2 4 7 10)
theorem t163518_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,9,7,8,2] [] [] t163518 = true := by
  decide +kernel
def t163517 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t163517_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,9,7,8,2] [11] [] t163517 = true := by
  decide +kernel
def t163516 : CertTree := (.branch false t192664 [(2,t192665),(4,t192666)])
theorem t163516_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,11,7,8,2] [9] [] t163516 = true := by
  dsimp only [t163516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192664_ok,t192665_ok,t192666_ok]
  decide +kernel
def t163515 : CertTree := (.conflictDup 3 5 7 10)
theorem t163515_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,0,7,8,2] [9] [] t163515 = true := by
  decide +kernel
def t163514 : CertTree := (.conflictDup 2 4 7 10)
theorem t163514_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,0,7,8,2] [9] [] t163514 = true := by
  decide +kernel
def t163513 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163513_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,0,7,8,2] [11,9] [] t163513 = true := by
  decide +kernel
def t163512 : CertTree := (.branch false t192662 [(2,t192663)])
theorem t163512_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,7,9,2] [] [] t163512 = true := by
  dsimp only [t163512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192662_ok,t192663_ok]
  decide +kernel
def t163511 : CertTree := (.branch false t192659 [(2,t192660),(6,t192661)])
theorem t163511_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,0,7,9,2] [10] [] t163511 = true := by
  dsimp only [t163511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192659_ok,t192660_ok,t192661_ok]
  decide +kernel
def t163510 : CertTree := (.conflictDup 4 6 8 10)
theorem t163510_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,7,11,2] [9] [] t163510 = true := by
  decide +kernel
def t163509 : CertTree := (.conflictDup 2 4 6 8)
theorem t163509_ok : checkTreeNode 11 72 12 [1,3,11,6,8,5,10,7,0,2] [9] [] t163509 = true := by
  decide +kernel
def t163508 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163508_ok : checkTreeNode 11 72 12 [1,3,0,6,8,5,10,7,0,2] [11,9] [] t163508 = true := by
  decide +kernel
def t163507 : CertTree := (.advance 8 10 t192658)
theorem t163507_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,11,7,10,2] [8] [] t163507 = true := by
  dsimp only [t163507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192658_ok]
  decide +kernel
def t163506 : CertTree := (.conflictDup 2 4 7 9)
theorem t163506_ok : checkTreeNode 11 72 12 [1,3,11,6,9,5,0,7,10,2] [8] [] t163506 = true := by
  decide +kernel
def t163505 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163505_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,0,7,10,2] [11,8] [] t163505 = true := by
  decide +kernel
def t163504 : CertTree := (.conflictDup 3 5 7 9)
theorem t163504_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,7,9,8,2] [] [] t163504 = true := by
  decide +kernel
def t163503 : CertTree := (.conflictDup 2 4 7 9)
theorem t163503_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,7,9,8,2] [] [] t163503 = true := by
  decide +kernel
def t163502 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t163502_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,7,9,8,2] [11] [] t163502 = true := by
  decide +kernel
def t163501 : CertTree := (.conflictDup 4 7 7 10)
theorem t163501_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,7,11,8,2] [] [] t163501 = true := by
  decide +kernel
def t163500 : CertTree := (.conflictDup 0 4 4 7)
theorem t163500_ok : checkTreeNode 11 72 12 [1,3,11,6,9,5,7,0,8,2] [] [] t163500 = true := by
  decide +kernel
def t163499 : CertTree := (.advance 5 7 t192657)
theorem t163499_ok : checkTreeNode 11 72 12 [1,3,0,6,9,5,7,0,8,2] [11] [] t163499 = true := by
  dsimp only [t163499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192657_ok]
  decide +kernel
def t163498 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t163498_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,7,11,8,2] [9] [] t163498 = true := by
  decide +kernel
def t163497 : CertTree := (.advance 5 7 t192656)
theorem t163497_ok : checkTreeNode 11 72 12 [1,3,0,6,11,5,7,0,8,2] [9] [] t163497 = true := by
  dsimp only [t163497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192656_ok]
  decide +kernel
def t163496 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163496_ok : checkTreeNode 11 72 12 [1,3,11,6,0,5,7,0,8,2] [9] [] t163496 = true := by
  decide +kernel
def t163495 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163495_ok : checkTreeNode 11 72 12 [1,3,0,6,0,5,7,0,8,2] [11,9] [] t163495 = true := by
  decide +kernel
def t163494 : CertTree := (.advance 5 7 t192655)
theorem t163494_ok : checkTreeNode 11 72 12 [1,3,0,6,10,5,7,0,9,2] [8] [] t163494 = true := by
  dsimp only [t163494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192655_ok]
  decide +kernel
def t163493 : CertTree := (.advance 4 6 t192654)
theorem t163493_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,11,9,8,2] [] [] t163493 = true := by
  dsimp only [t163493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192654_ok]
  decide +kernel
def t163492 : CertTree := (.conflictDup 2 4 7 9)
theorem t163492_ok : checkTreeNode 11 72 12 [1,3,11,6,7,5,0,9,8,2] [] [] t163492 = true := by
  decide +kernel
def t163491 : CertTree := (.advance 4 6 t192653)
theorem t163491_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,0,9,8,2] [11] [] t163491 = true := by
  dsimp only [t163491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192653_ok]
  decide +kernel
def t163490 : CertTree := (.conflictDup 4 7 7 10)
theorem t163490_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,9,11,8,2] [] [] t163490 = true := by
  decide +kernel
def t163489 : CertTree := (.conflictDup 1 3 5 7)
theorem t163489_ok : checkTreeNode 11 72 12 [1,3,11,6,7,5,9,0,8,2] [] [] t163489 = true := by
  decide +kernel
def t163488 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t163488_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,9,0,8,2] [11] [] t163488 = true := by
  decide +kernel
def t163487 : CertTree := (.advance 4 6 t192652)
theorem t163487_ok : checkTreeNode 11 72 12 [1,3,0,6,7,5,0,8,9,2] [10] [] t163487 = true := by
  dsimp only [t163487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192652_ok]
  decide +kernel
def t127005 : CertTree := (.conflictDup 5 7 7 9)
theorem t127005_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,10,8,7,2] [] [] t127005 = true := by
  decide +kernel
def t127004 : CertTree := (.conflictDup 4 6 7 9)
theorem t127004_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,0,8,7,2] [] [] t127004 = true := by
  decide +kernel
def t127003 : CertTree := (.branch false t163554 [(4,t163555),(6,t163556)])
theorem t127003_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,0,8,7,2] [] [] t127003 = true := by
  dsimp only [t127003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163554_ok,t163555_ok,t163556_ok]
  decide +kernel
def t127002 : CertTree := (.branch false t163550 [(2,t163551),(4,t163552),(6,t163553)])
theorem t127002_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,8,7,2] [10] [] t127002 = true := by
  dsimp only [t127002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163550_ok,t163551_ok,t163552_ok,t163553_ok]
  decide +kernel
def t127001 : CertTree := (.branch false t163547 [(2,t163548),(4,t163549)])
theorem t127001_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,8,10,7,2] [] [] t127001 = true := by
  dsimp only [t127001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163547_ok,t163548_ok,t163549_ok]
  decide +kernel
def t127000 : CertTree := (.branch false t163544 [(2,t163545),(7,t163546)])
theorem t127000_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,8,0,7,2] [] [] t127000 = true := by
  dsimp only [t127000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163544_ok,t163545_ok,t163546_ok]
  decide +kernel
def t126999 : CertTree := (.conflictDup 1 3 5 7)
theorem t126999_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,8,0,7,2] [] [] t126999 = true := by
  decide +kernel
def t126998 : CertTree := (.branch false t163540 [(2,t163541),(4,t163542),(7,t163543)])
theorem t126998_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,8,0,7,2] [10] [] t126998 = true := by
  dsimp only [t126998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163540_ok,t163541_ok,t163542_ok,t163543_ok]
  decide +kernel
def t126997 : CertTree := (.conflictDup 3 6 7 10)
theorem t126997_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,10,7,2] [] [] t126997 = true := by
  decide +kernel
def t126996 : CertTree := (.branch false t163537 [(2,t163538),(7,t163539)])
theorem t126996_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,0,7,2] [] [] t126996 = true := by
  dsimp only [t126996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163537_ok,t163538_ok,t163539_ok]
  decide +kernel
def t126995 : CertTree := (.conflictDup 1 3 4 6)
theorem t126995_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,0,7,2] [] [] t126995 = true := by
  decide +kernel
def t126994 : CertTree := (.branch false t163533 [(2,t163534),(6,t163535),(7,t163536)])
theorem t126994_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,0,7,2] [10] [] t126994 = true := by
  dsimp only [t126994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163533_ok,t163534_ok,t163535_ok,t163536_ok]
  decide +kernel
def t126993 : CertTree := (.conflictDup 1 4 7 9)
theorem t126993_ok : checkTreeNode 11 72 11 [1,3,8,6,0,5,0,10,7,2] [] [] t126993 = true := by
  decide +kernel
def t126992 : CertTree := (.advance 1 3 t163532)
theorem t126992_ok : checkTreeNode 11 72 11 [1,3,8,6,0,5,10,0,7,2] [] [] t126992 = true := by
  dsimp only [t126992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163532_ok]
  decide +kernel
def t126991 : CertTree := (.dual 10001 [(1429,p 0x1544739839ca),(4285,p 0x2239ce)] [])
theorem t126991_ok : checkTreeNode 11 72 11 [1,3,8,6,10,5,0,0,7,2] [] [] t126991 = true := by
  decide +kernel
def t126990 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t126990_ok : checkTreeNode 11 72 11 [1,3,8,6,0,5,0,0,7,2] [10] [] t126990 = true := by
  decide +kernel
def t126989 : CertTree := (.branch false t163528 [(2,t163529),(4,t163530),(6,t163531)])
theorem t126989_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,10,7,2] [8] [] t126989 = true := by
  dsimp only [t126989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163528_ok,t163529_ok,t163530_ok,t163531_ok]
  decide +kernel
def t126988 : CertTree := (.branch false t163524 [(2,t163525),(4,t163526),(7,t163527)])
theorem t126988_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,10,0,7,2] [8] [] t126988 = true := by
  dsimp only [t126988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163524_ok,t163525_ok,t163526_ok,t163527_ok]
  decide +kernel
def t126987 : CertTree := (.branch false t163520 [(2,t163521),(6,t163522),(7,t163523)])
theorem t126987_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,0,0,7,2] [8] [] t126987 = true := by
  dsimp only [t126987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163520_ok,t163521_ok,t163522_ok,t163523_ok]
  decide +kernel
def t126986 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t126986_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,0,0,7,2] [8] [] t126986 = true := by
  decide +kernel
def t126985 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126985_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,0,7,2] [10,8] [] t126985 = true := by
  decide +kernel
def t126984 : CertTree := (.branch false t163517 [(2,t163518),(4,t163519)])
theorem t126984_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,9,7,8,2] [] [] t126984 = true := by
  dsimp only [t126984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163517_ok,t163518_ok,t163519_ok]
  decide +kernel
def t126983 : CertTree := (.branch false t163513 [(2,t163514),(4,t163515),(6,t163516)])
theorem t126983_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,7,8,2] [9] [] t126983 = true := by
  dsimp only [t126983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163513_ok,t163514_ok,t163515_ok,t163516_ok]
  decide +kernel
def t126982 : CertTree := (.conflictDup 3 5 7 9)
theorem t126982_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,8,7,9,2] [] [] t126982 = true := by
  decide +kernel
def t126981 : CertTree := (.conflictDup 2 4 7 9)
theorem t126981_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,8,7,9,2] [] [] t126981 = true := by
  decide +kernel
def t126980 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t126980_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,8,7,9,2] [10] [] t126980 = true := by
  decide +kernel
def t126979 : CertTree := (.advance 8 10 t163512)
theorem t126979_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,7,9,2] [] [] t126979 = true := by
  dsimp only [t126979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163512_ok]
  decide +kernel
def t126978 : CertTree := (.conflictDup 2 4 7 9)
theorem t126978_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,7,9,2] [] [] t126978 = true := by
  decide +kernel
def t126977 : CertTree := (.advance 8 10 t163511)
theorem t126977_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,7,9,2] [10] [] t126977 = true := by
  dsimp only [t126977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163511_ok]
  decide +kernel
def t126976 : CertTree := (.conflictDup 3 6 7 10)
theorem t126976_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,7,10,2] [9] [] t126976 = true := by
  decide +kernel
def t126975 : CertTree := (.branch false t163508 [(2,t163509),(8,t163510)])
theorem t126975_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,7,0,2] [9] [] t126975 = true := by
  dsimp only [t126975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163508_ok,t163509_ok,t163510_ok]
  decide +kernel
def t126974 : CertTree := (.conflictDup 1 3 4 6)
theorem t126974_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,7,0,2] [9] [] t126974 = true := by
  decide +kernel
def t126973 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126973_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,7,0,2] [10,9] [] t126973 = true := by
  decide +kernel
def t126972 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t126972_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,10,7,9,2] [8] [] t126972 = true := by
  decide +kernel
def t126971 : CertTree := (.conflictDup 3 5 7 9)
theorem t126971_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,0,7,9,2] [8] [] t126971 = true := by
  decide +kernel
def t126970 : CertTree := (.conflictDup 2 4 7 9)
theorem t126970_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,0,7,9,2] [8] [] t126970 = true := by
  decide +kernel
def t126969 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126969_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,7,9,2] [10,8] [] t126969 = true := by
  decide +kernel
def t126968 : CertTree := (.branch false t163505 [(2,t163506),(6,t163507)])
theorem t126968_ok : checkTreeNode 11 72 11 [1,3,0,6,9,5,0,7,10,2] [8] [] t126968 = true := by
  dsimp only [t126968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163505_ok,t163506_ok,t163507_ok]
  decide +kernel
def t126967 : CertTree := (.conflictDup 3 5 5 7)
theorem t126967_ok : checkTreeNode 11 72 11 [1,3,0,6,9,5,10,7,0,2] [8] [] t126967 = true := by
  decide +kernel
def t126966 : CertTree := (.conflictDup 0 3 4 6)
theorem t126966_ok : checkTreeNode 11 72 11 [1,3,10,6,9,5,0,7,0,2] [8] [] t126966 = true := by
  decide +kernel
def t126965 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126965_ok : checkTreeNode 11 72 11 [1,3,0,6,9,5,0,7,0,2] [10,8] [] t126965 = true := by
  decide +kernel
def t126964 : CertTree := (.branch false t163502 [(2,t163503),(4,t163504)])
theorem t126964_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,7,9,8,2] [] [] t126964 = true := by
  dsimp only [t126964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163502_ok,t163503_ok,t163504_ok]
  decide +kernel
def t126963 : CertTree := (.branch false t163499 [(2,t163500),(7,t163501)])
theorem t126963_ok : checkTreeNode 11 72 11 [1,3,0,6,9,5,7,0,8,2] [] [] t126963 = true := by
  dsimp only [t126963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163499_ok,t163500_ok,t163501_ok]
  decide +kernel
def t126962 : CertTree := (.branch false t163495 [(2,t163496),(4,t163497),(7,t163498)])
theorem t126962_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,7,0,8,2] [9] [] t126962 = true := by
  dsimp only [t126962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163495_ok,t163496_ok,t163497_ok,t163498_ok]
  decide +kernel
def t126961 : CertTree := (.conflictDup 4 6 6 8)
theorem t126961_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,7,8,9,2] [] [] t126961 = true := by
  decide +kernel
def t126960 : CertTree := (.conflictDup 1 4 7 10)
theorem t126960_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,7,8,9,2] [] [] t126960 = true := by
  decide +kernel
def t126959 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t126959_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,7,8,9,2] [10] [] t126959 = true := by
  decide +kernel
def t126958 : CertTree := (.conflictDup 3 6 7 9)
theorem t126958_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,10,9,2] [] [] t126958 = true := by
  decide +kernel
def t126957 : CertTree := (.conflictDup 0 4 4 7)
theorem t126957_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,7,0,9,2] [] [] t126957 = true := by
  decide +kernel
def t126956 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t126956_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,0,9,2] [10] [] t126956 = true := by
  decide +kernel
def t126955 : CertTree := (.conflictDup 5 7 8 10)
theorem t126955_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,9,10,2] [] [] t126955 = true := by
  decide +kernel
def t126954 : CertTree := (.conflictDup 2 4 6 8)
theorem t126954_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,7,9,0,2] [] [] t126954 = true := by
  decide +kernel
def t126953 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126953_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,7,9,0,2] [10] [] t126953 = true := by
  decide +kernel
def t126952 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t126952_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,7,10,9,2] [8] [] t126952 = true := by
  decide +kernel
def t126951 : CertTree := (.advance 8 10 t163494)
theorem t126951_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,7,0,9,2] [8] [] t126951 = true := by
  dsimp only [t126951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163494_ok]
  decide +kernel
def t126950 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t126950_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,7,0,9,2] [8] [] t126950 = true := by
  decide +kernel
def t126949 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t126949_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,7,0,9,2] [10,8] [] t126949 = true := by
  decide +kernel
def t126948 : CertTree := (.branch false t163491 [(2,t163492),(6,t163493)])
theorem t126948_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,9,8,2] [] [] t126948 = true := by
  dsimp only [t126948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163491_ok,t163492_ok,t163493_ok]
  decide +kernel
def t126947 : CertTree := (.branch false t163488 [(2,t163489),(7,t163490)])
theorem t126947_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,9,0,8,2] [] [] t126947 = true := by
  dsimp only [t126947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163488_ok,t163489_ok,t163490_ok]
  decide +kernel
def t126946 : CertTree := (.conflictDup 3 6 6 8)
theorem t126946_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,10,8,9,2] [] [] t126946 = true := by
  decide +kernel
def t126945 : CertTree := (.conflictDup 1 4 7 10)
theorem t126945_ok : checkTreeNode 11 72 11 [1,3,10,6,7,5,0,8,9,2] [] [] t126945 = true := by
  decide +kernel
def t126944 : CertTree := (.advance 8 10 t163487)
theorem t126944_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,8,9,2] [10] [] t126944 = true := by
  dsimp only [t126944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163487_ok]
  decide +kernel
def t126943 : CertTree := (.conflictDup 4 6 8 10)
theorem t126943_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,9,8,10,2] [] [] t126943 = true := by
  decide +kernel
def t126942 : CertTree := (.conflictDup 0 3 5 7)
theorem t126942_ok : checkTreeNode 11 72 11 [1,3,10,6,7,5,9,8,0,2] [] [] t126942 = true := by
  decide +kernel
def t126941 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126941_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,9,8,0,2] [10] [] t126941 = true := by
  decide +kernel
def t126940 : CertTree := (.conflictDup 4 6 8 10)
theorem t126940_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,8,10,2] [9] [] t126940 = true := by
  decide +kernel
def t126939 : CertTree := (.conflictDup 3 6 6 8)
theorem t126939_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,10,8,0,2] [9] [] t126939 = true := by
  decide +kernel
def t126938 : CertTree := (.conflictDup 1 3 3 5)
theorem t126938_ok : checkTreeNode 11 72 11 [1,3,10,6,7,5,0,8,0,2] [9] [] t126938 = true := by
  decide +kernel
def t126937 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126937_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,8,0,2] [10,9] [] t126937 = true := by
  decide +kernel
def t87771 : CertTree := (.branch false t127002 [(2,t127003),(4,t127004),(6,t127005)])
theorem t87771_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,8,7,2] [] [] t87771 = true := by
  dsimp only [t87771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127002_ok,t127003_ok,t127004_ok,t127005_ok]
  decide +kernel
def t87770 : CertTree := (.branch false t126998 [(2,t126999),(4,t127000),(7,t127001)])
theorem t87770_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,8,0,7,2] [] [] t87770 = true := by
  dsimp only [t87770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126998_ok,t126999_ok,t127000_ok,t127001_ok]
  decide +kernel
def t87769 : CertTree := (.branch false t126994 [(2,t126995),(6,t126996),(7,t126997)])
theorem t87769_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,0,7,2] [] [] t87769 = true := by
  dsimp only [t87769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126994_ok,t126995_ok,t126996_ok,t126997_ok]
  decide +kernel
def t87768 : CertTree := (.branch false t126990 [(4,t126991),(6,t126992),(7,t126993)])
theorem t87768_ok : checkTreeNode 11 72 10 [1,3,8,6,0,5,0,0,7,2] [] [] t87768 = true := by
  dsimp only [t87768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126990_ok,t126991_ok,t126992_ok,t126993_ok]
  decide +kernel
def t87767 : CertTree := (.branch false t126985 [(2,t126986),(4,t126987),(6,t126988),(7,t126989)])
theorem t87767_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,0,7,2] [8] [] t87767 = true := by
  dsimp only [t87767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126985_ok,t126986_ok,t126987_ok,t126988_ok,t126989_ok]
  decide +kernel
def t87766 : CertTree := (.advance 8 10 t126984)
theorem t87766_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,9,7,8,2] [] [] t87766 = true := by
  dsimp only [t87766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126984_ok]
  decide +kernel
def t87765 : CertTree := (.conflictDup 3 5 7 9)
theorem t87765_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,0,7,8,2] [] [] t87765 = true := by
  decide +kernel
def t87764 : CertTree := (.conflictDup 2 4 7 9)
theorem t87764_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,0,7,8,2] [] [] t87764 = true := by
  decide +kernel
def t87763 : CertTree := (.advance 8 10 t126983)
theorem t87763_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,7,8,2] [9] [] t87763 = true := by
  dsimp only [t87763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126983_ok]
  decide +kernel
def t87762 : CertTree := (.branch false t126980 [(2,t126981),(4,t126982)])
theorem t87762_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,8,7,9,2] [] [] t87762 = true := by
  dsimp only [t87762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126980_ok,t126981_ok,t126982_ok]
  decide +kernel
def t87761 : CertTree := (.conflictDup 3 5 6 8)
theorem t87761_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,8,7,0,2] [] [] t87761 = true := by
  decide +kernel
def t87760 : CertTree := (.conflictDup 2 4 6 8)
theorem t87760_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,8,7,0,2] [] [] t87760 = true := by
  decide +kernel
def t87759 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87759_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,8,7,0,2] [9] [] t87759 = true := by
  decide +kernel
def t87758 : CertTree := (.branch false t126977 [(2,t126978),(6,t126979)])
theorem t87758_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,7,9,2] [] [] t87758 = true := by
  dsimp only [t87758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126977_ok,t126978_ok,t126979_ok]
  decide +kernel
def t87757 : CertTree := (.conflictDup 3 5 5 7)
theorem t87757_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,9,7,0,2] [] [] t87757 = true := by
  decide +kernel
def t87756 : CertTree := (.conflictDup 0 3 4 6)
theorem t87756_ok : checkTreeNode 11 72 10 [1,3,9,6,8,5,0,7,0,2] [] [] t87756 = true := by
  decide +kernel
def t87755 : CertTree := (.branch false t126973 [(2,t126974),(6,t126975),(8,t126976)])
theorem t87755_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,7,0,2] [9] [] t87755 = true := by
  dsimp only [t87755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126973_ok,t126974_ok,t126975_ok,t126976_ok]
  decide +kernel
def t87754 : CertTree := (.conflictDup 1 3 8 10)
theorem t87754_ok : checkTreeNode 11 72 10 [1,3,8,6,0,5,0,7,9,2] [] [] t87754 = true := by
  decide +kernel
def t87753 : CertTree := (.conflictDup 2 4 5 7)
theorem t87753_ok : checkTreeNode 11 72 10 [1,3,8,6,0,5,9,7,0,2] [] [] t87753 = true := by
  decide +kernel
def t87752 : CertTree := (.conflictDup 2 4 4 6)
theorem t87752_ok : checkTreeNode 11 72 10 [1,3,8,6,9,5,0,7,0,2] [] [] t87752 = true := by
  decide +kernel
def t87751 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87751_ok : checkTreeNode 11 72 10 [1,3,8,6,0,5,0,7,0,2] [9] [] t87751 = true := by
  decide +kernel
def t87750 : CertTree := (.branch false t126969 [(2,t126970),(4,t126971),(6,t126972)])
theorem t87750_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,7,9,2] [8] [] t87750 = true := by
  dsimp only [t87750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126969_ok,t126970_ok,t126971_ok,t126972_ok]
  decide +kernel
def t87749 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87749_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,9,7,0,2] [8] [] t87749 = true := by
  decide +kernel
def t87748 : CertTree := (.branch false t126965 [(2,t126966),(6,t126967),(8,t126968)])
theorem t87748_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,0,7,0,2] [8] [] t87748 = true := by
  dsimp only [t87748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126965_ok,t126966_ok,t126967_ok,t126968_ok]
  decide +kernel
def t87747 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87747_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,0,7,0,2] [8] [] t87747 = true := by
  decide +kernel
def t87746 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t87746_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,7,0,2] [9,8] [] t87746 = true := by
  decide +kernel
def t87745 : CertTree := (.advance 8 10 t126964)
theorem t87745_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,9,8,2] [] [] t87745 = true := by
  dsimp only [t87745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126964_ok]
  decide +kernel
def t87744 : CertTree := (.advance 8 10 t126963)
theorem t87744_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,7,0,8,2] [] [] t87744 = true := by
  dsimp only [t87744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126963_ok]
  decide +kernel
def t87743 : CertTree := (.conflictDup 1 3 5 7)
theorem t87743_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,7,0,8,2] [] [] t87743 = true := by
  decide +kernel
def t87742 : CertTree := (.advance 8 10 t126962)
theorem t87742_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,0,8,2] [9] [] t87742 = true := by
  dsimp only [t87742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126962_ok]
  decide +kernel
def t87741 : CertTree := (.branch false t126959 [(2,t126960),(4,t126961)])
theorem t87741_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,8,9,2] [] [] t87741 = true := by
  dsimp only [t87741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126959_ok,t126960_ok,t126961_ok]
  decide +kernel
def t87740 : CertTree := (.conflictDup 3 5 6 8)
theorem t87740_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,7,8,0,2] [] [] t87740 = true := by
  decide +kernel
def t87739 : CertTree := (.conflictDup 2 4 6 8)
theorem t87739_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,7,8,0,2] [] [] t87739 = true := by
  decide +kernel
def t87738 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87738_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,8,0,2] [9] [] t87738 = true := by
  decide +kernel
def t87737 : CertTree := (.branch false t126956 [(2,t126957),(7,t126958)])
theorem t87737_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,0,9,2] [] [] t87737 = true := by
  dsimp only [t87737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126956_ok,t126957_ok,t126958_ok]
  decide +kernel
def t87736 : CertTree := (.branch false t126953 [(2,t126954),(8,t126955)])
theorem t87736_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,9,0,2] [] [] t87736 = true := by
  dsimp only [t87736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126953_ok,t126954_ok,t126955_ok]
  decide +kernel
def t87735 : CertTree := (.conflictDup 1 3 5 7)
theorem t87735_ok : checkTreeNode 11 72 10 [1,3,9,6,8,5,7,0,0,2] [] [] t87735 = true := by
  decide +kernel
def t87734 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t87734_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,7,0,0,2] [9] [] t87734 = true := by
  decide +kernel
def t87733 : CertTree := (.branch false t126949 [(2,t126950),(4,t126951),(7,t126952)])
theorem t87733_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,0,9,2] [8] [] t87733 = true := by
  dsimp only [t87733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126949_ok,t126950_ok,t126951_ok,t126952_ok]
  decide +kernel
def t87732 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87732_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,9,0,2] [8] [] t87732 = true := by
  decide +kernel
def t87731 : CertTree := (.dual 6 [(1,p 0x1554941c420c24418820c2)] [])
theorem t87731_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,7,0,0,2] [8] [] t87731 = true := by
  decide +kernel
def t87730 : CertTree := (.conflictDup 1 3 5 7)
theorem t87730_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,7,0,0,2] [8] [] t87730 = true := by
  decide +kernel
def t87729 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t87729_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,7,0,0,2] [9,8] [] t87729 = true := by
  decide +kernel
def t87728 : CertTree := (.advance 8 10 t126948)
theorem t87728_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,9,8,2] [] [] t87728 = true := by
  dsimp only [t87728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126948_ok]
  decide +kernel
def t87727 : CertTree := (.advance 8 10 t126947)
theorem t87727_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,9,0,8,2] [] [] t87727 = true := by
  dsimp only [t87727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126947_ok]
  decide +kernel
def t87726 : CertTree := (.conflictDup 1 3 4 6)
theorem t87726_ok : checkTreeNode 11 72 10 [1,3,9,6,7,5,0,0,8,2] [] [] t87726 = true := by
  decide +kernel
def t87725 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t87725_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,0,8,2] [9] [] t87725 = true := by
  decide +kernel
def t87724 : CertTree := (.branch false t126944 [(2,t126945),(6,t126946)])
theorem t87724_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,8,9,2] [] [] t87724 = true := by
  dsimp only [t87724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126944_ok,t126945_ok,t126946_ok]
  decide +kernel
def t87723 : CertTree := (.branch false t126941 [(2,t126942),(8,t126943)])
theorem t87723_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,9,8,0,2] [] [] t87723 = true := by
  dsimp only [t87723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126941_ok,t126942_ok,t126943_ok]
  decide +kernel
def t87722 : CertTree := (.conflictDup 1 3 4 6)
theorem t87722_ok : checkTreeNode 11 72 10 [1,3,9,6,7,5,0,8,0,2] [] [] t87722 = true := by
  decide +kernel
def t87721 : CertTree := (.branch false t126937 [(2,t126938),(6,t126939),(8,t126940)])
theorem t87721_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,8,0,2] [9] [] t87721 = true := by
  dsimp only [t87721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126937_ok,t126938_ok,t126939_ok,t126940_ok]
  decide +kernel
def t87720 : CertTree := (.conflictDup 0 3 8 10)
theorem t87720_ok : checkTreeNode 11 72 10 [1,3,7,6,0,5,0,8,9,2] [] [] t87720 = true := by
  decide +kernel
def t87719 : CertTree := (.conflictDup 0 4 6 8)
theorem t87719_ok : checkTreeNode 11 72 10 [1,3,7,6,0,5,9,8,0,2] [] [] t87719 = true := by
  decide +kernel
def t87718 : CertTree := (.dual 9998 [(833,p 0x54a4a0a90730839439c8),(2500,p 0xa4a439ce)] [])
theorem t87718_ok : checkTreeNode 11 72 10 [1,3,7,6,9,5,0,8,0,2] [] [] t87718 = true := by
  decide +kernel
def t87717 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87717_ok : checkTreeNode 11 72 10 [1,3,7,6,0,5,0,8,0,2] [9] [] t87717 = true := by
  decide +kernel
def t52669 : CertTree := (.advance 8 10 t87771)
theorem t52669_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,8,7,2] [] [] t52669 = true := by
  dsimp only [t52669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87771_ok]
  decide +kernel
def t52668 : CertTree := (.advance 8 10 t87770)
theorem t52668_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,0,7,2] [] [] t52668 = true := by
  dsimp only [t52668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87770_ok]
  decide +kernel
def t52667 : CertTree := (.advance 8 10 t87769)
theorem t52667_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,0,7,2] [] [] t52667 = true := by
  dsimp only [t52667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87769_ok]
  decide +kernel
def t52666 : CertTree := (.advance 8 10 t87768)
theorem t52666_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,0,7,2] [] [] t52666 = true := by
  dsimp only [t52666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87768_ok]
  decide +kernel
def t52665 : CertTree := (.advance 8 10 t87767)
theorem t52665_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,0,7,2] [8] [] t52665 = true := by
  dsimp only [t52665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87767_ok]
  decide +kernel
def t52664 : CertTree := (.branch false t87763 [(2,t87764),(4,t87765),(6,t87766)])
theorem t52664_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,7,8,2] [] [] t52664 = true := by
  dsimp only [t52664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87763_ok,t87764_ok,t87765_ok,t87766_ok]
  decide +kernel
def t52663 : CertTree := (.branch false t87759 [(2,t87760),(4,t87761),(8,t87762)])
theorem t52663_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,7,0,2] [] [] t52663 = true := by
  dsimp only [t52663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87759_ok,t87760_ok,t87761_ok,t87762_ok]
  decide +kernel
def t52662 : CertTree := (.branch false t87755 [(2,t87756),(6,t87757),(8,t87758)])
theorem t52662_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,7,0,2] [] [] t52662 = true := by
  dsimp only [t52662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87755_ok,t87756_ok,t87757_ok,t87758_ok]
  decide +kernel
def t52661 : CertTree := (.branch false t87751 [(4,t87752),(6,t87753),(8,t87754)])
theorem t52661_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,7,0,2] [] [] t52661 = true := by
  dsimp only [t52661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87751_ok,t87752_ok,t87753_ok,t87754_ok]
  decide +kernel
def t52660 : CertTree := (.branch false t87746 [(2,t87747),(4,t87748),(6,t87749),(8,t87750)])
theorem t52660_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,7,0,2] [8] [] t52660 = true := by
  dsimp only [t52660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87746_ok,t87747_ok,t87748_ok,t87749_ok,t87750_ok]
  decide +kernel
def t52659 : CertTree := (.branch false t87742 [(2,t87743),(4,t87744),(7,t87745)])
theorem t52659_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,0,8,2] [] [] t52659 = true := by
  dsimp only [t52659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87742_ok,t87743_ok,t87744_ok,t87745_ok]
  decide +kernel
def t52658 : CertTree := (.branch false t87738 [(2,t87739),(4,t87740),(8,t87741)])
theorem t52658_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,8,0,2] [] [] t52658 = true := by
  dsimp only [t52658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87738_ok,t87739_ok,t87740_ok,t87741_ok]
  decide +kernel
def t52657 : CertTree := (.branch false t87734 [(2,t87735),(7,t87736),(8,t87737)])
theorem t52657_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,7,0,0,2] [] [] t52657 = true := by
  dsimp only [t52657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87734_ok,t87735_ok,t87736_ok,t87737_ok]
  decide +kernel
def t52656 : CertTree := (.conflictDup 0 3 5 7)
theorem t52656_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,7,0,0,2] [] [] t52656 = true := by
  decide +kernel
def t52655 : CertTree := (.branch false t87729 [(2,t87730),(4,t87731),(7,t87732),(8,t87733)])
theorem t52655_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,7,0,0,2] [8] [] t52655 = true := by
  dsimp only [t52655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87729_ok,t87730_ok,t87731_ok,t87732_ok,t87733_ok]
  decide +kernel
def t52654 : CertTree := (.branch false t87725 [(2,t87726),(6,t87727),(7,t87728)])
theorem t52654_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,0,8,2] [] [] t52654 = true := by
  dsimp only [t52654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87725_ok,t87726_ok,t87727_ok,t87728_ok]
  decide +kernel
def t52653 : CertTree := (.branch false t87721 [(2,t87722),(6,t87723),(8,t87724)])
theorem t52653_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,8,0,2] [] [] t52653 = true := by
  dsimp only [t52653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87721_ok,t87722_ok,t87723_ok,t87724_ok]
  decide +kernel
def t52652 : CertTree := (.conflictDup 3 5 5 7)
theorem t52652_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,8,0,0,2] [] [] t52652 = true := by
  decide +kernel
def t52651 : CertTree := (.conflictDup 0 3 4 6)
theorem t52651_ok : checkTreeNode 11 72 9 [1,3,8,6,7,5,0,0,0,2] [] [] t52651 = true := by
  decide +kernel
def t52650 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t52650_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,0,0,2] [8] [] t52650 = true := by
  decide +kernel
def t52649 : CertTree := (.conflictDup 1 3 8 10)
theorem t52649_ok : checkTreeNode 11 72 9 [1,3,7,6,0,5,0,0,8,2] [] [] t52649 = true := by
  decide +kernel
def t52648 : CertTree := (.branch false t87717 [(4,t87718),(6,t87719),(8,t87720)])
theorem t52648_ok : checkTreeNode 11 72 9 [1,3,7,6,0,5,0,8,0,2] [] [] t52648 = true := by
  dsimp only [t52648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87717_ok,t87718_ok,t87719_ok,t87720_ok]
  decide +kernel
def t52647 : CertTree := (.conflictDup 2 4 5 7)
theorem t52647_ok : checkTreeNode 11 72 9 [1,3,7,6,0,5,8,0,0,2] [] [] t52647 = true := by
  decide +kernel
def t52646 : CertTree := (.conflictDup 2 4 4 6)
theorem t52646_ok : checkTreeNode 11 72 9 [1,3,7,6,8,5,0,0,0,2] [] [] t52646 = true := by
  decide +kernel
def t52645 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t52645_ok : checkTreeNode 11 72 9 [1,3,7,6,0,5,0,0,0,2] [8] [] t52645 = true := by
  decide +kernel
def t26957 : CertTree := (.branch false t52665 [(2,t52666),(4,t52667),(6,t52668),(7,t52669)])
theorem t26957_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,0,7,2] [] [] t26957 = true := by
  dsimp only [t26957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52665_ok,t52666_ok,t52667_ok,t52668_ok,t52669_ok]
  decide +kernel
def t26956 : CertTree := (.branch false t52660 [(2,t52661),(4,t52662),(6,t52663),(8,t52664)])
theorem t26956_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,7,0,2] [] [] t26956 = true := by
  dsimp only [t26956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52660_ok,t52661_ok,t52662_ok,t52663_ok,t52664_ok]
  decide +kernel
def t26955 : CertTree := (.branch false t52655 [(2,t52656),(4,t52657),(7,t52658),(8,t52659)])
theorem t26955_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,7,0,0,2] [] [] t26955 = true := by
  dsimp only [t26955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52655_ok,t52656_ok,t52657_ok,t52658_ok,t52659_ok]
  decide +kernel
def t26954 : CertTree := (.branch false t52650 [(2,t52651),(6,t52652),(7,t52653),(8,t52654)])
theorem t26954_ok : checkTreeNode 11 72 8 [1,3,0,6,7,5,0,0,0,2] [] [] t26954 = true := by
  dsimp only [t26954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52650_ok,t52651_ok,t52652_ok,t52653_ok,t52654_ok]
  decide +kernel
def t26953 : CertTree := (.branch false t52645 [(4,t52646),(6,t52647),(7,t52648),(8,t52649)])
theorem t26953_ok : checkTreeNode 11 72 8 [1,3,7,6,0,5,0,0,0,2] [] [] t26953 = true := by
  dsimp only [t26953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52645_ok,t52646_ok,t52647_ok,t52648_ok,t52649_ok]
  decide +kernel
def t26952 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t26952_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,0,0,2] [7] [] t26952 = true := by
  decide +kernel
def t11082 : CertTree := (.branch false t26952 [(2,t26953),(4,t26954),(6,t26955),(7,t26956),(8,t26957)])
theorem t11082_ok : checkTreeNode 11 72 7 [1,3,0,6,0,5,0,0,0,2] [] [] t11082 = true := by
  dsimp only [t11082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26952_ok,t26953_ok,t26954_ok,t26955_ok,t26956_ok,t26957_ok]
  decide +kernel
end Pure11L72
