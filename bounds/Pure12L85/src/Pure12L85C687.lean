import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210016 : CertTree := (.conflictDup 2 4 8 11)
theorem t210016_ok : checkTreeNode 12 85 16 [3,1,15,7,6,5,14,9,12,8,2] [] [] t210016 = true := by
  decide +kernel
def t210015 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210015_ok : checkTreeNode 12 85 16 [3,1,0,7,6,5,14,9,12,8,2] [15] [] t210015 = true := by
  decide +kernel
def t207311 : CertTree := (.conflictDup 1 3 8 10)
theorem t207311_ok : checkTreeNode 12 85 15 [3,1,14,10,6,5,13,12,8,7,2] [] [] t207311 = true := by
  decide +kernel
def t207310 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207310_ok : checkTreeNode 12 85 15 [3,1,0,10,6,5,13,12,8,7,2] [14] [] t207310 = true := by
  decide +kernel
def t207309 : CertTree := (.conflictDup 5 7 8 11)
theorem t207309_ok : checkTreeNode 12 85 15 [3,1,12,0,6,5,14,8,10,7,2] [] [] t207309 = true := by
  decide +kernel
def t207308 : CertTree := (.conflictDup 1 4 7 11)
theorem t207308_ok : checkTreeNode 12 85 15 [3,1,12,14,6,5,0,8,10,7,2] [] [] t207308 = true := by
  decide +kernel
def t207307 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207307_ok : checkTreeNode 12 85 15 [3,1,12,0,6,5,0,8,10,7,2] [14] [] t207307 = true := by
  decide +kernel
def t207306 : CertTree := (.conflictDup 3 6 8 10)
theorem t207306_ok : checkTreeNode 12 85 15 [3,1,0,10,6,5,8,12,14,7,2] [] [] t207306 = true := by
  decide +kernel
def t207305 : CertTree := (.conflictDup 1 4 5 8)
theorem t207305_ok : checkTreeNode 12 85 15 [3,1,14,10,6,5,8,12,0,7,2] [] [] t207305 = true := by
  decide +kernel
def t207304 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207304_ok : checkTreeNode 12 85 15 [3,1,0,10,6,5,8,12,0,7,2] [14] [] t207304 = true := by
  decide +kernel
def t207303 : CertTree := (.conflictDup 3 6 8 11)
theorem t207303_ok : checkTreeNode 12 85 15 [3,1,0,13,6,5,7,9,14,8,2] [] [] t207303 = true := by
  decide +kernel
def t207302 : CertTree := (.conflictDup 2 4 4 8)
theorem t207302_ok : checkTreeNode 12 85 15 [3,1,14,13,6,5,7,9,0,8,2] [] [] t207302 = true := by
  decide +kernel
def t207301 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207301_ok : checkTreeNode 12 85 15 [3,1,0,13,6,5,7,9,0,8,2] [14] [] t207301 = true := by
  decide +kernel
def t207300 : CertTree := (.conflictDup 6 8 8 10)
theorem t207300_ok : checkTreeNode 12 85 15 [3,1,0,9,6,5,7,14,13,8,2] [] [] t207300 = true := by
  decide +kernel
def t207299 : CertTree := (.conflictDup 2 4 8 11)
theorem t207299_ok : checkTreeNode 12 85 15 [3,1,14,9,6,5,7,0,13,8,2] [] [] t207299 = true := by
  decide +kernel
def t207298 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207298_ok : checkTreeNode 12 85 15 [3,1,0,9,6,5,7,0,13,8,2] [14] [] t207298 = true := by
  decide +kernel
def t207297 : CertTree := (.conflictDup 5 7 8 11)
theorem t207297_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,14,12,9,8,2] [] [] t207297 = true := by
  decide +kernel
def t207296 : CertTree := (.conflictDup 0 5 7 11)
theorem t207296_ok : checkTreeNode 12 85 15 [3,1,14,7,6,5,0,12,9,8,2] [] [] t207296 = true := by
  decide +kernel
def t207295 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207295_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,0,12,9,8,2] [14] [] t207295 = true := by
  decide +kernel
def t207294 : CertTree := (.branch false t210015 [(2,t210016)])
theorem t207294_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,14,9,12,8,2] [] [] t207294 = true := by
  dsimp only [t207294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210015_ok,t210016_ok]
  decide +kernel
def t207293 : CertTree := (.conflictDup 1 4 8 11)
theorem t207293_ok : checkTreeNode 12 85 15 [3,1,14,7,6,5,0,9,12,8,2] [] [] t207293 = true := by
  decide +kernel
def t207292 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207292_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,0,9,12,8,2] [14] [] t207292 = true := by
  decide +kernel
def t207291 : CertTree := (.conflictDup 5 7 8 10)
theorem t207291_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,14,8,9,10,2] [] [] t207291 = true := by
  decide +kernel
def t207290 : CertTree := (.conflictDup 2 4 8 11)
theorem t207290_ok : checkTreeNode 12 85 15 [3,1,14,7,6,5,0,8,9,10,2] [] [] t207290 = true := by
  decide +kernel
def t207289 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207289_ok : checkTreeNode 12 85 15 [3,1,0,7,6,5,0,8,9,10,2] [14] [] t207289 = true := by
  decide +kernel
def t199813 : CertTree := (.branch false t207310 [(2,t207311)])
theorem t199813_ok : checkTreeNode 12 85 14 [3,1,0,10,6,5,13,12,8,7,2] [] [] t199813 = true := by
  dsimp only [t199813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207310_ok,t207311_ok]
  decide +kernel
def t199812 : CertTree := (.conflictDup 0 3 8 11)
theorem t199812_ok : checkTreeNode 12 85 14 [3,1,13,10,6,5,0,12,8,7,2] [] [] t199812 = true := by
  decide +kernel
def t199811 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199811_ok : checkTreeNode 12 85 14 [3,1,0,10,6,5,0,12,8,7,2] [13] [] t199811 = true := by
  decide +kernel
def t199810 : CertTree := (.branch false t207307 [(3,t207308),(6,t207309)])
theorem t199810_ok : checkTreeNode 12 85 14 [3,1,12,0,6,5,0,8,10,7,2] [] [] t199810 = true := by
  dsimp only [t199810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207307_ok,t207308_ok,t207309_ok]
  decide +kernel
def t199809 : CertTree := (.conflictDup 6 8 8 10)
theorem t199809_ok : checkTreeNode 12 85 14 [3,1,0,10,6,5,12,8,13,7,2] [] [] t199809 = true := by
  decide +kernel
def t199808 : CertTree := (.conflictDup 0 3 5 7)
theorem t199808_ok : checkTreeNode 12 85 14 [3,1,13,10,6,5,12,8,0,7,2] [] [] t199808 = true := by
  decide +kernel
def t199807 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199807_ok : checkTreeNode 12 85 14 [3,1,0,10,6,5,12,8,0,7,2] [13] [] t199807 = true := by
  decide +kernel
def t199806 : CertTree := (.branch false t207304 [(2,t207305),(8,t207306)])
theorem t199806_ok : checkTreeNode 12 85 14 [3,1,0,10,6,5,8,12,0,7,2] [] [] t199806 = true := by
  dsimp only [t199806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207304_ok,t207305_ok,t207306_ok]
  decide +kernel
def t199805 : CertTree := (.conflictDup 6 8 8 11)
theorem t199805_ok : checkTreeNode 12 85 14 [3,1,0,8,6,5,12,10,13,7,2] [] [] t199805 = true := by
  decide +kernel
def t199804 : CertTree := (.conflictDup 1 4 6 8)
theorem t199804_ok : checkTreeNode 12 85 14 [3,1,13,8,6,5,12,10,0,7,2] [] [] t199804 = true := by
  decide +kernel
def t199803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199803_ok : checkTreeNode 12 85 14 [3,1,0,8,6,5,12,10,0,7,2] [13] [] t199803 = true := by
  decide +kernel
def t199802 : CertTree := (.conflictDup 6 8 8 11)
theorem t199802_ok : checkTreeNode 12 85 14 [3,1,0,8,6,5,10,12,13,7,2] [] [] t199802 = true := by
  decide +kernel
def t199801 : CertTree := (.conflictDup 1 4 6 8)
theorem t199801_ok : checkTreeNode 12 85 14 [3,1,13,8,6,5,10,12,0,7,2] [] [] t199801 = true := by
  decide +kernel
def t199800 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199800_ok : checkTreeNode 12 85 14 [3,1,0,8,6,5,10,12,0,7,2] [13] [] t199800 = true := by
  decide +kernel
def t199799 : CertTree := (.conflictDup 4 7 7 10)
theorem t199799_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,13,9,7,8,2] [] [] t199799 = true := by
  decide +kernel
def t199798 : CertTree := (.conflictDup 0 3 8 11)
theorem t199798_ok : checkTreeNode 12 85 14 [3,1,13,12,6,5,0,9,7,8,2] [] [] t199798 = true := by
  decide +kernel
def t199797 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199797_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,0,9,7,8,2] [13] [] t199797 = true := by
  decide +kernel
def t199796 : CertTree := (.conflictDup 4 7 7 10)
theorem t199796_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,13,7,9,8,2] [] [] t199796 = true := by
  decide +kernel
def t199795 : CertTree := (.conflictDup 0 3 8 10)
theorem t199795_ok : checkTreeNode 12 85 14 [3,1,13,12,6,5,0,7,9,8,2] [] [] t199795 = true := by
  decide +kernel
def t199794 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199794_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,0,7,9,8,2] [13] [] t199794 = true := by
  decide +kernel
def t199793 : CertTree := (.conflictDup 3 6 8 11)
theorem t199793_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,9,7,13,8,2] [] [] t199793 = true := by
  decide +kernel
def t199792 : CertTree := (.conflictDup 1 3 5 7)
theorem t199792_ok : checkTreeNode 12 85 14 [3,1,13,12,6,5,9,7,0,8,2] [] [] t199792 = true := by
  decide +kernel
def t199791 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199791_ok : checkTreeNode 12 85 14 [3,1,0,12,6,5,9,7,0,8,2] [13] [] t199791 = true := by
  decide +kernel
def t199790 : CertTree := (.conflictDup 4 7 8 11)
theorem t199790_ok : checkTreeNode 12 85 14 [3,1,0,9,6,5,12,7,13,8,2] [] [] t199790 = true := by
  decide +kernel
def t199789 : CertTree := (.conflictDup 0 3 5 7)
theorem t199789_ok : checkTreeNode 12 85 14 [3,1,13,9,6,5,12,7,0,8,2] [] [] t199789 = true := by
  decide +kernel
def t199788 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199788_ok : checkTreeNode 12 85 14 [3,1,0,9,6,5,12,7,0,8,2] [13] [] t199788 = true := by
  decide +kernel
def t199787 : CertTree := (.conflictDup 5 8 8 10)
theorem t199787_ok : checkTreeNode 12 85 14 [3,1,0,0,6,5,7,9,13,8,2] [] [] t199787 = true := by
  decide +kernel
def t199786 : CertTree := (.branch false t207301 [(2,t207302),(8,t207303)])
theorem t199786_ok : checkTreeNode 12 85 14 [3,1,0,13,6,5,7,9,0,8,2] [] [] t199786 = true := by
  dsimp only [t199786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207301_ok,t207302_ok,t207303_ok]
  decide +kernel
def t199785 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t199785_ok : checkTreeNode 12 85 14 [3,1,13,0,6,5,7,9,0,8,2] [] [] t199785 = true := by
  decide +kernel
def t199784 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t199784_ok : checkTreeNode 12 85 14 [3,1,0,0,6,5,7,9,0,8,2] [13] [] t199784 = true := by
  decide +kernel
def t199783 : CertTree := (.branch false t207298 [(2,t207299),(7,t207300)])
theorem t199783_ok : checkTreeNode 12 85 14 [3,1,0,9,6,5,7,0,13,8,2] [] [] t199783 = true := by
  dsimp only [t199783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207298_ok,t207299_ok,t207300_ok]
  decide +kernel
def t199782 : CertTree := (.conflictDup 3 6 6 8)
theorem t199782_ok : checkTreeNode 12 85 14 [3,1,0,9,6,5,7,13,0,8,2] [] [] t199782 = true := by
  decide +kernel
def t199781 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t199781_ok : checkTreeNode 12 85 14 [3,1,13,9,6,5,7,0,0,8,2] [] [] t199781 = true := by
  decide +kernel
def t199780 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t199780_ok : checkTreeNode 12 85 14 [3,1,0,9,6,5,7,0,0,8,2] [13] [] t199780 = true := by
  decide +kernel
def t199779 : CertTree := (.branch false t207295 [(2,t207296),(6,t207297)])
theorem t199779_ok : checkTreeNode 12 85 14 [3,1,0,7,6,5,0,12,9,8,2] [] [] t199779 = true := by
  dsimp only [t199779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207295_ok,t207296_ok,t207297_ok]
  decide +kernel
def t199778 : CertTree := (.branch false t207292 [(2,t207293),(6,t207294)])
theorem t199778_ok : checkTreeNode 12 85 14 [3,1,0,7,6,5,0,9,12,8,2] [] [] t199778 = true := by
  dsimp only [t199778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207292_ok,t207293_ok,t207294_ok]
  decide +kernel
def t199777 : CertTree := (.branch false t207289 [(2,t207290),(6,t207291)])
theorem t199777_ok : checkTreeNode 12 85 14 [3,1,0,7,6,5,0,8,9,10,2] [] [] t199777 = true := by
  dsimp only [t199777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207289_ok,t207290_ok,t207291_ok]
  decide +kernel
def t182584 : CertTree := (.conflictDup 5 7 8 11)
theorem t182584_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,12,10,8,7,2] [] [] t182584 = true := by
  decide +kernel
def t182583 : CertTree := (.conflictDup 3 5 7 9)
theorem t182583_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,0,10,8,7,2] [] [] t182583 = true := by
  decide +kernel
def t182582 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t182582_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,0,10,8,7,2] [] [] t182582 = true := by
  decide +kernel
def t182581 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182581_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,0,10,8,7,2] [12] [] t182581 = true := by
  decide +kernel
def t182580 : CertTree := (.branch false t199811 [(2,t199812),(6,t199813)])
theorem t182580_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,0,12,8,7,2] [] [] t182580 = true := by
  dsimp only [t182580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199811_ok,t199812_ok,t199813_ok]
  decide +kernel
def t182579 : CertTree := (.conflictDup 5 7 8 11)
theorem t182579_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,12,0,8,7,2] [] [] t182579 = true := by
  decide +kernel
def t182578 : CertTree := (.conflictDup 0 3 3 5)
theorem t182578_ok : checkTreeNode 12 85 13 [3,1,12,10,6,5,0,0,8,7,2] [] [] t182578 = true := by
  decide +kernel
def t182577 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t182577_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,0,0,8,7,2] [12] [] t182577 = true := by
  decide +kernel
def t182576 : CertTree := (.conflictDup 5 7 8 10)
theorem t182576_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,12,8,10,7,2] [] [] t182576 = true := by
  decide +kernel
def t182575 : CertTree := (.conflictDup 3 5 7 9)
theorem t182575_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,0,8,10,7,2] [] [] t182575 = true := by
  decide +kernel
def t182574 : CertTree := (.advance 1 3 t199810)
theorem t182574_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,0,8,10,7,2] [] [] t182574 = true := by
  dsimp only [t182574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199810_ok]
  decide +kernel
def t182573 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182573_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,0,8,10,7,2] [12] [] t182573 = true := by
  decide +kernel
def t182572 : CertTree := (.conflictDup 4 7 8 11)
theorem t182572_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,10,8,12,7,2] [] [] t182572 = true := by
  decide +kernel
def t182571 : CertTree := (.conflictDup 3 5 6 8)
theorem t182571_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,10,8,0,7,2] [] [] t182571 = true := by
  decide +kernel
def t182570 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t182570_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,10,8,0,7,2] [] [] t182570 = true := by
  decide +kernel
def t182569 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182569_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,10,8,0,7,2] [12] [] t182569 = true := by
  decide +kernel
def t182568 : CertTree := (.conflictDup 3 6 8 11)
theorem t182568_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,0,8,12,7,2] [] [] t182568 = true := by
  decide +kernel
def t182567 : CertTree := (.branch false t199807 [(2,t199808),(8,t199809)])
theorem t182567_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,12,8,0,7,2] [] [] t182567 = true := by
  dsimp only [t182567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199807_ok,t199808_ok,t199809_ok]
  decide +kernel
def t182566 : CertTree := (.conflictDup 0 3 3 5)
theorem t182566_ok : checkTreeNode 12 85 13 [3,1,12,10,6,5,0,8,0,7,2] [] [] t182566 = true := by
  decide +kernel
def t182565 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182565_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,0,8,0,7,2] [12] [] t182565 = true := by
  decide +kernel
def t182564 : CertTree := (.conflictDup 4 7 8 10)
theorem t182564_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,8,10,12,7,2] [] [] t182564 = true := by
  decide +kernel
def t182563 : CertTree := (.conflictDup 3 5 6 8)
theorem t182563_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,8,10,0,7,2] [] [] t182563 = true := by
  decide +kernel
def t182562 : CertTree := (.conflictDup 1 3 5 7)
theorem t182562_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,8,10,0,7,2] [] [] t182562 = true := by
  decide +kernel
def t182561 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182561_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,8,10,0,7,2] [12] [] t182561 = true := by
  decide +kernel
def t182560 : CertTree := (.conflictDup 3 6 8 11)
theorem t182560_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,8,0,12,7,2] [] [] t182560 = true := by
  decide +kernel
def t182559 : CertTree := (.advance 5 7 t199806)
theorem t182559_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,8,12,0,7,2] [] [] t182559 = true := by
  dsimp only [t182559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199806_ok]
  decide +kernel
def t182558 : CertTree := (.conflictDup 1 3 5 7)
theorem t182558_ok : checkTreeNode 12 85 13 [3,1,12,10,6,5,8,0,0,7,2] [] [] t182558 = true := by
  decide +kernel
def t182557 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182557_ok : checkTreeNode 12 85 13 [3,1,0,10,6,5,8,0,0,7,2] [12] [] t182557 = true := by
  decide +kernel
def t182556 : CertTree := (.conflictDup 3 6 8 10)
theorem t182556_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,0,10,12,7,2] [] [] t182556 = true := by
  decide +kernel
def t182555 : CertTree := (.branch false t199803 [(2,t199804),(8,t199805)])
theorem t182555_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,12,10,0,7,2] [] [] t182555 = true := by
  dsimp only [t182555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199803_ok,t199804_ok,t199805_ok]
  decide +kernel
def t182554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t182554_ok : checkTreeNode 12 85 13 [3,1,12,8,6,5,0,10,0,7,2] [] [] t182554 = true := by
  decide +kernel
def t182553 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182553_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,0,10,0,7,2] [12] [] t182553 = true := by
  decide +kernel
def t182552 : CertTree := (.conflictDup 4 7 8 11)
theorem t182552_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,10,0,12,7,2] [] [] t182552 = true := by
  decide +kernel
def t182551 : CertTree := (.branch false t199800 [(2,t199801),(8,t199802)])
theorem t182551_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,10,12,0,7,2] [] [] t182551 = true := by
  dsimp only [t182551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199800_ok,t199801_ok,t199802_ok]
  decide +kernel
def t182550 : CertTree := (.conflictDup 1 4 4 7)
theorem t182550_ok : checkTreeNode 12 85 13 [3,1,12,8,6,5,10,0,0,7,2] [] [] t182550 = true := by
  decide +kernel
def t182549 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182549_ok : checkTreeNode 12 85 13 [3,1,0,8,6,5,10,0,0,7,2] [12] [] t182549 = true := by
  decide +kernel
def t182548 : CertTree := (.conflictDup 5 7 8 11)
theorem t182548_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,12,9,7,8,2] [] [] t182548 = true := by
  decide +kernel
def t182547 : CertTree := (.branch false t199797 [(2,t199798),(6,t199799)])
theorem t182547_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,0,9,7,8,2] [] [] t182547 = true := by
  dsimp only [t182547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199797_ok,t199798_ok,t199799_ok]
  decide +kernel
def t182546 : CertTree := (.conflictDup 0 3 7 9)
theorem t182546_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,0,9,7,8,2] [] [] t182546 = true := by
  decide +kernel
def t182545 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182545_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,0,9,7,8,2] [12] [] t182545 = true := by
  decide +kernel
def t182544 : CertTree := (.conflictDup 6 8 8 11)
theorem t182544_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,12,7,9,8,2] [] [] t182544 = true := by
  decide +kernel
def t182543 : CertTree := (.branch false t199794 [(2,t199795),(6,t199796)])
theorem t182543_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,0,7,9,8,2] [] [] t182543 = true := by
  dsimp only [t182543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199794_ok,t199795_ok,t199796_ok]
  decide +kernel
def t182542 : CertTree := (.conflictDup 0 3 7 9)
theorem t182542_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,0,7,9,8,2] [] [] t182542 = true := by
  decide +kernel
def t182541 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182541_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,0,7,9,8,2] [12] [] t182541 = true := by
  decide +kernel
def t182540 : CertTree := (.conflictDup 4 7 8 10)
theorem t182540_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,9,7,12,8,2] [] [] t182540 = true := by
  decide +kernel
def t182539 : CertTree := (.branch false t199791 [(2,t199792),(8,t199793)])
theorem t182539_ok : checkTreeNode 12 85 13 [3,1,0,12,6,5,9,7,0,8,2] [] [] t182539 = true := by
  dsimp only [t182539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199791_ok,t199792_ok,t199793_ok]
  decide +kernel
def t182538 : CertTree := (.conflictDup 0 3 6 8)
theorem t182538_ok : checkTreeNode 12 85 13 [3,1,12,0,6,5,9,7,0,8,2] [] [] t182538 = true := by
  decide +kernel
def t182537 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182537_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,9,7,0,8,2] [12] [] t182537 = true := by
  decide +kernel
def t182536 : CertTree := (.conflictDup 3 6 8 10)
theorem t182536_ok : checkTreeNode 12 85 13 [3,1,0,9,6,5,0,7,12,8,2] [] [] t182536 = true := by
  decide +kernel
def t182535 : CertTree := (.branch false t199788 [(2,t199789),(8,t199790)])
theorem t182535_ok : checkTreeNode 12 85 13 [3,1,0,9,6,5,12,7,0,8,2] [] [] t182535 = true := by
  dsimp only [t182535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199788_ok,t199789_ok,t199790_ok]
  decide +kernel
def t182534 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t182534_ok : checkTreeNode 12 85 13 [3,1,12,9,6,5,0,7,0,8,2] [] [] t182534 = true := by
  decide +kernel
def t182533 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182533_ok : checkTreeNode 12 85 13 [3,1,0,9,6,5,0,7,0,8,2] [12] [] t182533 = true := by
  decide +kernel
def t182532 : CertTree := (.branch false t199784 [(2,t199785),(3,t199786),(8,t199787)])
theorem t182532_ok : checkTreeNode 12 85 13 [3,1,0,0,6,5,7,9,0,8,2] [] [] t182532 = true := by
  dsimp only [t182532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199784_ok,t199785_ok,t199786_ok,t199787_ok]
  decide +kernel
def t182531 : CertTree := (.branch false t199780 [(2,t199781),(7,t199782),(8,t199783)])
theorem t182531_ok : checkTreeNode 12 85 13 [3,1,0,9,6,5,7,0,0,8,2] [] [] t182531 = true := by
  dsimp only [t182531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199780_ok,t199781_ok,t199782_ok,t199783_ok]
  decide +kernel
def t182530 : CertTree := (.advance 3 5 t199779)
theorem t182530_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,0,12,9,8,2] [] [] t182530 = true := by
  dsimp only [t182530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199779_ok]
  decide +kernel
def t182529 : CertTree := (.conflictDup 5 7 8 10)
theorem t182529_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,12,0,9,8,2] [] [] t182529 = true := by
  decide +kernel
def t182528 : CertTree := (.conflictDup 2 4 8 11)
theorem t182528_ok : checkTreeNode 12 85 13 [3,1,12,7,6,5,0,0,9,8,2] [] [] t182528 = true := by
  decide +kernel
def t182527 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t182527_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,0,0,9,8,2] [12] [] t182527 = true := by
  decide +kernel
def t182526 : CertTree := (.advance 3 5 t199778)
theorem t182526_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,0,9,12,8,2] [] [] t182526 = true := by
  dsimp only [t182526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199778_ok]
  decide +kernel
def t182525 : CertTree := (.dual 9998 [(833,p 0x5cb4a04a4e34618830c2),(4167,p 0x4a52)] [])
theorem t182525_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,12,9,0,8,2] [] [] t182525 = true := by
  decide +kernel
def t182524 : CertTree := (.conflictDup 1 3 3 5)
theorem t182524_ok : checkTreeNode 12 85 13 [3,1,12,7,6,5,0,9,0,8,2] [] [] t182524 = true := by
  decide +kernel
def t182523 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182523_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,0,9,0,8,2] [12] [] t182523 = true := by
  decide +kernel
def t182522 : CertTree := (.advance 3 5 t199777)
theorem t182522_ok : checkTreeNode 12 85 13 [3,1,0,7,6,5,0,8,9,10,2] [] [] t182522 = true := by
  dsimp only [t182522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199777_ok]
  decide +kernel
def t152306 : CertTree := (.branch false t182581 [(2,t182582),(3,t182583),(6,t182584)])
theorem t152306_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,0,10,8,7,2] [] [] t152306 = true := by
  dsimp only [t152306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182581_ok,t182582_ok,t182583_ok,t182584_ok]
  decide +kernel
def t152305 : CertTree := (.branch false t182577 [(2,t182578),(6,t182579),(7,t182580)])
theorem t152305_ok : checkTreeNode 12 85 12 [3,1,0,10,6,5,0,0,8,7,2] [] [] t152305 = true := by
  dsimp only [t152305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182577_ok,t182578_ok,t182579_ok,t182580_ok]
  decide +kernel
def t152304 : CertTree := (.branch false t182573 [(2,t182574),(3,t182575),(6,t182576)])
theorem t152304_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,0,8,10,7,2] [] [] t152304 = true := by
  dsimp only [t152304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182573_ok,t182574_ok,t182575_ok,t182576_ok]
  decide +kernel
def t152303 : CertTree := (.branch false t182569 [(2,t182570),(3,t182571),(8,t182572)])
theorem t152303_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,10,8,0,7,2] [] [] t152303 = true := by
  dsimp only [t152303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182569_ok,t182570_ok,t182571_ok,t182572_ok]
  decide +kernel
def t152302 : CertTree := (.branch false t182565 [(2,t182566),(6,t182567),(8,t182568)])
theorem t152302_ok : checkTreeNode 12 85 12 [3,1,0,10,6,5,0,8,0,7,2] [] [] t152302 = true := by
  dsimp only [t152302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182565_ok,t182566_ok,t182567_ok,t182568_ok]
  decide +kernel
def t152301 : CertTree := (.branch false t182561 [(2,t182562),(3,t182563),(8,t182564)])
theorem t152301_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,8,10,0,7,2] [] [] t152301 = true := by
  dsimp only [t152301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182561_ok,t182562_ok,t182563_ok,t182564_ok]
  decide +kernel
def t152300 : CertTree := (.branch false t182557 [(2,t182558),(7,t182559),(8,t182560)])
theorem t152300_ok : checkTreeNode 12 85 12 [3,1,0,10,6,5,8,0,0,7,2] [] [] t152300 = true := by
  dsimp only [t152300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182557_ok,t182558_ok,t182559_ok,t182560_ok]
  decide +kernel
def t152299 : CertTree := (.branch false t182553 [(2,t182554),(6,t182555),(8,t182556)])
theorem t152299_ok : checkTreeNode 12 85 12 [3,1,0,8,6,5,0,10,0,7,2] [] [] t152299 = true := by
  dsimp only [t152299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182553_ok,t182554_ok,t182555_ok,t182556_ok]
  decide +kernel
def t152298 : CertTree := (.branch false t182549 [(2,t182550),(7,t182551),(8,t182552)])
theorem t152298_ok : checkTreeNode 12 85 12 [3,1,0,8,6,5,10,0,0,7,2] [] [] t152298 = true := by
  dsimp only [t152298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182549_ok,t182550_ok,t182551_ok,t182552_ok]
  decide +kernel
def t152297 : CertTree := (.branch false t182545 [(2,t182546),(3,t182547),(6,t182548)])
theorem t152297_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,0,9,7,8,2] [] [] t152297 = true := by
  dsimp only [t152297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182545_ok,t182546_ok,t182547_ok,t182548_ok]
  decide +kernel
def t152296 : CertTree := (.branch false t182541 [(2,t182542),(3,t182543),(6,t182544)])
theorem t152296_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,0,7,9,8,2] [] [] t152296 = true := by
  dsimp only [t152296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182541_ok,t182542_ok,t182543_ok,t182544_ok]
  decide +kernel
def t152295 : CertTree := (.branch false t182537 [(2,t182538),(3,t182539),(8,t182540)])
theorem t152295_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,9,7,0,8,2] [] [] t152295 = true := by
  dsimp only [t152295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182537_ok,t182538_ok,t182539_ok,t182540_ok]
  decide +kernel
def t152294 : CertTree := (.branch false t182533 [(2,t182534),(6,t182535),(8,t182536)])
theorem t152294_ok : checkTreeNode 12 85 12 [3,1,0,9,6,5,0,7,0,8,2] [] [] t152294 = true := by
  dsimp only [t152294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182533_ok,t182534_ok,t182535_ok,t182536_ok]
  decide +kernel
def t152293 : CertTree := (.advance 5 7 t182532)
theorem t152293_ok : checkTreeNode 12 85 12 [3,1,0,0,6,5,7,9,0,8,2] [] [] t152293 = true := by
  dsimp only [t152293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182532_ok]
  decide +kernel
def t152292 : CertTree := (.advance 5 7 t182531)
theorem t152292_ok : checkTreeNode 12 85 12 [3,1,0,9,6,5,7,0,0,8,2] [] [] t152292 = true := by
  dsimp only [t152292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182531_ok]
  decide +kernel
def t152291 : CertTree := (.branch false t182527 [(2,t182528),(6,t182529),(7,t182530)])
theorem t152291_ok : checkTreeNode 12 85 12 [3,1,0,7,6,5,0,0,9,8,2] [] [] t152291 = true := by
  dsimp only [t152291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182527_ok,t182528_ok,t182529_ok,t182530_ok]
  decide +kernel
def t152290 : CertTree := (.branch false t182523 [(2,t182524),(6,t182525),(8,t182526)])
theorem t152290_ok : checkTreeNode 12 85 12 [3,1,0,7,6,5,0,9,0,8,2] [] [] t152290 = true := by
  dsimp only [t152290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182523_ok,t182524_ok,t182525_ok,t182526_ok]
  decide +kernel
def t152289 : CertTree := (.advance 9 11 t182522)
theorem t152289_ok : checkTreeNode 12 85 12 [3,1,0,7,6,5,0,8,9,10,2] [] [] t152289 = true := by
  dsimp only [t152289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182522_ok]
  decide +kernel
def t112629 : CertTree := (.advance 4 6 t152306)
theorem t112629_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,10,8,7,2] [] [] t112629 = true := by
  dsimp only [t112629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152306_ok]
  decide +kernel
def t112628 : CertTree := (.conflictDup 5 7 8 10)
theorem t112628_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,10,0,8,7,2] [] [] t112628 = true := by
  decide +kernel
def t112627 : CertTree := (.advance 4 6 t152305)
theorem t112627_ok : checkTreeNode 12 85 11 [3,1,0,10,6,5,0,0,8,7,2] [] [] t112627 = true := by
  dsimp only [t112627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152305_ok]
  decide +kernel
def t112626 : CertTree := (.conflictDup 1 3 4 6)
theorem t112626_ok : checkTreeNode 12 85 11 [3,1,10,0,6,5,0,0,8,7,2] [] [] t112626 = true := by
  decide +kernel
def t112625 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112625_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,0,8,7,2] [10] [] t112625 = true := by
  decide +kernel
def t112624 : CertTree := (.advance 4 6 t152304)
theorem t112624_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,8,10,7,2] [] [] t112624 = true := by
  dsimp only [t112624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152304_ok]
  decide +kernel
def t112623 : CertTree := (.advance 4 6 t152303)
theorem t112623_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,10,8,0,7,2] [] [] t112623 = true := by
  dsimp only [t112623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152303_ok]
  decide +kernel
def t112622 : CertTree := (.advance 4 6 t152302)
theorem t112622_ok : checkTreeNode 12 85 11 [3,1,0,10,6,5,0,8,0,7,2] [] [] t112622 = true := by
  dsimp only [t112622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152302_ok]
  decide +kernel
def t112621 : CertTree := (.conflictDup 1 3 4 6)
theorem t112621_ok : checkTreeNode 12 85 11 [3,1,10,0,6,5,0,8,0,7,2] [] [] t112621 = true := by
  decide +kernel
def t112620 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112620_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,8,0,7,2] [10] [] t112620 = true := by
  decide +kernel
def t112619 : CertTree := (.conflictDup 4 7 8 11)
theorem t112619_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,8,0,10,7,2] [] [] t112619 = true := by
  decide +kernel
def t112618 : CertTree := (.advance 4 6 t152301)
theorem t112618_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,8,10,0,7,2] [] [] t112618 = true := by
  dsimp only [t112618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152301_ok]
  decide +kernel
def t112617 : CertTree := (.advance 4 6 t152300)
theorem t112617_ok : checkTreeNode 12 85 11 [3,1,0,10,6,5,8,0,0,7,2] [] [] t112617 = true := by
  dsimp only [t112617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152300_ok]
  decide +kernel
def t112616 : CertTree := (.conflictDup 1 3 4 6)
theorem t112616_ok : checkTreeNode 12 85 11 [3,1,10,0,6,5,8,0,0,7,2] [] [] t112616 = true := by
  decide +kernel
def t112615 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112615_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,8,0,0,7,2] [10] [] t112615 = true := by
  decide +kernel
def t112614 : CertTree := (.conflictDup 3 6 8 11)
theorem t112614_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,0,10,7,2] [] [] t112614 = true := by
  decide +kernel
def t112613 : CertTree := (.advance 4 6 t152299)
theorem t112613_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,10,0,7,2] [] [] t112613 = true := by
  dsimp only [t112613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152299_ok]
  decide +kernel
def t112612 : CertTree := (.advance 4 6 t152298)
theorem t112612_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,10,0,0,7,2] [] [] t112612 = true := by
  dsimp only [t112612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152298_ok]
  decide +kernel
def t112611 : CertTree := (.conflictDup 1 3 4 6)
theorem t112611_ok : checkTreeNode 12 85 11 [3,1,10,8,6,5,0,0,0,7,2] [] [] t112611 = true := by
  decide +kernel
def t112610 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112610_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,0,0,7,2] [10] [] t112610 = true := by
  decide +kernel
def t112609 : CertTree := (.advance 4 6 t152297)
theorem t112609_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,9,7,8,2] [] [] t112609 = true := by
  dsimp only [t112609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152297_ok]
  decide +kernel
def t112608 : CertTree := (.conflictDup 4 7 8 11)
theorem t112608_ok : checkTreeNode 12 85 11 [3,1,0,9,6,5,8,0,7,10,2] [] [] t112608 = true := by
  decide +kernel
def t112607 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112607_ok : checkTreeNode 12 85 11 [3,1,0,9,6,5,8,10,7,0,2] [] [] t112607 = true := by
  decide +kernel
def t112606 : CertTree := (.conflictDup 2 4 4 7)
theorem t112606_ok : checkTreeNode 12 85 11 [3,1,10,9,6,5,8,0,7,0,2] [] [] t112606 = true := by
  decide +kernel
def t112605 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112605_ok : checkTreeNode 12 85 11 [3,1,0,9,6,5,8,0,7,0,2] [10] [] t112605 = true := by
  decide +kernel
def t112604 : CertTree := (.conflictDup 3 6 8 11)
theorem t112604_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,9,7,10,2] [] [] t112604 = true := by
  decide +kernel
def t112603 : CertTree := (.conflictDup 3 6 6 8)
theorem t112603_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,10,9,7,0,2] [] [] t112603 = true := by
  decide +kernel
def t112602 : CertTree := (.conflictDup 1 3 4 6)
theorem t112602_ok : checkTreeNode 12 85 11 [3,1,10,8,6,5,0,9,7,0,2] [] [] t112602 = true := by
  decide +kernel
def t112601 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112601_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,9,7,0,2] [10] [] t112601 = true := by
  decide +kernel
def t112600 : CertTree := (.advance 4 6 t152296)
theorem t112600_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,0,7,9,8,2] [] [] t112600 = true := by
  dsimp only [t112600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152296_ok]
  decide +kernel
def t112599 : CertTree := (.advance 4 6 t152295)
theorem t112599_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,9,7,0,8,2] [] [] t112599 = true := by
  dsimp only [t112599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152295_ok]
  decide +kernel
def t112598 : CertTree := (.advance 4 6 t152294)
theorem t112598_ok : checkTreeNode 12 85 11 [3,1,0,9,6,5,0,7,0,8,2] [] [] t112598 = true := by
  dsimp only [t112598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152294_ok]
  decide +kernel
def t112597 : CertTree := (.conflictDup 3 6 8 10)
theorem t112597_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,7,9,10,2] [] [] t112597 = true := by
  decide +kernel
def t112596 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112596_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,10,7,9,0,2] [] [] t112596 = true := by
  decide +kernel
def t112595 : CertTree := (.conflictDup 1 3 4 6)
theorem t112595_ok : checkTreeNode 12 85 11 [3,1,10,8,6,5,0,7,9,0,2] [] [] t112595 = true := by
  decide +kernel
def t112594 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112594_ok : checkTreeNode 12 85 11 [3,1,0,8,6,5,0,7,9,0,2] [10] [] t112594 = true := by
  decide +kernel
def t112593 : CertTree := (.advance 4 6 t152293)
theorem t112593_ok : checkTreeNode 12 85 11 [3,1,0,0,6,5,7,9,0,8,2] [] [] t112593 = true := by
  dsimp only [t112593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152293_ok]
  decide +kernel
def t112592 : CertTree := (.advance 4 6 t152292)
theorem t112592_ok : checkTreeNode 12 85 11 [3,1,0,9,6,5,7,0,0,8,2] [] [] t112592 = true := by
  dsimp only [t112592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152292_ok]
  decide +kernel
def t112591 : CertTree := (.advance 4 6 t152291)
theorem t112591_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,0,9,8,2] [] [] t112591 = true := by
  dsimp only [t112591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152291_ok]
  decide +kernel
def t112590 : CertTree := (.advance 4 6 t152290)
theorem t112590_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,9,0,8,2] [] [] t112590 = true := by
  dsimp only [t112590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152290_ok]
  decide +kernel
def t112589 : CertTree := (.conflictDup 3 6 8 10)
theorem t112589_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,9,8,10,2] [] [] t112589 = true := by
  decide +kernel
def t112588 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112588_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,10,9,8,0,2] [] [] t112588 = true := by
  decide +kernel
def t112587 : CertTree := (.conflictDup 2 4 7 9)
theorem t112587_ok : checkTreeNode 12 85 11 [3,1,10,7,6,5,0,9,8,0,2] [] [] t112587 = true := by
  decide +kernel
def t112586 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112586_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,9,8,0,2] [10] [] t112586 = true := by
  decide +kernel
def t112585 : CertTree := (.conflictDup 4 7 8 11)
theorem t112585_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,9,0,8,10,2] [] [] t112585 = true := by
  decide +kernel
def t112584 : CertTree := (.conflictDup 3 6 7 9)
theorem t112584_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,9,10,8,0,2] [] [] t112584 = true := by
  decide +kernel
def t112583 : CertTree := (.conflictDup 0 3 5 7)
theorem t112583_ok : checkTreeNode 12 85 11 [3,1,10,7,6,5,9,0,8,0,2] [] [] t112583 = true := by
  decide +kernel
def t112582 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112582_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,9,0,8,0,2] [10] [] t112582 = true := by
  decide +kernel
def t112581 : CertTree := (.advance 4 6 t152289)
theorem t112581_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,8,9,10,2] [] [] t112581 = true := by
  dsimp only [t112581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152289_ok]
  decide +kernel
def t112580 : CertTree := (.conflictDup 3 6 6 8)
theorem t112580_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,10,8,9,0,2] [] [] t112580 = true := by
  decide +kernel
def t112579 : CertTree := (.conflictDup 2 4 7 9)
theorem t112579_ok : checkTreeNode 12 85 11 [3,1,10,7,6,5,0,8,9,0,2] [] [] t112579 = true := by
  decide +kernel
def t112578 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112578_ok : checkTreeNode 12 85 11 [3,1,0,7,6,5,0,8,9,0,2] [10] [] t112578 = true := by
  decide +kernel
def t73994 : CertTree := (.branch false t112625 [(2,t112626),(3,t112627),(6,t112628),(7,t112629)])
theorem t73994_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,0,8,7,2] [] [] t73994 = true := by
  dsimp only [t73994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112625_ok,t112626_ok,t112627_ok,t112628_ok,t112629_ok]
  decide +kernel
def t73993 : CertTree := (.branch false t112620 [(2,t112621),(3,t112622),(6,t112623),(8,t112624)])
theorem t73993_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,8,0,7,2] [] [] t73993 = true := by
  dsimp only [t73993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112620_ok,t112621_ok,t112622_ok,t112623_ok,t112624_ok]
  decide +kernel
def t73992 : CertTree := (.branch false t112615 [(2,t112616),(3,t112617),(7,t112618),(8,t112619)])
theorem t73992_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,0,0,7,2] [] [] t73992 = true := by
  dsimp only [t73992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112615_ok,t112616_ok,t112617_ok,t112618_ok,t112619_ok]
  decide +kernel
def t73991 : CertTree := (.branch false t112610 [(2,t112611),(6,t112612),(7,t112613),(8,t112614)])
theorem t73991_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,0,0,7,2] [] [] t73991 = true := by
  dsimp only [t73991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112610_ok,t112611_ok,t112612_ok,t112613_ok,t112614_ok]
  decide +kernel
def t73990 : CertTree := (.advance 9 11 t112609)
theorem t73990_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,9,7,8,2] [] [] t73990 = true := by
  dsimp only [t73990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112609_ok]
  decide +kernel
def t73989 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t73989_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,9,0,7,8,2] [] [] t73989 = true := by
  decide +kernel
def t73988 : CertTree := (.conflictDup 3 5 8 10)
theorem t73988_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,0,0,7,8,2] [] [] t73988 = true := by
  decide +kernel
def t73987 : CertTree := (.conflictDup 1 3 9 11)
theorem t73987_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,0,0,7,8,2] [] [] t73987 = true := by
  decide +kernel
def t73986 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73986_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,0,7,8,2] [9] [] t73986 = true := by
  decide +kernel
def t73985 : CertTree := (.conflictDup 4 6 9 11)
theorem t73985_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,8,7,9,2] [] [] t73985 = true := by
  decide +kernel
def t73984 : CertTree := (.dual 10000 [(417,p 0x2e5a922d4816a38f34518828c2),(416,p 0x2e5a922d4816a38f2c518820c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t73984_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,9,8,7,0,2] [] [] t73984 = true := by
  decide +kernel
def t73983 : CertTree := (.conflictDup 3 5 7 9)
theorem t73983_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,0,8,7,0,2] [] [] t73983 = true := by
  decide +kernel
def t73982 : CertTree := (.dual 10005 [(556,p 0xb96a48b520b92730939478c41862083102),(2777,p 0x16a50739c2108),(556,p 0x39ce)] [])
theorem t73982_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,0,8,7,0,2] [] [] t73982 = true := by
  decide +kernel
def t73981 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73981_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,8,7,0,2] [9] [] t73981 = true := by
  decide +kernel
def t73980 : CertTree := (.conflictDup 4 6 9 11)
theorem t73980_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,0,7,9,2] [] [] t73980 = true := by
  decide +kernel
def t73979 : CertTree := (.dual 10000 [(417,p 0x2e5a922d4816a38f34518828c2),(416,p 0x2e5a922d4816a38f2c518820c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t73979_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,9,7,0,2] [] [] t73979 = true := by
  decide +kernel
def t73978 : CertTree := (.branch false t112605 [(2,t112606),(7,t112607),(9,t112608)])
theorem t73978_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,8,0,7,0,2] [] [] t73978 = true := by
  dsimp only [t73978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112605_ok,t112606_ok,t112607_ok,t112608_ok]
  decide +kernel
def t73977 : CertTree := (.conflictDup 0 3 5 7)
theorem t73977_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,8,0,7,0,2] [] [] t73977 = true := by
  decide +kernel
def t73976 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73976_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,0,7,0,2] [9] [] t73976 = true := by
  decide +kernel
def t73975 : CertTree := (.conflictDup 4 6 9 11)
theorem t73975_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,0,7,9,2] [] [] t73975 = true := by
  decide +kernel
def t73974 : CertTree := (.branch false t112601 [(2,t112602),(6,t112603),(9,t112604)])
theorem t73974_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,9,7,0,2] [] [] t73974 = true := by
  dsimp only [t73974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112601_ok,t112602_ok,t112603_ok,t112604_ok]
  decide +kernel
def t73973 : CertTree := (.conflictDup 3 5 5 7)
theorem t73973_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,9,0,7,0,2] [] [] t73973 = true := by
  decide +kernel
def t73972 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t73972_ok : checkTreeNode 12 85 10 [3,1,9,8,6,5,0,0,7,0,2] [] [] t73972 = true := by
  decide +kernel
def t73971 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73971_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,0,7,0,2] [9] [] t73971 = true := by
  decide +kernel
def t73970 : CertTree := (.advance 9 11 t112600)
theorem t73970_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,7,9,8,2] [] [] t73970 = true := by
  dsimp only [t73970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112600_ok]
  decide +kernel
def t73969 : CertTree := (.advance 9 11 t112599)
theorem t73969_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,9,7,0,8,2] [] [] t73969 = true := by
  dsimp only [t73969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112599_ok]
  decide +kernel
def t73968 : CertTree := (.advance 9 11 t112598)
theorem t73968_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,0,7,0,8,2] [] [] t73968 = true := by
  dsimp only [t73968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112598_ok]
  decide +kernel
def t73967 : CertTree := (.conflictDup 1 3 9 11)
theorem t73967_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,0,7,0,8,2] [] [] t73967 = true := by
  decide +kernel
def t73966 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73966_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,7,0,8,2] [9] [] t73966 = true := by
  decide +kernel
def t73965 : CertTree := (.conflictDup 4 6 9 11)
theorem t73965_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,7,8,9,2] [] [] t73965 = true := by
  decide +kernel
def t73964 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73964_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,9,7,8,0,2] [] [] t73964 = true := by
  decide +kernel
def t73963 : CertTree := (.conflictDup 3 5 7 9)
theorem t73963_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,0,7,8,0,2] [] [] t73963 = true := by
  decide +kernel
def t73962 : CertTree := (.dual 10005 [(556,p 0xb96a48b520b92730939478c41862083102),(2777,p 0x16a50739c2108),(556,p 0x39ce)] [])
theorem t73962_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,0,7,8,0,2] [] [] t73962 = true := by
  decide +kernel
def t73961 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73961_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,0,7,8,0,2] [9] [] t73961 = true := by
  decide +kernel
def t73960 : CertTree := (.conflictDup 4 6 9 11)
theorem t73960_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,7,0,9,2] [] [] t73960 = true := by
  decide +kernel
def t73959 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73959_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,7,9,0,2] [] [] t73959 = true := by
  decide +kernel
def t73958 : CertTree := (.conflictDup 3 5 6 8)
theorem t73958_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,8,7,0,0,2] [] [] t73958 = true := by
  decide +kernel
def t73957 : CertTree := (.conflictDup 0 3 5 7)
theorem t73957_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,8,7,0,0,2] [] [] t73957 = true := by
  decide +kernel
def t73956 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73956_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,8,7,0,0,2] [9] [] t73956 = true := by
  decide +kernel
def t73955 : CertTree := (.conflictDup 4 6 9 11)
theorem t73955_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,7,0,9,2] [] [] t73955 = true := by
  decide +kernel
def t73954 : CertTree := (.branch false t112594 [(2,t112595),(6,t112596),(9,t112597)])
theorem t73954_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,7,9,0,2] [] [] t73954 = true := by
  dsimp only [t73954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112594_ok,t112595_ok,t112596_ok,t112597_ok]
  decide +kernel
def t73953 : CertTree := (.conflictDup 3 5 5 7)
theorem t73953_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,9,7,0,0,2] [] [] t73953 = true := by
  decide +kernel
def t73952 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t73952_ok : checkTreeNode 12 85 10 [3,1,9,8,6,5,0,7,0,0,2] [] [] t73952 = true := by
  decide +kernel
def t73951 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73951_ok : checkTreeNode 12 85 10 [3,1,0,8,6,5,0,7,0,0,2] [9] [] t73951 = true := by
  decide +kernel
def t73950 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t73950_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,0,9,8,2] [] [] t73950 = true := by
  decide +kernel
def t73949 : CertTree := (.advance 9 11 t112593)
theorem t73949_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,9,0,8,2] [] [] t73949 = true := by
  dsimp only [t73949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112593_ok]
  decide +kernel
def t73948 : CertTree := (.advance 9 11 t112592)
theorem t73948_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,7,0,0,8,2] [] [] t73948 = true := by
  dsimp only [t73948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112592_ok]
  decide +kernel
def t73947 : CertTree := (.conflictDup 1 3 9 11)
theorem t73947_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,7,0,0,8,2] [] [] t73947 = true := by
  decide +kernel
def t73946 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t73946_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,0,0,8,2] [9] [] t73946 = true := by
  decide +kernel
def t73945 : CertTree := (.conflictDup 4 6 9 11)
theorem t73945_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,0,8,9,2] [] [] t73945 = true := by
  decide +kernel
def t73944 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73944_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,9,8,0,2] [] [] t73944 = true := by
  decide +kernel
def t73943 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t73943_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,7,0,8,0,2] [] [] t73943 = true := by
  decide +kernel
def t73942 : CertTree := (.dual 5000 [(357,p 0xb96a493250710830841468a41852082902),(1786,p 0x16a5084202108)] [])
theorem t73942_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,7,0,8,0,2] [] [] t73942 = true := by
  decide +kernel
def t73941 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73941_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,0,8,0,2] [9] [] t73941 = true := by
  decide +kernel
def t73940 : CertTree := (.conflictDup 4 6 9 11)
theorem t73940_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,8,0,9,2] [] [] t73940 = true := by
  decide +kernel
def t73939 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73939_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,8,9,0,2] [] [] t73939 = true := by
  decide +kernel
def t73938 : CertTree := (.conflictDup 3 5 6 8)
theorem t73938_ok : checkTreeNode 12 85 10 [3,1,0,9,6,5,7,8,0,0,2] [] [] t73938 = true := by
  decide +kernel
def t73937 : CertTree := (.dual 5000 [(357,p 0x2eb92940949c68a41852082902),(1786,p 0x5c94a42108)] [])
theorem t73937_ok : checkTreeNode 12 85 10 [3,1,9,0,6,5,7,8,0,0,2] [] [] t73937 = true := by
  decide +kernel
def t73936 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73936_ok : checkTreeNode 12 85 10 [3,1,0,0,6,5,7,8,0,0,2] [9] [] t73936 = true := by
  decide +kernel
def t73935 : CertTree := (.advance 9 11 t112591)
theorem t73935_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,0,9,8,2] [] [] t73935 = true := by
  dsimp only [t73935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112591_ok]
  decide +kernel
def t73934 : CertTree := (.advance 9 11 t112590)
theorem t73934_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,9,0,8,2] [] [] t73934 = true := by
  dsimp only [t73934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112590_ok]
  decide +kernel
def t73933 : CertTree := (.dual 8 [(1,p 0x174c841c420c2c518820c2),(4,p 0x264210)] [])
theorem t73933_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,9,0,0,8,2] [] [] t73933 = true := by
  decide +kernel
def t73932 : CertTree := (.conflictDup 1 3 9 11)
theorem t73932_ok : checkTreeNode 12 85 10 [3,1,9,7,6,5,0,0,0,8,2] [] [] t73932 = true := by
  decide +kernel
def t73931 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t73931_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,0,0,8,2] [9] [] t73931 = true := by
  decide +kernel
def t73930 : CertTree := (.conflictDup 4 6 9 11)
theorem t73930_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,0,8,9,2] [] [] t73930 = true := by
  decide +kernel
def t73929 : CertTree := (.branch false t112586 [(2,t112587),(6,t112588),(9,t112589)])
theorem t73929_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,9,8,0,2] [] [] t73929 = true := by
  dsimp only [t73929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112586_ok,t112587_ok,t112588_ok,t112589_ok]
  decide +kernel
def t73928 : CertTree := (.branch false t112582 [(2,t112583),(7,t112584),(9,t112585)])
theorem t73928_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,9,0,8,0,2] [] [] t73928 = true := by
  dsimp only [t73928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112582_ok,t112583_ok,t112584_ok,t112585_ok]
  decide +kernel
def t73927 : CertTree := (.conflictDup 0 3 3 5)
theorem t73927_ok : checkTreeNode 12 85 10 [3,1,9,7,6,5,0,0,8,0,2] [] [] t73927 = true := by
  decide +kernel
def t73926 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73926_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,0,8,0,2] [9] [] t73926 = true := by
  decide +kernel
def t73925 : CertTree := (.conflictDup 4 6 9 11)
theorem t73925_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,8,0,9,2] [] [] t73925 = true := by
  decide +kernel
def t73924 : CertTree := (.branch false t112578 [(2,t112579),(6,t112580),(9,t112581)])
theorem t73924_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,8,9,0,2] [] [] t73924 = true := by
  dsimp only [t73924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112578_ok,t112579_ok,t112580_ok,t112581_ok]
  decide +kernel
def t73923 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t73923_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,9,8,0,0,2] [] [] t73923 = true := by
  decide +kernel
def t73922 : CertTree := (.conflictDup 0 3 3 5)
theorem t73922_ok : checkTreeNode 12 85 10 [3,1,9,7,6,5,0,8,0,0,2] [] [] t73922 = true := by
  decide +kernel
def t73921 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73921_ok : checkTreeNode 12 85 10 [3,1,0,7,6,5,0,8,0,0,2] [9] [] t73921 = true := by
  decide +kernel
def t39860 : CertTree := (.advance 9 11 t73994)
theorem t39860_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,0,8,7,2] [] [] t39860 = true := by
  dsimp only [t39860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73994_ok]
  decide +kernel
def t39859 : CertTree := (.advance 9 11 t73993)
theorem t39859_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,8,0,7,2] [] [] t39859 = true := by
  dsimp only [t39859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73993_ok]
  decide +kernel
def t39858 : CertTree := (.advance 9 11 t73992)
theorem t39858_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,8,0,0,7,2] [] [] t39858 = true := by
  dsimp only [t39858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73992_ok]
  decide +kernel
def t39857 : CertTree := (.advance 9 11 t73991)
theorem t39857_ok : checkTreeNode 12 85 9 [3,1,0,8,6,5,0,0,0,7,2] [] [] t39857 = true := by
  dsimp only [t39857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73991_ok]
  decide +kernel
def t39856 : CertTree := (.conflictDup 1 3 9 11)
theorem t39856_ok : checkTreeNode 12 85 9 [3,1,8,0,6,5,0,0,0,7,2] [] [] t39856 = true := by
  decide +kernel
def t39855 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t39855_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,0,0,7,2] [8] [] t39855 = true := by
  decide +kernel
def t39854 : CertTree := (.branch false t73986 [(2,t73987),(3,t73988),(6,t73989),(7,t73990)])
theorem t39854_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,0,7,8,2] [] [] t39854 = true := by
  dsimp only [t39854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73986_ok,t73987_ok,t73988_ok,t73989_ok,t73990_ok]
  decide +kernel
def t39853 : CertTree := (.branch false t73981 [(2,t73982),(3,t73983),(6,t73984),(9,t73985)])
theorem t39853_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,8,7,0,2] [] [] t39853 = true := by
  dsimp only [t39853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73981_ok,t73982_ok,t73983_ok,t73984_ok,t73985_ok]
  decide +kernel
def t39852 : CertTree := (.branch false t73976 [(2,t73977),(3,t73978),(7,t73979),(9,t73980)])
theorem t39852_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,8,0,7,0,2] [] [] t39852 = true := by
  dsimp only [t39852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73976_ok,t73977_ok,t73978_ok,t73979_ok,t73980_ok]
  decide +kernel
def t39851 : CertTree := (.branch false t73971 [(2,t73972),(6,t73973),(7,t73974),(9,t73975)])
theorem t39851_ok : checkTreeNode 12 85 9 [3,1,0,8,6,5,0,0,7,0,2] [] [] t39851 = true := by
  dsimp only [t39851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73971_ok,t73972_ok,t73973_ok,t73974_ok,t73975_ok]
  decide +kernel
def t39850 : CertTree := (.dual 20 [(1,p 0x172d492e992730939478c41862083102),(7,p 0x5a9444739c2108),(3,p 0x2239ce)] [])
theorem t39850_ok : checkTreeNode 12 85 9 [3,1,8,0,6,5,0,0,7,0,2] [] [] t39850 = true := by
  decide +kernel
def t39849 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t39849_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,0,7,0,2] [8] [] t39849 = true := by
  decide +kernel
def t39848 : CertTree := (.branch false t73966 [(2,t73967),(3,t73968),(6,t73969),(8,t73970)])
theorem t39848_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,7,0,8,2] [] [] t39848 = true := by
  dsimp only [t39848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73966_ok,t73967_ok,t73968_ok,t73969_ok,t73970_ok]
  decide +kernel
def t39847 : CertTree := (.branch false t73961 [(2,t73962),(3,t73963),(6,t73964),(9,t73965)])
theorem t39847_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,7,8,0,2] [] [] t39847 = true := by
  dsimp only [t39847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73961_ok,t73962_ok,t73963_ok,t73964_ok,t73965_ok]
  decide +kernel
def t39846 : CertTree := (.branch false t73956 [(2,t73957),(3,t73958),(8,t73959),(9,t73960)])
theorem t39846_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,8,7,0,0,2] [] [] t39846 = true := by
  dsimp only [t39846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73956_ok,t73957_ok,t73958_ok,t73959_ok,t73960_ok]
  decide +kernel
def t39845 : CertTree := (.branch false t73951 [(2,t73952),(6,t73953),(8,t73954),(9,t73955)])
theorem t39845_ok : checkTreeNode 12 85 9 [3,1,0,8,6,5,0,7,0,0,2] [] [] t39845 = true := by
  dsimp only [t39845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73951_ok,t73952_ok,t73953_ok,t73954_ok,t73955_ok]
  decide +kernel
def t39844 : CertTree := (.dual 25 [(1,p 0x175cb4a0b94730939478c41862083102),(1,p 0x175cb4a0990730839468c41862083102),(5,p 0x5c94a439ce)] [])
theorem t39844_ok : checkTreeNode 12 85 9 [3,1,8,0,6,5,0,7,0,0,2] [] [] t39844 = true := by
  decide +kernel
def t39843 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39843_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,0,7,0,0,2] [8] [] t39843 = true := by
  decide +kernel
def t39842 : CertTree := (.branch false t73946 [(2,t73947),(3,t73948),(7,t73949),(8,t73950)])
theorem t39842_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,7,0,0,8,2] [] [] t39842 = true := by
  dsimp only [t39842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73946_ok,t73947_ok,t73948_ok,t73949_ok,t73950_ok]
  decide +kernel
def t39841 : CertTree := (.branch false t73941 [(2,t73942),(3,t73943),(7,t73944),(9,t73945)])
theorem t39841_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,7,0,8,0,2] [] [] t39841 = true := by
  dsimp only [t39841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73941_ok,t73942_ok,t73943_ok,t73944_ok,t73945_ok]
  decide +kernel
def t39840 : CertTree := (.branch false t73936 [(2,t73937),(3,t73938),(8,t73939),(9,t73940)])
theorem t39840_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,7,8,0,0,2] [] [] t39840 = true := by
  dsimp only [t39840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73936_ok,t73937_ok,t73938_ok,t73939_ok,t73940_ok]
  decide +kernel
def t39839 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t39839_ok : checkTreeNode 12 85 9 [3,1,0,8,6,5,7,0,0,0,2] [] [] t39839 = true := by
  decide +kernel
def t39838 : CertTree := (.conflictDup 0 3 5 7)
theorem t39838_ok : checkTreeNode 12 85 9 [3,1,8,0,6,5,7,0,0,0,2] [] [] t39838 = true := by
  decide +kernel
def t39837 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t39837_ok : checkTreeNode 12 85 9 [3,1,0,0,6,5,7,0,0,0,2] [8] [] t39837 = true := by
  decide +kernel
def t39836 : CertTree := (.branch false t73931 [(2,t73932),(6,t73933),(7,t73934),(8,t73935)])
theorem t39836_ok : checkTreeNode 12 85 9 [3,1,0,7,6,5,0,0,0,8,2] [] [] t39836 = true := by
  dsimp only [t39836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73931_ok,t73932_ok,t73933_ok,t73934_ok,t73935_ok]
  decide +kernel
def t39835 : CertTree := (.branch false t73926 [(2,t73927),(6,t73928),(7,t73929),(9,t73930)])
theorem t39835_ok : checkTreeNode 12 85 9 [3,1,0,7,6,5,0,0,8,0,2] [] [] t39835 = true := by
  dsimp only [t39835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73926_ok,t73927_ok,t73928_ok,t73929_ok,t73930_ok]
  decide +kernel
def t39834 : CertTree := (.branch false t73921 [(2,t73922),(6,t73923),(8,t73924),(9,t73925)])
theorem t39834_ok : checkTreeNode 12 85 9 [3,1,0,7,6,5,0,8,0,0,2] [] [] t39834 = true := by
  dsimp only [t39834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73921_ok,t73922_ok,t73923_ok,t73924_ok,t73925_ok]
  decide +kernel
def t39833 : CertTree := (.conflictDup 3 5 5 7)
theorem t39833_ok : checkTreeNode 12 85 9 [3,1,0,7,6,5,8,0,0,0,2] [] [] t39833 = true := by
  decide +kernel
def t39832 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c8),(1,p 0x175d74c839839ca),(2,p 0x175d744839839ca),(3,p 0xbae8a239cc),(1,p 0x2d4a2239ce)] [])
theorem t39832_ok : checkTreeNode 12 85 9 [3,1,8,7,6,5,0,0,0,0,2] [] [] t39832 = true := by
  decide +kernel
def t39831 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t39831_ok : checkTreeNode 12 85 9 [3,1,0,7,6,5,0,0,0,0,2] [8] [] t39831 = true := by
  decide +kernel
def t19706 : CertTree := (.branch false t39855 [(2,t39856),(3,t39857),(6,t39858),(7,t39859),(8,t39860)])
theorem t19706_ok : checkTreeNode 12 85 8 [3,1,0,0,6,5,0,0,0,7,2] [] [] t19706 = true := by
  dsimp only [t19706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39855_ok,t39856_ok,t39857_ok,t39858_ok,t39859_ok,t39860_ok]
  decide +kernel
def t19705 : CertTree := (.branch false t39849 [(2,t39850),(3,t39851),(6,t39852),(7,t39853),(9,t39854)])
theorem t19705_ok : checkTreeNode 12 85 8 [3,1,0,0,6,5,0,0,7,0,2] [] [] t19705 = true := by
  dsimp only [t19705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39849_ok,t39850_ok,t39851_ok,t39852_ok,t39853_ok,t39854_ok]
  decide +kernel
def t19704 : CertTree := (.branch false t39843 [(2,t39844),(3,t39845),(6,t39846),(8,t39847),(9,t39848)])
theorem t19704_ok : checkTreeNode 12 85 8 [3,1,0,0,6,5,0,7,0,0,2] [] [] t19704 = true := by
  dsimp only [t19704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39843_ok,t39844_ok,t39845_ok,t39846_ok,t39847_ok,t39848_ok]
  decide +kernel
def t19703 : CertTree := (.branch false t39837 [(2,t39838),(3,t39839),(7,t39840),(8,t39841),(9,t39842)])
theorem t19703_ok : checkTreeNode 12 85 8 [3,1,0,0,6,5,7,0,0,0,2] [] [] t19703 = true := by
  dsimp only [t19703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39837_ok,t39838_ok,t39839_ok,t39840_ok,t39841_ok,t39842_ok]
  decide +kernel
def t19702 : CertTree := (.branch false t39831 [(2,t39832),(6,t39833),(7,t39834),(8,t39835),(9,t39836)])
theorem t19702_ok : checkTreeNode 12 85 8 [3,1,0,7,6,5,0,0,0,0,2] [] [] t19702 = true := by
  dsimp only [t19702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39831_ok,t39832_ok,t39833_ok,t39834_ok,t39835_ok,t39836_ok]
  decide +kernel
def t19701 : CertTree := (.conflictDup 0 3 4 6)
theorem t19701_ok : checkTreeNode 12 85 8 [3,1,7,0,6,5,0,0,0,0,2] [] [] t19701 = true := by
  decide +kernel
def t19700 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19700_ok : checkTreeNode 12 85 8 [3,1,0,0,6,5,0,0,0,0,2] [7] [] t19700 = true := by
  decide +kernel
def t9068 : CertTree := (.branch false t19700 [(2,t19701),(3,t19702),(6,t19703),(7,t19704),(8,t19705),(9,t19706)])
theorem t9068_ok : checkTreeNode 12 85 7 [3,1,0,0,6,5,0,0,0,0,2] [] [] t9068 = true := by
  dsimp only [t9068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19700_ok,t19701_ok,t19702_ok,t19703_ok,t19704_ok,t19705_ok,t19706_ok]
  decide +kernel
end Pure12L85
