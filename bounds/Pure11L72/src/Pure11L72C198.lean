import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229474 : CertTree := (.conflictDup 0 4 7 10)
theorem t229474_ok : checkTreeNode 11 72 17 [5,1,9,8,12,2,11,16,4,3] [] [] t229474 = true := by
  decide +kernel
def t229473 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229473_ok : checkTreeNode 11 72 17 [5,1,9,8,12,2,11,0,4,3] [16] [] t229473 = true := by
  decide +kernel
def t229472 : CertTree := (.conflictDup 0 4 7 10)
theorem t229472_ok : checkTreeNode 11 72 17 [5,1,9,8,11,2,12,16,4,3] [] [] t229472 = true := by
  decide +kernel
def t229471 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229471_ok : checkTreeNode 11 72 17 [5,1,9,8,11,2,12,0,4,3] [16] [] t229471 = true := by
  decide +kernel
def t227635 : CertTree := (.branch false t229473 [(7,t229474)])
theorem t227635_ok : checkTreeNode 11 72 16 [5,1,9,8,12,2,11,0,4,3] [] [] t227635 = true := by
  dsimp only [t227635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229473_ok,t229474_ok]
  decide +kernel
def t227634 : CertTree := (.branch false t229471 [(7,t229472)])
theorem t227634_ok : checkTreeNode 11 72 16 [5,1,9,8,11,2,12,0,4,3] [] [] t227634 = true := by
  dsimp only [t227634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229471_ok,t229472_ok]
  decide +kernel
def t224206 : CertTree := (.conflictDup 1 4 7 10)
theorem t224206_ok : checkTreeNode 11 72 15 [5,1,11,9,13,2,8,14,4,3] [] [] t224206 = true := by
  decide +kernel
def t224205 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t224205_ok : checkTreeNode 11 72 15 [5,1,11,9,13,2,8,0,4,3] [14] [] t224205 = true := by
  decide +kernel
def t224204 : CertTree := (.advance 0 3 t227635)
theorem t224204_ok : checkTreeNode 11 72 15 [5,1,9,8,12,2,11,0,4,3] [] [] t224204 = true := by
  dsimp only [t224204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227635_ok]
  decide +kernel
def t224203 : CertTree := (.advance 0 3 t227634)
theorem t224203_ok : checkTreeNode 11 72 15 [5,1,9,8,11,2,12,0,4,3] [] [] t224203 = true := by
  dsimp only [t224203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227634_ok]
  decide +kernel
def t216212 : CertTree := (.conflictDup 5 7 7 10)
theorem t216212_ok : checkTreeNode 11 72 14 [5,1,0,10,9,2,13,8,4,3] [] [] t216212 = true := by
  decide +kernel
def t216211 : CertTree := (.conflictDup 0 3 3 5)
theorem t216211_ok : checkTreeNode 11 72 14 [5,1,13,10,9,2,0,8,4,3] [] [] t216211 = true := by
  decide +kernel
def t216210 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t216210_ok : checkTreeNode 11 72 14 [5,1,0,10,9,2,0,8,4,3] [13] [] t216210 = true := by
  decide +kernel
def t216209 : CertTree := (.conflictDup 5 7 7 10)
theorem t216209_ok : checkTreeNode 11 72 14 [5,1,10,9,0,2,13,8,4,3] [] [] t216209 = true := by
  decide +kernel
def t216208 : CertTree := (.conflictDup 4 6 7 10)
theorem t216208_ok : checkTreeNode 11 72 14 [5,1,10,9,13,2,0,8,4,3] [] [] t216208 = true := by
  decide +kernel
def t216207 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t216207_ok : checkTreeNode 11 72 14 [5,1,10,9,0,2,0,8,4,3] [13] [] t216207 = true := by
  decide +kernel
def t216206 : CertTree := (.conflictDup 3 5 6 8)
theorem t216206_ok : checkTreeNode 11 72 14 [5,1,0,12,9,2,8,13,4,3] [] [] t216206 = true := by
  decide +kernel
def t216205 : CertTree := (.conflictDup 0 3 4 7)
theorem t216205_ok : checkTreeNode 11 72 14 [5,1,13,12,9,2,8,0,4,3] [] [] t216205 = true := by
  decide +kernel
def t216204 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216204_ok : checkTreeNode 11 72 14 [5,1,0,12,9,2,8,0,4,3] [13] [] t216204 = true := by
  decide +kernel
def t216203 : CertTree := (.conflictDup 2 4 7 10)
theorem t216203_ok : checkTreeNode 11 72 14 [5,1,11,9,0,2,8,13,4,3] [] [] t216203 = true := by
  decide +kernel
def t216202 : CertTree := (.branch false t224205 [(7,t224206)])
theorem t216202_ok : checkTreeNode 11 72 14 [5,1,11,9,13,2,8,0,4,3] [] [] t216202 = true := by
  dsimp only [t216202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224205_ok,t224206_ok]
  decide +kernel
def t216201 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t216201_ok : checkTreeNode 11 72 14 [5,1,11,9,0,2,8,0,4,3] [13] [] t216201 = true := by
  decide +kernel
def t216200 : CertTree := (.conflictDup 3 5 7 10)
theorem t216200_ok : checkTreeNode 11 72 14 [5,1,0,12,8,2,9,13,4,3] [] [] t216200 = true := by
  decide +kernel
def t216199 : CertTree := (.conflictDup 0 3 4 7)
theorem t216199_ok : checkTreeNode 11 72 14 [5,1,13,12,8,2,9,0,4,3] [] [] t216199 = true := by
  decide +kernel
def t216198 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216198_ok : checkTreeNode 11 72 14 [5,1,0,12,8,2,9,0,4,3] [13] [] t216198 = true := by
  decide +kernel
def t216197 : CertTree := (.conflictDup 2 5 6 10)
theorem t216197_ok : checkTreeNode 11 72 14 [5,1,13,9,8,2,12,11,4,3] [] [] t216197 = true := by
  decide +kernel
def t216196 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216196_ok : checkTreeNode 11 72 14 [5,1,0,9,8,2,12,11,4,3] [13] [] t216196 = true := by
  decide +kernel
def t216195 : CertTree := (.conflictDup 3 6 7 10)
theorem t216195_ok : checkTreeNode 11 72 14 [5,1,0,8,10,2,9,13,4,3] [] [] t216195 = true := by
  decide +kernel
def t216194 : CertTree := (.conflictDup 2 4 4 7)
theorem t216194_ok : checkTreeNode 11 72 14 [5,1,13,8,10,2,9,0,4,3] [] [] t216194 = true := by
  decide +kernel
def t216193 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t216193_ok : checkTreeNode 11 72 14 [5,1,0,8,10,2,9,0,4,3] [13] [] t216193 = true := by
  decide +kernel
def t216192 : CertTree := (.conflictDup 3 5 7 9)
theorem t216192_ok : checkTreeNode 11 72 14 [5,1,0,8,9,2,10,13,4,3] [] [] t216192 = true := by
  decide +kernel
def t216191 : CertTree := (.conflictDup 2 4 4 7)
theorem t216191_ok : checkTreeNode 11 72 14 [5,1,13,8,9,2,10,0,4,3] [] [] t216191 = true := by
  decide +kernel
def t216190 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t216190_ok : checkTreeNode 11 72 14 [5,1,0,8,9,2,10,0,4,3] [13] [] t216190 = true := by
  decide +kernel
def t216189 : CertTree := (.advance 4 6 t224204)
theorem t216189_ok : checkTreeNode 11 72 14 [5,1,9,8,12,2,11,0,4,3] [] [] t216189 = true := by
  dsimp only [t216189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224204_ok]
  decide +kernel
def t216188 : CertTree := (.advance 5 7 t224203)
theorem t216188_ok : checkTreeNode 11 72 14 [5,1,9,8,11,2,12,0,4,3] [] [] t216188 = true := by
  dsimp only [t216188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224203_ok]
  decide +kernel
def t199799 : CertTree := (.branch false t216210 [(2,t216211),(6,t216212)])
theorem t199799_ok : checkTreeNode 11 72 13 [5,1,0,10,9,2,0,8,4,3] [] [] t199799 = true := by
  dsimp only [t199799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216210_ok,t216211_ok,t216212_ok]
  decide +kernel
def t199798 : CertTree := (.branch false t216207 [(4,t216208),(6,t216209)])
theorem t199798_ok : checkTreeNode 11 72 13 [5,1,10,9,0,2,0,8,4,3] [] [] t199798 = true := by
  dsimp only [t199798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216207_ok,t216208_ok,t216209_ok]
  decide +kernel
def t199797 : CertTree := (.conflictDup 4 7 7 10)
theorem t199797_ok : checkTreeNode 11 72 13 [5,1,0,0,9,2,8,12,4,3] [] [] t199797 = true := by
  decide +kernel
def t199796 : CertTree := (.branch false t216204 [(2,t216205),(7,t216206)])
theorem t199796_ok : checkTreeNode 11 72 13 [5,1,0,12,9,2,8,0,4,3] [] [] t199796 = true := by
  dsimp only [t199796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216204_ok,t216205_ok,t216206_ok]
  decide +kernel
def t199795 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t199795_ok : checkTreeNode 11 72 13 [5,1,12,0,9,2,8,0,4,3] [] [] t199795 = true := by
  decide +kernel
def t199794 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199794_ok : checkTreeNode 11 72 13 [5,1,0,0,9,2,8,0,4,3] [12] [] t199794 = true := by
  decide +kernel
def t199793 : CertTree := (.conflictDup 3 6 6 9)
theorem t199793_ok : checkTreeNode 11 72 13 [5,1,0,9,12,2,8,11,4,3] [] [] t199793 = true := by
  decide +kernel
def t199792 : CertTree := (.conflictDup 0 3 7 10)
theorem t199792_ok : checkTreeNode 11 72 13 [5,1,12,9,0,2,8,11,4,3] [] [] t199792 = true := by
  decide +kernel
def t199791 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199791_ok : checkTreeNode 11 72 13 [5,1,0,9,0,2,8,11,4,3] [12] [] t199791 = true := by
  decide +kernel
def t199790 : CertTree := (.conflictDup 3 5 6 8)
theorem t199790_ok : checkTreeNode 11 72 13 [5,1,0,9,11,2,8,12,4,3] [] [] t199790 = true := by
  decide +kernel
def t199789 : CertTree := (.conflictDup 2 4 4 7)
theorem t199789_ok : checkTreeNode 11 72 13 [5,1,12,9,11,2,8,0,4,3] [] [] t199789 = true := by
  decide +kernel
def t199788 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t199788_ok : checkTreeNode 11 72 13 [5,1,0,9,11,2,8,0,4,3] [12] [] t199788 = true := by
  decide +kernel
def t199787 : CertTree := (.branch false t216201 [(4,t216202),(7,t216203)])
theorem t199787_ok : checkTreeNode 11 72 13 [5,1,11,9,0,2,8,0,4,3] [] [] t199787 = true := by
  dsimp only [t199787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216201_ok,t216202_ok,t216203_ok]
  decide +kernel
def t199786 : CertTree := (.conflictDup 3 6 6 8)
theorem t199786_ok : checkTreeNode 11 72 13 [5,1,0,11,8,2,12,9,4,3] [] [] t199786 = true := by
  decide +kernel
def t199785 : CertTree := (.conflictDup 1 3 7 9)
theorem t199785_ok : checkTreeNode 11 72 13 [5,1,12,11,8,2,0,9,4,3] [] [] t199785 = true := by
  decide +kernel
def t199784 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t199784_ok : checkTreeNode 11 72 13 [5,1,0,11,8,2,0,9,4,3] [12] [] t199784 = true := by
  decide +kernel
def t199783 : CertTree := (.conflictDup 4 7 7 10)
theorem t199783_ok : checkTreeNode 11 72 13 [5,1,0,0,8,2,9,12,4,3] [] [] t199783 = true := by
  decide +kernel
def t199782 : CertTree := (.branch false t216198 [(2,t216199),(7,t216200)])
theorem t199782_ok : checkTreeNode 11 72 13 [5,1,0,12,8,2,9,0,4,3] [] [] t199782 = true := by
  dsimp only [t199782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216198_ok,t216199_ok,t216200_ok]
  decide +kernel
def t199781 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t199781_ok : checkTreeNode 11 72 13 [5,1,12,0,8,2,9,0,4,3] [] [] t199781 = true := by
  decide +kernel
def t199780 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199780_ok : checkTreeNode 11 72 13 [5,1,0,0,8,2,9,0,4,3] [12] [] t199780 = true := by
  decide +kernel
def t199779 : CertTree := (.branch false t216196 [(2,t216197)])
theorem t199779_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,12,11,4,3] [] [] t199779 = true := by
  dsimp only [t199779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216196_ok,t216197_ok]
  decide +kernel
def t199778 : CertTree := (.conflictDup 0 3 7 10)
theorem t199778_ok : checkTreeNode 11 72 13 [5,1,12,9,8,2,0,11,4,3] [] [] t199778 = true := by
  decide +kernel
def t199777 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t199777_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,0,11,4,3] [12] [] t199777 = true := by
  decide +kernel
def t199776 : CertTree := (.conflictDup 3 6 7 10)
theorem t199776_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,11,12,4,3] [] [] t199776 = true := by
  decide +kernel
def t199775 : CertTree := (.conflictDup 1 3 5 7)
theorem t199775_ok : checkTreeNode 11 72 13 [5,1,12,9,8,2,11,0,4,3] [] [] t199775 = true := by
  decide +kernel
def t199774 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199774_ok : checkTreeNode 11 72 13 [5,1,0,9,8,2,11,0,4,3] [12] [] t199774 = true := by
  decide +kernel
def t199773 : CertTree := (.conflictDup 4 6 7 9)
theorem t199773_ok : checkTreeNode 11 72 13 [5,1,0,8,12,2,9,10,4,3] [] [] t199773 = true := by
  decide +kernel
def t199772 : CertTree := (.conflictDup 0 4 6 10)
theorem t199772_ok : checkTreeNode 11 72 13 [5,1,12,8,0,2,9,10,4,3] [] [] t199772 = true := by
  decide +kernel
def t199771 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199771_ok : checkTreeNode 11 72 13 [5,1,0,8,0,2,9,10,4,3] [12] [] t199771 = true := by
  decide +kernel
def t199770 : CertTree := (.branch false t216193 [(2,t216194),(7,t216195)])
theorem t199770_ok : checkTreeNode 11 72 13 [5,1,0,8,10,2,9,0,4,3] [] [] t199770 = true := by
  dsimp only [t199770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216193_ok,t216194_ok,t216195_ok]
  decide +kernel
def t199769 : CertTree := (.branch false t216190 [(2,t216191),(7,t216192)])
theorem t199769_ok : checkTreeNode 11 72 13 [5,1,0,8,9,2,10,0,4,3] [] [] t199769 = true := by
  dsimp only [t199769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216190_ok,t216191_ok,t216192_ok]
  decide +kernel
def t199768 : CertTree := (.conflictDup 0 4 6 8)
theorem t199768_ok : checkTreeNode 11 72 13 [5,1,9,8,0,2,11,12,4,3] [] [] t199768 = true := by
  decide +kernel
def t199767 : CertTree := (.advance 5 7 t216189)
theorem t199767_ok : checkTreeNode 11 72 13 [5,1,9,8,12,2,11,0,4,3] [] [] t199767 = true := by
  dsimp only [t199767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216189_ok]
  decide +kernel
def t199766 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199766_ok : checkTreeNode 11 72 13 [5,1,9,8,0,2,11,0,4,3] [12] [] t199766 = true := by
  decide +kernel
def t199765 : CertTree := (.conflictDup 3 5 7 10)
theorem t199765_ok : checkTreeNode 11 72 13 [5,1,9,8,11,2,0,12,4,3] [] [] t199765 = true := by
  decide +kernel
def t199764 : CertTree := (.advance 4 6 t216188)
theorem t199764_ok : checkTreeNode 11 72 13 [5,1,9,8,11,2,12,0,4,3] [] [] t199764 = true := by
  dsimp only [t199764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216188_ok]
  decide +kernel
def t199763 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t199763_ok : checkTreeNode 11 72 13 [5,1,9,8,11,2,0,0,4,3] [12] [] t199763 = true := by
  decide +kernel
def t199762 : CertTree := (.conflictDup 1 4 7 10)
theorem t199762_ok : checkTreeNode 11 72 13 [5,1,8,10,0,2,11,12,4,3] [] [] t199762 = true := by
  decide +kernel
def t199761 : CertTree := (.conflictDup 0 3 4 6)
theorem t199761_ok : checkTreeNode 11 72 13 [5,1,8,10,12,2,11,0,4,3] [] [] t199761 = true := by
  decide +kernel
def t199760 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199760_ok : checkTreeNode 11 72 13 [5,1,8,10,0,2,11,0,4,3] [12] [] t199760 = true := by
  decide +kernel
def t199759 : CertTree := (.conflictDup 1 4 7 10)
theorem t199759_ok : checkTreeNode 11 72 13 [5,1,8,10,11,2,0,12,4,3] [] [] t199759 = true := by
  decide +kernel
def t199758 : CertTree := (.conflictDup 0 3 5 7)
theorem t199758_ok : checkTreeNode 11 72 13 [5,1,8,10,11,2,12,0,4,3] [] [] t199758 = true := by
  decide +kernel
def t199757 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t199757_ok : checkTreeNode 11 72 13 [5,1,8,10,11,2,0,0,4,3] [12] [] t199757 = true := by
  decide +kernel
def t172583 : CertTree := (.conflictDup 5 7 7 10)
theorem t172583_ok : checkTreeNode 11 72 12 [8,1,0,5,0,2,11,6,4,3] [] [] t172583 = true := by
  decide +kernel
def t172582 : CertTree := (.conflictDup 4 6 7 10)
theorem t172582_ok : checkTreeNode 11 72 12 [8,1,0,5,11,2,0,6,4,3] [] [] t172582 = true := by
  decide +kernel
def t172581 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t172581_ok : checkTreeNode 11 72 12 [8,1,11,5,0,2,0,6,4,3] [] [] t172581 = true := by
  decide +kernel
def t172580 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172580_ok : checkTreeNode 11 72 12 [8,1,0,5,0,2,0,6,4,3] [11] [] t172580 = true := by
  decide +kernel
def t172579 : CertTree := (.advance 7 9 t199799)
theorem t172579_ok : checkTreeNode 11 72 12 [5,1,0,10,9,2,0,8,4,3] [] [] t172579 = true := by
  dsimp only [t172579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199799_ok]
  decide +kernel
def t172578 : CertTree := (.advance 7 9 t199798)
theorem t172578_ok : checkTreeNode 11 72 12 [5,1,10,9,0,2,0,8,4,3] [] [] t172578 = true := by
  dsimp only [t172578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199798_ok]
  decide +kernel
def t172577 : CertTree := (.branch false t199794 [(2,t199795),(3,t199796),(7,t199797)])
theorem t172577_ok : checkTreeNode 11 72 12 [5,1,0,0,9,2,8,0,4,3] [] [] t172577 = true := by
  dsimp only [t172577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199794_ok,t199795_ok,t199796_ok,t199797_ok]
  decide +kernel
def t172576 : CertTree := (.branch false t199791 [(2,t199792),(4,t199793)])
theorem t172576_ok : checkTreeNode 11 72 12 [5,1,0,9,0,2,8,11,4,3] [] [] t172576 = true := by
  dsimp only [t172576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199791_ok,t199792_ok,t199793_ok]
  decide +kernel
def t172575 : CertTree := (.branch false t199788 [(2,t199789),(7,t199790)])
theorem t172575_ok : checkTreeNode 11 72 12 [5,1,0,9,11,2,8,0,4,3] [] [] t172575 = true := by
  dsimp only [t172575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199788_ok,t199789_ok,t199790_ok]
  decide +kernel
def t172574 : CertTree := (.advance 1 3 t199787)
theorem t172574_ok : checkTreeNode 11 72 12 [5,1,11,9,0,2,8,0,4,3] [] [] t172574 = true := by
  dsimp only [t172574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199787_ok]
  decide +kernel
def t172573 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t172573_ok : checkTreeNode 11 72 12 [5,1,0,9,0,2,8,0,4,3] [11] [] t172573 = true := by
  decide +kernel
def t172572 : CertTree := (.conflictDup 5 7 7 9)
theorem t172572_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,11,9,4,3] [] [] t172572 = true := by
  decide +kernel
def t172571 : CertTree := (.branch false t199784 [(2,t199785),(6,t199786)])
theorem t172571_ok : checkTreeNode 11 72 12 [5,1,0,11,8,2,0,9,4,3] [] [] t172571 = true := by
  dsimp only [t172571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199784_ok,t199785_ok,t199786_ok]
  decide +kernel
def t172570 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t172570_ok : checkTreeNode 11 72 12 [5,1,11,0,8,2,0,9,4,3] [] [] t172570 = true := by
  decide +kernel
def t172569 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172569_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,0,9,4,3] [11] [] t172569 = true := by
  decide +kernel
def t172568 : CertTree := (.branch false t199780 [(2,t199781),(3,t199782),(7,t199783)])
theorem t172568_ok : checkTreeNode 11 72 12 [5,1,0,0,8,2,9,0,4,3] [] [] t172568 = true := by
  dsimp only [t172568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199780_ok,t199781_ok,t199782_ok,t199783_ok]
  decide +kernel
def t172567 : CertTree := (.branch false t199777 [(2,t199778),(6,t199779)])
theorem t172567_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,0,11,4,3] [] [] t172567 = true := by
  dsimp only [t172567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199777_ok,t199778_ok,t199779_ok]
  decide +kernel
def t172566 : CertTree := (.branch false t199774 [(2,t199775),(7,t199776)])
theorem t172566_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,11,0,4,3] [] [] t172566 = true := by
  dsimp only [t172566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199774_ok,t199775_ok,t199776_ok]
  decide +kernel
def t172565 : CertTree := (.conflictDup 0 3 3 5)
theorem t172565_ok : checkTreeNode 11 72 12 [5,1,11,9,8,2,0,0,4,3] [] [] t172565 = true := by
  decide +kernel
def t172564 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172564_ok : checkTreeNode 11 72 12 [5,1,0,9,8,2,0,0,4,3] [11] [] t172564 = true := by
  decide +kernel
def t172563 : CertTree := (.conflictDup 4 6 7 9)
theorem t172563_ok : checkTreeNode 11 72 12 [5,1,0,8,11,2,10,9,4,3] [] [] t172563 = true := by
  decide +kernel
def t172562 : CertTree := (.conflictDup 2 4 6 8)
theorem t172562_ok : checkTreeNode 11 72 12 [5,1,11,8,0,2,10,9,4,3] [] [] t172562 = true := by
  decide +kernel
def t172561 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t172561_ok : checkTreeNode 11 72 12 [5,1,0,8,0,2,10,9,4,3] [11] [] t172561 = true := by
  decide +kernel
def t172560 : CertTree := (.conflictDup 5 7 7 9)
theorem t172560_ok : checkTreeNode 11 72 12 [5,1,0,8,10,2,11,9,4,3] [] [] t172560 = true := by
  decide +kernel
def t172559 : CertTree := (.conflictDup 1 3 4 6)
theorem t172559_ok : checkTreeNode 11 72 12 [5,1,11,8,10,2,0,9,4,3] [] [] t172559 = true := by
  decide +kernel
def t172558 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172558_ok : checkTreeNode 11 72 12 [5,1,0,8,10,2,0,9,4,3] [11] [] t172558 = true := by
  decide +kernel
def t172557 : CertTree := (.branch false t199771 [(2,t199772),(4,t199773)])
theorem t172557_ok : checkTreeNode 11 72 12 [5,1,0,8,0,2,9,10,4,3] [] [] t172557 = true := by
  dsimp only [t172557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199771_ok,t199772_ok,t199773_ok]
  decide +kernel
def t172556 : CertTree := (.advance 4 6 t199770)
theorem t172556_ok : checkTreeNode 11 72 12 [5,1,0,8,10,2,9,0,4,3] [] [] t172556 = true := by
  dsimp only [t172556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199770_ok]
  decide +kernel
def t172555 : CertTree := (.advance 5 7 t199769)
theorem t172555_ok : checkTreeNode 11 72 12 [5,1,0,8,9,2,10,0,4,3] [] [] t172555 = true := by
  dsimp only [t172555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199769_ok]
  decide +kernel
def t172554 : CertTree := (.conflictDup 1 4 7 10)
theorem t172554_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,0,11,4,3] [] [] t172554 = true := by
  decide +kernel
def t172553 : CertTree := (.branch false t199766 [(4,t199767),(7,t199768)])
theorem t172553_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,11,0,4,3] [] [] t172553 = true := by
  dsimp only [t172553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199766_ok,t199767_ok,t199768_ok]
  decide +kernel
def t172552 : CertTree := (.branch false t199763 [(6,t199764),(7,t199765)])
theorem t172552_ok : checkTreeNode 11 72 12 [5,1,9,8,11,2,0,0,4,3] [] [] t172552 = true := by
  dsimp only [t172552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199763_ok,t199764_ok,t199765_ok]
  decide +kernel
def t172551 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t172551_ok : checkTreeNode 11 72 12 [5,1,9,8,0,2,0,0,4,3] [11] [] t172551 = true := by
  decide +kernel
def t172550 : CertTree := (.conflictDup 2 4 7 10)
theorem t172550_ok : checkTreeNode 11 72 12 [5,1,8,10,0,2,0,11,4,3] [] [] t172550 = true := by
  decide +kernel
def t172549 : CertTree := (.branch false t199760 [(4,t199761),(7,t199762)])
theorem t172549_ok : checkTreeNode 11 72 12 [5,1,8,10,0,2,11,0,4,3] [] [] t172549 = true := by
  dsimp only [t172549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199760_ok,t199761_ok,t199762_ok]
  decide +kernel
def t172548 : CertTree := (.branch false t199757 [(6,t199758),(7,t199759)])
theorem t172548_ok : checkTreeNode 11 72 12 [5,1,8,10,11,2,0,0,4,3] [] [] t172548 = true := by
  dsimp only [t172548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199757_ok,t199758_ok,t199759_ok]
  decide +kernel
def t172547 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t172547_ok : checkTreeNode 11 72 12 [5,1,8,10,0,2,0,0,4,3] [11] [] t172547 = true := by
  decide +kernel
def t137493 : CertTree := (.branch false t172580 [(2,t172581),(4,t172582),(6,t172583)])
theorem t137493_ok : checkTreeNode 11 72 11 [8,1,0,5,0,2,0,6,4,3] [] [] t137493 = true := by
  dsimp only [t137493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172580_ok,t172581_ok,t172582_ok,t172583_ok]
  decide +kernel
def t137492 : CertTree := (.conflictDup 5 7 7 9)
theorem t137492_ok : checkTreeNode 11 72 11 [5,1,0,0,9,2,10,8,4,3] [] [] t137492 = true := by
  decide +kernel
def t137491 : CertTree := (.advance 4 6 t172579)
theorem t137491_ok : checkTreeNode 11 72 11 [5,1,0,10,9,2,0,8,4,3] [] [] t137491 = true := by
  dsimp only [t137491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172579_ok]
  decide +kernel
def t137490 : CertTree := (.conflictDup 1 3 4 6)
theorem t137490_ok : checkTreeNode 11 72 11 [5,1,10,0,9,2,0,8,4,3] [] [] t137490 = true := by
  decide +kernel
def t137489 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t137489_ok : checkTreeNode 11 72 11 [5,1,0,0,9,2,0,8,4,3] [10] [] t137489 = true := by
  decide +kernel
def t137488 : CertTree := (.conflictDup 5 7 7 9)
theorem t137488_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,10,8,4,3] [] [] t137488 = true := by
  decide +kernel
def t137487 : CertTree := (.conflictDup 4 6 7 9)
theorem t137487_ok : checkTreeNode 11 72 11 [5,1,0,9,10,2,0,8,4,3] [] [] t137487 = true := by
  decide +kernel
def t137486 : CertTree := (.advance 1 3 t172578)
theorem t137486_ok : checkTreeNode 11 72 11 [5,1,10,9,0,2,0,8,4,3] [] [] t137486 = true := by
  dsimp only [t137486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172578_ok]
  decide +kernel
def t137485 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137485_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,0,8,4,3] [10] [] t137485 = true := by
  decide +kernel
def t137484 : CertTree := (.advance 4 6 t172577)
theorem t137484_ok : checkTreeNode 11 72 11 [5,1,0,0,9,2,8,0,4,3] [] [] t137484 = true := by
  dsimp only [t137484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172577_ok]
  decide +kernel
def t137483 : CertTree := (.branch false t172573 [(2,t172574),(4,t172575),(7,t172576)])
theorem t137483_ok : checkTreeNode 11 72 11 [5,1,0,9,0,2,8,0,4,3] [] [] t137483 = true := by
  dsimp only [t137483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172573_ok,t172574_ok,t172575_ok,t172576_ok]
  decide +kernel
def t137482 : CertTree := (.branch false t172569 [(2,t172570),(3,t172571),(6,t172572)])
theorem t137482_ok : checkTreeNode 11 72 11 [5,1,0,0,8,2,0,9,4,3] [] [] t137482 = true := by
  dsimp only [t137482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172569_ok,t172570_ok,t172571_ok,t172572_ok]
  decide +kernel
def t137481 : CertTree := (.advance 5 7 t172568)
theorem t137481_ok : checkTreeNode 11 72 11 [5,1,0,0,8,2,9,0,4,3] [] [] t137481 = true := by
  dsimp only [t137481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172568_ok]
  decide +kernel
def t137480 : CertTree := (.branch false t172564 [(2,t172565),(6,t172566),(7,t172567)])
theorem t137480_ok : checkTreeNode 11 72 11 [5,1,0,9,8,2,0,0,4,3] [] [] t137480 = true := by
  dsimp only [t137480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172564_ok,t172565_ok,t172566_ok,t172567_ok]
  decide +kernel
def t137479 : CertTree := (.branch false t172561 [(2,t172562),(4,t172563)])
theorem t137479_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,10,9,4,3] [] [] t137479 = true := by
  dsimp only [t137479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172561_ok,t172562_ok,t172563_ok]
  decide +kernel
def t137478 : CertTree := (.branch false t172558 [(2,t172559),(6,t172560)])
theorem t137478_ok : checkTreeNode 11 72 11 [5,1,0,8,10,2,0,9,4,3] [] [] t137478 = true := by
  dsimp only [t137478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172558_ok,t172559_ok,t172560_ok]
  decide +kernel
def t137477 : CertTree := (.conflictDup 0 3 7 10)
theorem t137477_ok : checkTreeNode 11 72 11 [5,1,10,8,0,2,0,9,4,3] [] [] t137477 = true := by
  decide +kernel
def t137476 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137476_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,0,9,4,3] [10] [] t137476 = true := by
  decide +kernel
def t137475 : CertTree := (.advance 5 7 t172557)
theorem t137475_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,9,10,4,3] [] [] t137475 = true := by
  dsimp only [t137475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172557_ok]
  decide +kernel
def t137474 : CertTree := (.advance 5 7 t172556)
theorem t137474_ok : checkTreeNode 11 72 11 [5,1,0,8,10,2,9,0,4,3] [] [] t137474 = true := by
  dsimp only [t137474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172556_ok]
  decide +kernel
def t137473 : CertTree := (.conflictDup 1 3 5 7)
theorem t137473_ok : checkTreeNode 11 72 11 [5,1,10,8,0,2,9,0,4,3] [] [] t137473 = true := by
  decide +kernel
def t137472 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137472_ok : checkTreeNode 11 72 11 [5,1,0,8,0,2,9,0,4,3] [10] [] t137472 = true := by
  decide +kernel
def t137471 : CertTree := (.conflictDup 3 5 7 10)
theorem t137471_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,0,10,4,3] [] [] t137471 = true := by
  decide +kernel
def t137470 : CertTree := (.advance 4 6 t172555)
theorem t137470_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,10,0,4,3] [] [] t137470 = true := by
  dsimp only [t137470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172555_ok]
  decide +kernel
def t137469 : CertTree := (.conflictDup 1 3 4 6)
theorem t137469_ok : checkTreeNode 11 72 11 [5,1,10,8,9,2,0,0,4,3] [] [] t137469 = true := by
  decide +kernel
def t137468 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137468_ok : checkTreeNode 11 72 11 [5,1,0,8,9,2,0,0,4,3] [10] [] t137468 = true := by
  decide +kernel
def t137467 : CertTree := (.branch false t172551 [(4,t172552),(6,t172553),(7,t172554)])
theorem t137467_ok : checkTreeNode 11 72 11 [5,1,9,8,0,2,0,0,4,3] [] [] t137467 = true := by
  dsimp only [t137467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172551_ok,t172552_ok,t172553_ok,t172554_ok]
  decide +kernel
def t137466 : CertTree := (.conflictDup 0 3 7 9)
theorem t137466_ok : checkTreeNode 11 72 11 [5,1,8,0,0,2,0,10,4,3] [] [] t137466 = true := by
  decide +kernel
def t137465 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t137465_ok : checkTreeNode 11 72 11 [5,1,8,0,0,2,10,0,4,3] [] [] t137465 = true := by
  decide +kernel
def t137464 : CertTree := (.dual 2 [(1,p 0x133c73982108)] [])
theorem t137464_ok : checkTreeNode 11 72 11 [5,1,8,0,10,2,0,0,4,3] [] [] t137464 = true := by
  decide +kernel
def t137463 : CertTree := (.branch false t172547 [(4,t172548),(6,t172549),(7,t172550)])
theorem t137463_ok : checkTreeNode 11 72 11 [5,1,8,10,0,2,0,0,4,3] [] [] t137463 = true := by
  dsimp only [t137463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172547_ok,t172548_ok,t172549_ok,t172550_ok]
  decide +kernel
def t137462 : CertTree := (.dual 30 [(1,p 0x55528e62278c41852082902),(2,p 0x55520e61e68a41842082102),(2,p 0x54f1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t137462_ok : checkTreeNode 11 72 11 [5,1,8,0,0,2,0,0,4,3] [10] [] t137462 = true := by
  decide +kernel
def t98638 : CertTree := (.advance 7 9 t137493)
theorem t98638_ok : checkTreeNode 11 72 10 [8,1,0,5,0,2,0,6,4,3] [] [] t98638 = true := by
  dsimp only [t98638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137493_ok]
  decide +kernel
def t98637 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98637_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,9,8,4,3] [] [] t98637 = true := by
  decide +kernel
def t98636 : CertTree := (.branch false t137489 [(2,t137490),(3,t137491),(6,t137492)])
theorem t98636_ok : checkTreeNode 11 72 10 [5,1,0,0,9,2,0,8,4,3] [] [] t98636 = true := by
  dsimp only [t98636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137489_ok,t137490_ok,t137491_ok,t137492_ok]
  decide +kernel
def t98635 : CertTree := (.branch false t137485 [(2,t137486),(4,t137487),(6,t137488)])
theorem t98635_ok : checkTreeNode 11 72 10 [5,1,0,9,0,2,0,8,4,3] [] [] t98635 = true := by
  dsimp only [t98635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137485_ok,t137486_ok,t137487_ok,t137488_ok]
  decide +kernel
def t98634 : CertTree := (.conflictDup 0 3 7 10)
theorem t98634_ok : checkTreeNode 11 72 10 [5,1,9,0,0,2,0,8,4,3] [] [] t98634 = true := by
  decide +kernel
def t98633 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t98633_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,0,8,4,3] [9] [] t98633 = true := by
  decide +kernel
def t98632 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98632_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,8,9,4,3] [] [] t98632 = true := by
  decide +kernel
def t98631 : CertTree := (.advance 5 7 t137484)
theorem t98631_ok : checkTreeNode 11 72 10 [5,1,0,0,9,2,8,0,4,3] [] [] t98631 = true := by
  dsimp only [t98631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137484_ok]
  decide +kernel
def t98630 : CertTree := (.advance 5 7 t137483)
theorem t98630_ok : checkTreeNode 11 72 10 [5,1,0,9,0,2,8,0,4,3] [] [] t98630 = true := by
  dsimp only [t98630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137483_ok]
  decide +kernel
def t98629 : CertTree := (.conflictDup 1 3 5 7)
theorem t98629_ok : checkTreeNode 11 72 10 [5,1,9,0,0,2,8,0,4,3] [] [] t98629 = true := by
  decide +kernel
def t98628 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98628_ok : checkTreeNode 11 72 10 [5,1,0,0,0,2,8,0,4,3] [9] [] t98628 = true := by
  decide +kernel
def t98627 : CertTree := (.advance 4 6 t137482)
theorem t98627_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,0,9,4,3] [] [] t98627 = true := by
  dsimp only [t98627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137482_ok]
  decide +kernel
def t98626 : CertTree := (.advance 4 6 t137481)
theorem t98626_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,9,0,4,3] [] [] t98626 = true := by
  dsimp only [t98626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137481_ok]
  decide +kernel
def t98625 : CertTree := (.advance 4 6 t137480)
theorem t98625_ok : checkTreeNode 11 72 10 [5,1,0,9,8,2,0,0,4,3] [] [] t98625 = true := by
  dsimp only [t98625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137480_ok]
  decide +kernel
def t98624 : CertTree := (.conflictDup 1 3 4 6)
theorem t98624_ok : checkTreeNode 11 72 10 [5,1,9,0,8,2,0,0,4,3] [] [] t98624 = true := by
  decide +kernel
def t98623 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98623_ok : checkTreeNode 11 72 10 [5,1,0,0,8,2,0,0,4,3] [9] [] t98623 = true := by
  decide +kernel
def t98622 : CertTree := (.branch false t137476 [(2,t137477),(4,t137478),(6,t137479)])
theorem t98622_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,9,4,3] [] [] t98622 = true := by
  dsimp only [t98622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137476_ok,t137477_ok,t137478_ok,t137479_ok]
  decide +kernel
def t98621 : CertTree := (.branch false t137472 [(2,t137473),(4,t137474),(7,t137475)])
theorem t98621_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,9,0,4,3] [] [] t98621 = true := by
  dsimp only [t98621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137472_ok,t137473_ok,t137474_ok,t137475_ok]
  decide +kernel
def t98620 : CertTree := (.branch false t137468 [(2,t137469),(6,t137470),(7,t137471)])
theorem t98620_ok : checkTreeNode 11 72 10 [5,1,0,8,9,2,0,0,4,3] [] [] t98620 = true := by
  dsimp only [t98620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137468_ok,t137469_ok,t137470_ok,t137471_ok]
  decide +kernel
def t98619 : CertTree := (.advance 1 3 t137467)
theorem t98619_ok : checkTreeNode 11 72 10 [5,1,9,8,0,2,0,0,4,3] [] [] t98619 = true := by
  dsimp only [t98619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137467_ok]
  decide +kernel
def t98618 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98618_ok : checkTreeNode 11 72 10 [5,1,0,8,0,2,0,0,4,3] [9] [] t98618 = true := by
  decide +kernel
def t98617 : CertTree := (.branch false t137462 [(3,t137463),(4,t137464),(6,t137465),(7,t137466)])
theorem t98617_ok : checkTreeNode 11 72 10 [5,1,8,0,0,2,0,0,4,3] [] [] t98617 = true := by
  dsimp only [t98617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137462_ok,t137463_ok,t137464_ok,t137465_ok,t137466_ok]
  decide +kernel
def t60639 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t60639_ok : checkTreeNode 11 72 9 [0,1,0,6,0,2,8,5,4,3] [] [] t60639 = true := by
  decide +kernel
def t60638 : CertTree := (.dual 9999 [(571,p 0x1528e614728739068c310d),(858,p 0x78e73073943863107),(285,p 0x3863105),(286,p 0x5),(2857,p 0x3)] [])
theorem t60638_ok : checkTreeNode 11 72 9 [0,1,0,6,8,2,0,5,4,3] [] [] t60638 = true := by
  decide +kernel
def t60637 : CertTree := (.conflictDup 1 3 7 9)
theorem t60637_ok : checkTreeNode 11 72 9 [0,1,8,6,0,2,0,5,4,3] [] [] t60637 = true := by
  decide +kernel
def t60636 : CertTree := (.conflictDup 0 2 7 9)
theorem t60636_ok : checkTreeNode 11 72 9 [8,1,0,6,0,2,0,5,4,3] [] [] t60636 = true := by
  decide +kernel
def t60635 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t60635_ok : checkTreeNode 11 72 9 [0,1,0,6,0,2,0,5,4,3] [8] [] t60635 = true := by
  decide +kernel
def t60634 : CertTree := (.conflictDup 5 7 7 9)
theorem t60634_ok : checkTreeNode 11 72 9 [0,1,0,5,0,2,8,6,4,3] [] [] t60634 = true := by
  decide +kernel
def t60633 : CertTree := (.conflictDup 3 5 7 10)
theorem t60633_ok : checkTreeNode 11 72 9 [0,1,0,5,8,2,0,6,4,3] [] [] t60633 = true := by
  decide +kernel
def t60632 : CertTree := (.conflictDup 2 4 7 10)
theorem t60632_ok : checkTreeNode 11 72 9 [0,1,8,5,0,2,0,6,4,3] [] [] t60632 = true := by
  decide +kernel
def t60631 : CertTree := (.advance 0 2 t98638)
theorem t60631_ok : checkTreeNode 11 72 9 [8,1,0,5,0,2,0,6,4,3] [] [] t60631 = true := by
  dsimp only [t60631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98638_ok]
  decide +kernel
def t60630 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t60630_ok : checkTreeNode 11 72 9 [0,1,0,5,0,2,0,6,4,3] [8] [] t60630 = true := by
  decide +kernel
def t60629 : CertTree := (.branch false t98633 [(2,t98634),(3,t98635),(4,t98636),(6,t98637)])
theorem t60629_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,8,4,3] [] [] t60629 = true := by
  dsimp only [t60629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98633_ok,t98634_ok,t98635_ok,t98636_ok,t98637_ok]
  decide +kernel
def t60628 : CertTree := (.branch false t98628 [(2,t98629),(3,t98630),(4,t98631),(7,t98632)])
theorem t60628_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,8,0,4,3] [] [] t60628 = true := by
  dsimp only [t60628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98628_ok,t98629_ok,t98630_ok,t98631_ok,t98632_ok]
  decide +kernel
def t60627 : CertTree := (.branch false t98623 [(2,t98624),(3,t98625),(6,t98626),(7,t98627)])
theorem t60627_ok : checkTreeNode 11 72 9 [5,1,0,0,8,2,0,0,4,3] [] [] t60627 = true := by
  dsimp only [t60627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98623_ok,t98624_ok,t98625_ok,t98626_ok,t98627_ok]
  decide +kernel
def t60626 : CertTree := (.branch false t98618 [(2,t98619),(4,t98620),(6,t98621),(7,t98622)])
theorem t60626_ok : checkTreeNode 11 72 9 [5,1,0,8,0,2,0,0,4,3] [] [] t60626 = true := by
  dsimp only [t60626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98618_ok,t98619_ok,t98620_ok,t98621_ok,t98622_ok]
  decide +kernel
def t60625 : CertTree := (.advance 1 3 t98617)
theorem t60625_ok : checkTreeNode 11 72 9 [5,1,8,0,0,2,0,0,4,3] [] [] t60625 = true := by
  dsimp only [t60625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98617_ok]
  decide +kernel
def t60624 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60624_ok : checkTreeNode 11 72 9 [5,1,0,0,0,2,0,0,4,3] [8] [] t60624 = true := by
  decide +kernel
def t30941 : CertTree := (.branch false t60635 [(0,t60636),(2,t60637),(4,t60638),(6,t60639)])
theorem t30941_ok : checkTreeNode 11 72 8 [0,1,0,6,0,2,0,5,4,3] [] [] t30941 = true := by
  dsimp only [t30941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60635_ok,t60636_ok,t60637_ok,t60638_ok,t60639_ok]
  decide +kernel
def t30940 : CertTree := (.branch false t60630 [(0,t60631),(2,t60632),(4,t60633),(6,t60634)])
theorem t30940_ok : checkTreeNode 11 72 8 [0,1,0,5,0,2,0,6,4,3] [] [] t30940 = true := by
  dsimp only [t30940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60630_ok,t60631_ok,t60632_ok,t60633_ok,t60634_ok]
  decide +kernel
def t30939 : CertTree := (.branch false t60624 [(2,t60625),(3,t60626),(4,t60627),(6,t60628),(7,t60629)])
theorem t30939_ok : checkTreeNode 11 72 8 [5,1,0,0,0,2,0,0,4,3] [] [] t30939 = true := by
  dsimp only [t30939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60624_ok,t60625_ok,t60626_ok,t60627_ok,t60628_ok,t60629_ok]
  decide +kernel
def t12905 : CertTree := (.dual 30 [(1,p 0x89e68a310b),(2,p 0x79a5883109),(2,p 0x6963863107),(1,p 0x5884205),(9,p 0x3)] [])
theorem t12905_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,6,5,4,3] [] [] t12905 = true := by
  decide +kernel
def t12904 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t12904_ok : checkTreeNode 11 72 7 [0,1,0,0,6,2,0,5,4,3] [] [] t12904 = true := by
  decide +kernel
def t12903 : CertTree := (.advance 8 10 t30941)
theorem t12903_ok : checkTreeNode 11 72 7 [0,1,0,6,0,2,0,5,4,3] [] [] t12903 = true := by
  dsimp only [t12903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30941_ok]
  decide +kernel
def t12902 : CertTree := (.conflictDup 1 3 8 10)
theorem t12902_ok : checkTreeNode 11 72 7 [0,1,6,0,0,2,0,5,4,3] [] [] t12902 = true := by
  decide +kernel
def t12901 : CertTree := (.conflictDup 0 2 8 10)
theorem t12901_ok : checkTreeNode 11 72 7 [6,1,0,0,0,2,0,5,4,3] [] [] t12901 = true := by
  decide +kernel
def t12900 : CertTree := (.dual 30 [(1,p 0x54a39889e68a310b),(2,p 0x54839879a5883109),(2,p 0x3c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t12900_ok : checkTreeNode 11 72 7 [0,1,0,0,0,2,0,5,4,3] [6] [] t12900 = true := by
  decide +kernel
def t12899 : CertTree := (.advance 8 10 t30940)
theorem t12899_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,6,4,3] [] [] t12899 = true := by
  dsimp only [t12899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30940_ok]
  decide +kernel
def t12898 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12898_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,6,0,4,3] [] [] t12898 = true := by
  decide +kernel
def t12897 : CertTree := (.dual 9999 [(571,p 0x55528e614728739068c310d),(858,p 0x2a78e73073943863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t12897_ok : checkTreeNode 11 72 7 [0,1,0,5,6,2,0,0,4,3] [] [] t12897 = true := by
  decide +kernel
def t12896 : CertTree := (.conflictDup 1 3 8 10)
theorem t12896_ok : checkTreeNode 11 72 7 [0,1,6,5,0,2,0,0,4,3] [] [] t12896 = true := by
  decide +kernel
def t12895 : CertTree := (.conflictDup 0 2 8 10)
theorem t12895_ok : checkTreeNode 11 72 7 [6,1,0,5,0,2,0,0,4,3] [] [] t12895 = true := by
  decide +kernel
def t12894 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12894_ok : checkTreeNode 11 72 7 [0,1,0,5,0,2,0,0,4,3] [6] [] t12894 = true := by
  decide +kernel
def t12893 : CertTree := (.advance 8 10 t30939)
theorem t12893_ok : checkTreeNode 11 72 7 [5,1,0,0,0,2,0,0,4,3] [] [] t12893 = true := by
  dsimp only [t12893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30939_ok]
  decide +kernel
def t4113 : CertTree := (.branch false t12900 [(0,t12901),(2,t12902),(3,t12903),(4,t12904),(6,t12905)])
theorem t4113_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,5,4,3] [] [] t4113 = true := by
  dsimp only [t4113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12900_ok,t12901_ok,t12902_ok,t12903_ok,t12904_ok,t12905_ok]
  decide +kernel
def t4112 : CertTree := (.conflictDup 5 7 8 10)
theorem t4112_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,5,0,4,3] [] [] t4112 = true := by
  decide +kernel
def t4111 : CertTree := (.conflictDup 4 6 8 10)
theorem t4111_ok : checkTreeNode 11 72 6 [0,1,0,0,5,2,0,0,4,3] [] [] t4111 = true := by
  decide +kernel
def t4110 : CertTree := (.branch false t12894 [(0,t12895),(2,t12896),(4,t12897),(6,t12898),(7,t12899)])
theorem t4110_ok : checkTreeNode 11 72 6 [0,1,0,5,0,2,0,0,4,3] [] [] t4110 = true := by
  dsimp only [t4110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12894_ok,t12895_ok,t12896_ok,t12897_ok,t12898_ok,t12899_ok]
  decide +kernel
def t4109 : CertTree := (.dual 10004 [(455,p 0xaaa51cc3cf18830c4109),(1590,p 0xa9e39cc3491083084107),(76,p 0x89e39cc3491083084107),(1061,p 0x44f1ce60c5287)] [])
theorem t4109_ok : checkTreeNode 11 72 6 [0,1,5,0,0,2,0,0,4,3] [] [] t4109 = true := by
  decide +kernel
def t4108 : CertTree := (.advance 0 2 t12893)
theorem t4108_ok : checkTreeNode 11 72 6 [5,1,0,0,0,2,0,0,4,3] [] [] t4108 = true := by
  dsimp only [t4108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12893_ok]
  decide +kernel
def t4107 : CertTree := (.dual 30 [(1,p 0x1554a39889e68a310b),(2,p 0x1554839879a5883109),(2,p 0x153c73986963863107),(1,p 0x739c5884205),(9,p 0x3)] [])
theorem t4107_ok : checkTreeNode 11 72 6 [0,1,0,0,0,2,0,0,4,3] [5] [] t4107 = true := by
  decide +kernel
def t996 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e68a310b),(2,p 0xa94a49529072279a5883109),(2,p 0x2a529229081e6963863107),(1,p 0x1529491a5884205),(9,p 0x14a503)] [])
theorem t996_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,2,0,3,0] [4] [] t996 = true := by
  decide +kernel
def t970 : CertTree := (.branch false t4107 [(0,t4108),(2,t4109),(3,t4110),(4,t4111),(6,t4112),(7,t4113)])
theorem t970_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,0,4,3] [] [] t970 = true := by
  dsimp only [t970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4107_ok,t4108_ok,t4109_ok,t4110_ok,t4111_ok,t4112_ok,t4113_ok]
  decide +kernel
end Pure11L72
