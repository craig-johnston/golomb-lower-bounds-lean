import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226658 : CertTree := (.conflictDup 1 4 6 10)
theorem t226658_ok : checkTreeNode 11 72 16 [1,6,15,4,9,10,8,12,2,3] [11] [] t226658 = true := by
  decide +kernel
def t226657 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226657_ok : checkTreeNode 11 72 16 [1,6,0,4,9,10,8,12,2,3] [15,11] [] t226657 = true := by
  decide +kernel
def t226656 : CertTree := (.conflictDup 0 4 6 8)
theorem t226656_ok : checkTreeNode 11 72 16 [1,6,13,4,8,10,15,9,2,3] [] [] t226656 = true := by
  decide +kernel
def t226655 : CertTree := (.dual 1 [] [])
theorem t226655_ok : checkTreeNode 11 72 16 [1,6,13,4,8,10,0,9,2,3] [15] [] t226655 = true := by
  decide +kernel
def t222205 : CertTree := (.conflictDup 2 5 5 9)
theorem t222205_ok : checkTreeNode 11 72 15 [1,6,14,4,12,11,9,8,2,3] [] [] t222205 = true := by
  decide +kernel
def t222204 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t222204_ok : checkTreeNode 11 72 15 [1,6,0,4,12,11,9,8,2,3] [14] [] t222204 = true := by
  decide +kernel
def t222203 : CertTree := (.conflictDup 2 5 5 8)
theorem t222203_ok : checkTreeNode 11 72 15 [1,6,14,4,11,12,9,8,2,3] [] [] t222203 = true := by
  decide +kernel
def t222202 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222202_ok : checkTreeNode 11 72 15 [1,6,0,4,11,12,9,8,2,3] [14] [] t222202 = true := by
  decide +kernel
def t222201 : CertTree := (.conflictDup 2 5 6 10)
theorem t222201_ok : checkTreeNode 11 72 15 [1,6,12,4,11,9,14,8,2,3] [] [] t222201 = true := by
  decide +kernel
def t222200 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222200_ok : checkTreeNode 11 72 15 [1,6,12,4,11,9,0,8,2,3] [14] [] t222200 = true := by
  decide +kernel
def t222199 : CertTree := (.branch false t226657 [(2,t226658)])
theorem t222199_ok : checkTreeNode 11 72 15 [1,6,0,4,9,10,8,12,2,3] [11] [] t222199 = true := by
  dsimp only [t222199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226657_ok,t226658_ok]
  decide +kernel
def t222198 : CertTree := (.branch false t226655 [(6,t226656)])
theorem t222198_ok : checkTreeNode 11 72 15 [1,6,13,4,8,10,0,9,2,3] [] [] t222198 = true := by
  dsimp only [t222198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226655_ok,t226656_ok]
  decide +kernel
def t222197 : CertTree := (.conflictDup 2 4 7 10)
theorem t222197_ok : checkTreeNode 11 72 15 [1,6,14,4,8,11,9,13,2,3] [10] [] t222197 = true := by
  decide +kernel
def t222196 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222196_ok : checkTreeNode 11 72 15 [1,6,0,4,8,11,9,13,2,3] [14,10] [] t222196 = true := by
  decide +kernel
def t222195 : CertTree := (.conflictDup 2 4 7 10)
theorem t222195_ok : checkTreeNode 11 72 15 [1,6,14,4,8,9,10,13,2,3] [11] [] t222195 = true := by
  decide +kernel
def t222194 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222194_ok : checkTreeNode 11 72 15 [1,6,0,4,8,9,10,13,2,3] [14,11] [] t222194 = true := by
  decide +kernel
def t222193 : CertTree := (.conflictDup 2 4 7 10)
theorem t222193_ok : checkTreeNode 11 72 15 [1,6,14,4,8,9,11,13,2,3] [10] [] t222193 = true := by
  decide +kernel
def t222192 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222192_ok : checkTreeNode 11 72 15 [1,6,0,4,8,9,11,13,2,3] [14,10] [] t222192 = true := by
  decide +kernel
def t211836 : CertTree := (.branch false t222204 [(2,t222205)])
theorem t211836_ok : checkTreeNode 11 72 14 [1,6,0,4,12,11,9,8,2,3] [] [] t211836 = true := by
  dsimp only [t211836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222204_ok,t222205_ok]
  decide +kernel
def t211835 : CertTree := (.branch false t222202 [(2,t222203)])
theorem t211835_ok : checkTreeNode 11 72 14 [1,6,0,4,11,12,9,8,2,3] [] [] t211835 = true := by
  dsimp only [t211835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222202_ok,t222203_ok]
  decide +kernel
def t211834 : CertTree := (.branch false t222200 [(6,t222201)])
theorem t211834_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,0,8,2,3] [] [] t211834 = true := by
  dsimp only [t211834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222200_ok,t222201_ok]
  decide +kernel
def t211833 : CertTree := (.conflictDup 1 3 7 10)
theorem t211833_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,8,13,2,3] [10] [] t211833 = true := by
  decide +kernel
def t211832 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211832_ok : checkTreeNode 11 72 14 [1,6,12,4,11,9,8,0,2,3] [13,10] [] t211832 = true := by
  decide +kernel
def t211831 : CertTree := (.advance 7 9 t222199)
theorem t211831_ok : checkTreeNode 11 72 14 [1,6,0,4,9,10,8,12,2,3] [11] [] t211831 = true := by
  dsimp only [t211831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222199_ok]
  decide +kernel
def t211830 : CertTree := (.conflictDup 2 4 7 10)
theorem t211830_ok : checkTreeNode 11 72 14 [1,6,13,4,11,8,10,12,2,3] [9] [] t211830 = true := by
  decide +kernel
def t211829 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211829_ok : checkTreeNode 11 72 14 [1,6,0,4,11,8,10,12,2,3] [13,9] [] t211829 = true := by
  decide +kernel
def t211828 : CertTree := (.conflictDup 4 6 6 9)
theorem t211828_ok : checkTreeNode 11 72 14 [1,6,0,4,8,13,10,9,2,3] [] [] t211828 = true := by
  decide +kernel
def t211827 : CertTree := (.conflictDup 0 4 6 10)
theorem t211827_ok : checkTreeNode 11 72 14 [1,6,13,4,8,0,10,9,2,3] [] [] t211827 = true := by
  decide +kernel
def t211826 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t211826_ok : checkTreeNode 11 72 14 [1,6,0,4,8,0,10,9,2,3] [13] [] t211826 = true := by
  decide +kernel
def t211825 : CertTree := (.conflictDup 3 6 6 8)
theorem t211825_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,13,9,2,3] [] [] t211825 = true := by
  decide +kernel
def t211824 : CertTree := (.advance 7 10 t222198)
theorem t211824_ok : checkTreeNode 11 72 14 [1,6,13,4,8,10,0,9,2,3] [] [] t211824 = true := by
  dsimp only [t211824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222198_ok]
  decide +kernel
def t211823 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211823_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,0,9,2,3] [13] [] t211823 = true := by
  decide +kernel
def t211822 : CertTree := (.conflictDup 4 6 7 10)
theorem t211822_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,9,13,2,3] [11] [] t211822 = true := by
  decide +kernel
def t211821 : CertTree := (.conflictDup 1 3 5 7)
theorem t211821_ok : checkTreeNode 11 72 14 [1,6,13,4,8,10,9,0,2,3] [11] [] t211821 = true := by
  decide +kernel
def t211820 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211820_ok : checkTreeNode 11 72 14 [1,6,0,4,8,10,9,0,2,3] [13,11] [] t211820 = true := by
  decide +kernel
def t211819 : CertTree := (.branch false t222196 [(2,t222197)])
theorem t211819_ok : checkTreeNode 11 72 14 [1,6,0,4,8,11,9,13,2,3] [10] [] t211819 = true := by
  dsimp only [t211819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222196_ok,t222197_ok]
  decide +kernel
def t211818 : CertTree := (.conflictDup 0 3 5 7)
theorem t211818_ok : checkTreeNode 11 72 14 [1,6,13,4,8,11,9,0,2,3] [10] [] t211818 = true := by
  decide +kernel
def t211817 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211817_ok : checkTreeNode 11 72 14 [1,6,0,4,8,11,9,0,2,3] [13,10] [] t211817 = true := by
  decide +kernel
def t211816 : CertTree := (.branch false t222194 [(2,t222195)])
theorem t211816_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,10,13,2,3] [11] [] t211816 = true := by
  dsimp only [t211816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222194_ok,t222195_ok]
  decide +kernel
def t211815 : CertTree := (.conflictDup 1 3 5 7)
theorem t211815_ok : checkTreeNode 11 72 14 [1,6,13,4,8,9,10,0,2,3] [11] [] t211815 = true := by
  decide +kernel
def t211814 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211814_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,10,0,2,3] [13,11] [] t211814 = true := by
  decide +kernel
def t211813 : CertTree := (.branch false t222192 [(2,t222193)])
theorem t211813_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,11,13,2,3] [10] [] t211813 = true := by
  dsimp only [t211813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222192_ok,t222193_ok]
  decide +kernel
def t211812 : CertTree := (.conflictDup 0 3 5 7)
theorem t211812_ok : checkTreeNode 11 72 14 [1,6,13,4,8,9,11,0,2,3] [10] [] t211812 = true := by
  decide +kernel
def t211811 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211811_ok : checkTreeNode 11 72 14 [1,6,0,4,8,9,11,0,2,3] [13,10] [] t211811 = true := by
  decide +kernel
def t191339 : CertTree := (.advance 7 10 t211836)
theorem t191339_ok : checkTreeNode 11 72 13 [1,6,0,4,12,11,9,8,2,3] [] [] t191339 = true := by
  dsimp only [t191339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211836_ok]
  decide +kernel
def t191338 : CertTree := (.conflictDup 1 4 6 10)
theorem t191338_ok : checkTreeNode 11 72 13 [1,6,12,4,0,11,9,8,2,3] [] [] t191338 = true := by
  decide +kernel
def t191337 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t191337_ok : checkTreeNode 11 72 13 [1,6,0,4,0,11,9,8,2,3] [12] [] t191337 = true := by
  decide +kernel
def t191336 : CertTree := (.advance 7 10 t211835)
theorem t191336_ok : checkTreeNode 11 72 13 [1,6,0,4,11,12,9,8,2,3] [] [] t191336 = true := by
  dsimp only [t191336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211835_ok]
  decide +kernel
def t191335 : CertTree := (.conflictDup 1 4 6 10)
theorem t191335_ok : checkTreeNode 11 72 13 [1,6,12,4,11,0,9,8,2,3] [] [] t191335 = true := by
  decide +kernel
def t191334 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t191334_ok : checkTreeNode 11 72 13 [1,6,0,4,11,0,9,8,2,3] [12] [] t191334 = true := by
  decide +kernel
def t191333 : CertTree := (.conflictDup 4 6 6 9)
theorem t191333_ok : checkTreeNode 11 72 13 [1,6,0,4,12,9,11,8,2,3] [] [] t191333 = true := by
  decide +kernel
def t191332 : CertTree := (.conflictDup 0 3 6 8)
theorem t191332_ok : checkTreeNode 11 72 13 [1,6,12,4,0,9,11,8,2,3] [] [] t191332 = true := by
  decide +kernel
def t191331 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t191331_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,11,8,2,3] [12] [] t191331 = true := by
  decide +kernel
def t191330 : CertTree := (.conflictDup 4 6 6 8)
theorem t191330_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,12,8,2,3] [] [] t191330 = true := by
  decide +kernel
def t191329 : CertTree := (.advance 7 10 t211834)
theorem t191329_ok : checkTreeNode 11 72 13 [1,6,12,4,11,9,0,8,2,3] [] [] t191329 = true := by
  dsimp only [t191329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211834_ok]
  decide +kernel
def t191328 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t191328_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,0,8,2,3] [12] [] t191328 = true := by
  decide +kernel
def t191327 : CertTree := (.conflictDup 0 4 6 9)
theorem t191327_ok : checkTreeNode 11 72 13 [1,6,11,4,0,9,12,8,2,3] [] [] t191327 = true := by
  decide +kernel
def t191326 : CertTree := (.conflictDup 1 4 4 6)
theorem t191326_ok : checkTreeNode 11 72 13 [1,6,11,4,12,9,0,8,2,3] [] [] t191326 = true := by
  decide +kernel
def t191325 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t191325_ok : checkTreeNode 11 72 13 [1,6,11,4,0,9,0,8,2,3] [12] [] t191325 = true := by
  decide +kernel
def t191324 : CertTree := (.conflictDup 4 6 6 10)
theorem t191324_ok : checkTreeNode 11 72 13 [1,6,0,4,12,10,8,9,2,3] [] [] t191324 = true := by
  decide +kernel
def t191323 : CertTree := (.conflictDup 1 4 6 10)
theorem t191323_ok : checkTreeNode 11 72 13 [1,6,12,4,0,10,8,9,2,3] [] [] t191323 = true := by
  decide +kernel
def t191322 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t191322_ok : checkTreeNode 11 72 13 [1,6,0,4,0,10,8,9,2,3] [12] [] t191322 = true := by
  decide +kernel
def t191321 : CertTree := (.conflictDup 5 7 7 10)
theorem t191321_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,8,12,2,3] [11] [] t191321 = true := by
  decide +kernel
def t191320 : CertTree := (.conflictDup 0 3 4 6)
theorem t191320_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,8,0,2,3] [11] [] t191320 = true := by
  decide +kernel
def t191319 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191319_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,8,0,2,3] [12,11] [] t191319 = true := by
  decide +kernel
def t191318 : CertTree := (.conflictDup 3 5 7 10)
theorem t191318_ok : checkTreeNode 11 72 13 [1,6,0,4,12,9,8,11,2,3] [10] [] t191318 = true := by
  decide +kernel
def t191317 : CertTree := (.conflictDup 2 4 7 10)
theorem t191317_ok : checkTreeNode 11 72 13 [1,6,12,4,0,9,8,11,2,3] [10] [] t191317 = true := by
  decide +kernel
def t191316 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191316_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,8,11,2,3] [12,10] [] t191316 = true := by
  decide +kernel
def t191315 : CertTree := (.conflictDup 5 7 7 10)
theorem t191315_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,8,12,2,3] [10] [] t191315 = true := by
  decide +kernel
def t191314 : CertTree := (.branch false t211832 [(7,t211833)])
theorem t191314_ok : checkTreeNode 11 72 13 [1,6,12,4,11,9,8,0,2,3] [10] [] t191314 = true := by
  dsimp only [t191314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211832_ok,t211833_ok]
  decide +kernel
def t191313 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191313_ok : checkTreeNode 11 72 13 [1,6,0,4,11,9,8,0,2,3] [12,10] [] t191313 = true := by
  decide +kernel
def t191312 : CertTree := (.advance 3 5 t211831)
theorem t191312_ok : checkTreeNode 11 72 13 [1,6,0,4,9,10,8,12,2,3] [11] [] t191312 = true := by
  dsimp only [t191312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211831_ok]
  decide +kernel
def t191311 : CertTree := (.conflictDup 1 3 5 7)
theorem t191311_ok : checkTreeNode 11 72 13 [1,6,12,4,9,10,8,0,2,3] [11] [] t191311 = true := by
  decide +kernel
def t191310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191310_ok : checkTreeNode 11 72 13 [1,6,0,4,9,10,8,0,2,3] [12,11] [] t191310 = true := by
  decide +kernel
def t191309 : CertTree := (.conflictDup 4 6 6 8)
theorem t191309_ok : checkTreeNode 11 72 13 [1,6,0,4,9,11,8,12,2,3] [10] [] t191309 = true := by
  decide +kernel
def t191308 : CertTree := (.conflictDup 0 3 5 7)
theorem t191308_ok : checkTreeNode 11 72 13 [1,6,12,4,9,11,8,0,2,3] [10] [] t191308 = true := by
  decide +kernel
def t191307 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191307_ok : checkTreeNode 11 72 13 [1,6,0,4,9,11,8,0,2,3] [12,10] [] t191307 = true := by
  decide +kernel
def t191306 : CertTree := (.conflictDup 3 6 6 10)
theorem t191306_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,10,9,2,3] [] [] t191306 = true := by
  decide +kernel
def t191305 : CertTree := (.conflictDup 0 3 6 8)
theorem t191305_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,10,9,2,3] [] [] t191305 = true := by
  decide +kernel
def t191304 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t191304_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,10,9,2,3] [12] [] t191304 = true := by
  decide +kernel
def t191303 : CertTree := (.conflictDup 5 7 7 10)
theorem t191303_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,9,12,2,3] [11] [] t191303 = true := by
  decide +kernel
def t191302 : CertTree := (.conflictDup 1 3 4 6)
theorem t191302_ok : checkTreeNode 11 72 13 [1,6,12,4,10,8,9,0,2,3] [11] [] t191302 = true := by
  decide +kernel
def t191301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191301_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,9,0,2,3] [12,11] [] t191301 = true := by
  decide +kernel
def t191300 : CertTree := (.conflictDup 3 5 7 10)
theorem t191300_ok : checkTreeNode 11 72 13 [1,6,0,4,12,8,9,11,2,3] [10] [] t191300 = true := by
  decide +kernel
def t191299 : CertTree := (.conflictDup 2 4 7 10)
theorem t191299_ok : checkTreeNode 11 72 13 [1,6,12,4,0,8,9,11,2,3] [10] [] t191299 = true := by
  decide +kernel
def t191298 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191298_ok : checkTreeNode 11 72 13 [1,6,0,4,0,8,9,11,2,3] [12,10] [] t191298 = true := by
  decide +kernel
def t191297 : CertTree := (.conflictDup 5 7 7 10)
theorem t191297_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,9,12,2,3] [10] [] t191297 = true := by
  decide +kernel
def t191296 : CertTree := (.conflictDup 0 3 4 6)
theorem t191296_ok : checkTreeNode 11 72 13 [1,6,12,4,11,8,9,0,2,3] [10] [] t191296 = true := by
  decide +kernel
def t191295 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191295_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,9,0,2,3] [12,10] [] t191295 = true := by
  decide +kernel
def t191294 : CertTree := (.conflictDup 4 6 7 10)
theorem t191294_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,10,12,2,3] [11] [] t191294 = true := by
  decide +kernel
def t191293 : CertTree := (.conflictDup 1 3 5 7)
theorem t191293_ok : checkTreeNode 11 72 13 [1,6,12,4,9,8,10,0,2,3] [11] [] t191293 = true := by
  decide +kernel
def t191292 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191292_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,10,0,2,3] [12,11] [] t191292 = true := by
  decide +kernel
def t191291 : CertTree := (.conflictDup 4 6 7 10)
theorem t191291_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,11,12,2,3] [10] [] t191291 = true := by
  decide +kernel
def t191290 : CertTree := (.conflictDup 0 3 5 7)
theorem t191290_ok : checkTreeNode 11 72 13 [1,6,12,4,9,8,11,0,2,3] [10] [] t191290 = true := by
  decide +kernel
def t191289 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191289_ok : checkTreeNode 11 72 13 [1,6,0,4,9,8,11,0,2,3] [12,10] [] t191289 = true := by
  decide +kernel
def t191288 : CertTree := (.branch false t211829 [(2,t211830)])
theorem t191288_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,10,12,2,3] [9] [] t191288 = true := by
  dsimp only [t191288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211829_ok,t211830_ok]
  decide +kernel
def t191287 : CertTree := (.conflictDup 1 3 5 7)
theorem t191287_ok : checkTreeNode 11 72 13 [1,6,12,4,11,8,10,0,2,3] [9] [] t191287 = true := by
  decide +kernel
def t191286 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191286_ok : checkTreeNode 11 72 13 [1,6,0,4,11,8,10,0,2,3] [12,9] [] t191286 = true := by
  decide +kernel
def t191285 : CertTree := (.conflictDup 3 5 7 9)
theorem t191285_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,11,12,2,3] [9] [] t191285 = true := by
  decide +kernel
def t191284 : CertTree := (.conflictDup 0 3 5 7)
theorem t191284_ok : checkTreeNode 11 72 13 [1,6,12,4,10,8,11,0,2,3] [9] [] t191284 = true := by
  decide +kernel
def t191283 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191283_ok : checkTreeNode 11 72 13 [1,6,0,4,10,8,11,0,2,3] [12,9] [] t191283 = true := by
  decide +kernel
def t191282 : CertTree := (.branch false t211826 [(2,t211827),(5,t211828)])
theorem t191282_ok : checkTreeNode 11 72 13 [1,6,0,4,8,0,10,9,2,3] [] [] t191282 = true := by
  dsimp only [t191282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211826_ok,t211827_ok,t211828_ok]
  decide +kernel
def t191281 : CertTree := (.branch false t211823 [(2,t211824),(6,t211825)])
theorem t191281_ok : checkTreeNode 11 72 13 [1,6,0,4,8,10,0,9,2,3] [] [] t191281 = true := by
  dsimp only [t191281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211823_ok,t211824_ok,t211825_ok]
  decide +kernel
def t191280 : CertTree := (.branch false t211820 [(2,t211821),(7,t211822)])
theorem t191280_ok : checkTreeNode 11 72 13 [1,6,0,4,8,10,9,0,2,3] [11] [] t191280 = true := by
  dsimp only [t191280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211820_ok,t211821_ok,t211822_ok]
  decide +kernel
def t191279 : CertTree := (.branch false t211817 [(2,t211818),(7,t211819)])
theorem t191279_ok : checkTreeNode 11 72 13 [1,6,0,4,8,11,9,0,2,3] [10] [] t191279 = true := by
  dsimp only [t191279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211817_ok,t211818_ok,t211819_ok]
  decide +kernel
def t191278 : CertTree := (.branch false t211814 [(2,t211815),(7,t211816)])
theorem t191278_ok : checkTreeNode 11 72 13 [1,6,0,4,8,9,10,0,2,3] [11] [] t191278 = true := by
  dsimp only [t191278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211814_ok,t211815_ok,t211816_ok]
  decide +kernel
def t191277 : CertTree := (.branch false t211811 [(2,t211812),(7,t211813)])
theorem t191277_ok : checkTreeNode 11 72 13 [1,6,0,4,8,9,11,0,2,3] [10] [] t191277 = true := by
  dsimp only [t191277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211811_ok,t211812_ok,t211813_ok]
  decide +kernel
def t161856 : CertTree := (.branch false t191337 [(2,t191338),(4,t191339)])
theorem t161856_ok : checkTreeNode 11 72 12 [1,6,0,4,0,11,9,8,2,3] [] [] t161856 = true := by
  dsimp only [t161856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191337_ok,t191338_ok,t191339_ok]
  decide +kernel
def t161855 : CertTree := (.branch false t191334 [(2,t191335),(5,t191336)])
theorem t161855_ok : checkTreeNode 11 72 12 [1,6,0,4,11,0,9,8,2,3] [] [] t161855 = true := by
  dsimp only [t161855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191334_ok,t191335_ok,t191336_ok]
  decide +kernel
def t161854 : CertTree := (.conflictDup 0 4 6 10)
theorem t161854_ok : checkTreeNode 11 72 12 [1,6,11,4,0,0,9,8,2,3] [] [] t161854 = true := by
  decide +kernel
def t161853 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t161853_ok : checkTreeNode 11 72 12 [1,6,0,4,0,0,9,8,2,3] [11] [] t161853 = true := by
  decide +kernel
def t161852 : CertTree := (.branch false t191331 [(2,t191332),(4,t191333)])
theorem t161852_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,11,8,2,3] [] [] t161852 = true := by
  dsimp only [t161852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191331_ok,t191332_ok,t191333_ok]
  decide +kernel
def t161851 : CertTree := (.branch false t191328 [(2,t191329),(6,t191330)])
theorem t161851_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,0,8,2,3] [] [] t161851 = true := by
  dsimp only [t161851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191328_ok,t191329_ok,t191330_ok]
  decide +kernel
def t161850 : CertTree := (.branch false t191325 [(4,t191326),(6,t191327)])
theorem t161850_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,0,8,2,3] [] [] t161850 = true := by
  dsimp only [t161850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191325_ok,t191326_ok,t191327_ok]
  decide +kernel
def t161849 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t161849_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,0,8,2,3] [11] [] t161849 = true := by
  decide +kernel
def t161848 : CertTree := (.branch false t191322 [(2,t191323),(4,t191324)])
theorem t161848_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,8,9,2,3] [] [] t161848 = true := by
  dsimp only [t161848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191322_ok,t191323_ok,t191324_ok]
  decide +kernel
def t161847 : CertTree := (.conflictDup 3 5 7 10)
theorem t161847_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,8,10,2,3] [] [] t161847 = true := by
  decide +kernel
def t161846 : CertTree := (.conflictDup 2 4 7 10)
theorem t161846_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,8,10,2,3] [] [] t161846 = true := by
  decide +kernel
def t161845 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t161845_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,10,2,3] [11] [] t161845 = true := by
  decide +kernel
def t161844 : CertTree := (.conflictDup 4 6 6 8)
theorem t161844_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,8,11,2,3] [] [] t161844 = true := by
  decide +kernel
def t161843 : CertTree := (.conflictDup 1 3 5 7)
theorem t161843_ok : checkTreeNode 11 72 12 [1,6,11,4,10,9,8,0,2,3] [] [] t161843 = true := by
  decide +kernel
def t161842 : CertTree := (.branch false t191319 [(2,t191320),(7,t191321)])
theorem t161842_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,8,0,2,3] [11] [] t161842 = true := by
  dsimp only [t161842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191319_ok,t191320_ok,t191321_ok]
  decide +kernel
def t161841 : CertTree := (.branch false t191316 [(2,t191317),(4,t191318)])
theorem t161841_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,11,2,3] [10] [] t161841 = true := by
  dsimp only [t161841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191316_ok,t191317_ok,t191318_ok]
  decide +kernel
def t161840 : CertTree := (.branch false t191313 [(2,t191314),(7,t191315)])
theorem t161840_ok : checkTreeNode 11 72 12 [1,6,0,4,11,9,8,0,2,3] [10] [] t161840 = true := by
  dsimp only [t161840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191313_ok,t191314_ok,t191315_ok]
  decide +kernel
def t161839 : CertTree := (.conflictDup 1 3 5 7)
theorem t161839_ok : checkTreeNode 11 72 12 [1,6,11,4,0,9,8,0,2,3] [10] [] t161839 = true := by
  decide +kernel
def t161838 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161838_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,8,0,2,3] [11,10] [] t161838 = true := by
  decide +kernel
def t161837 : CertTree := (.conflictDup 4 6 6 9)
theorem t161837_ok : checkTreeNode 11 72 12 [1,6,0,4,9,11,8,10,2,3] [] [] t161837 = true := by
  decide +kernel
def t161836 : CertTree := (.conflictDup 2 4 7 10)
theorem t161836_ok : checkTreeNode 11 72 12 [1,6,11,4,9,0,8,10,2,3] [] [] t161836 = true := by
  decide +kernel
def t161835 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t161835_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,8,10,2,3] [11] [] t161835 = true := by
  decide +kernel
def t161834 : CertTree := (.conflictDup 3 5 7 9)
theorem t161834_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,8,11,2,3] [] [] t161834 = true := by
  decide +kernel
def t161833 : CertTree := (.conflictDup 0 3 5 7)
theorem t161833_ok : checkTreeNode 11 72 12 [1,6,11,4,9,10,8,0,2,3] [] [] t161833 = true := by
  decide +kernel
def t161832 : CertTree := (.branch false t191310 [(2,t191311),(7,t191312)])
theorem t161832_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,8,0,2,3] [11] [] t161832 = true := by
  dsimp only [t161832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191310_ok,t191311_ok,t191312_ok]
  decide +kernel
def t161831 : CertTree := (.conflictDup 1 3 7 10)
theorem t161831_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,8,11,2,3] [] [] t161831 = true := by
  decide +kernel
def t161830 : CertTree := (.conflictDup 1 4 4 6)
theorem t161830_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,8,0,2,3] [] [] t161830 = true := by
  decide +kernel
def t161829 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161829_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,8,0,2,3] [11] [] t161829 = true := by
  decide +kernel
def t161828 : CertTree := (.conflictDup 3 5 7 9)
theorem t161828_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,8,11,2,3] [10] [] t161828 = true := by
  decide +kernel
def t161827 : CertTree := (.branch false t191307 [(2,t191308),(7,t191309)])
theorem t161827_ok : checkTreeNode 11 72 12 [1,6,0,4,9,11,8,0,2,3] [10] [] t161827 = true := by
  dsimp only [t161827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191307_ok,t191308_ok,t191309_ok]
  decide +kernel
def t161826 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161826_ok : checkTreeNode 11 72 12 [1,6,11,4,9,0,8,0,2,3] [10] [] t161826 = true := by
  decide +kernel
def t161825 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t161825_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,8,0,2,3] [11,10] [] t161825 = true := by
  decide +kernel
def t161824 : CertTree := (.conflictDup 0 3 7 10)
theorem t161824_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,8,11,2,3] [] [] t161824 = true := by
  decide +kernel
def t161823 : CertTree := (.conflictDup 1 3 3 5)
theorem t161823_ok : checkTreeNode 11 72 12 [1,6,9,4,11,10,8,0,2,3] [] [] t161823 = true := by
  decide +kernel
def t161822 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t161822_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,8,0,2,3] [11] [] t161822 = true := by
  decide +kernel
def t161821 : CertTree := (.conflictDup 0 3 7 10)
theorem t161821_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,8,11,2,3] [] [] t161821 = true := by
  decide +kernel
def t161820 : CertTree := (.conflictDup 1 4 5 7)
theorem t161820_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,8,0,2,3] [] [] t161820 = true := by
  decide +kernel
def t161819 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161819_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,8,0,2,3] [11] [] t161819 = true := by
  decide +kernel
def t161818 : CertTree := (.branch false t191304 [(2,t191305),(4,t191306)])
theorem t161818_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,9,2,3] [] [] t161818 = true := by
  dsimp only [t161818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191304_ok,t191305_ok,t191306_ok]
  decide +kernel
def t161817 : CertTree := (.conflictDup 3 5 7 10)
theorem t161817_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,9,10,2,3] [] [] t161817 = true := by
  decide +kernel
def t161816 : CertTree := (.conflictDup 2 4 7 10)
theorem t161816_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,9,10,2,3] [] [] t161816 = true := by
  decide +kernel
def t161815 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t161815_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,10,2,3] [11] [] t161815 = true := by
  decide +kernel
def t161814 : CertTree := (.conflictDup 3 6 6 9)
theorem t161814_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,9,11,2,3] [] [] t161814 = true := by
  decide +kernel
def t161813 : CertTree := (.conflictDup 1 3 5 7)
theorem t161813_ok : checkTreeNode 11 72 12 [1,6,11,4,10,8,9,0,2,3] [] [] t161813 = true := by
  decide +kernel
def t161812 : CertTree := (.branch false t191301 [(2,t191302),(7,t191303)])
theorem t161812_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,9,0,2,3] [11] [] t161812 = true := by
  dsimp only [t161812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191301_ok,t191302_ok,t191303_ok]
  decide +kernel
def t161811 : CertTree := (.branch false t191298 [(2,t191299),(4,t191300)])
theorem t161811_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,11,2,3] [10] [] t161811 = true := by
  dsimp only [t161811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191298_ok,t191299_ok,t191300_ok]
  decide +kernel
def t161810 : CertTree := (.branch false t191295 [(2,t191296),(7,t191297)])
theorem t161810_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,9,0,2,3] [10] [] t161810 = true := by
  dsimp only [t161810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191295_ok,t191296_ok,t191297_ok]
  decide +kernel
def t161809 : CertTree := (.conflictDup 1 3 5 7)
theorem t161809_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,9,0,2,3] [10] [] t161809 = true := by
  decide +kernel
def t161808 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161808_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,9,0,2,3] [11,10] [] t161808 = true := by
  decide +kernel
def t161807 : CertTree := (.conflictDup 3 6 6 8)
theorem t161807_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,11,10,2,3] [] [] t161807 = true := by
  decide +kernel
def t161806 : CertTree := (.conflictDup 2 4 7 10)
theorem t161806_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,0,10,2,3] [] [] t161806 = true := by
  decide +kernel
def t161805 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t161805_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,10,2,3] [11] [] t161805 = true := by
  decide +kernel
def t161804 : CertTree := (.conflictDup 3 5 7 9)
theorem t161804_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,10,11,2,3] [] [] t161804 = true := by
  decide +kernel
def t161803 : CertTree := (.conflictDup 0 3 5 7)
theorem t161803_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,10,0,2,3] [] [] t161803 = true := by
  decide +kernel
def t161802 : CertTree := (.branch false t191292 [(2,t191293),(7,t191294)])
theorem t161802_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,10,0,2,3] [11] [] t161802 = true := by
  dsimp only [t161802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191292_ok,t191293_ok,t191294_ok]
  decide +kernel
def t161801 : CertTree := (.conflictDup 3 5 7 9)
theorem t161801_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,11,2,3] [10] [] t161801 = true := by
  decide +kernel
def t161800 : CertTree := (.branch false t191289 [(2,t191290),(7,t191291)])
theorem t161800_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,11,0,2,3] [10] [] t161800 = true := by
  dsimp only [t161800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191289_ok,t191290_ok,t191291_ok]
  decide +kernel
def t161799 : CertTree := (.conflictDup 1 3 4 6)
theorem t161799_ok : checkTreeNode 11 72 12 [1,6,11,4,9,8,0,0,2,3] [10] [] t161799 = true := by
  decide +kernel
def t161798 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161798_ok : checkTreeNode 11 72 12 [1,6,0,4,9,8,0,0,2,3] [11,10] [] t161798 = true := by
  decide +kernel
def t161797 : CertTree := (.conflictDup 0 3 7 10)
theorem t161797_ok : checkTreeNode 11 72 12 [1,6,9,4,0,8,10,11,2,3] [] [] t161797 = true := by
  decide +kernel
def t161796 : CertTree := (.conflictDup 1 4 4 6)
theorem t161796_ok : checkTreeNode 11 72 12 [1,6,9,4,11,8,10,0,2,3] [] [] t161796 = true := by
  decide +kernel
def t161795 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t161795_ok : checkTreeNode 11 72 12 [1,6,9,4,0,8,10,0,2,3] [11] [] t161795 = true := by
  decide +kernel
def t161794 : CertTree := (.conflictDup 0 3 7 10)
theorem t161794_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,0,11,2,3] [] [] t161794 = true := by
  decide +kernel
def t161793 : CertTree := (.conflictDup 1 4 5 7)
theorem t161793_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,11,0,2,3] [] [] t161793 = true := by
  decide +kernel
def t161792 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t161792_ok : checkTreeNode 11 72 12 [1,6,9,4,10,8,0,0,2,3] [11] [] t161792 = true := by
  decide +kernel
def t161791 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t161791_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,11,2,3] [9] [] t161791 = true := by
  decide +kernel
def t161790 : CertTree := (.branch false t191286 [(2,t191287),(7,t191288)])
theorem t161790_ok : checkTreeNode 11 72 12 [1,6,0,4,11,8,10,0,2,3] [9] [] t161790 = true := by
  dsimp only [t161790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191286_ok,t191287_ok,t191288_ok]
  decide +kernel
def t161789 : CertTree := (.conflictDup 0 3 5 7)
theorem t161789_ok : checkTreeNode 11 72 12 [1,6,11,4,0,8,10,0,2,3] [9] [] t161789 = true := by
  decide +kernel
def t161788 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161788_ok : checkTreeNode 11 72 12 [1,6,0,4,0,8,10,0,2,3] [11,9] [] t161788 = true := by
  decide +kernel
def t161787 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t161787_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,0,11,2,3] [9] [] t161787 = true := by
  decide +kernel
def t161786 : CertTree := (.branch false t191283 [(2,t191284),(7,t191285)])
theorem t161786_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,11,0,2,3] [9] [] t161786 = true := by
  dsimp only [t161786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191283_ok,t191284_ok,t191285_ok]
  decide +kernel
def t161785 : CertTree := (.conflictDup 0 3 4 6)
theorem t161785_ok : checkTreeNode 11 72 12 [1,6,11,4,10,8,0,0,2,3] [9] [] t161785 = true := by
  decide +kernel
def t161784 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161784_ok : checkTreeNode 11 72 12 [1,6,0,4,10,8,0,0,2,3] [11,9] [] t161784 = true := by
  decide +kernel
def t161783 : CertTree := (.advance 3 5 t191282)
theorem t161783_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,10,9,2,3] [] [] t161783 = true := by
  dsimp only [t161783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191282_ok]
  decide +kernel
def t161782 : CertTree := (.advance 3 5 t191281)
theorem t161782_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,0,9,2,3] [] [] t161782 = true := by
  dsimp only [t161782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191281_ok]
  decide +kernel
def t161781 : CertTree := (.conflictDup 3 6 6 9)
theorem t161781_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,9,11,2,3] [] [] t161781 = true := by
  decide +kernel
def t161780 : CertTree := (.conflictDup 0 3 4 6)
theorem t161780_ok : checkTreeNode 11 72 12 [1,6,11,4,8,10,9,0,2,3] [] [] t161780 = true := by
  decide +kernel
def t161779 : CertTree := (.advance 3 5 t191280)
theorem t161779_ok : checkTreeNode 11 72 12 [1,6,0,4,8,10,9,0,2,3] [11] [] t161779 = true := by
  dsimp only [t161779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191280_ok]
  decide +kernel
def t161778 : CertTree := (.conflictDup 1 3 7 10)
theorem t161778_ok : checkTreeNode 11 72 12 [1,6,10,4,8,0,9,11,2,3] [] [] t161778 = true := by
  decide +kernel
def t161777 : CertTree := (.conflictDup 1 4 5 7)
theorem t161777_ok : checkTreeNode 11 72 12 [1,6,10,4,8,11,9,0,2,3] [] [] t161777 = true := by
  decide +kernel
def t161776 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161776_ok : checkTreeNode 11 72 12 [1,6,10,4,8,0,9,0,2,3] [11] [] t161776 = true := by
  decide +kernel
def t161775 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t161775_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,9,11,2,3] [10] [] t161775 = true := by
  decide +kernel
def t161774 : CertTree := (.advance 3 5 t191279)
theorem t161774_ok : checkTreeNode 11 72 12 [1,6,0,4,8,11,9,0,2,3] [10] [] t161774 = true := by
  dsimp only [t161774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191279_ok]
  decide +kernel
def t161773 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161773_ok : checkTreeNode 11 72 12 [1,6,11,4,8,0,9,0,2,3] [10] [] t161773 = true := by
  decide +kernel
def t161772 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t161772_ok : checkTreeNode 11 72 12 [1,6,0,4,8,0,9,0,2,3] [11,10] [] t161772 = true := by
  decide +kernel
def t161771 : CertTree := (.conflictDup 3 6 6 8)
theorem t161771_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,10,11,2,3] [] [] t161771 = true := by
  decide +kernel
def t161770 : CertTree := (.conflictDup 1 3 4 6)
theorem t161770_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,10,0,2,3] [] [] t161770 = true := by
  decide +kernel
def t161769 : CertTree := (.advance 3 5 t191278)
theorem t161769_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,10,0,2,3] [11] [] t161769 = true := by
  dsimp only [t161769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191278_ok]
  decide +kernel
def t161768 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(4285,p 0x39ce)] [])
theorem t161768_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,11,2,3] [10] [] t161768 = true := by
  decide +kernel
def t161767 : CertTree := (.advance 3 5 t191277)
theorem t161767_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,11,0,2,3] [10] [] t161767 = true := by
  dsimp only [t161767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191277_ok]
  decide +kernel
def t161766 : CertTree := (.conflictDup 1 3 4 6)
theorem t161766_ok : checkTreeNode 11 72 12 [1,6,11,4,8,9,0,0,2,3] [10] [] t161766 = true := by
  decide +kernel
def t161765 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161765_ok : checkTreeNode 11 72 12 [1,6,0,4,8,9,0,0,2,3] [11,10] [] t161765 = true := by
  decide +kernel
def t161764 : CertTree := (.conflictDup 0 3 7 10)
theorem t161764_ok : checkTreeNode 11 72 12 [1,6,9,4,8,0,10,11,2,3] [] [] t161764 = true := by
  decide +kernel
def t161763 : CertTree := (.conflictDup 2 5 5 7)
theorem t161763_ok : checkTreeNode 11 72 12 [1,6,9,4,8,11,10,0,2,3] [] [] t161763 = true := by
  decide +kernel
def t161762 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161762_ok : checkTreeNode 11 72 12 [1,6,9,4,8,0,10,0,2,3] [11] [] t161762 = true := by
  decide +kernel
def t161761 : CertTree := (.conflictDup 0 3 7 10)
theorem t161761_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,0,11,2,3] [] [] t161761 = true := by
  decide +kernel
def t161760 : CertTree := (.conflictDup 2 5 5 7)
theorem t161760_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,11,0,2,3] [] [] t161760 = true := by
  decide +kernel
def t161759 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t161759_ok : checkTreeNode 11 72 12 [1,6,9,4,8,10,0,0,2,3] [11] [] t161759 = true := by
  decide +kernel
def t161758 : CertTree := (.conflictDup 3 5 7 9)
theorem t161758_ok : checkTreeNode 11 72 12 [1,6,8,4,9,0,10,11,2,3] [] [] t161758 = true := by
  decide +kernel
def t161757 : CertTree := (.conflictDup 2 5 5 7)
theorem t161757_ok : checkTreeNode 11 72 12 [1,6,8,4,9,11,10,0,2,3] [] [] t161757 = true := by
  decide +kernel
def t161756 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161756_ok : checkTreeNode 11 72 12 [1,6,8,4,9,0,10,0,2,3] [11] [] t161756 = true := by
  decide +kernel
def t125588 : CertTree := (.branch false t161853 [(2,t161854),(4,t161855),(5,t161856)])
theorem t125588_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,9,8,2,3] [] [] t125588 = true := by
  dsimp only [t125588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161853_ok,t161854_ok,t161855_ok,t161856_ok]
  decide +kernel
def t125587 : CertTree := (.branch false t161849 [(2,t161850),(4,t161851),(6,t161852)])
theorem t125587_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,0,8,2,3] [] [] t125587 = true := by
  dsimp only [t125587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161849_ok,t161850_ok,t161851_ok,t161852_ok]
  decide +kernel
def t125586 : CertTree := (.advance 7 9 t161848)
theorem t125586_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,8,9,2,3] [] [] t125586 = true := by
  dsimp only [t125586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161848_ok]
  decide +kernel
def t125585 : CertTree := (.conflictDup 3 5 7 10)
theorem t125585_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,8,9,2,3] [] [] t125585 = true := by
  decide +kernel
def t125584 : CertTree := (.conflictDup 2 4 7 10)
theorem t125584_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,8,9,2,3] [] [] t125584 = true := by
  decide +kernel
def t125583 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t125583_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,8,9,2,3] [10] [] t125583 = true := by
  decide +kernel
def t125582 : CertTree := (.branch false t161845 [(2,t161846),(4,t161847)])
theorem t125582_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,8,10,2,3] [] [] t125582 = true := by
  dsimp only [t125582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161845_ok,t161846_ok,t161847_ok]
  decide +kernel
def t125581 : CertTree := (.branch false t161842 [(2,t161843),(7,t161844)])
theorem t125581_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,8,0,2,3] [] [] t125581 = true := by
  dsimp only [t125581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161842_ok,t161843_ok,t161844_ok]
  decide +kernel
def t125580 : CertTree := (.conflictDup 0 3 5 7)
theorem t125580_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,8,0,2,3] [] [] t125580 = true := by
  decide +kernel
def t125579 : CertTree := (.branch false t161838 [(2,t161839),(4,t161840),(7,t161841)])
theorem t125579_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,8,0,2,3] [10] [] t125579 = true := by
  dsimp only [t125579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161838_ok,t161839_ok,t161840_ok,t161841_ok]
  decide +kernel
def t125578 : CertTree := (.branch false t161835 [(2,t161836),(5,t161837)])
theorem t125578_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,8,10,2,3] [] [] t125578 = true := by
  dsimp only [t125578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161835_ok,t161836_ok,t161837_ok]
  decide +kernel
def t125577 : CertTree := (.branch false t161832 [(2,t161833),(7,t161834)])
theorem t125577_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,8,0,2,3] [] [] t125577 = true := by
  dsimp only [t125577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161832_ok,t161833_ok,t161834_ok]
  decide +kernel
def t125576 : CertTree := (.branch false t161829 [(5,t161830),(7,t161831)])
theorem t125576_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,8,0,2,3] [] [] t125576 = true := by
  dsimp only [t125576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161829_ok,t161830_ok,t161831_ok]
  decide +kernel
def t125575 : CertTree := (.branch false t161825 [(2,t161826),(5,t161827),(7,t161828)])
theorem t125575_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,8,0,2,3] [10] [] t125575 = true := by
  dsimp only [t125575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161825_ok,t161826_ok,t161827_ok,t161828_ok]
  decide +kernel
def t125574 : CertTree := (.conflictDup 1 3 7 10)
theorem t125574_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,8,10,2,3] [] [] t125574 = true := by
  decide +kernel
def t125573 : CertTree := (.branch false t161822 [(4,t161823),(7,t161824)])
theorem t125573_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,8,0,2,3] [] [] t125573 = true := by
  dsimp only [t125573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161822_ok,t161823_ok,t161824_ok]
  decide +kernel
def t125572 : CertTree := (.branch false t161819 [(5,t161820),(7,t161821)])
theorem t125572_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,8,0,2,3] [] [] t125572 = true := by
  dsimp only [t125572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161819_ok,t161820_ok,t161821_ok]
  decide +kernel
def t125571 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t125571_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,8,0,2,3] [10] [] t125571 = true := by
  decide +kernel
def t125570 : CertTree := (.advance 7 9 t161818)
theorem t125570_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,9,2,3] [] [] t125570 = true := by
  dsimp only [t125570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161818_ok]
  decide +kernel
def t125569 : CertTree := (.conflictDup 3 5 7 10)
theorem t125569_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,9,2,3] [] [] t125569 = true := by
  decide +kernel
def t125568 : CertTree := (.conflictDup 2 4 7 10)
theorem t125568_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,9,2,3] [] [] t125568 = true := by
  decide +kernel
def t125567 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t125567_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,9,2,3] [10] [] t125567 = true := by
  decide +kernel
def t125566 : CertTree := (.branch false t161815 [(2,t161816),(4,t161817)])
theorem t125566_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,9,10,2,3] [] [] t125566 = true := by
  dsimp only [t125566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161815_ok,t161816_ok,t161817_ok]
  decide +kernel
def t125565 : CertTree := (.branch false t161812 [(2,t161813),(7,t161814)])
theorem t125565_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,9,0,2,3] [] [] t125565 = true := by
  dsimp only [t125565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161812_ok,t161813_ok,t161814_ok]
  decide +kernel
def t125564 : CertTree := (.conflictDup 0 3 5 7)
theorem t125564_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,9,0,2,3] [] [] t125564 = true := by
  decide +kernel
def t125563 : CertTree := (.branch false t161808 [(2,t161809),(4,t161810),(7,t161811)])
theorem t125563_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,9,0,2,3] [10] [] t125563 = true := by
  dsimp only [t125563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161808_ok,t161809_ok,t161810_ok,t161811_ok]
  decide +kernel
def t125562 : CertTree := (.branch false t161805 [(2,t161806),(6,t161807)])
theorem t125562_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,10,2,3] [] [] t125562 = true := by
  dsimp only [t125562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161805_ok,t161806_ok,t161807_ok]
  decide +kernel
def t125561 : CertTree := (.branch false t161802 [(2,t161803),(7,t161804)])
theorem t125561_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,10,0,2,3] [] [] t125561 = true := by
  dsimp only [t125561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161802_ok,t161803_ok,t161804_ok]
  decide +kernel
def t125560 : CertTree := (.conflictDup 0 3 4 6)
theorem t125560_ok : checkTreeNode 11 72 11 [1,6,10,4,9,8,0,0,2,3] [] [] t125560 = true := by
  decide +kernel
def t125559 : CertTree := (.branch false t161798 [(2,t161799),(6,t161800),(7,t161801)])
theorem t125559_ok : checkTreeNode 11 72 11 [1,6,0,4,9,8,0,0,2,3] [10] [] t125559 = true := by
  dsimp only [t125559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161798_ok,t161799_ok,t161800_ok,t161801_ok]
  decide +kernel
def t125558 : CertTree := (.conflictDup 1 3 7 10)
theorem t125558_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,0,10,2,3] [] [] t125558 = true := by
  decide +kernel
def t125557 : CertTree := (.branch false t161795 [(4,t161796),(7,t161797)])
theorem t125557_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,10,0,2,3] [] [] t125557 = true := by
  dsimp only [t125557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161795_ok,t161796_ok,t161797_ok]
  decide +kernel
def t125556 : CertTree := (.branch false t161792 [(6,t161793),(7,t161794)])
theorem t125556_ok : checkTreeNode 11 72 11 [1,6,9,4,10,8,0,0,2,3] [] [] t125556 = true := by
  dsimp only [t125556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161792_ok,t161793_ok,t161794_ok]
  decide +kernel
def t125555 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125555_ok : checkTreeNode 11 72 11 [1,6,9,4,0,8,0,0,2,3] [10] [] t125555 = true := by
  decide +kernel
def t125554 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t125554_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,10,2,3] [9] [] t125554 = true := by
  decide +kernel
def t125553 : CertTree := (.branch false t161788 [(2,t161789),(4,t161790),(7,t161791)])
theorem t125553_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,10,0,2,3] [9] [] t125553 = true := by
  dsimp only [t125553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161788_ok,t161789_ok,t161790_ok,t161791_ok]
  decide +kernel
def t125552 : CertTree := (.branch false t161784 [(2,t161785),(6,t161786),(7,t161787)])
theorem t125552_ok : checkTreeNode 11 72 11 [1,6,0,4,10,8,0,0,2,3] [9] [] t125552 = true := by
  dsimp only [t125552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161784_ok,t161785_ok,t161786_ok,t161787_ok]
  decide +kernel
def t125551 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125551_ok : checkTreeNode 11 72 11 [1,6,10,4,0,8,0,0,2,3] [9] [] t125551 = true := by
  decide +kernel
def t125550 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125550_ok : checkTreeNode 11 72 11 [1,6,0,4,0,8,0,0,2,3] [10,9] [] t125550 = true := by
  decide +kernel
def t125549 : CertTree := (.advance 7 9 t161783)
theorem t125549_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,10,9,2,3] [] [] t125549 = true := by
  dsimp only [t125549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161783_ok]
  decide +kernel
def t125548 : CertTree := (.advance 7 9 t161782)
theorem t125548_ok : checkTreeNode 11 72 11 [1,6,0,4,8,10,0,9,2,3] [] [] t125548 = true := by
  dsimp only [t125548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161782_ok]
  decide +kernel
def t125547 : CertTree := (.conflictDup 2 4 7 10)
theorem t125547_ok : checkTreeNode 11 72 11 [1,6,10,4,8,0,0,9,2,3] [] [] t125547 = true := by
  decide +kernel
def t125546 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t125546_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,0,9,2,3] [10] [] t125546 = true := by
  decide +kernel
def t125545 : CertTree := (.conflictDup 3 5 7 9)
theorem t125545_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,9,10,2,3] [] [] t125545 = true := by
  decide +kernel
def t125544 : CertTree := (.branch false t161779 [(2,t161780),(7,t161781)])
theorem t125544_ok : checkTreeNode 11 72 11 [1,6,0,4,8,10,9,0,2,3] [] [] t125544 = true := by
  dsimp only [t125544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161779_ok,t161780_ok,t161781_ok]
  decide +kernel
def t125543 : CertTree := (.branch false t161776 [(5,t161777),(7,t161778)])
theorem t125543_ok : checkTreeNode 11 72 11 [1,6,10,4,8,0,9,0,2,3] [] [] t125543 = true := by
  dsimp only [t125543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161776_ok,t161777_ok,t161778_ok]
  decide +kernel
def t125542 : CertTree := (.branch false t161772 [(2,t161773),(5,t161774),(7,t161775)])
theorem t125542_ok : checkTreeNode 11 72 11 [1,6,0,4,8,0,9,0,2,3] [10] [] t125542 = true := by
  dsimp only [t125542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161772_ok,t161773_ok,t161774_ok,t161775_ok]
  decide +kernel
def t125541 : CertTree := (.conflictDup 3 5 7 9)
theorem t125541_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,10,2,3] [] [] t125541 = true := by
  decide +kernel
def t125540 : CertTree := (.branch false t161769 [(2,t161770),(7,t161771)])
theorem t125540_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,10,0,2,3] [] [] t125540 = true := by
  dsimp only [t125540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161769_ok,t161770_ok,t161771_ok]
  decide +kernel
def t125539 : CertTree := (.conflictDup 0 3 4 6)
theorem t125539_ok : checkTreeNode 11 72 11 [1,6,10,4,8,9,0,0,2,3] [] [] t125539 = true := by
  decide +kernel
def t125538 : CertTree := (.branch false t161765 [(2,t161766),(6,t161767),(7,t161768)])
theorem t125538_ok : checkTreeNode 11 72 11 [1,6,0,4,8,9,0,0,2,3] [10] [] t125538 = true := by
  dsimp only [t125538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161765_ok,t161766_ok,t161767_ok,t161768_ok]
  decide +kernel
def t125537 : CertTree := (.conflictDup 1 3 7 10)
theorem t125537_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,0,10,2,3] [] [] t125537 = true := by
  decide +kernel
def t125536 : CertTree := (.branch false t161762 [(5,t161763),(7,t161764)])
theorem t125536_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,10,0,2,3] [] [] t125536 = true := by
  dsimp only [t125536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161762_ok,t161763_ok,t161764_ok]
  decide +kernel
def t125535 : CertTree := (.branch false t161759 [(6,t161760),(7,t161761)])
theorem t125535_ok : checkTreeNode 11 72 11 [1,6,9,4,8,10,0,0,2,3] [] [] t125535 = true := by
  dsimp only [t125535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161759_ok,t161760_ok,t161761_ok]
  decide +kernel
def t125534 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t125534_ok : checkTreeNode 11 72 11 [1,6,9,4,8,0,0,0,2,3] [10] [] t125534 = true := by
  decide +kernel
def t125533 : CertTree := (.conflictDup 0 3 7 10)
theorem t125533_ok : checkTreeNode 11 72 11 [1,6,8,4,0,0,9,10,2,3] [] [] t125533 = true := by
  decide +kernel
def t125532 : CertTree := (.conflictDup 0 4 5 7)
theorem t125532_ok : checkTreeNode 11 72 11 [1,6,8,4,0,10,9,0,2,3] [] [] t125532 = true := by
  decide +kernel
def t125531 : CertTree := (.conflictDup 1 3 3 5)
theorem t125531_ok : checkTreeNode 11 72 11 [1,6,8,4,10,0,9,0,2,3] [] [] t125531 = true := by
  decide +kernel
def t125530 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t125530_ok : checkTreeNode 11 72 11 [1,6,8,4,0,0,9,0,2,3] [10] [] t125530 = true := by
  decide +kernel
def t125529 : CertTree := (.conflictDup 0 3 7 10)
theorem t125529_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,0,10,2,3] [] [] t125529 = true := by
  decide +kernel
def t125528 : CertTree := (.conflictDup 0 4 5 7)
theorem t125528_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,10,0,2,3] [] [] t125528 = true := by
  decide +kernel
def t125527 : CertTree := (.conflictDup 0 4 4 6)
theorem t125527_ok : checkTreeNode 11 72 11 [1,6,8,4,10,9,0,0,2,3] [] [] t125527 = true := by
  decide +kernel
def t125526 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t125526_ok : checkTreeNode 11 72 11 [1,6,8,4,0,9,0,0,2,3] [10] [] t125526 = true := by
  decide +kernel
def t125525 : CertTree := (.conflictDup 0 3 7 10)
theorem t125525_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,0,10,2,3] [] [] t125525 = true := by
  decide +kernel
def t125524 : CertTree := (.branch false t161756 [(5,t161757),(7,t161758)])
theorem t125524_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,10,0,2,3] [] [] t125524 = true := by
  dsimp only [t125524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161756_ok,t161757_ok,t161758_ok]
  decide +kernel
def t125523 : CertTree := (.conflictDup 0 4 4 6)
theorem t125523_ok : checkTreeNode 11 72 11 [1,6,8,4,9,10,0,0,2,3] [] [] t125523 = true := by
  decide +kernel
def t125522 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t125522_ok : checkTreeNode 11 72 11 [1,6,8,4,9,0,0,0,2,3] [10] [] t125522 = true := by
  decide +kernel
def t86599 : CertTree := (.advance 7 9 t125588)
theorem t86599_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,9,8,2,3] [] [] t86599 = true := by
  dsimp only [t86599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125588_ok]
  decide +kernel
def t86598 : CertTree := (.advance 7 9 t125587)
theorem t86598_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,0,8,2,3] [] [] t86598 = true := by
  dsimp only [t86598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125587_ok]
  decide +kernel
def t86597 : CertTree := (.conflictDup 3 5 7 10)
theorem t86597_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,0,8,2,3] [] [] t86597 = true := by
  decide +kernel
def t86596 : CertTree := (.conflictDup 2 4 7 10)
theorem t86596_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,0,8,2,3] [] [] t86596 = true := by
  decide +kernel
def t86595 : CertTree := (.dual 4 [(1,p 0x1e696294824318818c2),(2,p 0x79a294a)] [])
theorem t86595_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,0,8,2,3] [9] [] t86595 = true := by
  decide +kernel
def t86594 : CertTree := (.branch false t125583 [(2,t125584),(4,t125585),(5,t125586)])
theorem t86594_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,8,9,2,3] [] [] t86594 = true := by
  dsimp only [t86594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125583_ok,t125584_ok,t125585_ok,t125586_ok]
  decide +kernel
def t86593 : CertTree := (.branch false t125579 [(2,t125580),(4,t125581),(7,t125582)])
theorem t86593_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,8,0,2,3] [] [] t86593 = true := by
  dsimp only [t86593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125579_ok,t125580_ok,t125581_ok,t125582_ok]
  decide +kernel
def t86592 : CertTree := (.branch false t125575 [(2,t125576),(5,t125577),(7,t125578)])
theorem t86592_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,8,0,2,3] [] [] t86592 = true := by
  dsimp only [t86592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125575_ok,t125576_ok,t125577_ok,t125578_ok]
  decide +kernel
def t86591 : CertTree := (.branch false t125571 [(4,t125572),(5,t125573),(7,t125574)])
theorem t86591_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,8,0,2,3] [] [] t86591 = true := by
  dsimp only [t86591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125571_ok,t125572_ok,t125573_ok,t125574_ok]
  decide +kernel
def t86590 : CertTree := (.dual 10002 [(1667,p 0x54a41c79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t86590_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,8,0,2,3] [9] [] t86590 = true := by
  decide +kernel
def t86589 : CertTree := (.branch false t125567 [(2,t125568),(4,t125569),(6,t125570)])
theorem t86589_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,9,2,3] [] [] t86589 = true := by
  dsimp only [t86589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125567_ok,t125568_ok,t125569_ok,t125570_ok]
  decide +kernel
def t86588 : CertTree := (.branch false t125563 [(2,t125564),(4,t125565),(7,t125566)])
theorem t86588_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,9,0,2,3] [] [] t86588 = true := by
  dsimp only [t86588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125563_ok,t125564_ok,t125565_ok,t125566_ok]
  decide +kernel
def t86587 : CertTree := (.branch false t125559 [(2,t125560),(6,t125561),(7,t125562)])
theorem t86587_ok : checkTreeNode 11 72 10 [1,6,0,4,9,8,0,0,2,3] [] [] t86587 = true := by
  dsimp only [t86587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125559_ok,t125560_ok,t125561_ok,t125562_ok]
  decide +kernel
def t86586 : CertTree := (.branch false t125555 [(4,t125556),(6,t125557),(7,t125558)])
theorem t86586_ok : checkTreeNode 11 72 10 [1,6,9,4,0,8,0,0,2,3] [] [] t86586 = true := by
  dsimp only [t86586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125555_ok,t125556_ok,t125557_ok,t125558_ok]
  decide +kernel
def t86585 : CertTree := (.branch false t125550 [(2,t125551),(4,t125552),(6,t125553),(7,t125554)])
theorem t86585_ok : checkTreeNode 11 72 10 [1,6,0,4,0,8,0,0,2,3] [9] [] t86585 = true := by
  dsimp only [t86585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125550_ok,t125551_ok,t125552_ok,t125553_ok,t125554_ok]
  decide +kernel
def t86584 : CertTree := (.branch false t125546 [(2,t125547),(5,t125548),(6,t125549)])
theorem t86584_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,9,2,3] [] [] t86584 = true := by
  dsimp only [t86584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125546_ok,t125547_ok,t125548_ok,t125549_ok]
  decide +kernel
def t86583 : CertTree := (.branch false t125542 [(2,t125543),(5,t125544),(7,t125545)])
theorem t86583_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,9,0,2,3] [] [] t86583 = true := by
  dsimp only [t86583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125542_ok,t125543_ok,t125544_ok,t125545_ok]
  decide +kernel
def t86582 : CertTree := (.branch false t125538 [(2,t125539),(6,t125540),(7,t125541)])
theorem t86582_ok : checkTreeNode 11 72 10 [1,6,0,4,8,9,0,0,2,3] [] [] t86582 = true := by
  dsimp only [t86582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125538_ok,t125539_ok,t125540_ok,t125541_ok]
  decide +kernel
def t86581 : CertTree := (.branch false t125534 [(5,t125535),(6,t125536),(7,t125537)])
theorem t86581_ok : checkTreeNode 11 72 10 [1,6,9,4,8,0,0,0,2,3] [] [] t86581 = true := by
  dsimp only [t86581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125534_ok,t125535_ok,t125536_ok,t125537_ok]
  decide +kernel
def t86580 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t86580_ok : checkTreeNode 11 72 10 [1,6,0,4,8,0,0,0,2,3] [9] [] t86580 = true := by
  decide +kernel
def t86579 : CertTree := (.conflictDup 1 3 7 10)
theorem t86579_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,0,9,2,3] [] [] t86579 = true := by
  decide +kernel
def t86578 : CertTree := (.branch false t125530 [(4,t125531),(5,t125532),(7,t125533)])
theorem t86578_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,9,0,2,3] [] [] t86578 = true := by
  dsimp only [t86578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125530_ok,t125531_ok,t125532_ok,t125533_ok]
  decide +kernel
def t86577 : CertTree := (.branch false t125526 [(4,t125527),(6,t125528),(7,t125529)])
theorem t86577_ok : checkTreeNode 11 72 10 [1,6,8,4,0,9,0,0,2,3] [] [] t86577 = true := by
  dsimp only [t86577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125526_ok,t125527_ok,t125528_ok,t125529_ok]
  decide +kernel
def t86576 : CertTree := (.branch false t125522 [(5,t125523),(6,t125524),(7,t125525)])
theorem t86576_ok : checkTreeNode 11 72 10 [1,6,8,4,9,0,0,0,2,3] [] [] t86576 = true := by
  dsimp only [t86576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125522_ok,t125523_ok,t125524_ok,t125525_ok]
  decide +kernel
def t86575 : CertTree := (.dual 30 [(1,p 0x5555511ca40c51852882942),(2,p 0x155513c62902946),(2,p 0xa9e79a2948),(1,p 0x79a294a)] [])
theorem t86575_ok : checkTreeNode 11 72 10 [1,6,8,4,0,0,0,0,2,3] [9] [] t86575 = true := by
  decide +kernel
def t52031 : CertTree := (.branch false t86595 [(2,t86596),(4,t86597),(5,t86598),(6,t86599)])
theorem t52031_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,8,2,3] [] [] t52031 = true := by
  dsimp only [t52031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86595_ok,t86596_ok,t86597_ok,t86598_ok,t86599_ok]
  decide +kernel
def t52030 : CertTree := (.branch false t86590 [(2,t86591),(4,t86592),(5,t86593),(7,t86594)])
theorem t52030_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,8,0,2,3] [] [] t52030 = true := by
  dsimp only [t52030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86590_ok,t86591_ok,t86592_ok,t86593_ok,t86594_ok]
  decide +kernel
def t52029 : CertTree := (.branch false t86585 [(2,t86586),(4,t86587),(6,t86588),(7,t86589)])
theorem t52029_ok : checkTreeNode 11 72 9 [1,6,0,4,0,8,0,0,2,3] [] [] t52029 = true := by
  dsimp only [t52029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86585_ok,t86586_ok,t86587_ok,t86588_ok,t86589_ok]
  decide +kernel
def t52028 : CertTree := (.branch false t86580 [(2,t86581),(5,t86582),(6,t86583),(7,t86584)])
theorem t52028_ok : checkTreeNode 11 72 9 [1,6,0,4,8,0,0,0,2,3] [] [] t52028 = true := by
  dsimp only [t52028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86580_ok,t86581_ok,t86582_ok,t86583_ok,t86584_ok]
  decide +kernel
def t52027 : CertTree := (.branch false t86575 [(4,t86576),(5,t86577),(6,t86578),(7,t86579)])
theorem t52027_ok : checkTreeNode 11 72 9 [1,6,8,4,0,0,0,0,2,3] [] [] t52027 = true := by
  dsimp only [t52027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86575_ok,t86576_ok,t86577_ok,t86578_ok,t86579_ok]
  decide +kernel
def t52026 : CertTree := (.dual 10003 [(714,p 0xaaa89e31482c418820c2),(715,p 0xaa679a31482c418820c2),(1428,p 0x2279a294a),(714,p 0x79a294a)] [])
theorem t52026_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,0,0,2,3] [8] [] t52026 = true := by
  decide +kernel
def t26710 : CertTree := (.branch false t52026 [(2,t52027),(4,t52028),(5,t52029),(6,t52030),(7,t52031)])
theorem t26710_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,0,0,2,3] [] [] t26710 = true := by
  dsimp only [t26710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52026_ok,t52027_ok,t52028_ok,t52029_ok,t52030_ok,t52031_ok]
  decide +kernel
def t11023 : CertTree := (.advance 0 2 t26710)
theorem t11023_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,0,2,3] [] [] t11023 = true := by
  dsimp only [t11023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26710_ok]
  decide +kernel
end Pure11L72
