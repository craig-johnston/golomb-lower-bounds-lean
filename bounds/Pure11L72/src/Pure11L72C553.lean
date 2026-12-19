import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223951 : CertTree := (.conflictDup 0 3 7 10)
theorem t223951_ok : checkTreeNode 11 72 15 [2,1,14,6,7,11,10,5,4,8] [] [] t223951 = true := by
  decide +kernel
def t223950 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223950_ok : checkTreeNode 11 72 15 [2,1,0,6,7,11,10,5,4,8] [14] [] t223950 = true := by
  decide +kernel
def t215516 : CertTree := (.conflictDup 1 4 6 9)
theorem t215516_ok : checkTreeNode 11 72 14 [2,1,13,7,11,8,12,5,4,6] [] [] t215516 = true := by
  decide +kernel
def t215515 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215515_ok : checkTreeNode 11 72 14 [2,1,0,7,11,8,12,5,4,6] [13] [] t215515 = true := by
  decide +kernel
def t215514 : CertTree := (.conflictDup 0 3 7 10)
theorem t215514_ok : checkTreeNode 11 72 14 [2,1,13,6,8,10,12,5,4,7] [] [] t215514 = true := by
  decide +kernel
def t215513 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215513_ok : checkTreeNode 11 72 14 [2,1,0,6,8,10,12,5,4,7] [13] [] t215513 = true := by
  decide +kernel
def t215512 : CertTree := (.branch false t223950 [(2,t223951)])
theorem t215512_ok : checkTreeNode 11 72 14 [2,1,0,6,7,11,10,5,4,8] [] [] t215512 = true := by
  dsimp only [t215512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223950_ok,t223951_ok]
  decide +kernel
def t198308 : CertTree := (.conflictDup 3 5 6 9)
theorem t198308_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,11,5,4,6] [] [] t198308 = true := by
  decide +kernel
def t198307 : CertTree := (.conflictDup 0 3 7 10)
theorem t198307_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,11,5,4,6] [] [] t198307 = true := by
  decide +kernel
def t198306 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198306_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,11,5,4,6] [12] [] t198306 = true := by
  decide +kernel
def t198305 : CertTree := (.conflictDup 3 5 5 7)
theorem t198305_ok : checkTreeNode 11 72 13 [2,1,0,8,11,7,12,5,4,6] [] [] t198305 = true := by
  decide +kernel
def t198304 : CertTree := (.conflictDup 0 3 7 10)
theorem t198304_ok : checkTreeNode 11 72 13 [2,1,12,8,11,7,0,5,4,6] [] [] t198304 = true := by
  decide +kernel
def t198303 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t198303_ok : checkTreeNode 11 72 13 [2,1,0,8,11,7,0,5,4,6] [12] [] t198303 = true := by
  decide +kernel
def t198302 : CertTree := (.conflictDup 4 6 6 10)
theorem t198302_ok : checkTreeNode 11 72 13 [2,1,0,7,11,12,8,5,4,6] [] [] t198302 = true := by
  decide +kernel
def t198301 : CertTree := (.conflictDup 0 3 7 10)
theorem t198301_ok : checkTreeNode 11 72 13 [2,1,12,7,11,0,8,5,4,6] [] [] t198301 = true := by
  decide +kernel
def t198300 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198300_ok : checkTreeNode 11 72 13 [2,1,0,7,11,0,8,5,4,6] [12] [] t198300 = true := by
  decide +kernel
def t198299 : CertTree := (.conflictDup 4 6 6 9)
theorem t198299_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,11,5,4,6] [] [] t198299 = true := by
  decide +kernel
def t198298 : CertTree := (.conflictDup 0 3 7 10)
theorem t198298_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,11,5,4,6] [] [] t198298 = true := by
  decide +kernel
def t198297 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198297_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,11,5,4,6] [12] [] t198297 = true := by
  decide +kernel
def t198296 : CertTree := (.branch false t215515 [(2,t215516)])
theorem t198296_ok : checkTreeNode 11 72 13 [2,1,0,7,11,8,12,5,4,6] [] [] t198296 = true := by
  dsimp only [t198296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215515_ok,t215516_ok]
  decide +kernel
def t198295 : CertTree := (.conflictDup 0 3 7 10)
theorem t198295_ok : checkTreeNode 11 72 13 [2,1,12,7,11,8,0,5,4,6] [] [] t198295 = true := by
  decide +kernel
def t198294 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t198294_ok : checkTreeNode 11 72 13 [2,1,0,7,11,8,0,5,4,6] [12] [] t198294 = true := by
  decide +kernel
def t198293 : CertTree := (.conflictDup 3 5 5 7)
theorem t198293_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,12,5,4,7] [] [] t198293 = true := by
  decide +kernel
def t198292 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t198292_ok : checkTreeNode 11 72 13 [2,1,12,10,8,6,0,5,4,7] [] [] t198292 = true := by
  decide +kernel
def t198291 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198291_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,0,5,4,7] [12] [] t198291 = true := by
  decide +kernel
def t198290 : CertTree := (.conflictDup 0 5 6 10)
theorem t198290_ok : checkTreeNode 11 72 13 [2,1,12,8,7,6,11,5,4,10] [] [] t198290 = true := by
  decide +kernel
def t198289 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198289_ok : checkTreeNode 11 72 13 [2,1,0,8,7,6,11,5,4,10] [12] [] t198289 = true := by
  decide +kernel
def t198288 : CertTree := (.conflictDup 3 6 6 10)
theorem t198288_ok : checkTreeNode 11 72 13 [2,1,0,8,6,12,10,5,4,7] [] [] t198288 = true := by
  decide +kernel
def t198287 : CertTree := (.conflictDup 2 5 6 10)
theorem t198287_ok : checkTreeNode 11 72 13 [2,1,12,8,6,0,10,5,4,7] [] [] t198287 = true := by
  decide +kernel
def t198286 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198286_ok : checkTreeNode 11 72 13 [2,1,0,8,6,0,10,5,4,7] [12] [] t198286 = true := by
  decide +kernel
def t198285 : CertTree := (.conflictDup 3 5 5 7)
theorem t198285_ok : checkTreeNode 11 72 13 [2,1,0,6,12,10,8,5,4,7] [] [] t198285 = true := by
  decide +kernel
def t198284 : CertTree := (.conflictDup 1 3 6 8)
theorem t198284_ok : checkTreeNode 11 72 13 [2,1,12,6,0,10,8,5,4,7] [] [] t198284 = true := by
  decide +kernel
def t198283 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198283_ok : checkTreeNode 11 72 13 [2,1,0,6,0,10,8,5,4,7] [12] [] t198283 = true := by
  decide +kernel
def t198282 : CertTree := (.conflictDup 3 6 6 10)
theorem t198282_ok : checkTreeNode 11 72 13 [2,1,0,6,12,8,10,5,4,7] [] [] t198282 = true := by
  decide +kernel
def t198281 : CertTree := (.conflictDup 1 4 6 9)
theorem t198281_ok : checkTreeNode 11 72 13 [2,1,12,6,0,8,10,5,4,7] [] [] t198281 = true := by
  decide +kernel
def t198280 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198280_ok : checkTreeNode 11 72 13 [2,1,0,6,0,8,10,5,4,7] [12] [] t198280 = true := by
  decide +kernel
def t198279 : CertTree := (.conflictDup 3 6 6 10)
theorem t198279_ok : checkTreeNode 11 72 13 [2,1,0,6,8,12,10,5,4,7] [] [] t198279 = true := by
  decide +kernel
def t198278 : CertTree := (.conflictDup 2 5 6 10)
theorem t198278_ok : checkTreeNode 11 72 13 [2,1,12,6,8,0,10,5,4,7] [] [] t198278 = true := by
  decide +kernel
def t198277 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198277_ok : checkTreeNode 11 72 13 [2,1,0,6,8,0,10,5,4,7] [12] [] t198277 = true := by
  decide +kernel
def t198276 : CertTree := (.branch false t215513 [(2,t215514)])
theorem t198276_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,12,5,4,7] [] [] t198276 = true := by
  dsimp only [t198276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215513_ok,t215514_ok]
  decide +kernel
def t198275 : CertTree := (.conflictDup 2 4 4 6)
theorem t198275_ok : checkTreeNode 11 72 13 [2,1,12,6,8,10,0,5,4,7] [] [] t198275 = true := by
  decide +kernel
def t198274 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198274_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,0,5,4,7] [12] [] t198274 = true := by
  decide +kernel
def t198273 : CertTree := (.advance 3 5 t215512)
theorem t198273_ok : checkTreeNode 11 72 13 [2,1,0,6,7,11,10,5,4,8] [] [] t198273 = true := by
  dsimp only [t198273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215512_ok]
  decide +kernel
def t170675 : CertTree := (.branch false t198306 [(2,t198307),(4,t198308)])
theorem t170675_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,11,5,4,6] [] [] t170675 = true := by
  dsimp only [t170675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198306_ok,t198307_ok,t198308_ok]
  decide +kernel
def t170674 : CertTree := (.branch false t198303 [(2,t198304),(6,t198305)])
theorem t170674_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,0,5,4,6] [] [] t170674 = true := by
  dsimp only [t170674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198303_ok,t198304_ok,t198305_ok]
  decide +kernel
def t170673 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t170673_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,0,5,4,6] [] [] t170673 = true := by
  decide +kernel
def t170672 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t170672_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,0,5,4,6] [11] [] t170672 = true := by
  decide +kernel
def t170671 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t170671_ok : checkTreeNode 11 72 12 [2,1,0,7,0,11,8,5,4,6] [] [] t170671 = true := by
  decide +kernel
def t170670 : CertTree := (.branch false t198300 [(2,t198301),(5,t198302)])
theorem t170670_ok : checkTreeNode 11 72 12 [2,1,0,7,11,0,8,5,4,6] [] [] t170670 = true := by
  dsimp only [t170670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198300_ok,t198301_ok,t198302_ok]
  decide +kernel
def t170669 : CertTree := (.dual 1 [(1,p 0x318c)] [])
theorem t170669_ok : checkTreeNode 11 72 12 [2,1,11,7,0,0,8,5,4,6] [] [] t170669 = true := by
  decide +kernel
def t170668 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t170668_ok : checkTreeNode 11 72 12 [2,1,0,7,0,0,8,5,4,6] [11] [] t170668 = true := by
  decide +kernel
def t170667 : CertTree := (.branch false t198297 [(2,t198298),(4,t198299)])
theorem t170667_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,11,5,4,6] [] [] t170667 = true := by
  dsimp only [t170667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198297_ok,t198298_ok,t198299_ok]
  decide +kernel
def t170666 : CertTree := (.branch false t198294 [(2,t198295),(6,t198296)])
theorem t170666_ok : checkTreeNode 11 72 12 [2,1,0,7,11,8,0,5,4,6] [] [] t170666 = true := by
  dsimp only [t170666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198294_ok,t198295_ok,t198296_ok]
  decide +kernel
def t170665 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t170665_ok : checkTreeNode 11 72 12 [2,1,11,7,0,8,0,5,4,6] [] [] t170665 = true := by
  decide +kernel
def t170664 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t170664_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,0,5,4,6] [11] [] t170664 = true := by
  decide +kernel
def t170663 : CertTree := (.branch false t198291 [(2,t198292),(6,t198293)])
theorem t170663_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,0,5,4,7] [] [] t170663 = true := by
  dsimp only [t170663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198291_ok,t198292_ok,t198293_ok]
  decide +kernel
def t170662 : CertTree := (.branch false t198289 [(2,t198290)])
theorem t170662_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,11,5,4,10] [] [] t170662 = true := by
  dsimp only [t170662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198289_ok,t198290_ok]
  decide +kernel
def t170661 : CertTree := (.conflictDup 0 3 8 10)
theorem t170661_ok : checkTreeNode 11 72 12 [2,1,11,8,7,6,0,5,4,10] [] [] t170661 = true := by
  decide +kernel
def t170660 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170660_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,0,5,4,10] [11] [] t170660 = true := by
  decide +kernel
def t170659 : CertTree := (.conflictDup 4 6 7 10)
theorem t170659_ok : checkTreeNode 11 72 12 [2,1,0,7,11,6,10,5,4,8] [] [] t170659 = true := by
  decide +kernel
def t170658 : CertTree := (.conflictDup 1 3 8 10)
theorem t170658_ok : checkTreeNode 11 72 12 [2,1,11,7,0,6,10,5,4,8] [] [] t170658 = true := by
  decide +kernel
def t170657 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170657_ok : checkTreeNode 11 72 12 [2,1,0,7,0,6,10,5,4,8] [11] [] t170657 = true := by
  decide +kernel
def t170656 : CertTree := (.branch false t198286 [(2,t198287),(5,t198288)])
theorem t170656_ok : checkTreeNode 11 72 12 [2,1,0,8,6,0,10,5,4,7] [] [] t170656 = true := by
  dsimp only [t170656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198286_ok,t198287_ok,t198288_ok]
  decide +kernel
def t170655 : CertTree := (.conflictDup 3 5 6 8)
theorem t170655_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,11,5,4,8] [] [] t170655 = true := by
  decide +kernel
def t170654 : CertTree := (.conflictDup 1 3 8 10)
theorem t170654_ok : checkTreeNode 11 72 12 [2,1,11,10,6,7,0,5,4,8] [] [] t170654 = true := by
  decide +kernel
def t170653 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170653_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,0,5,4,8] [11] [] t170653 = true := by
  decide +kernel
def t170652 : CertTree := (.conflictDup 4 6 7 10)
theorem t170652_ok : checkTreeNode 11 72 12 [2,1,0,7,6,11,10,5,4,8] [] [] t170652 = true := by
  decide +kernel
def t170651 : CertTree := (.conflictDup 1 3 8 10)
theorem t170651_ok : checkTreeNode 11 72 12 [2,1,11,7,6,0,10,5,4,8] [] [] t170651 = true := by
  decide +kernel
def t170650 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170650_ok : checkTreeNode 11 72 12 [2,1,0,7,6,0,10,5,4,8] [11] [] t170650 = true := by
  decide +kernel
def t170649 : CertTree := (.conflictDup 4 6 6 8)
theorem t170649_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,11,5,4,8] [] [] t170649 = true := by
  decide +kernel
def t170648 : CertTree := (.conflictDup 1 3 8 10)
theorem t170648_ok : checkTreeNode 11 72 12 [2,1,11,7,6,10,0,5,4,8] [] [] t170648 = true := by
  decide +kernel
def t170647 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170647_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,0,5,4,8] [11] [] t170647 = true := by
  decide +kernel
def t170646 : CertTree := (.branch false t198283 [(2,t198284),(4,t198285)])
theorem t170646_ok : checkTreeNode 11 72 12 [2,1,0,6,0,10,8,5,4,7] [] [] t170646 = true := by
  dsimp only [t170646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198283_ok,t198284_ok,t198285_ok]
  decide +kernel
def t170645 : CertTree := (.branch false t198280 [(2,t198281),(4,t198282)])
theorem t170645_ok : checkTreeNode 11 72 12 [2,1,0,6,0,8,10,5,4,7] [] [] t170645 = true := by
  dsimp only [t170645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198280_ok,t198281_ok,t198282_ok]
  decide +kernel
def t170644 : CertTree := (.branch false t198277 [(2,t198278),(5,t198279)])
theorem t170644_ok : checkTreeNode 11 72 12 [2,1,0,6,8,0,10,5,4,7] [] [] t170644 = true := by
  dsimp only [t170644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198277_ok,t198278_ok,t198279_ok]
  decide +kernel
def t170643 : CertTree := (.branch false t198274 [(2,t198275),(6,t198276)])
theorem t170643_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,0,5,4,7] [] [] t170643 = true := by
  dsimp only [t170643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198274_ok,t198275_ok,t198276_ok]
  decide +kernel
def t170642 : CertTree := (.advance 8 10 t198273)
theorem t170642_ok : checkTreeNode 11 72 12 [2,1,0,6,7,11,10,5,4,8] [] [] t170642 = true := by
  dsimp only [t170642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198273_ok]
  decide +kernel
def t170641 : CertTree := (.conflictDup 1 3 8 10)
theorem t170641_ok : checkTreeNode 11 72 12 [2,1,11,6,7,0,10,5,4,8] [] [] t170641 = true := by
  decide +kernel
def t170640 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170640_ok : checkTreeNode 11 72 12 [2,1,0,6,7,0,10,5,4,8] [11] [] t170640 = true := by
  decide +kernel
def t170639 : CertTree := (.conflictDup 5 7 7 10)
theorem t170639_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,11,5,4,10] [] [] t170639 = true := by
  decide +kernel
def t170638 : CertTree := (.conflictDup 0 3 8 10)
theorem t170638_ok : checkTreeNode 11 72 12 [2,1,11,6,7,8,0,5,4,10] [] [] t170638 = true := by
  decide +kernel
def t170637 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170637_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,0,5,4,10] [11] [] t170637 = true := by
  decide +kernel
def t134697 : CertTree := (.branch false t170672 [(2,t170673),(4,t170674),(6,t170675)])
theorem t134697_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,0,5,4,6] [] [] t134697 = true := by
  dsimp only [t134697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170672_ok,t170673_ok,t170674_ok,t170675_ok]
  decide +kernel
def t134696 : CertTree := (.branch false t170668 [(2,t170669),(4,t170670),(5,t170671)])
theorem t134696_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,8,5,4,6] [] [] t134696 = true := by
  dsimp only [t134696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170668_ok,t170669_ok,t170670_ok,t170671_ok]
  decide +kernel
def t134695 : CertTree := (.branch false t170664 [(2,t170665),(4,t170666),(6,t170667)])
theorem t134695_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,0,5,4,6] [] [] t134695 = true := by
  dsimp only [t134695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170664_ok,t170665_ok,t170666_ok,t170667_ok]
  decide +kernel
def t134694 : CertTree := (.conflictDup 5 7 7 10)
theorem t134694_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,10,5,4,7] [] [] t134694 = true := by
  decide +kernel
def t134693 : CertTree := (.advance 8 10 t170663)
theorem t134693_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,0,5,4,7] [] [] t134693 = true := by
  dsimp only [t134693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170663_ok]
  decide +kernel
def t134692 : CertTree := (.conflictDup 1 3 8 10)
theorem t134692_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,0,5,4,7] [] [] t134692 = true := by
  decide +kernel
def t134691 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134691_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,0,5,4,7] [10] [] t134691 = true := by
  decide +kernel
def t134690 : CertTree := (.conflictDup 5 7 7 10)
theorem t134690_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,10,5,4,7] [] [] t134690 = true := by
  decide +kernel
def t134689 : CertTree := (.conflictDup 4 6 7 10)
theorem t134689_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,0,5,4,7] [] [] t134689 = true := by
  decide +kernel
def t134688 : CertTree := (.conflictDup 1 3 8 10)
theorem t134688_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,0,5,4,7] [] [] t134688 = true := by
  decide +kernel
def t134687 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134687_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,0,5,4,7] [10] [] t134687 = true := by
  decide +kernel
def t134686 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t134686_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,10,5,4,8] [] [] t134686 = true := by
  decide +kernel
def t134685 : CertTree := (.conflictDup 3 5 7 10)
theorem t134685_ok : checkTreeNode 11 72 11 [2,1,0,10,7,6,0,5,4,8] [] [] t134685 = true := by
  decide +kernel
def t134684 : CertTree := (.conflictDup 0 3 4 6)
theorem t134684_ok : checkTreeNode 11 72 11 [2,1,10,0,7,6,0,5,4,8] [] [] t134684 = true := by
  decide +kernel
def t134683 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134683_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,0,5,4,8] [10] [] t134683 = true := by
  decide +kernel
def t134682 : CertTree := (.branch false t170660 [(2,t170661),(6,t170662)])
theorem t134682_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,5,4,10] [] [] t134682 = true := by
  dsimp only [t134682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170660_ok,t170661_ok,t170662_ok]
  decide +kernel
def t134681 : CertTree := (.conflictDup 3 5 6 8)
theorem t134681_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,10,5,4,0] [] [] t134681 = true := by
  decide +kernel
def t134680 : CertTree := (.conflictDup 0 3 4 6)
theorem t134680_ok : checkTreeNode 11 72 11 [2,1,10,8,7,6,0,5,4,0] [] [] t134680 = true := by
  decide +kernel
def t134679 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134679_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,5,4,0] [10] [] t134679 = true := by
  decide +kernel
def t134678 : CertTree := (.branch false t170657 [(2,t170658),(4,t170659)])
theorem t134678_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,10,5,4,8] [] [] t134678 = true := by
  dsimp only [t134678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170657_ok,t170658_ok,t170659_ok]
  decide +kernel
def t134677 : CertTree := (.conflictDup 3 5 7 10)
theorem t134677_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,0,5,4,8] [] [] t134677 = true := by
  decide +kernel
def t134676 : CertTree := (.conflictDup 2 4 7 10)
theorem t134676_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,0,5,4,8] [] [] t134676 = true := by
  decide +kernel
def t134675 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134675_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,0,5,4,8] [10] [] t134675 = true := by
  decide +kernel
def t134674 : CertTree := (.conflictDup 4 6 8 10)
theorem t134674_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,5,4,10] [] [] t134674 = true := by
  decide +kernel
def t134673 : CertTree := (.conflictDup 3 5 6 8)
theorem t134673_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,10,5,4,0] [] [] t134673 = true := by
  decide +kernel
def t134672 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134672_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,0,5,4,0] [] [] t134672 = true := by
  decide +kernel
def t134671 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134671_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,5,4,0] [10] [] t134671 = true := by
  decide +kernel
def t134670 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t134670_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,10,5,4,7] [] [] t134670 = true := by
  decide +kernel
def t134669 : CertTree := (.conflictDup 3 5 7 10)
theorem t134669_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,0,5,4,7] [] [] t134669 = true := by
  decide +kernel
def t134668 : CertTree := (.conflictDup 1 3 8 10)
theorem t134668_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,0,5,4,7] [] [] t134668 = true := by
  decide +kernel
def t134667 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134667_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,0,5,4,7] [10] [] t134667 = true := by
  decide +kernel
def t134666 : CertTree := (.advance 8 10 t170656)
theorem t134666_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,10,5,4,7] [] [] t134666 = true := by
  dsimp only [t134666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170656_ok]
  decide +kernel
def t134665 : CertTree := (.conflictDup 4 6 7 10)
theorem t134665_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,0,5,4,7] [] [] t134665 = true := by
  decide +kernel
def t134664 : CertTree := (.conflictDup 1 3 8 10)
theorem t134664_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,0,5,4,7] [] [] t134664 = true := by
  decide +kernel
def t134663 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134663_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,0,5,4,7] [10] [] t134663 = true := by
  decide +kernel
def t134662 : CertTree := (.conflictDup 5 7 7 10)
theorem t134662_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,10,5,4,8] [] [] t134662 = true := by
  decide +kernel
def t134661 : CertTree := (.branch false t170653 [(2,t170654),(6,t170655)])
theorem t134661_ok : checkTreeNode 11 72 11 [2,1,0,10,6,7,0,5,4,8] [] [] t134661 = true := by
  dsimp only [t134661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170653_ok,t170654_ok,t170655_ok]
  decide +kernel
def t134660 : CertTree := (.conflictDup 0 3 4 6)
theorem t134660_ok : checkTreeNode 11 72 11 [2,1,10,0,6,7,0,5,4,8] [] [] t134660 = true := by
  decide +kernel
def t134659 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134659_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,0,5,4,8] [10] [] t134659 = true := by
  decide +kernel
def t134658 : CertTree := (.conflictDup 3 5 8 10)
theorem t134658_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,5,4,10] [] [] t134658 = true := by
  decide +kernel
def t134657 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t134657_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,10,5,4,0] [] [] t134657 = true := by
  decide +kernel
def t134656 : CertTree := (.conflictDup 0 3 4 6)
theorem t134656_ok : checkTreeNode 11 72 11 [2,1,10,8,6,7,0,5,4,0] [] [] t134656 = true := by
  decide +kernel
def t134655 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134655_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,5,4,0] [10] [] t134655 = true := by
  decide +kernel
def t134654 : CertTree := (.branch false t170650 [(2,t170651),(5,t170652)])
theorem t134654_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,10,5,4,8] [] [] t134654 = true := by
  dsimp only [t134654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170650_ok,t170651_ok,t170652_ok]
  decide +kernel
def t134653 : CertTree := (.branch false t170647 [(2,t170648),(6,t170649)])
theorem t134653_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,0,5,4,8] [] [] t134653 = true := by
  dsimp only [t134653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170647_ok,t170648_ok,t170649_ok]
  decide +kernel
def t134652 : CertTree := (.conflictDup 2 4 7 10)
theorem t134652_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,0,5,4,8] [] [] t134652 = true := by
  decide +kernel
def t134651 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134651_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,0,5,4,8] [10] [] t134651 = true := by
  decide +kernel
def t134650 : CertTree := (.conflictDup 4 6 8 10)
theorem t134650_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,5,4,10] [] [] t134650 = true := by
  decide +kernel
def t134649 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t134649_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,10,5,4,0] [] [] t134649 = true := by
  decide +kernel
def t134648 : CertTree := (.conflictDup 0 3 3 5)
theorem t134648_ok : checkTreeNode 11 72 11 [2,1,10,7,6,8,0,5,4,0] [] [] t134648 = true := by
  decide +kernel
def t134647 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134647_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,5,4,0] [10] [] t134647 = true := by
  decide +kernel
def t134646 : CertTree := (.advance 8 10 t170646)
theorem t134646_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,8,5,4,7] [] [] t134646 = true := by
  dsimp only [t134646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170646_ok]
  decide +kernel
def t134645 : CertTree := (.conflictDup 3 5 7 10)
theorem t134645_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,8,5,4,7] [] [] t134645 = true := by
  decide +kernel
def t134644 : CertTree := (.conflictDup 1 3 8 10)
theorem t134644_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,8,5,4,7] [] [] t134644 = true := by
  decide +kernel
def t134643 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134643_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,8,5,4,7] [10] [] t134643 = true := by
  decide +kernel
def t134642 : CertTree := (.advance 8 10 t170645)
theorem t134642_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,10,5,4,7] [] [] t134642 = true := by
  dsimp only [t134642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170645_ok]
  decide +kernel
def t134641 : CertTree := (.conflictDup 3 5 7 10)
theorem t134641_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,0,5,4,7] [] [] t134641 = true := by
  decide +kernel
def t134640 : CertTree := (.conflictDup 1 3 8 10)
theorem t134640_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,0,5,4,7] [] [] t134640 = true := by
  decide +kernel
def t134639 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134639_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,0,5,4,7] [10] [] t134639 = true := by
  decide +kernel
def t134638 : CertTree := (.advance 8 10 t170644)
theorem t134638_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,10,5,4,7] [] [] t134638 = true := by
  dsimp only [t134638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170644_ok]
  decide +kernel
def t134637 : CertTree := (.advance 8 10 t170643)
theorem t134637_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,0,5,4,7] [] [] t134637 = true := by
  dsimp only [t134637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170643_ok]
  decide +kernel
def t134636 : CertTree := (.conflictDup 1 3 8 10)
theorem t134636_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,0,5,4,7] [] [] t134636 = true := by
  decide +kernel
def t134635 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134635_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,0,5,4,7] [10] [] t134635 = true := by
  decide +kernel
def t134634 : CertTree := (.conflictDup 5 7 7 10)
theorem t134634_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,10,5,4,8] [] [] t134634 = true := by
  decide +kernel
def t134633 : CertTree := (.conflictDup 4 6 7 10)
theorem t134633_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,0,5,4,8] [] [] t134633 = true := by
  decide +kernel
def t134632 : CertTree := (.conflictDup 1 4 7 10)
theorem t134632_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,0,5,4,8] [] [] t134632 = true := by
  decide +kernel
def t134631 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134631_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,0,5,4,8] [10] [] t134631 = true := by
  decide +kernel
def t134630 : CertTree := (.conflictDup 3 5 8 10)
theorem t134630_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,5,4,10] [] [] t134630 = true := by
  decide +kernel
def t134629 : CertTree := (.conflictDup 4 6 6 8)
theorem t134629_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,10,5,4,0] [] [] t134629 = true := by
  decide +kernel
def t134628 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134628_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,0,5,4,0] [] [] t134628 = true := by
  decide +kernel
def t134627 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134627_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,5,4,0] [10] [] t134627 = true := by
  decide +kernel
def t134626 : CertTree := (.branch false t170640 [(2,t170641),(5,t170642)])
theorem t134626_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,10,5,4,8] [] [] t134626 = true := by
  dsimp only [t134626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170640_ok,t170641_ok,t170642_ok]
  decide +kernel
def t134625 : CertTree := (.conflictDup 4 6 7 10)
theorem t134625_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,0,5,4,8] [] [] t134625 = true := by
  decide +kernel
def t134624 : CertTree := (.conflictDup 1 4 7 10)
theorem t134624_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,0,5,4,8] [] [] t134624 = true := by
  decide +kernel
def t134623 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134623_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,0,5,4,8] [10] [] t134623 = true := by
  decide +kernel
def t134622 : CertTree := (.branch false t170637 [(2,t170638),(6,t170639)])
theorem t134622_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,5,4,10] [] [] t134622 = true := by
  dsimp only [t134622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170637_ok,t170638_ok,t170639_ok]
  decide +kernel
def t134621 : CertTree := (.conflictDup 4 6 6 8)
theorem t134621_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,10,5,4,0] [] [] t134621 = true := by
  decide +kernel
def t134620 : CertTree := (.conflictDup 0 3 3 5)
theorem t134620_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,0,5,4,0] [] [] t134620 = true := by
  decide +kernel
def t134619 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t134619_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,5,4,0] [10] [] t134619 = true := by
  decide +kernel
def t95788 : CertTree := (.advance 8 10 t134697)
theorem t95788_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,5,4,6] [] [] t95788 = true := by
  dsimp only [t95788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134697_ok]
  decide +kernel
def t95787 : CertTree := (.advance 8 10 t134696)
theorem t95787_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,8,5,4,6] [] [] t95787 = true := by
  dsimp only [t95787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134696_ok]
  decide +kernel
def t95786 : CertTree := (.advance 8 10 t134695)
theorem t95786_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,5,4,6] [] [] t95786 = true := by
  dsimp only [t95786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134695_ok]
  decide +kernel
def t95785 : CertTree := (.branch false t134691 [(2,t134692),(3,t134693),(6,t134694)])
theorem t95785_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,5,4,7] [] [] t95785 = true := by
  dsimp only [t95785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134691_ok,t134692_ok,t134693_ok,t134694_ok]
  decide +kernel
def t95784 : CertTree := (.branch false t134687 [(2,t134688),(4,t134689),(6,t134690)])
theorem t95784_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,5,4,7] [] [] t95784 = true := by
  dsimp only [t95784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134687_ok,t134688_ok,t134689_ok,t134690_ok]
  decide +kernel
def t95783 : CertTree := (.branch false t134683 [(2,t134684),(3,t134685),(6,t134686)])
theorem t95783_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,0,5,4,8] [] [] t95783 = true := by
  dsimp only [t95783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134683_ok,t134684_ok,t134685_ok,t134686_ok]
  decide +kernel
def t95782 : CertTree := (.branch false t134679 [(2,t134680),(6,t134681),(9,t134682)])
theorem t95782_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,5,4,0] [] [] t95782 = true := by
  dsimp only [t95782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134679_ok,t134680_ok,t134681_ok,t134682_ok]
  decide +kernel
def t95781 : CertTree := (.branch false t134675 [(2,t134676),(4,t134677),(6,t134678)])
theorem t95781_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,5,4,8] [] [] t95781 = true := by
  dsimp only [t95781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134675_ok,t134676_ok,t134677_ok,t134678_ok]
  decide +kernel
def t95780 : CertTree := (.branch false t134671 [(2,t134672),(6,t134673),(9,t134674)])
theorem t95780_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,5,4,0] [] [] t95780 = true := by
  dsimp only [t95780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134671_ok,t134672_ok,t134673_ok,t134674_ok]
  decide +kernel
def t95779 : CertTree := (.branch false t134667 [(2,t134668),(3,t134669),(6,t134670)])
theorem t95779_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,5,4,7] [] [] t95779 = true := by
  dsimp only [t95779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134667_ok,t134668_ok,t134669_ok,t134670_ok]
  decide +kernel
def t95778 : CertTree := (.branch false t134663 [(2,t134664),(5,t134665),(6,t134666)])
theorem t95778_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,5,4,7] [] [] t95778 = true := by
  dsimp only [t95778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134663_ok,t134664_ok,t134665_ok,t134666_ok]
  decide +kernel
def t95777 : CertTree := (.branch false t134659 [(2,t134660),(3,t134661),(6,t134662)])
theorem t95777_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,0,5,4,8] [] [] t95777 = true := by
  dsimp only [t95777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134659_ok,t134660_ok,t134661_ok,t134662_ok]
  decide +kernel
def t95776 : CertTree := (.branch false t134655 [(2,t134656),(6,t134657),(9,t134658)])
theorem t95776_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,5,4,0] [] [] t95776 = true := by
  dsimp only [t95776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134655_ok,t134656_ok,t134657_ok,t134658_ok]
  decide +kernel
def t95775 : CertTree := (.branch false t134651 [(2,t134652),(5,t134653),(6,t134654)])
theorem t95775_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,0,5,4,8] [] [] t95775 = true := by
  dsimp only [t95775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134651_ok,t134652_ok,t134653_ok,t134654_ok]
  decide +kernel
def t95774 : CertTree := (.branch false t134647 [(2,t134648),(6,t134649),(9,t134650)])
theorem t95774_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,5,4,0] [] [] t95774 = true := by
  dsimp only [t95774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134647_ok,t134648_ok,t134649_ok,t134650_ok]
  decide +kernel
def t95773 : CertTree := (.branch false t134643 [(2,t134644),(4,t134645),(5,t134646)])
theorem t95773_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,8,5,4,7] [] [] t95773 = true := by
  dsimp only [t95773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134643_ok,t134644_ok,t134645_ok,t134646_ok]
  decide +kernel
def t95772 : CertTree := (.branch false t134639 [(2,t134640),(4,t134641),(6,t134642)])
theorem t95772_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,5,4,7] [] [] t95772 = true := by
  dsimp only [t95772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134639_ok,t134640_ok,t134641_ok,t134642_ok]
  decide +kernel
def t95771 : CertTree := (.branch false t134635 [(2,t134636),(5,t134637),(6,t134638)])
theorem t95771_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,5,4,7] [] [] t95771 = true := by
  dsimp only [t95771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134635_ok,t134636_ok,t134637_ok,t134638_ok]
  decide +kernel
def t95770 : CertTree := (.branch false t134631 [(2,t134632),(4,t134633),(6,t134634)])
theorem t95770_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,5,4,8] [] [] t95770 = true := by
  dsimp only [t95770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134631_ok,t134632_ok,t134633_ok,t134634_ok]
  decide +kernel
def t95769 : CertTree := (.branch false t134627 [(2,t134628),(6,t134629),(9,t134630)])
theorem t95769_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,5,4,0] [] [] t95769 = true := by
  dsimp only [t95769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134627_ok,t134628_ok,t134629_ok,t134630_ok]
  decide +kernel
def t95768 : CertTree := (.branch false t134623 [(2,t134624),(5,t134625),(6,t134626)])
theorem t95768_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,0,5,4,8] [] [] t95768 = true := by
  dsimp only [t95768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134623_ok,t134624_ok,t134625_ok,t134626_ok]
  decide +kernel
def t95767 : CertTree := (.branch false t134619 [(2,t134620),(6,t134621),(9,t134622)])
theorem t95767_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,5,4,0] [] [] t95767 = true := by
  dsimp only [t95767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134619_ok,t134620_ok,t134621_ok,t134622_ok]
  decide +kernel
def t58486 : CertTree := (.conflictDup 5 7 7 10)
theorem t58486_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,5,4,6] [] [] t58486 = true := by
  decide +kernel
def t58485 : CertTree := (.conflictDup 4 6 7 10)
theorem t58485_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,5,4,6] [] [] t58485 = true := by
  decide +kernel
def t58484 : CertTree := (.advance 7 9 t95788)
theorem t58484_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,5,4,6] [] [] t58484 = true := by
  dsimp only [t58484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95788_ok]
  decide +kernel
def t58483 : CertTree := (.conflictDup 1 3 7 9)
theorem t58483_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,5,4,6] [] [] t58483 = true := by
  decide +kernel
def t58482 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58482_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,5,4,6] [8] [] t58482 = true := by
  decide +kernel
def t58481 : CertTree := (.dual 10001 [(1667,p 0x78c628b1c318818c2),(1666,p 0xc630b1c318818c2),(3334,p 0x63182108)] [])
theorem t58481_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,5,4,6] [] [] t58481 = true := by
  decide +kernel
def t58480 : CertTree := (.conflictDup 4 6 7 10)
theorem t58480_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,5,4,6] [] [] t58480 = true := by
  decide +kernel
def t58479 : CertTree := (.conflictDup 3 5 7 10)
theorem t58479_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,5,4,6] [] [] t58479 = true := by
  decide +kernel
def t58478 : CertTree := (.conflictDup 1 3 7 9)
theorem t58478_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,5,4,6] [] [] t58478 = true := by
  decide +kernel
def t58477 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58477_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,5,4,6] [8] [] t58477 = true := by
  decide +kernel
def t58476 : CertTree := (.advance 7 9 t95787)
theorem t58476_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,5,4,6] [] [] t58476 = true := by
  dsimp only [t58476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95787_ok]
  decide +kernel
def t58475 : CertTree := (.advance 7 9 t95786)
theorem t58475_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,5,4,6] [] [] t58475 = true := by
  dsimp only [t58475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95786_ok]
  decide +kernel
def t58474 : CertTree := (.conflictDup 3 5 7 10)
theorem t58474_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,5,4,6] [] [] t58474 = true := by
  decide +kernel
def t58473 : CertTree := (.conflictDup 2 4 7 10)
theorem t58473_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,5,4,6] [] [] t58473 = true := by
  decide +kernel
def t58472 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58472_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,5,4,6] [8] [] t58472 = true := by
  decide +kernel
def t58471 : CertTree := (.dual 9999 [(1111,p 0x44f24418820c2),(370,p 0x3cb24418820c2),(371,p 0x3491c318818c2)] [])
theorem t58471_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,5,4,7] [] [] t58471 = true := by
  decide +kernel
def t58470 : CertTree := (.advance 7 9 t95785)
theorem t58470_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,5,4,7] [] [] t58470 = true := by
  dsimp only [t58470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95785_ok]
  decide +kernel
def t58469 : CertTree := (.advance 7 9 t95784)
theorem t58469_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,5,4,7] [] [] t58469 = true := by
  dsimp only [t58469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95784_ok]
  decide +kernel
def t58468 : CertTree := (.conflictDup 0 3 8 10)
theorem t58468_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,5,4,7] [] [] t58468 = true := by
  decide +kernel
def t58467 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58467_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,5,4,7] [8] [] t58467 = true := by
  decide +kernel
def t58466 : CertTree := (.advance 7 9 t95783)
theorem t58466_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,5,4,8] [] [] t58466 = true := by
  dsimp only [t58466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95783_ok]
  decide +kernel
def t58465 : CertTree := (.conflictDup 4 6 6 8)
theorem t58465_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,5,4,0] [] [] t58465 = true := by
  decide +kernel
def t58464 : CertTree := (.advance 7 9 t95782)
theorem t58464_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,5,4,0] [] [] t58464 = true := by
  dsimp only [t58464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95782_ok]
  decide +kernel
def t58463 : CertTree := (.conflictDup 1 3 7 9)
theorem t58463_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,5,4,0] [] [] t58463 = true := by
  decide +kernel
def t58462 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58462_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,5,4,0] [8] [] t58462 = true := by
  decide +kernel
def t58461 : CertTree := (.advance 7 9 t95781)
theorem t58461_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,5,4,8] [] [] t58461 = true := by
  dsimp only [t58461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95781_ok]
  decide +kernel
def t58460 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58460_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,5,4,0] [] [] t58460 = true := by
  decide +kernel
def t58459 : CertTree := (.advance 7 9 t95780)
theorem t58459_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,5,4,0] [] [] t58459 = true := by
  dsimp only [t58459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95780_ok]
  decide +kernel
def t58458 : CertTree := (.conflictDup 1 3 7 9)
theorem t58458_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,5,4,0] [] [] t58458 = true := by
  decide +kernel
def t58457 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58457_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,5,4,0] [8] [] t58457 = true := by
  decide +kernel
def t58456 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t58456_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,5,4,7] [] [] t58456 = true := by
  decide +kernel
def t58455 : CertTree := (.advance 7 9 t95779)
theorem t58455_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,5,4,7] [] [] t58455 = true := by
  dsimp only [t58455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95779_ok]
  decide +kernel
def t58454 : CertTree := (.advance 7 9 t95778)
theorem t58454_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,5,4,7] [] [] t58454 = true := by
  dsimp only [t58454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95778_ok]
  decide +kernel
def t58453 : CertTree := (.conflictDup 0 3 8 10)
theorem t58453_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,5,4,7] [] [] t58453 = true := by
  decide +kernel
def t58452 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58452_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,5,4,7] [8] [] t58452 = true := by
  decide +kernel
def t58451 : CertTree := (.advance 7 9 t95777)
theorem t58451_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,5,4,8] [] [] t58451 = true := by
  dsimp only [t58451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95777_ok]
  decide +kernel
def t58450 : CertTree := (.conflictDup 4 6 6 8)
theorem t58450_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,5,4,0] [] [] t58450 = true := by
  decide +kernel
def t58449 : CertTree := (.advance 7 9 t95776)
theorem t58449_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,5,4,0] [] [] t58449 = true := by
  dsimp only [t58449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95776_ok]
  decide +kernel
def t58448 : CertTree := (.conflictDup 1 3 7 9)
theorem t58448_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,5,4,0] [] [] t58448 = true := by
  decide +kernel
def t58447 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t58447_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,5,4,0] [8] [] t58447 = true := by
  decide +kernel
def t58446 : CertTree := (.advance 7 9 t95775)
theorem t58446_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,5,4,8] [] [] t58446 = true := by
  dsimp only [t58446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95775_ok]
  decide +kernel
def t58445 : CertTree := (.conflictDup 3 5 6 8)
theorem t58445_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,5,4,0] [] [] t58445 = true := by
  decide +kernel
def t58444 : CertTree := (.advance 7 9 t95774)
theorem t58444_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,5,4,0] [] [] t58444 = true := by
  dsimp only [t58444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95774_ok]
  decide +kernel
def t58443 : CertTree := (.conflictDup 1 3 7 9)
theorem t58443_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,5,4,0] [] [] t58443 = true := by
  decide +kernel
def t58442 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58442_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,5,4,0] [8] [] t58442 = true := by
  decide +kernel
def t58441 : CertTree := (.advance 7 9 t95773)
theorem t58441_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,5,4,7] [] [] t58441 = true := by
  dsimp only [t58441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95773_ok]
  decide +kernel
def t58440 : CertTree := (.advance 7 9 t95772)
theorem t58440_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,5,4,7] [] [] t58440 = true := by
  dsimp only [t58440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95772_ok]
  decide +kernel
def t58439 : CertTree := (.advance 7 9 t95771)
theorem t58439_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,5,4,7] [] [] t58439 = true := by
  dsimp only [t58439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95771_ok]
  decide +kernel
def t58438 : CertTree := (.conflictDup 0 3 8 10)
theorem t58438_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,5,4,7] [] [] t58438 = true := by
  decide +kernel
def t58437 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58437_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,5,4,7] [8] [] t58437 = true := by
  decide +kernel
def t58436 : CertTree := (.conflictDup 6 8 8 10)
theorem t58436_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,5,4,8] [] [] t58436 = true := by
  decide +kernel
def t58435 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58435_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,7,5,4,0] [] [] t58435 = true := by
  decide +kernel
def t58434 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t58434_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,7,5,4,0] [] [] t58434 = true := by
  decide +kernel
def t58433 : CertTree := (.conflictDup 1 3 7 9)
theorem t58433_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,7,5,4,0] [] [] t58433 = true := by
  decide +kernel
def t58432 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t58432_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,5,4,0] [8] [] t58432 = true := by
  decide +kernel
def t58431 : CertTree := (.advance 7 9 t95770)
theorem t58431_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,5,4,8] [] [] t58431 = true := by
  dsimp only [t58431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95770_ok]
  decide +kernel
def t58430 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58430_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,5,4,0] [] [] t58430 = true := by
  decide +kernel
def t58429 : CertTree := (.advance 7 9 t95769)
theorem t58429_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,5,4,0] [] [] t58429 = true := by
  dsimp only [t58429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95769_ok]
  decide +kernel
def t58428 : CertTree := (.conflictDup 1 3 7 9)
theorem t58428_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,5,4,0] [] [] t58428 = true := by
  decide +kernel
def t58427 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t58427_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,5,4,0] [8] [] t58427 = true := by
  decide +kernel
def t58426 : CertTree := (.advance 7 9 t95768)
theorem t58426_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,5,4,8] [] [] t58426 = true := by
  dsimp only [t58426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95768_ok]
  decide +kernel
def t58425 : CertTree := (.conflictDup 3 5 6 8)
theorem t58425_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,5,4,0] [] [] t58425 = true := by
  decide +kernel
def t58424 : CertTree := (.advance 7 9 t95767)
theorem t58424_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,5,4,0] [] [] t58424 = true := by
  dsimp only [t58424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95767_ok]
  decide +kernel
def t58423 : CertTree := (.conflictDup 1 3 7 9)
theorem t58423_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,5,4,0] [] [] t58423 = true := by
  decide +kernel
def t58422 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t58422_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,5,4,0] [8] [] t58422 = true := by
  decide +kernel
def t29885 : CertTree := (.dual 10000 [(1667,p 0xf2cb1c318818c2),(1666,p 0xd2c91c318818c2),(5000,p 0x6962108)] [])
theorem t29885_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,5,4,6] [] [] t29885 = true := by
  decide +kernel
def t29884 : CertTree := (.branch false t58482 [(2,t58483),(3,t58484),(4,t58485),(6,t58486)])
theorem t29884_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,5,4,6] [] [] t29884 = true := by
  dsimp only [t29884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58482_ok,t58483_ok,t58484_ok,t58485_ok,t58486_ok]
  decide +kernel
def t29883 : CertTree := (.branch false t58477 [(2,t58478),(3,t58479),(5,t58480),(6,t58481)])
theorem t29883_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,5,4,6] [] [] t29883 = true := by
  dsimp only [t29883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58477_ok,t58478_ok,t58479_ok,t58480_ok,t58481_ok]
  decide +kernel
def t29882 : CertTree := (.branch false t58472 [(2,t58473),(4,t58474),(5,t58475),(6,t58476)])
theorem t29882_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,5,4,6] [] [] t29882 = true := by
  dsimp only [t29882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58472_ok,t58473_ok,t58474_ok,t58475_ok,t58476_ok]
  decide +kernel
def t29881 : CertTree := (.conflictDup 0 3 8 10)
theorem t29881_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,5,4,6] [] [] t29881 = true := by
  decide +kernel
def t29880 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t29880_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,5,4,6] [7] [] t29880 = true := by
  decide +kernel
def t29879 : CertTree := (.branch false t58467 [(2,t58468),(3,t58469),(4,t58470),(6,t58471)])
theorem t29879_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,5,4,7] [] [] t29879 = true := by
  dsimp only [t29879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58467_ok,t58468_ok,t58469_ok,t58470_ok,t58471_ok]
  decide +kernel
def t29878 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29878_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,5,4,0] [] [] t29878 = true := by
  decide +kernel
def t29877 : CertTree := (.branch false t58462 [(2,t58463),(3,t58464),(6,t58465),(9,t58466)])
theorem t29877_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,5,4,0] [] [] t29877 = true := by
  dsimp only [t29877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58462_ok,t58463_ok,t58464_ok,t58465_ok,t58466_ok]
  decide +kernel
def t29876 : CertTree := (.branch false t58457 [(2,t58458),(4,t58459),(6,t58460),(9,t58461)])
theorem t29876_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,5,4,0] [] [] t29876 = true := by
  dsimp only [t29876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58457_ok,t58458_ok,t58459_ok,t58460_ok,t58461_ok]
  decide +kernel
def t29875 : CertTree := (.dual 8 [(1,p 0x15294914a4111ce61a58a41842082102),(1,p 0x2a52924473986922106),(2,p 0x14a50739c294a),(1,p 0x5294)] [])
theorem t29875_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,5,4,0] [] [] t29875 = true := by
  decide +kernel
def t29874 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t29874_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,5,4,0] [7] [] t29874 = true := by
  decide +kernel
def t29873 : CertTree := (.branch false t58452 [(2,t58453),(3,t58454),(5,t58455),(6,t58456)])
theorem t29873_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,5,4,7] [] [] t29873 = true := by
  dsimp only [t29873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58452_ok,t58453_ok,t58454_ok,t58455_ok,t58456_ok]
  decide +kernel
def t29872 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t29872_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,5,4,0] [] [] t29872 = true := by
  decide +kernel
def t29871 : CertTree := (.branch false t58447 [(2,t58448),(3,t58449),(6,t58450),(9,t58451)])
theorem t29871_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,5,4,0] [] [] t29871 = true := by
  dsimp only [t29871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58447_ok,t58448_ok,t58449_ok,t58450_ok,t58451_ok]
  decide +kernel
def t29870 : CertTree := (.branch false t58442 [(2,t58443),(5,t58444),(6,t58445),(9,t58446)])
theorem t29870_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,5,4,0] [] [] t29870 = true := by
  dsimp only [t29870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58442_ok,t58443_ok,t58444_ok,t58445_ok,t58446_ok]
  decide +kernel
def t29869 : CertTree := (.dual 16 [(1,p 0x15294914a4134c831468a41852082902),(1,p 0xa94a48f3463142108),(5,p 0x2a52923c63182108),(1,p 0x52943c63182108)] [])
theorem t29869_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,5,4,0] [] [] t29869 = true := by
  decide +kernel
def t29868 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29868_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,5,4,0] [7] [] t29868 = true := by
  decide +kernel
def t29867 : CertTree := (.branch false t58437 [(2,t58438),(4,t58439),(5,t58440),(6,t58441)])
theorem t29867_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,5,4,7] [] [] t29867 = true := by
  dsimp only [t29867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58437_ok,t58438_ok,t58439_ok,t58440_ok,t58441_ok]
  decide +kernel
def t29866 : CertTree := (.branch false t58432 [(2,t58433),(4,t58434),(5,t58435),(9,t58436)])
theorem t29866_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,5,4,0] [] [] t29866 = true := by
  dsimp only [t29866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58432_ok,t58433_ok,t58434_ok,t58435_ok,t58436_ok]
  decide +kernel
def t29865 : CertTree := (.branch false t58427 [(2,t58428),(4,t58429),(6,t58430),(9,t58431)])
theorem t29865_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,5,4,0] [] [] t29865 = true := by
  dsimp only [t29865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58427_ok,t58428_ok,t58429_ok,t58430_ok,t58431_ok]
  decide +kernel
def t29864 : CertTree := (.branch false t58422 [(2,t58423),(5,t58424),(6,t58425),(9,t58426)])
theorem t29864_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,5,4,0] [] [] t29864 = true := by
  dsimp only [t29864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58422_ok,t58423_ok,t58424_ok,t58425_ok,t58426_ok]
  decide +kernel
def t29863 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29863_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,5,4,0] [] [] t29863 = true := by
  decide +kernel
def t29862 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29862_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,5,4,0] [7] [] t29862 = true := by
  decide +kernel
def t12332 : CertTree := (.branch false t29880 [(2,t29881),(3,t29882),(4,t29883),(5,t29884),(6,t29885)])
theorem t12332_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,5,4,6] [] [] t12332 = true := by
  dsimp only [t12332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29880_ok,t29881_ok,t29882_ok,t29883_ok,t29884_ok,t29885_ok]
  decide +kernel
def t12331 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t12331_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,6,5,4,0] [] [] t12331 = true := by
  decide +kernel
def t12330 : CertTree := (.branch false t29874 [(2,t29875),(3,t29876),(4,t29877),(6,t29878),(9,t29879)])
theorem t12330_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,5,4,0] [] [] t12330 = true := by
  dsimp only [t12330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29874_ok,t29875_ok,t29876_ok,t29877_ok,t29878_ok,t29879_ok]
  decide +kernel
def t12329 : CertTree := (.branch false t29868 [(2,t29869),(3,t29870),(5,t29871),(6,t29872),(9,t29873)])
theorem t12329_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,5,4,0] [] [] t12329 = true := by
  dsimp only [t12329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29868_ok,t29869_ok,t29870_ok,t29871_ok,t29872_ok,t29873_ok]
  decide +kernel
def t12328 : CertTree := (.branch false t29862 [(2,t29863),(4,t29864),(5,t29865),(6,t29866),(9,t29867)])
theorem t12328_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,5,4,0] [] [] t12328 = true := by
  dsimp only [t12328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29862_ok,t29863_ok,t29864_ok,t29865_ok,t29866_ok,t29867_ok]
  decide +kernel
def t12327 : CertTree := (.conflictDup 0 3 7 9)
theorem t12327_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,5,4,0] [] [] t12327 = true := by
  decide +kernel
def t12326 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t12326_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,5,4,0] [6] [] t12326 = true := by
  decide +kernel
def t3860 : CertTree := (.dual 9 [(1,p 0x55555544731439882c518828c2),(1,p 0xaa689e318c),(1,p 0x154c8420318c),(1,p 0x2a4a52)] [])
theorem t3860_ok : checkTreeNode 11 72 6 [3,1,0,2,5,0,0,0,0,0] [] [] t3860 = true := by
  decide +kernel
def t3859 : CertTree := (.dual 30 [(1,p 0x5555555511ca40c51852882942),(2,p 0x155555513c62902946),(2,p 0xaaaa9e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t3859_ok : checkTreeNode 11 72 6 [3,1,5,2,0,0,0,0,0,0] [] [] t3859 = true := by
  decide +kernel
def t3858 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t3858_ok : checkTreeNode 11 72 6 [3,1,0,2,0,0,0,0,0,0] [5] [] t3858 = true := by
  decide +kernel
def t3851 : CertTree := (.dual 1 [(1,p 0x2689e6962108)] [])
theorem t3851_ok : checkTreeNode 11 72 6 [2,1,5,0,0,0,0,0,0,4] [] [] t3851 = true := by
  decide +kernel
def t3850 : CertTree := (.dual 30 [(1,p 0x55555544f34518828c2),(2,p 0x5555513cd2c418820c2),(2,p 0x5553cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t3850_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,0,0,0,4] [5] [] t3850 = true := by
  decide +kernel
def t3848 : CertTree := (.branch false t12326 [(2,t12327),(3,t12328),(4,t12329),(5,t12330),(6,t12331),(9,t12332)])
theorem t3848_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,0,5,4,0] [] [] t3848 = true := by
  dsimp only [t3848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12326_ok,t12327_ok,t12328_ok,t12329_ok,t12330_ok,t12331_ok,t12332_ok]
  decide +kernel
end Pure11L72
