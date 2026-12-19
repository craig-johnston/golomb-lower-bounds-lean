import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230017 : CertTree := (.conflictDup 0 4 7 10)
theorem t230017_ok : checkTreeNode 11 72 18 [1,3,12,10,8,6,5,17,7,2] [13] [] t230017 = true := by
  decide +kernel
def t230016 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230016_ok : checkTreeNode 11 72 18 [1,3,12,10,8,6,5,0,7,2] [17,13] [] t230016 = true := by
  decide +kernel
def t229047 : CertTree := (.conflictDup 5 8 8 10)
theorem t229047_ok : checkTreeNode 11 72 17 [1,3,10,9,8,7,5,6,16,2] [] [] t229047 = true := by
  decide +kernel
def t229046 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229046_ok : checkTreeNode 11 72 17 [1,3,10,9,8,7,5,6,0,2] [16] [] t229046 = true := by
  decide +kernel
def t229045 : CertTree := (.branch false t230016 [(7,t230017)])
theorem t229045_ok : checkTreeNode 11 72 17 [1,3,12,10,8,6,5,0,7,2] [13] [] t229045 = true := by
  dsimp only [t229045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230016_ok,t230017_ok]
  decide +kernel
def t229044 : CertTree := (.conflictDup 2 4 7 9)
theorem t229044_ok : checkTreeNode 11 72 17 [1,3,16,7,8,6,5,13,10,2] [9] [] t229044 = true := by
  decide +kernel
def t229043 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229043_ok : checkTreeNode 11 72 17 [1,3,0,7,8,6,5,13,10,2] [16,9] [] t229043 = true := by
  decide +kernel
def t226833 : CertTree := (.conflictDup 0 3 6 9)
theorem t226833_ok : checkTreeNode 11 72 16 [1,3,15,9,13,7,5,6,8,2] [] [] t226833 = true := by
  decide +kernel
def t226832 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226832_ok : checkTreeNode 11 72 16 [1,3,0,9,13,7,5,6,8,2] [15] [] t226832 = true := by
  decide +kernel
def t226831 : CertTree := (.branch false t229046 [(8,t229047)])
theorem t226831_ok : checkTreeNode 11 72 16 [1,3,10,9,8,7,5,6,0,2] [] [] t226831 = true := by
  dsimp only [t226831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229046_ok,t229047_ok]
  decide +kernel
def t226830 : CertTree := (.advance 0 3 t229045)
theorem t226830_ok : checkTreeNode 11 72 16 [1,3,12,10,8,6,5,0,7,2] [13] [] t226830 = true := by
  dsimp only [t226830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229045_ok]
  decide +kernel
def t226829 : CertTree := (.conflictDup 3 6 7 10)
theorem t226829_ok : checkTreeNode 11 72 16 [1,3,13,10,8,6,5,15,7,2] [12] [] t226829 = true := by
  decide +kernel
def t226828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226828_ok : checkTreeNode 11 72 16 [1,3,13,10,8,6,5,0,7,2] [15,12] [] t226828 = true := by
  decide +kernel
def t226827 : CertTree := (.branch false t229043 [(2,t229044)])
theorem t226827_ok : checkTreeNode 11 72 16 [1,3,0,7,8,6,5,13,10,2] [9] [] t226827 = true := by
  dsimp only [t226827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229043_ok,t229044_ok]
  decide +kernel
def t222578 : CertTree := (.branch false t226832 [(2,t226833)])
theorem t222578_ok : checkTreeNode 11 72 15 [1,3,0,9,13,7,5,6,8,2] [] [] t222578 = true := by
  dsimp only [t222578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226832_ok,t226833_ok]
  decide +kernel
def t222577 : CertTree := (.advance 4 6 t226831)
theorem t222577_ok : checkTreeNode 11 72 15 [1,3,10,9,8,7,5,6,0,2] [] [] t222577 = true := by
  dsimp only [t222577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226831_ok]
  decide +kernel
def t222576 : CertTree := (.advance 1 3 t226830)
theorem t222576_ok : checkTreeNode 11 72 15 [1,3,12,10,8,6,5,0,7,2] [13] [] t222576 = true := by
  dsimp only [t222576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226830_ok]
  decide +kernel
def t222575 : CertTree := (.branch false t226828 [(7,t226829)])
theorem t222575_ok : checkTreeNode 11 72 15 [1,3,13,10,8,6,5,0,7,2] [12] [] t222575 = true := by
  dsimp only [t222575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226828_ok,t226829_ok]
  decide +kernel
def t222574 : CertTree := (.conflictDup 4 7 7 10)
theorem t222574_ok : checkTreeNode 11 72 15 [1,3,13,8,12,6,5,14,7,2] [10] [] t222574 = true := by
  decide +kernel
def t222573 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222573_ok : checkTreeNode 11 72 15 [1,3,13,8,12,6,5,0,7,2] [14,10] [] t222573 = true := by
  decide +kernel
def t222572 : CertTree := (.conflictDup 3 6 7 9)
theorem t222572_ok : checkTreeNode 11 72 15 [1,3,0,9,7,6,5,14,8,2] [12] [] t222572 = true := by
  decide +kernel
def t222571 : CertTree := (.conflictDup 0 3 4 7)
theorem t222571_ok : checkTreeNode 11 72 15 [1,3,14,9,7,6,5,0,8,2] [12] [] t222571 = true := by
  decide +kernel
def t222570 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222570_ok : checkTreeNode 11 72 15 [1,3,0,9,7,6,5,0,8,2] [14,12] [] t222570 = true := by
  decide +kernel
def t222569 : CertTree := (.conflictDup 2 4 7 9)
theorem t222569_ok : checkTreeNode 11 72 15 [1,3,14,7,9,6,5,13,8,2] [12] [] t222569 = true := by
  decide +kernel
def t222568 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222568_ok : checkTreeNode 11 72 15 [1,3,0,7,9,6,5,13,8,2] [14,12] [] t222568 = true := by
  decide +kernel
def t222567 : CertTree := (.conflictDup 1 4 6 8)
theorem t222567_ok : checkTreeNode 11 72 15 [1,3,9,7,0,6,5,14,8,2] [] [] t222567 = true := by
  decide +kernel
def t222566 : CertTree := (.conflictDup 0 4 4 6)
theorem t222566_ok : checkTreeNode 11 72 15 [1,3,9,7,14,6,5,0,8,2] [] [] t222566 = true := by
  decide +kernel
def t222565 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t222565_ok : checkTreeNode 11 72 15 [1,3,9,7,0,6,5,0,8,2] [14] [] t222565 = true := by
  decide +kernel
def t222564 : CertTree := (.advance 3 5 t226827)
theorem t222564_ok : checkTreeNode 11 72 15 [1,3,0,7,8,6,5,13,10,2] [9] [] t222564 = true := by
  dsimp only [t222564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226827_ok]
  decide +kernel
def t212637 : CertTree := (.advance 7 9 t222578)
theorem t212637_ok : checkTreeNode 11 72 14 [1,3,0,9,13,7,5,6,8,2] [] [] t212637 = true := by
  dsimp only [t212637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222578_ok]
  decide +kernel
def t212636 : CertTree := (.conflictDup 1 3 7 10)
theorem t212636_ok : checkTreeNode 11 72 14 [1,3,13,9,0,7,5,6,8,2] [] [] t212636 = true := by
  decide +kernel
def t212635 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212635_ok : checkTreeNode 11 72 14 [1,3,0,9,0,7,5,6,8,2] [13] [] t212635 = true := by
  decide +kernel
def t212634 : CertTree := (.advance 0 3 t222577)
theorem t212634_ok : checkTreeNode 11 72 14 [1,3,10,9,8,7,5,6,0,2] [] [] t212634 = true := by
  dsimp only [t212634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222577_ok]
  decide +kernel
def t212633 : CertTree := (.conflictDup 1 3 7 9)
theorem t212633_ok : checkTreeNode 11 72 14 [1,3,13,7,8,9,5,6,10,2] [] [] t212633 = true := by
  decide +kernel
def t212632 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212632_ok : checkTreeNode 11 72 14 [1,3,0,7,8,9,5,6,10,2] [13] [] t212632 = true := by
  decide +kernel
def t212631 : CertTree := (.conflictDup 2 4 7 10)
theorem t212631_ok : checkTreeNode 11 72 14 [1,3,12,10,8,6,5,13,7,2] [] [] t212631 = true := by
  decide +kernel
def t212630 : CertTree := (.advance 4 6 t222576)
theorem t212630_ok : checkTreeNode 11 72 14 [1,3,12,10,8,6,5,0,7,2] [13] [] t212630 = true := by
  dsimp only [t212630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222576_ok]
  decide +kernel
def t212629 : CertTree := (.conflictDup 3 5 6 8)
theorem t212629_ok : checkTreeNode 11 72 14 [1,3,0,10,8,6,5,13,7,2] [12] [] t212629 = true := by
  decide +kernel
def t212628 : CertTree := (.advance 4 6 t222575)
theorem t212628_ok : checkTreeNode 11 72 14 [1,3,13,10,8,6,5,0,7,2] [12] [] t212628 = true := by
  dsimp only [t212628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222575_ok]
  decide +kernel
def t212627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212627_ok : checkTreeNode 11 72 14 [1,3,0,10,8,6,5,0,7,2] [13,12] [] t212627 = true := by
  decide +kernel
def t212626 : CertTree := (.conflictDup 0 3 7 9)
theorem t212626_ok : checkTreeNode 11 72 14 [1,3,13,8,12,6,5,10,7,2] [] [] t212626 = true := by
  decide +kernel
def t212625 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t212625_ok : checkTreeNode 11 72 14 [1,3,0,8,12,6,5,10,7,2] [13] [] t212625 = true := by
  decide +kernel
def t212624 : CertTree := (.conflictDup 3 5 6 8)
theorem t212624_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,5,13,7,2] [12] [] t212624 = true := by
  decide +kernel
def t212623 : CertTree := (.conflictDup 2 4 4 7)
theorem t212623_ok : checkTreeNode 11 72 14 [1,3,13,8,10,6,5,0,7,2] [12] [] t212623 = true := by
  decide +kernel
def t212622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212622_ok : checkTreeNode 11 72 14 [1,3,0,8,10,6,5,0,7,2] [13,12] [] t212622 = true := by
  decide +kernel
def t212621 : CertTree := (.conflictDup 3 5 7 9)
theorem t212621_ok : checkTreeNode 11 72 14 [1,3,0,8,12,6,5,13,7,2] [10] [] t212621 = true := by
  decide +kernel
def t212620 : CertTree := (.branch false t222573 [(7,t222574)])
theorem t212620_ok : checkTreeNode 11 72 14 [1,3,13,8,12,6,5,0,7,2] [10] [] t212620 = true := by
  dsimp only [t212620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222573_ok,t222574_ok]
  decide +kernel
def t212619 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212619_ok : checkTreeNode 11 72 14 [1,3,0,8,12,6,5,0,7,2] [13,10] [] t212619 = true := by
  decide +kernel
def t212618 : CertTree := (.conflictDup 2 4 7 9)
theorem t212618_ok : checkTreeNode 11 72 14 [1,3,12,8,0,6,5,13,7,2] [10] [] t212618 = true := by
  decide +kernel
def t212617 : CertTree := (.conflictDup 0 4 4 7)
theorem t212617_ok : checkTreeNode 11 72 14 [1,3,12,8,13,6,5,0,7,2] [10] [] t212617 = true := by
  decide +kernel
def t212616 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212616_ok : checkTreeNode 11 72 14 [1,3,12,8,0,6,5,0,7,2] [13,10] [] t212616 = true := by
  decide +kernel
def t212615 : CertTree := (.conflictDup 3 5 6 10)
theorem t212615_ok : checkTreeNode 11 72 14 [1,3,0,9,13,6,5,7,8,2] [] [] t212615 = true := by
  decide +kernel
def t212614 : CertTree := (.conflictDup 0 3 7 10)
theorem t212614_ok : checkTreeNode 11 72 14 [1,3,13,9,0,6,5,7,8,2] [] [] t212614 = true := by
  decide +kernel
def t212613 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212613_ok : checkTreeNode 11 72 14 [1,3,0,9,0,6,5,7,8,2] [13] [] t212613 = true := by
  decide +kernel
def t212612 : CertTree := (.branch false t222570 [(2,t222571),(7,t222572)])
theorem t212612_ok : checkTreeNode 11 72 14 [1,3,0,9,7,6,5,0,8,2] [12] [] t212612 = true := by
  dsimp only [t212612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222570_ok,t222571_ok,t222572_ok]
  decide +kernel
def t212611 : CertTree := (.branch false t222568 [(2,t222569)])
theorem t212611_ok : checkTreeNode 11 72 14 [1,3,0,7,9,6,5,13,8,2] [12] [] t212611 = true := by
  dsimp only [t212611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222568_ok,t222569_ok]
  decide +kernel
def t212610 : CertTree := (.conflictDup 2 4 4 7)
theorem t212610_ok : checkTreeNode 11 72 14 [1,3,13,7,9,6,5,0,8,2] [12] [] t212610 = true := by
  decide +kernel
def t212609 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212609_ok : checkTreeNode 11 72 14 [1,3,0,7,9,6,5,0,8,2] [13,12] [] t212609 = true := by
  decide +kernel
def t212608 : CertTree := (.branch false t222565 [(4,t222566),(7,t222567)])
theorem t212608_ok : checkTreeNode 11 72 14 [1,3,9,7,0,6,5,0,8,2] [] [] t212608 = true := by
  dsimp only [t212608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222565_ok,t222566_ok,t222567_ok]
  decide +kernel
def t212607 : CertTree := (.conflictDup 4 7 7 10)
theorem t212607_ok : checkTreeNode 11 72 14 [1,3,0,7,12,6,5,13,8,2] [9] [] t212607 = true := by
  decide +kernel
def t212606 : CertTree := (.conflictDup 1 4 4 7)
theorem t212606_ok : checkTreeNode 11 72 14 [1,3,13,7,12,6,5,0,8,2] [9] [] t212606 = true := by
  decide +kernel
def t212605 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212605_ok : checkTreeNode 11 72 14 [1,3,0,7,12,6,5,0,8,2] [13,9] [] t212605 = true := by
  decide +kernel
def t212604 : CertTree := (.conflictDup 0 4 7 10)
theorem t212604_ok : checkTreeNode 11 72 14 [1,3,12,7,0,6,5,13,8,2] [9] [] t212604 = true := by
  decide +kernel
def t212603 : CertTree := (.conflictDup 2 4 4 6)
theorem t212603_ok : checkTreeNode 11 72 14 [1,3,12,7,13,6,5,0,8,2] [9] [] t212603 = true := by
  decide +kernel
def t212602 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212602_ok : checkTreeNode 11 72 14 [1,3,12,7,0,6,5,0,8,2] [13,9] [] t212602 = true := by
  decide +kernel
def t212601 : CertTree := (.advance 4 6 t222564)
theorem t212601_ok : checkTreeNode 11 72 14 [1,3,0,7,8,6,5,13,10,2] [9] [] t212601 = true := by
  dsimp only [t212601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222564_ok]
  decide +kernel
def t212600 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t212600_ok : checkTreeNode 11 72 14 [1,3,13,7,8,6,5,0,10,2] [9] [] t212600 = true := by
  decide +kernel
def t212599 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212599_ok : checkTreeNode 11 72 14 [1,3,0,7,8,6,5,0,10,2] [13,9] [] t212599 = true := by
  decide +kernel
def t192973 : CertTree := (.branch false t212635 [(2,t212636),(4,t212637)])
theorem t192973_ok : checkTreeNode 11 72 13 [1,3,0,9,0,7,5,6,8,2] [] [] t192973 = true := by
  dsimp only [t192973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212635_ok,t212636_ok,t212637_ok]
  decide +kernel
def t192972 : CertTree := (.advance 1 3 t212634)
theorem t192972_ok : checkTreeNode 11 72 13 [1,3,10,9,8,7,5,6,0,2] [] [] t192972 = true := by
  dsimp only [t192972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212634_ok]
  decide +kernel
def t192971 : CertTree := (.branch false t212632 [(2,t212633)])
theorem t192971_ok : checkTreeNode 11 72 13 [1,3,0,7,8,9,5,6,10,2] [] [] t192971 = true := by
  dsimp only [t192971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212632_ok,t212633_ok]
  decide +kernel
def t192970 : CertTree := (.conflictDup 3 5 6 10)
theorem t192970_ok : checkTreeNode 11 72 13 [1,3,0,12,10,6,5,8,7,2] [] [] t192970 = true := by
  decide +kernel
def t192969 : CertTree := (.conflictDup 1 3 7 9)
theorem t192969_ok : checkTreeNode 11 72 13 [1,3,12,0,10,6,5,8,7,2] [] [] t192969 = true := by
  decide +kernel
def t192968 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192968_ok : checkTreeNode 11 72 13 [1,3,0,0,10,6,5,8,7,2] [12] [] t192968 = true := by
  decide +kernel
def t192967 : CertTree := (.conflictDup 3 5 6 10)
theorem t192967_ok : checkTreeNode 11 72 13 [1,3,0,10,12,6,5,8,7,2] [] [] t192967 = true := by
  decide +kernel
def t192966 : CertTree := (.conflictDup 1 3 7 9)
theorem t192966_ok : checkTreeNode 11 72 13 [1,3,12,10,0,6,5,8,7,2] [] [] t192966 = true := by
  decide +kernel
def t192965 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192965_ok : checkTreeNode 11 72 13 [1,3,0,10,0,6,5,8,7,2] [12] [] t192965 = true := by
  decide +kernel
def t192964 : CertTree := (.conflictDup 4 7 7 9)
theorem t192964_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,5,12,7,2] [] [] t192964 = true := by
  decide +kernel
def t192963 : CertTree := (.branch false t212630 [(7,t212631)])
theorem t192963_ok : checkTreeNode 11 72 13 [1,3,12,10,8,6,5,0,7,2] [] [] t192963 = true := by
  dsimp only [t192963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212630_ok,t212631_ok]
  decide +kernel
def t192962 : CertTree := (.branch false t212627 [(2,t212628),(7,t212629)])
theorem t192962_ok : checkTreeNode 11 72 13 [1,3,0,10,8,6,5,0,7,2] [12] [] t192962 = true := by
  dsimp only [t192962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212627_ok,t212628_ok,t212629_ok]
  decide +kernel
def t192961 : CertTree := (.branch false t212625 [(2,t212626)])
theorem t192961_ok : checkTreeNode 11 72 13 [1,3,0,8,12,6,5,10,7,2] [] [] t192961 = true := by
  dsimp only [t192961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212625_ok,t212626_ok]
  decide +kernel
def t192960 : CertTree := (.conflictDup 0 4 6 10)
theorem t192960_ok : checkTreeNode 11 72 13 [1,3,12,8,0,6,5,10,7,2] [] [] t192960 = true := by
  decide +kernel
def t192959 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t192959_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,5,10,7,2] [12] [] t192959 = true := by
  decide +kernel
def t192958 : CertTree := (.conflictDup 4 7 7 10)
theorem t192958_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,5,12,7,2] [] [] t192958 = true := by
  decide +kernel
def t192957 : CertTree := (.conflictDup 0 3 4 6)
theorem t192957_ok : checkTreeNode 11 72 13 [1,3,12,8,10,6,5,0,7,2] [] [] t192957 = true := by
  decide +kernel
def t192956 : CertTree := (.branch false t212622 [(2,t212623),(7,t212624)])
theorem t192956_ok : checkTreeNode 11 72 13 [1,3,0,8,10,6,5,0,7,2] [12] [] t192956 = true := by
  dsimp only [t192956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212622_ok,t212623_ok,t212624_ok]
  decide +kernel
def t192955 : CertTree := (.conflictDup 1 4 7 10)
theorem t192955_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,5,12,7,2] [] [] t192955 = true := by
  decide +kernel
def t192954 : CertTree := (.conflictDup 2 4 4 6)
theorem t192954_ok : checkTreeNode 11 72 13 [1,3,10,8,12,6,5,0,7,2] [] [] t192954 = true := by
  decide +kernel
def t192953 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t192953_ok : checkTreeNode 11 72 13 [1,3,10,8,0,6,5,0,7,2] [12] [] t192953 = true := by
  decide +kernel
def t192952 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t192952_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,5,12,7,2] [10] [] t192952 = true := by
  decide +kernel
def t192951 : CertTree := (.branch false t212619 [(2,t212620),(7,t212621)])
theorem t192951_ok : checkTreeNode 11 72 13 [1,3,0,8,12,6,5,0,7,2] [10] [] t192951 = true := by
  dsimp only [t192951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212619_ok,t212620_ok,t212621_ok]
  decide +kernel
def t192950 : CertTree := (.branch false t212616 [(4,t212617),(7,t212618)])
theorem t192950_ok : checkTreeNode 11 72 13 [1,3,12,8,0,6,5,0,7,2] [10] [] t192950 = true := by
  dsimp only [t192950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212616_ok,t212617_ok,t212618_ok]
  decide +kernel
def t192949 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t192949_ok : checkTreeNode 11 72 13 [1,3,0,8,0,6,5,0,7,2] [12,10] [] t192949 = true := by
  decide +kernel
def t192948 : CertTree := (.branch false t212613 [(2,t212614),(4,t212615)])
theorem t192948_ok : checkTreeNode 11 72 13 [1,3,0,9,0,6,5,7,8,2] [] [] t192948 = true := by
  dsimp only [t192948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212613_ok,t212614_ok,t212615_ok]
  decide +kernel
def t192947 : CertTree := (.conflictDup 3 5 7 10)
theorem t192947_ok : checkTreeNode 11 72 13 [1,3,0,12,7,6,5,9,8,2] [] [] t192947 = true := by
  decide +kernel
def t192946 : CertTree := (.dual 8 [(1,p 0x1a2106),(4,p 0x2108)] [])
theorem t192946_ok : checkTreeNode 11 72 13 [1,3,12,0,7,6,5,9,8,2] [] [] t192946 = true := by
  decide +kernel
def t192945 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192945_ok : checkTreeNode 11 72 13 [1,3,0,0,7,6,5,9,8,2] [12] [] t192945 = true := by
  decide +kernel
def t192944 : CertTree := (.conflictDup 3 6 7 10)
theorem t192944_ok : checkTreeNode 11 72 13 [1,3,0,9,7,6,5,12,8,2] [] [] t192944 = true := by
  decide +kernel
def t192943 : CertTree := (.conflictDup 0 3 3 5)
theorem t192943_ok : checkTreeNode 11 72 13 [1,3,12,9,7,6,5,0,8,2] [] [] t192943 = true := by
  decide +kernel
def t192942 : CertTree := (.advance 4 6 t212612)
theorem t192942_ok : checkTreeNode 11 72 13 [1,3,0,9,7,6,5,0,8,2] [12] [] t192942 = true := by
  dsimp only [t192942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212612_ok]
  decide +kernel
def t192941 : CertTree := (.conflictDup 3 5 7 10)
theorem t192941_ok : checkTreeNode 11 72 13 [1,3,0,7,12,6,5,9,8,2] [] [] t192941 = true := by
  decide +kernel
def t192940 : CertTree := (.conflictDup 2 4 7 10)
theorem t192940_ok : checkTreeNode 11 72 13 [1,3,12,7,0,6,5,9,8,2] [] [] t192940 = true := by
  decide +kernel
def t192939 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t192939_ok : checkTreeNode 11 72 13 [1,3,0,7,0,6,5,9,8,2] [12] [] t192939 = true := by
  decide +kernel
def t192938 : CertTree := (.conflictDup 3 6 7 10)
theorem t192938_ok : checkTreeNode 11 72 13 [1,3,0,7,9,6,5,12,8,2] [] [] t192938 = true := by
  decide +kernel
def t192937 : CertTree := (.conflictDup 1 3 4 6)
theorem t192937_ok : checkTreeNode 11 72 13 [1,3,12,7,9,6,5,0,8,2] [] [] t192937 = true := by
  decide +kernel
def t192936 : CertTree := (.branch false t212609 [(2,t212610),(7,t212611)])
theorem t192936_ok : checkTreeNode 11 72 13 [1,3,0,7,9,6,5,0,8,2] [12] [] t192936 = true := by
  dsimp only [t192936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212609_ok,t212610_ok,t212611_ok]
  decide +kernel
def t192935 : CertTree := (.advance 0 3 t212608)
theorem t192935_ok : checkTreeNode 11 72 13 [1,3,9,7,0,6,5,0,8,2] [] [] t192935 = true := by
  dsimp only [t192935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212608_ok]
  decide +kernel
def t192934 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t192934_ok : checkTreeNode 11 72 13 [1,3,0,7,0,6,5,12,8,2] [9] [] t192934 = true := by
  decide +kernel
def t192933 : CertTree := (.branch false t212605 [(2,t212606),(7,t212607)])
theorem t192933_ok : checkTreeNode 11 72 13 [1,3,0,7,12,6,5,0,8,2] [9] [] t192933 = true := by
  dsimp only [t192933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212605_ok,t212606_ok,t212607_ok]
  decide +kernel
def t192932 : CertTree := (.branch false t212602 [(4,t212603),(7,t212604)])
theorem t192932_ok : checkTreeNode 11 72 13 [1,3,12,7,0,6,5,0,8,2] [9] [] t192932 = true := by
  dsimp only [t192932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212602_ok,t212603_ok,t212604_ok]
  decide +kernel
def t192931 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t192931_ok : checkTreeNode 11 72 13 [1,3,0,7,0,6,5,0,8,2] [12,9] [] t192931 = true := by
  decide +kernel
def t192930 : CertTree := (.branch false t212599 [(2,t212600),(7,t212601)])
theorem t192930_ok : checkTreeNode 11 72 13 [1,3,0,7,8,6,5,0,10,2] [9] [] t192930 = true := by
  dsimp only [t192930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212599_ok,t212600_ok,t212601_ok]
  decide +kernel
def t163832 : CertTree := (.advance 5 7 t192973)
theorem t163832_ok : checkTreeNode 11 72 12 [1,3,0,9,0,7,5,6,8,2] [] [] t163832 = true := by
  dsimp only [t163832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192973_ok]
  decide +kernel
def t163831 : CertTree := (.advance 5 7 t192972)
theorem t163831_ok : checkTreeNode 11 72 12 [1,3,10,9,8,7,5,6,0,2] [] [] t163831 = true := by
  dsimp only [t163831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192972_ok]
  decide +kernel
def t163830 : CertTree := (.advance 8 10 t192971)
theorem t163830_ok : checkTreeNode 11 72 12 [1,3,0,7,8,9,5,6,10,2] [] [] t163830 = true := by
  dsimp only [t163830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192971_ok]
  decide +kernel
def t163829 : CertTree := (.branch false t192968 [(2,t192969),(3,t192970)])
theorem t163829_ok : checkTreeNode 11 72 12 [1,3,0,0,10,6,5,8,7,2] [] [] t163829 = true := by
  dsimp only [t163829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192968_ok,t192969_ok,t192970_ok]
  decide +kernel
def t163828 : CertTree := (.branch false t192965 [(2,t192966),(4,t192967)])
theorem t163828_ok : checkTreeNode 11 72 12 [1,3,0,10,0,6,5,8,7,2] [] [] t163828 = true := by
  dsimp only [t163828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192965_ok,t192966_ok,t192967_ok]
  decide +kernel
def t163827 : CertTree := (.branch false t192962 [(2,t192963),(7,t192964)])
theorem t163827_ok : checkTreeNode 11 72 12 [1,3,0,10,8,6,5,0,7,2] [] [] t163827 = true := by
  dsimp only [t163827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192962_ok,t192963_ok,t192964_ok]
  decide +kernel
def t163826 : CertTree := (.branch false t192959 [(2,t192960),(4,t192961)])
theorem t163826_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,5,10,7,2] [] [] t163826 = true := by
  dsimp only [t163826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192959_ok,t192960_ok,t192961_ok]
  decide +kernel
def t163825 : CertTree := (.branch false t192956 [(2,t192957),(7,t192958)])
theorem t163825_ok : checkTreeNode 11 72 12 [1,3,0,8,10,6,5,0,7,2] [] [] t163825 = true := by
  dsimp only [t163825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192956_ok,t192957_ok,t192958_ok]
  decide +kernel
def t163824 : CertTree := (.branch false t192953 [(4,t192954),(7,t192955)])
theorem t163824_ok : checkTreeNode 11 72 12 [1,3,10,8,0,6,5,0,7,2] [] [] t163824 = true := by
  dsimp only [t163824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192953_ok,t192954_ok,t192955_ok]
  decide +kernel
def t163823 : CertTree := (.branch false t192949 [(2,t192950),(4,t192951),(7,t192952)])
theorem t163823_ok : checkTreeNode 11 72 12 [1,3,0,8,0,6,5,0,7,2] [10] [] t163823 = true := by
  dsimp only [t163823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192949_ok,t192950_ok,t192951_ok,t192952_ok]
  decide +kernel
def t163822 : CertTree := (.advance 6 8 t192948)
theorem t163822_ok : checkTreeNode 11 72 12 [1,3,0,9,0,6,5,7,8,2] [] [] t163822 = true := by
  dsimp only [t163822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192948_ok]
  decide +kernel
def t163821 : CertTree := (.branch false t192945 [(2,t192946),(3,t192947)])
theorem t163821_ok : checkTreeNode 11 72 12 [1,3,0,0,7,6,5,9,8,2] [] [] t163821 = true := by
  dsimp only [t163821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192945_ok,t192946_ok,t192947_ok]
  decide +kernel
def t163820 : CertTree := (.branch false t192942 [(2,t192943),(7,t192944)])
theorem t163820_ok : checkTreeNode 11 72 12 [1,3,0,9,7,6,5,0,8,2] [] [] t163820 = true := by
  dsimp only [t163820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192942_ok,t192943_ok,t192944_ok]
  decide +kernel
def t163819 : CertTree := (.branch false t192939 [(2,t192940),(4,t192941)])
theorem t163819_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,5,9,8,2] [] [] t163819 = true := by
  dsimp only [t163819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192939_ok,t192940_ok,t192941_ok]
  decide +kernel
def t163818 : CertTree := (.branch false t192936 [(2,t192937),(7,t192938)])
theorem t163818_ok : checkTreeNode 11 72 12 [1,3,0,7,9,6,5,0,8,2] [] [] t163818 = true := by
  dsimp only [t163818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192936_ok,t192937_ok,t192938_ok]
  decide +kernel
def t163817 : CertTree := (.advance 1 3 t192935)
theorem t163817_ok : checkTreeNode 11 72 12 [1,3,9,7,0,6,5,0,8,2] [] [] t163817 = true := by
  dsimp only [t163817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192935_ok]
  decide +kernel
def t163816 : CertTree := (.branch false t192931 [(2,t192932),(4,t192933),(7,t192934)])
theorem t163816_ok : checkTreeNode 11 72 12 [1,3,0,7,0,6,5,0,8,2] [9] [] t163816 = true := by
  dsimp only [t163816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192931_ok,t192932_ok,t192933_ok,t192934_ok]
  decide +kernel
def t163815 : CertTree := (.advance 8 10 t192930)
theorem t163815_ok : checkTreeNode 11 72 12 [1,3,0,7,8,6,5,0,10,2] [9] [] t163815 = true := by
  dsimp only [t163815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192930_ok]
  decide +kernel
def t127341 : CertTree := (.conflictDup 5 7 7 10)
theorem t127341_ok : checkTreeNode 11 72 11 [1,3,0,0,8,10,5,6,7,2] [] [] t127341 = true := by
  decide +kernel
def t127340 : CertTree := (.conflictDup 3 5 6 9)
theorem t127340_ok : checkTreeNode 11 72 11 [1,3,0,10,8,0,5,6,7,2] [] [] t127340 = true := by
  decide +kernel
def t127339 : CertTree := (.conflictDup 1 3 7 9)
theorem t127339_ok : checkTreeNode 11 72 11 [1,3,10,0,8,0,5,6,7,2] [] [] t127339 = true := by
  decide +kernel
def t127338 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t127338_ok : checkTreeNode 11 72 11 [1,3,0,0,8,0,5,6,7,2] [10] [] t127338 = true := by
  decide +kernel
def t127337 : CertTree := (.conflictDup 5 7 7 10)
theorem t127337_ok : checkTreeNode 11 72 11 [1,3,0,8,0,10,5,6,7,2] [] [] t127337 = true := by
  decide +kernel
def t127336 : CertTree := (.conflictDup 3 5 6 9)
theorem t127336_ok : checkTreeNode 11 72 11 [1,3,0,8,10,0,5,6,7,2] [] [] t127336 = true := by
  decide +kernel
def t127335 : CertTree := (.conflictDup 1 3 7 9)
theorem t127335_ok : checkTreeNode 11 72 11 [1,3,10,8,0,0,5,6,7,2] [] [] t127335 = true := by
  decide +kernel
def t127334 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127334_ok : checkTreeNode 11 72 11 [1,3,0,8,0,0,5,6,7,2] [10] [] t127334 = true := by
  decide +kernel
def t127333 : CertTree := (.advance 6 8 t163832)
theorem t127333_ok : checkTreeNode 11 72 11 [1,3,0,9,0,7,5,6,8,2] [] [] t127333 = true := by
  dsimp only [t127333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163832_ok]
  decide +kernel
def t127332 : CertTree := (.conflictDup 5 7 8 10)
theorem t127332_ok : checkTreeNode 11 72 11 [1,3,0,9,8,7,5,6,10,2] [] [] t127332 = true := by
  decide +kernel
def t127331 : CertTree := (.advance 6 8 t163831)
theorem t127331_ok : checkTreeNode 11 72 11 [1,3,10,9,8,7,5,6,0,2] [] [] t127331 = true := by
  dsimp only [t127331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163831_ok]
  decide +kernel
def t127330 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127330_ok : checkTreeNode 11 72 11 [1,3,0,9,8,7,5,6,0,2] [10] [] t127330 = true := by
  decide +kernel
def t127329 : CertTree := (.conflictDup 5 7 8 10)
theorem t127329_ok : checkTreeNode 11 72 11 [1,3,0,8,9,7,5,6,10,2] [] [] t127329 = true := by
  decide +kernel
def t127328 : CertTree := (.conflictDup 2 4 5 8)
theorem t127328_ok : checkTreeNode 11 72 11 [1,3,10,8,9,7,5,6,0,2] [] [] t127328 = true := by
  decide +kernel
def t127327 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127327_ok : checkTreeNode 11 72 11 [1,3,0,8,9,7,5,6,0,2] [10] [] t127327 = true := by
  decide +kernel
def t127326 : CertTree := (.conflictDup 3 5 7 9)
theorem t127326_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,5,6,10,2] [] [] t127326 = true := by
  decide +kernel
def t127325 : CertTree := (.conflictDup 2 4 5 8)
theorem t127325_ok : checkTreeNode 11 72 11 [1,3,10,9,7,8,5,6,0,2] [] [] t127325 = true := by
  decide +kernel
def t127324 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127324_ok : checkTreeNode 11 72 11 [1,3,0,9,7,8,5,6,0,2] [10] [] t127324 = true := by
  decide +kernel
def t127323 : CertTree := (.conflictDup 4 6 7 9)
theorem t127323_ok : checkTreeNode 11 72 11 [1,3,0,8,7,9,5,6,10,2] [] [] t127323 = true := by
  decide +kernel
def t127322 : CertTree := (.conflictDup 0 3 5 7)
theorem t127322_ok : checkTreeNode 11 72 11 [1,3,10,8,7,9,5,6,0,2] [] [] t127322 = true := by
  decide +kernel
def t127321 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127321_ok : checkTreeNode 11 72 11 [1,3,0,8,7,9,5,6,0,2] [10] [] t127321 = true := by
  decide +kernel
def t127320 : CertTree := (.conflictDup 1 3 8 10)
theorem t127320_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,5,6,10,2] [] [] t127320 = true := by
  decide +kernel
def t127319 : CertTree := (.conflictDup 0 4 5 8)
theorem t127319_ok : checkTreeNode 11 72 11 [1,3,9,8,7,10,5,6,0,2] [] [] t127319 = true := by
  decide +kernel
def t127318 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127318_ok : checkTreeNode 11 72 11 [1,3,9,8,7,0,5,6,0,2] [10] [] t127318 = true := by
  decide +kernel
def t127317 : CertTree := (.conflictDup 3 5 7 9)
theorem t127317_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,5,6,10,2] [] [] t127317 = true := by
  decide +kernel
def t127316 : CertTree := (.conflictDup 1 3 5 7)
theorem t127316_ok : checkTreeNode 11 72 11 [1,3,10,7,9,8,5,6,0,2] [] [] t127316 = true := by
  decide +kernel
def t127315 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127315_ok : checkTreeNode 11 72 11 [1,3,0,7,9,8,5,6,0,2] [10] [] t127315 = true := by
  decide +kernel
def t127314 : CertTree := (.advance 6 8 t163830)
theorem t127314_ok : checkTreeNode 11 72 11 [1,3,0,7,8,9,5,6,10,2] [] [] t127314 = true := by
  dsimp only [t127314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163830_ok]
  decide +kernel
def t127313 : CertTree := (.conflictDup 1 4 5 8)
theorem t127313_ok : checkTreeNode 11 72 11 [1,3,10,7,8,9,5,6,0,2] [] [] t127313 = true := by
  decide +kernel
def t127312 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127312_ok : checkTreeNode 11 72 11 [1,3,0,7,8,9,5,6,0,2] [10] [] t127312 = true := by
  decide +kernel
def t127311 : CertTree := (.conflictDup 1 3 8 10)
theorem t127311_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,5,6,10,2] [] [] t127311 = true := by
  decide +kernel
def t127310 : CertTree := (.conflictDup 3 5 5 7)
theorem t127310_ok : checkTreeNode 11 72 11 [1,3,9,7,8,10,5,6,0,2] [] [] t127310 = true := by
  decide +kernel
def t127309 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127309_ok : checkTreeNode 11 72 11 [1,3,9,7,8,0,5,6,0,2] [10] [] t127309 = true := by
  decide +kernel
def t127308 : CertTree := (.advance 5 7 t163829)
theorem t127308_ok : checkTreeNode 11 72 11 [1,3,0,0,10,6,5,8,7,2] [] [] t127308 = true := by
  dsimp only [t127308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163829_ok]
  decide +kernel
def t127307 : CertTree := (.advance 5 7 t163828)
theorem t127307_ok : checkTreeNode 11 72 11 [1,3,0,10,0,6,5,8,7,2] [] [] t127307 = true := by
  dsimp only [t127307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163828_ok]
  decide +kernel
def t127306 : CertTree := (.conflictDup 1 3 6 8)
theorem t127306_ok : checkTreeNode 11 72 11 [1,3,10,0,0,6,5,8,7,2] [] [] t127306 = true := by
  decide +kernel
def t127305 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t127305_ok : checkTreeNode 11 72 11 [1,3,0,0,0,6,5,8,7,2] [10] [] t127305 = true := by
  decide +kernel
def t127304 : CertTree := (.conflictDup 4 7 7 10)
theorem t127304_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,5,10,7,2] [] [] t127304 = true := by
  decide +kernel
def t127303 : CertTree := (.advance 5 7 t163827)
theorem t127303_ok : checkTreeNode 11 72 11 [1,3,0,10,8,6,5,0,7,2] [] [] t127303 = true := by
  dsimp only [t127303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163827_ok]
  decide +kernel
def t127302 : CertTree := (.conflictDup 0 3 4 6)
theorem t127302_ok : checkTreeNode 11 72 11 [1,3,10,0,8,6,5,0,7,2] [] [] t127302 = true := by
  decide +kernel
def t127301 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t127301_ok : checkTreeNode 11 72 11 [1,3,0,0,8,6,5,0,7,2] [10] [] t127301 = true := by
  decide +kernel
def t127300 : CertTree := (.advance 5 7 t163826)
theorem t127300_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,5,10,7,2] [] [] t127300 = true := by
  dsimp only [t127300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163826_ok]
  decide +kernel
def t127299 : CertTree := (.advance 5 7 t163825)
theorem t127299_ok : checkTreeNode 11 72 11 [1,3,0,8,10,6,5,0,7,2] [] [] t127299 = true := by
  dsimp only [t127299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163825_ok]
  decide +kernel
def t127298 : CertTree := (.advance 5 7 t163824)
theorem t127298_ok : checkTreeNode 11 72 11 [1,3,10,8,0,6,5,0,7,2] [] [] t127298 = true := by
  dsimp only [t127298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163824_ok]
  decide +kernel
def t127297 : CertTree := (.advance 5 7 t163823)
theorem t127297_ok : checkTreeNode 11 72 11 [1,3,0,8,0,6,5,0,7,2] [10] [] t127297 = true := by
  dsimp only [t127297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163823_ok]
  decide +kernel
def t127296 : CertTree := (.advance 5 7 t163822)
theorem t127296_ok : checkTreeNode 11 72 11 [1,3,0,9,0,6,5,7,8,2] [] [] t127296 = true := by
  dsimp only [t127296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163822_ok]
  decide +kernel
def t127295 : CertTree := (.conflictDup 6 8 8 10)
theorem t127295_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,5,7,10,2] [] [] t127295 = true := by
  decide +kernel
def t127294 : CertTree := (.conflictDup 2 4 4 7)
theorem t127294_ok : checkTreeNode 11 72 11 [1,3,10,9,8,6,5,7,0,2] [] [] t127294 = true := by
  decide +kernel
def t127293 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127293_ok : checkTreeNode 11 72 11 [1,3,0,9,8,6,5,7,0,2] [10] [] t127293 = true := by
  decide +kernel
def t127292 : CertTree := (.conflictDup 6 8 8 10)
theorem t127292_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,5,7,10,2] [] [] t127292 = true := by
  decide +kernel
def t127291 : CertTree := (.conflictDup 2 4 5 8)
theorem t127291_ok : checkTreeNode 11 72 11 [1,3,10,8,9,6,5,7,0,2] [] [] t127291 = true := by
  decide +kernel
def t127290 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127290_ok : checkTreeNode 11 72 11 [1,3,0,8,9,6,5,7,0,2] [10] [] t127290 = true := by
  decide +kernel
def t127289 : CertTree := (.advance 5 7 t163821)
theorem t127289_ok : checkTreeNode 11 72 11 [1,3,0,0,7,6,5,9,8,2] [] [] t127289 = true := by
  dsimp only [t127289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163821_ok]
  decide +kernel
def t127288 : CertTree := (.advance 5 7 t163820)
theorem t127288_ok : checkTreeNode 11 72 11 [1,3,0,9,7,6,5,0,8,2] [] [] t127288 = true := by
  dsimp only [t127288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163820_ok]
  decide +kernel
def t127287 : CertTree := (.conflictDup 3 6 7 10)
theorem t127287_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,5,9,10,2] [] [] t127287 = true := by
  decide +kernel
def t127286 : CertTree := (.conflictDup 0 3 6 8)
theorem t127286_ok : checkTreeNode 11 72 11 [1,3,10,8,7,6,5,9,0,2] [] [] t127286 = true := by
  decide +kernel
def t127285 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127285_ok : checkTreeNode 11 72 11 [1,3,0,8,7,6,5,9,0,2] [10] [] t127285 = true := by
  decide +kernel
def t127284 : CertTree := (.advance 5 7 t163819)
theorem t127284_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,5,9,8,2] [] [] t127284 = true := by
  dsimp only [t127284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163819_ok]
  decide +kernel
def t127283 : CertTree := (.advance 5 7 t163818)
theorem t127283_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,5,0,8,2] [] [] t127283 = true := by
  dsimp only [t127283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163818_ok]
  decide +kernel
def t127282 : CertTree := (.advance 5 7 t163817)
theorem t127282_ok : checkTreeNode 11 72 11 [1,3,9,7,0,6,5,0,8,2] [] [] t127282 = true := by
  dsimp only [t127282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163817_ok]
  decide +kernel
def t127281 : CertTree := (.advance 5 7 t163816)
theorem t127281_ok : checkTreeNode 11 72 11 [1,3,0,7,0,6,5,0,8,2] [9] [] t127281 = true := by
  dsimp only [t127281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163816_ok]
  decide +kernel
def t127280 : CertTree := (.conflictDup 4 7 7 10)
theorem t127280_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,5,8,10,2] [] [] t127280 = true := by
  decide +kernel
def t127279 : CertTree := (.conflictDup 1 3 6 8)
theorem t127279_ok : checkTreeNode 11 72 11 [1,3,10,7,9,6,5,8,0,2] [] [] t127279 = true := by
  decide +kernel
def t127278 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127278_ok : checkTreeNode 11 72 11 [1,3,0,7,9,6,5,8,0,2] [10] [] t127278 = true := by
  decide +kernel
def t127277 : CertTree := (.advance 5 7 t163815)
theorem t127277_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,5,0,10,2] [9] [] t127277 = true := by
  dsimp only [t127277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163815_ok]
  decide +kernel
def t127276 : CertTree := (.conflictDup 3 5 6 8)
theorem t127276_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,5,10,0,2] [9] [] t127276 = true := by
  decide +kernel
def t127275 : CertTree := (.conflictDup 0 3 4 6)
theorem t127275_ok : checkTreeNode 11 72 11 [1,3,10,7,8,6,5,0,0,2] [9] [] t127275 = true := by
  decide +kernel
def t127274 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t127274_ok : checkTreeNode 11 72 11 [1,3,0,7,8,6,5,0,0,2] [10,9] [] t127274 = true := by
  decide +kernel
def t88104 : CertTree := (.branch false t127338 [(2,t127339),(3,t127340),(5,t127341)])
theorem t88104_ok : checkTreeNode 11 72 10 [1,3,0,0,8,0,5,6,7,2] [] [] t88104 = true := by
  dsimp only [t88104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127338_ok,t127339_ok,t127340_ok,t127341_ok]
  decide +kernel
def t88103 : CertTree := (.branch false t127334 [(2,t127335),(4,t127336),(5,t127337)])
theorem t88103_ok : checkTreeNode 11 72 10 [1,3,0,8,0,0,5,6,7,2] [] [] t88103 = true := by
  dsimp only [t88103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127334_ok,t127335_ok,t127336_ok,t127337_ok]
  decide +kernel
def t88102 : CertTree := (.conflictDup 4 6 7 10)
theorem t88102_ok : checkTreeNode 11 72 10 [1,3,0,0,9,7,5,6,8,2] [] [] t88102 = true := by
  decide +kernel
def t88101 : CertTree := (.advance 8 10 t127333)
theorem t88101_ok : checkTreeNode 11 72 10 [1,3,0,9,0,7,5,6,8,2] [] [] t88101 = true := by
  dsimp only [t88101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127333_ok]
  decide +kernel
def t88100 : CertTree := (.conflictDup 1 3 5 7)
theorem t88100_ok : checkTreeNode 11 72 10 [1,3,9,0,0,7,5,6,8,2] [] [] t88100 = true := by
  decide +kernel
def t88099 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t88099_ok : checkTreeNode 11 72 10 [1,3,0,0,0,7,5,6,8,2] [9] [] t88099 = true := by
  decide +kernel
def t88098 : CertTree := (.conflictDup 6 8 8 10)
theorem t88098_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,5,6,9,2] [] [] t88098 = true := by
  decide +kernel
def t88097 : CertTree := (.branch false t127330 [(2,t127331),(8,t127332)])
theorem t88097_ok : checkTreeNode 11 72 10 [1,3,0,9,8,7,5,6,0,2] [] [] t88097 = true := by
  dsimp only [t88097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127330_ok,t127331_ok,t127332_ok]
  decide +kernel
def t88096 : CertTree := (.conflictDup 1 3 5 7)
theorem t88096_ok : checkTreeNode 11 72 10 [1,3,9,0,8,7,5,6,0,2] [] [] t88096 = true := by
  decide +kernel
def t88095 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88095_ok : checkTreeNode 11 72 10 [1,3,0,0,8,7,5,6,0,2] [9] [] t88095 = true := by
  decide +kernel
def t88094 : CertTree := (.conflictDup 6 8 8 10)
theorem t88094_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,5,6,9,2] [] [] t88094 = true := by
  decide +kernel
def t88093 : CertTree := (.branch false t127327 [(2,t127328),(8,t127329)])
theorem t88093_ok : checkTreeNode 11 72 10 [1,3,0,8,9,7,5,6,0,2] [] [] t88093 = true := by
  dsimp only [t88093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127327_ok,t127328_ok,t127329_ok]
  decide +kernel
def t88092 : CertTree := (.conflictDup 1 3 5 7)
theorem t88092_ok : checkTreeNode 11 72 10 [1,3,9,8,0,7,5,6,0,2] [] [] t88092 = true := by
  decide +kernel
def t88091 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88091_ok : checkTreeNode 11 72 10 [1,3,0,8,0,7,5,6,0,2] [9] [] t88091 = true := by
  decide +kernel
def t88090 : CertTree := (.conflictDup 4 6 7 10)
theorem t88090_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,5,6,8,2] [] [] t88090 = true := by
  decide +kernel
def t88089 : CertTree := (.conflictDup 3 5 7 10)
theorem t88089_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,5,6,8,2] [] [] t88089 = true := by
  decide +kernel
def t88088 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t88088_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,5,6,8,2] [] [] t88088 = true := by
  decide +kernel
def t88087 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t88087_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,6,8,2] [9] [] t88087 = true := by
  decide +kernel
def t88086 : CertTree := (.conflictDup 6 8 8 10)
theorem t88086_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,5,6,9,2] [] [] t88086 = true := by
  decide +kernel
def t88085 : CertTree := (.branch false t127324 [(2,t127325),(8,t127326)])
theorem t88085_ok : checkTreeNode 11 72 10 [1,3,0,9,7,8,5,6,0,2] [] [] t88085 = true := by
  dsimp only [t88085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127324_ok,t127325_ok,t127326_ok]
  decide +kernel
def t88084 : CertTree := (.conflictDup 0 3 5 7)
theorem t88084_ok : checkTreeNode 11 72 10 [1,3,9,0,7,8,5,6,0,2] [] [] t88084 = true := by
  decide +kernel
def t88083 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88083_ok : checkTreeNode 11 72 10 [1,3,0,0,7,8,5,6,0,2] [9] [] t88083 = true := by
  decide +kernel
def t88082 : CertTree := (.conflictDup 6 8 8 10)
theorem t88082_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,5,6,9,2] [] [] t88082 = true := by
  decide +kernel
def t88081 : CertTree := (.branch false t127321 [(2,t127322),(8,t127323)])
theorem t88081_ok : checkTreeNode 11 72 10 [1,3,0,8,7,9,5,6,0,2] [] [] t88081 = true := by
  dsimp only [t88081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127321_ok,t127322_ok,t127323_ok]
  decide +kernel
def t88080 : CertTree := (.branch false t127318 [(5,t127319),(8,t127320)])
theorem t88080_ok : checkTreeNode 11 72 10 [1,3,9,8,7,0,5,6,0,2] [] [] t88080 = true := by
  dsimp only [t88080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127318_ok,t127319_ok,t127320_ok]
  decide +kernel
def t88079 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88079_ok : checkTreeNode 11 72 10 [1,3,0,8,7,0,5,6,0,2] [9] [] t88079 = true := by
  decide +kernel
def t88078 : CertTree := (.conflictDup 5 7 7 9)
theorem t88078_ok : checkTreeNode 11 72 10 [1,3,0,7,0,9,5,6,8,2] [] [] t88078 = true := by
  decide +kernel
def t88077 : CertTree := (.conflictDup 3 5 7 10)
theorem t88077_ok : checkTreeNode 11 72 10 [1,3,0,7,9,0,5,6,8,2] [] [] t88077 = true := by
  decide +kernel
def t88076 : CertTree := (.conflictDup 2 4 7 10)
theorem t88076_ok : checkTreeNode 11 72 10 [1,3,9,7,0,0,5,6,8,2] [] [] t88076 = true := by
  decide +kernel
def t88075 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t88075_ok : checkTreeNode 11 72 10 [1,3,0,7,0,0,5,6,8,2] [9] [] t88075 = true := by
  decide +kernel
def t88074 : CertTree := (.conflictDup 6 8 8 10)
theorem t88074_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,5,6,9,2] [] [] t88074 = true := by
  decide +kernel
def t88073 : CertTree := (.branch false t127315 [(2,t127316),(8,t127317)])
theorem t88073_ok : checkTreeNode 11 72 10 [1,3,0,7,9,8,5,6,0,2] [] [] t88073 = true := by
  dsimp only [t88073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127315_ok,t127316_ok,t127317_ok]
  decide +kernel
def t88072 : CertTree := (.conflictDup 1 4 5 8)
theorem t88072_ok : checkTreeNode 11 72 10 [1,3,9,7,0,8,5,6,0,2] [] [] t88072 = true := by
  decide +kernel
def t88071 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88071_ok : checkTreeNode 11 72 10 [1,3,0,7,0,8,5,6,0,2] [9] [] t88071 = true := by
  decide +kernel
def t88070 : CertTree := (.conflictDup 6 8 8 10)
theorem t88070_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,5,6,9,2] [] [] t88070 = true := by
  decide +kernel
def t88069 : CertTree := (.branch false t127312 [(2,t127313),(8,t127314)])
theorem t88069_ok : checkTreeNode 11 72 10 [1,3,0,7,8,9,5,6,0,2] [] [] t88069 = true := by
  dsimp only [t88069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127312_ok,t127313_ok,t127314_ok]
  decide +kernel
def t88068 : CertTree := (.branch false t127309 [(5,t127310),(8,t127311)])
theorem t88068_ok : checkTreeNode 11 72 10 [1,3,9,7,8,0,5,6,0,2] [] [] t88068 = true := by
  dsimp only [t88068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127309_ok,t127310_ok,t127311_ok]
  decide +kernel
def t88067 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t88067_ok : checkTreeNode 11 72 10 [1,3,0,7,8,0,5,6,0,2] [9] [] t88067 = true := by
  decide +kernel
def t88066 : CertTree := (.branch false t127305 [(2,t127306),(3,t127307),(4,t127308)])
theorem t88066_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,5,8,7,2] [] [] t88066 = true := by
  dsimp only [t88066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127305_ok,t127306_ok,t127307_ok,t127308_ok]
  decide +kernel
def t88065 : CertTree := (.branch false t127301 [(2,t127302),(3,t127303),(7,t127304)])
theorem t88065_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,5,0,7,2] [] [] t88065 = true := by
  dsimp only [t88065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127301_ok,t127302_ok,t127303_ok,t127304_ok]
  decide +kernel
def t88064 : CertTree := (.branch false t127297 [(2,t127298),(4,t127299),(7,t127300)])
theorem t88064_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,5,0,7,2] [] [] t88064 = true := by
  dsimp only [t88064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127297_ok,t127298_ok,t127299_ok,t127300_ok]
  decide +kernel
def t88063 : CertTree := (.conflictDup 4 6 7 9)
theorem t88063_ok : checkTreeNode 11 72 10 [1,3,0,0,9,6,5,7,8,2] [] [] t88063 = true := by
  decide +kernel
def t88062 : CertTree := (.advance 8 10 t127296)
theorem t88062_ok : checkTreeNode 11 72 10 [1,3,0,9,0,6,5,7,8,2] [] [] t88062 = true := by
  dsimp only [t88062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127296_ok]
  decide +kernel
def t88061 : CertTree := (.conflictDup 1 3 6 8)
theorem t88061_ok : checkTreeNode 11 72 10 [1,3,9,0,0,6,5,7,8,2] [] [] t88061 = true := by
  decide +kernel
def t88060 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t88060_ok : checkTreeNode 11 72 10 [1,3,0,0,0,6,5,7,8,2] [9] [] t88060 = true := by
  decide +kernel
def t88059 : CertTree := (.conflictDup 5 7 8 10)
theorem t88059_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,5,7,9,2] [] [] t88059 = true := by
  decide +kernel
def t88058 : CertTree := (.branch false t127293 [(2,t127294),(8,t127295)])
theorem t88058_ok : checkTreeNode 11 72 10 [1,3,0,9,8,6,5,7,0,2] [] [] t88058 = true := by
  dsimp only [t88058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127293_ok,t127294_ok,t127295_ok]
  decide +kernel
def t88057 : CertTree := (.conflictDup 1 3 6 8)
theorem t88057_ok : checkTreeNode 11 72 10 [1,3,9,0,8,6,5,7,0,2] [] [] t88057 = true := by
  decide +kernel
def t88056 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88056_ok : checkTreeNode 11 72 10 [1,3,0,0,8,6,5,7,0,2] [9] [] t88056 = true := by
  decide +kernel
def t88055 : CertTree := (.conflictDup 5 7 8 10)
theorem t88055_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,5,7,9,2] [] [] t88055 = true := by
  decide +kernel
def t88054 : CertTree := (.branch false t127290 [(2,t127291),(8,t127292)])
theorem t88054_ok : checkTreeNode 11 72 10 [1,3,0,8,9,6,5,7,0,2] [] [] t88054 = true := by
  dsimp only [t88054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127290_ok,t127291_ok,t127292_ok]
  decide +kernel
def t88053 : CertTree := (.conflictDup 1 3 6 8)
theorem t88053_ok : checkTreeNode 11 72 10 [1,3,9,8,0,6,5,7,0,2] [] [] t88053 = true := by
  decide +kernel
def t88052 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88052_ok : checkTreeNode 11 72 10 [1,3,0,8,0,6,5,7,0,2] [9] [] t88052 = true := by
  decide +kernel
def t88051 : CertTree := (.advance 8 10 t127289)
theorem t88051_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,5,9,8,2] [] [] t88051 = true := by
  dsimp only [t88051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127289_ok]
  decide +kernel
def t88050 : CertTree := (.advance 8 10 t127288)
theorem t88050_ok : checkTreeNode 11 72 10 [1,3,0,9,7,6,5,0,8,2] [] [] t88050 = true := by
  dsimp only [t88050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127288_ok]
  decide +kernel
def t88049 : CertTree := (.conflictDup 0 3 4 6)
theorem t88049_ok : checkTreeNode 11 72 10 [1,3,9,0,7,6,5,0,8,2] [] [] t88049 = true := by
  decide +kernel
def t88048 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t88048_ok : checkTreeNode 11 72 10 [1,3,0,0,7,6,5,0,8,2] [9] [] t88048 = true := by
  decide +kernel
def t88047 : CertTree := (.conflictDup 5 7 8 10)
theorem t88047_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,0,9,2] [] [] t88047 = true := by
  decide +kernel
def t88046 : CertTree := (.branch false t127285 [(2,t127286),(8,t127287)])
theorem t88046_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,9,0,2] [] [] t88046 = true := by
  dsimp only [t88046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127285_ok,t127286_ok,t127287_ok]
  decide +kernel
def t88045 : CertTree := (.conflictDup 0 3 4 6)
theorem t88045_ok : checkTreeNode 11 72 10 [1,3,9,8,7,6,5,0,0,2] [] [] t88045 = true := by
  decide +kernel
def t88044 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88044_ok : checkTreeNode 11 72 10 [1,3,0,8,7,6,5,0,0,2] [9] [] t88044 = true := by
  decide +kernel
def t88043 : CertTree := (.advance 8 10 t127284)
theorem t88043_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,9,8,2] [] [] t88043 = true := by
  dsimp only [t88043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127284_ok]
  decide +kernel
def t88042 : CertTree := (.advance 8 10 t127283)
theorem t88042_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,5,0,8,2] [] [] t88042 = true := by
  dsimp only [t88042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127283_ok]
  decide +kernel
def t88041 : CertTree := (.advance 8 10 t127282)
theorem t88041_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,5,0,8,2] [] [] t88041 = true := by
  dsimp only [t88041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127282_ok]
  decide +kernel
def t88040 : CertTree := (.advance 8 10 t127281)
theorem t88040_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,0,8,2] [9] [] t88040 = true := by
  dsimp only [t88040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127281_ok]
  decide +kernel
def t88039 : CertTree := (.conflictDup 5 7 8 10)
theorem t88039_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,8,9,2] [] [] t88039 = true := by
  decide +kernel
def t88038 : CertTree := (.branch false t127278 [(2,t127279),(8,t127280)])
theorem t88038_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,5,8,0,2] [] [] t88038 = true := by
  dsimp only [t88038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127278_ok,t127279_ok,t127280_ok]
  decide +kernel
def t88037 : CertTree := (.conflictDup 0 3 6 8)
theorem t88037_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,5,8,0,2] [] [] t88037 = true := by
  decide +kernel
def t88036 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t88036_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,8,0,2] [9] [] t88036 = true := by
  decide +kernel
def t88035 : CertTree := (.conflictDup 5 7 8 10)
theorem t88035_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,0,9,2] [] [] t88035 = true := by
  decide +kernel
def t88034 : CertTree := (.conflictDup 4 6 6 8)
theorem t88034_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,9,0,2] [] [] t88034 = true := by
  decide +kernel
def t88033 : CertTree := (.conflictDup 1 4 4 7)
theorem t88033_ok : checkTreeNode 11 72 10 [1,3,9,7,8,6,5,0,0,2] [] [] t88033 = true := by
  decide +kernel
def t88032 : CertTree := (.branch false t127274 [(2,t127275),(7,t127276),(8,t127277)])
theorem t88032_ok : checkTreeNode 11 72 10 [1,3,0,7,8,6,5,0,0,2] [9] [] t88032 = true := by
  dsimp only [t88032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127274_ok,t127275_ok,t127276_ok,t127277_ok]
  decide +kernel
def t88031 : CertTree := (.conflictDup 5 7 8 10)
theorem t88031_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,0,9,2] [8] [] t88031 = true := by
  decide +kernel
def t88030 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t88030_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,9,0,2] [8] [] t88030 = true := by
  decide +kernel
def t88029 : CertTree := (.dual 6 [(1,p 0x1554941c420c24418820c2)] [])
theorem t88029_ok : checkTreeNode 11 72 10 [1,3,0,7,9,6,5,0,0,2] [8] [] t88029 = true := by
  decide +kernel
def t88028 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3c62902946),(1,p 0x548420314a)] [])
theorem t88028_ok : checkTreeNode 11 72 10 [1,3,9,7,0,6,5,0,0,2] [8] [] t88028 = true := by
  decide +kernel
def t88027 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t88027_ok : checkTreeNode 11 72 10 [1,3,0,7,0,6,5,0,0,2] [9,8] [] t88027 = true := by
  decide +kernel
def t52850 : CertTree := (.conflictDup 5 7 7 9)
theorem t52850_ok : checkTreeNode 11 72 9 [1,3,0,0,0,8,5,6,7,2] [] [] t52850 = true := by
  decide +kernel
def t52849 : CertTree := (.advance 8 10 t88104)
theorem t52849_ok : checkTreeNode 11 72 9 [1,3,0,0,8,0,5,6,7,2] [] [] t52849 = true := by
  dsimp only [t52849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88104_ok]
  decide +kernel
def t52848 : CertTree := (.advance 8 10 t88103)
theorem t52848_ok : checkTreeNode 11 72 9 [1,3,0,8,0,0,5,6,7,2] [] [] t52848 = true := by
  dsimp only [t52848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88103_ok]
  decide +kernel
def t52847 : CertTree := (.conflictDup 1 3 6 8)
theorem t52847_ok : checkTreeNode 11 72 9 [1,3,8,0,0,0,5,6,7,2] [] [] t52847 = true := by
  decide +kernel
def t52846 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t52846_ok : checkTreeNode 11 72 9 [1,3,0,0,0,0,5,6,7,2] [8] [] t52846 = true := by
  decide +kernel
def t52845 : CertTree := (.branch false t88099 [(2,t88100),(3,t88101),(4,t88102)])
theorem t52845_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,5,6,8,2] [] [] t52845 = true := by
  dsimp only [t52845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88099_ok,t88100_ok,t88101_ok,t88102_ok]
  decide +kernel
def t52844 : CertTree := (.branch false t88095 [(2,t88096),(3,t88097),(8,t88098)])
theorem t52844_ok : checkTreeNode 11 72 9 [1,3,0,0,8,7,5,6,0,2] [] [] t52844 = true := by
  dsimp only [t52844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88095_ok,t88096_ok,t88097_ok,t88098_ok]
  decide +kernel
def t52843 : CertTree := (.branch false t88091 [(2,t88092),(4,t88093),(8,t88094)])
theorem t52843_ok : checkTreeNode 11 72 9 [1,3,0,8,0,7,5,6,0,2] [] [] t52843 = true := by
  dsimp only [t52843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88091_ok,t88092_ok,t88093_ok,t88094_ok]
  decide +kernel
def t52842 : CertTree := (.conflictDup 1 3 6 8)
theorem t52842_ok : checkTreeNode 11 72 9 [1,3,8,0,0,7,5,6,0,2] [] [] t52842 = true := by
  decide +kernel
def t52841 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t52841_ok : checkTreeNode 11 72 9 [1,3,0,0,0,7,5,6,0,2] [8] [] t52841 = true := by
  decide +kernel
def t52840 : CertTree := (.branch false t88087 [(2,t88088),(3,t88089),(5,t88090)])
theorem t52840_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,6,8,2] [] [] t52840 = true := by
  dsimp only [t52840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88087_ok,t88088_ok,t88089_ok,t88090_ok]
  decide +kernel
def t52839 : CertTree := (.branch false t88083 [(2,t88084),(3,t88085),(8,t88086)])
theorem t52839_ok : checkTreeNode 11 72 9 [1,3,0,0,7,8,5,6,0,2] [] [] t52839 = true := by
  dsimp only [t52839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88083_ok,t88084_ok,t88085_ok,t88086_ok]
  decide +kernel
def t52838 : CertTree := (.branch false t88079 [(2,t88080),(5,t88081),(8,t88082)])
theorem t52838_ok : checkTreeNode 11 72 9 [1,3,0,8,7,0,5,6,0,2] [] [] t52838 = true := by
  dsimp only [t52838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88079_ok,t88080_ok,t88081_ok,t88082_ok]
  decide +kernel
def t52837 : CertTree := (.conflictDup 1 3 6 8)
theorem t52837_ok : checkTreeNode 11 72 9 [1,3,8,0,7,0,5,6,0,2] [] [] t52837 = true := by
  decide +kernel
def t52836 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52836_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,6,0,2] [8] [] t52836 = true := by
  decide +kernel
def t52835 : CertTree := (.branch false t88075 [(2,t88076),(4,t88077),(5,t88078)])
theorem t52835_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,5,6,8,2] [] [] t52835 = true := by
  dsimp only [t52835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88075_ok,t88076_ok,t88077_ok,t88078_ok]
  decide +kernel
def t52834 : CertTree := (.branch false t88071 [(2,t88072),(4,t88073),(8,t88074)])
theorem t52834_ok : checkTreeNode 11 72 9 [1,3,0,7,0,8,5,6,0,2] [] [] t52834 = true := by
  dsimp only [t52834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88071_ok,t88072_ok,t88073_ok,t88074_ok]
  decide +kernel
def t52833 : CertTree := (.branch false t88067 [(2,t88068),(5,t88069),(8,t88070)])
theorem t52833_ok : checkTreeNode 11 72 9 [1,3,0,7,8,0,5,6,0,2] [] [] t52833 = true := by
  dsimp only [t52833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88067_ok,t88068_ok,t88069_ok,t88070_ok]
  decide +kernel
def t52832 : CertTree := (.conflictDup 1 3 6 8)
theorem t52832_ok : checkTreeNode 11 72 9 [1,3,8,7,0,0,5,6,0,2] [] [] t52832 = true := by
  decide +kernel
def t52831 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52831_ok : checkTreeNode 11 72 9 [1,3,0,7,0,0,5,6,0,2] [8] [] t52831 = true := by
  decide +kernel
def t52830 : CertTree := (.advance 8 10 t88066)
theorem t52830_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,8,7,2] [] [] t52830 = true := by
  dsimp only [t52830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88066_ok]
  decide +kernel
def t52829 : CertTree := (.advance 8 10 t88065)
theorem t52829_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,5,0,7,2] [] [] t52829 = true := by
  dsimp only [t52829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88065_ok]
  decide +kernel
def t52828 : CertTree := (.advance 8 10 t88064)
theorem t52828_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,5,0,7,2] [] [] t52828 = true := by
  dsimp only [t52828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88064_ok]
  decide +kernel
def t52827 : CertTree := (.conflictDup 1 3 5 7)
theorem t52827_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,5,0,7,2] [] [] t52827 = true := by
  decide +kernel
def t52826 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t52826_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,0,7,2] [8] [] t52826 = true := by
  decide +kernel
def t52825 : CertTree := (.branch false t88060 [(2,t88061),(3,t88062),(4,t88063)])
theorem t52825_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,7,8,2] [] [] t52825 = true := by
  dsimp only [t52825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88060_ok,t88061_ok,t88062_ok,t88063_ok]
  decide +kernel
def t52824 : CertTree := (.branch false t88056 [(2,t88057),(3,t88058),(8,t88059)])
theorem t52824_ok : checkTreeNode 11 72 9 [1,3,0,0,8,6,5,7,0,2] [] [] t52824 = true := by
  dsimp only [t52824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88056_ok,t88057_ok,t88058_ok,t88059_ok]
  decide +kernel
def t52823 : CertTree := (.branch false t88052 [(2,t88053),(4,t88054),(8,t88055)])
theorem t52823_ok : checkTreeNode 11 72 9 [1,3,0,8,0,6,5,7,0,2] [] [] t52823 = true := by
  dsimp only [t52823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88052_ok,t88053_ok,t88054_ok,t88055_ok]
  decide +kernel
def t52822 : CertTree := (.conflictDup 0 3 6 8)
theorem t52822_ok : checkTreeNode 11 72 9 [1,3,8,0,0,6,5,7,0,2] [] [] t52822 = true := by
  decide +kernel
def t52821 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t52821_ok : checkTreeNode 11 72 9 [1,3,0,0,0,6,5,7,0,2] [8] [] t52821 = true := by
  decide +kernel
def t52820 : CertTree := (.branch false t88048 [(2,t88049),(3,t88050),(7,t88051)])
theorem t52820_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,0,8,2] [] [] t52820 = true := by
  dsimp only [t52820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88048_ok,t88049_ok,t88050_ok,t88051_ok]
  decide +kernel
def t52819 : CertTree := (.conflictDup 4 6 6 8)
theorem t52819_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,8,0,2] [] [] t52819 = true := by
  decide +kernel
def t52818 : CertTree := (.branch false t88044 [(2,t88045),(7,t88046),(8,t88047)])
theorem t52818_ok : checkTreeNode 11 72 9 [1,3,0,8,7,6,5,0,0,2] [] [] t52818 = true := by
  dsimp only [t52818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88044_ok,t88045_ok,t88046_ok,t88047_ok]
  decide +kernel
def t52817 : CertTree := (.conflictDup 1 3 5 7)
theorem t52817_ok : checkTreeNode 11 72 9 [1,3,8,0,7,6,5,0,0,2] [] [] t52817 = true := by
  decide +kernel
def t52816 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t52816_ok : checkTreeNode 11 72 9 [1,3,0,0,7,6,5,0,0,2] [8] [] t52816 = true := by
  decide +kernel
def t52815 : CertTree := (.branch false t88040 [(2,t88041),(4,t88042),(7,t88043)])
theorem t52815_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,0,8,2] [] [] t52815 = true := by
  dsimp only [t52815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88040_ok,t88041_ok,t88042_ok,t88043_ok]
  decide +kernel
def t52814 : CertTree := (.branch false t88036 [(2,t88037),(4,t88038),(8,t88039)])
theorem t52814_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,8,0,2] [] [] t52814 = true := by
  dsimp only [t52814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88036_ok,t88037_ok,t88038_ok,t88039_ok]
  decide +kernel
def t52813 : CertTree := (.branch false t88032 [(2,t88033),(7,t88034),(8,t88035)])
theorem t52813_ok : checkTreeNode 11 72 9 [1,3,0,7,8,6,5,0,0,2] [] [] t52813 = true := by
  dsimp only [t52813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88032_ok,t88033_ok,t88034_ok,t88035_ok]
  decide +kernel
def t52812 : CertTree := (.conflictDup 1 3 5 7)
theorem t52812_ok : checkTreeNode 11 72 9 [1,3,8,7,0,6,5,0,0,2] [] [] t52812 = true := by
  decide +kernel
def t52811 : CertTree := (.branch false t88027 [(2,t88028),(4,t88029),(7,t88030),(8,t88031)])
theorem t52811_ok : checkTreeNode 11 72 9 [1,3,0,7,0,6,5,0,0,2] [8] [] t52811 = true := by
  dsimp only [t52811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88027_ok,t88028_ok,t88029_ok,t88030_ok,t88031_ok]
  decide +kernel
def t27018 : CertTree := (.branch false t52846 [(2,t52847),(3,t52848),(4,t52849),(5,t52850)])
theorem t27018_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,6,7,2] [] [] t27018 = true := by
  dsimp only [t27018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52846_ok,t52847_ok,t52848_ok,t52849_ok,t52850_ok]
  decide +kernel
def t27017 : CertTree := (.branch false t52841 [(2,t52842),(3,t52843),(4,t52844),(8,t52845)])
theorem t27017_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,5,6,0,2] [] [] t27017 = true := by
  dsimp only [t27017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52841_ok,t52842_ok,t52843_ok,t52844_ok,t52845_ok]
  decide +kernel
def t27016 : CertTree := (.branch false t52836 [(2,t52837),(3,t52838),(5,t52839),(8,t52840)])
theorem t27016_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,5,6,0,2] [] [] t27016 = true := by
  dsimp only [t27016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52836_ok,t52837_ok,t52838_ok,t52839_ok,t52840_ok]
  decide +kernel
def t27015 : CertTree := (.branch false t52831 [(2,t52832),(4,t52833),(5,t52834),(8,t52835)])
theorem t27015_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,5,6,0,2] [] [] t27015 = true := by
  dsimp only [t27015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52831_ok,t52832_ok,t52833_ok,t52834_ok,t52835_ok]
  decide +kernel
def t27014 : CertTree := (.conflictDup 0 3 6 8)
theorem t27014_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,5,6,0,2] [] [] t27014 = true := by
  decide +kernel
def t27013 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t27013_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,6,0,2] [7] [] t27013 = true := by
  decide +kernel
def t27012 : CertTree := (.branch false t52826 [(2,t52827),(3,t52828),(4,t52829),(7,t52830)])
theorem t27012_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,0,7,2] [] [] t27012 = true := by
  dsimp only [t27012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52826_ok,t52827_ok,t52828_ok,t52829_ok,t52830_ok]
  decide +kernel
def t27011 : CertTree := (.branch false t52821 [(2,t52822),(3,t52823),(4,t52824),(8,t52825)])
theorem t27011_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,7,0,2] [] [] t27011 = true := by
  dsimp only [t27011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52821_ok,t52822_ok,t52823_ok,t52824_ok,t52825_ok]
  decide +kernel
def t27010 : CertTree := (.branch false t52816 [(2,t52817),(3,t52818),(7,t52819),(8,t52820)])
theorem t27010_ok : checkTreeNode 11 72 8 [1,3,0,0,7,6,5,0,0,2] [] [] t27010 = true := by
  dsimp only [t27010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52816_ok,t52817_ok,t52818_ok,t52819_ok,t52820_ok]
  decide +kernel
def t27009 : CertTree := (.branch false t52811 [(2,t52812),(4,t52813),(7,t52814),(8,t52815)])
theorem t27009_ok : checkTreeNode 11 72 8 [1,3,0,7,0,6,5,0,0,2] [] [] t27009 = true := by
  dsimp only [t27009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52811_ok,t52812_ok,t52813_ok,t52814_ok,t52815_ok]
  decide +kernel
def t27008 : CertTree := (.conflictDup 0 3 5 7)
theorem t27008_ok : checkTreeNode 11 72 8 [1,3,7,0,0,6,5,0,0,2] [] [] t27008 = true := by
  decide +kernel
def t27007 : CertTree := (.dual 10000 [(1154,p 0x1554a41c420c3cf24418820c2),(384,p 0xaa2420e3cb1c318818c2),(385,p 0x2a42103491c318818c2),(769,p 0x54842059218c6)] [])
theorem t27007_ok : checkTreeNode 11 72 8 [1,3,0,0,0,6,5,0,0,2] [7] [] t27007 = true := by
  decide +kernel
def t11092 : CertTree := (.branch false t27013 [(2,t27014),(3,t27015),(4,t27016),(5,t27017),(8,t27018)])
theorem t11092_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,6,0,2] [] [] t11092 = true := by
  dsimp only [t11092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27013_ok,t27014_ok,t27015_ok,t27016_ok,t27017_ok,t27018_ok]
  decide +kernel
def t11091 : CertTree := (.branch false t27007 [(2,t27008),(3,t27009),(4,t27010),(7,t27011),(8,t27012)])
theorem t11091_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,5,0,0,2] [] [] t11091 = true := by
  dsimp only [t11091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27007_ok,t27008_ok,t27009_ok,t27010_ok,t27011_ok,t27012_ok]
  decide +kernel
end Pure11L72
