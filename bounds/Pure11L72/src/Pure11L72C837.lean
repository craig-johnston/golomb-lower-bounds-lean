import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227637 : CertTree := (.conflictDup 3 6 7 10)
theorem t227637_ok : checkTreeNode 11 72 16 [3,1,7,13,6,10,2,15,9,5] [] [] t227637 = true := by
  decide +kernel
def t227636 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227636_ok : checkTreeNode 11 72 16 [3,1,7,13,6,10,2,0,9,5] [15] [] t227636 = true := by
  decide +kernel
def t224211 : CertTree := (.branch false t227636 [(7,t227637)])
theorem t224211_ok : checkTreeNode 11 72 15 [3,1,7,13,6,10,2,0,9,5] [] [] t224211 = true := by
  dsimp only [t224211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227636_ok,t227637_ok]
  decide +kernel
def t216229 : CertTree := (.conflictDup 4 6 7 9)
theorem t216229_ok : checkTreeNode 11 72 14 [3,1,7,0,6,13,2,10,9,5] [] [] t216229 = true := by
  decide +kernel
def t216228 : CertTree := (.conflictDup 0 4 7 10)
theorem t216228_ok : checkTreeNode 11 72 14 [3,1,7,13,6,0,2,10,9,5] [] [] t216228 = true := by
  decide +kernel
def t216227 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t216227_ok : checkTreeNode 11 72 14 [3,1,7,0,6,0,2,10,9,5] [13] [] t216227 = true := by
  decide +kernel
def t216226 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t216226_ok : checkTreeNode 11 72 14 [3,1,7,0,6,10,2,13,9,5] [] [] t216226 = true := by
  decide +kernel
def t216225 : CertTree := (.advance 8 10 t224211)
theorem t216225_ok : checkTreeNode 11 72 14 [3,1,7,13,6,10,2,0,9,5] [] [] t216225 = true := by
  dsimp only [t216225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224211_ok]
  decide +kernel
def t216224 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t216224_ok : checkTreeNode 11 72 14 [3,1,7,0,6,10,2,0,9,5] [13] [] t216224 = true := by
  decide +kernel
def t199834 : CertTree := (.conflictDup 4 7 7 10)
theorem t199834_ok : checkTreeNode 11 72 13 [3,1,10,0,6,12,2,7,8,5] [] [] t199834 = true := by
  decide +kernel
def t199833 : CertTree := (.conflictDup 2 4 6 10)
theorem t199833_ok : checkTreeNode 11 72 13 [3,1,10,12,6,0,2,7,8,5] [] [] t199833 = true := by
  decide +kernel
def t199832 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199832_ok : checkTreeNode 11 72 13 [3,1,10,0,6,0,2,7,8,5] [12] [] t199832 = true := by
  decide +kernel
def t199831 : CertTree := (.branch false t216227 [(3,t216228),(5,t216229)])
theorem t199831_ok : checkTreeNode 11 72 13 [3,1,7,0,6,0,2,10,9,5] [] [] t199831 = true := by
  dsimp only [t199831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216227_ok,t216228_ok,t216229_ok]
  decide +kernel
def t199830 : CertTree := (.branch false t216224 [(3,t216225),(7,t216226)])
theorem t199830_ok : checkTreeNode 11 72 13 [3,1,7,0,6,10,2,0,9,5] [] [] t199830 = true := by
  dsimp only [t199830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216224_ok,t216225_ok,t216226_ok]
  decide +kernel
def t199829 : CertTree := (.conflictDup 0 4 7 9)
theorem t199829_ok : checkTreeNode 11 72 13 [3,1,10,6,0,7,2,12,8,5] [] [] t199829 = true := by
  decide +kernel
def t199828 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t199828_ok : checkTreeNode 11 72 13 [3,1,10,6,12,7,2,0,8,5] [] [] t199828 = true := by
  decide +kernel
def t199827 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199827_ok : checkTreeNode 11 72 13 [3,1,10,6,0,7,2,0,8,5] [12] [] t199827 = true := by
  decide +kernel
def t199826 : CertTree := (.conflictDup 6 8 8 10)
theorem t199826_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,2,12,9,5] [] [] t199826 = true := by
  decide +kernel
def t199825 : CertTree := (.conflictDup 5 7 8 10)
theorem t199825_ok : checkTreeNode 11 72 13 [3,1,6,11,8,12,2,0,9,5] [] [] t199825 = true := by
  decide +kernel
def t199824 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199824_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,2,0,9,5] [12] [] t199824 = true := by
  decide +kernel
def t172665 : CertTree := (.conflictDup 3 6 7 10)
theorem t172665_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,2,11,7,5] [] [] t172665 = true := by
  decide +kernel
def t172664 : CertTree := (.conflictDup 1 3 8 10)
theorem t172664_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,2,0,7,5] [] [] t172664 = true := by
  decide +kernel
def t172663 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172663_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,2,0,7,5] [11] [] t172663 = true := by
  decide +kernel
def t172662 : CertTree := (.conflictDup 5 7 8 10)
theorem t172662_ok : checkTreeNode 11 72 12 [3,1,0,10,6,11,2,7,8,5] [] [] t172662 = true := by
  decide +kernel
def t172661 : CertTree := (.conflictDup 0 3 7 9)
theorem t172661_ok : checkTreeNode 11 72 12 [3,1,11,10,6,0,2,7,8,5] [] [] t172661 = true := by
  decide +kernel
def t172660 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172660_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,2,7,8,5] [11] [] t172660 = true := by
  decide +kernel
def t172659 : CertTree := (.branch false t199832 [(3,t199833),(5,t199834)])
theorem t172659_ok : checkTreeNode 11 72 12 [3,1,10,0,6,0,2,7,8,5] [] [] t172659 = true := by
  dsimp only [t172659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199832_ok,t199833_ok,t199834_ok]
  decide +kernel
def t172658 : CertTree := (.conflictDup 4 6 7 9)
theorem t172658_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,2,7,10,5] [] [] t172658 = true := by
  decide +kernel
def t172657 : CertTree := (.conflictDup 0 3 8 10)
theorem t172657_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,2,7,10,5] [] [] t172657 = true := by
  decide +kernel
def t172656 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172656_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,2,7,10,5] [11] [] t172656 = true := by
  decide +kernel
def t172655 : CertTree := (.conflictDup 4 6 7 9)
theorem t172655_ok : checkTreeNode 11 72 12 [3,1,0,7,6,11,2,8,9,5] [] [] t172655 = true := by
  decide +kernel
def t172654 : CertTree := (.conflictDup 0 4 7 10)
theorem t172654_ok : checkTreeNode 11 72 12 [3,1,11,7,6,0,2,8,9,5] [] [] t172654 = true := by
  decide +kernel
def t172653 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172653_ok : checkTreeNode 11 72 12 [3,1,0,7,6,0,2,8,9,5] [11] [] t172653 = true := by
  decide +kernel
def t172652 : CertTree := (.advance 6 8 t199831)
theorem t172652_ok : checkTreeNode 11 72 12 [3,1,7,0,6,0,2,10,9,5] [] [] t172652 = true := by
  dsimp only [t172652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199831_ok]
  decide +kernel
def t172651 : CertTree := (.advance 5 7 t199830)
theorem t172651_ok : checkTreeNode 11 72 12 [3,1,7,0,6,10,2,0,9,5] [] [] t172651 = true := by
  dsimp only [t172651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199830_ok]
  decide +kernel
def t172650 : CertTree := (.conflictDup 3 6 7 10)
theorem t172650_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,2,11,7,5] [] [] t172650 = true := by
  decide +kernel
def t172649 : CertTree := (.conflictDup 1 3 8 10)
theorem t172649_ok : checkTreeNode 11 72 12 [3,1,11,6,9,8,2,0,7,5] [] [] t172649 = true := by
  decide +kernel
def t172648 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172648_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,2,0,7,5] [11] [] t172648 = true := by
  decide +kernel
def t172647 : CertTree := (.conflictDup 5 7 8 10)
theorem t172647_ok : checkTreeNode 11 72 12 [3,1,0,6,10,11,2,7,8,5] [] [] t172647 = true := by
  decide +kernel
def t172646 : CertTree := (.conflictDup 0 3 7 9)
theorem t172646_ok : checkTreeNode 11 72 12 [3,1,11,6,10,0,2,7,8,5] [] [] t172646 = true := by
  decide +kernel
def t172645 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172645_ok : checkTreeNode 11 72 12 [3,1,0,6,10,0,2,7,8,5] [11] [] t172645 = true := by
  decide +kernel
def t172644 : CertTree := (.conflictDup 4 6 6 9)
theorem t172644_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,2,7,10,5] [] [] t172644 = true := by
  decide +kernel
def t172643 : CertTree := (.conflictDup 0 3 8 10)
theorem t172643_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,2,7,10,5] [] [] t172643 = true := by
  decide +kernel
def t172642 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172642_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,2,7,10,5] [11] [] t172642 = true := by
  decide +kernel
def t172641 : CertTree := (.conflictDup 6 8 8 10)
theorem t172641_ok : checkTreeNode 11 72 12 [3,1,0,6,10,7,2,11,8,5] [] [] t172641 = true := by
  decide +kernel
def t172640 : CertTree := (.conflictDup 2 4 4 6)
theorem t172640_ok : checkTreeNode 11 72 12 [3,1,11,6,10,7,2,0,8,5] [] [] t172640 = true := by
  decide +kernel
def t172639 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172639_ok : checkTreeNode 11 72 12 [3,1,0,6,10,7,2,0,8,5] [11] [] t172639 = true := by
  decide +kernel
def t172638 : CertTree := (.branch false t199827 [(4,t199828),(7,t199829)])
theorem t172638_ok : checkTreeNode 11 72 12 [3,1,10,6,0,7,2,0,8,5] [] [] t172638 = true := by
  dsimp only [t172638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199827_ok,t199828_ok,t199829_ok]
  decide +kernel
def t172637 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t172637_ok : checkTreeNode 11 72 12 [3,1,0,6,0,7,2,8,11,5] [] [] t172637 = true := by
  decide +kernel
def t172636 : CertTree := (.conflictDup 3 5 5 8)
theorem t172636_ok : checkTreeNode 11 72 12 [3,1,0,6,11,7,2,8,0,5] [] [] t172636 = true := by
  decide +kernel
def t172635 : CertTree := (.conflictDup 2 4 5 8)
theorem t172635_ok : checkTreeNode 11 72 12 [3,1,11,6,0,7,2,8,0,5] [] [] t172635 = true := by
  decide +kernel
def t172634 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t172634_ok : checkTreeNode 11 72 12 [3,1,0,6,0,7,2,8,0,5] [11] [] t172634 = true := by
  decide +kernel
def t172633 : CertTree := (.conflictDup 3 6 6 10)
theorem t172633_ok : checkTreeNode 11 72 12 [3,1,0,6,7,11,2,8,9,5] [] [] t172633 = true := by
  decide +kernel
def t172632 : CertTree := (.conflictDup 2 4 7 9)
theorem t172632_ok : checkTreeNode 11 72 12 [3,1,11,6,7,0,2,8,9,5] [] [] t172632 = true := by
  decide +kernel
def t172631 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172631_ok : checkTreeNode 11 72 12 [3,1,0,6,7,0,2,8,9,5] [11] [] t172631 = true := by
  decide +kernel
def t172630 : CertTree := (.conflictDup 3 5 6 8)
theorem t172630_ok : checkTreeNode 11 72 12 [3,1,0,6,7,8,2,11,9,5] [] [] t172630 = true := by
  decide +kernel
def t172629 : CertTree := (.conflictDup 2 4 4 7)
theorem t172629_ok : checkTreeNode 11 72 12 [3,1,11,6,7,8,2,0,9,5] [] [] t172629 = true := by
  decide +kernel
def t172628 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172628_ok : checkTreeNode 11 72 12 [3,1,0,6,7,8,2,0,9,5] [11] [] t172628 = true := by
  decide +kernel
def t172627 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t172627_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,2,11,9,5] [] [] t172627 = true := by
  decide +kernel
def t172626 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t172626_ok : checkTreeNode 11 72 12 [3,1,6,0,8,11,2,0,9,5] [] [] t172626 = true := by
  decide +kernel
def t172625 : CertTree := (.branch false t199824 [(5,t199825),(7,t199826)])
theorem t172625_ok : checkTreeNode 11 72 12 [3,1,6,11,8,0,2,0,9,5] [] [] t172625 = true := by
  dsimp only [t172625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199824_ok,t199825_ok,t199826_ok]
  decide +kernel
def t172624 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172624_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,2,0,9,5] [11] [] t172624 = true := by
  decide +kernel
def t137612 : CertTree := (.branch false t172663 [(2,t172664),(7,t172665)])
theorem t137612_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,2,0,7,5] [] [] t137612 = true := by
  dsimp only [t137612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172663_ok,t172664_ok,t172665_ok]
  decide +kernel
def t137611 : CertTree := (.conflictDup 5 7 8 10)
theorem t137611_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,2,9,7,5] [] [] t137611 = true := by
  decide +kernel
def t137610 : CertTree := (.conflictDup 2 4 6 9)
theorem t137610_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,2,9,7,5] [] [] t137610 = true := by
  decide +kernel
def t137609 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t137609_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,2,9,7,5] [10] [] t137609 = true := by
  decide +kernel
def t137608 : CertTree := (.conflictDup 6 8 8 10)
theorem t137608_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,2,10,7,5] [] [] t137608 = true := by
  decide +kernel
def t137607 : CertTree := (.conflictDup 1 3 5 7)
theorem t137607_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,2,0,7,5] [] [] t137607 = true := by
  decide +kernel
def t137606 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t137606_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,2,0,7,5] [10] [] t137606 = true := by
  decide +kernel
def t137605 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137605_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,2,7,8,5] [] [] t137605 = true := by
  decide +kernel
def t137604 : CertTree := (.branch false t172660 [(2,t172661),(5,t172662)])
theorem t137604_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,2,7,8,5] [] [] t137604 = true := by
  dsimp only [t137604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172660_ok,t172661_ok,t172662_ok]
  decide +kernel
def t137603 : CertTree := (.advance 1 3 t172659)
theorem t137603_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,2,7,8,5] [] [] t137603 = true := by
  dsimp only [t137603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172659_ok]
  decide +kernel
def t137602 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137602_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,2,7,8,5] [10] [] t137602 = true := by
  decide +kernel
def t137601 : CertTree := (.branch false t172656 [(2,t172657),(5,t172658)])
theorem t137601_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,2,7,10,5] [] [] t137601 = true := by
  dsimp only [t137601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172656_ok,t172657_ok,t172658_ok]
  decide +kernel
def t137600 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137600_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,2,7,0,5] [] [] t137600 = true := by
  decide +kernel
def t137599 : CertTree := (.conflictDup 0 3 3 5)
theorem t137599_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,2,7,0,5] [] [] t137599 = true := by
  decide +kernel
def t137598 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137598_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,2,7,0,5] [10] [] t137598 = true := by
  decide +kernel
def t137597 : CertTree := (.conflictDup 4 7 8 10)
theorem t137597_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,2,0,10,5] [] [] t137597 = true := by
  decide +kernel
def t137596 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137596_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,2,10,0,5] [] [] t137596 = true := by
  decide +kernel
def t137595 : CertTree := (.conflictDup 0 3 3 5)
theorem t137595_ok : checkTreeNode 11 72 11 [3,1,10,8,6,7,2,0,0,5] [] [] t137595 = true := by
  decide +kernel
def t137594 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137594_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,2,0,0,5] [10] [] t137594 = true := by
  decide +kernel
def t137593 : CertTree := (.branch false t172653 [(2,t172654),(5,t172655)])
theorem t137593_ok : checkTreeNode 11 72 11 [3,1,0,7,6,0,2,8,9,5] [] [] t137593 = true := by
  dsimp only [t137593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172653_ok,t172654_ok,t172655_ok]
  decide +kernel
def t137592 : CertTree := (.advance 0 3 t172652)
theorem t137592_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,2,10,9,5] [] [] t137592 = true := by
  dsimp only [t137592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172652_ok]
  decide +kernel
def t137591 : CertTree := (.advance 0 3 t172651)
theorem t137591_ok : checkTreeNode 11 72 11 [3,1,7,0,6,10,2,0,9,5] [] [] t137591 = true := by
  dsimp only [t137591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172651_ok]
  decide +kernel
def t137590 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137590_ok : checkTreeNode 11 72 11 [3,1,7,10,6,0,2,0,9,5] [] [] t137590 = true := by
  decide +kernel
def t137589 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137589_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,2,0,9,5] [10] [] t137589 = true := by
  decide +kernel
def t137588 : CertTree := (.branch false t172648 [(2,t172649),(7,t172650)])
theorem t137588_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,2,0,7,5] [] [] t137588 = true := by
  dsimp only [t137588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172648_ok,t172649_ok,t172650_ok]
  decide +kernel
def t137587 : CertTree := (.conflictDup 5 7 8 10)
theorem t137587_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,2,9,7,5] [] [] t137587 = true := by
  decide +kernel
def t137586 : CertTree := (.conflictDup 2 4 7 9)
theorem t137586_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,2,9,7,5] [] [] t137586 = true := by
  decide +kernel
def t137585 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t137585_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,2,9,7,5] [10] [] t137585 = true := by
  decide +kernel
def t137584 : CertTree := (.conflictDup 6 8 8 10)
theorem t137584_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,2,10,7,5] [] [] t137584 = true := by
  decide +kernel
def t137583 : CertTree := (.conflictDup 1 3 5 7)
theorem t137583_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,2,0,7,5] [] [] t137583 = true := by
  decide +kernel
def t137582 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t137582_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,2,0,7,5] [10] [] t137582 = true := by
  decide +kernel
def t137581 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t137581_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,2,7,8,5] [] [] t137581 = true := by
  decide +kernel
def t137580 : CertTree := (.branch false t172645 [(2,t172646),(5,t172647)])
theorem t137580_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,2,7,8,5] [] [] t137580 = true := by
  dsimp only [t137580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172645_ok,t172646_ok,t172647_ok]
  decide +kernel
def t137579 : CertTree := (.conflictDup 0 4 7 10)
theorem t137579_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,2,7,8,5] [] [] t137579 = true := by
  decide +kernel
def t137578 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137578_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,2,7,8,5] [10] [] t137578 = true := by
  decide +kernel
def t137577 : CertTree := (.branch false t172642 [(2,t172643),(5,t172644)])
theorem t137577_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,2,7,10,5] [] [] t137577 = true := by
  dsimp only [t137577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172642_ok,t172643_ok,t172644_ok]
  decide +kernel
def t137576 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137576_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,2,7,0,5] [] [] t137576 = true := by
  decide +kernel
def t137575 : CertTree := (.conflictDup 0 3 3 5)
theorem t137575_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,2,7,0,5] [] [] t137575 = true := by
  decide +kernel
def t137574 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137574_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,2,7,0,5] [10] [] t137574 = true := by
  decide +kernel
def t137573 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137573_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,2,10,8,5] [] [] t137573 = true := by
  decide +kernel
def t137572 : CertTree := (.branch false t172639 [(2,t172640),(7,t172641)])
theorem t137572_ok : checkTreeNode 11 72 11 [3,1,0,6,10,7,2,0,8,5] [] [] t137572 = true := by
  dsimp only [t137572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172639_ok,t172640_ok,t172641_ok]
  decide +kernel
def t137571 : CertTree := (.advance 1 3 t172638)
theorem t137571_ok : checkTreeNode 11 72 11 [3,1,10,6,0,7,2,0,8,5] [] [] t137571 = true := by
  dsimp only [t137571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172638_ok]
  decide +kernel
def t137570 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137570_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,2,0,8,5] [10] [] t137570 = true := by
  decide +kernel
def t137569 : CertTree := (.branch false t172634 [(2,t172635),(4,t172636),(8,t172637)])
theorem t137569_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,2,8,0,5] [] [] t137569 = true := by
  dsimp only [t137569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172634_ok,t172635_ok,t172636_ok,t172637_ok]
  decide +kernel
def t137568 : CertTree := (.conflictDup 4 6 8 10)
theorem t137568_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,2,0,10,5] [] [] t137568 = true := by
  decide +kernel
def t137567 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t137567_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,2,10,0,5] [] [] t137567 = true := by
  decide +kernel
def t137566 : CertTree := (.conflictDup 1 4 4 7)
theorem t137566_ok : checkTreeNode 11 72 11 [3,1,10,6,8,7,2,0,0,5] [] [] t137566 = true := by
  decide +kernel
def t137565 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137565_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,2,0,0,5] [10] [] t137565 = true := by
  decide +kernel
def t137564 : CertTree := (.branch false t172631 [(2,t172632),(5,t172633)])
theorem t137564_ok : checkTreeNode 11 72 11 [3,1,0,6,7,0,2,8,9,5] [] [] t137564 = true := by
  dsimp only [t137564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172631_ok,t172632_ok,t172633_ok]
  decide +kernel
def t137563 : CertTree := (.branch false t172628 [(2,t172629),(7,t172630)])
theorem t137563_ok : checkTreeNode 11 72 11 [3,1,0,6,7,8,2,0,9,5] [] [] t137563 = true := by
  dsimp only [t137563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172628_ok,t172629_ok,t172630_ok]
  decide +kernel
def t137562 : CertTree := (.branch false t172624 [(3,t172625),(5,t172626),(7,t172627)])
theorem t137562_ok : checkTreeNode 11 72 11 [3,1,6,0,8,0,2,0,9,5] [] [] t137562 = true := by
  dsimp only [t137562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172624_ok,t172625_ok,t172626_ok,t172627_ok]
  decide +kernel
def t98806 : CertTree := (.conflictDup 4 6 7 9)
theorem t98806_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,2,8,7,5] [] [] t98806 = true := by
  decide +kernel
def t98805 : CertTree := (.conflictDup 3 5 7 9)
theorem t98805_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,2,8,7,5] [] [] t98805 = true := by
  decide +kernel
def t98804 : CertTree := (.conflictDup 1 3 6 8)
theorem t98804_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,2,8,7,5] [] [] t98804 = true := by
  decide +kernel
def t98803 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98803_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,2,8,7,5] [9] [] t98803 = true := by
  decide +kernel
def t98802 : CertTree := (.conflictDup 4 7 7 9)
theorem t98802_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,2,9,7,5] [] [] t98802 = true := by
  decide +kernel
def t98801 : CertTree := (.advance 5 7 t137612)
theorem t98801_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,2,0,7,5] [] [] t98801 = true := by
  dsimp only [t98801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137612_ok]
  decide +kernel
def t98800 : CertTree := (.conflictDup 1 3 5 7)
theorem t98800_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,2,0,7,5] [] [] t98800 = true := by
  decide +kernel
def t98799 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t98799_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,2,0,7,5] [9] [] t98799 = true := by
  decide +kernel
def t98798 : CertTree := (.branch false t137609 [(2,t137610),(5,t137611)])
theorem t98798_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,2,9,7,5] [] [] t98798 = true := by
  dsimp only [t98798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137609_ok,t137610_ok,t137611_ok]
  decide +kernel
def t98797 : CertTree := (.branch false t137606 [(2,t137607),(7,t137608)])
theorem t98797_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,2,0,7,5] [] [] t98797 = true := by
  dsimp only [t98797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137606_ok,t137607_ok,t137608_ok]
  decide +kernel
def t98796 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98796_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,2,0,7,5] [] [] t98796 = true := by
  decide +kernel
def t98795 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98795_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,2,0,7,5] [9] [] t98795 = true := by
  decide +kernel
def t98794 : CertTree := (.branch false t137602 [(2,t137603),(3,t137604),(5,t137605)])
theorem t98794_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,2,7,8,5] [] [] t98794 = true := by
  dsimp only [t98794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137602_ok,t137603_ok,t137604_ok,t137605_ok]
  decide +kernel
def t98793 : CertTree := (.branch false t137598 [(2,t137599),(5,t137600),(8,t137601)])
theorem t98793_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,2,7,0,5] [] [] t98793 = true := by
  dsimp only [t98793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137598_ok,t137599_ok,t137600_ok,t137601_ok]
  decide +kernel
def t98792 : CertTree := (.branch false t137594 [(2,t137595),(7,t137596),(8,t137597)])
theorem t98792_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,2,0,0,5] [] [] t98792 = true := by
  dsimp only [t98792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137594_ok,t137595_ok,t137596_ok,t137597_ok]
  decide +kernel
def t98791 : CertTree := (.advance 6 8 t137593)
theorem t98791_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,2,8,9,5] [] [] t98791 = true := by
  dsimp only [t98791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137593_ok]
  decide +kernel
def t98790 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98790_ok : checkTreeNode 11 72 10 [3,1,0,7,6,9,2,8,0,5] [] [] t98790 = true := by
  decide +kernel
def t98789 : CertTree := (.conflictDup 1 3 6 8)
theorem t98789_ok : checkTreeNode 11 72 10 [3,1,9,7,6,0,2,8,0,5] [] [] t98789 = true := by
  decide +kernel
def t98788 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t98788_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,2,8,0,5] [9] [] t98788 = true := by
  decide +kernel
def t98787 : CertTree := (.conflictDup 4 6 8 10)
theorem t98787_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,2,0,9,5] [] [] t98787 = true := by
  decide +kernel
def t98786 : CertTree := (.dual 10001 [(116,p 0x15292814938a498524a3c718830c2),(465,p 0xa94940a49c4a4c24418820c2),(931,p 0xa94940949c4a4c24418820c2)] [])
theorem t98786_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,2,9,0,5] [] [] t98786 = true := by
  decide +kernel
def t98785 : CertTree := (.conflictDup 1 3 5 7)
theorem t98785_ok : checkTreeNode 11 72 10 [3,1,9,7,6,8,2,0,0,5] [] [] t98785 = true := by
  decide +kernel
def t98784 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t98784_ok : checkTreeNode 11 72 10 [3,1,0,7,6,8,2,0,0,5] [9] [] t98784 = true := by
  decide +kernel
def t98783 : CertTree := (.branch false t137589 [(3,t137590),(5,t137591),(7,t137592)])
theorem t98783_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,2,0,9,5] [] [] t98783 = true := by
  dsimp only [t98783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137589_ok,t137590_ok,t137591_ok,t137592_ok]
  decide +kernel
def t98782 : CertTree := (.conflictDup 0 3 6 8)
theorem t98782_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,2,9,0,5] [] [] t98782 = true := by
  decide +kernel
def t98781 : CertTree := (.conflictDup 0 3 5 7)
theorem t98781_ok : checkTreeNode 11 72 10 [3,1,7,0,6,9,2,0,0,5] [] [] t98781 = true := by
  decide +kernel
def t98780 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t98780_ok : checkTreeNode 11 72 10 [3,1,7,9,6,0,2,0,0,5] [] [] t98780 = true := by
  decide +kernel
def t98779 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98779_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,2,0,0,5] [9] [] t98779 = true := by
  decide +kernel
def t98778 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t98778_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,2,8,7,5] [] [] t98778 = true := by
  decide +kernel
def t98777 : CertTree := (.conflictDup 3 5 7 9)
theorem t98777_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,2,8,7,5] [] [] t98777 = true := by
  decide +kernel
def t98776 : CertTree := (.conflictDup 2 4 7 9)
theorem t98776_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,2,8,7,5] [] [] t98776 = true := by
  decide +kernel
def t98775 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98775_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,2,8,7,5] [9] [] t98775 = true := by
  decide +kernel
def t98774 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98774_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,2,9,7,5] [] [] t98774 = true := by
  decide +kernel
def t98773 : CertTree := (.advance 5 7 t137588)
theorem t98773_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,2,0,7,5] [] [] t98773 = true := by
  dsimp only [t98773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137588_ok]
  decide +kernel
def t98772 : CertTree := (.conflictDup 1 3 5 7)
theorem t98772_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,2,0,7,5] [] [] t98772 = true := by
  decide +kernel
def t98771 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98771_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,2,0,7,5] [9] [] t98771 = true := by
  decide +kernel
def t98770 : CertTree := (.branch false t137585 [(2,t137586),(5,t137587)])
theorem t98770_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,2,9,7,5] [] [] t98770 = true := by
  dsimp only [t98770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137585_ok,t137586_ok,t137587_ok]
  decide +kernel
def t98769 : CertTree := (.branch false t137582 [(2,t137583),(7,t137584)])
theorem t98769_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,2,0,7,5] [] [] t98769 = true := by
  dsimp only [t98769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137582_ok,t137583_ok,t137584_ok]
  decide +kernel
def t98768 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98768_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,2,0,7,5] [] [] t98768 = true := by
  decide +kernel
def t98767 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98767_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,2,0,7,5] [9] [] t98767 = true := by
  decide +kernel
def t98766 : CertTree := (.branch false t137578 [(2,t137579),(4,t137580),(5,t137581)])
theorem t98766_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,2,7,8,5] [] [] t98766 = true := by
  dsimp only [t98766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137578_ok,t137579_ok,t137580_ok,t137581_ok]
  decide +kernel
def t98765 : CertTree := (.branch false t137574 [(2,t137575),(5,t137576),(8,t137577)])
theorem t98765_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,2,7,0,5] [] [] t98765 = true := by
  dsimp only [t98765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137574_ok,t137575_ok,t137576_ok,t137577_ok]
  decide +kernel
def t98764 : CertTree := (.branch false t137570 [(2,t137571),(4,t137572),(7,t137573)])
theorem t98764_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,2,0,8,5] [] [] t98764 = true := by
  dsimp only [t98764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137570_ok,t137571_ok,t137572_ok,t137573_ok]
  decide +kernel
def t98763 : CertTree := (.advance 6 8 t137569)
theorem t98763_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,2,8,0,5] [] [] t98763 = true := by
  dsimp only [t98763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137569_ok]
  decide +kernel
def t98762 : CertTree := (.branch false t137565 [(2,t137566),(7,t137567),(8,t137568)])
theorem t98762_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,2,0,0,5] [] [] t98762 = true := by
  dsimp only [t98762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137565_ok,t137566_ok,t137567_ok,t137568_ok]
  decide +kernel
def t98761 : CertTree := (.advance 6 8 t137564)
theorem t98761_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,2,8,9,5] [] [] t98761 = true := by
  dsimp only [t98761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137564_ok]
  decide +kernel
def t98760 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98760_ok : checkTreeNode 11 72 10 [3,1,0,6,7,9,2,8,0,5] [] [] t98760 = true := by
  decide +kernel
def t98759 : CertTree := (.conflictDup 1 3 6 8)
theorem t98759_ok : checkTreeNode 11 72 10 [3,1,9,6,7,0,2,8,0,5] [] [] t98759 = true := by
  decide +kernel
def t98758 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t98758_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,2,8,0,5] [9] [] t98758 = true := by
  decide +kernel
def t98757 : CertTree := (.advance 5 7 t137563)
theorem t98757_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,2,0,9,5] [] [] t98757 = true := by
  dsimp only [t98757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137563_ok]
  decide +kernel
def t98756 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98756_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,2,9,0,5] [] [] t98756 = true := by
  decide +kernel
def t98755 : CertTree := (.conflictDup 1 3 5 7)
theorem t98755_ok : checkTreeNode 11 72 10 [3,1,9,6,7,8,2,0,0,5] [] [] t98755 = true := by
  decide +kernel
def t98754 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t98754_ok : checkTreeNode 11 72 10 [3,1,0,6,7,8,2,0,0,5] [9] [] t98754 = true := by
  decide +kernel
def t98753 : CertTree := (.advance 0 3 t137562)
theorem t98753_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,2,0,9,5] [] [] t98753 = true := by
  dsimp only [t98753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137562_ok]
  decide +kernel
def t98752 : CertTree := (.dual 9999 [(714,p 0x54a4a0524e44831468a41852082902),(1429,p 0x1494873182108),(714,p 0x1494863182108),(1429,p 0x1294863182108)] [])
theorem t98752_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,2,9,0,5] [] [] t98752 = true := by
  decide +kernel
def t98751 : CertTree := (.dual 8 [(1,p 0x1544841c58841842082102),(3,p 0x1544841c2108)] [])
theorem t98751_ok : checkTreeNode 11 72 10 [3,1,6,0,8,9,2,0,0,5] [] [] t98751 = true := by
  decide +kernel
def t98750 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t98750_ok : checkTreeNode 11 72 10 [3,1,6,9,8,0,2,0,0,5] [] [] t98750 = true := by
  decide +kernel
def t98749 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98749_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,2,0,0,5] [9] [] t98749 = true := by
  decide +kernel
def t60765 : CertTree := (.branch false t98803 [(2,t98804),(3,t98805),(5,t98806)])
theorem t60765_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,8,7,5] [] [] t60765 = true := by
  dsimp only [t60765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98803_ok,t98804_ok,t98805_ok,t98806_ok]
  decide +kernel
def t60764 : CertTree := (.branch false t98799 [(2,t98800),(3,t98801),(7,t98802)])
theorem t60764_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,2,0,7,5] [] [] t60764 = true := by
  dsimp only [t60764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98799_ok,t98800_ok,t98801_ok,t98802_ok]
  decide +kernel
def t60763 : CertTree := (.branch false t98795 [(2,t98796),(5,t98797),(7,t98798)])
theorem t60763_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,2,0,7,5] [] [] t60763 = true := by
  dsimp only [t60763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98795_ok,t98796_ok,t98797_ok,t98798_ok]
  decide +kernel
def t60762 : CertTree := (.conflictDup 0 3 8 10)
theorem t60762_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,2,0,7,5] [] [] t60762 = true := by
  decide +kernel
def t60761 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60761_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,0,7,5] [8] [] t60761 = true := by
  decide +kernel
def t60760 : CertTree := (.advance 6 8 t98794)
theorem t60760_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,7,8,5] [] [] t60760 = true := by
  dsimp only [t60760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98794_ok]
  decide +kernel
def t60759 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t60759_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,2,7,0,5] [] [] t60759 = true := by
  decide +kernel
def t60758 : CertTree := (.advance 6 8 t98793)
theorem t60758_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,2,7,0,5] [] [] t60758 = true := by
  dsimp only [t60758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98793_ok]
  decide +kernel
def t60757 : CertTree := (.conflictDup 1 3 6 8)
theorem t60757_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,2,7,0,5] [] [] t60757 = true := by
  decide +kernel
def t60756 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60756_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,7,0,5] [8] [] t60756 = true := by
  decide +kernel
def t60755 : CertTree := (.conflictDup 4 6 8 10)
theorem t60755_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,2,0,8,5] [] [] t60755 = true := by
  decide +kernel
def t60754 : CertTree := (.dual 9999 [(1333,p 0x2a5250292712930f24418820c2),(667,p 0x1294891c318818c2)] [])
theorem t60754_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,2,8,0,5] [] [] t60754 = true := by
  decide +kernel
def t60753 : CertTree := (.advance 5 7 t98792)
theorem t60753_ok : checkTreeNode 11 72 9 [3,1,0,8,6,7,2,0,0,5] [] [] t60753 = true := by
  dsimp only [t60753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98792_ok]
  decide +kernel
def t60752 : CertTree := (.conflictDup 1 3 5 7)
theorem t60752_ok : checkTreeNode 11 72 9 [3,1,8,0,6,7,2,0,0,5] [] [] t60752 = true := by
  decide +kernel
def t60751 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60751_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,2,0,0,5] [8] [] t60751 = true := by
  decide +kernel
def t60750 : CertTree := (.conflictDup 3 5 8 10)
theorem t60750_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,2,0,8,5] [] [] t60750 = true := by
  decide +kernel
def t60749 : CertTree := (.branch false t98788 [(2,t98789),(5,t98790),(8,t98791)])
theorem t60749_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,2,8,0,5] [] [] t60749 = true := by
  dsimp only [t60749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98788_ok,t98789_ok,t98790_ok,t98791_ok]
  decide +kernel
def t60748 : CertTree := (.branch false t98784 [(2,t98785),(7,t98786),(8,t98787)])
theorem t60748_ok : checkTreeNode 11 72 9 [3,1,0,7,6,8,2,0,0,5] [] [] t60748 = true := by
  dsimp only [t60748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98784_ok,t98785_ok,t98786_ok,t98787_ok]
  decide +kernel
def t60747 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t60747_ok : checkTreeNode 11 72 9 [3,1,8,7,6,0,2,0,0,5] [] [] t60747 = true := by
  decide +kernel
def t60746 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60746_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,2,0,0,5] [8] [] t60746 = true := by
  decide +kernel
def t60745 : CertTree := (.branch false t98779 [(3,t98780),(5,t98781),(7,t98782),(8,t98783)])
theorem t60745_ok : checkTreeNode 11 72 9 [3,1,7,0,6,0,2,0,0,5] [] [] t60745 = true := by
  dsimp only [t60745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98779_ok,t98780_ok,t98781_ok,t98782_ok,t98783_ok]
  decide +kernel
def t60744 : CertTree := (.branch false t98775 [(2,t98776),(4,t98777),(5,t98778)])
theorem t60744_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,8,7,5] [] [] t60744 = true := by
  dsimp only [t60744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98775_ok,t98776_ok,t98777_ok,t98778_ok]
  decide +kernel
def t60743 : CertTree := (.branch false t98771 [(2,t98772),(4,t98773),(7,t98774)])
theorem t60743_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,2,0,7,5] [] [] t60743 = true := by
  dsimp only [t60743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98771_ok,t98772_ok,t98773_ok,t98774_ok]
  decide +kernel
def t60742 : CertTree := (.branch false t98767 [(2,t98768),(5,t98769),(7,t98770)])
theorem t60742_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,2,0,7,5] [] [] t60742 = true := by
  dsimp only [t60742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98767_ok,t98768_ok,t98769_ok,t98770_ok]
  decide +kernel
def t60741 : CertTree := (.conflictDup 0 3 8 10)
theorem t60741_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,2,0,7,5] [] [] t60741 = true := by
  decide +kernel
def t60740 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60740_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,0,7,5] [8] [] t60740 = true := by
  decide +kernel
def t60739 : CertTree := (.advance 6 8 t98766)
theorem t60739_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,7,8,5] [] [] t60739 = true := by
  dsimp only [t60739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98766_ok]
  decide +kernel
def t60738 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60738_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,2,7,0,5] [] [] t60738 = true := by
  decide +kernel
def t60737 : CertTree := (.advance 6 8 t98765)
theorem t60737_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,2,7,0,5] [] [] t60737 = true := by
  dsimp only [t60737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98765_ok]
  decide +kernel
def t60736 : CertTree := (.conflictDup 1 3 6 8)
theorem t60736_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,2,7,0,5] [] [] t60736 = true := by
  decide +kernel
def t60735 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t60735_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,7,0,5] [8] [] t60735 = true := by
  decide +kernel
def t60734 : CertTree := (.advance 5 7 t98764)
theorem t60734_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,2,0,8,5] [] [] t60734 = true := by
  dsimp only [t60734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98764_ok]
  decide +kernel
def t60733 : CertTree := (.advance 5 7 t98763)
theorem t60733_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,2,8,0,5] [] [] t60733 = true := by
  dsimp only [t60733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98763_ok]
  decide +kernel
def t60732 : CertTree := (.advance 5 7 t98762)
theorem t60732_ok : checkTreeNode 11 72 9 [3,1,0,6,8,7,2,0,0,5] [] [] t60732 = true := by
  dsimp only [t60732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98762_ok]
  decide +kernel
def t60731 : CertTree := (.conflictDup 1 3 5 7)
theorem t60731_ok : checkTreeNode 11 72 9 [3,1,8,6,0,7,2,0,0,5] [] [] t60731 = true := by
  decide +kernel
def t60730 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60730_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,2,0,0,5] [8] [] t60730 = true := by
  decide +kernel
def t60729 : CertTree := (.conflictDup 3 5 8 10)
theorem t60729_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,2,0,8,5] [] [] t60729 = true := by
  decide +kernel
def t60728 : CertTree := (.branch false t98758 [(2,t98759),(5,t98760),(8,t98761)])
theorem t60728_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,2,8,0,5] [] [] t60728 = true := by
  dsimp only [t60728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98758_ok,t98759_ok,t98760_ok,t98761_ok]
  decide +kernel
def t60727 : CertTree := (.branch false t98754 [(2,t98755),(7,t98756),(8,t98757)])
theorem t60727_ok : checkTreeNode 11 72 9 [3,1,0,6,7,8,2,0,0,5] [] [] t60727 = true := by
  dsimp only [t60727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98754_ok,t98755_ok,t98756_ok,t98757_ok]
  decide +kernel
def t60726 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t60726_ok : checkTreeNode 11 72 9 [3,1,8,6,7,0,2,0,0,5] [] [] t60726 = true := by
  decide +kernel
def t60725 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60725_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,2,0,0,5] [8] [] t60725 = true := by
  decide +kernel
def t60724 : CertTree := (.dual 2 [(1,p 0x44841c7962108),(1,p 0x162108)] [])
theorem t60724_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,2,0,8,5] [] [] t60724 = true := by
  decide +kernel
def t60723 : CertTree := (.conflictDup 0 3 6 8)
theorem t60723_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,2,8,0,5] [] [] t60723 = true := by
  decide +kernel
def t60722 : CertTree := (.conflictDup 0 3 5 7)
theorem t60722_ok : checkTreeNode 11 72 9 [3,1,6,0,0,8,2,0,0,5] [] [] t60722 = true := by
  decide +kernel
def t60721 : CertTree := (.branch false t98749 [(3,t98750),(5,t98751),(7,t98752),(8,t98753)])
theorem t60721_ok : checkTreeNode 11 72 9 [3,1,6,0,8,0,2,0,0,5] [] [] t60721 = true := by
  dsimp only [t60721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98749_ok,t98750_ok,t98751_ok,t98752_ok,t98753_ok]
  decide +kernel
def t60720 : CertTree := (.dual 16 [(2,p 0x55529072278a520528c2944),(1,p 0x55121071e394a),(1,p 0x29291e294a)] [])
theorem t60720_ok : checkTreeNode 11 72 9 [3,1,6,8,0,0,2,0,0,5] [] [] t60720 = true := by
  decide +kernel
def t60719 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t60719_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,2,0,0,5] [8] [] t60719 = true := by
  decide +kernel
def t31004 : CertTree := (.branch false t60761 [(2,t60762),(3,t60763),(5,t60764),(7,t60765)])
theorem t31004_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,0,7,5] [] [] t31004 = true := by
  dsimp only [t31004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60761_ok,t60762_ok,t60763_ok,t60764_ok,t60765_ok]
  decide +kernel
def t31003 : CertTree := (.branch false t60756 [(2,t60757),(3,t60758),(5,t60759),(8,t60760)])
theorem t31003_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,7,0,5] [] [] t31003 = true := by
  dsimp only [t31003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60756_ok,t60757_ok,t60758_ok,t60759_ok,t60760_ok]
  decide +kernel
def t31002 : CertTree := (.branch false t60751 [(2,t60752),(3,t60753),(7,t60754),(8,t60755)])
theorem t31002_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,2,0,0,5] [] [] t31002 = true := by
  dsimp only [t31002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60751_ok,t60752_ok,t60753_ok,t60754_ok,t60755_ok]
  decide +kernel
def t31001 : CertTree := (.branch false t60746 [(2,t60747),(5,t60748),(7,t60749),(8,t60750)])
theorem t31001_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,2,0,0,5] [] [] t31001 = true := by
  dsimp only [t31001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60746_ok,t60747_ok,t60748_ok,t60749_ok,t60750_ok]
  decide +kernel
def t31000 : CertTree := (.advance 1 3 t60745)
theorem t31000_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,2,0,0,5] [] [] t31000 = true := by
  dsimp only [t31000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60745_ok]
  decide +kernel
def t30999 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30999_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,0,0,5] [7] [] t30999 = true := by
  decide +kernel
def t30998 : CertTree := (.branch false t60740 [(2,t60741),(4,t60742),(5,t60743),(7,t60744)])
theorem t30998_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,0,7,5] [] [] t30998 = true := by
  dsimp only [t30998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60740_ok,t60741_ok,t60742_ok,t60743_ok,t60744_ok]
  decide +kernel
def t30997 : CertTree := (.branch false t60735 [(2,t60736),(4,t60737),(5,t60738),(8,t60739)])
theorem t30997_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,7,0,5] [] [] t30997 = true := by
  dsimp only [t30997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60735_ok,t60736_ok,t60737_ok,t60738_ok,t60739_ok]
  decide +kernel
def t30996 : CertTree := (.branch false t60730 [(2,t60731),(4,t60732),(7,t60733),(8,t60734)])
theorem t30996_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,2,0,0,5] [] [] t30996 = true := by
  dsimp only [t30996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60730_ok,t60731_ok,t60732_ok,t60733_ok,t60734_ok]
  decide +kernel
def t30995 : CertTree := (.branch false t60725 [(2,t60726),(5,t60727),(7,t60728),(8,t60729)])
theorem t30995_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,2,0,0,5] [] [] t30995 = true := by
  dsimp only [t30995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60725_ok,t60726_ok,t60727_ok,t60728_ok,t60729_ok]
  decide +kernel
def t30994 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30994_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,2,0,0,5] [] [] t30994 = true := by
  decide +kernel
def t30993 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30993_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,0,0,5] [7] [] t30993 = true := by
  decide +kernel
def t30992 : CertTree := (.branch false t60719 [(3,t60720),(4,t60721),(5,t60722),(7,t60723),(8,t60724)])
theorem t30992_ok : checkTreeNode 11 72 8 [3,1,6,0,0,0,2,0,0,5] [] [] t30992 = true := by
  dsimp only [t30992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60719_ok,t60720_ok,t60721_ok,t60722_ok,t60723_ok,t60724_ok]
  decide +kernel
def t12937 : CertTree := (.branch false t30999 [(2,t31000),(3,t31001),(5,t31002),(7,t31003),(8,t31004)])
theorem t12937_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,2,0,0,5] [] [] t12937 = true := by
  dsimp only [t12937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30999_ok,t31000_ok,t31001_ok,t31002_ok,t31003_ok,t31004_ok]
  decide +kernel
def t12936 : CertTree := (.branch false t30993 [(2,t30994),(4,t30995),(5,t30996),(7,t30997),(8,t30998)])
theorem t12936_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,2,0,0,5] [] [] t12936 = true := by
  dsimp only [t12936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30993_ok,t30994_ok,t30995_ok,t30996_ok,t30997_ok,t30998_ok]
  decide +kernel
def t12935 : CertTree := (.advance 1 3 t30992)
theorem t12935_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,2,0,0,5] [] [] t12935 = true := by
  dsimp only [t12935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30992_ok]
  decide +kernel
end Pure11L72
