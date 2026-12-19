import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228257 : CertTree := (.conflictDup 0 4 6 10)
theorem t228257_ok : checkTreeNode 11 72 16 [4,15,7,1,10,6,13,9,3,2] [] [] t228257 = true := by
  decide +kernel
def t228256 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t228256_ok : checkTreeNode 11 72 16 [4,0,7,1,10,6,13,9,3,2] [15] [] t228256 = true := by
  decide +kernel
def t228255 : CertTree := (.conflictDup 0 3 7 10)
theorem t228255_ok : checkTreeNode 11 72 16 [4,7,9,1,12,6,8,15,3,2] [] [] t228255 = true := by
  decide +kernel
def t228254 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228254_ok : checkTreeNode 11 72 16 [4,7,9,1,12,6,8,0,3,2] [15] [] t228254 = true := by
  decide +kernel
def t225305 : CertTree := (.branch false t228256 [(1,t228257)])
theorem t225305_ok : checkTreeNode 11 72 15 [4,0,7,1,10,6,13,9,3,2] [] [] t225305 = true := by
  dsimp only [t225305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228256_ok,t228257_ok]
  decide +kernel
def t225304 : CertTree := (.branch false t228254 [(7,t228255)])
theorem t225304_ok : checkTreeNode 11 72 15 [4,7,9,1,12,6,8,0,3,2] [] [] t225304 = true := by
  dsimp only [t225304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228254_ok,t228255_ok]
  decide +kernel
def t219196 : CertTree := (.conflictDup 4 6 7 9)
theorem t219196_ok : checkTreeNode 11 72 14 [2,3,6,0,1,13,7,10,4,8] [] [] t219196 = true := by
  decide +kernel
def t219195 : CertTree := (.conflictDup 1 4 7 10)
theorem t219195_ok : checkTreeNode 11 72 14 [2,3,6,13,1,0,7,10,4,8] [] [] t219195 = true := by
  decide +kernel
def t219194 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219194_ok : checkTreeNode 11 72 14 [2,3,6,0,1,0,7,10,4,8] [13] [] t219194 = true := by
  decide +kernel
def t219171 : CertTree := (.conflictDup 3 6 6 10)
theorem t219171_ok : checkTreeNode 11 72 14 [4,8,0,1,13,7,10,6,3,2] [] [] t219171 = true := by
  decide +kernel
def t219170 : CertTree := (.conflictDup 1 3 6 10)
theorem t219170_ok : checkTreeNode 11 72 14 [4,8,13,1,0,7,10,6,3,2] [] [] t219170 = true := by
  decide +kernel
def t219169 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t219169_ok : checkTreeNode 11 72 14 [4,8,0,1,0,7,10,6,3,2] [13] [] t219169 = true := by
  decide +kernel
def t219168 : CertTree := (.conflictDup 0 3 6 9)
theorem t219168_ok : checkTreeNode 11 72 14 [4,11,8,1,0,6,13,7,3,2] [] [] t219168 = true := by
  decide +kernel
def t219167 : CertTree := (.conflictDup 1 3 4 6)
theorem t219167_ok : checkTreeNode 11 72 14 [4,11,8,1,13,6,0,7,3,2] [] [] t219167 = true := by
  decide +kernel
def t219166 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t219166_ok : checkTreeNode 11 72 14 [4,11,8,1,0,6,0,7,3,2] [13] [] t219166 = true := by
  decide +kernel
def t219165 : CertTree := (.advance 7 10 t225305)
theorem t219165_ok : checkTreeNode 11 72 14 [4,0,7,1,10,6,13,9,3,2] [] [] t219165 = true := by
  dsimp only [t219165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225305_ok]
  decide +kernel
def t219164 : CertTree := (.conflictDup 0 2 3 6)
theorem t219164_ok : checkTreeNode 11 72 14 [4,13,7,1,10,6,0,9,3,2] [] [] t219164 = true := by
  decide +kernel
def t219163 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t219163_ok : checkTreeNode 11 72 14 [4,0,7,1,10,6,0,9,3,2] [13] [] t219163 = true := by
  decide +kernel
def t219162 : CertTree := (.advance 5 7 t225304)
theorem t219162_ok : checkTreeNode 11 72 14 [4,7,9,1,12,6,8,0,3,2] [] [] t219162 = true := by
  dsimp only [t219162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225304_ok]
  decide +kernel
def t205739 : CertTree := (.branch false t219194 [(3,t219195),(5,t219196)])
theorem t205739_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,7,10,4,8] [] [] t205739 = true := by
  dsimp only [t205739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219194_ok,t219195_ok,t219196_ok]
  decide +kernel
def t205669 : CertTree := (.branch false t219169 [(2,t219170),(4,t219171)])
theorem t205669_ok : checkTreeNode 11 72 13 [4,8,0,1,0,7,10,6,3,2] [] [] t205669 = true := by
  dsimp only [t205669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219169_ok,t219170_ok,t219171_ok]
  decide +kernel
def t205668 : CertTree := (.conflictDup 3 6 7 10)
theorem t205668_ok : checkTreeNode 11 72 13 [4,0,10,1,7,9,6,12,3,2] [] [] t205668 = true := by
  decide +kernel
def t205667 : CertTree := (.conflictDup 1 3 4 7)
theorem t205667_ok : checkTreeNode 11 72 13 [4,12,10,1,7,9,6,0,3,2] [] [] t205667 = true := by
  decide +kernel
def t205666 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205666_ok : checkTreeNode 11 72 13 [4,0,10,1,7,9,6,0,3,2] [12] [] t205666 = true := by
  decide +kernel
def t205665 : CertTree := (.conflictDup 2 5 7 10)
theorem t205665_ok : checkTreeNode 11 72 13 [4,11,9,1,7,0,6,12,3,2] [] [] t205665 = true := by
  decide +kernel
def t205664 : CertTree := (.conflictDup 0 4 4 7)
theorem t205664_ok : checkTreeNode 11 72 13 [4,11,9,1,7,12,6,0,3,2] [] [] t205664 = true := by
  decide +kernel
def t205663 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205663_ok : checkTreeNode 11 72 13 [4,11,9,1,7,0,6,0,3,2] [12] [] t205663 = true := by
  decide +kernel
def t205662 : CertTree := (.conflictDup 0 3 6 10)
theorem t205662_ok : checkTreeNode 11 72 13 [4,9,10,1,7,0,6,12,3,2] [] [] t205662 = true := by
  decide +kernel
def t205661 : CertTree := (.conflictDup 2 5 5 7)
theorem t205661_ok : checkTreeNode 11 72 13 [4,9,10,1,7,12,6,0,3,2] [] [] t205661 = true := by
  decide +kernel
def t205660 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205660_ok : checkTreeNode 11 72 13 [4,9,10,1,7,0,6,0,3,2] [12] [] t205660 = true := by
  decide +kernel
def t205659 : CertTree := (.conflictDup 5 7 7 9)
theorem t205659_ok : checkTreeNode 11 72 13 [4,0,7,1,10,9,6,12,3,2] [] [] t205659 = true := by
  decide +kernel
def t205658 : CertTree := (.conflictDup 1 3 4 6)
theorem t205658_ok : checkTreeNode 11 72 13 [4,12,7,1,10,9,6,0,3,2] [] [] t205658 = true := by
  decide +kernel
def t205657 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205657_ok : checkTreeNode 11 72 13 [4,0,7,1,10,9,6,0,3,2] [12] [] t205657 = true := by
  decide +kernel
def t205656 : CertTree := (.conflictDup 2 5 7 10)
theorem t205656_ok : checkTreeNode 11 72 13 [4,11,7,1,9,0,6,12,3,2] [] [] t205656 = true := by
  decide +kernel
def t205655 : CertTree := (.conflictDup 1 3 5 7)
theorem t205655_ok : checkTreeNode 11 72 13 [4,11,7,1,9,12,6,0,3,2] [] [] t205655 = true := by
  decide +kernel
def t205654 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205654_ok : checkTreeNode 11 72 13 [4,11,7,1,9,0,6,0,3,2] [12] [] t205654 = true := by
  decide +kernel
def t205653 : CertTree := (.conflictDup 1 4 7 10)
theorem t205653_ok : checkTreeNode 11 72 13 [4,9,7,1,10,0,6,12,3,2] [] [] t205653 = true := by
  decide +kernel
def t205652 : CertTree := (.conflictDup 2 5 5 7)
theorem t205652_ok : checkTreeNode 11 72 13 [4,9,7,1,10,12,6,0,3,2] [] [] t205652 = true := by
  decide +kernel
def t205651 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205651_ok : checkTreeNode 11 72 13 [4,9,7,1,10,0,6,0,3,2] [12] [] t205651 = true := by
  decide +kernel
def t205650 : CertTree := (.conflictDup 4 6 7 10)
theorem t205650_ok : checkTreeNode 11 72 13 [4,7,0,1,9,8,6,12,3,2] [] [] t205650 = true := by
  decide +kernel
def t205649 : CertTree := (.conflictDup 0 3 4 7)
theorem t205649_ok : checkTreeNode 11 72 13 [4,7,12,1,9,8,6,0,3,2] [] [] t205649 = true := by
  decide +kernel
def t205648 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205648_ok : checkTreeNode 11 72 13 [4,7,0,1,9,8,6,0,3,2] [12] [] t205648 = true := by
  decide +kernel
def t205647 : CertTree := (.conflictDup 1 4 7 10)
theorem t205647_ok : checkTreeNode 11 72 13 [4,7,9,1,0,8,6,12,3,2] [] [] t205647 = true := by
  decide +kernel
def t205646 : CertTree := (.conflictDup 0 3 4 6)
theorem t205646_ok : checkTreeNode 11 72 13 [4,7,9,1,12,8,6,0,3,2] [] [] t205646 = true := by
  decide +kernel
def t205645 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205645_ok : checkTreeNode 11 72 13 [4,7,9,1,0,8,6,0,3,2] [12] [] t205645 = true := by
  decide +kernel
def t205644 : CertTree := (.conflictDup 3 6 6 10)
theorem t205644_ok : checkTreeNode 11 72 13 [4,7,0,1,8,12,6,10,3,2] [] [] t205644 = true := by
  decide +kernel
def t205643 : CertTree := (.conflictDup 2 4 7 9)
theorem t205643_ok : checkTreeNode 11 72 13 [4,7,12,1,8,0,6,10,3,2] [] [] t205643 = true := by
  decide +kernel
def t205642 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205642_ok : checkTreeNode 11 72 13 [4,7,0,1,8,0,6,10,3,2] [12] [] t205642 = true := by
  decide +kernel
def t205641 : CertTree := (.conflictDup 4 6 6 8)
theorem t205641_ok : checkTreeNode 11 72 13 [4,7,0,1,8,10,6,12,3,2] [] [] t205641 = true := by
  decide +kernel
def t205640 : CertTree := (.conflictDup 0 4 4 7)
theorem t205640_ok : checkTreeNode 11 72 13 [4,7,12,1,8,10,6,0,3,2] [] [] t205640 = true := by
  decide +kernel
def t205639 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205639_ok : checkTreeNode 11 72 13 [4,7,0,1,8,10,6,0,3,2] [12] [] t205639 = true := by
  decide +kernel
def t205638 : CertTree := (.branch false t219166 [(4,t219167),(6,t219168)])
theorem t205638_ok : checkTreeNode 11 72 13 [4,11,8,1,0,6,0,7,3,2] [] [] t205638 = true := by
  dsimp only [t205638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219166_ok,t219167_ok,t219168_ok]
  decide +kernel
def t205637 : CertTree := (.conflictDup 5 7 7 9)
theorem t205637_ok : checkTreeNode 11 72 13 [4,0,10,1,7,6,9,12,3,2] [] [] t205637 = true := by
  decide +kernel
def t205636 : CertTree := (.conflictDup 1 3 4 7)
theorem t205636_ok : checkTreeNode 11 72 13 [4,12,10,1,7,6,9,0,3,2] [] [] t205636 = true := by
  decide +kernel
def t205635 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205635_ok : checkTreeNode 11 72 13 [4,0,10,1,7,6,9,0,3,2] [12] [] t205635 = true := by
  decide +kernel
def t205634 : CertTree := (.branch false t219163 [(1,t219164),(6,t219165)])
theorem t205634_ok : checkTreeNode 11 72 13 [4,0,7,1,10,6,0,9,3,2] [] [] t205634 = true := by
  dsimp only [t205634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219163_ok,t219164_ok,t219165_ok]
  decide +kernel
def t205633 : CertTree := (.conflictDup 3 6 7 10)
theorem t205633_ok : checkTreeNode 11 72 13 [4,0,7,1,10,6,9,12,3,2] [] [] t205633 = true := by
  decide +kernel
def t205632 : CertTree := (.conflictDup 0 2 4 6)
theorem t205632_ok : checkTreeNode 11 72 13 [4,12,7,1,10,6,9,0,3,2] [] [] t205632 = true := by
  decide +kernel
def t205631 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205631_ok : checkTreeNode 11 72 13 [4,0,7,1,10,6,9,0,3,2] [12] [] t205631 = true := by
  decide +kernel
def t205630 : CertTree := (.conflictDup 4 6 7 9)
theorem t205630_ok : checkTreeNode 11 72 13 [4,7,0,1,9,6,8,12,3,2] [] [] t205630 = true := by
  decide +kernel
def t205629 : CertTree := (.conflictDup 0 3 4 7)
theorem t205629_ok : checkTreeNode 11 72 13 [4,7,12,1,9,6,8,0,3,2] [] [] t205629 = true := by
  decide +kernel
def t205628 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205628_ok : checkTreeNode 11 72 13 [4,7,0,1,9,6,8,0,3,2] [12] [] t205628 = true := by
  decide +kernel
def t205627 : CertTree := (.conflictDup 1 4 7 10)
theorem t205627_ok : checkTreeNode 11 72 13 [4,7,9,1,0,6,8,12,3,2] [] [] t205627 = true := by
  decide +kernel
def t205626 : CertTree := (.advance 3 5 t219162)
theorem t205626_ok : checkTreeNode 11 72 13 [4,7,9,1,12,6,8,0,3,2] [] [] t205626 = true := by
  dsimp only [t205626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219162_ok]
  decide +kernel
def t205625 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205625_ok : checkTreeNode 11 72 13 [4,7,9,1,0,6,8,0,3,2] [12] [] t205625 = true := by
  decide +kernel
def t205624 : CertTree := (.conflictDup 3 6 7 9)
theorem t205624_ok : checkTreeNode 11 72 13 [4,7,0,1,8,6,10,12,3,2] [] [] t205624 = true := by
  decide +kernel
def t205623 : CertTree := (.conflictDup 0 4 4 7)
theorem t205623_ok : checkTreeNode 11 72 13 [4,7,12,1,8,6,10,0,3,2] [] [] t205623 = true := by
  decide +kernel
def t205622 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205622_ok : checkTreeNode 11 72 13 [4,7,0,1,8,6,10,0,3,2] [12] [] t205622 = true := by
  decide +kernel
def t180863 : CertTree := (.advance 8 10 t205739)
theorem t180863_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,7,10,4,8] [] [] t180863 = true := by
  dsimp only [t180863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205739_ok]
  decide +kernel
def t180751 : CertTree := (.advance 0 2 t205669)
theorem t180751_ok : checkTreeNode 11 72 12 [4,8,0,1,0,7,10,6,3,2] [] [] t180751 = true := by
  dsimp only [t180751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205669_ok]
  decide +kernel
def t180750 : CertTree := (.conflictDup 3 6 7 10)
theorem t180750_ok : checkTreeNode 11 72 12 [4,10,0,1,8,7,6,11,3,2] [] [] t180750 = true := by
  decide +kernel
def t180749 : CertTree := (.conflictDup 1 3 4 7)
theorem t180749_ok : checkTreeNode 11 72 12 [4,10,11,1,8,7,6,0,3,2] [] [] t180749 = true := by
  decide +kernel
def t180748 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180748_ok : checkTreeNode 11 72 12 [4,10,0,1,8,7,6,0,3,2] [11] [] t180748 = true := by
  decide +kernel
def t180747 : CertTree := (.conflictDup 0 2 7 9)
theorem t180747_ok : checkTreeNode 11 72 12 [4,10,8,1,0,7,6,11,3,2] [] [] t180747 = true := by
  decide +kernel
def t180746 : CertTree := (.conflictDup 1 3 4 6)
theorem t180746_ok : checkTreeNode 11 72 12 [4,10,8,1,11,7,6,0,3,2] [] [] t180746 = true := by
  decide +kernel
def t180745 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180745_ok : checkTreeNode 11 72 12 [4,10,8,1,0,7,6,0,3,2] [11] [] t180745 = true := by
  decide +kernel
def t180744 : CertTree := (.conflictDup 4 6 7 10)
theorem t180744_ok : checkTreeNode 11 72 12 [4,8,0,1,9,7,6,11,3,2] [] [] t180744 = true := by
  decide +kernel
def t180743 : CertTree := (.conflictDup 0 3 3 7)
theorem t180743_ok : checkTreeNode 11 72 12 [4,8,11,1,9,7,6,0,3,2] [] [] t180743 = true := by
  decide +kernel
def t180742 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180742_ok : checkTreeNode 11 72 12 [4,8,0,1,9,7,6,0,3,2] [11] [] t180742 = true := by
  decide +kernel
def t180741 : CertTree := (.conflictDup 0 4 6 10)
theorem t180741_ok : checkTreeNode 11 72 12 [4,8,9,1,0,7,6,11,3,2] [] [] t180741 = true := by
  decide +kernel
def t180740 : CertTree := (.conflictDup 1 4 4 6)
theorem t180740_ok : checkTreeNode 11 72 12 [4,8,9,1,11,7,6,0,3,2] [] [] t180740 = true := by
  decide +kernel
def t180739 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180739_ok : checkTreeNode 11 72 12 [4,8,9,1,0,7,6,0,3,2] [11] [] t180739 = true := by
  decide +kernel
def t180738 : CertTree := (.branch false t205666 [(1,t205667),(7,t205668)])
theorem t180738_ok : checkTreeNode 11 72 12 [4,0,10,1,7,9,6,0,3,2] [] [] t180738 = true := by
  dsimp only [t180738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205666_ok,t205667_ok,t205668_ok]
  decide +kernel
def t180737 : CertTree := (.conflictDup 4 6 7 10)
theorem t180737_ok : checkTreeNode 11 72 12 [4,10,0,1,7,9,6,11,3,2] [] [] t180737 = true := by
  decide +kernel
def t180736 : CertTree := (.conflictDup 1 4 4 7)
theorem t180736_ok : checkTreeNode 11 72 12 [4,10,11,1,7,9,6,0,3,2] [] [] t180736 = true := by
  decide +kernel
def t180735 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180735_ok : checkTreeNode 11 72 12 [4,10,0,1,7,9,6,0,3,2] [11] [] t180735 = true := by
  decide +kernel
def t180734 : CertTree := (.conflictDup 2 5 6 8)
theorem t180734_ok : checkTreeNode 11 72 12 [4,0,9,1,7,0,6,11,3,2] [] [] t180734 = true := by
  decide +kernel
def t180733 : CertTree := (.conflictDup 2 5 5 7)
theorem t180733_ok : checkTreeNode 11 72 12 [4,0,9,1,7,11,6,0,3,2] [] [] t180733 = true := by
  decide +kernel
def t180732 : CertTree := (.branch false t205663 [(5,t205664),(7,t205665)])
theorem t180732_ok : checkTreeNode 11 72 12 [4,11,9,1,7,0,6,0,3,2] [] [] t180732 = true := by
  dsimp only [t180732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205663_ok,t205664_ok,t205665_ok]
  decide +kernel
def t180731 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180731_ok : checkTreeNode 11 72 12 [4,0,9,1,7,0,6,0,3,2] [11] [] t180731 = true := by
  decide +kernel
def t180730 : CertTree := (.conflictDup 5 7 7 10)
theorem t180730_ok : checkTreeNode 11 72 12 [4,9,0,1,7,10,6,11,3,2] [] [] t180730 = true := by
  decide +kernel
def t180729 : CertTree := (.conflictDup 0 3 3 7)
theorem t180729_ok : checkTreeNode 11 72 12 [4,9,11,1,7,10,6,0,3,2] [] [] t180729 = true := by
  decide +kernel
def t180728 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180728_ok : checkTreeNode 11 72 12 [4,9,0,1,7,10,6,0,3,2] [11] [] t180728 = true := by
  decide +kernel
def t180727 : CertTree := (.branch false t205660 [(5,t205661),(7,t205662)])
theorem t180727_ok : checkTreeNode 11 72 12 [4,9,10,1,7,0,6,0,3,2] [] [] t180727 = true := by
  dsimp only [t180727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205660_ok,t205661_ok,t205662_ok]
  decide +kernel
def t180726 : CertTree := (.branch false t205657 [(1,t205658),(7,t205659)])
theorem t180726_ok : checkTreeNode 11 72 12 [4,0,7,1,10,9,6,0,3,2] [] [] t180726 = true := by
  dsimp only [t180726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205657_ok,t205658_ok,t205659_ok]
  decide +kernel
def t180725 : CertTree := (.conflictDup 0 2 7 9)
theorem t180725_ok : checkTreeNode 11 72 12 [4,10,7,1,0,9,6,11,3,2] [] [] t180725 = true := by
  decide +kernel
def t180724 : CertTree := (.conflictDup 0 3 3 6)
theorem t180724_ok : checkTreeNode 11 72 12 [4,10,7,1,11,9,6,0,3,2] [] [] t180724 = true := by
  decide +kernel
def t180723 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180723_ok : checkTreeNode 11 72 12 [4,10,7,1,0,9,6,0,3,2] [11] [] t180723 = true := by
  decide +kernel
def t180722 : CertTree := (.conflictDup 2 5 6 8)
theorem t180722_ok : checkTreeNode 11 72 12 [4,0,7,1,9,0,6,11,3,2] [] [] t180722 = true := by
  decide +kernel
def t180721 : CertTree := (.conflictDup 2 5 5 7)
theorem t180721_ok : checkTreeNode 11 72 12 [4,0,7,1,9,11,6,0,3,2] [] [] t180721 = true := by
  decide +kernel
def t180720 : CertTree := (.branch false t205654 [(5,t205655),(7,t205656)])
theorem t180720_ok : checkTreeNode 11 72 12 [4,11,7,1,9,0,6,0,3,2] [] [] t180720 = true := by
  dsimp only [t180720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205654_ok,t205655_ok,t205656_ok]
  decide +kernel
def t180719 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t180719_ok : checkTreeNode 11 72 12 [4,0,7,1,9,0,6,0,3,2] [11] [] t180719 = true := by
  decide +kernel
def t180718 : CertTree := (.branch false t205651 [(5,t205652),(7,t205653)])
theorem t180718_ok : checkTreeNode 11 72 12 [4,9,7,1,10,0,6,0,3,2] [] [] t180718 = true := by
  dsimp only [t180718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205651_ok,t205652_ok,t205653_ok]
  decide +kernel
def t180717 : CertTree := (.branch false t205648 [(2,t205649),(7,t205650)])
theorem t180717_ok : checkTreeNode 11 72 12 [4,7,0,1,9,8,6,0,3,2] [] [] t180717 = true := by
  dsimp only [t180717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205648_ok,t205649_ok,t205650_ok]
  decide +kernel
def t180716 : CertTree := (.branch false t205645 [(4,t205646),(7,t205647)])
theorem t180716_ok : checkTreeNode 11 72 12 [4,7,9,1,0,8,6,0,3,2] [] [] t180716 = true := by
  dsimp only [t180716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205645_ok,t205646_ok,t205647_ok]
  decide +kernel
def t180715 : CertTree := (.branch false t205642 [(2,t205643),(5,t205644)])
theorem t180715_ok : checkTreeNode 11 72 12 [4,7,0,1,8,0,6,10,3,2] [] [] t180715 = true := by
  dsimp only [t180715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205642_ok,t205643_ok,t205644_ok]
  decide +kernel
def t180714 : CertTree := (.branch false t205639 [(2,t205640),(7,t205641)])
theorem t180714_ok : checkTreeNode 11 72 12 [4,7,0,1,8,10,6,0,3,2] [] [] t180714 = true := by
  dsimp only [t180714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205639_ok,t205640_ok,t205641_ok]
  decide +kernel
def t180713 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t180713_ok : checkTreeNode 11 72 12 [4,0,8,1,0,6,11,7,3,2] [] [] t180713 = true := by
  decide +kernel
def t180712 : CertTree := (.conflictDup 3 5 7 10)
theorem t180712_ok : checkTreeNode 11 72 12 [4,0,8,1,11,6,0,7,3,2] [] [] t180712 = true := by
  decide +kernel
def t180711 : CertTree := (.advance 7 10 t205638)
theorem t180711_ok : checkTreeNode 11 72 12 [4,11,8,1,0,6,0,7,3,2] [] [] t180711 = true := by
  dsimp only [t180711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205638_ok]
  decide +kernel
def t180710 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t180710_ok : checkTreeNode 11 72 12 [4,0,8,1,0,6,0,7,3,2] [11] [] t180710 = true := by
  decide +kernel
def t180709 : CertTree := (.conflictDup 0 2 7 9)
theorem t180709_ok : checkTreeNode 11 72 12 [4,10,8,1,0,6,7,11,3,2] [] [] t180709 = true := by
  decide +kernel
def t180708 : CertTree := (.conflictDup 1 3 3 6)
theorem t180708_ok : checkTreeNode 11 72 12 [4,10,8,1,11,6,7,0,3,2] [] [] t180708 = true := by
  decide +kernel
def t180707 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180707_ok : checkTreeNode 11 72 12 [4,10,8,1,0,6,7,0,3,2] [11] [] t180707 = true := by
  decide +kernel
def t180706 : CertTree := (.conflictDup 3 6 7 10)
theorem t180706_ok : checkTreeNode 11 72 12 [4,8,0,1,9,6,7,11,3,2] [] [] t180706 = true := by
  decide +kernel
def t180705 : CertTree := (.conflictDup 0 3 3 7)
theorem t180705_ok : checkTreeNode 11 72 12 [4,8,11,1,9,6,7,0,3,2] [] [] t180705 = true := by
  decide +kernel
def t180704 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180704_ok : checkTreeNode 11 72 12 [4,8,0,1,9,6,7,0,3,2] [11] [] t180704 = true := by
  decide +kernel
def t180703 : CertTree := (.conflictDup 0 3 6 9)
theorem t180703_ok : checkTreeNode 11 72 12 [4,8,9,1,0,6,7,11,3,2] [] [] t180703 = true := by
  decide +kernel
def t180702 : CertTree := (.conflictDup 1 3 4 6)
theorem t180702_ok : checkTreeNode 11 72 12 [4,8,9,1,11,6,7,0,3,2] [] [] t180702 = true := by
  decide +kernel
def t180701 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180701_ok : checkTreeNode 11 72 12 [4,8,9,1,0,6,7,0,3,2] [11] [] t180701 = true := by
  decide +kernel
def t180700 : CertTree := (.branch false t205635 [(1,t205636),(7,t205637)])
theorem t180700_ok : checkTreeNode 11 72 12 [4,0,10,1,7,6,9,0,3,2] [] [] t180700 = true := by
  dsimp only [t180700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205635_ok,t205636_ok,t205637_ok]
  decide +kernel
def t180699 : CertTree := (.conflictDup 3 6 7 9)
theorem t180699_ok : checkTreeNode 11 72 12 [4,0,9,1,7,6,0,11,3,2] [] [] t180699 = true := by
  decide +kernel
def t180698 : CertTree := (.conflictDup 2 5 5 7)
theorem t180698_ok : checkTreeNode 11 72 12 [4,0,9,1,7,6,11,0,3,2] [] [] t180698 = true := by
  decide +kernel
def t180697 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t180697_ok : checkTreeNode 11 72 12 [4,11,9,1,7,6,0,0,3,2] [] [] t180697 = true := by
  decide +kernel
def t180696 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t180696_ok : checkTreeNode 11 72 12 [4,0,9,1,7,6,0,0,3,2] [11] [] t180696 = true := by
  decide +kernel
def t180695 : CertTree := (.conflictDup 3 5 7 9)
theorem t180695_ok : checkTreeNode 11 72 12 [4,0,7,1,11,6,10,9,3,2] [] [] t180695 = true := by
  decide +kernel
def t180694 : CertTree := (.conflictDup 0 3 6 9)
theorem t180694_ok : checkTreeNode 11 72 12 [4,11,7,1,0,6,10,9,3,2] [] [] t180694 = true := by
  decide +kernel
def t180693 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180693_ok : checkTreeNode 11 72 12 [4,0,7,1,0,6,10,9,3,2] [11] [] t180693 = true := by
  decide +kernel
def t180692 : CertTree := (.advance 7 9 t205634)
theorem t180692_ok : checkTreeNode 11 72 12 [4,0,7,1,10,6,0,9,3,2] [] [] t180692 = true := by
  dsimp only [t180692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205634_ok]
  decide +kernel
def t180691 : CertTree := (.branch false t205631 [(1,t205632),(7,t205633)])
theorem t180691_ok : checkTreeNode 11 72 12 [4,0,7,1,10,6,9,0,3,2] [] [] t180691 = true := by
  dsimp only [t180691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205631_ok,t205632_ok,t205633_ok]
  decide +kernel
def t180690 : CertTree := (.conflictDup 0 2 7 9)
theorem t180690_ok : checkTreeNode 11 72 12 [4,10,7,1,0,6,9,11,3,2] [] [] t180690 = true := by
  decide +kernel
def t180689 : CertTree := (.conflictDup 1 3 4 6)
theorem t180689_ok : checkTreeNode 11 72 12 [4,10,7,1,11,6,9,0,3,2] [] [] t180689 = true := by
  decide +kernel
def t180688 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180688_ok : checkTreeNode 11 72 12 [4,10,7,1,0,6,9,0,3,2] [11] [] t180688 = true := by
  decide +kernel
def t180687 : CertTree := (.conflictDup 3 6 7 10)
theorem t180687_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,0,11,3,2] [] [] t180687 = true := by
  decide +kernel
def t180686 : CertTree := (.conflictDup 2 5 5 7)
theorem t180686_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,11,0,3,2] [] [] t180686 = true := by
  decide +kernel
def t180685 : CertTree := (.conflictDup 0 2 4 6)
theorem t180685_ok : checkTreeNode 11 72 12 [4,11,7,1,9,6,0,0,3,2] [] [] t180685 = true := by
  decide +kernel
def t180684 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t180684_ok : checkTreeNode 11 72 12 [4,0,7,1,9,6,0,0,3,2] [11] [] t180684 = true := by
  decide +kernel
def t180683 : CertTree := (.branch false t205628 [(2,t205629),(7,t205630)])
theorem t180683_ok : checkTreeNode 11 72 12 [4,7,0,1,9,6,8,0,3,2] [] [] t180683 = true := by
  dsimp only [t180683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205628_ok,t205629_ok,t205630_ok]
  decide +kernel
def t180682 : CertTree := (.branch false t205625 [(4,t205626),(7,t205627)])
theorem t180682_ok : checkTreeNode 11 72 12 [4,7,9,1,0,6,8,0,3,2] [] [] t180682 = true := by
  dsimp only [t180682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205625_ok,t205626_ok,t205627_ok]
  decide +kernel
def t180681 : CertTree := (.branch false t205622 [(2,t205623),(7,t205624)])
theorem t180681_ok : checkTreeNode 11 72 12 [4,7,0,1,8,6,10,0,3,2] [] [] t180681 = true := by
  dsimp only [t180681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205622_ok,t205623_ok,t205624_ok]
  decide +kernel
def t147231 : CertTree := (.advance 0 3 t180863)
theorem t147231_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,10,4,8] [] [] t147231 = true := by
  dsimp only [t147231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180863_ok]
  decide +kernel
def t147230 : CertTree := (.conflictDup 0 3 4 6)
theorem t147230_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,7,0,4,8] [] [] t147230 = true := by
  decide +kernel
def t147229 : CertTree := (.conflictDup 0 3 3 5)
theorem t147229_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,7,0,4,8] [] [] t147229 = true := by
  decide +kernel
def t147228 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147228_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,0,4,8] [10] [] t147228 = true := by
  decide +kernel
def t147111 : CertTree := (.advance 7 10 t180751)
theorem t147111_ok : checkTreeNode 11 72 11 [4,8,0,1,0,7,10,6,3,2] [] [] t147111 = true := by
  dsimp only [t147111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180751_ok]
  decide +kernel
def t147110 : CertTree := (.conflictDup 3 5 7 10)
theorem t147110_ok : checkTreeNode 11 72 11 [4,8,0,1,10,7,0,6,3,2] [] [] t147110 = true := by
  decide +kernel
def t147109 : CertTree := (.conflictDup 2 4 7 10)
theorem t147109_ok : checkTreeNode 11 72 11 [4,8,10,1,0,7,0,6,3,2] [] [] t147109 = true := by
  decide +kernel
def t147108 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t147108_ok : checkTreeNode 11 72 11 [4,8,0,1,0,7,0,6,3,2] [10] [] t147108 = true := by
  decide +kernel
def t147107 : CertTree := (.conflictDup 4 6 7 10)
theorem t147107_ok : checkTreeNode 11 72 11 [4,0,0,1,8,7,6,10,3,2] [] [] t147107 = true := by
  decide +kernel
def t147106 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t147106_ok : checkTreeNode 11 72 11 [4,0,10,1,8,7,6,0,3,2] [] [] t147106 = true := by
  decide +kernel
def t147105 : CertTree := (.branch false t180748 [(2,t180749),(7,t180750)])
theorem t147105_ok : checkTreeNode 11 72 11 [4,10,0,1,8,7,6,0,3,2] [] [] t147105 = true := by
  dsimp only [t147105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180748_ok,t180749_ok,t180750_ok]
  decide +kernel
def t147104 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147104_ok : checkTreeNode 11 72 11 [4,0,0,1,8,7,6,0,3,2] [10] [] t147104 = true := by
  decide +kernel
def t147103 : CertTree := (.conflictDup 5 7 7 9)
theorem t147103_ok : checkTreeNode 11 72 11 [4,0,8,1,0,7,6,10,3,2] [] [] t147103 = true := by
  decide +kernel
def t147102 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t147102_ok : checkTreeNode 11 72 11 [4,0,8,1,10,7,6,0,3,2] [] [] t147102 = true := by
  decide +kernel
def t147101 : CertTree := (.branch false t180745 [(4,t180746),(7,t180747)])
theorem t147101_ok : checkTreeNode 11 72 11 [4,10,8,1,0,7,6,0,3,2] [] [] t147101 = true := by
  dsimp only [t147101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180745_ok,t180746_ok,t180747_ok]
  decide +kernel
def t147100 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147100_ok : checkTreeNode 11 72 11 [4,0,8,1,0,7,6,0,3,2] [10] [] t147100 = true := by
  decide +kernel
def t147099 : CertTree := (.branch false t180742 [(2,t180743),(7,t180744)])
theorem t147099_ok : checkTreeNode 11 72 11 [4,8,0,1,9,7,6,0,3,2] [] [] t147099 = true := by
  dsimp only [t147099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180742_ok,t180743_ok,t180744_ok]
  decide +kernel
def t147098 : CertTree := (.branch false t180739 [(4,t180740),(7,t180741)])
theorem t147098_ok : checkTreeNode 11 72 11 [4,8,9,1,0,7,6,0,3,2] [] [] t147098 = true := by
  dsimp only [t147098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180739_ok,t180740_ok,t180741_ok]
  decide +kernel
def t147097 : CertTree := (.conflictDup 3 6 6 9)
theorem t147097_ok : checkTreeNode 11 72 11 [4,0,0,1,7,10,6,9,3,2] [] [] t147097 = true := by
  decide +kernel
def t147096 : CertTree := (.conflictDup 2 5 6 9)
theorem t147096_ok : checkTreeNode 11 72 11 [4,0,10,1,7,0,6,9,3,2] [] [] t147096 = true := by
  decide +kernel
def t147095 : CertTree := (.conflictDup 0 2 7 10)
theorem t147095_ok : checkTreeNode 11 72 11 [4,10,0,1,7,0,6,9,3,2] [] [] t147095 = true := by
  decide +kernel
def t147094 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147094_ok : checkTreeNode 11 72 11 [4,0,0,1,7,0,6,9,3,2] [10] [] t147094 = true := by
  decide +kernel
def t147093 : CertTree := (.conflictDup 5 7 7 10)
theorem t147093_ok : checkTreeNode 11 72 11 [4,0,0,1,7,9,6,10,3,2] [] [] t147093 = true := by
  decide +kernel
def t147092 : CertTree := (.advance 2 4 t180738)
theorem t147092_ok : checkTreeNode 11 72 11 [4,0,10,1,7,9,6,0,3,2] [] [] t147092 = true := by
  dsimp only [t147092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180738_ok]
  decide +kernel
def t147091 : CertTree := (.branch false t180735 [(2,t180736),(7,t180737)])
theorem t147091_ok : checkTreeNode 11 72 11 [4,10,0,1,7,9,6,0,3,2] [] [] t147091 = true := by
  dsimp only [t147091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180735_ok,t180736_ok,t180737_ok]
  decide +kernel
def t147090 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147090_ok : checkTreeNode 11 72 11 [4,0,0,1,7,9,6,0,3,2] [10] [] t147090 = true := by
  decide +kernel
def t147089 : CertTree := (.branch false t180731 [(1,t180732),(5,t180733),(7,t180734)])
theorem t147089_ok : checkTreeNode 11 72 11 [4,0,9,1,7,0,6,0,3,2] [] [] t147089 = true := by
  dsimp only [t147089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180731_ok,t180732_ok,t180733_ok,t180734_ok]
  decide +kernel
def t147088 : CertTree := (.conflictDup 0 2 7 9)
theorem t147088_ok : checkTreeNode 11 72 11 [4,9,0,1,7,0,6,10,3,2] [] [] t147088 = true := by
  decide +kernel
def t147087 : CertTree := (.branch false t180728 [(2,t180729),(7,t180730)])
theorem t147087_ok : checkTreeNode 11 72 11 [4,9,0,1,7,10,6,0,3,2] [] [] t147087 = true := by
  dsimp only [t147087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180728_ok,t180729_ok,t180730_ok]
  decide +kernel
def t147086 : CertTree := (.advance 2 4 t180727)
theorem t147086_ok : checkTreeNode 11 72 11 [4,9,10,1,7,0,6,0,3,2] [] [] t147086 = true := by
  dsimp only [t147086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180727_ok]
  decide +kernel
def t147085 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147085_ok : checkTreeNode 11 72 11 [4,9,0,1,7,0,6,0,3,2] [10] [] t147085 = true := by
  decide +kernel
def t147084 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t147084_ok : checkTreeNode 11 72 11 [4,0,7,1,0,10,6,9,3,2] [] [] t147084 = true := by
  decide +kernel
def t147083 : CertTree := (.conflictDup 2 5 6 9)
theorem t147083_ok : checkTreeNode 11 72 11 [4,0,7,1,10,0,6,9,3,2] [] [] t147083 = true := by
  decide +kernel
def t147082 : CertTree := (.conflictDup 0 2 7 10)
theorem t147082_ok : checkTreeNode 11 72 11 [4,10,7,1,0,0,6,9,3,2] [] [] t147082 = true := by
  decide +kernel
def t147081 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t147081_ok : checkTreeNode 11 72 11 [4,0,7,1,0,0,6,9,3,2] [10] [] t147081 = true := by
  decide +kernel
def t147080 : CertTree := (.conflictDup 5 7 7 10)
theorem t147080_ok : checkTreeNode 11 72 11 [4,0,7,1,0,9,6,10,3,2] [] [] t147080 = true := by
  decide +kernel
def t147079 : CertTree := (.advance 3 5 t180726)
theorem t147079_ok : checkTreeNode 11 72 11 [4,0,7,1,10,9,6,0,3,2] [] [] t147079 = true := by
  dsimp only [t147079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180726_ok]
  decide +kernel
def t147078 : CertTree := (.branch false t180723 [(4,t180724),(7,t180725)])
theorem t147078_ok : checkTreeNode 11 72 11 [4,10,7,1,0,9,6,0,3,2] [] [] t147078 = true := by
  dsimp only [t147078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180723_ok,t180724_ok,t180725_ok]
  decide +kernel
def t147077 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147077_ok : checkTreeNode 11 72 11 [4,0,7,1,0,9,6,0,3,2] [10] [] t147077 = true := by
  decide +kernel
def t147076 : CertTree := (.branch false t180719 [(1,t180720),(5,t180721),(7,t180722)])
theorem t147076_ok : checkTreeNode 11 72 11 [4,0,7,1,9,0,6,0,3,2] [] [] t147076 = true := by
  dsimp only [t147076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180719_ok,t180720_ok,t180721_ok,t180722_ok]
  decide +kernel
def t147075 : CertTree := (.conflictDup 0 2 7 9)
theorem t147075_ok : checkTreeNode 11 72 11 [4,9,7,1,0,0,6,10,3,2] [] [] t147075 = true := by
  decide +kernel
def t147074 : CertTree := (.conflictDup 1 3 5 7)
theorem t147074_ok : checkTreeNode 11 72 11 [4,9,7,1,0,10,6,0,3,2] [] [] t147074 = true := by
  decide +kernel
def t147073 : CertTree := (.advance 3 5 t180718)
theorem t147073_ok : checkTreeNode 11 72 11 [4,9,7,1,10,0,6,0,3,2] [] [] t147073 = true := by
  dsimp only [t147073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180718_ok]
  decide +kernel
def t147072 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t147072_ok : checkTreeNode 11 72 11 [4,9,7,1,0,0,6,0,3,2] [10] [] t147072 = true := by
  decide +kernel
def t147071 : CertTree := (.advance 0 2 t180717)
theorem t147071_ok : checkTreeNode 11 72 11 [4,7,0,1,9,8,6,0,3,2] [] [] t147071 = true := by
  dsimp only [t147071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180717_ok]
  decide +kernel
def t147070 : CertTree := (.advance 0 2 t180716)
theorem t147070_ok : checkTreeNode 11 72 11 [4,7,9,1,0,8,6,0,3,2] [] [] t147070 = true := by
  dsimp only [t147070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180716_ok]
  decide +kernel
def t147069 : CertTree := (.advance 0 2 t180715)
theorem t147069_ok : checkTreeNode 11 72 11 [4,7,0,1,8,0,6,10,3,2] [] [] t147069 = true := by
  dsimp only [t147069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180715_ok]
  decide +kernel
def t147068 : CertTree := (.advance 0 2 t180714)
theorem t147068_ok : checkTreeNode 11 72 11 [4,7,0,1,8,10,6,0,3,2] [] [] t147068 = true := by
  dsimp only [t147068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180714_ok]
  decide +kernel
def t147067 : CertTree := (.conflictDup 0 2 2 4)
theorem t147067_ok : checkTreeNode 11 72 11 [4,7,10,1,8,0,6,0,3,2] [] [] t147067 = true := by
  decide +kernel
def t147066 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147066_ok : checkTreeNode 11 72 11 [4,7,0,1,8,0,6,0,3,2] [10] [] t147066 = true := by
  decide +kernel
def t147065 : CertTree := (.conflictDup 1 3 7 10)
theorem t147065_ok : checkTreeNode 11 72 11 [4,7,8,1,0,0,6,10,3,2] [] [] t147065 = true := by
  decide +kernel
def t147064 : CertTree := (.conflictDup 1 4 5 7)
theorem t147064_ok : checkTreeNode 11 72 11 [4,7,8,1,0,10,6,0,3,2] [] [] t147064 = true := by
  decide +kernel
def t147063 : CertTree := (.conflictDup 0 2 3 5)
theorem t147063_ok : checkTreeNode 11 72 11 [4,7,8,1,10,0,6,0,3,2] [] [] t147063 = true := by
  decide +kernel
def t147062 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t147062_ok : checkTreeNode 11 72 11 [4,7,8,1,0,0,6,0,3,2] [10] [] t147062 = true := by
  decide +kernel
def t147061 : CertTree := (.branch false t180710 [(1,t180711),(4,t180712),(6,t180713)])
theorem t147061_ok : checkTreeNode 11 72 11 [4,0,8,1,0,6,0,7,3,2] [] [] t147061 = true := by
  dsimp only [t147061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180710_ok,t180711_ok,t180712_ok,t180713_ok]
  decide +kernel
def t147060 : CertTree := (.conflictDup 3 6 7 10)
theorem t147060_ok : checkTreeNode 11 72 11 [4,0,0,1,8,6,7,10,3,2] [] [] t147060 = true := by
  decide +kernel
def t147059 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t147059_ok : checkTreeNode 11 72 11 [4,0,10,1,8,6,7,0,3,2] [] [] t147059 = true := by
  decide +kernel
def t147058 : CertTree := (.conflictDup 0 2 4 6)
theorem t147058_ok : checkTreeNode 11 72 11 [4,10,0,1,8,6,7,0,3,2] [] [] t147058 = true := by
  decide +kernel
def t147057 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147057_ok : checkTreeNode 11 72 11 [4,0,0,1,8,6,7,0,3,2] [10] [] t147057 = true := by
  decide +kernel
def t147056 : CertTree := (.conflictDup 5 7 7 9)
theorem t147056_ok : checkTreeNode 11 72 11 [4,0,8,1,0,6,7,10,3,2] [] [] t147056 = true := by
  decide +kernel
def t147055 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t147055_ok : checkTreeNode 11 72 11 [4,0,8,1,10,6,7,0,3,2] [] [] t147055 = true := by
  decide +kernel
def t147054 : CertTree := (.branch false t180707 [(4,t180708),(7,t180709)])
theorem t147054_ok : checkTreeNode 11 72 11 [4,10,8,1,0,6,7,0,3,2] [] [] t147054 = true := by
  dsimp only [t147054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180707_ok,t180708_ok,t180709_ok]
  decide +kernel
def t147053 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147053_ok : checkTreeNode 11 72 11 [4,0,8,1,0,6,7,0,3,2] [10] [] t147053 = true := by
  decide +kernel
def t147052 : CertTree := (.branch false t180704 [(2,t180705),(7,t180706)])
theorem t147052_ok : checkTreeNode 11 72 11 [4,8,0,1,9,6,7,0,3,2] [] [] t147052 = true := by
  dsimp only [t147052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180704_ok,t180705_ok,t180706_ok]
  decide +kernel
def t147051 : CertTree := (.branch false t180701 [(4,t180702),(7,t180703)])
theorem t147051_ok : checkTreeNode 11 72 11 [4,8,9,1,0,6,7,0,3,2] [] [] t147051 = true := by
  dsimp only [t147051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180701_ok,t180702_ok,t180703_ok]
  decide +kernel
def t147050 : CertTree := (.conflictDup 5 7 7 10)
theorem t147050_ok : checkTreeNode 11 72 11 [4,0,0,1,7,6,9,10,3,2] [] [] t147050 = true := by
  decide +kernel
def t147049 : CertTree := (.advance 2 4 t180700)
theorem t147049_ok : checkTreeNode 11 72 11 [4,0,10,1,7,6,9,0,3,2] [] [] t147049 = true := by
  dsimp only [t147049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180700_ok]
  decide +kernel
def t147048 : CertTree := (.conflictDup 0 2 3 6)
theorem t147048_ok : checkTreeNode 11 72 11 [4,10,0,1,7,6,9,0,3,2] [] [] t147048 = true := by
  decide +kernel
def t147047 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t147047_ok : checkTreeNode 11 72 11 [4,0,0,1,7,6,9,0,3,2] [10] [] t147047 = true := by
  decide +kernel
def t147046 : CertTree := (.branch false t180696 [(1,t180697),(6,t180698),(7,t180699)])
theorem t147046_ok : checkTreeNode 11 72 11 [4,0,9,1,7,6,0,0,3,2] [] [] t147046 = true := by
  dsimp only [t147046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180696_ok,t180697_ok,t180698_ok,t180699_ok]
  decide +kernel
def t147045 : CertTree := (.branch false t180693 [(1,t180694),(4,t180695)])
theorem t147045_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,10,9,3,2] [] [] t147045 = true := by
  dsimp only [t147045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180693_ok,t180694_ok,t180695_ok]
  decide +kernel
def t147044 : CertTree := (.advance 3 5 t180692)
theorem t147044_ok : checkTreeNode 11 72 11 [4,0,7,1,10,6,0,9,3,2] [] [] t147044 = true := by
  dsimp only [t147044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180692_ok]
  decide +kernel
def t147043 : CertTree := (.conflictDup 0 2 7 10)
theorem t147043_ok : checkTreeNode 11 72 11 [4,10,7,1,0,6,0,9,3,2] [] [] t147043 = true := by
  decide +kernel
def t147042 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t147042_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,0,9,3,2] [10] [] t147042 = true := by
  decide +kernel
def t147041 : CertTree := (.conflictDup 5 7 7 10)
theorem t147041_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,9,10,3,2] [] [] t147041 = true := by
  decide +kernel
def t147040 : CertTree := (.advance 3 5 t180691)
theorem t147040_ok : checkTreeNode 11 72 11 [4,0,7,1,10,6,9,0,3,2] [] [] t147040 = true := by
  dsimp only [t147040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180691_ok]
  decide +kernel
def t147039 : CertTree := (.branch false t180688 [(4,t180689),(7,t180690)])
theorem t147039_ok : checkTreeNode 11 72 11 [4,10,7,1,0,6,9,0,3,2] [] [] t147039 = true := by
  dsimp only [t147039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180688_ok,t180689_ok,t180690_ok]
  decide +kernel
def t147038 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t147038_ok : checkTreeNode 11 72 11 [4,0,7,1,0,6,9,0,3,2] [10] [] t147038 = true := by
  decide +kernel
def t147037 : CertTree := (.branch false t180684 [(1,t180685),(6,t180686),(7,t180687)])
theorem t147037_ok : checkTreeNode 11 72 11 [4,0,7,1,9,6,0,0,3,2] [] [] t147037 = true := by
  dsimp only [t147037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180684_ok,t180685_ok,t180686_ok,t180687_ok]
  decide +kernel
def t147036 : CertTree := (.conflictDup 0 2 7 9)
theorem t147036_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,0,10,3,2] [] [] t147036 = true := by
  decide +kernel
def t147035 : CertTree := (.conflictDup 1 3 5 7)
theorem t147035_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,10,0,3,2] [] [] t147035 = true := by
  decide +kernel
def t147034 : CertTree := (.conflictDup 1 3 4 6)
theorem t147034_ok : checkTreeNode 11 72 11 [4,9,7,1,10,6,0,0,3,2] [] [] t147034 = true := by
  decide +kernel
def t147033 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t147033_ok : checkTreeNode 11 72 11 [4,9,7,1,0,6,0,0,3,2] [10] [] t147033 = true := by
  decide +kernel
def t147032 : CertTree := (.advance 0 2 t180683)
theorem t147032_ok : checkTreeNode 11 72 11 [4,7,0,1,9,6,8,0,3,2] [] [] t147032 = true := by
  dsimp only [t147032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180683_ok]
  decide +kernel
def t147031 : CertTree := (.advance 0 2 t180682)
theorem t147031_ok : checkTreeNode 11 72 11 [4,7,9,1,0,6,8,0,3,2] [] [] t147031 = true := by
  dsimp only [t147031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180682_ok]
  decide +kernel
def t147030 : CertTree := (.conflictDup 3 6 7 10)
theorem t147030_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,0,10,3,2] [] [] t147030 = true := by
  decide +kernel
def t147029 : CertTree := (.advance 0 2 t180681)
theorem t147029_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,10,0,3,2] [] [] t147029 = true := by
  dsimp only [t147029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180681_ok]
  decide +kernel
def t147028 : CertTree := (.conflictDup 0 2 2 4)
theorem t147028_ok : checkTreeNode 11 72 11 [4,7,10,1,8,6,0,0,3,2] [] [] t147028 = true := by
  decide +kernel
def t147027 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t147027_ok : checkTreeNode 11 72 11 [4,7,0,1,8,6,0,0,3,2] [10] [] t147027 = true := by
  decide +kernel
def t147026 : CertTree := (.conflictDup 1 3 7 10)
theorem t147026_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,0,10,3,2] [] [] t147026 = true := by
  decide +kernel
def t147025 : CertTree := (.conflictDup 1 4 5 7)
theorem t147025_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,10,0,3,2] [] [] t147025 = true := by
  decide +kernel
def t147024 : CertTree := (.conflictDup 1 4 4 6)
theorem t147024_ok : checkTreeNode 11 72 11 [4,7,8,1,10,6,0,0,3,2] [] [] t147024 = true := by
  decide +kernel
def t147023 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t147023_ok : checkTreeNode 11 72 11 [4,7,8,1,0,6,0,0,3,2] [10] [] t147023 = true := by
  decide +kernel
def t107952 : CertTree := (.branch false t147228 [(3,t147229),(5,t147230),(7,t147231)])
theorem t107952_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,7,0,4,8] [] [] t107952 = true := by
  dsimp only [t107952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147228_ok,t147229_ok,t147230_ok,t147231_ok]
  decide +kernel
def t107816 : CertTree := (.branch false t147108 [(2,t147109),(4,t147110),(6,t147111)])
theorem t107816_ok : checkTreeNode 11 72 10 [4,8,0,1,0,7,0,6,3,2] [] [] t107816 = true := by
  dsimp only [t107816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147108_ok,t147109_ok,t147110_ok,t147111_ok]
  decide +kernel
def t107815 : CertTree := (.branch false t147104 [(1,t147105),(2,t147106),(7,t147107)])
theorem t107815_ok : checkTreeNode 11 72 10 [4,0,0,1,8,7,6,0,3,2] [] [] t107815 = true := by
  dsimp only [t107815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147104_ok,t147105_ok,t147106_ok,t147107_ok]
  decide +kernel
def t107814 : CertTree := (.branch false t147100 [(1,t147101),(4,t147102),(7,t147103)])
theorem t107814_ok : checkTreeNode 11 72 10 [4,0,8,1,0,7,6,0,3,2] [] [] t107814 = true := by
  dsimp only [t107814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147100_ok,t147101_ok,t147102_ok,t147103_ok]
  decide +kernel
def t107813 : CertTree := (.conflictDup 0 2 7 9)
theorem t107813_ok : checkTreeNode 11 72 10 [4,8,0,1,0,7,6,9,3,2] [] [] t107813 = true := by
  decide +kernel
def t107812 : CertTree := (.advance 3 5 t147099)
theorem t107812_ok : checkTreeNode 11 72 10 [4,8,0,1,9,7,6,0,3,2] [] [] t107812 = true := by
  dsimp only [t107812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147099_ok]
  decide +kernel
def t107811 : CertTree := (.advance 2 4 t147098)
theorem t107811_ok : checkTreeNode 11 72 10 [4,8,9,1,0,7,6,0,3,2] [] [] t107811 = true := by
  dsimp only [t107811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147098_ok]
  decide +kernel
def t107810 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107810_ok : checkTreeNode 11 72 10 [4,8,0,1,0,7,6,0,3,2] [9] [] t107810 = true := by
  decide +kernel
def t107809 : CertTree := (.branch false t147094 [(1,t147095),(2,t147096),(5,t147097)])
theorem t107809_ok : checkTreeNode 11 72 10 [4,0,0,1,7,0,6,9,3,2] [] [] t107809 = true := by
  dsimp only [t107809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147094_ok,t147095_ok,t147096_ok,t147097_ok]
  decide +kernel
def t107808 : CertTree := (.branch false t147090 [(1,t147091),(2,t147092),(7,t147093)])
theorem t107808_ok : checkTreeNode 11 72 10 [4,0,0,1,7,9,6,0,3,2] [] [] t107808 = true := by
  dsimp only [t107808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147090_ok,t147091_ok,t147092_ok,t147093_ok]
  decide +kernel
def t107807 : CertTree := (.advance 2 4 t147089)
theorem t107807_ok : checkTreeNode 11 72 10 [4,0,9,1,7,0,6,0,3,2] [] [] t107807 = true := by
  dsimp only [t107807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147089_ok]
  decide +kernel
def t107806 : CertTree := (.branch false t147085 [(2,t147086),(5,t147087),(7,t147088)])
theorem t107806_ok : checkTreeNode 11 72 10 [4,9,0,1,7,0,6,0,3,2] [] [] t107806 = true := by
  dsimp only [t107806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147085_ok,t147086_ok,t147087_ok,t147088_ok]
  decide +kernel
def t107805 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t107805_ok : checkTreeNode 11 72 10 [4,0,0,1,7,0,6,0,3,2] [9] [] t107805 = true := by
  decide +kernel
def t107804 : CertTree := (.branch false t147081 [(1,t147082),(4,t147083),(5,t147084)])
theorem t107804_ok : checkTreeNode 11 72 10 [4,0,7,1,0,0,6,9,3,2] [] [] t107804 = true := by
  dsimp only [t107804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147081_ok,t147082_ok,t147083_ok,t147084_ok]
  decide +kernel
def t107803 : CertTree := (.branch false t147077 [(1,t147078),(4,t147079),(7,t147080)])
theorem t107803_ok : checkTreeNode 11 72 10 [4,0,7,1,0,9,6,0,3,2] [] [] t107803 = true := by
  dsimp only [t107803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147077_ok,t147078_ok,t147079_ok,t147080_ok]
  decide +kernel
def t107802 : CertTree := (.advance 3 5 t147076)
theorem t107802_ok : checkTreeNode 11 72 10 [4,0,7,1,9,0,6,0,3,2] [] [] t107802 = true := by
  dsimp only [t107802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147076_ok]
  decide +kernel
def t107801 : CertTree := (.branch false t147072 [(4,t147073),(5,t147074),(7,t147075)])
theorem t107801_ok : checkTreeNode 11 72 10 [4,9,7,1,0,0,6,0,3,2] [] [] t107801 = true := by
  dsimp only [t107801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147072_ok,t147073_ok,t147074_ok,t147075_ok]
  decide +kernel
def t107800 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t107800_ok : checkTreeNode 11 72 10 [4,0,7,1,0,0,6,0,3,2] [9] [] t107800 = true := by
  decide +kernel
def t107799 : CertTree := (.conflictDup 5 7 7 10)
theorem t107799_ok : checkTreeNode 11 72 10 [4,7,0,1,0,8,6,9,3,2] [] [] t107799 = true := by
  decide +kernel
def t107798 : CertTree := (.advance 3 5 t147071)
theorem t107798_ok : checkTreeNode 11 72 10 [4,7,0,1,9,8,6,0,3,2] [] [] t107798 = true := by
  dsimp only [t107798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147071_ok]
  decide +kernel
def t107797 : CertTree := (.advance 2 4 t147070)
theorem t107797_ok : checkTreeNode 11 72 10 [4,7,9,1,0,8,6,0,3,2] [] [] t107797 = true := by
  dsimp only [t107797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147070_ok]
  decide +kernel
def t107796 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107796_ok : checkTreeNode 11 72 10 [4,7,0,1,0,8,6,0,3,2] [9] [] t107796 = true := by
  decide +kernel
def t107795 : CertTree := (.branch false t147066 [(2,t147067),(5,t147068),(7,t147069)])
theorem t107795_ok : checkTreeNode 11 72 10 [4,7,0,1,8,0,6,0,3,2] [] [] t107795 = true := by
  dsimp only [t107795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147066_ok,t147067_ok,t147068_ok,t147069_ok]
  decide +kernel
def t107794 : CertTree := (.branch false t147062 [(4,t147063),(5,t147064),(7,t147065)])
theorem t107794_ok : checkTreeNode 11 72 10 [4,7,8,1,0,0,6,0,3,2] [] [] t107794 = true := by
  dsimp only [t107794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147062_ok,t147063_ok,t147064_ok,t147065_ok]
  decide +kernel
def t107793 : CertTree := (.advance 7 9 t147061)
theorem t107793_ok : checkTreeNode 11 72 10 [4,0,8,1,0,6,0,7,3,2] [] [] t107793 = true := by
  dsimp only [t107793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147061_ok]
  decide +kernel
def t107792 : CertTree := (.branch false t147057 [(1,t147058),(2,t147059),(7,t147060)])
theorem t107792_ok : checkTreeNode 11 72 10 [4,0,0,1,8,6,7,0,3,2] [] [] t107792 = true := by
  dsimp only [t107792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147057_ok,t147058_ok,t147059_ok,t147060_ok]
  decide +kernel
def t107791 : CertTree := (.branch false t147053 [(1,t147054),(4,t147055),(7,t147056)])
theorem t107791_ok : checkTreeNode 11 72 10 [4,0,8,1,0,6,7,0,3,2] [] [] t107791 = true := by
  dsimp only [t107791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147053_ok,t147054_ok,t147055_ok,t147056_ok]
  decide +kernel
def t107790 : CertTree := (.conflictDup 0 2 7 9)
theorem t107790_ok : checkTreeNode 11 72 10 [4,8,0,1,0,6,7,9,3,2] [] [] t107790 = true := by
  decide +kernel
def t107789 : CertTree := (.advance 3 5 t147052)
theorem t107789_ok : checkTreeNode 11 72 10 [4,8,0,1,9,6,7,0,3,2] [] [] t107789 = true := by
  dsimp only [t107789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147052_ok]
  decide +kernel
def t107788 : CertTree := (.advance 2 4 t147051)
theorem t107788_ok : checkTreeNode 11 72 10 [4,8,9,1,0,6,7,0,3,2] [] [] t107788 = true := by
  dsimp only [t107788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147051_ok]
  decide +kernel
def t107787 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107787_ok : checkTreeNode 11 72 10 [4,8,0,1,0,6,7,0,3,2] [9] [] t107787 = true := by
  decide +kernel
def t107786 : CertTree := (.conflictDup 3 6 7 10)
theorem t107786_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,0,9,3,2] [] [] t107786 = true := by
  decide +kernel
def t107785 : CertTree := (.branch false t147047 [(1,t147048),(2,t147049),(7,t147050)])
theorem t107785_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,9,0,3,2] [] [] t107785 = true := by
  dsimp only [t107785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147047_ok,t147048_ok,t147049_ok,t147050_ok]
  decide +kernel
def t107784 : CertTree := (.advance 2 4 t147046)
theorem t107784_ok : checkTreeNode 11 72 10 [4,0,9,1,7,6,0,0,3,2] [] [] t107784 = true := by
  dsimp only [t107784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147046_ok]
  decide +kernel
def t107783 : CertTree := (.conflictDup 0 2 4 6)
theorem t107783_ok : checkTreeNode 11 72 10 [4,9,0,1,7,6,0,0,3,2] [] [] t107783 = true := by
  decide +kernel
def t107782 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t107782_ok : checkTreeNode 11 72 10 [4,0,0,1,7,6,0,0,3,2] [9] [] t107782 = true := by
  decide +kernel
def t107781 : CertTree := (.branch false t147042 [(1,t147043),(4,t147044),(6,t147045)])
theorem t107781_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,0,9,3,2] [] [] t107781 = true := by
  dsimp only [t107781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147042_ok,t147043_ok,t147044_ok,t147045_ok]
  decide +kernel
def t107780 : CertTree := (.branch false t147038 [(1,t147039),(4,t147040),(7,t147041)])
theorem t107780_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,9,0,3,2] [] [] t107780 = true := by
  dsimp only [t107780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147038_ok,t147039_ok,t147040_ok,t147041_ok]
  decide +kernel
def t107779 : CertTree := (.advance 3 5 t147037)
theorem t107779_ok : checkTreeNode 11 72 10 [4,0,7,1,9,6,0,0,3,2] [] [] t107779 = true := by
  dsimp only [t107779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147037_ok]
  decide +kernel
def t107778 : CertTree := (.branch false t147033 [(4,t147034),(6,t147035),(7,t147036)])
theorem t107778_ok : checkTreeNode 11 72 10 [4,9,7,1,0,6,0,0,3,2] [] [] t107778 = true := by
  dsimp only [t107778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147033_ok,t147034_ok,t147035_ok,t147036_ok]
  decide +kernel
def t107777 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107777_ok : checkTreeNode 11 72 10 [4,0,7,1,0,6,0,0,3,2] [9] [] t107777 = true := by
  decide +kernel
def t107776 : CertTree := (.conflictDup 5 7 7 10)
theorem t107776_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,8,9,3,2] [] [] t107776 = true := by
  decide +kernel
def t107775 : CertTree := (.advance 3 5 t147032)
theorem t107775_ok : checkTreeNode 11 72 10 [4,7,0,1,9,6,8,0,3,2] [] [] t107775 = true := by
  dsimp only [t107775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147032_ok]
  decide +kernel
def t107774 : CertTree := (.advance 2 4 t147031)
theorem t107774_ok : checkTreeNode 11 72 10 [4,7,9,1,0,6,8,0,3,2] [] [] t107774 = true := by
  dsimp only [t107774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147031_ok]
  decide +kernel
def t107773 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107773_ok : checkTreeNode 11 72 10 [4,7,0,1,0,6,8,0,3,2] [9] [] t107773 = true := by
  decide +kernel
def t107772 : CertTree := (.branch false t147027 [(2,t147028),(6,t147029),(7,t147030)])
theorem t107772_ok : checkTreeNode 11 72 10 [4,7,0,1,8,6,0,0,3,2] [] [] t107772 = true := by
  dsimp only [t107772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147027_ok,t147028_ok,t147029_ok,t147030_ok]
  decide +kernel
def t107771 : CertTree := (.branch false t147023 [(4,t147024),(6,t147025),(7,t147026)])
theorem t107771_ok : checkTreeNode 11 72 10 [4,7,8,1,0,6,0,0,3,2] [] [] t107771 = true := by
  dsimp only [t107771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147023_ok,t147024_ok,t147025_ok,t147026_ok]
  decide +kernel
def t68519 : CertTree := (.advance 1 3 t107952)
theorem t68519_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,0,4,8] [] [] t68519 = true := by
  dsimp only [t68519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107952_ok]
  decide +kernel
def t68518 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931468c41852082902),(3,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t68518_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,8,4,0] [] [] t68518 = true := by
  decide +kernel
def t68517 : CertTree := (.conflictDup 1 3 4 6)
theorem t68517_ok : checkTreeNode 11 72 9 [2,3,6,0,1,8,7,0,4,0] [] [] t68517 = true := by
  decide +kernel
def t68516 : CertTree := (.conflictDup 1 3 3 5)
theorem t68516_ok : checkTreeNode 11 72 9 [2,3,6,8,1,0,7,0,4,0] [] [] t68516 = true := by
  decide +kernel
def t68515 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68515_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,0,4,0] [8] [] t68515 = true := by
  decide +kernel
def t68377 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t68377_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,8,6,3,2] [] [] t68377 = true := by
  decide +kernel
def t68376 : CertTree := (.conflictDup 3 5 7 9)
theorem t68376_ok : checkTreeNode 11 72 9 [4,0,0,1,8,7,0,6,3,2] [] [] t68376 = true := by
  decide +kernel
def t68375 : CertTree := (.conflictDup 2 4 7 9)
theorem t68375_ok : checkTreeNode 11 72 9 [4,0,8,1,0,7,0,6,3,2] [] [] t68375 = true := by
  decide +kernel
def t68374 : CertTree := (.advance 7 9 t107816)
theorem t68374_ok : checkTreeNode 11 72 9 [4,8,0,1,0,7,0,6,3,2] [] [] t68374 = true := by
  dsimp only [t68374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107816_ok]
  decide +kernel
def t68373 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68373_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,0,6,3,2] [8] [] t68373 = true := by
  decide +kernel
def t68372 : CertTree := (.conflictDup 5 7 7 10)
theorem t68372_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,6,8,3,2] [] [] t68372 = true := by
  decide +kernel
def t68371 : CertTree := (.advance 3 5 t107815)
theorem t68371_ok : checkTreeNode 11 72 9 [4,0,0,1,8,7,6,0,3,2] [] [] t68371 = true := by
  dsimp only [t68371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107815_ok]
  decide +kernel
def t68370 : CertTree := (.advance 2 4 t107814)
theorem t68370_ok : checkTreeNode 11 72 9 [4,0,8,1,0,7,6,0,3,2] [] [] t68370 = true := by
  dsimp only [t68370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107814_ok]
  decide +kernel
def t68369 : CertTree := (.branch false t107810 [(2,t107811),(4,t107812),(7,t107813)])
theorem t68369_ok : checkTreeNode 11 72 9 [4,8,0,1,0,7,6,0,3,2] [] [] t68369 = true := by
  dsimp only [t68369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107810_ok,t107811_ok,t107812_ok,t107813_ok]
  decide +kernel
def t68368 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t68368_ok : checkTreeNode 11 72 9 [4,0,0,1,0,7,6,0,3,2] [8] [] t68368 = true := by
  decide +kernel
def t68367 : CertTree := (.branch false t107805 [(1,t107806),(2,t107807),(5,t107808),(7,t107809)])
theorem t68367_ok : checkTreeNode 11 72 9 [4,0,0,1,7,0,6,0,3,2] [] [] t68367 = true := by
  dsimp only [t68367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107805_ok,t107806_ok,t107807_ok,t107808_ok,t107809_ok]
  decide +kernel
def t68366 : CertTree := (.branch false t107800 [(1,t107801),(4,t107802),(5,t107803),(7,t107804)])
theorem t68366_ok : checkTreeNode 11 72 9 [4,0,7,1,0,0,6,0,3,2] [] [] t68366 = true := by
  dsimp only [t68366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107800_ok,t107801_ok,t107802_ok,t107803_ok,t107804_ok]
  decide +kernel
def t68365 : CertTree := (.conflictDup 0 2 7 9)
theorem t68365_ok : checkTreeNode 11 72 9 [4,7,0,1,0,0,6,8,3,2] [] [] t68365 = true := by
  decide +kernel
def t68364 : CertTree := (.branch false t107796 [(2,t107797),(4,t107798),(7,t107799)])
theorem t68364_ok : checkTreeNode 11 72 9 [4,7,0,1,0,8,6,0,3,2] [] [] t68364 = true := by
  dsimp only [t68364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107796_ok,t107797_ok,t107798_ok,t107799_ok]
  decide +kernel
def t68363 : CertTree := (.advance 3 5 t107795)
theorem t68363_ok : checkTreeNode 11 72 9 [4,7,0,1,8,0,6,0,3,2] [] [] t68363 = true := by
  dsimp only [t68363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107795_ok]
  decide +kernel
def t68362 : CertTree := (.advance 2 4 t107794)
theorem t68362_ok : checkTreeNode 11 72 9 [4,7,8,1,0,0,6,0,3,2] [] [] t68362 = true := by
  dsimp only [t68362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107794_ok]
  decide +kernel
def t68361 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t68361_ok : checkTreeNode 11 72 9 [4,7,0,1,0,0,6,0,3,2] [8] [] t68361 = true := by
  decide +kernel
def t68360 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t68360_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,8,7,3,2] [] [] t68360 = true := by
  decide +kernel
def t68359 : CertTree := (.dual 10005 [(417,p 0x1528e614728a39079a3082),(2291,p 0x739c48a1082),(625,p 0x1ce70a1082)] [])
theorem t68359_ok : checkTreeNode 11 72 9 [4,0,0,1,8,6,0,7,3,2] [] [] t68359 = true := by
  decide +kernel
def t68358 : CertTree := (.advance 2 4 t107793)
theorem t68358_ok : checkTreeNode 11 72 9 [4,0,8,1,0,6,0,7,3,2] [] [] t68358 = true := by
  dsimp only [t68358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107793_ok]
  decide +kernel
def t68357 : CertTree := (.conflictDup 0 2 7 10)
theorem t68357_ok : checkTreeNode 11 72 9 [4,8,0,1,0,6,0,7,3,2] [] [] t68357 = true := by
  decide +kernel
def t68356 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68356_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,0,7,3,2] [8] [] t68356 = true := by
  decide +kernel
def t68355 : CertTree := (.conflictDup 5 7 7 10)
theorem t68355_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,7,8,3,2] [] [] t68355 = true := by
  decide +kernel
def t68354 : CertTree := (.advance 3 5 t107792)
theorem t68354_ok : checkTreeNode 11 72 9 [4,0,0,1,8,6,7,0,3,2] [] [] t68354 = true := by
  dsimp only [t68354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107792_ok]
  decide +kernel
def t68353 : CertTree := (.advance 2 4 t107791)
theorem t68353_ok : checkTreeNode 11 72 9 [4,0,8,1,0,6,7,0,3,2] [] [] t68353 = true := by
  dsimp only [t68353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107791_ok]
  decide +kernel
def t68352 : CertTree := (.branch false t107787 [(2,t107788),(4,t107789),(7,t107790)])
theorem t68352_ok : checkTreeNode 11 72 9 [4,8,0,1,0,6,7,0,3,2] [] [] t68352 = true := by
  dsimp only [t68352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107787_ok,t107788_ok,t107789_ok,t107790_ok]
  decide +kernel
def t68351 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t68351_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,7,0,3,2] [8] [] t68351 = true := by
  decide +kernel
def t68350 : CertTree := (.branch false t107782 [(1,t107783),(2,t107784),(6,t107785),(7,t107786)])
theorem t68350_ok : checkTreeNode 11 72 9 [4,0,0,1,7,6,0,0,3,2] [] [] t68350 = true := by
  dsimp only [t68350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107782_ok,t107783_ok,t107784_ok,t107785_ok,t107786_ok]
  decide +kernel
def t68349 : CertTree := (.branch false t107777 [(1,t107778),(4,t107779),(6,t107780),(7,t107781)])
theorem t68349_ok : checkTreeNode 11 72 9 [4,0,7,1,0,6,0,0,3,2] [] [] t68349 = true := by
  dsimp only [t68349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107777_ok,t107778_ok,t107779_ok,t107780_ok,t107781_ok]
  decide +kernel
def t68348 : CertTree := (.conflictDup 0 2 7 9)
theorem t68348_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,0,8,3,2] [] [] t68348 = true := by
  decide +kernel
def t68347 : CertTree := (.branch false t107773 [(2,t107774),(4,t107775),(7,t107776)])
theorem t68347_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,8,0,3,2] [] [] t68347 = true := by
  dsimp only [t68347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107773_ok,t107774_ok,t107775_ok,t107776_ok]
  decide +kernel
def t68346 : CertTree := (.advance 3 5 t107772)
theorem t68346_ok : checkTreeNode 11 72 9 [4,7,0,1,8,6,0,0,3,2] [] [] t68346 = true := by
  dsimp only [t68346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107772_ok]
  decide +kernel
def t68345 : CertTree := (.advance 2 4 t107771)
theorem t68345_ok : checkTreeNode 11 72 9 [4,7,8,1,0,6,0,0,3,2] [] [] t68345 = true := by
  dsimp only [t68345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107771_ok]
  decide +kernel
def t68344 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t68344_ok : checkTreeNode 11 72 9 [4,7,0,1,0,6,0,0,3,2] [8] [] t68344 = true := by
  decide +kernel
def t36877 : CertTree := (.conflictDup 0 3 8 10)
theorem t36877_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,0,4,7] [] [] t36877 = true := by
  decide +kernel
def t36876 : CertTree := (.conflictDup 0 3 7 9)
theorem t36876_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,7,4,0] [] [] t36876 = true := by
  decide +kernel
def t36875 : CertTree := (.branch false t68515 [(3,t68516),(5,t68517),(7,t68518),(9,t68519)])
theorem t36875_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,7,0,4,0] [] [] t36875 = true := by
  dsimp only [t36875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68515_ok,t68516_ok,t68517_ok,t68518_ok,t68519_ok]
  decide +kernel
def t36874 : CertTree := (.dual 9999 [(769,p 0x1529492aa92730939478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t36874_ok : checkTreeNode 11 72 8 [2,3,6,0,1,7,0,0,4,0] [] [] t36874 = true := by
  decide +kernel
def t36873 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t36873_ok : checkTreeNode 11 72 8 [2,3,6,7,1,0,0,0,4,0] [] [] t36873 = true := by
  decide +kernel
def t36872 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t36872_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,0,4,0] [7] [] t36872 = true := by
  decide +kernel
def t36774 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36774_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,7,6,3,2] [] [] t36774 = true := by
  decide +kernel
def t36773 : CertTree := (.branch false t68373 [(1,t68374),(2,t68375),(4,t68376),(6,t68377)])
theorem t36773_ok : checkTreeNode 11 72 8 [4,0,0,1,0,7,0,6,3,2] [] [] t36773 = true := by
  dsimp only [t36773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68373_ok,t68374_ok,t68375_ok,t68376_ok,t68377_ok]
  decide +kernel
def t36772 : CertTree := (.dual 8 [(1,p 0x2668c628631048a1082),(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082),(1,p 0x3c631848a1082)] [])
theorem t36772_ok : checkTreeNode 11 72 8 [4,0,0,1,7,0,0,6,3,2] [] [] t36772 = true := by
  decide +kernel
def t36771 : CertTree := (.dual 10002 [(1429,p 0x2a89a314814a3122082),(1428,p 0x3cd2c52901084),(1429,p 0x318c)] [])
theorem t36771_ok : checkTreeNode 11 72 8 [4,0,7,1,0,0,0,6,3,2] [] [] t36771 = true := by
  decide +kernel
def t36770 : CertTree := (.conflictDup 0 2 7 10)
theorem t36770_ok : checkTreeNode 11 72 8 [4,7,0,1,0,0,0,6,3,2] [] [] t36770 = true := by
  decide +kernel
def t36769 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t36769_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,0,6,3,2] [7] [] t36769 = true := by
  decide +kernel
def t36768 : CertTree := (.dual 9999 [(769,p 0x153c72905922082),(2308,p 0xd2c529048a1082),(769,p 0x63181084)] [])
theorem t36768_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,6,7,3,2] [] [] t36768 = true := by
  decide +kernel
def t36767 : CertTree := (.branch false t68368 [(1,t68369),(2,t68370),(4,t68371),(7,t68372)])
theorem t36767_ok : checkTreeNode 11 72 8 [4,0,0,1,0,7,6,0,3,2] [] [] t36767 = true := by
  dsimp only [t36767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68368_ok,t68369_ok,t68370_ok,t68371_ok,t68372_ok]
  decide +kernel
def t36766 : CertTree := (.advance 3 5 t68367)
theorem t36766_ok : checkTreeNode 11 72 8 [4,0,0,1,7,0,6,0,3,2] [] [] t36766 = true := by
  dsimp only [t36766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68367_ok]
  decide +kernel
def t36765 : CertTree := (.advance 2 4 t68366)
theorem t36765_ok : checkTreeNode 11 72 8 [4,0,7,1,0,0,6,0,3,2] [] [] t36765 = true := by
  dsimp only [t36765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68366_ok]
  decide +kernel
def t36764 : CertTree := (.branch false t68361 [(2,t68362),(4,t68363),(5,t68364),(7,t68365)])
theorem t36764_ok : checkTreeNode 11 72 8 [4,7,0,1,0,0,6,0,3,2] [] [] t36764 = true := by
  dsimp only [t36764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68361_ok,t68362_ok,t68363_ok,t68364_ok,t68365_ok]
  decide +kernel
def t36763 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36763_ok : checkTreeNode 11 72 8 [4,0,0,1,0,0,6,0,3,2] [7] [] t36763 = true := by
  decide +kernel
def t36762 : CertTree := (.branch false t68356 [(1,t68357),(2,t68358),(4,t68359),(6,t68360)])
theorem t36762_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,7,3,2] [] [] t36762 = true := by
  dsimp only [t36762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68356_ok,t68357_ok,t68358_ok,t68359_ok,t68360_ok]
  decide +kernel
def t36761 : CertTree := (.branch false t68351 [(1,t68352),(2,t68353),(4,t68354),(7,t68355)])
theorem t36761_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,7,0,3,2] [] [] t36761 = true := by
  dsimp only [t36761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68351_ok,t68352_ok,t68353_ok,t68354_ok,t68355_ok]
  decide +kernel
def t36760 : CertTree := (.advance 3 5 t68350)
theorem t36760_ok : checkTreeNode 11 72 8 [4,0,0,1,7,6,0,0,3,2] [] [] t36760 = true := by
  dsimp only [t36760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68350_ok]
  decide +kernel
def t36759 : CertTree := (.advance 2 4 t68349)
theorem t36759_ok : checkTreeNode 11 72 8 [4,0,7,1,0,6,0,0,3,2] [] [] t36759 = true := by
  dsimp only [t36759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68349_ok]
  decide +kernel
def t36758 : CertTree := (.branch false t68344 [(2,t68345),(4,t68346),(6,t68347),(7,t68348)])
theorem t36758_ok : checkTreeNode 11 72 8 [4,7,0,1,0,6,0,0,3,2] [] [] t36758 = true := by
  dsimp only [t36758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68344_ok,t68345_ok,t68346_ok,t68347_ok,t68348_ok]
  decide +kernel
def t36757 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36757_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,0,3,2] [7] [] t36757 = true := by
  decide +kernel
def t17173 : CertTree := (.branch false t36872 [(3,t36873),(5,t36874),(6,t36875),(7,t36876),(9,t36877)])
theorem t17173_ok : checkTreeNode 11 72 7 [2,3,6,0,1,0,0,0,4,0] [] [] t17173 = true := by
  dsimp only [t17173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36872_ok,t36873_ok,t36874_ok,t36875_ok,t36876_ok,t36877_ok]
  decide +kernel
def t17172 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t17172_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,0,4,0] [6] [] t17172 = true := by
  decide +kernel
def t17136 : CertTree := (.branch false t36769 [(1,t36770),(2,t36771),(4,t36772),(5,t36773),(6,t36774)])
theorem t17136_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,6,3,2] [] [] t17136 = true := by
  dsimp only [t17136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36769_ok,t36770_ok,t36771_ok,t36772_ok,t36773_ok,t36774_ok]
  decide +kernel
def t17135 : CertTree := (.branch false t36763 [(1,t36764),(2,t36765),(4,t36766),(5,t36767),(7,t36768)])
theorem t17135_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,6,0,3,2] [] [] t17135 = true := by
  dsimp only [t17135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36763_ok,t36764_ok,t36765_ok,t36766_ok,t36767_ok,t36768_ok]
  decide +kernel
def t17134 : CertTree := (.branch false t36757 [(1,t36758),(2,t36759),(4,t36760),(6,t36761),(7,t36762)])
theorem t17134_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,0,0,3,2] [] [] t17134 = true := by
  dsimp only [t17134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36757_ok,t36758_ok,t36759_ok,t36760_ok,t36761_ok,t36762_ok]
  decide +kernel
end Pure11L72
