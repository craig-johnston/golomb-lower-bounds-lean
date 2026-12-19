import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228509 : CertTree := (.conflictDup 2 5 7 9)
theorem t228509_ok : checkTreeNode 11 72 17 [1,6,2,16,4,11,3,10,12,5] [] [] t228509 = true := by
  decide +kernel
def t228508 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228508_ok : checkTreeNode 11 72 17 [1,6,2,0,4,11,3,10,12,5] [16] [] t228508 = true := by
  decide +kernel
def t225912 : CertTree := (.branch false t228508 [(3,t228509)])
theorem t225912_ok : checkTreeNode 11 72 16 [1,6,2,0,4,11,3,10,12,5] [] [] t225912 = true := by
  dsimp only [t225912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228508_ok,t228509_ok]
  decide +kernel
def t220510 : CertTree := (.conflictDup 1 4 7 10)
theorem t220510_ok : checkTreeNode 11 72 15 [1,7,2,14,4,13,3,12,6,5] [] [] t220510 = true := by
  decide +kernel
def t220509 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220509_ok : checkTreeNode 11 72 15 [1,7,2,0,4,13,3,12,6,5] [14] [] t220509 = true := by
  decide +kernel
def t220508 : CertTree := (.advance 4 6 t225912)
theorem t220508_ok : checkTreeNode 11 72 15 [1,6,2,0,4,11,3,10,12,5] [] [] t220508 = true := by
  dsimp only [t220508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225912_ok]
  decide +kernel
def t208105 : CertTree := (.branch false t220509 [(3,t220510)])
theorem t208105_ok : checkTreeNode 11 72 14 [1,7,2,0,4,13,3,12,6,5] [] [] t208105 = true := by
  dsimp only [t208105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220509_ok,t220510_ok]
  decide +kernel
def t208104 : CertTree := (.conflictDup 0 4 7 10)
theorem t208104_ok : checkTreeNode 11 72 14 [1,7,2,13,4,0,3,12,6,5] [] [] t208104 = true := by
  decide +kernel
def t208103 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208103_ok : checkTreeNode 11 72 14 [1,7,2,0,4,0,3,12,6,5] [13] [] t208103 = true := by
  decide +kernel
def t208102 : CertTree := (.conflictDup 4 7 7 9)
theorem t208102_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,3,13,6,5] [] [] t208102 = true := by
  decide +kernel
def t208101 : CertTree := (.conflictDup 2 4 5 7)
theorem t208101_ok : checkTreeNode 11 72 14 [1,7,2,13,4,12,3,0,6,5] [] [] t208101 = true := by
  decide +kernel
def t208100 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t208100_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,3,0,6,5] [13] [] t208100 = true := by
  decide +kernel
def t208099 : CertTree := (.advance 5 7 t220508)
theorem t208099_ok : checkTreeNode 11 72 14 [1,6,2,0,4,11,3,10,12,5] [] [] t208099 = true := by
  dsimp only [t208099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220508_ok]
  decide +kernel
def t208098 : CertTree := (.conflictDup 4 6 7 9)
theorem t208098_ok : checkTreeNode 11 72 14 [1,7,2,0,4,13,3,12,5,6] [] [] t208098 = true := by
  decide +kernel
def t208097 : CertTree := (.conflictDup 0 4 7 10)
theorem t208097_ok : checkTreeNode 11 72 14 [1,7,2,13,4,0,3,12,5,6] [] [] t208097 = true := by
  decide +kernel
def t208096 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208096_ok : checkTreeNode 11 72 14 [1,7,2,0,4,0,3,12,5,6] [13] [] t208096 = true := by
  decide +kernel
def t208095 : CertTree := (.conflictDup 4 6 6 8)
theorem t208095_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,3,13,5,6] [] [] t208095 = true := by
  decide +kernel
def t208094 : CertTree := (.conflictDup 2 4 5 7)
theorem t208094_ok : checkTreeNode 11 72 14 [1,7,2,13,4,12,3,0,5,6] [] [] t208094 = true := by
  decide +kernel
def t208093 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t208093_ok : checkTreeNode 11 72 14 [1,7,2,0,4,12,3,0,5,6] [13] [] t208093 = true := by
  decide +kernel
def t184692 : CertTree := (.branch false t208103 [(3,t208104),(5,t208105)])
theorem t184692_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,3,12,6,5] [] [] t184692 = true := by
  dsimp only [t184692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208103_ok,t208104_ok,t208105_ok]
  decide +kernel
def t184691 : CertTree := (.branch false t208100 [(3,t208101),(7,t208102)])
theorem t184691_ok : checkTreeNode 11 72 13 [1,7,2,0,4,12,3,0,6,5] [] [] t184691 = true := by
  dsimp only [t184691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208100_ok,t208101_ok,t208102_ok]
  decide +kernel
def t184690 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t184690_ok : checkTreeNode 11 72 13 [1,7,2,12,4,0,3,0,6,5] [] [] t184690 = true := by
  decide +kernel
def t184689 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t184689_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,3,0,6,5] [12] [] t184689 = true := by
  decide +kernel
def t184688 : CertTree := (.conflictDup 5 7 8 10)
theorem t184688_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,3,11,10,5] [] [] t184688 = true := by
  decide +kernel
def t184687 : CertTree := (.conflictDup 0 4 7 9)
theorem t184687_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,3,11,10,5] [] [] t184687 = true := by
  decide +kernel
def t184686 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184686_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,3,11,10,5] [12] [] t184686 = true := by
  decide +kernel
def t184685 : CertTree := (.conflictDup 4 6 8 10)
theorem t184685_ok : checkTreeNode 11 72 13 [1,6,2,0,4,12,3,10,11,5] [] [] t184685 = true := by
  decide +kernel
def t184684 : CertTree := (.conflictDup 3 5 8 10)
theorem t184684_ok : checkTreeNode 11 72 13 [1,6,2,12,4,0,3,10,11,5] [] [] t184684 = true := by
  decide +kernel
def t184683 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184683_ok : checkTreeNode 11 72 13 [1,6,2,0,4,0,3,10,11,5] [12] [] t184683 = true := by
  decide +kernel
def t184682 : CertTree := (.advance 6 8 t208099)
theorem t184682_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,3,10,12,5] [] [] t184682 = true := by
  dsimp only [t184682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208099_ok]
  decide +kernel
def t184681 : CertTree := (.conflictDup 1 5 5 8)
theorem t184681_ok : checkTreeNode 11 72 13 [1,6,2,12,4,11,3,10,0,5] [] [] t184681 = true := by
  decide +kernel
def t184680 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184680_ok : checkTreeNode 11 72 13 [1,6,2,0,4,11,3,10,0,5] [12] [] t184680 = true := by
  decide +kernel
def t184679 : CertTree := (.branch false t208096 [(3,t208097),(5,t208098)])
theorem t184679_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,3,12,5,6] [] [] t184679 = true := by
  dsimp only [t184679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208096_ok,t208097_ok,t208098_ok]
  decide +kernel
def t184678 : CertTree := (.branch false t208093 [(3,t208094),(7,t208095)])
theorem t184678_ok : checkTreeNode 11 72 13 [1,7,2,0,4,12,3,0,5,6] [] [] t184678 = true := by
  dsimp only [t184678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208093_ok,t208094_ok,t208095_ok]
  decide +kernel
def t184677 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t184677_ok : checkTreeNode 11 72 13 [1,7,2,12,4,0,3,0,5,6] [] [] t184677 = true := by
  decide +kernel
def t184676 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t184676_ok : checkTreeNode 11 72 13 [1,7,2,0,4,0,3,0,5,6] [12] [] t184676 = true := by
  decide +kernel
def t152651 : CertTree := (.branch false t184689 [(3,t184690),(5,t184691),(7,t184692)])
theorem t152651_ok : checkTreeNode 11 72 12 [1,7,2,0,4,0,3,0,6,5] [] [] t152651 = true := by
  dsimp only [t152651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184689_ok,t184690_ok,t184691_ok,t184692_ok]
  decide +kernel
def t152650 : CertTree := (.branch false t184686 [(3,t184687),(5,t184688)])
theorem t152650_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,3,11,10,5] [] [] t152650 = true := by
  dsimp only [t152650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184686_ok,t184687_ok,t184688_ok]
  decide +kernel
def t152649 : CertTree := (.conflictDup 4 6 8 10)
theorem t152649_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,3,0,10,5] [] [] t152649 = true := by
  decide +kernel
def t152648 : CertTree := (.conflictDup 3 5 8 10)
theorem t152648_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,3,0,10,5] [] [] t152648 = true := by
  decide +kernel
def t152647 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t152647_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,3,0,10,5] [11] [] t152647 = true := by
  decide +kernel
def t152646 : CertTree := (.branch false t184683 [(3,t184684),(5,t184685)])
theorem t152646_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,3,10,11,5] [] [] t152646 = true := by
  dsimp only [t152646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184683_ok,t184684_ok,t184685_ok]
  decide +kernel
def t152645 : CertTree := (.branch false t184680 [(3,t184681),(8,t184682)])
theorem t152645_ok : checkTreeNode 11 72 12 [1,6,2,0,4,11,3,10,0,5] [] [] t152645 = true := by
  dsimp only [t152645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184680_ok,t184681_ok,t184682_ok]
  decide +kernel
def t152644 : CertTree := (.conflictDup 2 4 6 8)
theorem t152644_ok : checkTreeNode 11 72 12 [1,6,2,11,4,0,3,10,0,5] [] [] t152644 = true := by
  decide +kernel
def t152643 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152643_ok : checkTreeNode 11 72 12 [1,6,2,0,4,0,3,10,0,5] [11] [] t152643 = true := by
  decide +kernel
def t152642 : CertTree := (.branch false t184676 [(3,t184677),(5,t184678),(7,t184679)])
theorem t152642_ok : checkTreeNode 11 72 12 [1,7,2,0,4,0,3,0,5,6] [] [] t152642 = true := by
  dsimp only [t152642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184676_ok,t184677_ok,t184678_ok,t184679_ok]
  decide +kernel
def t114526 : CertTree := (.advance 8 10 t152651)
theorem t114526_ok : checkTreeNode 11 72 11 [1,7,2,0,4,0,3,0,6,5] [] [] t114526 = true := by
  dsimp only [t114526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152651_ok]
  decide +kernel
def t114525 : CertTree := (.branch false t152647 [(3,t152648),(5,t152649),(7,t152650)])
theorem t114525_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,3,0,10,5] [] [] t114525 = true := by
  dsimp only [t114525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152647_ok,t152648_ok,t152649_ok,t152650_ok]
  decide +kernel
def t114524 : CertTree := (.branch false t152643 [(3,t152644),(5,t152645),(8,t152646)])
theorem t114524_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,3,10,0,5] [] [] t114524 = true := by
  dsimp only [t114524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152643_ok,t152644_ok,t152645_ok,t152646_ok]
  decide +kernel
def t114523 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t114523_ok : checkTreeNode 11 72 11 [1,6,2,0,4,10,3,0,0,5] [] [] t114523 = true := by
  decide +kernel
def t114522 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114522_ok : checkTreeNode 11 72 11 [1,6,2,10,4,0,3,0,0,5] [] [] t114522 = true := by
  decide +kernel
def t114521 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t114521_ok : checkTreeNode 11 72 11 [1,6,2,0,4,0,3,0,0,5] [10] [] t114521 = true := by
  decide +kernel
def t114520 : CertTree := (.advance 8 10 t152642)
theorem t114520_ok : checkTreeNode 11 72 11 [1,7,2,0,4,0,3,0,5,6] [] [] t114520 = true := by
  dsimp only [t114520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152642_ok]
  decide +kernel
def t75761 : CertTree := (.conflictDup 4 7 7 9)
theorem t75761_ok : checkTreeNode 11 72 10 [1,0,2,0,8,4,3,9,6,5] [] [] t75761 = true := by
  decide +kernel
def t75760 : CertTree := (.conflictDup 2 4 8 10)
theorem t75760_ok : checkTreeNode 11 72 10 [1,0,2,9,8,4,3,0,6,5] [] [] t75760 = true := by
  decide +kernel
def t75759 : CertTree := (.conflictDup 1 3 8 10)
theorem t75759_ok : checkTreeNode 11 72 10 [1,9,2,0,8,4,3,0,6,5] [] [] t75759 = true := by
  decide +kernel
def t75758 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75758_ok : checkTreeNode 11 72 10 [1,0,2,0,8,4,3,0,6,5] [9] [] t75758 = true := by
  decide +kernel
def t75757 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75757_ok : checkTreeNode 11 72 10 [1,0,2,8,0,4,3,9,6,5] [] [] t75757 = true := by
  decide +kernel
def t75756 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75756_ok : checkTreeNode 11 72 10 [1,0,2,8,9,4,3,0,6,5] [] [] t75756 = true := by
  decide +kernel
def t75755 : CertTree := (.conflictDup 1 3 8 10)
theorem t75755_ok : checkTreeNode 11 72 10 [1,9,2,8,0,4,3,0,6,5] [] [] t75755 = true := by
  decide +kernel
def t75754 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75754_ok : checkTreeNode 11 72 10 [1,0,2,8,0,4,3,0,6,5] [9] [] t75754 = true := by
  decide +kernel
def t75753 : CertTree := (.conflictDup 4 6 6 8)
theorem t75753_ok : checkTreeNode 11 72 10 [1,0,2,0,8,4,3,9,5,6] [] [] t75753 = true := by
  decide +kernel
def t75752 : CertTree := (.conflictDup 2 4 8 10)
theorem t75752_ok : checkTreeNode 11 72 10 [1,0,2,9,8,4,3,0,5,6] [] [] t75752 = true := by
  decide +kernel
def t75751 : CertTree := (.conflictDup 1 3 8 10)
theorem t75751_ok : checkTreeNode 11 72 10 [1,9,2,0,8,4,3,0,5,6] [] [] t75751 = true := by
  decide +kernel
def t75750 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75750_ok : checkTreeNode 11 72 10 [1,0,2,0,8,4,3,0,5,6] [9] [] t75750 = true := by
  decide +kernel
def t75749 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75749_ok : checkTreeNode 11 72 10 [1,0,2,8,0,4,3,9,5,6] [] [] t75749 = true := by
  decide +kernel
def t75748 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75748_ok : checkTreeNode 11 72 10 [1,0,2,8,9,4,3,0,5,6] [] [] t75748 = true := by
  decide +kernel
def t75747 : CertTree := (.conflictDup 1 3 8 10)
theorem t75747_ok : checkTreeNode 11 72 10 [1,9,2,8,0,4,3,0,5,6] [] [] t75747 = true := by
  decide +kernel
def t75746 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75746_ok : checkTreeNode 11 72 10 [1,0,2,8,0,4,3,0,5,6] [9] [] t75746 = true := by
  decide +kernel
def t75745 : CertTree := (.advance 0 3 t114526)
theorem t75745_ok : checkTreeNode 11 72 10 [1,7,2,0,4,0,3,0,6,5] [] [] t75745 = true := by
  dsimp only [t75745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114526_ok]
  decide +kernel
def t75744 : CertTree := (.branch false t114521 [(3,t114522),(5,t114523),(7,t114524),(8,t114525)])
theorem t75744_ok : checkTreeNode 11 72 10 [1,6,2,0,4,0,3,0,0,5] [] [] t75744 = true := by
  dsimp only [t75744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114521_ok,t114522_ok,t114523_ok,t114524_ok,t114525_ok]
  decide +kernel
def t75743 : CertTree := (.advance 0 3 t114520)
theorem t75743_ok : checkTreeNode 11 72 10 [1,7,2,0,4,0,3,0,5,6] [] [] t75743 = true := by
  dsimp only [t75743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114520_ok]
  decide +kernel
def t75742 : CertTree := (.conflictDup 6 8 8 10)
theorem t75742_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,3,9,7,5] [] [] t75742 = true := by
  decide +kernel
def t75741 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75741_ok : checkTreeNode 11 72 10 [1,0,2,4,9,8,3,0,7,5] [] [] t75741 = true := by
  decide +kernel
def t75740 : CertTree := (.conflictDup 0 3 8 10)
theorem t75740_ok : checkTreeNode 11 72 10 [1,9,2,4,0,8,3,0,7,5] [] [] t75740 = true := by
  decide +kernel
def t75739 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75739_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,3,0,7,5] [9] [] t75739 = true := by
  decide +kernel
def t75738 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75738_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,3,9,8,5] [] [] t75738 = true := by
  decide +kernel
def t75737 : CertTree := (.conflictDup 3 5 8 10)
theorem t75737_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,3,0,8,5] [] [] t75737 = true := by
  decide +kernel
def t75736 : CertTree := (.conflictDup 0 2 5 7)
theorem t75736_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,3,0,8,5] [] [] t75736 = true := by
  decide +kernel
def t75735 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75735_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,3,0,8,5] [9] [] t75735 = true := by
  decide +kernel
def t42822 : CertTree := (.conflictDup 6 8 8 10)
theorem t42822_ok : checkTreeNode 11 72 9 [1,0,2,0,0,4,3,8,6,5] [] [] t42822 = true := by
  decide +kernel
def t42821 : CertTree := (.branch false t75758 [(1,t75759),(3,t75760),(7,t75761)])
theorem t42821_ok : checkTreeNode 11 72 9 [1,0,2,0,8,4,3,0,6,5] [] [] t42821 = true := by
  dsimp only [t42821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75758_ok,t75759_ok,t75760_ok,t75761_ok]
  decide +kernel
def t42820 : CertTree := (.branch false t75754 [(1,t75755),(4,t75756),(7,t75757)])
theorem t42820_ok : checkTreeNode 11 72 9 [1,0,2,8,0,4,3,0,6,5] [] [] t42820 = true := by
  dsimp only [t42820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75754_ok,t75755_ok,t75756_ok,t75757_ok]
  decide +kernel
def t42819 : CertTree := (.conflictDup 0 3 8 10)
theorem t42819_ok : checkTreeNode 11 72 9 [1,8,2,0,0,4,3,0,6,5] [] [] t42819 = true := by
  decide +kernel
def t42818 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t42818_ok : checkTreeNode 11 72 9 [1,0,2,0,0,4,3,0,6,5] [8] [] t42818 = true := by
  decide +kernel
def t42817 : CertTree := (.conflictDup 6 8 8 10)
theorem t42817_ok : checkTreeNode 11 72 9 [1,0,2,0,0,4,3,8,5,6] [] [] t42817 = true := by
  decide +kernel
def t42816 : CertTree := (.branch false t75750 [(1,t75751),(3,t75752),(7,t75753)])
theorem t42816_ok : checkTreeNode 11 72 9 [1,0,2,0,8,4,3,0,5,6] [] [] t42816 = true := by
  dsimp only [t42816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75750_ok,t75751_ok,t75752_ok,t75753_ok]
  decide +kernel
def t42815 : CertTree := (.branch false t75746 [(1,t75747),(4,t75748),(7,t75749)])
theorem t42815_ok : checkTreeNode 11 72 9 [1,0,2,8,0,4,3,0,5,6] [] [] t42815 = true := by
  dsimp only [t42815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75746_ok,t75747_ok,t75748_ok,t75749_ok]
  decide +kernel
def t42814 : CertTree := (.conflictDup 0 3 8 10)
theorem t42814_ok : checkTreeNode 11 72 9 [1,8,2,0,0,4,3,0,5,6] [] [] t42814 = true := by
  decide +kernel
def t42813 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t42813_ok : checkTreeNode 11 72 9 [1,0,2,0,0,4,3,0,5,6] [8] [] t42813 = true := by
  decide +kernel
def t42812 : CertTree := (.advance 1 3 t75745)
theorem t42812_ok : checkTreeNode 11 72 9 [1,7,2,0,4,0,3,0,6,5] [] [] t42812 = true := by
  dsimp only [t42812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75745_ok]
  decide +kernel
def t42811 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42811_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,3,8,7,5] [] [] t42811 = true := by
  decide +kernel
def t42810 : CertTree := (.conflictDup 3 5 8 10)
theorem t42810_ok : checkTreeNode 11 72 9 [1,0,2,8,4,6,3,0,7,5] [] [] t42810 = true := by
  decide +kernel
def t42809 : CertTree := (.conflictDup 0 2 5 7)
theorem t42809_ok : checkTreeNode 11 72 9 [1,8,2,0,4,6,3,0,7,5] [] [] t42809 = true := by
  decide +kernel
def t42808 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42808_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,3,0,7,5] [8] [] t42808 = true := by
  decide +kernel
def t42807 : CertTree := (.advance 0 3 t75744)
theorem t42807_ok : checkTreeNode 11 72 9 [1,6,2,0,4,0,3,0,0,5] [] [] t42807 = true := by
  dsimp only [t42807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75744_ok]
  decide +kernel
def t42806 : CertTree := (.advance 1 3 t75743)
theorem t42806_ok : checkTreeNode 11 72 9 [1,7,2,0,4,0,3,0,5,6] [] [] t42806 = true := by
  dsimp only [t42806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75743_ok]
  decide +kernel
def t42805 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t42805_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,3,8,7,5] [] [] t42805 = true := by
  decide +kernel
def t42804 : CertTree := (.branch false t75739 [(1,t75740),(4,t75741),(7,t75742)])
theorem t42804_ok : checkTreeNode 11 72 9 [1,0,2,4,0,8,3,0,7,5] [] [] t42804 = true := by
  dsimp only [t42804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75739_ok,t75740_ok,t75741_ok,t75742_ok]
  decide +kernel
def t42803 : CertTree := (.conflictDup 3 5 8 10)
theorem t42803_ok : checkTreeNode 11 72 9 [1,0,2,4,8,0,3,0,7,5] [] [] t42803 = true := by
  decide +kernel
def t42802 : CertTree := (.dual 5 [(1,p 0x54941c7962948),(3,p 0x1a294a)] [])
theorem t42802_ok : checkTreeNode 11 72 9 [1,8,2,4,0,0,3,0,7,5] [] [] t42802 = true := by
  decide +kernel
def t42801 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42801_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,3,0,7,5] [8] [] t42801 = true := by
  decide +kernel
def t42800 : CertTree := (.branch false t75735 [(1,t75736),(4,t75737),(7,t75738)])
theorem t42800_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,3,0,8,5] [] [] t42800 = true := by
  dsimp only [t42800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75735_ok,t75736_ok,t75737_ok,t75738_ok]
  decide +kernel
def t42799 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t42799_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,3,8,0,5] [] [] t42799 = true := by
  decide +kernel
def t42798 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t42798_ok : checkTreeNode 11 72 9 [1,0,2,4,8,7,3,0,0,5] [] [] t42798 = true := by
  decide +kernel
def t42797 : CertTree := (.conflictDup 1 3 5 7)
theorem t42797_ok : checkTreeNode 11 72 9 [1,8,2,4,0,7,3,0,0,5] [] [] t42797 = true := by
  decide +kernel
def t42796 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t42796_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,3,0,0,5] [8] [] t42796 = true := by
  decide +kernel
def t20559 : CertTree := (.branch false t42818 [(1,t42819),(3,t42820),(4,t42821),(7,t42822)])
theorem t20559_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,3,0,6,5] [] [] t20559 = true := by
  dsimp only [t20559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42818_ok,t42819_ok,t42820_ok,t42821_ok,t42822_ok]
  decide +kernel
def t20558 : CertTree := (.branch false t42813 [(1,t42814),(3,t42815),(4,t42816),(7,t42817)])
theorem t20558_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,3,0,5,6] [] [] t20558 = true := by
  dsimp only [t20558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42813_ok,t42814_ok,t42815_ok,t42816_ok,t42817_ok]
  decide +kernel
def t20557 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20557_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,3,7,6,5] [] [] t20557 = true := by
  decide +kernel
def t20556 : CertTree := (.conflictDup 4 6 8 10)
theorem t20556_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,3,0,6,5] [] [] t20556 = true := by
  decide +kernel
def t20555 : CertTree := (.conflictDup 3 5 8 10)
theorem t20555_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,3,0,6,5] [] [] t20555 = true := by
  decide +kernel
def t20554 : CertTree := (.advance 0 2 t42812)
theorem t20554_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,3,0,6,5] [] [] t20554 = true := by
  dsimp only [t20554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42812_ok]
  decide +kernel
def t20553 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20553_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,3,0,6,5] [7] [] t20553 = true := by
  decide +kernel
def t20552 : CertTree := (.branch false t42808 [(1,t42809),(3,t42810),(7,t42811)])
theorem t20552_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,3,0,7,5] [] [] t20552 = true := by
  dsimp only [t20552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42808_ok,t42809_ok,t42810_ok,t42811_ok]
  decide +kernel
def t20551 : CertTree := (.conflictDup 4 6 6 8)
theorem t20551_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,3,7,0,5] [] [] t20551 = true := by
  decide +kernel
def t20550 : CertTree := (.conflictDup 2 4 5 7)
theorem t20550_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,3,0,0,5] [] [] t20550 = true := by
  decide +kernel
def t20549 : CertTree := (.conflictDup 1 3 5 7)
theorem t20549_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,3,0,0,5] [] [] t20549 = true := by
  decide +kernel
def t20548 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20548_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,3,0,0,5] [7] [] t20548 = true := by
  decide +kernel
def t20547 : CertTree := (.advance 1 3 t42807)
theorem t20547_ok : checkTreeNode 11 72 8 [1,6,2,0,4,0,3,0,0,5] [] [] t20547 = true := by
  dsimp only [t20547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42807_ok]
  decide +kernel
def t20546 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20546_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,3,7,5,6] [] [] t20546 = true := by
  decide +kernel
def t20545 : CertTree := (.conflictDup 4 6 8 10)
theorem t20545_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,3,0,5,6] [] [] t20545 = true := by
  decide +kernel
def t20544 : CertTree := (.conflictDup 3 5 8 10)
theorem t20544_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,3,0,5,6] [] [] t20544 = true := by
  decide +kernel
def t20543 : CertTree := (.advance 0 2 t42806)
theorem t20543_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,3,0,5,6] [] [] t20543 = true := by
  dsimp only [t20543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42806_ok]
  decide +kernel
def t20542 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20542_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,3,0,5,6] [7] [] t20542 = true := by
  decide +kernel
def t20541 : CertTree := (.branch false t42801 [(1,t42802),(4,t42803),(5,t42804),(7,t42805)])
theorem t20541_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,3,0,7,5] [] [] t20541 = true := by
  dsimp only [t20541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42801_ok,t42802_ok,t42803_ok,t42804_ok,t42805_ok]
  decide +kernel
def t20540 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t20540_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,3,7,0,5] [] [] t20540 = true := by
  decide +kernel
def t20539 : CertTree := (.branch false t42796 [(1,t42797),(4,t42798),(7,t42799),(8,t42800)])
theorem t20539_ok : checkTreeNode 11 72 8 [1,0,2,4,0,7,3,0,0,5] [] [] t20539 = true := by
  dsimp only [t20539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42796_ok,t42797_ok,t42798_ok,t42799_ok,t42800_ok]
  decide +kernel
def t20538 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t20538_ok : checkTreeNode 11 72 8 [1,0,2,4,7,0,3,0,0,5] [] [] t20538 = true := by
  decide +kernel
def t20537 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20537_ok : checkTreeNode 11 72 8 [1,7,2,4,0,0,3,0,0,5] [] [] t20537 = true := by
  decide +kernel
def t20536 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t20536_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,3,0,0,5] [7] [] t20536 = true := by
  decide +kernel
def t7449 : CertTree := (.advance 5 7 t20559)
theorem t7449_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,0,6,5] [] [] t7449 = true := by
  dsimp only [t7449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20559_ok]
  decide +kernel
def t7448 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t7448_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,6,0,5] [] [] t7448 = true := by
  decide +kernel
def t7447 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x55121070e1882),(1428,p 0x4a52)] [])
theorem t7447_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,3,0,0,5] [] [] t7447 = true := by
  decide +kernel
def t7446 : CertTree := (.dual 9999 [(278,p 0xaaa520e29061e39481ca3122082),(833,p 0xaaa520e25061e39481ca3122082),(833,p 0x1521080e1882),(278,p 0x4a52)] [])
theorem t7446_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,3,0,0,5] [] [] t7446 = true := by
  decide +kernel
def t7445 : CertTree := (.conflictDup 0 2 5 7)
theorem t7445_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,3,0,0,5] [] [] t7445 = true := by
  decide +kernel
def t7444 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7444_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,0,0,5] [6] [] t7444 = true := by
  decide +kernel
def t7443 : CertTree := (.advance 5 7 t20558)
theorem t7443_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,0,5,6] [] [] t7443 = true := by
  dsimp only [t7443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20558_ok]
  decide +kernel
def t7442 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7442_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,6,5,0] [] [] t7442 = true := by
  decide +kernel
def t7441 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7441_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,3,0,5,0] [] [] t7441 = true := by
  decide +kernel
def t7440 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(2,p 0xa5281084)] [])
theorem t7440_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,3,0,5,0] [] [] t7440 = true := by
  decide +kernel
def t7439 : CertTree := (.conflictDup 0 2 5 7)
theorem t7439_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,3,0,5,0] [] [] t7439 = true := by
  decide +kernel
def t7438 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7438_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,3,0,5,0] [6] [] t7438 = true := by
  decide +kernel
def t7437 : CertTree := (.branch false t20553 [(1,t20554),(3,t20555),(5,t20556),(7,t20557)])
theorem t7437_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,0,6,5] [] [] t7437 = true := by
  dsimp only [t7437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20553_ok,t20554_ok,t20555_ok,t20556_ok,t20557_ok]
  decide +kernel
def t7436 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t7436_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,6,0,5] [] [] t7436 = true := by
  decide +kernel
def t7435 : CertTree := (.branch false t20548 [(1,t20549),(3,t20550),(7,t20551),(8,t20552)])
theorem t7435_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,3,0,0,5] [] [] t7435 = true := by
  dsimp only [t7435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20548_ok,t20549_ok,t20550_ok,t20551_ok,t20552_ok]
  decide +kernel
def t7434 : CertTree := (.dual 10000 [(312,p 0xaaa520e548314398818c3162882),(938,p 0xaaa520e3c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7434_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,3,0,0,5] [] [] t7434 = true := by
  decide +kernel
def t7433 : CertTree := (.advance 0 2 t20547)
theorem t7433_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,3,0,0,5] [] [] t7433 = true := by
  dsimp only [t7433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20547_ok]
  decide +kernel
def t7432 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t7432_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,0,0,5] [6] [] t7432 = true := by
  decide +kernel
def t7431 : CertTree := (.branch false t20542 [(1,t20543),(3,t20544),(5,t20545),(7,t20546)])
theorem t7431_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,0,5,6] [] [] t7431 = true := by
  dsimp only [t7431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20542_ok,t20543_ok,t20544_ok,t20545_ok,t20546_ok]
  decide +kernel
def t7430 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7430_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,6,5,0] [] [] t7430 = true := by
  decide +kernel
def t7429 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t7429_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,3,0,5,0] [] [] t7429 = true := by
  decide +kernel
def t7428 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7428_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,3,0,5,0] [] [] t7428 = true := by
  decide +kernel
def t7427 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7427_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,3,0,5,0] [] [] t7427 = true := by
  decide +kernel
def t7426 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7426_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,3,0,5,0] [6] [] t7426 = true := by
  decide +kernel
def t7425 : CertTree := (.branch false t20536 [(1,t20537),(4,t20538),(5,t20539),(7,t20540),(8,t20541)])
theorem t7425_ok : checkTreeNode 11 72 7 [1,0,2,4,0,0,3,0,0,5] [] [] t7425 = true := by
  dsimp only [t7425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20536_ok,t20537_ok,t20538_ok,t20539_ok,t20540_ok,t20541_ok]
  decide +kernel
def t2129 : CertTree := (.branch false t7444 [(1,t7445),(3,t7446),(4,t7447),(7,t7448),(8,t7449)])
theorem t2129_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,3,0,0,5] [] [] t2129 = true := by
  dsimp only [t2129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7444_ok,t7445_ok,t7446_ok,t7447_ok,t7448_ok,t7449_ok]
  decide +kernel
def t2128 : CertTree := (.branch false t7438 [(1,t7439),(3,t7440),(4,t7441),(7,t7442),(9,t7443)])
theorem t2128_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,3,0,5,0] [] [] t2128 = true := by
  dsimp only [t2128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7438_ok,t7439_ok,t7440_ok,t7441_ok,t7442_ok,t7443_ok]
  decide +kernel
def t2127 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2127_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,3,5,0,0] [] [] t2127 = true := by
  decide +kernel
def t2126 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2126_ok : checkTreeNode 11 72 6 [1,0,2,0,5,4,3,0,0,0] [] [] t2126 = true := by
  decide +kernel
def t2125 : CertTree := (.conflictDup 2 4 5 7)
theorem t2125_ok : checkTreeNode 11 72 6 [1,0,2,5,0,4,3,0,0,0] [] [] t2125 = true := by
  decide +kernel
def t2124 : CertTree := (.conflictDup 1 3 5 7)
theorem t2124_ok : checkTreeNode 11 72 6 [1,5,2,0,0,4,3,0,0,0] [] [] t2124 = true := by
  decide +kernel
def t2123 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t2123_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,3,0,0,0] [5] [] t2123 = true := by
  decide +kernel
def t2122 : CertTree := (.branch false t7432 [(1,t7433),(3,t7434),(5,t7435),(7,t7436),(8,t7437)])
theorem t2122_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,3,0,0,5] [] [] t2122 = true := by
  dsimp only [t2122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7432_ok,t7433_ok,t7434_ok,t7435_ok,t7436_ok,t7437_ok]
  decide +kernel
def t2121 : CertTree := (.branch false t7426 [(1,t7427),(3,t7428),(5,t7429),(7,t7430),(9,t7431)])
theorem t2121_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,3,0,5,0] [] [] t2121 = true := by
  dsimp only [t2121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7426_ok,t7427_ok,t7428_ok,t7429_ok,t7430_ok,t7431_ok]
  decide +kernel
def t2120 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t2120_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,3,5,0,0] [] [] t2120 = true := by
  decide +kernel
def t2119 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290610828f1c83122082),(1429,p 0xaaa890838910830e1882),(1428,p 0x2a4a52)] [])
theorem t2119_ok : checkTreeNode 11 72 6 [1,0,2,0,4,5,3,0,0,0] [] [] t2119 = true := by
  decide +kernel
def t2118 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2118_ok : checkTreeNode 11 72 6 [1,0,2,5,4,0,3,0,0,0] [] [] t2118 = true := by
  decide +kernel
def t2117 : CertTree := (.dual 10002 [(1667,p 0x2aaaa4a0e44731458a41842082102),(1666,p 0x5494a4318c),(3334,p 0x5294)] [])
theorem t2117_ok : checkTreeNode 11 72 6 [1,5,2,0,4,0,3,0,0,0] [] [] t2117 = true := by
  decide +kernel
def t2116 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2116_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,3,0,0,0] [5] [] t2116 = true := by
  decide +kernel
def t2115 : CertTree := (.advance 2 4 t7425)
theorem t2115_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,3,0,0,5] [] [] t2115 = true := by
  dsimp only [t2115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7425_ok]
  decide +kernel
def t2114 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t2114_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,3,0,5,0] [] [] t2114 = true := by
  decide +kernel
def t2113 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c89e314818a3122082),(834,p 0x2aa94940949c89a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2113_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,3,5,0,0] [] [] t2113 = true := by
  decide +kernel
def t2112 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2112_ok : checkTreeNode 11 72 6 [1,0,2,4,0,5,3,0,0,0] [] [] t2112 = true := by
  decide +kernel
def t2111 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2111_ok : checkTreeNode 11 72 6 [1,0,2,4,5,0,3,0,0,0] [] [] t2111 = true := by
  decide +kernel
def t2110 : CertTree := (.conflictDup 0 2 2 4)
theorem t2110_ok : checkTreeNode 11 72 6 [1,5,2,4,0,0,3,0,0,0] [] [] t2110 = true := by
  decide +kernel
def t2109 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a3162882),(2,p 0x55554a41c89e314814a3122082),(2,p 0xaaa52103cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2109_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,3,0,0,0] [5] [] t2109 = true := by
  decide +kernel
def t421 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t421_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,3,4,0,0] [] [] t421 = true := by
  decide +kernel
def t420 : CertTree := (.branch false t2123 [(1,t2124),(3,t2125),(4,t2126),(7,t2127),(8,t2128),(9,t2129)])
theorem t420_ok : checkTreeNode 11 72 5 [1,0,2,0,0,4,3,0,0,0] [] [] t420 = true := by
  dsimp only [t420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2123_ok,t2124_ok,t2125_ok,t2126_ok,t2127_ok,t2128_ok,t2129_ok]
  decide +kernel
def t419 : CertTree := (.branch false t2116 [(1,t2117),(3,t2118),(5,t2119),(7,t2120),(8,t2121),(9,t2122)])
theorem t419_ok : checkTreeNode 11 72 5 [1,0,2,0,4,0,3,0,0,0] [] [] t419 = true := by
  dsimp only [t419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2116_ok,t2117_ok,t2118_ok,t2119_ok,t2120_ok,t2121_ok,t2122_ok]
  decide +kernel
def t418 : CertTree := (.branch false t2109 [(1,t2110),(4,t2111),(5,t2112),(7,t2113),(8,t2114),(9,t2115)])
theorem t418_ok : checkTreeNode 11 72 5 [1,0,2,4,0,0,3,0,0,0] [] [] t418 = true := by
  dsimp only [t418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2109_ok,t2110_ok,t2111_ok,t2112_ok,t2113_ok,t2114_ok,t2115_ok]
  decide +kernel
end Pure11L72
