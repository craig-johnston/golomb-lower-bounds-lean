import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228939 : CertTree := (.conflictDup 1 4 7 10)
theorem t228939_ok : checkTreeNode 11 72 17 [1,7,4,10,13,6,9,16,2,3] [] [] t228939 = true := by
  decide +kernel
def t228938 : CertTree := (.dual 1 [] [])
theorem t228938_ok : checkTreeNode 11 72 17 [1,7,4,10,13,6,9,0,2,3] [16] [] t228938 = true := by
  decide +kernel
def t226647 : CertTree := (.branch false t228938 [(7,t228939)])
theorem t226647_ok : checkTreeNode 11 72 16 [1,7,4,10,13,6,9,0,2,3] [] [] t226647 = true := by
  dsimp only [t226647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228938_ok,t228939_ok]
  decide +kernel
def t226646 : CertTree := (.conflictDup 3 5 7 10)
theorem t226646_ok : checkTreeNode 11 72 16 [1,8,4,14,6,10,7,15,2,3] [11] [] t226646 = true := by
  decide +kernel
def t226645 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226645_ok : checkTreeNode 11 72 16 [1,8,4,14,6,10,7,0,2,3] [15,11] [] t226645 = true := by
  decide +kernel
def t226644 : CertTree := (.conflictDup 2 5 7 10)
theorem t226644_ok : checkTreeNode 11 72 16 [1,8,4,10,6,11,7,15,2,3] [] [] t226644 = true := by
  decide +kernel
def t226643 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t226643_ok : checkTreeNode 11 72 16 [1,8,4,10,6,11,7,0,2,3] [15] [] t226643 = true := by
  decide +kernel
def t222172 : CertTree := (.conflictDup 1 4 7 10)
theorem t222172_ok : checkTreeNode 11 72 15 [1,8,4,7,0,6,10,14,2,3] [] [] t222172 = true := by
  decide +kernel
def t222171 : CertTree := (.conflictDup 0 4 4 6)
theorem t222171_ok : checkTreeNode 11 72 15 [1,8,4,7,14,6,10,0,2,3] [] [] t222171 = true := by
  decide +kernel
def t222170 : CertTree := (.dual 5 [(1,p 0x2a4a0e3462902946)] [])
theorem t222170_ok : checkTreeNode 11 72 15 [1,8,4,7,0,6,10,0,2,3] [14] [] t222170 = true := by
  decide +kernel
def t222169 : CertTree := (.advance 5 7 t226647)
theorem t222169_ok : checkTreeNode 11 72 15 [1,7,4,10,13,6,9,0,2,3] [] [] t222169 = true := by
  dsimp only [t222169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226647_ok]
  decide +kernel
def t222168 : CertTree := (.conflictDup 5 7 7 9)
theorem t222168_ok : checkTreeNode 11 72 15 [1,7,4,9,0,6,10,14,2,3] [] [] t222168 = true := by
  decide +kernel
def t222167 : CertTree := (.conflictDup 1 4 4 6)
theorem t222167_ok : checkTreeNode 11 72 15 [1,7,4,9,14,6,10,0,2,3] [] [] t222167 = true := by
  decide +kernel
def t222166 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222166_ok : checkTreeNode 11 72 15 [1,7,4,9,0,6,10,0,2,3] [14] [] t222166 = true := by
  decide +kernel
def t222165 : CertTree := (.conflictDup 3 5 7 10)
theorem t222165_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,0,14,2,3] [] [] t222165 = true := by
  decide +kernel
def t222164 : CertTree := (.conflictDup 1 4 5 7)
theorem t222164_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,14,0,2,3] [] [] t222164 = true := by
  decide +kernel
def t222163 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t222163_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,0,0,2,3] [14] [] t222163 = true := by
  decide +kernel
def t222162 : CertTree := (.conflictDup 4 6 7 9)
theorem t222162_ok : checkTreeNode 11 72 15 [1,8,4,0,6,10,7,14,2,3] [11] [] t222162 = true := by
  decide +kernel
def t222161 : CertTree := (.branch false t226645 [(7,t226646)])
theorem t222161_ok : checkTreeNode 11 72 15 [1,8,4,14,6,10,7,0,2,3] [11] [] t222161 = true := by
  dsimp only [t222161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226645_ok,t226646_ok]
  decide +kernel
def t222160 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222160_ok : checkTreeNode 11 72 15 [1,8,4,0,6,10,7,0,2,3] [14,11] [] t222160 = true := by
  decide +kernel
def t222159 : CertTree := (.branch false t226643 [(7,t226644)])
theorem t222159_ok : checkTreeNode 11 72 15 [1,8,4,10,6,11,7,0,2,3] [] [] t222159 = true := by
  dsimp only [t222159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226643_ok,t226644_ok]
  decide +kernel
def t222158 : CertTree := (.conflictDup 2 4 7 10)
theorem t222158_ok : checkTreeNode 11 72 15 [1,7,4,14,6,10,9,13,2,3] [] [] t222158 = true := by
  decide +kernel
def t222157 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222157_ok : checkTreeNode 11 72 15 [1,7,4,0,6,10,9,13,2,3] [14] [] t222157 = true := by
  decide +kernel
def t211792 : CertTree := (.branch false t222170 [(4,t222171),(7,t222172)])
theorem t211792_ok : checkTreeNode 11 72 14 [1,8,4,7,0,6,10,0,2,3] [] [] t211792 = true := by
  dsimp only [t211792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222170_ok,t222171_ok,t222172_ok]
  decide +kernel
def t211791 : CertTree := (.conflictDup 5 7 7 9)
theorem t211791_ok : checkTreeNode 11 72 14 [1,7,4,0,10,6,9,13,2,3] [] [] t211791 = true := by
  decide +kernel
def t211790 : CertTree := (.conflictDup 0 4 4 7)
theorem t211790_ok : checkTreeNode 11 72 14 [1,7,4,13,10,6,9,0,2,3] [] [] t211790 = true := by
  decide +kernel
def t211789 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211789_ok : checkTreeNode 11 72 14 [1,7,4,0,10,6,9,0,2,3] [13] [] t211789 = true := by
  decide +kernel
def t211788 : CertTree := (.conflictDup 5 7 7 9)
theorem t211788_ok : checkTreeNode 11 72 14 [1,7,4,10,0,6,9,13,2,3] [] [] t211788 = true := by
  decide +kernel
def t211787 : CertTree := (.advance 2 4 t222169)
theorem t211787_ok : checkTreeNode 11 72 14 [1,7,4,10,13,6,9,0,2,3] [] [] t211787 = true := by
  dsimp only [t211787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222169_ok]
  decide +kernel
def t211786 : CertTree := (.dual 1 [(1,p 0x294a)] [])
theorem t211786_ok : checkTreeNode 11 72 14 [1,7,4,10,0,6,9,0,2,3] [13] [] t211786 = true := by
  decide +kernel
def t211785 : CertTree := (.conflictDup 4 6 7 9)
theorem t211785_ok : checkTreeNode 11 72 14 [1,7,4,0,9,6,10,13,2,3] [] [] t211785 = true := by
  decide +kernel
def t211784 : CertTree := (.conflictDup 0 4 4 7)
theorem t211784_ok : checkTreeNode 11 72 14 [1,7,4,13,9,6,10,0,2,3] [] [] t211784 = true := by
  decide +kernel
def t211783 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211783_ok : checkTreeNode 11 72 14 [1,7,4,0,9,6,10,0,2,3] [13] [] t211783 = true := by
  decide +kernel
def t211782 : CertTree := (.conflictDup 4 6 7 9)
theorem t211782_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,0,13,2,3] [] [] t211782 = true := by
  decide +kernel
def t211781 : CertTree := (.conflictDup 3 5 5 7)
theorem t211781_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,13,0,2,3] [] [] t211781 = true := by
  decide +kernel
def t211780 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211780_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,0,0,2,3] [13] [] t211780 = true := by
  decide +kernel
def t211779 : CertTree := (.branch false t222166 [(4,t222167),(7,t222168)])
theorem t211779_ok : checkTreeNode 11 72 14 [1,7,4,9,0,6,10,0,2,3] [] [] t211779 = true := by
  dsimp only [t211779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222166_ok,t222167_ok,t222168_ok]
  decide +kernel
def t211778 : CertTree := (.branch false t222163 [(6,t222164),(7,t222165)])
theorem t211778_ok : checkTreeNode 11 72 14 [1,7,4,9,10,6,0,0,2,3] [] [] t211778 = true := by
  dsimp only [t211778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222163_ok,t222164_ok,t222165_ok]
  decide +kernel
def t211777 : CertTree := (.branch false t222160 [(3,t222161),(7,t222162)])
theorem t211777_ok : checkTreeNode 11 72 14 [1,8,4,0,6,10,7,0,2,3] [11] [] t211777 = true := by
  dsimp only [t211777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222160_ok,t222161_ok,t222162_ok]
  decide +kernel
def t211776 : CertTree := (.advance 2 4 t222159)
theorem t211776_ok : checkTreeNode 11 72 14 [1,8,4,10,6,11,7,0,2,3] [] [] t211776 = true := by
  dsimp only [t211776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222159_ok]
  decide +kernel
def t211775 : CertTree := (.branch false t222157 [(3,t222158)])
theorem t211775_ok : checkTreeNode 11 72 14 [1,7,4,0,6,10,9,13,2,3] [] [] t211775 = true := by
  dsimp only [t211775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222157_ok,t222158_ok]
  decide +kernel
def t211774 : CertTree := (.conflictDup 3 5 5 7)
theorem t211774_ok : checkTreeNode 11 72 14 [1,7,4,13,6,10,9,0,2,3] [] [] t211774 = true := by
  decide +kernel
def t211773 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t211773_ok : checkTreeNode 11 72 14 [1,7,4,0,6,10,9,0,2,3] [13] [] t211773 = true := by
  decide +kernel
def t211772 : CertTree := (.conflictDup 1 5 6 10)
theorem t211772_ok : checkTreeNode 11 72 14 [1,7,4,10,6,0,9,13,2,3] [] [] t211772 = true := by
  decide +kernel
def t211771 : CertTree := (.conflictDup 0 4 5 7)
theorem t211771_ok : checkTreeNode 11 72 14 [1,7,4,10,6,13,9,0,2,3] [] [] t211771 = true := by
  decide +kernel
def t211770 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211770_ok : checkTreeNode 11 72 14 [1,7,4,10,6,0,9,0,2,3] [13] [] t211770 = true := by
  decide +kernel
def t211769 : CertTree := (.conflictDup 4 6 7 9)
theorem t211769_ok : checkTreeNode 11 72 14 [1,7,4,0,6,9,10,13,2,3] [] [] t211769 = true := by
  decide +kernel
def t211768 : CertTree := (.conflictDup 3 5 5 7)
theorem t211768_ok : checkTreeNode 11 72 14 [1,7,4,13,6,9,10,0,2,3] [] [] t211768 = true := by
  decide +kernel
def t211767 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211767_ok : checkTreeNode 11 72 14 [1,7,4,0,6,9,10,0,2,3] [13] [] t211767 = true := by
  decide +kernel
def t191242 : CertTree := (.conflictDup 3 5 6 9)
theorem t191242_ok : checkTreeNode 11 72 13 [1,0,4,7,12,6,9,8,2,3] [] [] t191242 = true := by
  decide +kernel
def t191241 : CertTree := (.conflictDup 0 2 7 10)
theorem t191241_ok : checkTreeNode 11 72 13 [1,12,4,7,0,6,9,8,2,3] [] [] t191241 = true := by
  decide +kernel
def t191240 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191240_ok : checkTreeNode 11 72 13 [1,0,4,7,0,6,9,8,2,3] [12] [] t191240 = true := by
  decide +kernel
def t191239 : CertTree := (.conflictDup 3 6 6 9)
theorem t191239_ok : checkTreeNode 11 72 13 [1,0,4,7,9,6,12,8,2,3] [] [] t191239 = true := by
  decide +kernel
def t191238 : CertTree := (.conflictDup 0 2 7 10)
theorem t191238_ok : checkTreeNode 11 72 13 [1,12,4,7,9,6,0,8,2,3] [] [] t191238 = true := by
  decide +kernel
def t191237 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191237_ok : checkTreeNode 11 72 13 [1,0,4,7,9,6,0,8,2,3] [12] [] t191237 = true := by
  decide +kernel
def t191236 : CertTree := (.advance 0 3 t211792)
theorem t191236_ok : checkTreeNode 11 72 13 [1,8,4,7,0,6,10,0,2,3] [] [] t191236 = true := by
  dsimp only [t191236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211792_ok]
  decide +kernel
def t191235 : CertTree := (.branch false t211789 [(3,t211790),(7,t211791)])
theorem t191235_ok : checkTreeNode 11 72 13 [1,7,4,0,10,6,9,0,2,3] [] [] t191235 = true := by
  dsimp only [t191235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211789_ok,t211790_ok,t211791_ok]
  decide +kernel
def t191234 : CertTree := (.branch false t211786 [(4,t211787),(7,t211788)])
theorem t191234_ok : checkTreeNode 11 72 13 [1,7,4,10,0,6,9,0,2,3] [] [] t191234 = true := by
  dsimp only [t191234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211786_ok,t211787_ok,t211788_ok]
  decide +kernel
def t191233 : CertTree := (.branch false t211783 [(3,t211784),(7,t211785)])
theorem t191233_ok : checkTreeNode 11 72 13 [1,7,4,0,9,6,10,0,2,3] [] [] t191233 = true := by
  dsimp only [t191233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211783_ok,t211784_ok,t211785_ok]
  decide +kernel
def t191232 : CertTree := (.branch false t211780 [(6,t211781),(7,t211782)])
theorem t191232_ok : checkTreeNode 11 72 13 [1,7,4,10,9,6,0,0,2,3] [] [] t191232 = true := by
  dsimp only [t191232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211780_ok,t211781_ok,t211782_ok]
  decide +kernel
def t191231 : CertTree := (.advance 2 4 t211779)
theorem t191231_ok : checkTreeNode 11 72 13 [1,7,4,9,0,6,10,0,2,3] [] [] t191231 = true := by
  dsimp only [t191231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211779_ok]
  decide +kernel
def t191230 : CertTree := (.advance 2 4 t211778)
theorem t191230_ok : checkTreeNode 11 72 13 [1,7,4,9,10,6,0,0,2,3] [] [] t191230 = true := by
  dsimp only [t191230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211778_ok]
  decide +kernel
def t191229 : CertTree := (.advance 0 3 t211777)
theorem t191229_ok : checkTreeNode 11 72 13 [1,8,4,0,6,10,7,0,2,3] [11] [] t191229 = true := by
  dsimp only [t191229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211777_ok]
  decide +kernel
def t191228 : CertTree := (.advance 0 3 t211776)
theorem t191228_ok : checkTreeNode 11 72 13 [1,8,4,10,6,11,7,0,2,3] [] [] t191228 = true := by
  dsimp only [t191228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211776_ok]
  decide +kernel
def t191227 : CertTree := (.branch false t211773 [(3,t211774),(7,t211775)])
theorem t191227_ok : checkTreeNode 11 72 13 [1,7,4,0,6,10,9,0,2,3] [] [] t191227 = true := by
  dsimp only [t191227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211773_ok,t211774_ok,t211775_ok]
  decide +kernel
def t191226 : CertTree := (.branch false t211770 [(5,t211771),(7,t211772)])
theorem t191226_ok : checkTreeNode 11 72 13 [1,7,4,10,6,0,9,0,2,3] [] [] t191226 = true := by
  dsimp only [t191226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211770_ok,t211771_ok,t211772_ok]
  decide +kernel
def t191225 : CertTree := (.branch false t211767 [(3,t211768),(7,t211769)])
theorem t191225_ok : checkTreeNode 11 72 13 [1,7,4,0,6,9,10,0,2,3] [] [] t191225 = true := by
  dsimp only [t191225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211767_ok,t211768_ok,t211769_ok]
  decide +kernel
def t161730 : CertTree := (.conflictDup 3 5 6 9)
theorem t161730_ok : checkTreeNode 11 72 12 [1,0,4,11,8,6,10,7,2,3] [] [] t161730 = true := by
  decide +kernel
def t161729 : CertTree := (.conflictDup 0 2 7 10)
theorem t161729_ok : checkTreeNode 11 72 12 [1,11,4,0,8,6,10,7,2,3] [] [] t161729 = true := by
  decide +kernel
def t161728 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161728_ok : checkTreeNode 11 72 12 [1,0,4,0,8,6,10,7,2,3] [11] [] t161728 = true := by
  decide +kernel
def t161727 : CertTree := (.branch false t191240 [(1,t191241),(4,t191242)])
theorem t161727_ok : checkTreeNode 11 72 12 [1,0,4,7,0,6,9,8,2,3] [] [] t161727 = true := by
  dsimp only [t161727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191240_ok,t191241_ok,t191242_ok]
  decide +kernel
def t161726 : CertTree := (.branch false t191237 [(1,t191238),(6,t191239)])
theorem t161726_ok : checkTreeNode 11 72 12 [1,0,4,7,9,6,0,8,2,3] [] [] t161726 = true := by
  dsimp only [t161726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191237_ok,t191238_ok,t191239_ok]
  decide +kernel
def t161725 : CertTree := (.advance 1 3 t191236)
theorem t161725_ok : checkTreeNode 11 72 12 [1,8,4,7,0,6,10,0,2,3] [] [] t161725 = true := by
  dsimp only [t161725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191236_ok]
  decide +kernel
def t161724 : CertTree := (.advance 0 3 t191235)
theorem t161724_ok : checkTreeNode 11 72 12 [1,7,4,0,10,6,9,0,2,3] [] [] t161724 = true := by
  dsimp only [t161724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191235_ok]
  decide +kernel
def t161723 : CertTree := (.advance 0 3 t191234)
theorem t161723_ok : checkTreeNode 11 72 12 [1,7,4,10,0,6,9,0,2,3] [] [] t161723 = true := by
  dsimp only [t161723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191234_ok]
  decide +kernel
def t161722 : CertTree := (.advance 0 3 t191233)
theorem t161722_ok : checkTreeNode 11 72 12 [1,7,4,0,9,6,10,0,2,3] [] [] t161722 = true := by
  dsimp only [t161722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191233_ok]
  decide +kernel
def t161721 : CertTree := (.advance 0 3 t191232)
theorem t161721_ok : checkTreeNode 11 72 12 [1,7,4,10,9,6,0,0,2,3] [] [] t161721 = true := by
  dsimp only [t161721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191232_ok]
  decide +kernel
def t161720 : CertTree := (.advance 0 3 t191231)
theorem t161720_ok : checkTreeNode 11 72 12 [1,7,4,9,0,6,10,0,2,3] [] [] t161720 = true := by
  dsimp only [t161720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191231_ok]
  decide +kernel
def t161719 : CertTree := (.advance 0 3 t191230)
theorem t161719_ok : checkTreeNode 11 72 12 [1,7,4,9,10,6,0,0,2,3] [] [] t161719 = true := by
  dsimp only [t161719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191230_ok]
  decide +kernel
def t161718 : CertTree := (.conflictDup 3 5 6 9)
theorem t161718_ok : checkTreeNode 11 72 12 [1,0,4,11,6,10,8,7,2,3] [] [] t161718 = true := by
  decide +kernel
def t161717 : CertTree := (.conflictDup 0 2 7 10)
theorem t161717_ok : checkTreeNode 11 72 12 [1,11,4,0,6,10,8,7,2,3] [] [] t161717 = true := by
  decide +kernel
def t161716 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161716_ok : checkTreeNode 11 72 12 [1,0,4,0,6,10,8,7,2,3] [11] [] t161716 = true := by
  decide +kernel
def t161715 : CertTree := (.conflictDup 3 5 6 8)
theorem t161715_ok : checkTreeNode 11 72 12 [1,0,4,11,6,8,10,7,2,3] [] [] t161715 = true := by
  decide +kernel
def t161714 : CertTree := (.conflictDup 0 2 7 10)
theorem t161714_ok : checkTreeNode 11 72 12 [1,11,4,0,6,8,10,7,2,3] [] [] t161714 = true := by
  decide +kernel
def t161713 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161713_ok : checkTreeNode 11 72 12 [1,0,4,0,6,8,10,7,2,3] [11] [] t161713 = true := by
  decide +kernel
def t161712 : CertTree := (.conflictDup 4 6 7 10)
theorem t161712_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,7,11,2,3] [] [] t161712 = true := by
  decide +kernel
def t161711 : CertTree := (.conflictDup 3 5 5 7)
theorem t161711_ok : checkTreeNode 11 72 12 [1,8,4,11,6,10,7,0,2,3] [] [] t161711 = true := by
  decide +kernel
def t161710 : CertTree := (.advance 1 3 t191229)
theorem t161710_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,7,0,2,3] [11] [] t161710 = true := by
  dsimp only [t161710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191229_ok]
  decide +kernel
def t161709 : CertTree := (.conflictDup 3 5 7 10)
theorem t161709_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,7,11,2,3] [] [] t161709 = true := by
  decide +kernel
def t161708 : CertTree := (.advance 1 3 t191228)
theorem t161708_ok : checkTreeNode 11 72 12 [1,8,4,10,6,11,7,0,2,3] [] [] t161708 = true := by
  dsimp only [t161708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191228_ok]
  decide +kernel
def t161707 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161707_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,7,0,2,3] [11] [] t161707 = true := by
  decide +kernel
def t161706 : CertTree := (.advance 0 3 t191227)
theorem t161706_ok : checkTreeNode 11 72 12 [1,7,4,0,6,10,9,0,2,3] [] [] t161706 = true := by
  dsimp only [t161706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191227_ok]
  decide +kernel
def t161705 : CertTree := (.advance 0 3 t191226)
theorem t161705_ok : checkTreeNode 11 72 12 [1,7,4,10,6,0,9,0,2,3] [] [] t161705 = true := by
  dsimp only [t161705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191226_ok]
  decide +kernel
def t161704 : CertTree := (.advance 0 3 t191225)
theorem t161704_ok : checkTreeNode 11 72 12 [1,7,4,0,6,9,10,0,2,3] [] [] t161704 = true := by
  dsimp only [t161704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191225_ok]
  decide +kernel
def t125454 : CertTree := (.branch false t161728 [(1,t161729),(3,t161730)])
theorem t125454_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,10,7,2,3] [] [] t125454 = true := by
  dsimp only [t125454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161728_ok,t161729_ok,t161730_ok]
  decide +kernel
def t125453 : CertTree := (.conflictDup 2 4 4 6)
theorem t125453_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,0,7,2,3] [] [] t125453 = true := by
  decide +kernel
def t125452 : CertTree := (.conflictDup 1 3 4 6)
theorem t125452_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,0,7,2,3] [] [] t125452 = true := by
  decide +kernel
def t125451 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t125451_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,0,7,2,3] [10] [] t125451 = true := by
  decide +kernel
def t125450 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125450_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,7,10,2,3] [9] [] t125450 = true := by
  decide +kernel
def t125449 : CertTree := (.conflictDup 2 4 4 6)
theorem t125449_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,7,0,2,3] [9] [] t125449 = true := by
  decide +kernel
def t125448 : CertTree := (.conflictDup 1 3 4 6)
theorem t125448_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,7,0,2,3] [9] [] t125448 = true := by
  decide +kernel
def t125447 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125447_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,7,0,2,3] [10,9] [] t125447 = true := by
  decide +kernel
def t125446 : CertTree := (.conflictDup 3 5 6 9)
theorem t125446_ok : checkTreeNode 11 72 11 [1,0,4,8,10,6,7,9,2,3] [] [] t125446 = true := by
  decide +kernel
def t125445 : CertTree := (.conflictDup 1 3 7 10)
theorem t125445_ok : checkTreeNode 11 72 11 [1,10,4,8,0,6,7,9,2,3] [] [] t125445 = true := by
  decide +kernel
def t125444 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125444_ok : checkTreeNode 11 72 11 [1,0,4,8,0,6,7,9,2,3] [10] [] t125444 = true := by
  decide +kernel
def t125443 : CertTree := (.conflictDup 4 6 7 10)
theorem t125443_ok : checkTreeNode 11 72 11 [1,0,4,8,9,6,7,10,2,3] [] [] t125443 = true := by
  decide +kernel
def t125442 : CertTree := (.conflictDup 1 4 4 7)
theorem t125442_ok : checkTreeNode 11 72 11 [1,10,4,8,9,6,7,0,2,3] [] [] t125442 = true := by
  decide +kernel
def t125441 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125441_ok : checkTreeNode 11 72 11 [1,0,4,8,9,6,7,0,2,3] [10] [] t125441 = true := by
  decide +kernel
def t125440 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125440_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,8,10,2,3] [9] [] t125440 = true := by
  decide +kernel
def t125439 : CertTree := (.conflictDup 2 4 5 7)
theorem t125439_ok : checkTreeNode 11 72 11 [1,0,4,10,7,6,8,0,2,3] [9] [] t125439 = true := by
  decide +kernel
def t125438 : CertTree := (.conflictDup 1 3 5 7)
theorem t125438_ok : checkTreeNode 11 72 11 [1,10,4,0,7,6,8,0,2,3] [9] [] t125438 = true := by
  decide +kernel
def t125437 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t125437_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,8,0,2,3] [10,9] [] t125437 = true := by
  decide +kernel
def t125436 : CertTree := (.conflictDup 3 6 6 9)
theorem t125436_ok : checkTreeNode 11 72 11 [1,0,4,8,7,6,10,9,2,3] [] [] t125436 = true := by
  decide +kernel
def t125435 : CertTree := (.conflictDup 1 3 7 10)
theorem t125435_ok : checkTreeNode 11 72 11 [1,10,4,8,7,6,0,9,2,3] [] [] t125435 = true := by
  decide +kernel
def t125434 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t125434_ok : checkTreeNode 11 72 11 [1,0,4,8,7,6,0,9,2,3] [10] [] t125434 = true := by
  decide +kernel
def t125433 : CertTree := (.advance 2 4 t161727)
theorem t125433_ok : checkTreeNode 11 72 11 [1,0,4,7,0,6,9,8,2,3] [] [] t125433 = true := by
  dsimp only [t125433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161727_ok]
  decide +kernel
def t125432 : CertTree := (.advance 2 4 t161726)
theorem t125432_ok : checkTreeNode 11 72 11 [1,0,4,7,9,6,0,8,2,3] [] [] t125432 = true := by
  dsimp only [t125432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161726_ok]
  decide +kernel
def t125431 : CertTree := (.conflictDup 4 6 7 10)
theorem t125431_ok : checkTreeNode 11 72 11 [1,0,4,7,9,6,8,10,2,3] [] [] t125431 = true := by
  decide +kernel
def t125430 : CertTree := (.conflictDup 1 3 5 7)
theorem t125430_ok : checkTreeNode 11 72 11 [1,10,4,7,9,6,8,0,2,3] [] [] t125430 = true := by
  decide +kernel
def t125429 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125429_ok : checkTreeNode 11 72 11 [1,0,4,7,9,6,8,0,2,3] [10] [] t125429 = true := by
  decide +kernel
def t125428 : CertTree := (.conflictDup 1 3 7 9)
theorem t125428_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,0,10,2,3] [] [] t125428 = true := by
  decide +kernel
def t125427 : CertTree := (.advance 2 4 t161725)
theorem t125427_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,10,0,2,3] [] [] t125427 = true := by
  dsimp only [t125427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161725_ok]
  decide +kernel
def t125426 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t125426_ok : checkTreeNode 11 72 11 [1,8,4,7,10,6,0,0,2,3] [] [] t125426 = true := by
  decide +kernel
def t125425 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t125425_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,0,0,2,3] [10] [] t125425 = true := by
  decide +kernel
def t125424 : CertTree := (.conflictDup 5 7 7 10)
theorem t125424_ok : checkTreeNode 11 72 11 [1,7,4,0,0,6,9,10,2,3] [] [] t125424 = true := by
  decide +kernel
def t125423 : CertTree := (.advance 1 3 t161724)
theorem t125423_ok : checkTreeNode 11 72 11 [1,7,4,0,10,6,9,0,2,3] [] [] t125423 = true := by
  dsimp only [t125423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161724_ok]
  decide +kernel
def t125422 : CertTree := (.advance 1 3 t161723)
theorem t125422_ok : checkTreeNode 11 72 11 [1,7,4,10,0,6,9,0,2,3] [] [] t125422 = true := by
  dsimp only [t125422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161723_ok]
  decide +kernel
def t125421 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t125421_ok : checkTreeNode 11 72 11 [1,7,4,0,0,6,9,0,2,3] [10] [] t125421 = true := by
  decide +kernel
def t125420 : CertTree := (.conflictDup 4 6 7 10)
theorem t125420_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,0,10,2,3] [] [] t125420 = true := by
  decide +kernel
def t125419 : CertTree := (.advance 1 3 t161722)
theorem t125419_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,10,0,2,3] [] [] t125419 = true := by
  dsimp only [t125419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161722_ok]
  decide +kernel
def t125418 : CertTree := (.advance 1 3 t161721)
theorem t125418_ok : checkTreeNode 11 72 11 [1,7,4,10,9,6,0,0,2,3] [] [] t125418 = true := by
  dsimp only [t125418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161721_ok]
  decide +kernel
def t125417 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125417_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,0,0,2,3] [10] [] t125417 = true := by
  decide +kernel
def t125416 : CertTree := (.conflictDup 0 3 7 9)
theorem t125416_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,0,10,2,3] [] [] t125416 = true := by
  decide +kernel
def t125415 : CertTree := (.advance 1 3 t161720)
theorem t125415_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,10,0,2,3] [] [] t125415 = true := by
  dsimp only [t125415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161720_ok]
  decide +kernel
def t125414 : CertTree := (.advance 1 3 t161719)
theorem t125414_ok : checkTreeNode 11 72 11 [1,7,4,9,10,6,0,0,2,3] [] [] t125414 = true := by
  dsimp only [t125414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161719_ok]
  decide +kernel
def t125413 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t125413_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,0,0,2,3] [10] [] t125413 = true := by
  decide +kernel
def t125412 : CertTree := (.branch false t161716 [(1,t161717),(3,t161718)])
theorem t125412_ok : checkTreeNode 11 72 11 [1,0,4,0,6,10,8,7,2,3] [] [] t125412 = true := by
  dsimp only [t125412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161716_ok,t161717_ok,t161718_ok]
  decide +kernel
def t125411 : CertTree := (.conflictDup 2 5 6 10)
theorem t125411_ok : checkTreeNode 11 72 11 [1,0,4,10,6,0,8,7,2,3] [] [] t125411 = true := by
  decide +kernel
def t125410 : CertTree := (.conflictDup 0 3 6 8)
theorem t125410_ok : checkTreeNode 11 72 11 [1,10,4,0,6,0,8,7,2,3] [] [] t125410 = true := by
  decide +kernel
def t125409 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t125409_ok : checkTreeNode 11 72 11 [1,0,4,0,6,0,8,7,2,3] [10] [] t125409 = true := by
  decide +kernel
def t125408 : CertTree := (.branch false t161713 [(1,t161714),(3,t161715)])
theorem t125408_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,10,7,2,3] [] [] t125408 = true := by
  dsimp only [t125408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161713_ok,t161714_ok,t161715_ok]
  decide +kernel
def t125407 : CertTree := (.conflictDup 2 4 4 6)
theorem t125407_ok : checkTreeNode 11 72 11 [1,0,4,10,6,8,0,7,2,3] [] [] t125407 = true := by
  decide +kernel
def t125406 : CertTree := (.conflictDup 1 3 4 6)
theorem t125406_ok : checkTreeNode 11 72 11 [1,10,4,0,6,8,0,7,2,3] [] [] t125406 = true := by
  decide +kernel
def t125405 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t125405_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,0,7,2,3] [10] [] t125405 = true := by
  decide +kernel
def t125404 : CertTree := (.conflictDup 4 6 7 10)
theorem t125404_ok : checkTreeNode 11 72 11 [1,0,4,8,6,9,7,10,2,3] [] [] t125404 = true := by
  decide +kernel
def t125403 : CertTree := (.conflictDup 1 4 4 7)
theorem t125403_ok : checkTreeNode 11 72 11 [1,10,4,8,6,9,7,0,2,3] [] [] t125403 = true := by
  decide +kernel
def t125402 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125402_ok : checkTreeNode 11 72 11 [1,0,4,8,6,9,7,0,2,3] [10] [] t125402 = true := by
  decide +kernel
def t125401 : CertTree := (.conflictDup 1 3 7 9)
theorem t125401_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,7,10,2,3] [] [] t125401 = true := by
  decide +kernel
def t125400 : CertTree := (.branch false t161710 [(3,t161711),(7,t161712)])
theorem t125400_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,7,0,2,3] [] [] t125400 = true := by
  dsimp only [t125400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161710_ok,t161711_ok,t161712_ok]
  decide +kernel
def t125399 : CertTree := (.branch false t161707 [(5,t161708),(7,t161709)])
theorem t125399_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,7,0,2,3] [] [] t125399 = true := by
  dsimp only [t125399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161707_ok,t161708_ok,t161709_ok]
  decide +kernel
def t125398 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t125398_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,7,0,2,3] [10] [] t125398 = true := by
  decide +kernel
def t125397 : CertTree := (.conflictDup 2 4 7 10)
theorem t125397_ok : checkTreeNode 11 72 11 [1,0,4,10,6,7,8,9,2,3] [] [] t125397 = true := by
  decide +kernel
def t125396 : CertTree := (.conflictDup 1 3 7 10)
theorem t125396_ok : checkTreeNode 11 72 11 [1,10,4,0,6,7,8,9,2,3] [] [] t125396 = true := by
  decide +kernel
def t125395 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125395_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,8,9,2,3] [10] [] t125395 = true := by
  decide +kernel
def t125394 : CertTree := (.conflictDup 2 4 7 9)
theorem t125394_ok : checkTreeNode 11 72 11 [1,0,4,8,6,7,9,10,2,3] [] [] t125394 = true := by
  decide +kernel
def t125393 : CertTree := (.conflictDup 1 4 4 7)
theorem t125393_ok : checkTreeNode 11 72 11 [1,10,4,8,6,7,9,0,2,3] [] [] t125393 = true := by
  decide +kernel
def t125392 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125392_ok : checkTreeNode 11 72 11 [1,0,4,8,6,7,9,0,2,3] [10] [] t125392 = true := by
  decide +kernel
def t125391 : CertTree := (.conflictDup 0 3 7 9)
theorem t125391_ok : checkTreeNode 11 72 11 [1,7,4,0,6,0,9,10,2,3] [] [] t125391 = true := by
  decide +kernel
def t125390 : CertTree := (.advance 1 3 t161706)
theorem t125390_ok : checkTreeNode 11 72 11 [1,7,4,0,6,10,9,0,2,3] [] [] t125390 = true := by
  dsimp only [t125390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161706_ok]
  decide +kernel
def t125389 : CertTree := (.advance 1 3 t161705)
theorem t125389_ok : checkTreeNode 11 72 11 [1,7,4,10,6,0,9,0,2,3] [] [] t125389 = true := by
  dsimp only [t125389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161705_ok]
  decide +kernel
def t125388 : CertTree := (.dual 16 [(1,p 0x2a520e3c731468a41842082102),(2,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t125388_ok : checkTreeNode 11 72 11 [1,7,4,0,6,0,9,0,2,3] [10] [] t125388 = true := by
  decide +kernel
def t125387 : CertTree := (.conflictDup 4 6 7 10)
theorem t125387_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,0,10,2,3] [] [] t125387 = true := by
  decide +kernel
def t125386 : CertTree := (.advance 1 3 t161704)
theorem t125386_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,10,0,2,3] [] [] t125386 = true := by
  dsimp only [t125386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161704_ok]
  decide +kernel
def t125385 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t125385_ok : checkTreeNode 11 72 11 [1,7,4,10,6,9,0,0,2,3] [] [] t125385 = true := by
  decide +kernel
def t125384 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125384_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,0,0,2,3] [10] [] t125384 = true := by
  decide +kernel
def t86525 : CertTree := (.branch false t125451 [(1,t125452),(3,t125453),(6,t125454)])
theorem t86525_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,0,7,2,3] [] [] t86525 = true := by
  dsimp only [t86525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125451_ok,t125452_ok,t125453_ok,t125454_ok]
  decide +kernel
def t86524 : CertTree := (.conflictDup 4 6 7 10)
theorem t86524_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,7,9,2,3] [] [] t86524 = true := by
  decide +kernel
def t86523 : CertTree := (.conflictDup 2 4 5 7)
theorem t86523_ok : checkTreeNode 11 72 10 [1,0,4,9,8,6,7,0,2,3] [] [] t86523 = true := by
  decide +kernel
def t86522 : CertTree := (.conflictDup 1 3 5 7)
theorem t86522_ok : checkTreeNode 11 72 10 [1,9,4,0,8,6,7,0,2,3] [] [] t86522 = true := by
  decide +kernel
def t86521 : CertTree := (.branch false t125447 [(1,t125448),(3,t125449),(7,t125450)])
theorem t86521_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,7,0,2,3] [9] [] t86521 = true := by
  dsimp only [t86521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125447_ok,t125448_ok,t125449_ok,t125450_ok]
  decide +kernel
def t86520 : CertTree := (.branch false t125444 [(1,t125445),(4,t125446)])
theorem t86520_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,7,9,2,3] [] [] t86520 = true := by
  dsimp only [t86520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125444_ok,t125445_ok,t125446_ok]
  decide +kernel
def t86519 : CertTree := (.branch false t125441 [(1,t125442),(7,t125443)])
theorem t86519_ok : checkTreeNode 11 72 10 [1,0,4,8,9,6,7,0,2,3] [] [] t86519 = true := by
  dsimp only [t86519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125441_ok,t125442_ok,t125443_ok]
  decide +kernel
def t86518 : CertTree := (.conflictDup 1 3 5 7)
theorem t86518_ok : checkTreeNode 11 72 10 [1,9,4,8,0,6,7,0,2,3] [] [] t86518 = true := by
  decide +kernel
def t86517 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t86517_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,7,0,2,3] [9] [] t86517 = true := by
  decide +kernel
def t86516 : CertTree := (.conflictDup 5 7 7 10)
theorem t86516_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,8,9,2,3] [] [] t86516 = true := by
  decide +kernel
def t86515 : CertTree := (.conflictDup 2 4 4 6)
theorem t86515_ok : checkTreeNode 11 72 10 [1,0,4,9,7,6,8,0,2,3] [] [] t86515 = true := by
  decide +kernel
def t86514 : CertTree := (.conflictDup 0 3 5 7)
theorem t86514_ok : checkTreeNode 11 72 10 [1,9,4,0,7,6,8,0,2,3] [] [] t86514 = true := by
  decide +kernel
def t86513 : CertTree := (.branch false t125437 [(1,t125438),(3,t125439),(7,t125440)])
theorem t86513_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,8,0,2,3] [9] [] t86513 = true := by
  dsimp only [t86513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125437_ok,t125438_ok,t125439_ok,t125440_ok]
  decide +kernel
def t86512 : CertTree := (.branch false t125434 [(1,t125435),(6,t125436)])
theorem t86512_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,0,9,2,3] [] [] t86512 = true := by
  dsimp only [t86512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125434_ok,t125435_ok,t125436_ok]
  decide +kernel
def t86511 : CertTree := (.conflictDup 3 5 5 7)
theorem t86511_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,9,0,2,3] [] [] t86511 = true := by
  decide +kernel
def t86510 : CertTree := (.conflictDup 1 3 4 6)
theorem t86510_ok : checkTreeNode 11 72 10 [1,9,4,8,7,6,0,0,2,3] [] [] t86510 = true := by
  decide +kernel
def t86509 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86509_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,0,0,2,3] [9] [] t86509 = true := by
  decide +kernel
def t86508 : CertTree := (.advance 7 9 t125433)
theorem t86508_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,9,8,2,3] [] [] t86508 = true := by
  dsimp only [t86508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125433_ok]
  decide +kernel
def t86507 : CertTree := (.advance 7 9 t125432)
theorem t86507_ok : checkTreeNode 11 72 10 [1,0,4,7,9,6,0,8,2,3] [] [] t86507 = true := by
  dsimp only [t86507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125432_ok]
  decide +kernel
def t86506 : CertTree := (.conflictDup 1 3 7 10)
theorem t86506_ok : checkTreeNode 11 72 10 [1,9,4,7,0,6,0,8,2,3] [] [] t86506 = true := by
  decide +kernel
def t86505 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t86505_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,0,8,2,3] [9] [] t86505 = true := by
  decide +kernel
def t86504 : CertTree := (.conflictDup 5 7 7 10)
theorem t86504_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,8,9,2,3] [] [] t86504 = true := by
  decide +kernel
def t86503 : CertTree := (.branch false t125429 [(1,t125430),(7,t125431)])
theorem t86503_ok : checkTreeNode 11 72 10 [1,0,4,7,9,6,8,0,2,3] [] [] t86503 = true := by
  dsimp only [t86503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125429_ok,t125430_ok,t125431_ok]
  decide +kernel
def t86502 : CertTree := (.conflictDup 0 3 5 7)
theorem t86502_ok : checkTreeNode 11 72 10 [1,9,4,7,0,6,8,0,2,3] [] [] t86502 = true := by
  decide +kernel
def t86501 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86501_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,8,0,2,3] [9] [] t86501 = true := by
  decide +kernel
def t86500 : CertTree := (.conflictDup 4 6 7 10)
theorem t86500_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,0,9,2,3] [] [] t86500 = true := by
  decide +kernel
def t86499 : CertTree := (.conflictDup 3 5 5 7)
theorem t86499_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,9,0,2,3] [] [] t86499 = true := by
  decide +kernel
def t86498 : CertTree := (.conflictDup 0 3 4 6)
theorem t86498_ok : checkTreeNode 11 72 10 [1,9,4,7,8,6,0,0,2,3] [] [] t86498 = true := by
  decide +kernel
def t86497 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86497_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,0,0,2,3] [9] [] t86497 = true := by
  decide +kernel
def t86496 : CertTree := (.branch false t125425 [(4,t125426),(6,t125427),(7,t125428)])
theorem t86496_ok : checkTreeNode 11 72 10 [1,8,4,7,0,6,0,0,2,3] [] [] t86496 = true := by
  dsimp only [t86496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125425_ok,t125426_ok,t125427_ok,t125428_ok]
  decide +kernel
def t86495 : CertTree := (.conflictDup 1 3 7 9)
theorem t86495_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,0,9,2,3] [] [] t86495 = true := by
  decide +kernel
def t86494 : CertTree := (.branch false t125421 [(3,t125422),(4,t125423),(7,t125424)])
theorem t86494_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,9,0,2,3] [] [] t86494 = true := by
  dsimp only [t86494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125421_ok,t125422_ok,t125423_ok,t125424_ok]
  decide +kernel
def t86493 : CertTree := (.branch false t125417 [(3,t125418),(6,t125419),(7,t125420)])
theorem t86493_ok : checkTreeNode 11 72 10 [1,7,4,0,9,6,0,0,2,3] [] [] t86493 = true := by
  dsimp only [t86493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125417_ok,t125418_ok,t125419_ok,t125420_ok]
  decide +kernel
def t86492 : CertTree := (.branch false t125413 [(4,t125414),(6,t125415),(7,t125416)])
theorem t86492_ok : checkTreeNode 11 72 10 [1,7,4,9,0,6,0,0,2,3] [] [] t86492 = true := by
  dsimp only [t86492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125413_ok,t125414_ok,t125415_ok,t125416_ok]
  decide +kernel
def t86491 : CertTree := (.dual 10000 [(294,p 0x5551ce61e58a41852082102),(1471,p 0x2a88e730f2c420c2104),(588,p 0x2a78e730d24420c2104),(294,p 0x131ce7162108),(882,p 0x739c294a)] [])
theorem t86491_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,0,0,2,3] [9] [] t86491 = true := by
  decide +kernel
def t86490 : CertTree := (.branch false t125409 [(1,t125410),(3,t125411),(5,t125412)])
theorem t86490_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,8,7,2,3] [] [] t86490 = true := by
  dsimp only [t86490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125409_ok,t125410_ok,t125411_ok,t125412_ok]
  decide +kernel
def t86489 : CertTree := (.branch false t125405 [(1,t125406),(3,t125407),(6,t125408)])
theorem t86489_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,0,7,2,3] [] [] t86489 = true := by
  dsimp only [t86489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125405_ok,t125406_ok,t125407_ok,t125408_ok]
  decide +kernel
def t86488 : CertTree := (.conflictDup 4 6 6 8)
theorem t86488_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,7,8,2,3] [] [] t86488 = true := by
  decide +kernel
def t86487 : CertTree := (.conflictDup 2 4 7 10)
theorem t86487_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,7,8,2,3] [] [] t86487 = true := by
  decide +kernel
def t86486 : CertTree := (.conflictDup 1 3 7 10)
theorem t86486_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,7,8,2,3] [] [] t86486 = true := by
  decide +kernel
def t86485 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t86485_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,7,8,2,3] [9] [] t86485 = true := by
  decide +kernel
def t86484 : CertTree := (.conflictDup 4 6 7 10)
theorem t86484_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,7,9,2,3] [] [] t86484 = true := by
  decide +kernel
def t86483 : CertTree := (.conflictDup 3 5 5 7)
theorem t86483_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,7,0,2,3] [] [] t86483 = true := by
  decide +kernel
def t86482 : CertTree := (.conflictDup 0 3 4 6)
theorem t86482_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,7,0,2,3] [] [] t86482 = true := by
  decide +kernel
def t86481 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t86481_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,7,0,2,3] [9] [] t86481 = true := by
  decide +kernel
def t86480 : CertTree := (.conflictDup 3 5 7 10)
theorem t86480_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,7,9,2,3] [] [] t86480 = true := by
  decide +kernel
def t86479 : CertTree := (.branch false t125402 [(1,t125403),(7,t125404)])
theorem t86479_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,7,0,2,3] [] [] t86479 = true := by
  dsimp only [t86479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125402_ok,t125403_ok,t125404_ok]
  decide +kernel
def t86478 : CertTree := (.conflictDup 0 3 3 5)
theorem t86478_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,7,0,2,3] [] [] t86478 = true := by
  decide +kernel
def t86477 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86477_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,7,0,2,3] [9] [] t86477 = true := by
  decide +kernel
def t86476 : CertTree := (.branch false t125398 [(3,t125399),(5,t125400),(7,t125401)])
theorem t86476_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,7,0,2,3] [] [] t86476 = true := by
  dsimp only [t86476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125398_ok,t125399_ok,t125400_ok,t125401_ok]
  decide +kernel
def t86475 : CertTree := (.branch false t125395 [(1,t125396),(3,t125397)])
theorem t86475_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,8,9,2,3] [] [] t86475 = true := by
  dsimp only [t86475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125395_ok,t125396_ok,t125397_ok]
  decide +kernel
def t86474 : CertTree := (.conflictDup 3 5 5 7)
theorem t86474_ok : checkTreeNode 11 72 10 [1,0,4,9,6,7,8,0,2,3] [] [] t86474 = true := by
  decide +kernel
def t86473 : CertTree := (.conflictDup 1 3 4 6)
theorem t86473_ok : checkTreeNode 11 72 10 [1,9,4,0,6,7,8,0,2,3] [] [] t86473 = true := by
  decide +kernel
def t86472 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t86472_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,8,0,2,3] [9] [] t86472 = true := by
  decide +kernel
def t86471 : CertTree := (.conflictDup 3 5 7 10)
theorem t86471_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,0,9,2,3] [] [] t86471 = true := by
  decide +kernel
def t86470 : CertTree := (.branch false t125392 [(1,t125393),(7,t125394)])
theorem t86470_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,9,0,2,3] [] [] t86470 = true := by
  dsimp only [t86470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125392_ok,t125393_ok,t125394_ok]
  decide +kernel
def t86469 : CertTree := (.conflictDup 1 3 4 6)
theorem t86469_ok : checkTreeNode 11 72 10 [1,9,4,8,6,7,0,0,2,3] [] [] t86469 = true := by
  decide +kernel
def t86468 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86468_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,0,0,2,3] [9] [] t86468 = true := by
  decide +kernel
def t86467 : CertTree := (.conflictDup 2 4 7 9)
theorem t86467_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,8,9,2,3] [] [] t86467 = true := by
  decide +kernel
def t86466 : CertTree := (.conflictDup 2 5 5 7)
theorem t86466_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,8,0,2,3] [] [] t86466 = true := by
  decide +kernel
def t86465 : CertTree := (.conflictDup 1 3 3 5)
theorem t86465_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,8,0,2,3] [] [] t86465 = true := by
  decide +kernel
def t86464 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86464_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,8,0,2,3] [9] [] t86464 = true := by
  decide +kernel
def t86463 : CertTree := (.conflictDup 4 6 7 10)
theorem t86463_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,0,9,2,3] [] [] t86463 = true := by
  decide +kernel
def t86462 : CertTree := (.conflictDup 2 5 5 7)
theorem t86462_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,9,0,2,3] [] [] t86462 = true := by
  decide +kernel
def t86461 : CertTree := (.conflictDup 0 3 4 6)
theorem t86461_ok : checkTreeNode 11 72 10 [1,9,4,7,6,8,0,0,2,3] [] [] t86461 = true := by
  decide +kernel
def t86460 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86460_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,0,0,2,3] [9] [] t86460 = true := by
  decide +kernel
def t86459 : CertTree := (.conflictDup 1 3 7 9)
theorem t86459_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,0,9,2,3] [] [] t86459 = true := by
  decide +kernel
def t86458 : CertTree := (.branch false t125388 [(3,t125389),(5,t125390),(7,t125391)])
theorem t86458_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,9,0,2,3] [] [] t86458 = true := by
  dsimp only [t86458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125388_ok,t125389_ok,t125390_ok,t125391_ok]
  decide +kernel
def t86457 : CertTree := (.branch false t125384 [(3,t125385),(6,t125386),(7,t125387)])
theorem t86457_ok : checkTreeNode 11 72 10 [1,7,4,0,6,9,0,0,2,3] [] [] t86457 = true := by
  dsimp only [t86457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125384_ok,t125385_ok,t125386_ok,t125387_ok]
  decide +kernel
def t86456 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t86456_ok : checkTreeNode 11 72 10 [1,7,4,9,6,0,0,0,2,3] [] [] t86456 = true := by
  decide +kernel
def t86455 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t86455_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,0,0,2,3] [9] [] t86455 = true := by
  decide +kernel
def t52007 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t52007_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,8,7,2,3] [] [] t52007 = true := by
  decide +kernel
def t52006 : CertTree := (.advance 7 9 t86525)
theorem t52006_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,0,7,2,3] [] [] t52006 = true := by
  dsimp only [t52006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86525_ok]
  decide +kernel
def t52005 : CertTree := (.conflictDup 2 4 7 10)
theorem t52005_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,0,7,2,3] [] [] t52005 = true := by
  decide +kernel
def t52004 : CertTree := (.conflictDup 1 3 7 10)
theorem t52004_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,0,7,2,3] [] [] t52004 = true := by
  decide +kernel
def t52003 : CertTree := (.dual 8 [(1,p 0x2a41cc34b10830e1882),(2,p 0xe738b10840a1082),(3,p 0x162108)] [])
theorem t52003_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,7,2,3] [8] [] t52003 = true := by
  decide +kernel
def t52002 : CertTree := (.conflictDup 5 7 7 10)
theorem t52002_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,7,8,2,3] [] [] t52002 = true := by
  decide +kernel
def t52001 : CertTree := (.branch false t86521 [(1,t86522),(3,t86523),(7,t86524)])
theorem t52001_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,7,0,2,3] [] [] t52001 = true := by
  dsimp only [t52001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86521_ok,t86522_ok,t86523_ok,t86524_ok]
  decide +kernel
def t52000 : CertTree := (.branch false t86517 [(1,t86518),(4,t86519),(7,t86520)])
theorem t52000_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,7,0,2,3] [] [] t52000 = true := by
  dsimp only [t52000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86517_ok,t86518_ok,t86519_ok,t86520_ok]
  decide +kernel
def t51999 : CertTree := (.conflictDup 0 3 5 7)
theorem t51999_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,7,0,2,3] [] [] t51999 = true := by
  decide +kernel
def t51998 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t51998_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,7,0,2,3] [8] [] t51998 = true := by
  decide +kernel
def t51997 : CertTree := (.conflictDup 4 6 7 10)
theorem t51997_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,8,2,3] [] [] t51997 = true := by
  decide +kernel
def t51996 : CertTree := (.branch false t86513 [(1,t86514),(3,t86515),(7,t86516)])
theorem t51996_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,8,0,2,3] [] [] t51996 = true := by
  dsimp only [t51996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86513_ok,t86514_ok,t86515_ok,t86516_ok]
  decide +kernel
def t51995 : CertTree := (.branch false t86509 [(1,t86510),(6,t86511),(7,t86512)])
theorem t51995_ok : checkTreeNode 11 72 9 [1,0,4,8,7,6,0,0,2,3] [] [] t51995 = true := by
  dsimp only [t51995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86509_ok,t86510_ok,t86511_ok,t86512_ok]
  decide +kernel
def t51994 : CertTree := (.conflictDup 0 3 4 6)
theorem t51994_ok : checkTreeNode 11 72 9 [1,8,4,0,7,6,0,0,2,3] [] [] t51994 = true := by
  decide +kernel
def t51993 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t51993_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,0,2,3] [8] [] t51993 = true := by
  decide +kernel
def t51992 : CertTree := (.branch false t86505 [(1,t86506),(4,t86507),(6,t86508)])
theorem t51992_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,0,8,2,3] [] [] t51992 = true := by
  dsimp only [t51992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86505_ok,t86506_ok,t86507_ok,t86508_ok]
  decide +kernel
def t51991 : CertTree := (.branch false t86501 [(1,t86502),(4,t86503),(7,t86504)])
theorem t51991_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,8,0,2,3] [] [] t51991 = true := by
  dsimp only [t51991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86501_ok,t86502_ok,t86503_ok,t86504_ok]
  decide +kernel
def t51990 : CertTree := (.branch false t86497 [(1,t86498),(6,t86499),(7,t86500)])
theorem t51990_ok : checkTreeNode 11 72 9 [1,0,4,7,8,6,0,0,2,3] [] [] t51990 = true := by
  dsimp only [t51990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86497_ok,t86498_ok,t86499_ok,t86500_ok]
  decide +kernel
def t51989 : CertTree := (.advance 0 2 t86496)
theorem t51989_ok : checkTreeNode 11 72 9 [1,8,4,7,0,6,0,0,2,3] [] [] t51989 = true := by
  dsimp only [t51989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86496_ok]
  decide +kernel
def t51988 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51988_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,0,0,2,3] [8] [] t51988 = true := by
  decide +kernel
def t51987 : CertTree := (.branch false t86491 [(3,t86492),(4,t86493),(6,t86494),(7,t86495)])
theorem t51987_ok : checkTreeNode 11 72 9 [1,7,4,0,0,6,0,0,2,3] [] [] t51987 = true := by
  dsimp only [t51987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86491_ok,t86492_ok,t86493_ok,t86494_ok,t86495_ok]
  decide +kernel
def t51986 : CertTree := (.advance 7 9 t86490)
theorem t51986_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,8,7,2,3] [] [] t51986 = true := by
  dsimp only [t51986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86490_ok]
  decide +kernel
def t51985 : CertTree := (.advance 7 9 t86489)
theorem t51985_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,0,7,2,3] [] [] t51985 = true := by
  dsimp only [t51985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86489_ok]
  decide +kernel
def t51984 : CertTree := (.conflictDup 2 4 7 10)
theorem t51984_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,0,7,2,3] [] [] t51984 = true := by
  decide +kernel
def t51983 : CertTree := (.conflictDup 1 3 7 10)
theorem t51983_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,0,7,2,3] [] [] t51983 = true := by
  decide +kernel
def t51982 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t51982_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,7,2,3] [8] [] t51982 = true := by
  decide +kernel
def t51981 : CertTree := (.branch false t86485 [(1,t86486),(3,t86487),(5,t86488)])
theorem t51981_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,7,8,2,3] [] [] t51981 = true := by
  dsimp only [t51981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86485_ok,t86486_ok,t86487_ok,t86488_ok]
  decide +kernel
def t51980 : CertTree := (.branch false t86481 [(1,t86482),(3,t86483),(7,t86484)])
theorem t51980_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,7,0,2,3] [] [] t51980 = true := by
  dsimp only [t51980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86481_ok,t86482_ok,t86483_ok,t86484_ok]
  decide +kernel
def t51979 : CertTree := (.branch false t86477 [(1,t86478),(5,t86479),(7,t86480)])
theorem t51979_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,7,0,2,3] [] [] t51979 = true := by
  dsimp only [t51979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86477_ok,t86478_ok,t86479_ok,t86480_ok]
  decide +kernel
def t51978 : CertTree := (.advance 0 2 t86476)
theorem t51978_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,7,0,2,3] [] [] t51978 = true := by
  dsimp only [t51978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86476_ok]
  decide +kernel
def t51977 : CertTree := (.dual 10001 [(714,p 0x54a41c78e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0xa42078c628b10830e1882)] [])
theorem t51977_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,7,0,2,3] [8] [] t51977 = true := by
  decide +kernel
def t51976 : CertTree := (.conflictDup 4 6 7 10)
theorem t51976_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,8,2,3] [] [] t51976 = true := by
  decide +kernel
def t51975 : CertTree := (.branch false t86472 [(1,t86473),(3,t86474),(7,t86475)])
theorem t51975_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,8,0,2,3] [] [] t51975 = true := by
  dsimp only [t51975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86472_ok,t86473_ok,t86474_ok,t86475_ok]
  decide +kernel
def t51974 : CertTree := (.branch false t86468 [(1,t86469),(6,t86470),(7,t86471)])
theorem t51974_ok : checkTreeNode 11 72 9 [1,0,4,8,6,7,0,0,2,3] [] [] t51974 = true := by
  dsimp only [t51974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86468_ok,t86469_ok,t86470_ok,t86471_ok]
  decide +kernel
def t51973 : CertTree := (.conflictDup 0 3 4 6)
theorem t51973_ok : checkTreeNode 11 72 9 [1,8,4,0,6,7,0,0,2,3] [] [] t51973 = true := by
  decide +kernel
def t51972 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t51972_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,0,2,3] [8] [] t51972 = true := by
  decide +kernel
def t51971 : CertTree := (.conflictDup 3 5 7 10)
theorem t51971_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,0,8,2,3] [] [] t51971 = true := by
  decide +kernel
def t51970 : CertTree := (.branch false t86464 [(1,t86465),(5,t86466),(7,t86467)])
theorem t51970_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,8,0,2,3] [] [] t51970 = true := by
  dsimp only [t51970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86464_ok,t86465_ok,t86466_ok,t86467_ok]
  decide +kernel
def t51969 : CertTree := (.branch false t86460 [(1,t86461),(6,t86462),(7,t86463)])
theorem t51969_ok : checkTreeNode 11 72 9 [1,0,4,7,6,8,0,0,2,3] [] [] t51969 = true := by
  dsimp only [t51969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86460_ok,t86461_ok,t86462_ok,t86463_ok]
  decide +kernel
def t51968 : CertTree := (.conflictDup 0 3 3 5)
theorem t51968_ok : checkTreeNode 11 72 9 [1,8,4,7,6,0,0,0,2,3] [] [] t51968 = true := by
  decide +kernel
def t51967 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t51967_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,0,0,2,3] [8] [] t51967 = true := by
  decide +kernel
def t51966 : CertTree := (.branch false t86455 [(3,t86456),(5,t86457),(6,t86458),(7,t86459)])
theorem t51966_ok : checkTreeNode 11 72 9 [1,7,4,0,6,0,0,0,2,3] [] [] t51966 = true := by
  dsimp only [t51966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86455_ok,t86456_ok,t86457_ok,t86458_ok,t86459_ok]
  decide +kernel
def t26697 : CertTree := (.branch false t52003 [(1,t52004),(3,t52005),(4,t52006),(6,t52007)])
theorem t26697_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,7,2,3] [] [] t26697 = true := by
  dsimp only [t26697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52003_ok,t52004_ok,t52005_ok,t52006_ok,t52007_ok]
  decide +kernel
def t26696 : CertTree := (.branch false t51998 [(1,t51999),(3,t52000),(4,t52001),(7,t52002)])
theorem t26696_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,7,0,2,3] [] [] t26696 = true := by
  dsimp only [t26696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51998_ok,t51999_ok,t52000_ok,t52001_ok,t52002_ok]
  decide +kernel
def t26695 : CertTree := (.branch false t51993 [(1,t51994),(3,t51995),(6,t51996),(7,t51997)])
theorem t26695_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,0,0,2,3] [] [] t26695 = true := by
  dsimp only [t26695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51993_ok,t51994_ok,t51995_ok,t51996_ok,t51997_ok]
  decide +kernel
def t26694 : CertTree := (.branch false t51988 [(1,t51989),(4,t51990),(6,t51991),(7,t51992)])
theorem t26694_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,0,0,2,3] [] [] t26694 = true := by
  dsimp only [t26694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51988_ok,t51989_ok,t51990_ok,t51991_ok,t51992_ok]
  decide +kernel
def t26693 : CertTree := (.advance 0 2 t51987)
theorem t26693_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,0,0,2,3] [] [] t26693 = true := by
  dsimp only [t26693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51987_ok]
  decide +kernel
def t26692 : CertTree := (.dual 10 [(1,p 0xaaa49cc3cd1883122082),(1,p 0x99e39cc34910830e1882)] [])
theorem t26692_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,0,2,3] [7] [] t26692 = true := by
  decide +kernel
def t26691 : CertTree := (.branch false t51982 [(1,t51983),(3,t51984),(5,t51985),(6,t51986)])
theorem t26691_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,7,2,3] [] [] t26691 = true := by
  dsimp only [t26691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51982_ok,t51983_ok,t51984_ok,t51985_ok,t51986_ok]
  decide +kernel
def t26690 : CertTree := (.branch false t51977 [(1,t51978),(3,t51979),(5,t51980),(7,t51981)])
theorem t26690_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,7,0,2,3] [] [] t26690 = true := by
  dsimp only [t26690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51977_ok,t51978_ok,t51979_ok,t51980_ok,t51981_ok]
  decide +kernel
def t26689 : CertTree := (.branch false t51972 [(1,t51973),(3,t51974),(6,t51975),(7,t51976)])
theorem t26689_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,0,0,2,3] [] [] t26689 = true := by
  dsimp only [t26689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51972_ok,t51973_ok,t51974_ok,t51975_ok,t51976_ok]
  decide +kernel
def t26688 : CertTree := (.branch false t51967 [(1,t51968),(5,t51969),(6,t51970),(7,t51971)])
theorem t26688_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,0,0,2,3] [] [] t26688 = true := by
  dsimp only [t26688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51967_ok,t51968_ok,t51969_ok,t51970_ok,t51971_ok]
  decide +kernel
def t26687 : CertTree := (.advance 0 2 t51966)
theorem t26687_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,0,0,2,3] [] [] t26687 = true := by
  dsimp only [t26687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51966_ok]
  decide +kernel
def t26686 : CertTree := (.dual 8 [(1,p 0xaa678e628b14830e1882),(1,p 0xa9e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t26686_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,0,2,3] [7] [] t26686 = true := by
  decide +kernel
def t11019 : CertTree := (.branch false t26692 [(1,t26693),(3,t26694),(4,t26695),(6,t26696),(7,t26697)])
theorem t11019_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,0,2,3] [] [] t11019 = true := by
  dsimp only [t11019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26692_ok,t26693_ok,t26694_ok,t26695_ok,t26696_ok,t26697_ok]
  decide +kernel
def t11018 : CertTree := (.branch false t26686 [(1,t26687),(3,t26688),(5,t26689),(6,t26690),(7,t26691)])
theorem t11018_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,0,2,3] [] [] t11018 = true := by
  dsimp only [t11018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26686_ok,t26687_ok,t26688_ok,t26689_ok,t26690_ok,t26691_ok]
  decide +kernel
end Pure11L72
