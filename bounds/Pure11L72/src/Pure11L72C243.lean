import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230519 : CertTree := (.conflictDup 1 4 7 10)
theorem t230519_ok : checkTreeNode 11 72 19 [2,9,1,15,6,8,5,18,3,4] [17] [] t230519 = true := by
  decide +kernel
def t230518 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230518_ok : checkTreeNode 11 72 19 [2,9,1,15,6,8,5,0,3,4] [18,17] [] t230518 = true := by
  decide +kernel
def t230211 : CertTree := (.conflictDup 3 6 6 10)
theorem t230211_ok : checkTreeNode 11 72 18 [2,9,1,15,6,8,5,17,3,4] [] [] t230211 = true := by
  decide +kernel
def t230210 : CertTree := (.branch false t230518 [(7,t230519)])
theorem t230210_ok : checkTreeNode 11 72 18 [2,9,1,15,6,8,5,0,3,4] [17] [] t230210 = true := by
  dsimp only [t230210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230518_ok,t230519_ok]
  decide +kernel
def t230209 : CertTree := (.conflictDup 3 5 7 9)
theorem t230209_ok : checkTreeNode 11 72 18 [2,9,1,15,5,8,6,17,3,4] [] [] t230209 = true := by
  decide +kernel
def t230208 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t230208_ok : checkTreeNode 11 72 18 [2,9,1,15,5,8,6,0,3,4] [17] [] t230208 = true := by
  decide +kernel
def t229581 : CertTree := (.conflictDup 3 5 7 10)
theorem t229581_ok : checkTreeNode 11 72 17 [2,9,1,16,6,8,5,15,3,4] [] [] t229581 = true := by
  decide +kernel
def t229580 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229580_ok : checkTreeNode 11 72 17 [2,9,1,0,6,8,5,15,3,4] [16] [] t229580 = true := by
  decide +kernel
def t229579 : CertTree := (.branch false t230210 [(7,t230211)])
theorem t229579_ok : checkTreeNode 11 72 17 [2,9,1,15,6,8,5,0,3,4] [] [] t229579 = true := by
  dsimp only [t229579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230210_ok,t230211_ok]
  decide +kernel
def t229578 : CertTree := (.conflictDup 2 5 7 10)
theorem t229578_ok : checkTreeNode 11 72 17 [2,9,1,16,5,8,6,15,3,4] [] [] t229578 = true := by
  decide +kernel
def t229577 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229577_ok : checkTreeNode 11 72 17 [2,9,1,0,5,8,6,15,3,4] [16] [] t229577 = true := by
  decide +kernel
def t229576 : CertTree := (.branch false t230208 [(7,t230209)])
theorem t229576_ok : checkTreeNode 11 72 17 [2,9,1,15,5,8,6,0,3,4] [] [] t229576 = true := by
  dsimp only [t229576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230208_ok,t230209_ok]
  decide +kernel
def t227952 : CertTree := (.branch false t229580 [(3,t229581)])
theorem t227952_ok : checkTreeNode 11 72 16 [2,9,1,0,6,8,5,15,3,4] [] [] t227952 = true := by
  dsimp only [t227952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229580_ok,t229581_ok]
  decide +kernel
def t227951 : CertTree := (.advance 2 4 t229579)
theorem t227951_ok : checkTreeNode 11 72 16 [2,9,1,15,6,8,5,0,3,4] [] [] t227951 = true := by
  dsimp only [t227951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229579_ok]
  decide +kernel
def t227950 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t227950_ok : checkTreeNode 11 72 16 [2,9,1,0,6,8,5,0,3,4] [15] [] t227950 = true := by
  decide +kernel
def t227949 : CertTree := (.conflictDup 1 4 7 10)
theorem t227949_ok : checkTreeNode 11 72 16 [2,8,1,13,6,12,5,15,3,4] [] [] t227949 = true := by
  decide +kernel
def t227948 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227948_ok : checkTreeNode 11 72 16 [2,8,1,13,6,12,5,0,3,4] [15] [] t227948 = true := by
  decide +kernel
def t227947 : CertTree := (.branch false t229577 [(3,t229578)])
theorem t227947_ok : checkTreeNode 11 72 16 [2,9,1,0,5,8,6,15,3,4] [] [] t227947 = true := by
  dsimp only [t227947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229577_ok,t229578_ok]
  decide +kernel
def t227946 : CertTree := (.advance 2 4 t229576)
theorem t227946_ok : checkTreeNode 11 72 16 [2,9,1,15,5,8,6,0,3,4] [] [] t227946 = true := by
  dsimp only [t227946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229576_ok]
  decide +kernel
def t227945 : CertTree := (.dual 4 [(1,p 0x152107162906)] [])
theorem t227945_ok : checkTreeNode 11 72 16 [2,9,1,0,5,8,6,0,3,4] [15] [] t227945 = true := by
  decide +kernel
def t227944 : CertTree := (.conflictDup 2 5 7 9)
theorem t227944_ok : checkTreeNode 11 72 16 [2,8,1,12,5,14,6,15,3,4] [] [] t227944 = true := by
  decide +kernel
def t227943 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227943_ok : checkTreeNode 11 72 16 [2,8,1,12,5,14,6,0,3,4] [15] [] t227943 = true := by
  decide +kernel
def t224797 : CertTree := (.branch false t227950 [(3,t227951),(7,t227952)])
theorem t224797_ok : checkTreeNode 11 72 15 [2,9,1,0,6,8,5,0,3,4] [] [] t224797 = true := by
  dsimp only [t224797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227950_ok,t227951_ok,t227952_ok]
  decide +kernel
def t224796 : CertTree := (.branch false t227948 [(7,t227949)])
theorem t224796_ok : checkTreeNode 11 72 15 [2,8,1,13,6,12,5,0,3,4] [] [] t224796 = true := by
  dsimp only [t224796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227948_ok,t227949_ok]
  decide +kernel
def t224795 : CertTree := (.conflictDup 1 4 7 10)
theorem t224795_ok : checkTreeNode 11 72 15 [2,8,1,12,6,0,5,14,3,4] [] [] t224795 = true := by
  decide +kernel
def t224794 : CertTree := (.conflictDup 2 5 5 7)
theorem t224794_ok : checkTreeNode 11 72 15 [2,8,1,12,6,14,5,0,3,4] [] [] t224794 = true := by
  decide +kernel
def t224793 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224793_ok : checkTreeNode 11 72 15 [2,8,1,12,6,0,5,0,3,4] [14] [] t224793 = true := by
  decide +kernel
def t224792 : CertTree := (.branch false t227945 [(3,t227946),(7,t227947)])
theorem t224792_ok : checkTreeNode 11 72 15 [2,9,1,0,5,8,6,0,3,4] [] [] t224792 = true := by
  dsimp only [t224792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227945_ok,t227946_ok,t227947_ok]
  decide +kernel
def t224791 : CertTree := (.conflictDup 2 5 7 10)
theorem t224791_ok : checkTreeNode 11 72 15 [2,8,1,14,5,12,6,13,3,4] [] [] t224791 = true := by
  decide +kernel
def t224790 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t224790_ok : checkTreeNode 11 72 15 [2,8,1,0,5,12,6,13,3,4] [14] [] t224790 = true := by
  decide +kernel
def t224789 : CertTree := (.conflictDup 1 4 7 10)
theorem t224789_ok : checkTreeNode 11 72 15 [2,8,1,12,5,0,6,14,3,4] [] [] t224789 = true := by
  decide +kernel
def t224788 : CertTree := (.branch false t227943 [(7,t227944)])
theorem t224788_ok : checkTreeNode 11 72 15 [2,8,1,12,5,14,6,0,3,4] [] [] t224788 = true := by
  dsimp only [t224788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227943_ok,t227944_ok]
  decide +kernel
def t224787 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224787_ok : checkTreeNode 11 72 15 [2,8,1,12,5,0,6,0,3,4] [14] [] t224787 = true := by
  decide +kernel
def t217723 : CertTree := (.conflictDup 3 6 6 10)
theorem t217723_ok : checkTreeNode 11 72 14 [2,0,1,10,9,6,13,5,3,4] [] [] t217723 = true := by
  decide +kernel
def t217722 : CertTree := (.conflictDup 0 2 4 6)
theorem t217722_ok : checkTreeNode 11 72 14 [2,13,1,10,9,6,0,5,3,4] [] [] t217722 = true := by
  decide +kernel
def t217721 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217721_ok : checkTreeNode 11 72 14 [2,0,1,10,9,6,0,5,3,4] [13] [] t217721 = true := by
  decide +kernel
def t217720 : CertTree := (.conflictDup 2 5 6 9)
theorem t217720_ok : checkTreeNode 11 72 14 [2,0,1,9,11,6,13,5,3,4] [] [] t217720 = true := by
  decide +kernel
def t217719 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t217719_ok : checkTreeNode 11 72 14 [2,13,1,9,11,6,0,5,3,4] [] [] t217719 = true := by
  decide +kernel
def t217718 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217718_ok : checkTreeNode 11 72 14 [2,0,1,9,11,6,0,5,3,4] [13] [] t217718 = true := by
  decide +kernel
def t217717 : CertTree := (.conflictDup 3 6 6 10)
theorem t217717_ok : checkTreeNode 11 72 14 [2,0,1,10,6,9,13,5,3,4] [] [] t217717 = true := by
  decide +kernel
def t217716 : CertTree := (.conflictDup 0 2 4 6)
theorem t217716_ok : checkTreeNode 11 72 14 [2,13,1,10,6,9,0,5,3,4] [] [] t217716 = true := by
  decide +kernel
def t217715 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217715_ok : checkTreeNode 11 72 14 [2,0,1,10,6,9,0,5,3,4] [13] [] t217715 = true := by
  decide +kernel
def t217714 : CertTree := (.advance 4 6 t224797)
theorem t217714_ok : checkTreeNode 11 72 14 [2,9,1,0,6,8,5,0,3,4] [] [] t217714 = true := by
  dsimp only [t217714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224797_ok]
  decide +kernel
def t217713 : CertTree := (.conflictDup 4 6 7 10)
theorem t217713_ok : checkTreeNode 11 72 14 [2,8,1,0,6,13,5,12,3,4] [] [] t217713 = true := by
  decide +kernel
def t217712 : CertTree := (.conflictDup 3 5 7 10)
theorem t217712_ok : checkTreeNode 11 72 14 [2,8,1,13,6,0,5,12,3,4] [] [] t217712 = true := by
  decide +kernel
def t217711 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217711_ok : checkTreeNode 11 72 14 [2,8,1,0,6,0,5,12,3,4] [13] [] t217711 = true := by
  decide +kernel
def t217710 : CertTree := (.conflictDup 4 6 6 8)
theorem t217710_ok : checkTreeNode 11 72 14 [2,8,1,0,6,12,5,13,3,4] [] [] t217710 = true := by
  decide +kernel
def t217709 : CertTree := (.advance 2 4 t224796)
theorem t217709_ok : checkTreeNode 11 72 14 [2,8,1,13,6,12,5,0,3,4] [] [] t217709 = true := by
  dsimp only [t217709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224796_ok]
  decide +kernel
def t217708 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217708_ok : checkTreeNode 11 72 14 [2,8,1,0,6,12,5,0,3,4] [13] [] t217708 = true := by
  decide +kernel
def t217707 : CertTree := (.branch false t224793 [(5,t224794),(7,t224795)])
theorem t217707_ok : checkTreeNode 11 72 14 [2,8,1,12,6,0,5,0,3,4] [] [] t217707 = true := by
  dsimp only [t217707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224793_ok,t224794_ok,t224795_ok]
  decide +kernel
def t217706 : CertTree := (.advance 5 7 t224792)
theorem t217706_ok : checkTreeNode 11 72 14 [2,9,1,0,5,8,6,0,3,4] [] [] t217706 = true := by
  dsimp only [t217706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224792_ok]
  decide +kernel
def t217705 : CertTree := (.conflictDup 5 7 7 10)
theorem t217705_ok : checkTreeNode 11 72 14 [2,8,1,0,5,13,6,12,3,4] [] [] t217705 = true := by
  decide +kernel
def t217704 : CertTree := (.conflictDup 2 5 7 10)
theorem t217704_ok : checkTreeNode 11 72 14 [2,8,1,13,5,0,6,12,3,4] [] [] t217704 = true := by
  decide +kernel
def t217703 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217703_ok : checkTreeNode 11 72 14 [2,8,1,0,5,0,6,12,3,4] [13] [] t217703 = true := by
  decide +kernel
def t217702 : CertTree := (.branch false t224790 [(3,t224791)])
theorem t217702_ok : checkTreeNode 11 72 14 [2,8,1,0,5,12,6,13,3,4] [] [] t217702 = true := by
  dsimp only [t217702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224790_ok,t224791_ok]
  decide +kernel
def t217701 : CertTree := (.conflictDup 3 5 5 7)
theorem t217701_ok : checkTreeNode 11 72 14 [2,8,1,13,5,12,6,0,3,4] [] [] t217701 = true := by
  decide +kernel
def t217700 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217700_ok : checkTreeNode 11 72 14 [2,8,1,0,5,12,6,0,3,4] [13] [] t217700 = true := by
  decide +kernel
def t217699 : CertTree := (.branch false t224787 [(5,t224788),(7,t224789)])
theorem t217699_ok : checkTreeNode 11 72 14 [2,8,1,12,5,0,6,0,3,4] [] [] t217699 = true := by
  dsimp only [t217699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224787_ok,t224788_ok,t224789_ok]
  decide +kernel
def t203272 : CertTree := (.branch false t217721 [(1,t217722),(6,t217723)])
theorem t203272_ok : checkTreeNode 11 72 13 [2,0,1,10,9,6,0,5,3,4] [] [] t203272 = true := by
  dsimp only [t203272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217721_ok,t217722_ok,t217723_ok]
  decide +kernel
def t203271 : CertTree := (.branch false t217718 [(1,t217719),(6,t217720)])
theorem t203271_ok : checkTreeNode 11 72 13 [2,0,1,9,11,6,0,5,3,4] [] [] t203271 = true := by
  dsimp only [t203271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217718_ok,t217719_ok,t217720_ok]
  decide +kernel
def t203270 : CertTree := (.branch false t217715 [(1,t217716),(6,t217717)])
theorem t203270_ok : checkTreeNode 11 72 13 [2,0,1,10,6,9,0,5,3,4] [] [] t203270 = true := by
  dsimp only [t203270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217715_ok,t217716_ok,t217717_ok]
  decide +kernel
def t203269 : CertTree := (.conflictDup 2 5 7 10)
theorem t203269_ok : checkTreeNode 11 72 13 [2,0,1,8,10,6,5,12,3,4] [] [] t203269 = true := by
  decide +kernel
def t203268 : CertTree := (.conflictDup 1 4 4 7)
theorem t203268_ok : checkTreeNode 11 72 13 [2,12,1,8,10,6,5,0,3,4] [] [] t203268 = true := by
  decide +kernel
def t203267 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203267_ok : checkTreeNode 11 72 13 [2,0,1,8,10,6,5,0,3,4] [12] [] t203267 = true := by
  decide +kernel
def t203266 : CertTree := (.advance 5 7 t217714)
theorem t203266_ok : checkTreeNode 11 72 13 [2,9,1,0,6,8,5,0,3,4] [] [] t203266 = true := by
  dsimp only [t203266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217714_ok]
  decide +kernel
def t203265 : CertTree := (.branch false t217711 [(3,t217712),(5,t217713)])
theorem t203265_ok : checkTreeNode 11 72 13 [2,8,1,0,6,0,5,12,3,4] [] [] t203265 = true := by
  dsimp only [t203265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217711_ok,t217712_ok,t217713_ok]
  decide +kernel
def t203264 : CertTree := (.branch false t217708 [(3,t217709),(7,t217710)])
theorem t203264_ok : checkTreeNode 11 72 13 [2,8,1,0,6,12,5,0,3,4] [] [] t203264 = true := by
  dsimp only [t203264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217708_ok,t217709_ok,t217710_ok]
  decide +kernel
def t203263 : CertTree := (.advance 2 4 t217707)
theorem t203263_ok : checkTreeNode 11 72 13 [2,8,1,12,6,0,5,0,3,4] [] [] t203263 = true := by
  dsimp only [t203263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217707_ok]
  decide +kernel
def t203262 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t203262_ok : checkTreeNode 11 72 13 [2,8,1,0,6,0,5,0,3,4] [12] [] t203262 = true := by
  decide +kernel
def t203261 : CertTree := (.conflictDup 2 5 7 10)
theorem t203261_ok : checkTreeNode 11 72 13 [2,0,1,8,10,5,6,12,3,4] [] [] t203261 = true := by
  decide +kernel
def t203260 : CertTree := (.conflictDup 1 4 4 7)
theorem t203260_ok : checkTreeNode 11 72 13 [2,12,1,8,10,5,6,0,3,4] [] [] t203260 = true := by
  decide +kernel
def t203259 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203259_ok : checkTreeNode 11 72 13 [2,0,1,8,10,5,6,0,3,4] [12] [] t203259 = true := by
  decide +kernel
def t203258 : CertTree := (.advance 4 6 t217706)
theorem t203258_ok : checkTreeNode 11 72 13 [2,9,1,0,5,8,6,0,3,4] [] [] t203258 = true := by
  dsimp only [t203258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217706_ok]
  decide +kernel
def t203257 : CertTree := (.branch false t217703 [(3,t217704),(5,t217705)])
theorem t203257_ok : checkTreeNode 11 72 13 [2,8,1,0,5,0,6,12,3,4] [] [] t203257 = true := by
  dsimp only [t203257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217703_ok,t217704_ok,t217705_ok]
  decide +kernel
def t203256 : CertTree := (.branch false t217700 [(3,t217701),(7,t217702)])
theorem t203256_ok : checkTreeNode 11 72 13 [2,8,1,0,5,12,6,0,3,4] [] [] t203256 = true := by
  dsimp only [t203256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217700_ok,t217701_ok,t217702_ok]
  decide +kernel
def t203255 : CertTree := (.advance 2 4 t217699)
theorem t203255_ok : checkTreeNode 11 72 13 [2,8,1,12,5,0,6,0,3,4] [] [] t203255 = true := by
  dsimp only [t203255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217699_ok]
  decide +kernel
def t203254 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t203254_ok : checkTreeNode 11 72 13 [2,8,1,0,5,0,6,0,3,4] [12] [] t203254 = true := by
  decide +kernel
def t177165 : CertTree := (.advance 7 10 t203272)
theorem t177165_ok : checkTreeNode 11 72 12 [2,0,1,10,9,6,0,5,3,4] [] [] t177165 = true := by
  dsimp only [t177165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203272_ok]
  decide +kernel
def t177164 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t177164_ok : checkTreeNode 11 72 12 [2,0,1,9,0,6,11,5,3,4] [] [] t177164 = true := by
  decide +kernel
def t177163 : CertTree := (.advance 7 10 t203271)
theorem t177163_ok : checkTreeNode 11 72 12 [2,0,1,9,11,6,0,5,3,4] [] [] t177163 = true := by
  dsimp only [t177163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203271_ok]
  decide +kernel
def t177162 : CertTree := (.conflictDup 1 3 7 10)
theorem t177162_ok : checkTreeNode 11 72 12 [2,11,1,9,0,6,0,5,3,4] [] [] t177162 = true := by
  decide +kernel
def t177161 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t177161_ok : checkTreeNode 11 72 12 [2,0,1,9,0,6,0,5,3,4] [11] [] t177161 = true := by
  decide +kernel
def t177160 : CertTree := (.advance 7 10 t203270)
theorem t177160_ok : checkTreeNode 11 72 12 [2,0,1,10,6,9,0,5,3,4] [] [] t177160 = true := by
  dsimp only [t177160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203270_ok]
  decide +kernel
def t177159 : CertTree := (.branch false t203267 [(1,t203268),(7,t203269)])
theorem t177159_ok : checkTreeNode 11 72 12 [2,0,1,8,10,6,5,0,3,4] [] [] t177159 = true := by
  dsimp only [t177159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203267_ok,t203268_ok,t203269_ok]
  decide +kernel
def t177158 : CertTree := (.advance 0 3 t203266)
theorem t177158_ok : checkTreeNode 11 72 12 [2,9,1,0,6,8,5,0,3,4] [] [] t177158 = true := by
  dsimp only [t177158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203266_ok]
  decide +kernel
def t177157 : CertTree := (.branch false t203262 [(3,t203263),(5,t203264),(7,t203265)])
theorem t177157_ok : checkTreeNode 11 72 12 [2,8,1,0,6,0,5,0,3,4] [] [] t177157 = true := by
  dsimp only [t177157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203262_ok,t203263_ok,t203264_ok,t203265_ok]
  decide +kernel
def t177156 : CertTree := (.branch false t203259 [(1,t203260),(7,t203261)])
theorem t177156_ok : checkTreeNode 11 72 12 [2,0,1,8,10,5,6,0,3,4] [] [] t177156 = true := by
  dsimp only [t177156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203259_ok,t203260_ok,t203261_ok]
  decide +kernel
def t177155 : CertTree := (.advance 0 3 t203258)
theorem t177155_ok : checkTreeNode 11 72 12 [2,9,1,0,5,8,6,0,3,4] [] [] t177155 = true := by
  dsimp only [t177155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203258_ok]
  decide +kernel
def t177154 : CertTree := (.branch false t203254 [(3,t203255),(5,t203256),(7,t203257)])
theorem t177154_ok : checkTreeNode 11 72 12 [2,8,1,0,5,0,6,0,3,4] [] [] t177154 = true := by
  dsimp only [t177154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203254_ok,t203255_ok,t203256_ok,t203257_ok]
  decide +kernel
def t177153 : CertTree := (.conflictDup 3 5 7 10)
theorem t177153_ok : checkTreeNode 11 72 12 [2,0,1,5,11,10,8,9,3,4] [] [] t177153 = true := by
  decide +kernel
def t177152 : CertTree := (.conflictDup 1 3 7 9)
theorem t177152_ok : checkTreeNode 11 72 12 [2,11,1,5,0,10,8,9,3,4] [] [] t177152 = true := by
  decide +kernel
def t177151 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177151_ok : checkTreeNode 11 72 12 [2,0,1,5,0,10,8,9,3,4] [11] [] t177151 = true := by
  decide +kernel
def t177150 : CertTree := (.conflictDup 4 6 6 8)
theorem t177150_ok : checkTreeNode 11 72 12 [2,0,1,5,10,9,8,11,3,4] [] [] t177150 = true := by
  decide +kernel
def t177149 : CertTree := (.conflictDup 1 4 5 7)
theorem t177149_ok : checkTreeNode 11 72 12 [2,11,1,5,10,9,8,0,3,4] [] [] t177149 = true := by
  decide +kernel
def t177148 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177148_ok : checkTreeNode 11 72 12 [2,0,1,5,10,9,8,0,3,4] [11] [] t177148 = true := by
  decide +kernel
def t177147 : CertTree := (.conflictDup 3 6 6 10)
theorem t177147_ok : checkTreeNode 11 72 12 [2,0,1,5,9,11,8,10,3,4] [] [] t177147 = true := by
  decide +kernel
def t177146 : CertTree := (.conflictDup 1 4 7 10)
theorem t177146_ok : checkTreeNode 11 72 12 [2,11,1,5,9,0,8,10,3,4] [] [] t177146 = true := by
  decide +kernel
def t177145 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t177145_ok : checkTreeNode 11 72 12 [2,0,1,5,9,0,8,10,3,4] [11] [] t177145 = true := by
  decide +kernel
def t177144 : CertTree := (.conflictDup 3 5 7 10)
theorem t177144_ok : checkTreeNode 11 72 12 [2,0,1,5,11,8,10,9,3,4] [] [] t177144 = true := by
  decide +kernel
def t177143 : CertTree := (.conflictDup 1 3 7 9)
theorem t177143_ok : checkTreeNode 11 72 12 [2,11,1,5,0,8,10,9,3,4] [] [] t177143 = true := by
  decide +kernel
def t177142 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177142_ok : checkTreeNode 11 72 12 [2,0,1,5,0,8,10,9,3,4] [11] [] t177142 = true := by
  decide +kernel
def t177141 : CertTree := (.conflictDup 4 6 7 10)
theorem t177141_ok : checkTreeNode 11 72 12 [2,0,1,5,10,8,9,11,3,4] [] [] t177141 = true := by
  decide +kernel
def t177140 : CertTree := (.conflictDup 1 4 5 7)
theorem t177140_ok : checkTreeNode 11 72 12 [2,11,1,5,10,8,9,0,3,4] [] [] t177140 = true := by
  decide +kernel
def t177139 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177139_ok : checkTreeNode 11 72 12 [2,0,1,5,10,8,9,0,3,4] [11] [] t177139 = true := by
  decide +kernel
def t142756 : CertTree := (.conflictDup 4 6 6 8)
theorem t142756_ok : checkTreeNode 11 72 11 [2,0,1,0,9,6,10,5,3,4] [] [] t142756 = true := by
  decide +kernel
def t142755 : CertTree := (.advance 2 4 t177165)
theorem t142755_ok : checkTreeNode 11 72 11 [2,0,1,10,9,6,0,5,3,4] [] [] t142755 = true := by
  dsimp only [t142755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177165_ok]
  decide +kernel
def t142754 : CertTree := (.conflictDup 0 2 7 10)
theorem t142754_ok : checkTreeNode 11 72 11 [2,10,1,0,9,6,0,5,3,4] [] [] t142754 = true := by
  decide +kernel
def t142753 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142753_ok : checkTreeNode 11 72 11 [2,0,1,0,9,6,0,5,3,4] [10] [] t142753 = true := by
  decide +kernel
def t142752 : CertTree := (.branch false t177161 [(1,t177162),(4,t177163),(6,t177164)])
theorem t142752_ok : checkTreeNode 11 72 11 [2,0,1,9,0,6,0,5,3,4] [] [] t142752 = true := by
  dsimp only [t142752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177161_ok,t177162_ok,t177163_ok,t177164_ok]
  decide +kernel
def t142751 : CertTree := (.conflictDup 4 6 6 8)
theorem t142751_ok : checkTreeNode 11 72 11 [2,0,1,0,6,9,10,5,3,4] [] [] t142751 = true := by
  decide +kernel
def t142750 : CertTree := (.advance 2 4 t177160)
theorem t142750_ok : checkTreeNode 11 72 11 [2,0,1,10,6,9,0,5,3,4] [] [] t142750 = true := by
  dsimp only [t142750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177160_ok]
  decide +kernel
def t142749 : CertTree := (.conflictDup 0 2 7 10)
theorem t142749_ok : checkTreeNode 11 72 11 [2,10,1,0,6,9,0,5,3,4] [] [] t142749 = true := by
  decide +kernel
def t142748 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142748_ok : checkTreeNode 11 72 11 [2,0,1,0,6,9,0,5,3,4] [10] [] t142748 = true := by
  decide +kernel
def t142747 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t142747_ok : checkTreeNode 11 72 11 [2,0,1,8,0,6,5,10,3,4] [] [] t142747 = true := by
  decide +kernel
def t142746 : CertTree := (.advance 5 7 t177159)
theorem t142746_ok : checkTreeNode 11 72 11 [2,0,1,8,10,6,5,0,3,4] [] [] t142746 = true := by
  dsimp only [t142746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177159_ok]
  decide +kernel
def t142745 : CertTree := (.conflictDup 1 3 5 7)
theorem t142745_ok : checkTreeNode 11 72 11 [2,10,1,8,0,6,5,0,3,4] [] [] t142745 = true := by
  decide +kernel
def t142744 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142744_ok : checkTreeNode 11 72 11 [2,0,1,8,0,6,5,0,3,4] [10] [] t142744 = true := by
  decide +kernel
def t142743 : CertTree := (.advance 0 2 t177158)
theorem t142743_ok : checkTreeNode 11 72 11 [2,9,1,0,6,8,5,0,3,4] [] [] t142743 = true := by
  dsimp only [t142743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177158_ok]
  decide +kernel
def t142742 : CertTree := (.conflictDup 2 5 6 8)
theorem t142742_ok : checkTreeNode 11 72 11 [2,0,1,8,6,0,5,10,3,4] [] [] t142742 = true := by
  decide +kernel
def t142741 : CertTree := (.conflictDup 2 5 5 7)
theorem t142741_ok : checkTreeNode 11 72 11 [2,0,1,8,6,10,5,0,3,4] [] [] t142741 = true := by
  decide +kernel
def t142740 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142740_ok : checkTreeNode 11 72 11 [2,10,1,8,6,0,5,0,3,4] [] [] t142740 = true := by
  decide +kernel
def t142739 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142739_ok : checkTreeNode 11 72 11 [2,0,1,8,6,0,5,0,3,4] [10] [] t142739 = true := by
  decide +kernel
def t142738 : CertTree := (.advance 0 3 t177157)
theorem t142738_ok : checkTreeNode 11 72 11 [2,8,1,0,6,0,5,0,3,4] [] [] t142738 = true := by
  dsimp only [t142738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177157_ok]
  decide +kernel
def t142737 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t142737_ok : checkTreeNode 11 72 11 [2,0,1,8,0,5,6,10,3,4] [] [] t142737 = true := by
  decide +kernel
def t142736 : CertTree := (.advance 5 7 t177156)
theorem t142736_ok : checkTreeNode 11 72 11 [2,0,1,8,10,5,6,0,3,4] [] [] t142736 = true := by
  dsimp only [t142736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177156_ok]
  decide +kernel
def t142735 : CertTree := (.conflictDup 1 3 5 7)
theorem t142735_ok : checkTreeNode 11 72 11 [2,10,1,8,0,5,6,0,3,4] [] [] t142735 = true := by
  decide +kernel
def t142734 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142734_ok : checkTreeNode 11 72 11 [2,0,1,8,0,5,6,0,3,4] [10] [] t142734 = true := by
  decide +kernel
def t142733 : CertTree := (.advance 0 2 t177155)
theorem t142733_ok : checkTreeNode 11 72 11 [2,9,1,0,5,8,6,0,3,4] [] [] t142733 = true := by
  dsimp only [t142733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177155_ok]
  decide +kernel
def t142732 : CertTree := (.conflictDup 3 5 7 9)
theorem t142732_ok : checkTreeNode 11 72 11 [2,0,1,8,5,0,6,10,3,4] [] [] t142732 = true := by
  decide +kernel
def t142731 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142731_ok : checkTreeNode 11 72 11 [2,0,1,8,5,10,6,0,3,4] [] [] t142731 = true := by
  decide +kernel
def t142730 : CertTree := (.conflictDup 0 3 3 5)
theorem t142730_ok : checkTreeNode 11 72 11 [2,10,1,8,5,0,6,0,3,4] [] [] t142730 = true := by
  decide +kernel
def t142729 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142729_ok : checkTreeNode 11 72 11 [2,0,1,8,5,0,6,0,3,4] [10] [] t142729 = true := by
  decide +kernel
def t142728 : CertTree := (.advance 0 3 t177154)
theorem t142728_ok : checkTreeNode 11 72 11 [2,8,1,0,5,0,6,0,3,4] [] [] t142728 = true := by
  dsimp only [t142728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177154_ok]
  decide +kernel
def t142727 : CertTree := (.branch false t177151 [(1,t177152),(4,t177153)])
theorem t142727_ok : checkTreeNode 11 72 11 [2,0,1,5,0,10,8,9,3,4] [] [] t142727 = true := by
  dsimp only [t142727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177151_ok,t177152_ok,t177153_ok]
  decide +kernel
def t142726 : CertTree := (.conflictDup 2 5 7 10)
theorem t142726_ok : checkTreeNode 11 72 11 [2,0,1,5,10,0,8,9,3,4] [] [] t142726 = true := by
  decide +kernel
def t142725 : CertTree := (.conflictDup 1 4 7 10)
theorem t142725_ok : checkTreeNode 11 72 11 [2,10,1,5,0,0,8,9,3,4] [] [] t142725 = true := by
  decide +kernel
def t142724 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t142724_ok : checkTreeNode 11 72 11 [2,0,1,5,0,0,8,9,3,4] [10] [] t142724 = true := by
  decide +kernel
def t142723 : CertTree := (.conflictDup 5 7 7 10)
theorem t142723_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,8,10,3,4] [] [] t142723 = true := by
  decide +kernel
def t142722 : CertTree := (.branch false t177148 [(1,t177149),(7,t177150)])
theorem t142722_ok : checkTreeNode 11 72 11 [2,0,1,5,10,9,8,0,3,4] [] [] t142722 = true := by
  dsimp only [t142722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177148_ok,t177149_ok,t177150_ok]
  decide +kernel
def t142721 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t142721_ok : checkTreeNode 11 72 11 [2,10,1,5,0,9,8,0,3,4] [] [] t142721 = true := by
  decide +kernel
def t142720 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142720_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,8,0,3,4] [10] [] t142720 = true := by
  decide +kernel
def t142719 : CertTree := (.branch false t177145 [(1,t177146),(5,t177147)])
theorem t142719_ok : checkTreeNode 11 72 11 [2,0,1,5,9,0,8,10,3,4] [] [] t142719 = true := by
  dsimp only [t142719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177145_ok,t177146_ok,t177147_ok]
  decide +kernel
def t142718 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t142718_ok : checkTreeNode 11 72 11 [2,0,1,5,9,10,8,0,3,4] [] [] t142718 = true := by
  decide +kernel
def t142717 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142717_ok : checkTreeNode 11 72 11 [2,10,1,5,9,0,8,0,3,4] [] [] t142717 = true := by
  decide +kernel
def t142716 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142716_ok : checkTreeNode 11 72 11 [2,0,1,5,9,0,8,0,3,4] [10] [] t142716 = true := by
  decide +kernel
def t142715 : CertTree := (.branch false t177142 [(1,t177143),(4,t177144)])
theorem t142715_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,10,9,3,4] [] [] t142715 = true := by
  dsimp only [t142715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177142_ok,t177143_ok,t177144_ok]
  decide +kernel
def t142714 : CertTree := (.conflictDup 2 5 7 10)
theorem t142714_ok : checkTreeNode 11 72 11 [2,0,1,5,10,8,0,9,3,4] [] [] t142714 = true := by
  decide +kernel
def t142713 : CertTree := (.conflictDup 1 4 7 10)
theorem t142713_ok : checkTreeNode 11 72 11 [2,10,1,5,0,8,0,9,3,4] [] [] t142713 = true := by
  decide +kernel
def t142712 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142712_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,0,9,3,4] [10] [] t142712 = true := by
  decide +kernel
def t142711 : CertTree := (.conflictDup 5 7 7 10)
theorem t142711_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,9,10,3,4] [] [] t142711 = true := by
  decide +kernel
def t142710 : CertTree := (.branch false t177139 [(1,t177140),(7,t177141)])
theorem t142710_ok : checkTreeNode 11 72 11 [2,0,1,5,10,8,9,0,3,4] [] [] t142710 = true := by
  dsimp only [t142710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177139_ok,t177140_ok,t177141_ok]
  decide +kernel
def t142709 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t142709_ok : checkTreeNode 11 72 11 [2,10,1,5,0,8,9,0,3,4] [] [] t142709 = true := by
  decide +kernel
def t142708 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142708_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,9,0,3,4] [10] [] t142708 = true := by
  decide +kernel
def t142707 : CertTree := (.conflictDup 4 6 7 10)
theorem t142707_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,0,10,3,4] [] [] t142707 = true := by
  decide +kernel
def t142706 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t142706_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,10,0,3,4] [] [] t142706 = true := by
  decide +kernel
def t142705 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t142705_ok : checkTreeNode 11 72 11 [2,10,1,5,9,8,0,0,3,4] [] [] t142705 = true := by
  decide +kernel
def t142704 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t142704_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,0,0,3,4] [10] [] t142704 = true := by
  decide +kernel
def t103310 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t103310_ok : checkTreeNode 11 72 10 [2,0,1,0,0,6,9,5,3,4] [] [] t103310 = true := by
  decide +kernel
def t103309 : CertTree := (.branch false t142753 [(1,t142754),(3,t142755),(6,t142756)])
theorem t103309_ok : checkTreeNode 11 72 10 [2,0,1,0,9,6,0,5,3,4] [] [] t103309 = true := by
  dsimp only [t103309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142753_ok,t142754_ok,t142755_ok,t142756_ok]
  decide +kernel
def t103308 : CertTree := (.advance 2 4 t142752)
theorem t103308_ok : checkTreeNode 11 72 10 [2,0,1,9,0,6,0,5,3,4] [] [] t103308 = true := by
  dsimp only [t103308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142752_ok]
  decide +kernel
def t103307 : CertTree := (.conflictDup 0 3 7 10)
theorem t103307_ok : checkTreeNode 11 72 10 [2,9,1,0,0,6,0,5,3,4] [] [] t103307 = true := by
  decide +kernel
def t103306 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103306_ok : checkTreeNode 11 72 10 [2,0,1,0,0,6,0,5,3,4] [9] [] t103306 = true := by
  decide +kernel
def t103305 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t103305_ok : checkTreeNode 11 72 10 [2,0,1,0,6,0,9,5,3,4] [] [] t103305 = true := by
  decide +kernel
def t103304 : CertTree := (.branch false t142748 [(1,t142749),(3,t142750),(6,t142751)])
theorem t103304_ok : checkTreeNode 11 72 10 [2,0,1,0,6,9,0,5,3,4] [] [] t103304 = true := by
  dsimp only [t103304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142748_ok,t142749_ok,t142750_ok,t142751_ok]
  decide +kernel
def t103303 : CertTree := (.dual 4 [(1,p 0x4cd18c50e1882),(1,p 0x1e318c),(1,p 0x318c)] [])
theorem t103303_ok : checkTreeNode 11 72 10 [2,0,1,9,6,0,0,5,3,4] [] [] t103303 = true := by
  decide +kernel
def t103302 : CertTree := (.conflictDup 0 3 7 10)
theorem t103302_ok : checkTreeNode 11 72 10 [2,9,1,0,6,0,0,5,3,4] [] [] t103302 = true := by
  decide +kernel
def t103301 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t103301_ok : checkTreeNode 11 72 10 [2,0,1,0,6,0,0,5,3,4] [9] [] t103301 = true := by
  decide +kernel
def t103300 : CertTree := (.conflictDup 4 6 6 8)
theorem t103300_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,5,9,3,4] [] [] t103300 = true := by
  decide +kernel
def t103299 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103299_ok : checkTreeNode 11 72 10 [2,0,1,9,8,6,5,0,3,4] [] [] t103299 = true := by
  decide +kernel
def t103298 : CertTree := (.conflictDup 0 2 5 7)
theorem t103298_ok : checkTreeNode 11 72 10 [2,9,1,0,8,6,5,0,3,4] [] [] t103298 = true := by
  decide +kernel
def t103297 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103297_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,5,0,3,4] [9] [] t103297 = true := by
  decide +kernel
def t103296 : CertTree := (.branch false t142744 [(1,t142745),(4,t142746),(7,t142747)])
theorem t103296_ok : checkTreeNode 11 72 10 [2,0,1,8,0,6,5,0,3,4] [] [] t103296 = true := by
  dsimp only [t103296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142744_ok,t142745_ok,t142746_ok,t142747_ok]
  decide +kernel
def t103295 : CertTree := (.conflictDup 4 6 6 8)
theorem t103295_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,5,9,3,4] [] [] t103295 = true := by
  decide +kernel
def t103294 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103294_ok : checkTreeNode 11 72 10 [2,0,1,9,6,8,5,0,3,4] [] [] t103294 = true := by
  decide +kernel
def t103293 : CertTree := (.advance 1 3 t142743)
theorem t103293_ok : checkTreeNode 11 72 10 [2,9,1,0,6,8,5,0,3,4] [] [] t103293 = true := by
  dsimp only [t103293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142743_ok]
  decide +kernel
def t103292 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103292_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,5,0,3,4] [9] [] t103292 = true := by
  decide +kernel
def t103291 : CertTree := (.branch false t142739 [(1,t142740),(5,t142741),(7,t142742)])
theorem t103291_ok : checkTreeNode 11 72 10 [2,0,1,8,6,0,5,0,3,4] [] [] t103291 = true := by
  dsimp only [t103291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142739_ok,t142740_ok,t142741_ok,t142742_ok]
  decide +kernel
def t103290 : CertTree := (.advance 0 2 t142738)
theorem t103290_ok : checkTreeNode 11 72 10 [2,8,1,0,6,0,5,0,3,4] [] [] t103290 = true := by
  dsimp only [t103290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142738_ok]
  decide +kernel
def t103289 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t103289_ok : checkTreeNode 11 72 10 [2,0,1,0,8,5,6,9,3,4] [] [] t103289 = true := by
  decide +kernel
def t103288 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103288_ok : checkTreeNode 11 72 10 [2,0,1,9,8,5,6,0,3,4] [] [] t103288 = true := by
  decide +kernel
def t103287 : CertTree := (.conflictDup 0 2 5 7)
theorem t103287_ok : checkTreeNode 11 72 10 [2,9,1,0,8,5,6,0,3,4] [] [] t103287 = true := by
  decide +kernel
def t103286 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103286_ok : checkTreeNode 11 72 10 [2,0,1,0,8,5,6,0,3,4] [9] [] t103286 = true := by
  decide +kernel
def t103285 : CertTree := (.branch false t142734 [(1,t142735),(4,t142736),(7,t142737)])
theorem t103285_ok : checkTreeNode 11 72 10 [2,0,1,8,0,5,6,0,3,4] [] [] t103285 = true := by
  dsimp only [t103285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142734_ok,t142735_ok,t142736_ok,t142737_ok]
  decide +kernel
def t103284 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t103284_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,8,9,3,4] [] [] t103284 = true := by
  decide +kernel
def t103283 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t103283_ok : checkTreeNode 11 72 10 [2,0,1,9,6,5,8,0,3,4] [] [] t103283 = true := by
  decide +kernel
def t103282 : CertTree := (.conflictDup 0 2 4 6)
theorem t103282_ok : checkTreeNode 11 72 10 [2,9,1,0,6,5,8,0,3,4] [] [] t103282 = true := by
  decide +kernel
def t103281 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103281_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,8,0,3,4] [9] [] t103281 = true := by
  decide +kernel
def t103280 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t103280_ok : checkTreeNode 11 72 10 [2,0,1,0,5,8,6,9,3,4] [] [] t103280 = true := by
  decide +kernel
def t103279 : CertTree := (.conflictDup 3 5 5 7)
theorem t103279_ok : checkTreeNode 11 72 10 [2,0,1,9,5,8,6,0,3,4] [] [] t103279 = true := by
  decide +kernel
def t103278 : CertTree := (.advance 1 3 t142733)
theorem t103278_ok : checkTreeNode 11 72 10 [2,9,1,0,5,8,6,0,3,4] [] [] t103278 = true := by
  dsimp only [t103278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142733_ok]
  decide +kernel
def t103277 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103277_ok : checkTreeNode 11 72 10 [2,0,1,0,5,8,6,0,3,4] [9] [] t103277 = true := by
  decide +kernel
def t103276 : CertTree := (.branch false t142729 [(1,t142730),(5,t142731),(7,t142732)])
theorem t103276_ok : checkTreeNode 11 72 10 [2,0,1,8,5,0,6,0,3,4] [] [] t103276 = true := by
  dsimp only [t103276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142729_ok,t142730_ok,t142731_ok,t142732_ok]
  decide +kernel
def t103275 : CertTree := (.advance 0 2 t142728)
theorem t103275_ok : checkTreeNode 11 72 10 [2,8,1,0,5,0,6,0,3,4] [] [] t103275 = true := by
  dsimp only [t103275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142728_ok]
  decide +kernel
def t103274 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t103274_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,8,9,3,4] [] [] t103274 = true := by
  decide +kernel
def t103273 : CertTree := (.conflictDup 3 5 5 7)
theorem t103273_ok : checkTreeNode 11 72 10 [2,0,1,9,5,6,8,0,3,4] [] [] t103273 = true := by
  decide +kernel
def t103272 : CertTree := (.conflictDup 0 2 4 6)
theorem t103272_ok : checkTreeNode 11 72 10 [2,9,1,0,5,6,8,0,3,4] [] [] t103272 = true := by
  decide +kernel
def t103271 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103271_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,8,0,3,4] [9] [] t103271 = true := by
  decide +kernel
def t103270 : CertTree := (.branch false t142724 [(1,t142725),(4,t142726),(5,t142727)])
theorem t103270_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,8,9,3,4] [] [] t103270 = true := by
  dsimp only [t103270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142724_ok,t142725_ok,t142726_ok,t142727_ok]
  decide +kernel
def t103269 : CertTree := (.branch false t142720 [(1,t142721),(4,t142722),(7,t142723)])
theorem t103269_ok : checkTreeNode 11 72 10 [2,0,1,5,0,9,8,0,3,4] [] [] t103269 = true := by
  dsimp only [t103269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142720_ok,t142721_ok,t142722_ok,t142723_ok]
  decide +kernel
def t103268 : CertTree := (.branch false t142716 [(1,t142717),(5,t142718),(7,t142719)])
theorem t103268_ok : checkTreeNode 11 72 10 [2,0,1,5,9,0,8,0,3,4] [] [] t103268 = true := by
  dsimp only [t103268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142716_ok,t142717_ok,t142718_ok,t142719_ok]
  decide +kernel
def t103267 : CertTree := (.dual 3 [(1,p 0xa42079a2948)] [])
theorem t103267_ok : checkTreeNode 11 72 10 [2,9,1,5,0,0,8,0,3,4] [] [] t103267 = true := by
  decide +kernel
def t103266 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103266_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,8,0,3,4] [9] [] t103266 = true := by
  decide +kernel
def t103265 : CertTree := (.branch false t142712 [(1,t142713),(4,t142714),(6,t142715)])
theorem t103265_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,0,9,3,4] [] [] t103265 = true := by
  dsimp only [t103265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142712_ok,t142713_ok,t142714_ok,t142715_ok]
  decide +kernel
def t103264 : CertTree := (.branch false t142708 [(1,t142709),(4,t142710),(7,t142711)])
theorem t103264_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,9,0,3,4] [] [] t103264 = true := by
  dsimp only [t103264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142708_ok,t142709_ok,t142710_ok,t142711_ok]
  decide +kernel
def t103263 : CertTree := (.branch false t142704 [(1,t142705),(6,t142706),(7,t142707)])
theorem t103263_ok : checkTreeNode 11 72 10 [2,0,1,5,9,8,0,0,3,4] [] [] t103263 = true := by
  dsimp only [t103263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142704_ok,t142705_ok,t142706_ok,t142707_ok]
  decide +kernel
def t103262 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t103262_ok : checkTreeNode 11 72 10 [2,9,1,5,0,8,0,0,3,4] [] [] t103262 = true := by
  decide +kernel
def t103261 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103261_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,0,0,3,4] [9] [] t103261 = true := by
  decide +kernel
def t64105 : CertTree := (.branch false t103306 [(1,t103307),(3,t103308),(4,t103309),(6,t103310)])
theorem t64105_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,0,5,3,4] [] [] t64105 = true := by
  dsimp only [t64105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103306_ok,t103307_ok,t103308_ok,t103309_ok,t103310_ok]
  decide +kernel
def t64104 : CertTree := (.branch false t103301 [(1,t103302),(3,t103303),(5,t103304),(6,t103305)])
theorem t64104_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,0,5,3,4] [] [] t64104 = true := by
  dsimp only [t64104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103301_ok,t103302_ok,t103303_ok,t103304_ok,t103305_ok]
  decide +kernel
def t64103 : CertTree := (.conflictDup 5 7 7 9)
theorem t64103_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,5,8,3,4] [] [] t64103 = true := by
  decide +kernel
def t64102 : CertTree := (.branch false t103297 [(1,t103298),(3,t103299),(7,t103300)])
theorem t64102_ok : checkTreeNode 11 72 9 [2,0,1,0,8,6,5,0,3,4] [] [] t64102 = true := by
  dsimp only [t64102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103297_ok,t103298_ok,t103299_ok,t103300_ok]
  decide +kernel
def t64101 : CertTree := (.advance 2 4 t103296)
theorem t64101_ok : checkTreeNode 11 72 9 [2,0,1,8,0,6,5,0,3,4] [] [] t64101 = true := by
  dsimp only [t64101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103296_ok]
  decide +kernel
def t64100 : CertTree := (.conflictDup 0 3 5 7)
theorem t64100_ok : checkTreeNode 11 72 9 [2,8,1,0,0,6,5,0,3,4] [] [] t64100 = true := by
  decide +kernel
def t64099 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64099_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,5,0,3,4] [8] [] t64099 = true := by
  decide +kernel
def t64098 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64098_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,5,8,3,4] [] [] t64098 = true := by
  decide +kernel
def t64097 : CertTree := (.branch false t103292 [(1,t103293),(3,t103294),(7,t103295)])
theorem t64097_ok : checkTreeNode 11 72 9 [2,0,1,0,6,8,5,0,3,4] [] [] t64097 = true := by
  dsimp only [t64097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103292_ok,t103293_ok,t103294_ok,t103295_ok]
  decide +kernel
def t64096 : CertTree := (.advance 2 4 t103291)
theorem t64096_ok : checkTreeNode 11 72 9 [2,0,1,8,6,0,5,0,3,4] [] [] t64096 = true := by
  dsimp only [t64096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103291_ok]
  decide +kernel
def t64095 : CertTree := (.advance 1 3 t103290)
theorem t64095_ok : checkTreeNode 11 72 9 [2,8,1,0,6,0,5,0,3,4] [] [] t64095 = true := by
  dsimp only [t64095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103290_ok]
  decide +kernel
def t64094 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64094_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,5,0,3,4] [8] [] t64094 = true := by
  decide +kernel
def t64093 : CertTree := (.conflictDup 5 7 7 10)
theorem t64093_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,8,6,3,4] [] [] t64093 = true := by
  decide +kernel
def t64092 : CertTree := (.conflictDup 4 6 7 10)
theorem t64092_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,0,6,3,4] [] [] t64092 = true := by
  decide +kernel
def t64091 : CertTree := (.conflictDup 2 4 7 9)
theorem t64091_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,0,6,3,4] [] [] t64091 = true := by
  decide +kernel
def t64090 : CertTree := (.conflictDup 1 3 7 9)
theorem t64090_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,0,6,3,4] [] [] t64090 = true := by
  decide +kernel
def t64089 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64089_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,0,6,3,4] [8] [] t64089 = true := by
  decide +kernel
def t64088 : CertTree := (.conflictDup 5 7 7 9)
theorem t64088_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,6,8,3,4] [] [] t64088 = true := by
  decide +kernel
def t64087 : CertTree := (.branch false t103286 [(1,t103287),(3,t103288),(7,t103289)])
theorem t64087_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,6,0,3,4] [] [] t64087 = true := by
  dsimp only [t64087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103286_ok,t103287_ok,t103288_ok,t103289_ok]
  decide +kernel
def t64086 : CertTree := (.advance 2 4 t103285)
theorem t64086_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,6,0,3,4] [] [] t64086 = true := by
  dsimp only [t64086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103285_ok]
  decide +kernel
def t64085 : CertTree := (.conflictDup 0 3 5 7)
theorem t64085_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,6,0,3,4] [] [] t64085 = true := by
  decide +kernel
def t64084 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64084_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,6,0,3,4] [8] [] t64084 = true := by
  decide +kernel
def t64083 : CertTree := (.conflictDup 4 6 7 9)
theorem t64083_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,0,8,3,4] [] [] t64083 = true := by
  decide +kernel
def t64082 : CertTree := (.branch false t103281 [(1,t103282),(3,t103283),(7,t103284)])
theorem t64082_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,8,0,3,4] [] [] t64082 = true := by
  dsimp only [t64082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103281_ok,t103282_ok,t103283_ok,t103284_ok]
  decide +kernel
def t64081 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t64081_ok : checkTreeNode 11 72 9 [2,0,1,8,6,5,0,0,3,4] [] [] t64081 = true := by
  decide +kernel
def t64080 : CertTree := (.conflictDup 0 3 4 6)
theorem t64080_ok : checkTreeNode 11 72 9 [2,8,1,0,6,5,0,0,3,4] [] [] t64080 = true := by
  decide +kernel
def t64079 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64079_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,0,0,3,4] [8] [] t64079 = true := by
  decide +kernel
def t64078 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64078_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,8,6,3,4] [] [] t64078 = true := by
  decide +kernel
def t64077 : CertTree := (.conflictDup 4 6 7 10)
theorem t64077_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,0,6,3,4] [] [] t64077 = true := by
  decide +kernel
def t64076 : CertTree := (.conflictDup 3 5 7 10)
theorem t64076_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,0,6,3,4] [] [] t64076 = true := by
  decide +kernel
def t64075 : CertTree := (.conflictDup 1 3 7 9)
theorem t64075_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,0,6,3,4] [] [] t64075 = true := by
  decide +kernel
def t64074 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64074_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,0,6,3,4] [8] [] t64074 = true := by
  decide +kernel
def t64073 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64073_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,6,8,3,4] [] [] t64073 = true := by
  decide +kernel
def t64072 : CertTree := (.branch false t103277 [(1,t103278),(3,t103279),(7,t103280)])
theorem t64072_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,6,0,3,4] [] [] t64072 = true := by
  dsimp only [t64072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103277_ok,t103278_ok,t103279_ok,t103280_ok]
  decide +kernel
def t64071 : CertTree := (.advance 2 4 t103276)
theorem t64071_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,6,0,3,4] [] [] t64071 = true := by
  dsimp only [t64071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103276_ok]
  decide +kernel
def t64070 : CertTree := (.advance 1 3 t103275)
theorem t64070_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,6,0,3,4] [] [] t64070 = true := by
  dsimp only [t64070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103275_ok]
  decide +kernel
def t64069 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64069_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,6,0,3,4] [8] [] t64069 = true := by
  decide +kernel
def t64068 : CertTree := (.conflictDup 4 6 7 9)
theorem t64068_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,0,8,3,4] [] [] t64068 = true := by
  decide +kernel
def t64067 : CertTree := (.branch false t103271 [(1,t103272),(3,t103273),(7,t103274)])
theorem t64067_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,8,0,3,4] [] [] t64067 = true := by
  dsimp only [t64067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103271_ok,t103272_ok,t103273_ok,t103274_ok]
  decide +kernel
def t64066 : CertTree := (.dual 9999 [(625,p 0x2aa94730939439c81ce31a3082),(937,p 0x54f1ce60e1882)] [])
theorem t64066_ok : checkTreeNode 11 72 9 [2,0,1,8,5,6,0,0,3,4] [] [] t64066 = true := by
  decide +kernel
def t64065 : CertTree := (.conflictDup 0 3 4 6)
theorem t64065_ok : checkTreeNode 11 72 9 [2,8,1,0,5,6,0,0,3,4] [] [] t64065 = true := by
  decide +kernel
def t64064 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64064_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,0,0,3,4] [8] [] t64064 = true := by
  decide +kernel
def t64063 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t64063_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,0,8,3,4] [] [] t64063 = true := by
  decide +kernel
def t64062 : CertTree := (.branch false t103266 [(1,t103267),(4,t103268),(5,t103269),(7,t103270)])
theorem t64062_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,8,0,3,4] [] [] t64062 = true := by
  dsimp only [t64062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103266_ok,t103267_ok,t103268_ok,t103269_ok,t103270_ok]
  decide +kernel
def t64061 : CertTree := (.branch false t103261 [(1,t103262),(4,t103263),(6,t103264),(7,t103265)])
theorem t64061_ok : checkTreeNode 11 72 9 [2,0,1,5,0,8,0,0,3,4] [] [] t64061 = true := by
  dsimp only [t64061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103261_ok,t103262_ok,t103263_ok,t103264_ok,t103265_ok]
  decide +kernel
def t64060 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t64060_ok : checkTreeNode 11 72 9 [2,0,1,5,8,0,0,0,3,4] [] [] t64060 = true := by
  decide +kernel
def t64059 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t64059_ok : checkTreeNode 11 72 9 [2,8,1,5,0,0,0,0,3,4] [] [] t64059 = true := by
  decide +kernel
def t64058 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t64058_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,0,0,3,4] [8] [] t64058 = true := by
  decide +kernel
def t33002 : CertTree := (.advance 7 9 t64105)
theorem t33002_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,5,3,4] [] [] t33002 = true := by
  dsimp only [t33002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64105_ok]
  decide +kernel
def t33001 : CertTree := (.advance 7 9 t64104)
theorem t33001_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,5,3,4] [] [] t33001 = true := by
  dsimp only [t33001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64104_ok]
  decide +kernel
def t33000 : CertTree := (.branch false t64099 [(1,t64100),(3,t64101),(4,t64102),(7,t64103)])
theorem t33000_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,5,0,3,4] [] [] t33000 = true := by
  dsimp only [t33000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64099_ok,t64100_ok,t64101_ok,t64102_ok,t64103_ok]
  decide +kernel
def t32999 : CertTree := (.branch false t64094 [(1,t64095),(3,t64096),(5,t64097),(7,t64098)])
theorem t32999_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,5,0,3,4] [] [] t32999 = true := by
  dsimp only [t32999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64094_ok,t64095_ok,t64096_ok,t64097_ok,t64098_ok]
  decide +kernel
def t32998 : CertTree := (.branch false t64089 [(1,t64090),(3,t64091),(4,t64092),(6,t64093)])
theorem t32998_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,6,3,4] [] [] t32998 = true := by
  dsimp only [t32998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64089_ok,t64090_ok,t64091_ok,t64092_ok,t64093_ok]
  decide +kernel
def t32997 : CertTree := (.branch false t64084 [(1,t64085),(3,t64086),(4,t64087),(7,t64088)])
theorem t32997_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,6,0,3,4] [] [] t32997 = true := by
  dsimp only [t32997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64084_ok,t64085_ok,t64086_ok,t64087_ok,t64088_ok]
  decide +kernel
def t32996 : CertTree := (.branch false t64079 [(1,t64080),(3,t64081),(6,t64082),(7,t64083)])
theorem t32996_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,0,3,4] [] [] t32996 = true := by
  dsimp only [t32996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64079_ok,t64080_ok,t64081_ok,t64082_ok,t64083_ok]
  decide +kernel
def t32995 : CertTree := (.branch false t64074 [(1,t64075),(3,t64076),(5,t64077),(6,t64078)])
theorem t32995_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,6,3,4] [] [] t32995 = true := by
  dsimp only [t32995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64074_ok,t64075_ok,t64076_ok,t64077_ok,t64078_ok]
  decide +kernel
def t32994 : CertTree := (.branch false t64069 [(1,t64070),(3,t64071),(5,t64072),(7,t64073)])
theorem t32994_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,6,0,3,4] [] [] t32994 = true := by
  dsimp only [t32994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64069_ok,t64070_ok,t64071_ok,t64072_ok,t64073_ok]
  decide +kernel
def t32993 : CertTree := (.branch false t64064 [(1,t64065),(3,t64066),(6,t64067),(7,t64068)])
theorem t32993_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,0,3,4] [] [] t32993 = true := by
  dsimp only [t32993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64064_ok,t64065_ok,t64066_ok,t64067_ok,t64068_ok]
  decide +kernel
def t32992 : CertTree := (.branch false t64058 [(1,t64059),(4,t64060),(5,t64061),(6,t64062),(7,t64063)])
theorem t32992_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,0,0,3,4] [] [] t32992 = true := by
  dsimp only [t32992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64058_ok,t64059_ok,t64060_ok,t64061_ok,t64062_ok,t64063_ok]
  decide +kernel
def t14234 : CertTree := (.dual 4 [(1,p 0xf34b14830e1882)] [])
theorem t14234_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,5,3,4] [] [] t14234 = true := by
  decide +kernel
def t14233 : CertTree := (.advance 8 10 t33002)
theorem t14233_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,5,3,4] [] [] t14233 = true := by
  dsimp only [t14233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33002_ok]
  decide +kernel
def t14232 : CertTree := (.advance 8 10 t33001)
theorem t14232_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,5,3,4] [] [] t14232 = true := by
  dsimp only [t14232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33001_ok]
  decide +kernel
def t14231 : CertTree := (.conflictDup 2 4 8 10)
theorem t14231_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,5,3,4] [] [] t14231 = true := by
  decide +kernel
def t14230 : CertTree := (.conflictDup 1 3 8 10)
theorem t14230_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,5,3,4] [] [] t14230 = true := by
  decide +kernel
def t14229 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14229_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,5,3,4] [6] [] t14229 = true := by
  decide +kernel
def t14228 : CertTree := (.dual 4 [(1,p 0xf34b14830e1882)] [])
theorem t14228_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,6,3,4] [] [] t14228 = true := by
  decide +kernel
def t14227 : CertTree := (.advance 8 10 t33000)
theorem t14227_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,5,0,3,4] [] [] t14227 = true := by
  dsimp only [t14227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33000_ok]
  decide +kernel
def t14226 : CertTree := (.advance 8 10 t32999)
theorem t14226_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,5,0,3,4] [] [] t14226 = true := by
  dsimp only [t14226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32999_ok]
  decide +kernel
def t14225 : CertTree := (.conflictDup 2 4 8 10)
theorem t14225_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,5,0,3,4] [] [] t14225 = true := by
  decide +kernel
def t14224 : CertTree := (.conflictDup 1 3 8 10)
theorem t14224_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,5,0,3,4] [] [] t14224 = true := by
  decide +kernel
def t14223 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14223_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,0,3,4] [6] [] t14223 = true := by
  decide +kernel
def t14222 : CertTree := (.advance 8 10 t32998)
theorem t14222_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,6,3,4] [] [] t14222 = true := by
  dsimp only [t14222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32998_ok]
  decide +kernel
def t14221 : CertTree := (.advance 8 10 t32997)
theorem t14221_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,0,3,4] [] [] t14221 = true := by
  dsimp only [t14221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32997_ok]
  decide +kernel
def t14220 : CertTree := (.advance 8 10 t32996)
theorem t14220_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,0,3,4] [] [] t14220 = true := by
  dsimp only [t14220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32996_ok]
  decide +kernel
def t14219 : CertTree := (.conflictDup 2 4 8 10)
theorem t14219_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,0,3,4] [] [] t14219 = true := by
  decide +kernel
def t14218 : CertTree := (.conflictDup 1 3 8 10)
theorem t14218_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,0,3,4] [] [] t14218 = true := by
  decide +kernel
def t14217 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14217_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,0,3,4] [6] [] t14217 = true := by
  decide +kernel
def t14216 : CertTree := (.advance 8 10 t32995)
theorem t14216_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,6,3,4] [] [] t14216 = true := by
  dsimp only [t14216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32995_ok]
  decide +kernel
def t14215 : CertTree := (.advance 8 10 t32994)
theorem t14215_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,0,3,4] [] [] t14215 = true := by
  dsimp only [t14215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32994_ok]
  decide +kernel
def t14214 : CertTree := (.advance 8 10 t32993)
theorem t14214_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,0,3,4] [] [] t14214 = true := by
  dsimp only [t14214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32993_ok]
  decide +kernel
def t14213 : CertTree := (.conflictDup 2 4 8 10)
theorem t14213_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,0,3,4] [] [] t14213 = true := by
  decide +kernel
def t14212 : CertTree := (.conflictDup 1 3 8 10)
theorem t14212_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,0,3,4] [] [] t14212 = true := by
  decide +kernel
def t14211 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14211_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,0,3,4] [6] [] t14211 = true := by
  decide +kernel
def t14210 : CertTree := (.advance 8 10 t32992)
theorem t14210_ok : checkTreeNode 11 72 7 [2,0,1,5,0,0,0,0,3,4] [] [] t14210 = true := by
  dsimp only [t14210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32992_ok]
  decide +kernel
def t4673 : CertTree := (.branch false t14229 [(1,t14230),(3,t14231),(4,t14232),(5,t14233),(6,t14234)])
theorem t4673_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,5,3,4] [] [] t4673 = true := by
  dsimp only [t4673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14229_ok,t14230_ok,t14231_ok,t14232_ok,t14233_ok,t14234_ok]
  decide +kernel
def t4672 : CertTree := (.branch false t14223 [(1,t14224),(3,t14225),(4,t14226),(5,t14227),(7,t14228)])
theorem t4672_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,0,3,4] [] [] t4672 = true := by
  dsimp only [t4672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14223_ok,t14224_ok,t14225_ok,t14226_ok,t14227_ok,t14228_ok]
  decide +kernel
def t4671 : CertTree := (.branch false t14217 [(1,t14218),(3,t14219),(4,t14220),(6,t14221),(7,t14222)])
theorem t4671_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,0,3,4] [] [] t4671 = true := by
  dsimp only [t4671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14217_ok,t14218_ok,t14219_ok,t14220_ok,t14221_ok,t14222_ok]
  decide +kernel
def t4670 : CertTree := (.branch false t14211 [(1,t14212),(3,t14213),(5,t14214),(6,t14215),(7,t14216)])
theorem t4670_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,0,3,4] [] [] t4670 = true := by
  dsimp only [t4670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14211_ok,t14212_ok,t14213_ok,t14214_ok,t14215_ok,t14216_ok]
  decide +kernel
def t4669 : CertTree := (.advance 2 4 t14210)
theorem t4669_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,0,3,4] [] [] t4669 = true := by
  dsimp only [t4669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14210_ok]
  decide +kernel
def t4668 : CertTree := (.conflictDup 0 2 8 10)
theorem t4668_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,0,3,4] [] [] t4668 = true := by
  decide +kernel
def t4667 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4667_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,0,3,4] [5] [] t4667 = true := by
  decide +kernel
def t1176 : CertTree := (.dual 30 [(1,p 0x55555544f1883162882),(2,p 0x5555513cd1483122082),(2,p 0x1554f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t1176_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,0,0,3] [4] [] t1176 = true := by
  decide +kernel
def t1175 : CertTree := (.branch false t4667 [(1,t4668),(3,t4669),(4,t4670),(5,t4671),(6,t4672),(7,t4673)])
theorem t1175_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,0,3,4] [] [] t1175 = true := by
  dsimp only [t1175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4667_ok,t4668_ok,t4669_ok,t4670_ok,t4671_ok,t4672_ok,t4673_ok]
  decide +kernel
end Pure11L72
