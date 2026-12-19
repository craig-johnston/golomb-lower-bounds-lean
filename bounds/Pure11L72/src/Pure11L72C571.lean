import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230523 : CertTree := (.conflictDup 1 4 7 10)
theorem t230523_ok : checkTreeNode 11 72 19 [2,9,1,15,6,8,5,18,4,3] [17] [] t230523 = true := by
  decide +kernel
def t230522 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230522_ok : checkTreeNode 11 72 19 [2,9,1,15,6,8,5,0,4,3] [18,17] [] t230522 = true := by
  decide +kernel
def t230219 : CertTree := (.conflictDup 3 5 7 9)
theorem t230219_ok : checkTreeNode 11 72 18 [2,9,1,15,6,8,5,17,4,3] [] [] t230219 = true := by
  decide +kernel
def t230218 : CertTree := (.branch false t230522 [(7,t230523)])
theorem t230218_ok : checkTreeNode 11 72 18 [2,9,1,15,6,8,5,0,4,3] [17] [] t230218 = true := by
  dsimp only [t230218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230522_ok,t230523_ok]
  decide +kernel
def t230217 : CertTree := (.conflictDup 3 5 7 10)
theorem t230217_ok : checkTreeNode 11 72 18 [2,9,1,17,6,8,5,16,4,3] [15] [] t230217 = true := by
  decide +kernel
def t230216 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230216_ok : checkTreeNode 11 72 18 [2,9,1,0,6,8,5,16,4,3] [17,15] [] t230216 = true := by
  decide +kernel
def t229601 : CertTree := (.conflictDup 0 4 7 10)
theorem t229601_ok : checkTreeNode 11 72 17 [3,10,1,8,15,5,7,16,2,4] [] [] t229601 = true := by
  decide +kernel
def t229600 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229600_ok : checkTreeNode 11 72 17 [3,10,1,8,15,5,7,0,2,4] [16] [] t229600 = true := by
  decide +kernel
def t229589 : CertTree := (.branch false t230218 [(7,t230219)])
theorem t229589_ok : checkTreeNode 11 72 17 [2,9,1,15,6,8,5,0,4,3] [] [] t229589 = true := by
  dsimp only [t229589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230218_ok,t230219_ok]
  decide +kernel
def t229588 : CertTree := (.branch false t230216 [(3,t230217)])
theorem t229588_ok : checkTreeNode 11 72 17 [2,9,1,0,6,8,5,16,4,3] [15] [] t229588 = true := by
  dsimp only [t229588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230216_ok,t230217_ok]
  decide +kernel
def t229587 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t229587_ok : checkTreeNode 11 72 17 [2,9,1,16,6,8,5,0,4,3] [15] [] t229587 = true := by
  decide +kernel
def t229586 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t229586_ok : checkTreeNode 11 72 17 [2,9,1,0,6,8,5,0,4,3] [16,15] [] t229586 = true := by
  decide +kernel
def t227996 : CertTree := (.conflictDup 0 4 6 8)
theorem t227996_ok : checkTreeNode 11 72 16 [3,10,1,8,0,5,7,15,2,4] [] [] t227996 = true := by
  decide +kernel
def t227995 : CertTree := (.branch false t229600 [(7,t229601)])
theorem t227995_ok : checkTreeNode 11 72 16 [3,10,1,8,15,5,7,0,2,4] [] [] t227995 = true := by
  dsimp only [t227995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229600_ok,t229601_ok]
  decide +kernel
def t227994 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t227994_ok : checkTreeNode 11 72 16 [3,10,1,8,0,5,7,0,2,4] [15] [] t227994 = true := by
  decide +kernel
def t227962 : CertTree := (.conflictDup 4 7 7 9)
theorem t227962_ok : checkTreeNode 11 72 16 [2,9,1,0,6,8,5,15,4,3] [] [] t227962 = true := by
  decide +kernel
def t227961 : CertTree := (.advance 2 4 t229589)
theorem t227961_ok : checkTreeNode 11 72 16 [2,9,1,15,6,8,5,0,4,3] [] [] t227961 = true := by
  dsimp only [t227961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229589_ok]
  decide +kernel
def t227960 : CertTree := (.branch false t229586 [(3,t229587),(7,t229588)])
theorem t227960_ok : checkTreeNode 11 72 16 [2,9,1,0,6,8,5,0,4,3] [15] [] t227960 = true := by
  dsimp only [t227960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229586_ok,t229587_ok,t229588_ok]
  decide +kernel
def t227959 : CertTree := (.conflictDup 1 4 7 10)
theorem t227959_ok : checkTreeNode 11 72 16 [2,8,1,13,6,12,5,15,4,3] [] [] t227959 = true := by
  decide +kernel
def t227958 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227958_ok : checkTreeNode 11 72 16 [2,8,1,13,6,12,5,0,4,3] [15] [] t227958 = true := by
  decide +kernel
def t224856 : CertTree := (.branch false t227994 [(4,t227995),(7,t227996)])
theorem t224856_ok : checkTreeNode 11 72 15 [3,10,1,8,0,5,7,0,2,4] [] [] t224856 = true := by
  dsimp only [t224856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227994_ok,t227995_ok,t227996_ok]
  decide +kernel
def t224855 : CertTree := (.conflictDup 3 5 7 10)
theorem t224855_ok : checkTreeNode 11 72 15 [3,7,1,14,5,12,9,13,2,4] [] [] t224855 = true := by
  decide +kernel
def t224854 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224854_ok : checkTreeNode 11 72 15 [3,7,1,0,5,12,9,13,2,4] [14] [] t224854 = true := by
  decide +kernel
def t224816 : CertTree := (.branch false t227960 [(3,t227961),(7,t227962)])
theorem t224816_ok : checkTreeNode 11 72 15 [2,9,1,0,6,8,5,0,4,3] [] [] t224816 = true := by
  dsimp only [t224816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227960_ok,t227961_ok,t227962_ok]
  decide +kernel
def t224815 : CertTree := (.branch false t227958 [(7,t227959)])
theorem t224815_ok : checkTreeNode 11 72 15 [2,8,1,13,6,12,5,0,4,3] [] [] t224815 = true := by
  dsimp only [t224815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227958_ok,t227959_ok]
  decide +kernel
def t224814 : CertTree := (.conflictDup 1 4 7 10)
theorem t224814_ok : checkTreeNode 11 72 15 [2,8,1,12,6,0,5,14,4,3] [] [] t224814 = true := by
  decide +kernel
def t224813 : CertTree := (.conflictDup 2 5 5 7)
theorem t224813_ok : checkTreeNode 11 72 15 [2,8,1,12,6,14,5,0,4,3] [] [] t224813 = true := by
  decide +kernel
def t224812 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224812_ok : checkTreeNode 11 72 15 [2,8,1,12,6,0,5,0,4,3] [14] [] t224812 = true := by
  decide +kernel
def t217890 : CertTree := (.advance 0 3 t224856)
theorem t217890_ok : checkTreeNode 11 72 14 [3,10,1,8,0,5,7,0,2,4] [] [] t217890 = true := by
  dsimp only [t217890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224856_ok]
  decide +kernel
def t217889 : CertTree := (.conflictDup 4 6 7 9)
theorem t217889_ok : checkTreeNode 11 72 14 [3,8,1,0,5,10,7,13,2,4] [] [] t217889 = true := by
  decide +kernel
def t217888 : CertTree := (.conflictDup 1 4 4 7)
theorem t217888_ok : checkTreeNode 11 72 14 [3,8,1,13,5,10,7,0,2,4] [] [] t217888 = true := by
  decide +kernel
def t217887 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217887_ok : checkTreeNode 11 72 14 [3,8,1,0,5,10,7,0,2,4] [13] [] t217887 = true := by
  decide +kernel
def t217886 : CertTree := (.conflictDup 4 6 7 10)
theorem t217886_ok : checkTreeNode 11 72 14 [3,7,1,0,5,13,9,12,2,4] [] [] t217886 = true := by
  decide +kernel
def t217885 : CertTree := (.conflictDup 3 5 7 10)
theorem t217885_ok : checkTreeNode 11 72 14 [3,7,1,13,5,0,9,12,2,4] [] [] t217885 = true := by
  decide +kernel
def t217884 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t217884_ok : checkTreeNode 11 72 14 [3,7,1,0,5,0,9,12,2,4] [13] [] t217884 = true := by
  decide +kernel
def t217883 : CertTree := (.branch false t224854 [(3,t224855)])
theorem t217883_ok : checkTreeNode 11 72 14 [3,7,1,0,5,12,9,13,2,4] [] [] t217883 = true := by
  dsimp only [t217883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224854_ok,t224855_ok]
  decide +kernel
def t217882 : CertTree := (.conflictDup 1 4 5 7)
theorem t217882_ok : checkTreeNode 11 72 14 [3,7,1,13,5,12,9,0,2,4] [] [] t217882 = true := by
  decide +kernel
def t217881 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217881_ok : checkTreeNode 11 72 14 [3,7,1,0,5,12,9,0,2,4] [13] [] t217881 = true := by
  decide +kernel
def t217774 : CertTree := (.conflictDup 2 6 6 10)
theorem t217774_ok : checkTreeNode 11 72 14 [2,0,1,10,8,6,13,5,4,3] [] [] t217774 = true := by
  decide +kernel
def t217773 : CertTree := (.conflictDup 1 3 4 6)
theorem t217773_ok : checkTreeNode 11 72 14 [2,13,1,10,8,6,0,5,4,3] [] [] t217773 = true := by
  decide +kernel
def t217772 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217772_ok : checkTreeNode 11 72 14 [2,0,1,10,8,6,0,5,4,3] [13] [] t217772 = true := by
  decide +kernel
def t217771 : CertTree := (.conflictDup 2 6 6 10)
theorem t217771_ok : checkTreeNode 11 72 14 [2,0,1,10,6,8,13,5,4,3] [] [] t217771 = true := by
  decide +kernel
def t217770 : CertTree := (.conflictDup 1 3 4 6)
theorem t217770_ok : checkTreeNode 11 72 14 [2,13,1,10,6,8,0,5,4,3] [] [] t217770 = true := by
  decide +kernel
def t217769 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217769_ok : checkTreeNode 11 72 14 [2,0,1,10,6,8,0,5,4,3] [13] [] t217769 = true := by
  decide +kernel
def t217768 : CertTree := (.advance 4 6 t224816)
theorem t217768_ok : checkTreeNode 11 72 14 [2,9,1,0,6,8,5,0,4,3] [] [] t217768 = true := by
  dsimp only [t217768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224816_ok]
  decide +kernel
def t217767 : CertTree := (.conflictDup 4 6 7 10)
theorem t217767_ok : checkTreeNode 11 72 14 [2,8,1,0,6,13,5,12,4,3] [] [] t217767 = true := by
  decide +kernel
def t217766 : CertTree := (.conflictDup 3 5 7 10)
theorem t217766_ok : checkTreeNode 11 72 14 [2,8,1,13,6,0,5,12,4,3] [] [] t217766 = true := by
  decide +kernel
def t217765 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217765_ok : checkTreeNode 11 72 14 [2,8,1,0,6,0,5,12,4,3] [13] [] t217765 = true := by
  decide +kernel
def t217764 : CertTree := (.conflictDup 5 7 7 9)
theorem t217764_ok : checkTreeNode 11 72 14 [2,8,1,0,6,12,5,13,4,3] [] [] t217764 = true := by
  decide +kernel
def t217763 : CertTree := (.advance 2 4 t224815)
theorem t217763_ok : checkTreeNode 11 72 14 [2,8,1,13,6,12,5,0,4,3] [] [] t217763 = true := by
  dsimp only [t217763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224815_ok]
  decide +kernel
def t217762 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217762_ok : checkTreeNode 11 72 14 [2,8,1,0,6,12,5,0,4,3] [13] [] t217762 = true := by
  decide +kernel
def t217761 : CertTree := (.branch false t224812 [(5,t224813),(7,t224814)])
theorem t217761_ok : checkTreeNode 11 72 14 [2,8,1,12,6,0,5,0,4,3] [] [] t217761 = true := by
  dsimp only [t217761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224812_ok,t224813_ok,t224814_ok]
  decide +kernel
def t203505 : CertTree := (.advance 0 2 t217890)
theorem t203505_ok : checkTreeNode 11 72 13 [3,10,1,8,0,5,7,0,2,4] [] [] t203505 = true := by
  dsimp only [t203505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217890_ok]
  decide +kernel
def t203504 : CertTree := (.branch false t217887 [(3,t217888),(7,t217889)])
theorem t203504_ok : checkTreeNode 11 72 13 [3,8,1,0,5,10,7,0,2,4] [] [] t203504 = true := by
  dsimp only [t203504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217887_ok,t217888_ok,t217889_ok]
  decide +kernel
def t203503 : CertTree := (.branch false t217884 [(3,t217885),(5,t217886)])
theorem t203503_ok : checkTreeNode 11 72 13 [3,7,1,0,5,0,9,12,2,4] [] [] t203503 = true := by
  dsimp only [t203503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217884_ok,t217885_ok,t217886_ok]
  decide +kernel
def t203502 : CertTree := (.branch false t217881 [(3,t217882),(7,t217883)])
theorem t203502_ok : checkTreeNode 11 72 13 [3,7,1,0,5,12,9,0,2,4] [] [] t203502 = true := by
  dsimp only [t203502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217881_ok,t217882_ok,t217883_ok]
  decide +kernel
def t203501 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203501_ok : checkTreeNode 11 72 13 [3,7,1,12,5,0,9,0,2,4] [] [] t203501 = true := by
  decide +kernel
def t203500 : CertTree := (.dual 2 [(1,p 0x4a1018c6122106)] [])
theorem t203500_ok : checkTreeNode 11 72 13 [3,7,1,0,5,0,9,0,2,4] [12] [] t203500 = true := by
  decide +kernel
def t203367 : CertTree := (.branch false t217772 [(1,t217773),(6,t217774)])
theorem t203367_ok : checkTreeNode 11 72 13 [2,0,1,10,8,6,0,5,4,3] [] [] t203367 = true := by
  dsimp only [t203367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217772_ok,t217773_ok,t217774_ok]
  decide +kernel
def t203366 : CertTree := (.branch false t217769 [(1,t217770),(6,t217771)])
theorem t203366_ok : checkTreeNode 11 72 13 [2,0,1,10,6,8,0,5,4,3] [] [] t203366 = true := by
  dsimp only [t203366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217769_ok,t217770_ok,t217771_ok]
  decide +kernel
def t203365 : CertTree := (.conflictDup 4 7 7 10)
theorem t203365_ok : checkTreeNode 11 72 13 [2,0,1,9,8,6,5,12,4,3] [] [] t203365 = true := by
  decide +kernel
def t203364 : CertTree := (.conflictDup 0 2 4 6)
theorem t203364_ok : checkTreeNode 11 72 13 [2,12,1,9,8,6,5,0,4,3] [] [] t203364 = true := by
  decide +kernel
def t203363 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203363_ok : checkTreeNode 11 72 13 [2,0,1,9,8,6,5,0,4,3] [12] [] t203363 = true := by
  decide +kernel
def t203362 : CertTree := (.conflictDup 2 5 7 10)
theorem t203362_ok : checkTreeNode 11 72 13 [2,0,1,8,10,6,5,12,4,3] [] [] t203362 = true := by
  decide +kernel
def t203361 : CertTree := (.conflictDup 1 4 4 7)
theorem t203361_ok : checkTreeNode 11 72 13 [2,12,1,8,10,6,5,0,4,3] [] [] t203361 = true := by
  decide +kernel
def t203360 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203360_ok : checkTreeNode 11 72 13 [2,0,1,8,10,6,5,0,4,3] [12] [] t203360 = true := by
  decide +kernel
def t203359 : CertTree := (.advance 5 7 t217768)
theorem t203359_ok : checkTreeNode 11 72 13 [2,9,1,0,6,8,5,0,4,3] [] [] t203359 = true := by
  dsimp only [t203359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217768_ok]
  decide +kernel
def t203358 : CertTree := (.branch false t217765 [(3,t217766),(5,t217767)])
theorem t203358_ok : checkTreeNode 11 72 13 [2,8,1,0,6,0,5,12,4,3] [] [] t203358 = true := by
  dsimp only [t203358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217765_ok,t217766_ok,t217767_ok]
  decide +kernel
def t203357 : CertTree := (.branch false t217762 [(3,t217763),(7,t217764)])
theorem t203357_ok : checkTreeNode 11 72 13 [2,8,1,0,6,12,5,0,4,3] [] [] t203357 = true := by
  dsimp only [t203357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217762_ok,t217763_ok,t217764_ok]
  decide +kernel
def t203356 : CertTree := (.advance 2 4 t217761)
theorem t203356_ok : checkTreeNode 11 72 13 [2,8,1,12,6,0,5,0,4,3] [] [] t203356 = true := by
  dsimp only [t203356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217761_ok]
  decide +kernel
def t203355 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t203355_ok : checkTreeNode 11 72 13 [2,8,1,0,6,0,5,0,4,3] [12] [] t203355 = true := by
  decide +kernel
def t177495 : CertTree := (.conflictDup 2 6 6 10)
theorem t177495_ok : checkTreeNode 11 72 12 [3,0,1,8,10,5,7,11,2,4] [] [] t177495 = true := by
  decide +kernel
def t177494 : CertTree := (.conflictDup 1 3 5 7)
theorem t177494_ok : checkTreeNode 11 72 12 [3,11,1,8,10,5,7,0,2,4] [] [] t177494 = true := by
  decide +kernel
def t177493 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177493_ok : checkTreeNode 11 72 12 [3,0,1,8,10,5,7,0,2,4] [11] [] t177493 = true := by
  decide +kernel
def t177492 : CertTree := (.advance 5 7 t203505)
theorem t177492_ok : checkTreeNode 11 72 12 [3,10,1,8,0,5,7,0,2,4] [] [] t177492 = true := by
  dsimp only [t177492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203505_ok]
  decide +kernel
def t177491 : CertTree := (.conflictDup 3 5 7 10)
theorem t177491_ok : checkTreeNode 11 72 12 [3,0,1,7,10,5,9,11,2,4] [] [] t177491 = true := by
  decide +kernel
def t177490 : CertTree := (.conflictDup 0 2 5 7)
theorem t177490_ok : checkTreeNode 11 72 12 [3,11,1,7,10,5,9,0,2,4] [] [] t177490 = true := by
  decide +kernel
def t177489 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177489_ok : checkTreeNode 11 72 12 [3,0,1,7,10,5,9,0,2,4] [11] [] t177489 = true := by
  decide +kernel
def t177488 : CertTree := (.advance 0 3 t203504)
theorem t177488_ok : checkTreeNode 11 72 12 [3,8,1,0,5,10,7,0,2,4] [] [] t177488 = true := by
  dsimp only [t177488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203504_ok]
  decide +kernel
def t177487 : CertTree := (.branch false t203500 [(3,t203501),(5,t203502),(7,t203503)])
theorem t177487_ok : checkTreeNode 11 72 12 [3,7,1,0,5,0,9,0,2,4] [] [] t177487 = true := by
  dsimp only [t177487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203500_ok,t203501_ok,t203502_ok,t203503_ok]
  decide +kernel
def t177306 : CertTree := (.advance 7 10 t203367)
theorem t177306_ok : checkTreeNode 11 72 12 [2,0,1,10,8,6,0,5,4,3] [] [] t177306 = true := by
  dsimp only [t177306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203367_ok]
  decide +kernel
def t177305 : CertTree := (.advance 7 10 t203366)
theorem t177305_ok : checkTreeNode 11 72 12 [2,0,1,10,6,8,0,5,4,3] [] [] t177305 = true := by
  dsimp only [t177305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203366_ok]
  decide +kernel
def t177304 : CertTree := (.branch false t203363 [(1,t203364),(7,t203365)])
theorem t177304_ok : checkTreeNode 11 72 12 [2,0,1,9,8,6,5,0,4,3] [] [] t177304 = true := by
  dsimp only [t177304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203363_ok,t203364_ok,t203365_ok]
  decide +kernel
def t177303 : CertTree := (.branch false t203360 [(1,t203361),(7,t203362)])
theorem t177303_ok : checkTreeNode 11 72 12 [2,0,1,8,10,6,5,0,4,3] [] [] t177303 = true := by
  dsimp only [t177303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203360_ok,t203361_ok,t203362_ok]
  decide +kernel
def t177302 : CertTree := (.advance 0 3 t203359)
theorem t177302_ok : checkTreeNode 11 72 12 [2,9,1,0,6,8,5,0,4,3] [] [] t177302 = true := by
  dsimp only [t177302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203359_ok]
  decide +kernel
def t177301 : CertTree := (.branch false t203355 [(3,t203356),(5,t203357),(7,t203358)])
theorem t177301_ok : checkTreeNode 11 72 12 [2,8,1,0,6,0,5,0,4,3] [] [] t177301 = true := by
  dsimp only [t177301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203355_ok,t203356_ok,t203357_ok,t203358_ok]
  decide +kernel
def t143231 : CertTree := (.conflictDup 5 7 7 9)
theorem t143231_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,7,10,2,4] [] [] t143231 = true := by
  decide +kernel
def t143230 : CertTree := (.branch false t177493 [(1,t177494),(7,t177495)])
theorem t143230_ok : checkTreeNode 11 72 11 [3,0,1,8,10,5,7,0,2,4] [] [] t143230 = true := by
  dsimp only [t143230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177493_ok,t177494_ok,t177495_ok]
  decide +kernel
def t143229 : CertTree := (.advance 1 3 t177492)
theorem t143229_ok : checkTreeNode 11 72 11 [3,10,1,8,0,5,7,0,2,4] [] [] t143229 = true := by
  dsimp only [t143229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177492_ok]
  decide +kernel
def t143228 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143228_ok : checkTreeNode 11 72 11 [3,0,1,8,0,5,7,0,2,4] [10] [] t143228 = true := by
  decide +kernel
def t143227 : CertTree := (.conflictDup 2 5 7 10)
theorem t143227_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,0,10,2,4] [] [] t143227 = true := by
  decide +kernel
def t143226 : CertTree := (.conflictDup 3 5 5 7)
theorem t143226_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,10,0,2,4] [] [] t143226 = true := by
  decide +kernel
def t143225 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t143225_ok : checkTreeNode 11 72 11 [3,10,1,8,7,5,0,0,2,4] [] [] t143225 = true := by
  decide +kernel
def t143224 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143224_ok : checkTreeNode 11 72 11 [3,0,1,8,7,5,0,0,2,4] [10] [] t143224 = true := by
  decide +kernel
def t143223 : CertTree := (.conflictDup 5 7 7 10)
theorem t143223_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,10,9,2,4] [] [] t143223 = true := by
  decide +kernel
def t143222 : CertTree := (.conflictDup 4 6 7 10)
theorem t143222_ok : checkTreeNode 11 72 11 [3,0,1,7,10,5,0,9,2,4] [] [] t143222 = true := by
  decide +kernel
def t143221 : CertTree := (.conflictDup 1 3 7 9)
theorem t143221_ok : checkTreeNode 11 72 11 [3,10,1,7,0,5,0,9,2,4] [] [] t143221 = true := by
  decide +kernel
def t143220 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t143220_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,0,9,2,4] [10] [] t143220 = true := by
  decide +kernel
def t143219 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143219_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,9,10,2,4] [] [] t143219 = true := by
  decide +kernel
def t143218 : CertTree := (.branch false t177489 [(1,t177490),(7,t177491)])
theorem t143218_ok : checkTreeNode 11 72 11 [3,0,1,7,10,5,9,0,2,4] [] [] t143218 = true := by
  dsimp only [t143218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177489_ok,t177490_ok,t177491_ok]
  decide +kernel
def t143217 : CertTree := (.conflictDup 0 3 5 7)
theorem t143217_ok : checkTreeNode 11 72 11 [3,10,1,7,0,5,9,0,2,4] [] [] t143217 = true := by
  decide +kernel
def t143216 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143216_ok : checkTreeNode 11 72 11 [3,0,1,7,0,5,9,0,2,4] [10] [] t143216 = true := by
  decide +kernel
def t143215 : CertTree := (.conflictDup 3 5 7 10)
theorem t143215_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,0,10,2,4] [] [] t143215 = true := by
  decide +kernel
def t143214 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143214_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,10,0,2,4] [] [] t143214 = true := by
  decide +kernel
def t143213 : CertTree := (.conflictDup 0 3 4 6)
theorem t143213_ok : checkTreeNode 11 72 11 [3,10,1,7,9,5,0,0,2,4] [] [] t143213 = true := by
  decide +kernel
def t143212 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t143212_ok : checkTreeNode 11 72 11 [3,0,1,7,9,5,0,0,2,4] [10] [] t143212 = true := by
  decide +kernel
def t143211 : CertTree := (.dual 9 [(1,p 0x3c7314318818c3121882),(1,p 0xf18c50e1882)] [])
theorem t143211_ok : checkTreeNode 11 72 11 [3,0,1,8,5,0,7,10,2,4] [] [] t143211 = true := by
  decide +kernel
def t143210 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t143210_ok : checkTreeNode 11 72 11 [3,0,1,8,5,10,7,0,2,4] [] [] t143210 = true := by
  decide +kernel
def t143209 : CertTree := (.conflictDup 0 2 3 5)
theorem t143209_ok : checkTreeNode 11 72 11 [3,10,1,8,5,0,7,0,2,4] [] [] t143209 = true := by
  decide +kernel
def t143208 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143208_ok : checkTreeNode 11 72 11 [3,0,1,8,5,0,7,0,2,4] [10] [] t143208 = true := by
  decide +kernel
def t143207 : CertTree := (.conflictDup 0 3 7 9)
theorem t143207_ok : checkTreeNode 11 72 11 [3,8,1,0,5,0,7,10,2,4] [] [] t143207 = true := by
  decide +kernel
def t143206 : CertTree := (.advance 0 2 t177488)
theorem t143206_ok : checkTreeNode 11 72 11 [3,8,1,0,5,10,7,0,2,4] [] [] t143206 = true := by
  dsimp only [t143206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177488_ok]
  decide +kernel
def t143205 : CertTree := (.conflictDup 0 2 2 4)
theorem t143205_ok : checkTreeNode 11 72 11 [3,8,1,10,5,0,7,0,2,4] [] [] t143205 = true := by
  decide +kernel
def t143204 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143204_ok : checkTreeNode 11 72 11 [3,8,1,0,5,0,7,0,2,4] [10] [] t143204 = true := by
  decide +kernel
def t143203 : CertTree := (.advance 0 3 t177487)
theorem t143203_ok : checkTreeNode 11 72 11 [3,7,1,0,5,0,9,0,2,4] [] [] t143203 = true := by
  dsimp only [t143203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177487_ok]
  decide +kernel
def t142942 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142942_ok : checkTreeNode 11 72 11 [2,0,1,0,8,6,10,5,4,3] [] [] t142942 = true := by
  decide +kernel
def t142941 : CertTree := (.advance 2 4 t177306)
theorem t142941_ok : checkTreeNode 11 72 11 [2,0,1,10,8,6,0,5,4,3] [] [] t142941 = true := by
  dsimp only [t142941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177306_ok]
  decide +kernel
def t142940 : CertTree := (.conflictDup 0 2 7 10)
theorem t142940_ok : checkTreeNode 11 72 11 [2,10,1,0,8,6,0,5,4,3] [] [] t142940 = true := by
  decide +kernel
def t142939 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142939_ok : checkTreeNode 11 72 11 [2,0,1,0,8,6,0,5,4,3] [10] [] t142939 = true := by
  decide +kernel
def t142938 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t142938_ok : checkTreeNode 11 72 11 [2,0,1,0,6,8,10,5,4,3] [] [] t142938 = true := by
  decide +kernel
def t142937 : CertTree := (.advance 2 4 t177305)
theorem t142937_ok : checkTreeNode 11 72 11 [2,0,1,10,6,8,0,5,4,3] [] [] t142937 = true := by
  dsimp only [t142937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177305_ok]
  decide +kernel
def t142936 : CertTree := (.conflictDup 0 2 7 10)
theorem t142936_ok : checkTreeNode 11 72 11 [2,10,1,0,6,8,0,5,4,3] [] [] t142936 = true := by
  decide +kernel
def t142935 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t142935_ok : checkTreeNode 11 72 11 [2,0,1,0,6,8,0,5,4,3] [10] [] t142935 = true := by
  decide +kernel
def t142934 : CertTree := (.advance 5 7 t177304)
theorem t142934_ok : checkTreeNode 11 72 11 [2,0,1,9,8,6,5,0,4,3] [] [] t142934 = true := by
  dsimp only [t142934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177304_ok]
  decide +kernel
def t142933 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t142933_ok : checkTreeNode 11 72 11 [2,0,1,8,0,6,5,10,4,3] [] [] t142933 = true := by
  decide +kernel
def t142932 : CertTree := (.advance 5 7 t177303)
theorem t142932_ok : checkTreeNode 11 72 11 [2,0,1,8,10,6,5,0,4,3] [] [] t142932 = true := by
  dsimp only [t142932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177303_ok]
  decide +kernel
def t142931 : CertTree := (.conflictDup 1 3 5 7)
theorem t142931_ok : checkTreeNode 11 72 11 [2,10,1,8,0,6,5,0,4,3] [] [] t142931 = true := by
  decide +kernel
def t142930 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142930_ok : checkTreeNode 11 72 11 [2,0,1,8,0,6,5,0,4,3] [10] [] t142930 = true := by
  decide +kernel
def t142929 : CertTree := (.advance 0 2 t177302)
theorem t142929_ok : checkTreeNode 11 72 11 [2,9,1,0,6,8,5,0,4,3] [] [] t142929 = true := by
  dsimp only [t142929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177302_ok]
  decide +kernel
def t142928 : CertTree := (.conflictDup 3 5 7 9)
theorem t142928_ok : checkTreeNode 11 72 11 [2,0,1,8,6,0,5,10,4,3] [] [] t142928 = true := by
  decide +kernel
def t142927 : CertTree := (.conflictDup 2 5 5 7)
theorem t142927_ok : checkTreeNode 11 72 11 [2,0,1,8,6,10,5,0,4,3] [] [] t142927 = true := by
  decide +kernel
def t142926 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142926_ok : checkTreeNode 11 72 11 [2,10,1,8,6,0,5,0,4,3] [] [] t142926 = true := by
  decide +kernel
def t142925 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142925_ok : checkTreeNode 11 72 11 [2,0,1,8,6,0,5,0,4,3] [10] [] t142925 = true := by
  decide +kernel
def t142924 : CertTree := (.advance 0 3 t177301)
theorem t142924_ok : checkTreeNode 11 72 11 [2,8,1,0,6,0,5,0,4,3] [] [] t142924 = true := by
  dsimp only [t142924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177301_ok]
  decide +kernel
def t103853 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103853_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,7,9,2,4] [] [] t103853 = true := by
  decide +kernel
def t103852 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103852_ok : checkTreeNode 11 72 10 [3,0,1,9,8,5,7,0,2,4] [] [] t103852 = true := by
  decide +kernel
def t103851 : CertTree := (.conflictDup 0 2 5 7)
theorem t103851_ok : checkTreeNode 11 72 10 [3,9,1,0,8,5,7,0,2,4] [] [] t103851 = true := by
  decide +kernel
def t103850 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103850_ok : checkTreeNode 11 72 10 [3,0,1,0,8,5,7,0,2,4] [9] [] t103850 = true := by
  decide +kernel
def t103849 : CertTree := (.branch false t143228 [(1,t143229),(4,t143230),(7,t143231)])
theorem t103849_ok : checkTreeNode 11 72 10 [3,0,1,8,0,5,7,0,2,4] [] [] t103849 = true := by
  dsimp only [t103849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143228_ok,t143229_ok,t143230_ok,t143231_ok]
  decide +kernel
def t103848 : CertTree := (.conflictDup 5 7 7 10)
theorem t103848_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,9,8,2,4] [] [] t103848 = true := by
  decide +kernel
def t103847 : CertTree := (.conflictDup 2 4 7 9)
theorem t103847_ok : checkTreeNode 11 72 10 [3,0,1,9,7,5,0,8,2,4] [] [] t103847 = true := by
  decide +kernel
def t103846 : CertTree := (.conflictDup 1 3 7 9)
theorem t103846_ok : checkTreeNode 11 72 10 [3,9,1,0,7,5,0,8,2,4] [] [] t103846 = true := by
  decide +kernel
def t103845 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103845_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,0,8,2,4] [9] [] t103845 = true := by
  decide +kernel
def t103844 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103844_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,8,9,2,4] [] [] t103844 = true := by
  decide +kernel
def t103843 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t103843_ok : checkTreeNode 11 72 10 [3,0,1,9,7,5,8,0,2,4] [] [] t103843 = true := by
  decide +kernel
def t103842 : CertTree := (.conflictDup 0 3 5 7)
theorem t103842_ok : checkTreeNode 11 72 10 [3,9,1,0,7,5,8,0,2,4] [] [] t103842 = true := by
  decide +kernel
def t103841 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103841_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,8,0,2,4] [9] [] t103841 = true := by
  decide +kernel
def t103840 : CertTree := (.branch false t143224 [(1,t143225),(6,t143226),(7,t143227)])
theorem t103840_ok : checkTreeNode 11 72 10 [3,0,1,8,7,5,0,0,2,4] [] [] t103840 = true := by
  dsimp only [t103840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143224_ok,t143225_ok,t143226_ok,t143227_ok]
  decide +kernel
def t103839 : CertTree := (.branch false t143220 [(1,t143221),(4,t143222),(6,t143223)])
theorem t103839_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,0,9,2,4] [] [] t103839 = true := by
  dsimp only [t103839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143220_ok,t143221_ok,t143222_ok,t143223_ok]
  decide +kernel
def t103838 : CertTree := (.branch false t143216 [(1,t143217),(4,t143218),(7,t143219)])
theorem t103838_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,9,0,2,4] [] [] t103838 = true := by
  dsimp only [t103838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143216_ok,t143217_ok,t143218_ok,t143219_ok]
  decide +kernel
def t103837 : CertTree := (.branch false t143212 [(1,t143213),(6,t143214),(7,t143215)])
theorem t103837_ok : checkTreeNode 11 72 10 [3,0,1,7,9,5,0,0,2,4] [] [] t103837 = true := by
  dsimp only [t103837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143212_ok,t143213_ok,t143214_ok,t143215_ok]
  decide +kernel
def t103836 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t103836_ok : checkTreeNode 11 72 10 [3,9,1,7,0,5,0,0,2,4] [] [] t103836 = true := by
  decide +kernel
def t103835 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103835_ok : checkTreeNode 11 72 10 [3,0,1,7,0,5,0,0,2,4] [9] [] t103835 = true := by
  decide +kernel
def t103834 : CertTree := (.conflictDup 5 7 7 10)
theorem t103834_ok : checkTreeNode 11 72 10 [3,0,1,0,5,8,7,9,2,4] [] [] t103834 = true := by
  decide +kernel
def t103833 : CertTree := (.conflictDup 2 5 5 7)
theorem t103833_ok : checkTreeNode 11 72 10 [3,0,1,9,5,8,7,0,2,4] [] [] t103833 = true := by
  decide +kernel
def t103832 : CertTree := (.conflictDup 0 3 4 6)
theorem t103832_ok : checkTreeNode 11 72 10 [3,9,1,0,5,8,7,0,2,4] [] [] t103832 = true := by
  decide +kernel
def t103831 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103831_ok : checkTreeNode 11 72 10 [3,0,1,0,5,8,7,0,2,4] [9] [] t103831 = true := by
  decide +kernel
def t103830 : CertTree := (.branch false t143208 [(1,t143209),(5,t143210),(7,t143211)])
theorem t103830_ok : checkTreeNode 11 72 10 [3,0,1,8,5,0,7,0,2,4] [] [] t103830 = true := by
  dsimp only [t103830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143208_ok,t143209_ok,t143210_ok,t143211_ok]
  decide +kernel
def t103829 : CertTree := (.branch false t143204 [(3,t143205),(5,t143206),(7,t143207)])
theorem t103829_ok : checkTreeNode 11 72 10 [3,8,1,0,5,0,7,0,2,4] [] [] t103829 = true := by
  dsimp only [t103829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143204_ok,t143205_ok,t143206_ok,t143207_ok]
  decide +kernel
def t103828 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t103828_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,9,8,2,4] [] [] t103828 = true := by
  decide +kernel
def t103827 : CertTree := (.conflictDup 3 5 7 10)
theorem t103827_ok : checkTreeNode 11 72 10 [3,0,1,9,5,7,0,8,2,4] [] [] t103827 = true := by
  decide +kernel
def t103826 : CertTree := (.conflictDup 1 3 7 9)
theorem t103826_ok : checkTreeNode 11 72 10 [3,9,1,0,5,7,0,8,2,4] [] [] t103826 = true := by
  decide +kernel
def t103825 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103825_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,0,8,2,4] [9] [] t103825 = true := by
  decide +kernel
def t103824 : CertTree := (.conflictDup 5 7 7 10)
theorem t103824_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,8,9,2,4] [] [] t103824 = true := by
  decide +kernel
def t103823 : CertTree := (.conflictDup 2 5 5 7)
theorem t103823_ok : checkTreeNode 11 72 10 [3,0,1,9,5,7,8,0,2,4] [] [] t103823 = true := by
  decide +kernel
def t103822 : CertTree := (.conflictDup 0 2 4 6)
theorem t103822_ok : checkTreeNode 11 72 10 [3,9,1,0,5,7,8,0,2,4] [] [] t103822 = true := by
  decide +kernel
def t103821 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103821_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,8,0,2,4] [9] [] t103821 = true := by
  decide +kernel
def t103820 : CertTree := (.conflictDup 0 3 7 9)
theorem t103820_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,0,9,2,4] [] [] t103820 = true := by
  decide +kernel
def t103819 : CertTree := (.advance 0 2 t143203)
theorem t103819_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,9,0,2,4] [] [] t103819 = true := by
  dsimp only [t103819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143203_ok]
  decide +kernel
def t103818 : CertTree := (.dual 2 [(1,p 0x131ce7122106),(1,p 0x39ce)] [])
theorem t103818_ok : checkTreeNode 11 72 10 [3,7,1,0,5,9,0,0,2,4] [] [] t103818 = true := by
  decide +kernel
def t103817 : CertTree := (.conflictDup 0 2 2 4)
theorem t103817_ok : checkTreeNode 11 72 10 [3,7,1,9,5,0,0,0,2,4] [] [] t103817 = true := by
  decide +kernel
def t103816 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t103816_ok : checkTreeNode 11 72 10 [3,7,1,0,5,0,0,0,2,4] [9] [] t103816 = true := by
  decide +kernel
def t103475 : CertTree := (.branch false t142939 [(1,t142940),(3,t142941),(6,t142942)])
theorem t103475_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,0,5,4,3] [] [] t103475 = true := by
  dsimp only [t103475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142939_ok,t142940_ok,t142941_ok,t142942_ok]
  decide +kernel
def t103474 : CertTree := (.branch false t142935 [(1,t142936),(3,t142937),(6,t142938)])
theorem t103474_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,0,5,4,3] [] [] t103474 = true := by
  dsimp only [t103474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142935_ok,t142936_ok,t142937_ok,t142938_ok]
  decide +kernel
def t103473 : CertTree := (.conflictDup 4 6 6 8)
theorem t103473_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,5,9,4,3] [] [] t103473 = true := by
  decide +kernel
def t103472 : CertTree := (.advance 2 4 t142934)
theorem t103472_ok : checkTreeNode 11 72 10 [2,0,1,9,8,6,5,0,4,3] [] [] t103472 = true := by
  dsimp only [t103472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142934_ok]
  decide +kernel
def t103471 : CertTree := (.conflictDup 0 2 5 7)
theorem t103471_ok : checkTreeNode 11 72 10 [2,9,1,0,8,6,5,0,4,3] [] [] t103471 = true := by
  decide +kernel
def t103470 : CertTree := (.dual 7 [(1,p 0x15290710830d1483122082)] [])
theorem t103470_ok : checkTreeNode 11 72 10 [2,0,1,0,8,6,5,0,4,3] [9] [] t103470 = true := by
  decide +kernel
def t103469 : CertTree := (.branch false t142930 [(1,t142931),(4,t142932),(7,t142933)])
theorem t103469_ok : checkTreeNode 11 72 10 [2,0,1,8,0,6,5,0,4,3] [] [] t103469 = true := by
  dsimp only [t103469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142930_ok,t142931_ok,t142932_ok,t142933_ok]
  decide +kernel
def t103468 : CertTree := (.conflictDup 5 7 7 9)
theorem t103468_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,5,9,4,3] [] [] t103468 = true := by
  decide +kernel
def t103467 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t103467_ok : checkTreeNode 11 72 10 [2,0,1,9,6,8,5,0,4,3] [] [] t103467 = true := by
  decide +kernel
def t103466 : CertTree := (.advance 1 3 t142929)
theorem t103466_ok : checkTreeNode 11 72 10 [2,9,1,0,6,8,5,0,4,3] [] [] t103466 = true := by
  dsimp only [t103466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142929_ok]
  decide +kernel
def t103465 : CertTree := (.dual 7 [(1,p 0x15290710830d1483122082)] [])
theorem t103465_ok : checkTreeNode 11 72 10 [2,0,1,0,6,8,5,0,4,3] [9] [] t103465 = true := by
  decide +kernel
def t103464 : CertTree := (.branch false t142925 [(1,t142926),(5,t142927),(7,t142928)])
theorem t103464_ok : checkTreeNode 11 72 10 [2,0,1,8,6,0,5,0,4,3] [] [] t103464 = true := by
  dsimp only [t103464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142925_ok,t142926_ok,t142927_ok,t142928_ok]
  decide +kernel
def t103463 : CertTree := (.advance 0 2 t142924)
theorem t103463_ok : checkTreeNode 11 72 10 [2,8,1,0,6,0,5,0,4,3] [] [] t103463 = true := by
  dsimp only [t103463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142924_ok]
  decide +kernel
def t64826 : CertTree := (.conflictDup 5 7 7 10)
theorem t64826_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,8,7,2,4] [] [] t64826 = true := by
  decide +kernel
def t64825 : CertTree := (.conflictDup 4 6 7 10)
theorem t64825_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,0,7,2,4] [] [] t64825 = true := by
  decide +kernel
def t64824 : CertTree := (.conflictDup 2 4 7 9)
theorem t64824_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,0,7,2,4] [] [] t64824 = true := by
  decide +kernel
def t64823 : CertTree := (.conflictDup 1 3 7 9)
theorem t64823_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,0,7,2,4] [] [] t64823 = true := by
  decide +kernel
def t64822 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64822_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,0,7,2,4] [8] [] t64822 = true := by
  decide +kernel
def t64821 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64821_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,7,8,2,4] [] [] t64821 = true := by
  decide +kernel
def t64820 : CertTree := (.branch false t103850 [(1,t103851),(3,t103852),(7,t103853)])
theorem t64820_ok : checkTreeNode 11 72 9 [3,0,1,0,8,5,7,0,2,4] [] [] t64820 = true := by
  dsimp only [t64820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103850_ok,t103851_ok,t103852_ok,t103853_ok]
  decide +kernel
def t64819 : CertTree := (.advance 2 4 t103849)
theorem t64819_ok : checkTreeNode 11 72 9 [3,0,1,8,0,5,7,0,2,4] [] [] t64819 = true := by
  dsimp only [t64819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103849_ok]
  decide +kernel
def t64818 : CertTree := (.conflictDup 0 3 5 7)
theorem t64818_ok : checkTreeNode 11 72 9 [3,8,1,0,0,5,7,0,2,4] [] [] t64818 = true := by
  decide +kernel
def t64817 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64817_ok : checkTreeNode 11 72 9 [3,0,1,0,0,5,7,0,2,4] [8] [] t64817 = true := by
  decide +kernel
def t64816 : CertTree := (.branch false t103845 [(1,t103846),(3,t103847),(6,t103848)])
theorem t64816_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,0,8,2,4] [] [] t64816 = true := by
  dsimp only [t64816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103845_ok,t103846_ok,t103847_ok,t103848_ok]
  decide +kernel
def t64815 : CertTree := (.branch false t103841 [(1,t103842),(3,t103843),(7,t103844)])
theorem t64815_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,8,0,2,4] [] [] t64815 = true := by
  dsimp only [t64815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103841_ok,t103842_ok,t103843_ok,t103844_ok]
  decide +kernel
def t64814 : CertTree := (.advance 2 4 t103840)
theorem t64814_ok : checkTreeNode 11 72 9 [3,0,1,8,7,5,0,0,2,4] [] [] t64814 = true := by
  dsimp only [t64814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103840_ok]
  decide +kernel
def t64813 : CertTree := (.conflictDup 0 3 4 6)
theorem t64813_ok : checkTreeNode 11 72 9 [3,8,1,0,7,5,0,0,2,4] [] [] t64813 = true := by
  decide +kernel
def t64812 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64812_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,0,0,2,4] [8] [] t64812 = true := by
  decide +kernel
def t64811 : CertTree := (.branch false t103835 [(1,t103836),(4,t103837),(6,t103838),(7,t103839)])
theorem t64811_ok : checkTreeNode 11 72 9 [3,0,1,7,0,5,0,0,2,4] [] [] t64811 = true := by
  dsimp only [t64811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103835_ok,t103836_ok,t103837_ok,t103838_ok,t103839_ok]
  decide +kernel
def t64810 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64810_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,8,7,2,4] [] [] t64810 = true := by
  decide +kernel
def t64809 : CertTree := (.conflictDup 4 6 7 10)
theorem t64809_ok : checkTreeNode 11 72 9 [3,0,1,0,5,8,0,7,2,4] [] [] t64809 = true := by
  decide +kernel
def t64808 : CertTree := (.conflictDup 3 5 7 10)
theorem t64808_ok : checkTreeNode 11 72 9 [3,0,1,8,5,0,0,7,2,4] [] [] t64808 = true := by
  decide +kernel
def t64807 : CertTree := (.conflictDup 1 3 7 9)
theorem t64807_ok : checkTreeNode 11 72 9 [3,8,1,0,5,0,0,7,2,4] [] [] t64807 = true := by
  decide +kernel
def t64806 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64806_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,0,7,2,4] [8] [] t64806 = true := by
  decide +kernel
def t64805 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64805_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,7,8,2,4] [] [] t64805 = true := by
  decide +kernel
def t64804 : CertTree := (.branch false t103831 [(1,t103832),(3,t103833),(7,t103834)])
theorem t64804_ok : checkTreeNode 11 72 9 [3,0,1,0,5,8,7,0,2,4] [] [] t64804 = true := by
  dsimp only [t64804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103831_ok,t103832_ok,t103833_ok,t103834_ok]
  decide +kernel
def t64803 : CertTree := (.advance 2 4 t103830)
theorem t64803_ok : checkTreeNode 11 72 9 [3,0,1,8,5,0,7,0,2,4] [] [] t64803 = true := by
  dsimp only [t64803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103830_ok]
  decide +kernel
def t64802 : CertTree := (.advance 1 3 t103829)
theorem t64802_ok : checkTreeNode 11 72 9 [3,8,1,0,5,0,7,0,2,4] [] [] t64802 = true := by
  dsimp only [t64802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103829_ok]
  decide +kernel
def t64801 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64801_ok : checkTreeNode 11 72 9 [3,0,1,0,5,0,7,0,2,4] [8] [] t64801 = true := by
  decide +kernel
def t64800 : CertTree := (.branch false t103825 [(1,t103826),(3,t103827),(6,t103828)])
theorem t64800_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,0,8,2,4] [] [] t64800 = true := by
  dsimp only [t64800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103825_ok,t103826_ok,t103827_ok,t103828_ok]
  decide +kernel
def t64799 : CertTree := (.branch false t103821 [(1,t103822),(3,t103823),(7,t103824)])
theorem t64799_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,8,0,2,4] [] [] t64799 = true := by
  dsimp only [t64799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103821_ok,t103822_ok,t103823_ok,t103824_ok]
  decide +kernel
def t64798 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t64798_ok : checkTreeNode 11 72 9 [3,0,1,8,5,7,0,0,2,4] [] [] t64798 = true := by
  decide +kernel
def t64797 : CertTree := (.conflictDup 0 3 4 6)
theorem t64797_ok : checkTreeNode 11 72 9 [3,8,1,0,5,7,0,0,2,4] [] [] t64797 = true := by
  decide +kernel
def t64796 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64796_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,0,0,2,4] [8] [] t64796 = true := by
  decide +kernel
def t64795 : CertTree := (.branch false t103816 [(3,t103817),(5,t103818),(6,t103819),(7,t103820)])
theorem t64795_ok : checkTreeNode 11 72 9 [3,7,1,0,5,0,0,0,2,4] [] [] t64795 = true := by
  dsimp only [t64795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103816_ok,t103817_ok,t103818_ok,t103819_ok,t103820_ok]
  decide +kernel
def t64289 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64289_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,8,5,4,3] [] [] t64289 = true := by
  decide +kernel
def t64288 : CertTree := (.advance 7 9 t103475)
theorem t64288_ok : checkTreeNode 11 72 9 [2,0,1,0,8,6,0,5,4,3] [] [] t64288 = true := by
  dsimp only [t64288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103475_ok]
  decide +kernel
def t64287 : CertTree := (.conflictDup 2 4 7 9)
theorem t64287_ok : checkTreeNode 11 72 9 [2,0,1,8,0,6,0,5,4,3] [] [] t64287 = true := by
  decide +kernel
def t64286 : CertTree := (.conflictDup 1 3 7 9)
theorem t64286_ok : checkTreeNode 11 72 9 [2,8,1,0,0,6,0,5,4,3] [] [] t64286 = true := by
  decide +kernel
def t64285 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64285_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,0,5,4,3] [8] [] t64285 = true := by
  decide +kernel
def t64284 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64284_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,8,5,4,3] [] [] t64284 = true := by
  decide +kernel
def t64283 : CertTree := (.advance 7 9 t103474)
theorem t64283_ok : checkTreeNode 11 72 9 [2,0,1,0,6,8,0,5,4,3] [] [] t64283 = true := by
  dsimp only [t64283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103474_ok]
  decide +kernel
def t64282 : CertTree := (.conflictDup 2 4 7 9)
theorem t64282_ok : checkTreeNode 11 72 9 [2,0,1,8,6,0,0,5,4,3] [] [] t64282 = true := by
  decide +kernel
def t64281 : CertTree := (.conflictDup 1 3 7 9)
theorem t64281_ok : checkTreeNode 11 72 9 [2,8,1,0,6,0,0,5,4,3] [] [] t64281 = true := by
  decide +kernel
def t64280 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64280_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,0,5,4,3] [8] [] t64280 = true := by
  decide +kernel
def t64279 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64279_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,5,8,4,3] [] [] t64279 = true := by
  decide +kernel
def t64278 : CertTree := (.branch false t103470 [(1,t103471),(3,t103472),(7,t103473)])
theorem t64278_ok : checkTreeNode 11 72 9 [2,0,1,0,8,6,5,0,4,3] [] [] t64278 = true := by
  dsimp only [t64278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103470_ok,t103471_ok,t103472_ok,t103473_ok]
  decide +kernel
def t64277 : CertTree := (.advance 2 4 t103469)
theorem t64277_ok : checkTreeNode 11 72 9 [2,0,1,8,0,6,5,0,4,3] [] [] t64277 = true := by
  dsimp only [t64277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103469_ok]
  decide +kernel
def t64276 : CertTree := (.conflictDup 0 3 5 7)
theorem t64276_ok : checkTreeNode 11 72 9 [2,8,1,0,0,6,5,0,4,3] [] [] t64276 = true := by
  decide +kernel
def t64275 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t64275_ok : checkTreeNode 11 72 9 [2,0,1,0,0,6,5,0,4,3] [8] [] t64275 = true := by
  decide +kernel
def t64274 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t64274_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,5,8,4,3] [] [] t64274 = true := by
  decide +kernel
def t64273 : CertTree := (.branch false t103465 [(1,t103466),(3,t103467),(7,t103468)])
theorem t64273_ok : checkTreeNode 11 72 9 [2,0,1,0,6,8,5,0,4,3] [] [] t64273 = true := by
  dsimp only [t64273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103465_ok,t103466_ok,t103467_ok,t103468_ok]
  decide +kernel
def t64272 : CertTree := (.advance 2 4 t103464)
theorem t64272_ok : checkTreeNode 11 72 9 [2,0,1,8,6,0,5,0,4,3] [] [] t64272 = true := by
  dsimp only [t64272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103464_ok]
  decide +kernel
def t64271 : CertTree := (.advance 1 3 t103463)
theorem t64271_ok : checkTreeNode 11 72 9 [2,8,1,0,6,0,5,0,4,3] [] [] t64271 = true := by
  dsimp only [t64271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103463_ok]
  decide +kernel
def t64270 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t64270_ok : checkTreeNode 11 72 9 [2,0,1,0,6,0,5,0,4,3] [8] [] t64270 = true := by
  decide +kernel
def t33920 : CertTree := (.branch false t64822 [(1,t64823),(3,t64824),(4,t64825),(6,t64826)])
theorem t33920_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,7,2,4] [] [] t33920 = true := by
  dsimp only [t33920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64822_ok,t64823_ok,t64824_ok,t64825_ok,t64826_ok]
  decide +kernel
def t33919 : CertTree := (.branch false t64817 [(1,t64818),(3,t64819),(4,t64820),(7,t64821)])
theorem t33919_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,7,0,2,4] [] [] t33919 = true := by
  dsimp only [t33919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64817_ok,t64818_ok,t64819_ok,t64820_ok,t64821_ok]
  decide +kernel
def t33918 : CertTree := (.branch false t64812 [(1,t64813),(3,t64814),(6,t64815),(7,t64816)])
theorem t33918_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,0,0,2,4] [] [] t33918 = true := by
  dsimp only [t33918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64812_ok,t64813_ok,t64814_ok,t64815_ok,t64816_ok]
  decide +kernel
def t33917 : CertTree := (.advance 2 4 t64811)
theorem t33917_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,0,0,2,4] [] [] t33917 = true := by
  dsimp only [t33917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64811_ok]
  decide +kernel
def t33916 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t33916_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,0,0,2,4] [] [] t33916 = true := by
  decide +kernel
def t33915 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33915_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,0,2,4] [7] [] t33915 = true := by
  decide +kernel
def t33914 : CertTree := (.branch false t64806 [(1,t64807),(3,t64808),(5,t64809),(6,t64810)])
theorem t33914_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,7,2,4] [] [] t33914 = true := by
  dsimp only [t33914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64806_ok,t64807_ok,t64808_ok,t64809_ok,t64810_ok]
  decide +kernel
def t33913 : CertTree := (.branch false t64801 [(1,t64802),(3,t64803),(5,t64804),(7,t64805)])
theorem t33913_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,7,0,2,4] [] [] t33913 = true := by
  dsimp only [t33913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64801_ok,t64802_ok,t64803_ok,t64804_ok,t64805_ok]
  decide +kernel
def t33912 : CertTree := (.branch false t64796 [(1,t64797),(3,t64798),(6,t64799),(7,t64800)])
theorem t33912_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,0,0,2,4] [] [] t33912 = true := by
  dsimp only [t33912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64796_ok,t64797_ok,t64798_ok,t64799_ok,t64800_ok]
  decide +kernel
def t33911 : CertTree := (.dual 7 [(1,p 0x555447314318818c3162082)] [])
theorem t33911_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,0,0,2,4] [] [] t33911 = true := by
  decide +kernel
def t33910 : CertTree := (.advance 1 3 t64795)
theorem t33910_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,0,0,2,4] [] [] t33910 = true := by
  dsimp only [t33910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64795_ok]
  decide +kernel
def t33909 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33909_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,0,2,4] [7] [] t33909 = true := by
  decide +kernel
def t33255 : CertTree := (.branch false t64285 [(1,t64286),(3,t64287),(4,t64288),(6,t64289)])
theorem t33255_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,0,5,4,3] [] [] t33255 = true := by
  dsimp only [t33255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64285_ok,t64286_ok,t64287_ok,t64288_ok,t64289_ok]
  decide +kernel
def t33254 : CertTree := (.branch false t64280 [(1,t64281),(3,t64282),(5,t64283),(6,t64284)])
theorem t33254_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,0,5,4,3] [] [] t33254 = true := by
  dsimp only [t33254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64280_ok,t64281_ok,t64282_ok,t64283_ok,t64284_ok]
  decide +kernel
def t33253 : CertTree := (.branch false t64275 [(1,t64276),(3,t64277),(4,t64278),(7,t64279)])
theorem t33253_ok : checkTreeNode 11 72 8 [2,0,1,0,0,6,5,0,4,3] [] [] t33253 = true := by
  dsimp only [t33253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64275_ok,t64276_ok,t64277_ok,t64278_ok,t64279_ok]
  decide +kernel
def t33252 : CertTree := (.branch false t64270 [(1,t64271),(3,t64272),(5,t64273),(7,t64274)])
theorem t33252_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,5,0,4,3] [] [] t33252 = true := by
  dsimp only [t33252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64270_ok,t64271_ok,t64272_ok,t64273_ok,t64274_ok]
  decide +kernel
def t14992 : CertTree := (.branch false t33915 [(1,t33916),(3,t33917),(4,t33918),(6,t33919),(7,t33920)])
theorem t14992_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,0,2,4] [] [] t14992 = true := by
  dsimp only [t14992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33915_ok,t33916_ok,t33917_ok,t33918_ok,t33919_ok,t33920_ok]
  decide +kernel
def t14991 : CertTree := (.branch false t33909 [(1,t33910),(3,t33911),(5,t33912),(6,t33913),(7,t33914)])
theorem t14991_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,0,2,4] [] [] t14991 = true := by
  dsimp only [t14991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33909_ok,t33910_ok,t33911_ok,t33912_ok,t33913_ok,t33914_ok]
  decide +kernel
def t14365 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14365_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,6,5,4,3] [] [] t14365 = true := by
  decide +kernel
def t14364 : CertTree := (.advance 8 10 t33255)
theorem t14364_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,0,5,4,3] [] [] t14364 = true := by
  dsimp only [t14364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33255_ok]
  decide +kernel
def t14363 : CertTree := (.advance 8 10 t33254)
theorem t14363_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,0,5,4,3] [] [] t14363 = true := by
  dsimp only [t14363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33254_ok]
  decide +kernel
def t14362 : CertTree := (.conflictDup 2 4 8 10)
theorem t14362_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,0,5,4,3] [] [] t14362 = true := by
  decide +kernel
def t14361 : CertTree := (.conflictDup 1 3 8 10)
theorem t14361_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,0,5,4,3] [] [] t14361 = true := by
  decide +kernel
def t14360 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14360_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,0,5,4,3] [6] [] t14360 = true := by
  decide +kernel
def t14359 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14359_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,6,4,3] [] [] t14359 = true := by
  decide +kernel
def t14358 : CertTree := (.advance 8 10 t33253)
theorem t14358_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,5,0,4,3] [] [] t14358 = true := by
  dsimp only [t14358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33253_ok]
  decide +kernel
def t14357 : CertTree := (.advance 8 10 t33252)
theorem t14357_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,5,0,4,3] [] [] t14357 = true := by
  dsimp only [t14357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33252_ok]
  decide +kernel
def t14356 : CertTree := (.conflictDup 2 4 8 10)
theorem t14356_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,5,0,4,3] [] [] t14356 = true := by
  decide +kernel
def t14355 : CertTree := (.conflictDup 1 3 8 10)
theorem t14355_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,5,0,4,3] [] [] t14355 = true := by
  decide +kernel
def t14354 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14354_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,5,0,4,3] [6] [] t14354 = true := by
  decide +kernel
def t5087 : CertTree := (.advance 8 10 t14992)
theorem t5087_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,0,2,4] [] [] t5087 = true := by
  dsimp only [t5087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14992_ok]
  decide +kernel
def t5086 : CertTree := (.advance 8 10 t14991)
theorem t5086_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,0,2,4] [] [] t5086 = true := by
  dsimp only [t5086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14991_ok]
  decide +kernel
def t5085 : CertTree := (.conflictDup 2 4 8 10)
theorem t5085_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,0,2,4] [] [] t5085 = true := by
  decide +kernel
def t5084 : CertTree := (.conflictDup 1 3 8 10)
theorem t5084_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,0,2,4] [] [] t5084 = true := by
  decide +kernel
def t5083 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t5083_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,0,2,4] [5] [] t5083 = true := by
  decide +kernel
def t4709 : CertTree := (.branch false t14360 [(1,t14361),(3,t14362),(4,t14363),(5,t14364),(6,t14365)])
theorem t4709_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,5,4,3] [] [] t4709 = true := by
  dsimp only [t4709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14360_ok,t14361_ok,t14362_ok,t14363_ok,t14364_ok,t14365_ok]
  decide +kernel
def t4708 : CertTree := (.branch false t14354 [(1,t14355),(3,t14356),(4,t14357),(5,t14358),(7,t14359)])
theorem t4708_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,5,0,4,3] [] [] t4708 = true := by
  dsimp only [t4708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14354_ok,t14355_ok,t14356_ok,t14357_ok,t14358_ok,t14359_ok]
  decide +kernel
end Pure11L72
