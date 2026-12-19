import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219749 : CertTree := (.conflictDup 4 6 7 9)
theorem t219749_ok : checkTreeNode 11 72 14 [6,5,0,8,1,13,2,10,4,3] [] [] t219749 = true := by
  decide +kernel
def t219748 : CertTree := (.dual 4 [(1,p 0x1e398a)] [])
theorem t219748_ok : checkTreeNode 11 72 14 [6,5,13,8,1,0,2,10,4,3] [] [] t219748 = true := by
  decide +kernel
def t219747 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219747_ok : checkTreeNode 11 72 14 [6,5,0,8,1,0,2,10,4,3] [13] [] t219747 = true := by
  decide +kernel
def t219746 : CertTree := (.conflictDup 4 6 7 9)
theorem t219746_ok : checkTreeNode 11 72 14 [5,6,0,8,1,13,2,10,4,3] [] [] t219746 = true := by
  decide +kernel
def t219745 : CertTree := (.conflictDup 1 3 6 10)
theorem t219745_ok : checkTreeNode 11 72 14 [5,6,13,8,1,0,2,10,4,3] [] [] t219745 = true := by
  decide +kernel
def t219744 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219744_ok : checkTreeNode 11 72 14 [5,6,0,8,1,0,2,10,4,3] [13] [] t219744 = true := by
  decide +kernel
def t206703 : CertTree := (.branch false t219747 [(2,t219748),(5,t219749)])
theorem t206703_ok : checkTreeNode 11 72 13 [6,5,0,8,1,0,2,10,4,3] [] [] t206703 = true := by
  dsimp only [t206703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219747_ok,t219748_ok,t219749_ok]
  decide +kernel
def t206702 : CertTree := (.branch false t219744 [(2,t219745),(5,t219746)])
theorem t206702_ok : checkTreeNode 11 72 13 [5,6,0,8,1,0,2,10,4,3] [] [] t206702 = true := by
  dsimp only [t206702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219744_ok,t219745_ok,t219746_ok]
  decide +kernel
def t182050 : CertTree := (.advance 6 8 t206703)
theorem t182050_ok : checkTreeNode 11 72 12 [6,5,0,8,1,0,2,10,4,3] [] [] t182050 = true := by
  dsimp only [t182050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206703_ok]
  decide +kernel
def t182049 : CertTree := (.advance 6 8 t206702)
theorem t182049_ok : checkTreeNode 11 72 12 [5,6,0,8,1,0,2,10,4,3] [] [] t182049 = true := by
  dsimp only [t182049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206702_ok]
  decide +kernel
def t148838 : CertTree := (.advance 0 2 t182050)
theorem t148838_ok : checkTreeNode 11 72 11 [6,5,0,8,1,0,2,10,4,3] [] [] t148838 = true := by
  dsimp only [t148838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182050_ok]
  decide +kernel
def t148837 : CertTree := (.conflictDup 0 2 4 6)
theorem t148837_ok : checkTreeNode 11 72 11 [6,5,0,8,1,10,2,0,4,3] [] [] t148837 = true := by
  decide +kernel
def t148836 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148836_ok : checkTreeNode 11 72 11 [6,5,10,8,1,0,2,0,4,3] [] [] t148836 = true := by
  decide +kernel
def t148835 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148835_ok : checkTreeNode 11 72 11 [6,5,0,8,1,0,2,0,4,3] [10] [] t148835 = true := by
  decide +kernel
def t148834 : CertTree := (.advance 0 2 t182049)
theorem t148834_ok : checkTreeNode 11 72 11 [5,6,0,8,1,0,2,10,4,3] [] [] t148834 = true := by
  dsimp only [t148834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182049_ok]
  decide +kernel
def t148833 : CertTree := (.conflictDup 0 2 4 6)
theorem t148833_ok : checkTreeNode 11 72 11 [5,6,0,8,1,10,2,0,4,3] [] [] t148833 = true := by
  decide +kernel
def t148832 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t148832_ok : checkTreeNode 11 72 11 [5,6,10,8,1,0,2,0,4,3] [] [] t148832 = true := by
  decide +kernel
def t148831 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148831_ok : checkTreeNode 11 72 11 [5,6,0,8,1,0,2,0,4,3] [10] [] t148831 = true := by
  decide +kernel
def t109576 : CertTree := (.conflictDup 1 3 7 9)
theorem t109576_ok : checkTreeNode 11 72 10 [6,8,5,0,1,0,2,9,4,3] [] [] t109576 = true := by
  decide +kernel
def t109575 : CertTree := (.dual 11 [(1,p 0x15290714830941478e41852082102)] [])
theorem t109575_ok : checkTreeNode 11 72 10 [6,8,5,0,1,9,2,0,4,3] [] [] t109575 = true := by
  decide +kernel
def t109574 : CertTree := (.conflictDup 0 2 2 4)
theorem t109574_ok : checkTreeNode 11 72 10 [6,8,5,9,1,0,2,0,4,3] [] [] t109574 = true := by
  decide +kernel
def t109573 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109573_ok : checkTreeNode 11 72 10 [6,8,5,0,1,0,2,0,4,3] [9] [] t109573 = true := by
  decide +kernel
def t109572 : CertTree := (.branch false t148835 [(2,t148836),(5,t148837),(7,t148838)])
theorem t109572_ok : checkTreeNode 11 72 10 [6,5,0,8,1,0,2,0,4,3] [] [] t109572 = true := by
  dsimp only [t109572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148835_ok,t148836_ok,t148837_ok,t148838_ok]
  decide +kernel
def t109571 : CertTree := (.conflictDup 1 3 7 9)
theorem t109571_ok : checkTreeNode 11 72 10 [6,5,8,0,1,0,2,9,4,3] [] [] t109571 = true := by
  decide +kernel
def t109570 : CertTree := (.conflictDup 0 2 5 7)
theorem t109570_ok : checkTreeNode 11 72 10 [6,5,8,0,1,9,2,0,4,3] [] [] t109570 = true := by
  decide +kernel
def t109569 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109569_ok : checkTreeNode 11 72 10 [6,5,8,9,1,0,2,0,4,3] [] [] t109569 = true := by
  decide +kernel
def t109568 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109568_ok : checkTreeNode 11 72 10 [6,5,8,0,1,0,2,0,4,3] [9] [] t109568 = true := by
  decide +kernel
def t109567 : CertTree := (.conflictDup 0 2 7 9)
theorem t109567_ok : checkTreeNode 11 72 10 [5,8,6,0,1,0,2,9,4,3] [] [] t109567 = true := by
  decide +kernel
def t109566 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902),(1,p 0x4210)] [])
theorem t109566_ok : checkTreeNode 11 72 10 [5,8,6,0,1,9,2,0,4,3] [] [] t109566 = true := by
  decide +kernel
def t109565 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109565_ok : checkTreeNode 11 72 10 [5,8,6,9,1,0,2,0,4,3] [] [] t109565 = true := by
  decide +kernel
def t109564 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109564_ok : checkTreeNode 11 72 10 [5,8,6,0,1,0,2,0,4,3] [9] [] t109564 = true := by
  decide +kernel
def t109563 : CertTree := (.branch false t148831 [(2,t148832),(5,t148833),(7,t148834)])
theorem t109563_ok : checkTreeNode 11 72 10 [5,6,0,8,1,0,2,0,4,3] [] [] t109563 = true := by
  dsimp only [t109563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148831_ok,t148832_ok,t148833_ok,t148834_ok]
  decide +kernel
def t109562 : CertTree := (.conflictDup 0 2 6 8)
theorem t109562_ok : checkTreeNode 11 72 10 [5,6,8,0,1,0,2,9,4,3] [] [] t109562 = true := by
  decide +kernel
def t109561 : CertTree := (.conflictDup 0 2 5 7)
theorem t109561_ok : checkTreeNode 11 72 10 [5,6,8,0,1,9,2,0,4,3] [] [] t109561 = true := by
  decide +kernel
def t109560 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109560_ok : checkTreeNode 11 72 10 [5,6,8,9,1,0,2,0,4,3] [] [] t109560 = true := by
  decide +kernel
def t109559 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109559_ok : checkTreeNode 11 72 10 [5,6,8,0,1,0,2,0,4,3] [9] [] t109559 = true := by
  decide +kernel
def t109558 : CertTree := (.conflictDup 0 3 7 10)
theorem t109558_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,2,9,5,3] [] [] t109558 = true := by
  decide +kernel
def t109557 : CertTree := (.conflictDup 1 3 5 7)
theorem t109557_ok : checkTreeNode 11 72 10 [6,7,4,0,1,9,2,0,5,3] [] [] t109557 = true := by
  decide +kernel
def t109556 : CertTree := (.conflictDup 0 2 2 4)
theorem t109556_ok : checkTreeNode 11 72 10 [6,7,4,9,1,0,2,0,5,3] [] [] t109556 = true := by
  decide +kernel
def t109555 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109555_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,2,0,5,3] [9] [] t109555 = true := by
  decide +kernel
def t109554 : CertTree := (.conflictDup 0 3 7 10)
theorem t109554_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,2,9,5,3] [] [] t109554 = true := by
  decide +kernel
def t109553 : CertTree := (.conflictDup 0 2 5 7)
theorem t109553_ok : checkTreeNode 11 72 10 [7,4,6,0,1,9,2,0,5,3] [] [] t109553 = true := by
  decide +kernel
def t109552 : CertTree := (.conflictDup 1 3 3 5)
theorem t109552_ok : checkTreeNode 11 72 10 [7,4,6,9,1,0,2,0,5,3] [] [] t109552 = true := by
  decide +kernel
def t109551 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109551_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,2,0,5,3] [9] [] t109551 = true := by
  decide +kernel
def t109550 : CertTree := (.conflictDup 0 3 7 10)
theorem t109550_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,2,9,5,3] [] [] t109550 = true := by
  decide +kernel
def t109549 : CertTree := (.conflictDup 1 3 5 7)
theorem t109549_ok : checkTreeNode 11 72 10 [6,4,7,0,1,9,2,0,5,3] [] [] t109549 = true := by
  decide +kernel
def t109548 : CertTree := (.conflictDup 0 2 3 5)
theorem t109548_ok : checkTreeNode 11 72 10 [6,4,7,9,1,0,2,0,5,3] [] [] t109548 = true := by
  decide +kernel
def t109547 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109547_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,2,0,5,3] [9] [] t109547 = true := by
  decide +kernel
def t69995 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69995_ok : checkTreeNode 11 72 9 [6,0,5,0,1,0,2,8,4,3] [] [] t69995 = true := by
  decide +kernel
def t69994 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t69994_ok : checkTreeNode 11 72 9 [6,0,5,0,1,8,2,0,4,3] [] [] t69994 = true := by
  decide +kernel
def t69993 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69993_ok : checkTreeNode 11 72 9 [6,0,5,8,1,0,2,0,4,3] [] [] t69993 = true := by
  decide +kernel
def t69992 : CertTree := (.branch false t109573 [(3,t109574),(5,t109575),(7,t109576)])
theorem t69992_ok : checkTreeNode 11 72 9 [6,8,5,0,1,0,2,0,4,3] [] [] t69992 = true := by
  dsimp only [t69992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109573_ok,t109574_ok,t109575_ok,t109576_ok]
  decide +kernel
def t69991 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69991_ok : checkTreeNode 11 72 9 [6,0,5,0,1,0,2,0,4,3] [8] [] t69991 = true := by
  decide +kernel
def t69990 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t69990_ok : checkTreeNode 11 72 9 [6,5,0,0,1,0,2,8,4,3] [] [] t69990 = true := by
  decide +kernel
def t69989 : CertTree := (.conflictDup 0 2 4 7)
theorem t69989_ok : checkTreeNode 11 72 9 [6,5,0,0,1,8,2,0,4,3] [] [] t69989 = true := by
  decide +kernel
def t69988 : CertTree := (.advance 3 5 t109572)
theorem t69988_ok : checkTreeNode 11 72 9 [6,5,0,8,1,0,2,0,4,3] [] [] t69988 = true := by
  dsimp only [t69988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109572_ok]
  decide +kernel
def t69987 : CertTree := (.branch false t109568 [(3,t109569),(5,t109570),(7,t109571)])
theorem t69987_ok : checkTreeNode 11 72 9 [6,5,8,0,1,0,2,0,4,3] [] [] t69987 = true := by
  dsimp only [t69987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109568_ok,t109569_ok,t109570_ok,t109571_ok]
  decide +kernel
def t69986 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69986_ok : checkTreeNode 11 72 9 [6,5,0,0,1,0,2,0,4,3] [8] [] t69986 = true := by
  decide +kernel
def t69985 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69985_ok : checkTreeNode 11 72 9 [5,0,6,0,1,0,2,8,4,3] [] [] t69985 = true := by
  decide +kernel
def t69984 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t69984_ok : checkTreeNode 11 72 9 [5,0,6,0,1,8,2,0,4,3] [] [] t69984 = true := by
  decide +kernel
def t69983 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69983_ok : checkTreeNode 11 72 9 [5,0,6,8,1,0,2,0,4,3] [] [] t69983 = true := by
  decide +kernel
def t69982 : CertTree := (.branch false t109564 [(3,t109565),(5,t109566),(7,t109567)])
theorem t69982_ok : checkTreeNode 11 72 9 [5,8,6,0,1,0,2,0,4,3] [] [] t69982 = true := by
  dsimp only [t69982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109564_ok,t109565_ok,t109566_ok,t109567_ok]
  decide +kernel
def t69981 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69981_ok : checkTreeNode 11 72 9 [5,0,6,0,1,0,2,0,4,3] [8] [] t69981 = true := by
  decide +kernel
def t69980 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t69980_ok : checkTreeNode 11 72 9 [5,6,0,0,1,0,2,8,4,3] [] [] t69980 = true := by
  decide +kernel
def t69979 : CertTree := (.conflictDup 0 2 4 7)
theorem t69979_ok : checkTreeNode 11 72 9 [5,6,0,0,1,8,2,0,4,3] [] [] t69979 = true := by
  decide +kernel
def t69978 : CertTree := (.advance 3 5 t109563)
theorem t69978_ok : checkTreeNode 11 72 9 [5,6,0,8,1,0,2,0,4,3] [] [] t69978 = true := by
  dsimp only [t69978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109563_ok]
  decide +kernel
def t69977 : CertTree := (.branch false t109559 [(3,t109560),(5,t109561),(7,t109562)])
theorem t69977_ok : checkTreeNode 11 72 9 [5,6,8,0,1,0,2,0,4,3] [] [] t69977 = true := by
  dsimp only [t69977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109559_ok,t109560_ok,t109561_ok,t109562_ok]
  decide +kernel
def t69976 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69976_ok : checkTreeNode 11 72 9 [5,6,0,0,1,0,2,0,4,3] [8] [] t69976 = true := by
  decide +kernel
def t69975 : CertTree := (.branch false t109555 [(3,t109556),(5,t109557),(7,t109558)])
theorem t69975_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,2,0,5,3] [] [] t69975 = true := by
  dsimp only [t69975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109555_ok,t109556_ok,t109557_ok,t109558_ok]
  decide +kernel
def t69974 : CertTree := (.conflictDup 6 8 8 10)
theorem t69974_ok : checkTreeNode 11 72 9 [6,5,4,0,1,0,2,8,7,3] [] [] t69974 = true := by
  decide +kernel
def t69973 : CertTree := (.conflictDup 5 7 8 10)
theorem t69973_ok : checkTreeNode 11 72 9 [6,5,4,0,1,8,2,0,7,3] [] [] t69973 = true := by
  decide +kernel
def t69972 : CertTree := (.conflictDup 1 3 3 5)
theorem t69972_ok : checkTreeNode 11 72 9 [6,5,4,8,1,0,2,0,7,3] [] [] t69972 = true := by
  decide +kernel
def t69971 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69971_ok : checkTreeNode 11 72 9 [6,5,4,0,1,0,2,0,7,3] [8] [] t69971 = true := by
  decide +kernel
def t69970 : CertTree := (.conflictDup 0 3 6 9)
theorem t69970_ok : checkTreeNode 11 72 9 [5,7,4,0,1,0,2,8,6,3] [] [] t69970 = true := by
  decide +kernel
def t69969 : CertTree := (.conflictDup 4 6 8 10)
theorem t69969_ok : checkTreeNode 11 72 9 [5,7,4,0,1,8,2,0,6,3] [] [] t69969 = true := by
  decide +kernel
def t69968 : CertTree := (.conflictDup 3 5 8 10)
theorem t69968_ok : checkTreeNode 11 72 9 [5,7,4,8,1,0,2,0,6,3] [] [] t69968 = true := by
  decide +kernel
def t69967 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69967_ok : checkTreeNode 11 72 9 [5,7,4,0,1,0,2,0,6,3] [8] [] t69967 = true := by
  decide +kernel
def t69966 : CertTree := (.branch false t109551 [(3,t109552),(5,t109553),(7,t109554)])
theorem t69966_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,2,0,5,3] [] [] t69966 = true := by
  dsimp only [t69966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109551_ok,t109552_ok,t109553_ok,t109554_ok]
  decide +kernel
def t69965 : CertTree := (.branch false t109547 [(3,t109548),(5,t109549),(7,t109550)])
theorem t69965_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,2,0,5,3] [] [] t69965 = true := by
  dsimp only [t69965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109547_ok,t109548_ok,t109549_ok,t109550_ok]
  decide +kernel
def t38216 : CertTree := (.branch false t69991 [(1,t69992),(3,t69993),(5,t69994),(7,t69995)])
theorem t38216_ok : checkTreeNode 11 72 8 [6,0,5,0,1,0,2,0,4,3] [] [] t38216 = true := by
  dsimp only [t38216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69991_ok,t69992_ok,t69993_ok,t69994_ok,t69995_ok]
  decide +kernel
def t38215 : CertTree := (.branch false t69986 [(2,t69987),(3,t69988),(5,t69989),(7,t69990)])
theorem t38215_ok : checkTreeNode 11 72 8 [6,5,0,0,1,0,2,0,4,3] [] [] t38215 = true := by
  dsimp only [t38215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69986_ok,t69987_ok,t69988_ok,t69989_ok,t69990_ok]
  decide +kernel
def t38214 : CertTree := (.branch false t69981 [(1,t69982),(3,t69983),(5,t69984),(7,t69985)])
theorem t38214_ok : checkTreeNode 11 72 8 [5,0,6,0,1,0,2,0,4,3] [] [] t38214 = true := by
  dsimp only [t38214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69981_ok,t69982_ok,t69983_ok,t69984_ok,t69985_ok]
  decide +kernel
def t38213 : CertTree := (.branch false t69976 [(2,t69977),(3,t69978),(5,t69979),(7,t69980)])
theorem t38213_ok : checkTreeNode 11 72 8 [5,6,0,0,1,0,2,0,4,3] [] [] t38213 = true := by
  dsimp only [t38213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69976_ok,t69977_ok,t69978_ok,t69979_ok,t69980_ok]
  decide +kernel
def t38212 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38212_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,2,7,5,3] [] [] t38212 = true := by
  decide +kernel
def t38211 : CertTree := (.conflictDup 4 6 8 10)
theorem t38211_ok : checkTreeNode 11 72 8 [6,0,4,0,1,7,2,0,5,3] [] [] t38211 = true := by
  decide +kernel
def t38210 : CertTree := (.conflictDup 3 5 8 10)
theorem t38210_ok : checkTreeNode 11 72 8 [6,0,4,7,1,0,2,0,5,3] [] [] t38210 = true := by
  decide +kernel
def t38209 : CertTree := (.advance 8 10 t69975)
theorem t38209_ok : checkTreeNode 11 72 8 [6,7,4,0,1,0,2,0,5,3] [] [] t38209 = true := by
  dsimp only [t38209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69975_ok]
  decide +kernel
def t38208 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38208_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,2,0,5,3] [7] [] t38208 = true := by
  decide +kernel
def t38207 : CertTree := (.branch false t69971 [(3,t69972),(5,t69973),(7,t69974)])
theorem t38207_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,2,0,7,3] [] [] t38207 = true := by
  dsimp only [t38207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69971_ok,t69972_ok,t69973_ok,t69974_ok]
  decide +kernel
def t38206 : CertTree := (.conflictDup 1 3 6 8)
theorem t38206_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,2,7,0,3] [] [] t38206 = true := by
  decide +kernel
def t38205 : CertTree := (.conflictDup 1 3 5 7)
theorem t38205_ok : checkTreeNode 11 72 8 [6,5,4,0,1,7,2,0,0,3] [] [] t38205 = true := by
  decide +kernel
def t38204 : CertTree := (.conflictDup 0 2 2 4)
theorem t38204_ok : checkTreeNode 11 72 8 [6,5,4,7,1,0,2,0,0,3] [] [] t38204 = true := by
  decide +kernel
def t38203 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38203_ok : checkTreeNode 11 72 8 [6,5,4,0,1,0,2,0,0,3] [7] [] t38203 = true := by
  decide +kernel
def t38202 : CertTree := (.conflictDup 6 8 8 10)
theorem t38202_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,2,7,6,3] [] [] t38202 = true := by
  decide +kernel
def t38201 : CertTree := (.conflictDup 5 7 8 10)
theorem t38201_ok : checkTreeNode 11 72 8 [5,0,4,0,1,7,2,0,6,3] [] [] t38201 = true := by
  decide +kernel
def t38200 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t38200_ok : checkTreeNode 11 72 8 [5,0,4,7,1,0,2,0,6,3] [] [] t38200 = true := by
  decide +kernel
def t38199 : CertTree := (.branch false t69967 [(3,t69968),(5,t69969),(7,t69970)])
theorem t38199_ok : checkTreeNode 11 72 8 [5,7,4,0,1,0,2,0,6,3] [] [] t38199 = true := by
  dsimp only [t38199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69967_ok,t69968_ok,t69969_ok,t69970_ok]
  decide +kernel
def t38198 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38198_ok : checkTreeNode 11 72 8 [5,0,4,0,1,0,2,0,6,3] [7] [] t38198 = true := by
  decide +kernel
def t38197 : CertTree := (.conflictDup 1 3 8 10)
theorem t38197_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,2,0,7,3] [] [] t38197 = true := by
  decide +kernel
def t38196 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38196_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,2,7,0,3] [] [] t38196 = true := by
  decide +kernel
def t38195 : CertTree := (.conflictDup 1 3 4 7)
theorem t38195_ok : checkTreeNode 11 72 8 [5,6,4,0,1,7,2,0,0,3] [] [] t38195 = true := by
  decide +kernel
def t38194 : CertTree := (.conflictDup 0 2 2 4)
theorem t38194_ok : checkTreeNode 11 72 8 [5,6,4,7,1,0,2,0,0,3] [] [] t38194 = true := by
  decide +kernel
def t38193 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38193_ok : checkTreeNode 11 72 8 [5,6,4,0,1,0,2,0,0,3] [7] [] t38193 = true := by
  decide +kernel
def t38192 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38192_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,2,7,5,3] [] [] t38192 = true := by
  decide +kernel
def t38191 : CertTree := (.conflictDup 4 6 8 10)
theorem t38191_ok : checkTreeNode 11 72 8 [0,4,6,0,1,7,2,0,5,3] [] [] t38191 = true := by
  decide +kernel
def t38190 : CertTree := (.conflictDup 3 5 8 10)
theorem t38190_ok : checkTreeNode 11 72 8 [0,4,6,7,1,0,2,0,5,3] [] [] t38190 = true := by
  decide +kernel
def t38189 : CertTree := (.advance 8 10 t69966)
theorem t38189_ok : checkTreeNode 11 72 8 [7,4,6,0,1,0,2,0,5,3] [] [] t38189 = true := by
  dsimp only [t38189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69966_ok]
  decide +kernel
def t38188 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38188_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,2,0,5,3] [7] [] t38188 = true := by
  decide +kernel
def t38187 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t38187_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,2,7,5,3] [] [] t38187 = true := by
  decide +kernel
def t38186 : CertTree := (.conflictDup 4 6 8 10)
theorem t38186_ok : checkTreeNode 11 72 8 [6,4,0,0,1,7,2,0,5,3] [] [] t38186 = true := by
  decide +kernel
def t38185 : CertTree := (.conflictDup 3 5 8 10)
theorem t38185_ok : checkTreeNode 11 72 8 [6,4,0,7,1,0,2,0,5,3] [] [] t38185 = true := by
  decide +kernel
def t38184 : CertTree := (.advance 8 10 t69965)
theorem t38184_ok : checkTreeNode 11 72 8 [6,4,7,0,1,0,2,0,5,3] [] [] t38184 = true := by
  dsimp only [t38184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69965_ok]
  decide +kernel
def t38183 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38183_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,2,0,5,3] [7] [] t38183 = true := by
  decide +kernel
def t38182 : CertTree := (.conflictDup 0 2 8 10)
theorem t38182_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,2,0,7,3] [] [] t38182 = true := by
  decide +kernel
def t38181 : CertTree := (.conflictDup 1 3 6 8)
theorem t38181_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,2,7,0,3] [] [] t38181 = true := by
  decide +kernel
def t38180 : CertTree := (.conflictDup 1 3 5 7)
theorem t38180_ok : checkTreeNode 11 72 8 [6,4,5,0,1,7,2,0,0,3] [] [] t38180 = true := by
  decide +kernel
def t38179 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38179_ok : checkTreeNode 11 72 8 [6,4,5,7,1,0,2,0,0,3] [] [] t38179 = true := by
  decide +kernel
def t38178 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38178_ok : checkTreeNode 11 72 8 [6,4,5,0,1,0,2,0,0,3] [7] [] t38178 = true := by
  decide +kernel
def t38177 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t38177_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,2,6,7,3] [] [] t38177 = true := by
  decide +kernel
def t38176 : CertTree := (.conflictDup 4 6 6 8)
theorem t38176_ok : checkTreeNode 11 72 8 [5,4,0,0,1,7,2,6,0,3] [] [] t38176 = true := by
  decide +kernel
def t38175 : CertTree := (.conflictDup 3 5 6 8)
theorem t38175_ok : checkTreeNode 11 72 8 [5,4,0,7,1,0,2,6,0,3] [] [] t38175 = true := by
  decide +kernel
def t38174 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38174_ok : checkTreeNode 11 72 8 [5,4,7,0,1,0,2,6,0,3] [] [] t38174 = true := by
  decide +kernel
def t38173 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38173_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,2,6,0,3] [7] [] t38173 = true := by
  decide +kernel
def t38172 : CertTree := (.conflictDup 1 3 8 10)
theorem t38172_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,2,0,7,3] [] [] t38172 = true := by
  decide +kernel
def t38171 : CertTree := (.conflictDup 0 2 6 8)
theorem t38171_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,2,7,0,3] [] [] t38171 = true := by
  decide +kernel
def t38170 : CertTree := (.conflictDup 0 2 5 7)
theorem t38170_ok : checkTreeNode 11 72 8 [5,4,6,0,1,7,2,0,0,3] [] [] t38170 = true := by
  decide +kernel
def t38169 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38169_ok : checkTreeNode 11 72 8 [5,4,6,7,1,0,2,0,0,3] [] [] t38169 = true := by
  decide +kernel
def t38168 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38168_ok : checkTreeNode 11 72 8 [5,4,6,0,1,0,2,0,0,3] [7] [] t38168 = true := by
  decide +kernel
def t18219 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18219_ok : checkTreeNode 11 72 7 [0,0,5,0,1,0,2,6,4,3] [] [] t18219 = true := by
  decide +kernel
def t18218 : CertTree := (.conflictDup 4 6 8 10)
theorem t18218_ok : checkTreeNode 11 72 7 [0,0,5,0,1,6,2,0,4,3] [] [] t18218 = true := by
  decide +kernel
def t18217 : CertTree := (.conflictDup 3 5 8 10)
theorem t18217_ok : checkTreeNode 11 72 7 [0,0,5,6,1,0,2,0,4,3] [] [] t18217 = true := by
  decide +kernel
def t18216 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t18216_ok : checkTreeNode 11 72 7 [0,6,5,0,1,0,2,0,4,3] [] [] t18216 = true := by
  decide +kernel
def t18215 : CertTree := (.advance 8 10 t38216)
theorem t18215_ok : checkTreeNode 11 72 7 [6,0,5,0,1,0,2,0,4,3] [] [] t18215 = true := by
  dsimp only [t18215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38216_ok]
  decide +kernel
def t18214 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18214_ok : checkTreeNode 11 72 7 [0,0,5,0,1,0,2,0,4,3] [6] [] t18214 = true := by
  decide +kernel
def t18213 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18213_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,2,6,4,3] [] [] t18213 = true := by
  decide +kernel
def t18212 : CertTree := (.conflictDup 4 6 8 10)
theorem t18212_ok : checkTreeNode 11 72 7 [0,5,0,0,1,6,2,0,4,3] [] [] t18212 = true := by
  decide +kernel
def t18211 : CertTree := (.conflictDup 3 5 8 10)
theorem t18211_ok : checkTreeNode 11 72 7 [0,5,0,6,1,0,2,0,4,3] [] [] t18211 = true := by
  decide +kernel
def t18210 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t18210_ok : checkTreeNode 11 72 7 [0,5,6,0,1,0,2,0,4,3] [] [] t18210 = true := by
  decide +kernel
def t18209 : CertTree := (.advance 8 10 t38215)
theorem t18209_ok : checkTreeNode 11 72 7 [6,5,0,0,1,0,2,0,4,3] [] [] t18209 = true := by
  dsimp only [t18209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38215_ok]
  decide +kernel
def t18208 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18208_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,2,0,4,3] [6] [] t18208 = true := by
  decide +kernel
def t18207 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18207_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,2,6,4,3] [] [] t18207 = true := by
  decide +kernel
def t18206 : CertTree := (.conflictDup 4 6 8 10)
theorem t18206_ok : checkTreeNode 11 72 7 [5,0,0,0,1,6,2,0,4,3] [] [] t18206 = true := by
  decide +kernel
def t18205 : CertTree := (.conflictDup 3 5 8 10)
theorem t18205_ok : checkTreeNode 11 72 7 [5,0,0,6,1,0,2,0,4,3] [] [] t18205 = true := by
  decide +kernel
def t18204 : CertTree := (.advance 8 10 t38214)
theorem t18204_ok : checkTreeNode 11 72 7 [5,0,6,0,1,0,2,0,4,3] [] [] t18204 = true := by
  dsimp only [t18204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38214_ok]
  decide +kernel
def t18203 : CertTree := (.advance 8 10 t38213)
theorem t18203_ok : checkTreeNode 11 72 7 [5,6,0,0,1,0,2,0,4,3] [] [] t18203 = true := by
  dsimp only [t18203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38213_ok]
  decide +kernel
def t18202 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18202_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,2,0,4,3] [6] [] t18202 = true := by
  decide +kernel
def t18201 : CertTree := (.conflictDup 6 8 8 10)
theorem t18201_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,2,6,5,3] [] [] t18201 = true := by
  decide +kernel
def t18200 : CertTree := (.conflictDup 5 7 8 10)
theorem t18200_ok : checkTreeNode 11 72 7 [0,0,4,0,1,6,2,0,5,3] [] [] t18200 = true := by
  decide +kernel
def t18199 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731031862cb),(2,p 0x2a520e4473143188249),(2,p 0x29081e318a1c7),(1,p 0x318c145),(9,p 0x3)] [])
theorem t18199_ok : checkTreeNode 11 72 7 [0,0,4,6,1,0,2,0,5,3] [] [] t18199 = true := by
  decide +kernel
def t18198 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f1c830a410b),(555,p 0x54a41c78e628b14830a4107)] [])
theorem t18198_ok : checkTreeNode 11 72 7 [0,6,4,0,1,0,2,0,5,3] [] [] t18198 = true := by
  decide +kernel
def t18197 : CertTree := (.branch false t38208 [(1,t38209),(3,t38210),(5,t38211),(7,t38212)])
theorem t18197_ok : checkTreeNode 11 72 7 [6,0,4,0,1,0,2,0,5,3] [] [] t18197 = true := by
  dsimp only [t18197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38208_ok,t38209_ok,t38210_ok,t38211_ok,t38212_ok]
  decide +kernel
def t18196 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18196_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,2,0,5,3] [6] [] t18196 = true := by
  decide +kernel
def t18195 : CertTree := (.conflictDup 1 3 8 10)
theorem t18195_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,2,0,6,3] [] [] t18195 = true := by
  decide +kernel
def t18194 : CertTree := (.dual 10002 [(556,p 0xa94940a49c890628d1483084109),(555,p 0xa94940a49c88e628d1483084109),(556,p 0x54a4a0524e44731458a4187)] [])
theorem t18194_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,2,6,0,3] [] [] t18194 = true := by
  decide +kernel
def t18193 : CertTree := (.conflictDup 1 3 4 7)
theorem t18193_ok : checkTreeNode 11 72 7 [0,5,4,0,1,6,2,0,0,3] [] [] t18193 = true := by
  decide +kernel
def t18192 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18192_ok : checkTreeNode 11 72 7 [0,5,4,6,1,0,2,0,0,3] [] [] t18192 = true := by
  decide +kernel
def t18191 : CertTree := (.branch false t38203 [(3,t38204),(5,t38205),(7,t38206),(8,t38207)])
theorem t18191_ok : checkTreeNode 11 72 7 [6,5,4,0,1,0,2,0,0,3] [] [] t18191 = true := by
  dsimp only [t18191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38203_ok,t38204_ok,t38205_ok,t38206_ok,t38207_ok]
  decide +kernel
def t18190 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18190_ok : checkTreeNode 11 72 7 [0,5,4,0,1,0,2,0,0,3] [6] [] t18190 = true := by
  decide +kernel
def t18189 : CertTree := (.branch false t38198 [(1,t38199),(3,t38200),(5,t38201),(7,t38202)])
theorem t18189_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,2,0,6,3] [] [] t18189 = true := by
  dsimp only [t18189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38198_ok,t38199_ok,t38200_ok,t38201_ok,t38202_ok]
  decide +kernel
def t18188 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18188_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,2,6,0,3] [] [] t18188 = true := by
  decide +kernel
def t18187 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18187_ok : checkTreeNode 11 72 7 [5,0,4,0,1,6,2,0,0,3] [] [] t18187 = true := by
  decide +kernel
def t18186 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18186_ok : checkTreeNode 11 72 7 [5,0,4,6,1,0,2,0,0,3] [] [] t18186 = true := by
  decide +kernel
def t18185 : CertTree := (.branch false t38193 [(3,t38194),(5,t38195),(7,t38196),(8,t38197)])
theorem t18185_ok : checkTreeNode 11 72 7 [5,6,4,0,1,0,2,0,0,3] [] [] t18185 = true := by
  dsimp only [t18185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38193_ok,t38194_ok,t38195_ok,t38196_ok,t38197_ok]
  decide +kernel
def t18184 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18184_ok : checkTreeNode 11 72 7 [5,0,4,0,1,0,2,0,0,3] [6] [] t18184 = true := by
  decide +kernel
def t18183 : CertTree := (.conflictDup 6 8 8 10)
theorem t18183_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,2,6,5,3] [] [] t18183 = true := by
  decide +kernel
def t18182 : CertTree := (.conflictDup 5 7 8 10)
theorem t18182_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,2,0,5,3] [] [] t18182 = true := by
  decide +kernel
def t18181 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t18181_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,2,0,5,3] [] [] t18181 = true := by
  decide +kernel
def t18180 : CertTree := (.branch false t38188 [(0,t38189),(3,t38190),(5,t38191),(7,t38192)])
theorem t18180_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,2,0,5,3] [] [] t18180 = true := by
  dsimp only [t18180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38188_ok,t38189_ok,t38190_ok,t38191_ok,t38192_ok]
  decide +kernel
def t18179 : CertTree := (.branch false t38183 [(2,t38184),(3,t38185),(5,t38186),(7,t38187)])
theorem t18179_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,2,0,5,3] [] [] t18179 = true := by
  dsimp only [t18179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38183_ok,t38184_ok,t38185_ok,t38186_ok,t38187_ok]
  decide +kernel
def t18178 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18178_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,2,0,5,3] [6] [] t18178 = true := by
  decide +kernel
def t18177 : CertTree := (.conflictDup 1 3 8 10)
theorem t18177_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,2,0,6,3] [] [] t18177 = true := by
  decide +kernel
def t18176 : CertTree := (.dual 10002 [(556,p 0xa94940a49c890628d1483084109),(555,p 0xa94940a49c88e628d1483084109),(556,p 0x54a4a0524e44731458a4187)] [])
theorem t18176_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,2,6,0,3] [] [] t18176 = true := by
  decide +kernel
def t18175 : CertTree := (.conflictDup 1 3 4 7)
theorem t18175_ok : checkTreeNode 11 72 7 [0,4,5,0,1,6,2,0,0,3] [] [] t18175 = true := by
  decide +kernel
def t18174 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18174_ok : checkTreeNode 11 72 7 [0,4,5,6,1,0,2,0,0,3] [] [] t18174 = true := by
  decide +kernel
def t18173 : CertTree := (.branch false t38178 [(3,t38179),(5,t38180),(7,t38181),(8,t38182)])
theorem t18173_ok : checkTreeNode 11 72 7 [6,4,5,0,1,0,2,0,0,3] [] [] t18173 = true := by
  dsimp only [t18173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38178_ok,t38179_ok,t38180_ok,t38181_ok,t38182_ok]
  decide +kernel
def t18172 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18172_ok : checkTreeNode 11 72 7 [0,4,5,0,1,0,2,0,0,3] [6] [] t18172 = true := by
  decide +kernel
def t18171 : CertTree := (.conflictDup 0 2 8 10)
theorem t18171_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,0,6,3] [] [] t18171 = true := by
  decide +kernel
def t18170 : CertTree := (.branch false t38173 [(2,t38174),(3,t38175),(5,t38176),(8,t38177)])
theorem t18170_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,6,0,3] [] [] t18170 = true := by
  dsimp only [t18170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38173_ok,t38174_ok,t38175_ok,t38176_ok,t38177_ok]
  decide +kernel
def t18169 : CertTree := (.conflictDup 0 2 4 7)
theorem t18169_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,2,0,0,3] [] [] t18169 = true := by
  decide +kernel
def t18168 : CertTree := (.dual 9 [(1,p 0xaaa520e44831441882c518828c2),(1,p 0x4a52)] [])
theorem t18168_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,2,0,0,3] [] [] t18168 = true := by
  decide +kernel
def t18167 : CertTree := (.branch false t38168 [(3,t38169),(5,t38170),(7,t38171),(8,t38172)])
theorem t18167_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,2,0,0,3] [] [] t18167 = true := by
  dsimp only [t18167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38168_ok,t38169_ok,t38170_ok,t38171_ok,t38172_ok]
  decide +kernel
def t18166 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18166_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,2,0,0,3] [6] [] t18166 = true := by
  decide +kernel
def t6566 : CertTree := (.conflictDup 6 8 8 10)
theorem t6566_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,2,5,4,3] [] [] t6566 = true := by
  decide +kernel
def t6565 : CertTree := (.conflictDup 5 7 8 10)
theorem t6565_ok : checkTreeNode 11 72 6 [0,0,0,0,1,5,2,0,4,3] [] [] t6565 = true := by
  decide +kernel
def t6564 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t6564_ok : checkTreeNode 11 72 6 [0,0,0,5,1,0,2,0,4,3] [] [] t6564 = true := by
  decide +kernel
def t6563 : CertTree := (.branch false t18214 [(0,t18215),(1,t18216),(3,t18217),(5,t18218),(7,t18219)])
theorem t6563_ok : checkTreeNode 11 72 6 [0,0,5,0,1,0,2,0,4,3] [] [] t6563 = true := by
  dsimp only [t6563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18214_ok,t18215_ok,t18216_ok,t18217_ok,t18218_ok,t18219_ok]
  decide +kernel
def t6562 : CertTree := (.branch false t18208 [(0,t18209),(2,t18210),(3,t18211),(5,t18212),(7,t18213)])
theorem t6562_ok : checkTreeNode 11 72 6 [0,5,0,0,1,0,2,0,4,3] [] [] t6562 = true := by
  dsimp only [t6562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18208_ok,t18209_ok,t18210_ok,t18211_ok,t18212_ok,t18213_ok]
  decide +kernel
def t6561 : CertTree := (.branch false t18202 [(1,t18203),(2,t18204),(3,t18205),(5,t18206),(7,t18207)])
theorem t6561_ok : checkTreeNode 11 72 6 [5,0,0,0,1,0,2,0,4,3] [] [] t6561 = true := by
  dsimp only [t6561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18202_ok,t18203_ok,t18204_ok,t18205_ok,t18206_ok,t18207_ok]
  decide +kernel
def t6560 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6560_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,2,0,4,3] [5] [] t6560 = true := by
  decide +kernel
def t6559 : CertTree := (.branch false t18196 [(0,t18197),(1,t18198),(3,t18199),(5,t18200),(7,t18201)])
theorem t6559_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,2,0,5,3] [] [] t6559 = true := by
  dsimp only [t6559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18196_ok,t18197_ok,t18198_ok,t18199_ok,t18200_ok,t18201_ok]
  decide +kernel
def t6558 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6558_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,2,5,0,3] [] [] t6558 = true := by
  decide +kernel
def t6557 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c21051e3906349),(1111,p 0xaa6420e2106122106247),(4444,p 0x3)] [])
theorem t6557_ok : checkTreeNode 11 72 6 [0,0,4,0,1,5,2,0,0,3] [] [] t6557 = true := by
  decide +kernel
def t6556 : CertTree := (.dual 9999 [(833,p 0x1554a41c98e628631031862c9),(417,p 0x1554941c88c62863103186249),(208,p 0x55521071e318a249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t6556_ok : checkTreeNode 11 72 6 [0,0,4,5,1,0,2,0,0,3] [] [] t6556 = true := by
  decide +kernel
def t6555 : CertTree := (.branch false t18190 [(0,t18191),(3,t18192),(5,t18193),(7,t18194),(8,t18195)])
theorem t6555_ok : checkTreeNode 11 72 6 [0,5,4,0,1,0,2,0,0,3] [] [] t6555 = true := by
  dsimp only [t6555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18190_ok,t18191_ok,t18192_ok,t18193_ok,t18194_ok,t18195_ok]
  decide +kernel
def t6554 : CertTree := (.branch false t18184 [(1,t18185),(3,t18186),(5,t18187),(7,t18188),(8,t18189)])
theorem t6554_ok : checkTreeNode 11 72 6 [5,0,4,0,1,0,2,0,0,3] [] [] t6554 = true := by
  dsimp only [t6554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18184_ok,t18185_ok,t18186_ok,t18187_ok,t18188_ok,t18189_ok]
  decide +kernel
def t6553 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6553_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,2,0,0,3] [5] [] t6553 = true := by
  decide +kernel
def t6552 : CertTree := (.branch false t18178 [(0,t18179),(2,t18180),(3,t18181),(5,t18182),(7,t18183)])
theorem t6552_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,0,5,3] [] [] t6552 = true := by
  dsimp only [t6552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18178_ok,t18179_ok,t18180_ok,t18181_ok,t18182_ok,t18183_ok]
  decide +kernel
def t6551 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6551_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,5,0,3] [] [] t6551 = true := by
  decide +kernel
def t6550 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t6550_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,2,0,0,3] [] [] t6550 = true := by
  decide +kernel
def t6549 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6549_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,2,0,0,3] [] [] t6549 = true := by
  decide +kernel
def t6548 : CertTree := (.branch false t18172 [(0,t18173),(3,t18174),(5,t18175),(7,t18176),(8,t18177)])
theorem t6548_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,2,0,0,3] [] [] t6548 = true := by
  dsimp only [t6548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18172_ok,t18173_ok,t18174_ok,t18175_ok,t18176_ok,t18177_ok]
  decide +kernel
def t6547 : CertTree := (.branch false t18166 [(2,t18167),(3,t18168),(5,t18169),(7,t18170),(8,t18171)])
theorem t6547_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,2,0,0,3] [] [] t6547 = true := by
  dsimp only [t6547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18166_ok,t18167_ok,t18168_ok,t18169_ok,t18170_ok,t18171_ok]
  decide +kernel
def t6546 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6546_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,2,0,0,3] [5] [] t6546 = true := by
  decide +kernel
def t1853 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e6962882),(2,p 0xaaa52505511cc51a5922082),(2,p 0xaaa52503cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1853_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,2,0,0] [4] [] t1853 = true := by
  decide +kernel
def t1852 : CertTree := (.branch false t6560 [(0,t6561),(1,t6562),(2,t6563),(3,t6564),(5,t6565),(7,t6566)])
theorem t1852_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,0,4,3] [] [] t1852 = true := by
  dsimp only [t1852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6560_ok,t6561_ok,t6562_ok,t6563_ok,t6564_ok,t6565_ok,t6566_ok]
  decide +kernel
def t1851 : CertTree := (.dual 10002 [(556,p 0x2a5250292722418a3cb2c7),(740,p 0x2a5250292722418a2cb2c7),(185,p 0x2a5250292722418a2cb1c7),(186,p 0xa94940a49c2908145)] [])
theorem t1851_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,4,0,3] [] [] t1851 = true := by
  decide +kernel
def t1850 : CertTree := (.dual 10005 [(556,p 0x2aa94838a418520a3cd34d),(555,p 0x2a52103471c7),(556,p 0x2a52102c71c7),(3333,p 0x3)] [])
theorem t1850_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,2,0,0,3] [] [] t1850 = true := by
  decide +kernel
def t1849 : CertTree := (.dual 50 [(2,p 0x2aa94839524c512620d34b),(1,p 0x2aa9483911cc50e620d2cb),(2,p 0x2aa94838f1cc50e620b2cb),(3,p 0x2a4210143),(2,p 0x264210143),(3,p 0x4a52143),(17,p 0x3)] [])
theorem t1849_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,2,0,0,3] [] [] t1849 = true := by
  decide +kernel
def t1848 : CertTree := (.branch false t6553 [(0,t6554),(1,t6555),(3,t6556),(5,t6557),(7,t6558),(8,t6559)])
theorem t1848_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,2,0,0,3] [] [] t1848 = true := by
  dsimp only [t1848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6553_ok,t6554_ok,t6555_ok,t6556_ok,t6557_ok,t6558_ok,t6559_ok]
  decide +kernel
def t1847 : CertTree := (.branch false t6546 [(0,t6547),(2,t6548),(3,t6549),(5,t6550),(7,t6551),(8,t6552)])
theorem t1847_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,2,0,0,3] [] [] t1847 = true := by
  dsimp only [t1847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6546_ok,t6547_ok,t6548_ok,t6549_ok,t6550_ok,t6551_ok,t6552_ok]
  decide +kernel
end Pure11L72
