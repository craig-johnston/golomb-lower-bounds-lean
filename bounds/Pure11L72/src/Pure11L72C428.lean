import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221099 : CertTree := (.conflictDup 2 5 6 9)
theorem t221099_ok : checkTreeNode 11 72 15 [1,0,10,11,2,6,14,5,4,3] [] [] t221099 = true := by
  decide +kernel
def t221098 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t221098_ok : checkTreeNode 11 72 15 [1,14,10,11,2,6,0,5,4,3] [] [] t221098 = true := by
  decide +kernel
def t221097 : CertTree := (.dual 1 [] [])
theorem t221097_ok : checkTreeNode 11 72 15 [1,0,10,11,2,6,0,5,4,3] [14] [] t221097 = true := by
  decide +kernel
def t221096 : CertTree := (.conflictDup 2 5 6 8)
theorem t221096_ok : checkTreeNode 11 72 15 [1,0,6,11,2,8,14,5,4,3] [] [] t221096 = true := by
  decide +kernel
def t221095 : CertTree := (.conflictDup 0 3 3 6)
theorem t221095_ok : checkTreeNode 11 72 15 [1,14,6,11,2,8,0,5,4,3] [] [] t221095 = true := by
  decide +kernel
def t221094 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t221094_ok : checkTreeNode 11 72 15 [1,0,6,11,2,8,0,5,4,3] [14] [] t221094 = true := by
  decide +kernel
def t221093 : CertTree := (.conflictDup 2 5 7 10)
theorem t221093_ok : checkTreeNode 11 72 15 [1,0,9,10,2,6,5,14,4,3] [] [] t221093 = true := by
  decide +kernel
def t221092 : CertTree := (.conflictDup 1 3 3 7)
theorem t221092_ok : checkTreeNode 11 72 15 [1,14,9,10,2,6,5,0,4,3] [] [] t221092 = true := by
  decide +kernel
def t221091 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t221091_ok : checkTreeNode 11 72 15 [1,0,9,10,2,6,5,0,4,3] [14] [] t221091 = true := by
  decide +kernel
def t221090 : CertTree := (.conflictDup 1 3 7 10)
theorem t221090_ok : checkTreeNode 11 72 15 [1,9,12,0,2,6,5,14,4,3] [] [] t221090 = true := by
  decide +kernel
def t221089 : CertTree := (.conflictDup 0 3 3 6)
theorem t221089_ok : checkTreeNode 11 72 15 [1,9,12,14,2,6,5,0,4,3] [] [] t221089 = true := by
  decide +kernel
def t221088 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t221088_ok : checkTreeNode 11 72 15 [1,9,12,0,2,6,5,0,4,3] [14] [] t221088 = true := by
  decide +kernel
def t221087 : CertTree := (.conflictDup 4 7 7 10)
theorem t221087_ok : checkTreeNode 11 72 15 [1,0,5,6,2,10,9,14,4,3] [] [] t221087 = true := by
  decide +kernel
def t221086 : CertTree := (.conflictDup 1 3 5 7)
theorem t221086_ok : checkTreeNode 11 72 15 [1,14,5,6,2,10,9,0,4,3] [] [] t221086 = true := by
  decide +kernel
def t221085 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t221085_ok : checkTreeNode 11 72 15 [1,0,5,6,2,10,9,0,4,3] [14] [] t221085 = true := by
  decide +kernel
def t209394 : CertTree := (.branch false t221097 [(1,t221098),(6,t221099)])
theorem t209394_ok : checkTreeNode 11 72 14 [1,0,10,11,2,6,0,5,4,3] [] [] t209394 = true := by
  dsimp only [t209394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221097_ok,t221098_ok,t221099_ok]
  decide +kernel
def t209393 : CertTree := (.conflictDup 3 6 6 10)
theorem t209393_ok : checkTreeNode 11 72 14 [1,0,6,13,2,8,11,5,4,3] [] [] t209393 = true := by
  decide +kernel
def t209392 : CertTree := (.conflictDup 0 3 6 9)
theorem t209392_ok : checkTreeNode 11 72 14 [1,13,6,0,2,8,11,5,4,3] [] [] t209392 = true := by
  decide +kernel
def t209391 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t209391_ok : checkTreeNode 11 72 14 [1,0,6,0,2,8,11,5,4,3] [13] [] t209391 = true := by
  decide +kernel
def t209390 : CertTree := (.branch false t221094 [(1,t221095),(6,t221096)])
theorem t209390_ok : checkTreeNode 11 72 14 [1,0,6,11,2,8,0,5,4,3] [] [] t209390 = true := by
  dsimp only [t209390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221094_ok,t221095_ok,t221096_ok]
  decide +kernel
def t209389 : CertTree := (.branch false t221091 [(1,t221092),(7,t221093)])
theorem t209389_ok : checkTreeNode 11 72 14 [1,0,9,10,2,6,5,0,4,3] [] [] t209389 = true := by
  dsimp only [t209389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221091_ok,t221092_ok,t221093_ok]
  decide +kernel
def t209388 : CertTree := (.branch false t221088 [(3,t221089),(7,t221090)])
theorem t209388_ok : checkTreeNode 11 72 14 [1,9,12,0,2,6,5,0,4,3] [] [] t209388 = true := by
  dsimp only [t209388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221088_ok,t221089_ok,t221090_ok]
  decide +kernel
def t209387 : CertTree := (.branch false t221085 [(1,t221086),(7,t221087)])
theorem t209387_ok : checkTreeNode 11 72 14 [1,0,5,6,2,10,9,0,4,3] [] [] t209387 = true := by
  dsimp only [t209387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221085_ok,t221086_ok,t221087_ok]
  decide +kernel
def t187011 : CertTree := (.dual 4 [(4,p 0x2108)] [])
theorem t187011_ok : checkTreeNode 11 72 13 [1,3,5,0,11,2,12,7,10,6] [] [] t187011 = true := by
  decide +kernel
def t187010 : CertTree := (.conflictDup 3 5 7 10)
theorem t187010_ok : checkTreeNode 11 72 13 [1,3,5,12,11,2,0,7,10,6] [] [] t187010 = true := by
  decide +kernel
def t187009 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t187009_ok : checkTreeNode 11 72 13 [1,3,5,0,11,2,0,7,10,6] [12] [] t187009 = true := by
  decide +kernel
def t187008 : CertTree := (.dual 5 [(1,p 0x24420c2104),(1,p 0x122106)] [])
theorem t187008_ok : checkTreeNode 11 72 13 [1,3,5,0,11,2,12,6,10,7] [] [] t187008 = true := by
  decide +kernel
def t187007 : CertTree := (.conflictDup 2 4 8 10)
theorem t187007_ok : checkTreeNode 11 72 13 [1,3,5,12,11,2,0,6,10,7] [] [] t187007 = true := by
  decide +kernel
def t187006 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t187006_ok : checkTreeNode 11 72 13 [1,3,5,0,11,2,0,6,10,7] [12] [] t187006 = true := by
  decide +kernel
def t187005 : CertTree := (.advance 3 5 t209394)
theorem t187005_ok : checkTreeNode 11 72 13 [1,0,10,11,2,6,0,5,4,3] [] [] t187005 = true := by
  dsimp only [t187005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209394_ok]
  decide +kernel
def t187004 : CertTree := (.branch false t209391 [(1,t209392),(3,t209393)])
theorem t187004_ok : checkTreeNode 11 72 13 [1,0,6,0,2,8,11,5,4,3] [] [] t187004 = true := by
  dsimp only [t187004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209391_ok,t209392_ok,t209393_ok]
  decide +kernel
def t187003 : CertTree := (.advance 3 5 t209390)
theorem t187003_ok : checkTreeNode 11 72 13 [1,0,6,11,2,8,0,5,4,3] [] [] t187003 = true := by
  dsimp only [t187003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209390_ok]
  decide +kernel
def t187002 : CertTree := (.advance 4 7 t209389)
theorem t187002_ok : checkTreeNode 11 72 13 [1,0,9,10,2,6,5,0,4,3] [] [] t187002 = true := by
  dsimp only [t187002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209389_ok]
  decide +kernel
def t187001 : CertTree := (.dual 6 [(1,p 0xf2c318818c2)] [])
theorem t187001_ok : checkTreeNode 11 72 13 [1,9,0,0,2,6,5,12,4,3] [] [] t187001 = true := by
  decide +kernel
def t187000 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187000_ok : checkTreeNode 11 72 13 [1,9,0,12,2,6,5,0,4,3] [] [] t187000 = true := by
  decide +kernel
def t186999 : CertTree := (.advance 4 7 t209388)
theorem t186999_ok : checkTreeNode 11 72 13 [1,9,12,0,2,6,5,0,4,3] [] [] t186999 = true := by
  dsimp only [t186999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209388_ok]
  decide +kernel
def t186998 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t186998_ok : checkTreeNode 11 72 13 [1,9,0,0,2,6,5,0,4,3] [12] [] t186998 = true := by
  decide +kernel
def t186997 : CertTree := (.conflictDup 4 6 6 8)
theorem t186997_ok : checkTreeNode 11 72 13 [1,10,0,6,2,12,5,9,4,3] [] [] t186997 = true := by
  decide +kernel
def t186996 : CertTree := (.conflictDup 2 4 6 9)
theorem t186996_ok : checkTreeNode 11 72 13 [1,10,12,6,2,0,5,9,4,3] [] [] t186996 = true := by
  decide +kernel
def t186995 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t186995_ok : checkTreeNode 11 72 13 [1,10,0,6,2,0,5,9,4,3] [12] [] t186995 = true := by
  decide +kernel
def t186994 : CertTree := (.conflictDup 1 3 7 10)
theorem t186994_ok : checkTreeNode 11 72 13 [1,10,9,6,2,0,5,12,4,3] [] [] t186994 = true := by
  decide +kernel
def t186993 : CertTree := (.conflictDup 2 5 5 7)
theorem t186993_ok : checkTreeNode 11 72 13 [1,10,9,6,2,12,5,0,4,3] [] [] t186993 = true := by
  decide +kernel
def t186992 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186992_ok : checkTreeNode 11 72 13 [1,10,9,6,2,0,5,0,4,3] [12] [] t186992 = true := by
  decide +kernel
def t186991 : CertTree := (.conflictDup 3 6 6 9)
theorem t186991_ok : checkTreeNode 11 72 13 [1,9,0,6,2,12,5,11,4,3] [] [] t186991 = true := by
  decide +kernel
def t186990 : CertTree := (.conflictDup 2 4 7 10)
theorem t186990_ok : checkTreeNode 11 72 13 [1,9,12,6,2,0,5,11,4,3] [] [] t186990 = true := by
  decide +kernel
def t186989 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t186989_ok : checkTreeNode 11 72 13 [1,9,0,6,2,0,5,11,4,3] [12] [] t186989 = true := by
  decide +kernel
def t186988 : CertTree := (.conflictDup 3 6 7 10)
theorem t186988_ok : checkTreeNode 11 72 13 [1,9,0,6,2,11,5,12,4,3] [] [] t186988 = true := by
  decide +kernel
def t186987 : CertTree := (.conflictDup 2 4 4 7)
theorem t186987_ok : checkTreeNode 11 72 13 [1,9,12,6,2,11,5,0,4,3] [] [] t186987 = true := by
  decide +kernel
def t186986 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t186986_ok : checkTreeNode 11 72 13 [1,9,0,6,2,11,5,0,4,3] [12] [] t186986 = true := by
  decide +kernel
def t186985 : CertTree := (.conflictDup 2 5 7 10)
theorem t186985_ok : checkTreeNode 11 72 13 [1,9,11,6,2,0,5,12,4,3] [] [] t186985 = true := by
  decide +kernel
def t186984 : CertTree := (.conflictDup 2 4 5 7)
theorem t186984_ok : checkTreeNode 11 72 13 [1,9,11,6,2,12,5,0,4,3] [] [] t186984 = true := by
  decide +kernel
def t186983 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186983_ok : checkTreeNode 11 72 13 [1,9,11,6,2,0,5,0,4,3] [12] [] t186983 = true := by
  decide +kernel
def t186982 : CertTree := (.conflictDup 4 7 7 10)
theorem t186982_ok : checkTreeNode 11 72 13 [1,9,5,0,2,6,11,12,4,3] [] [] t186982 = true := by
  decide +kernel
def t186981 : CertTree := (.conflictDup 2 4 5 7)
theorem t186981_ok : checkTreeNode 11 72 13 [1,9,5,12,2,6,11,0,4,3] [] [] t186981 = true := by
  decide +kernel
def t186980 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t186980_ok : checkTreeNode 11 72 13 [1,9,5,0,2,6,11,0,4,3] [12] [] t186980 = true := by
  decide +kernel
def t186979 : CertTree := (.conflictDup 3 6 7 10)
theorem t186979_ok : checkTreeNode 11 72 13 [1,9,5,11,2,6,0,12,4,3] [] [] t186979 = true := by
  decide +kernel
def t186978 : CertTree := (.conflictDup 2 5 5 7)
theorem t186978_ok : checkTreeNode 11 72 13 [1,9,5,11,2,6,12,0,4,3] [] [] t186978 = true := by
  decide +kernel
def t186977 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t186977_ok : checkTreeNode 11 72 13 [1,9,5,11,2,6,0,0,4,3] [12] [] t186977 = true := by
  decide +kernel
def t186976 : CertTree := (.conflictDup 4 6 7 9)
theorem t186976_ok : checkTreeNode 11 72 13 [1,0,5,6,2,12,9,10,4,3] [] [] t186976 = true := by
  decide +kernel
def t186975 : CertTree := (.conflictDup 1 3 7 10)
theorem t186975_ok : checkTreeNode 11 72 13 [1,12,5,6,2,0,9,10,4,3] [] [] t186975 = true := by
  decide +kernel
def t186974 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t186974_ok : checkTreeNode 11 72 13 [1,0,5,6,2,0,9,10,4,3] [12] [] t186974 = true := by
  decide +kernel
def t186973 : CertTree := (.advance 2 5 t209387)
theorem t186973_ok : checkTreeNode 11 72 13 [1,0,5,6,2,10,9,0,4,3] [] [] t186973 = true := by
  dsimp only [t186973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209387_ok]
  decide +kernel
def t155833 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t155833_ok : checkTreeNode 11 72 12 [1,3,5,0,0,2,11,7,10,6] [] [] t155833 = true := by
  decide +kernel
def t155832 : CertTree := (.branch false t187009 [(3,t187010),(6,t187011)])
theorem t155832_ok : checkTreeNode 11 72 12 [1,3,5,0,11,2,0,7,10,6] [] [] t155832 = true := by
  dsimp only [t155832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187009_ok,t187010_ok,t187011_ok]
  decide +kernel
def t155831 : CertTree := (.conflictDup 2 4 8 10)
theorem t155831_ok : checkTreeNode 11 72 12 [1,3,5,11,0,2,0,7,10,6] [] [] t155831 = true := by
  decide +kernel
def t155830 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t155830_ok : checkTreeNode 11 72 12 [1,3,5,0,0,2,0,7,10,6] [11] [] t155830 = true := by
  decide +kernel
def t155829 : CertTree := (.conflictDup 6 8 8 10)
theorem t155829_ok : checkTreeNode 11 72 12 [1,3,5,0,0,2,11,6,10,7] [] [] t155829 = true := by
  decide +kernel
def t155828 : CertTree := (.branch false t187006 [(3,t187007),(6,t187008)])
theorem t155828_ok : checkTreeNode 11 72 12 [1,3,5,0,11,2,0,6,10,7] [] [] t155828 = true := by
  dsimp only [t155828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187006_ok,t187007_ok,t187008_ok]
  decide +kernel
def t155827 : CertTree := (.conflictDup 2 4 7 9)
theorem t155827_ok : checkTreeNode 11 72 12 [1,3,5,11,0,2,0,6,10,7] [] [] t155827 = true := by
  decide +kernel
def t155826 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t155826_ok : checkTreeNode 11 72 12 [1,3,5,0,0,2,0,6,10,7] [11] [] t155826 = true := by
  decide +kernel
def t155825 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t155825_ok : checkTreeNode 11 72 12 [1,0,10,0,2,6,11,5,4,3] [] [] t155825 = true := by
  decide +kernel
def t155824 : CertTree := (.advance 7 10 t187005)
theorem t155824_ok : checkTreeNode 11 72 12 [1,0,10,11,2,6,0,5,4,3] [] [] t155824 = true := by
  dsimp only [t155824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187005_ok]
  decide +kernel
def t155823 : CertTree := (.conflictDup 0 2 7 10)
theorem t155823_ok : checkTreeNode 11 72 12 [1,11,10,0,2,6,0,5,4,3] [] [] t155823 = true := by
  decide +kernel
def t155822 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t155822_ok : checkTreeNode 11 72 12 [1,0,10,0,2,6,0,5,4,3] [11] [] t155822 = true := by
  decide +kernel
def t155821 : CertTree := (.conflictDup 3 6 6 9)
theorem t155821_ok : checkTreeNode 11 72 12 [1,0,0,6,2,11,10,5,4,3] [] [] t155821 = true := by
  decide +kernel
def t155820 : CertTree := (.conflictDup 2 5 6 9)
theorem t155820_ok : checkTreeNode 11 72 12 [1,0,11,6,2,0,10,5,4,3] [] [] t155820 = true := by
  decide +kernel
def t155819 : CertTree := (.conflictDup 0 2 7 10)
theorem t155819_ok : checkTreeNode 11 72 12 [1,11,0,6,2,0,10,5,4,3] [] [] t155819 = true := by
  decide +kernel
def t155818 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t155818_ok : checkTreeNode 11 72 12 [1,0,0,6,2,0,10,5,4,3] [11] [] t155818 = true := by
  decide +kernel
def t155817 : CertTree := (.advance 7 10 t187004)
theorem t155817_ok : checkTreeNode 11 72 12 [1,0,6,0,2,8,11,5,4,3] [] [] t155817 = true := by
  dsimp only [t155817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187004_ok]
  decide +kernel
def t155816 : CertTree := (.advance 7 10 t187003)
theorem t155816_ok : checkTreeNode 11 72 12 [1,0,6,11,2,8,0,5,4,3] [] [] t155816 = true := by
  dsimp only [t155816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187003_ok]
  decide +kernel
def t155815 : CertTree := (.conflictDup 0 2 7 10)
theorem t155815_ok : checkTreeNode 11 72 12 [1,11,6,0,2,8,0,5,4,3] [] [] t155815 = true := by
  decide +kernel
def t155814 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t155814_ok : checkTreeNode 11 72 12 [1,0,6,0,2,8,0,5,4,3] [11] [] t155814 = true := by
  decide +kernel
def t155813 : CertTree := (.advance 3 5 t187002)
theorem t155813_ok : checkTreeNode 11 72 12 [1,0,9,10,2,6,5,0,4,3] [] [] t155813 = true := by
  dsimp only [t155813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187002_ok]
  decide +kernel
def t155812 : CertTree := (.branch false t186998 [(2,t186999),(3,t187000),(7,t187001)])
theorem t155812_ok : checkTreeNode 11 72 12 [1,9,0,0,2,6,5,0,4,3] [] [] t155812 = true := by
  dsimp only [t155812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186998_ok,t186999_ok,t187000_ok,t187001_ok]
  decide +kernel
def t155811 : CertTree := (.branch false t186995 [(2,t186996),(5,t186997)])
theorem t155811_ok : checkTreeNode 11 72 12 [1,10,0,6,2,0,5,9,4,3] [] [] t155811 = true := by
  dsimp only [t155811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186995_ok,t186996_ok,t186997_ok]
  decide +kernel
def t155810 : CertTree := (.branch false t186992 [(5,t186993),(7,t186994)])
theorem t155810_ok : checkTreeNode 11 72 12 [1,10,9,6,2,0,5,0,4,3] [] [] t155810 = true := by
  dsimp only [t155810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186992_ok,t186993_ok,t186994_ok]
  decide +kernel
def t155809 : CertTree := (.branch false t186989 [(2,t186990),(5,t186991)])
theorem t155809_ok : checkTreeNode 11 72 12 [1,9,0,6,2,0,5,11,4,3] [] [] t155809 = true := by
  dsimp only [t155809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186989_ok,t186990_ok,t186991_ok]
  decide +kernel
def t155808 : CertTree := (.branch false t186986 [(2,t186987),(7,t186988)])
theorem t155808_ok : checkTreeNode 11 72 12 [1,9,0,6,2,11,5,0,4,3] [] [] t155808 = true := by
  dsimp only [t155808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186986_ok,t186987_ok,t186988_ok]
  decide +kernel
def t155807 : CertTree := (.branch false t186983 [(5,t186984),(7,t186985)])
theorem t155807_ok : checkTreeNode 11 72 12 [1,9,11,6,2,0,5,0,4,3] [] [] t155807 = true := by
  dsimp only [t155807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186983_ok,t186984_ok,t186985_ok]
  decide +kernel
def t155806 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t155806_ok : checkTreeNode 11 72 12 [1,9,0,6,2,0,5,0,4,3] [11] [] t155806 = true := by
  decide +kernel
def t155805 : CertTree := (.conflictDup 2 5 7 10)
theorem t155805_ok : checkTreeNode 11 72 12 [1,8,6,10,2,0,5,11,4,3] [] [] t155805 = true := by
  decide +kernel
def t155804 : CertTree := (.conflictDup 2 4 5 7)
theorem t155804_ok : checkTreeNode 11 72 12 [1,8,6,10,2,11,5,0,4,3] [] [] t155804 = true := by
  decide +kernel
def t155803 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155803_ok : checkTreeNode 11 72 12 [1,8,6,10,2,0,5,0,4,3] [11] [] t155803 = true := by
  decide +kernel
def t155802 : CertTree := (.conflictDup 4 7 7 10)
theorem t155802_ok : checkTreeNode 11 72 12 [1,8,5,0,2,10,6,11,4,3] [] [] t155802 = true := by
  decide +kernel
def t155801 : CertTree := (.conflictDup 2 4 5 7)
theorem t155801_ok : checkTreeNode 11 72 12 [1,8,5,11,2,10,6,0,4,3] [] [] t155801 = true := by
  decide +kernel
def t155800 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t155800_ok : checkTreeNode 11 72 12 [1,8,5,0,2,10,6,0,4,3] [11] [] t155800 = true := by
  decide +kernel
def t155799 : CertTree := (.conflictDup 2 4 7 9)
theorem t155799_ok : checkTreeNode 11 72 12 [1,8,5,10,2,0,6,11,4,3] [] [] t155799 = true := by
  decide +kernel
def t155798 : CertTree := (.conflictDup 2 5 5 7)
theorem t155798_ok : checkTreeNode 11 72 12 [1,8,5,10,2,11,6,0,4,3] [] [] t155798 = true := by
  decide +kernel
def t155797 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155797_ok : checkTreeNode 11 72 12 [1,8,5,10,2,0,6,0,4,3] [11] [] t155797 = true := by
  decide +kernel
def t155796 : CertTree := (.conflictDup 2 5 5 7)
theorem t155796_ok : checkTreeNode 11 72 12 [1,0,5,10,2,6,11,9,4,3] [] [] t155796 = true := by
  decide +kernel
def t155795 : CertTree := (.conflictDup 1 3 7 10)
theorem t155795_ok : checkTreeNode 11 72 12 [1,11,5,10,2,6,0,9,4,3] [] [] t155795 = true := by
  decide +kernel
def t155794 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t155794_ok : checkTreeNode 11 72 12 [1,0,5,10,2,6,0,9,4,3] [11] [] t155794 = true := by
  decide +kernel
def t155793 : CertTree := (.conflictDup 0 3 7 9)
theorem t155793_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,0,11,4,3] [] [] t155793 = true := by
  decide +kernel
def t155792 : CertTree := (.branch false t186980 [(3,t186981),(7,t186982)])
theorem t155792_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,11,0,4,3] [] [] t155792 = true := by
  dsimp only [t155792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186980_ok,t186981_ok,t186982_ok]
  decide +kernel
def t155791 : CertTree := (.branch false t186977 [(6,t186978),(7,t186979)])
theorem t155791_ok : checkTreeNode 11 72 12 [1,9,5,11,2,6,0,0,4,3] [] [] t155791 = true := by
  dsimp only [t155791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186977_ok,t186978_ok,t186979_ok]
  decide +kernel
def t155790 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t155790_ok : checkTreeNode 11 72 12 [1,9,5,0,2,6,0,0,4,3] [11] [] t155790 = true := by
  decide +kernel
def t155789 : CertTree := (.branch false t186974 [(1,t186975),(5,t186976)])
theorem t155789_ok : checkTreeNode 11 72 12 [1,0,5,6,2,0,9,10,4,3] [] [] t155789 = true := by
  dsimp only [t155789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186974_ok,t186975_ok,t186976_ok]
  decide +kernel
def t155788 : CertTree := (.advance 4 6 t186973)
theorem t155788_ok : checkTreeNode 11 72 12 [1,0,5,6,2,10,9,0,4,3] [] [] t155788 = true := by
  dsimp only [t155788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186973_ok]
  decide +kernel
def t118426 : CertTree := (.branch false t155830 [(3,t155831),(4,t155832),(6,t155833)])
theorem t118426_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,0,7,10,6] [] [] t118426 = true := by
  dsimp only [t118426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155830_ok,t155831_ok,t155832_ok,t155833_ok]
  decide +kernel
def t118425 : CertTree := (.dual 10001 [(1667,p 0x1525281a48841842082102),(3333,p 0x25291a2108)] [])
theorem t118425_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,10,7,0,6] [] [] t118425 = true := by
  decide +kernel
def t118424 : CertTree := (.dual 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] [])
theorem t118424_ok : checkTreeNode 11 72 11 [1,3,5,0,10,2,0,7,0,6] [] [] t118424 = true := by
  decide +kernel
def t118423 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t118423_ok : checkTreeNode 11 72 11 [1,3,5,10,0,2,0,7,0,6] [] [] t118423 = true := by
  decide +kernel
def t118422 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t118422_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,0,7,0,6] [10] [] t118422 = true := by
  decide +kernel
def t118421 : CertTree := (.branch false t155826 [(3,t155827),(4,t155828),(6,t155829)])
theorem t118421_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,0,6,10,7] [] [] t118421 = true := by
  dsimp only [t118421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155826_ok,t155827_ok,t155828_ok,t155829_ok]
  decide +kernel
def t118420 : CertTree := (.dual 10001 [(1667,p 0x54a4a06922106),(3333,p 0x94a46922106)] [])
theorem t118420_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,10,6,0,7] [] [] t118420 = true := by
  decide +kernel
def t118419 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t118419_ok : checkTreeNode 11 72 11 [1,3,5,0,10,2,0,6,0,7] [] [] t118419 = true := by
  decide +kernel
def t118418 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t118418_ok : checkTreeNode 11 72 11 [1,3,5,10,0,2,0,6,0,7] [] [] t118418 = true := by
  decide +kernel
def t118417 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t118417_ok : checkTreeNode 11 72 11 [1,3,5,0,0,2,0,6,0,7] [10] [] t118417 = true := by
  decide +kernel
def t118416 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t118416_ok : checkTreeNode 11 72 11 [1,0,0,0,2,6,10,5,4,3] [] [] t118416 = true := by
  decide +kernel
def t118415 : CertTree := (.conflictDup 3 5 7 10)
theorem t118415_ok : checkTreeNode 11 72 11 [1,0,0,10,2,6,0,5,4,3] [] [] t118415 = true := by
  decide +kernel
def t118414 : CertTree := (.branch false t155822 [(1,t155823),(3,t155824),(6,t155825)])
theorem t118414_ok : checkTreeNode 11 72 11 [1,0,10,0,2,6,0,5,4,3] [] [] t118414 = true := by
  dsimp only [t118414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155822_ok,t155823_ok,t155824_ok,t155825_ok]
  decide +kernel
def t118413 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t118413_ok : checkTreeNode 11 72 11 [1,10,0,0,2,6,0,5,4,3] [] [] t118413 = true := by
  decide +kernel
def t118412 : CertTree := (.dual 5000 [(294,p 0x1524e612728d14830e1882),(1765,p 0x39ce14840a1082),(294,p 0x739c1084)] [])
theorem t118412_ok : checkTreeNode 11 72 11 [1,0,0,0,2,6,0,5,4,3] [10] [] t118412 = true := by
  decide +kernel
def t118411 : CertTree := (.branch false t155818 [(1,t155819),(2,t155820),(5,t155821)])
theorem t118411_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,10,5,4,3] [] [] t118411 = true := by
  dsimp only [t118411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155818_ok,t155819_ok,t155820_ok,t155821_ok]
  decide +kernel
def t118410 : CertTree := (.conflictDup 4 6 7 10)
theorem t118410_ok : checkTreeNode 11 72 11 [1,0,0,6,2,10,0,5,4,3] [] [] t118410 = true := by
  decide +kernel
def t118409 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t118409_ok : checkTreeNode 11 72 11 [1,0,10,6,2,0,0,5,4,3] [] [] t118409 = true := by
  decide +kernel
def t118408 : CertTree := (.dual 2 [(1,p 0xf34631418c6),(1,p 0x739c18c6)] [])
theorem t118408_ok : checkTreeNode 11 72 11 [1,10,0,6,2,0,0,5,4,3] [] [] t118408 = true := by
  decide +kernel
def t118407 : CertTree := (.dual 16 [(1,p 0x2a99262863106962882),(2,p 0x1334631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t118407_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,0,5,4,3] [10] [] t118407 = true := by
  decide +kernel
def t118406 : CertTree := (.conflictDup 4 6 7 10)
theorem t118406_ok : checkTreeNode 11 72 11 [1,0,6,0,2,10,8,5,4,3] [] [] t118406 = true := by
  decide +kernel
def t118405 : CertTree := (.conflictDup 3 5 7 10)
theorem t118405_ok : checkTreeNode 11 72 11 [1,0,6,10,2,0,8,5,4,3] [] [] t118405 = true := by
  decide +kernel
def t118404 : CertTree := (.conflictDup 0 3 6 9)
theorem t118404_ok : checkTreeNode 11 72 11 [1,10,6,0,2,0,8,5,4,3] [] [] t118404 = true := by
  decide +kernel
def t118403 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t118403_ok : checkTreeNode 11 72 11 [1,0,6,0,2,0,8,5,4,3] [10] [] t118403 = true := by
  decide +kernel
def t118402 : CertTree := (.branch false t155814 [(1,t155815),(3,t155816),(6,t155817)])
theorem t118402_ok : checkTreeNode 11 72 11 [1,0,6,0,2,8,0,5,4,3] [] [] t118402 = true := by
  dsimp only [t118402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155814_ok,t155815_ok,t155816_ok,t155817_ok]
  decide +kernel
def t118401 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t118401_ok : checkTreeNode 11 72 11 [1,0,9,0,2,6,5,10,4,3] [] [] t118401 = true := by
  decide +kernel
def t118400 : CertTree := (.advance 5 7 t155813)
theorem t118400_ok : checkTreeNode 11 72 11 [1,0,9,10,2,6,5,0,4,3] [] [] t118400 = true := by
  dsimp only [t118400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155813_ok]
  decide +kernel
def t118399 : CertTree := (.conflictDup 0 2 5 7)
theorem t118399_ok : checkTreeNode 11 72 11 [1,10,9,0,2,6,5,0,4,3] [] [] t118399 = true := by
  decide +kernel
def t118398 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118398_ok : checkTreeNode 11 72 11 [1,0,9,0,2,6,5,0,4,3] [10] [] t118398 = true := by
  decide +kernel
def t118397 : CertTree := (.advance 5 7 t155812)
theorem t118397_ok : checkTreeNode 11 72 11 [1,9,0,0,2,6,5,0,4,3] [] [] t118397 = true := by
  dsimp only [t118397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155812_ok]
  decide +kernel
def t118396 : CertTree := (.conflictDup 3 6 6 9)
theorem t118396_ok : checkTreeNode 11 72 11 [1,0,0,6,2,10,5,9,4,3] [] [] t118396 = true := by
  decide +kernel
def t118395 : CertTree := (.conflictDup 2 4 7 10)
theorem t118395_ok : checkTreeNode 11 72 11 [1,0,10,6,2,0,5,9,4,3] [] [] t118395 = true := by
  decide +kernel
def t118394 : CertTree := (.advance 0 2 t155811)
theorem t118394_ok : checkTreeNode 11 72 11 [1,10,0,6,2,0,5,9,4,3] [] [] t118394 = true := by
  dsimp only [t118394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155811_ok]
  decide +kernel
def t118393 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t118393_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,5,9,4,3] [10] [] t118393 = true := by
  decide +kernel
def t118392 : CertTree := (.conflictDup 3 6 7 10)
theorem t118392_ok : checkTreeNode 11 72 11 [1,0,0,6,2,9,5,10,4,3] [] [] t118392 = true := by
  decide +kernel
def t118391 : CertTree := (.conflictDup 2 4 4 7)
theorem t118391_ok : checkTreeNode 11 72 11 [1,0,10,6,2,9,5,0,4,3] [] [] t118391 = true := by
  decide +kernel
def t118390 : CertTree := (.conflictDup 0 2 4 6)
theorem t118390_ok : checkTreeNode 11 72 11 [1,10,0,6,2,9,5,0,4,3] [] [] t118390 = true := by
  decide +kernel
def t118389 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t118389_ok : checkTreeNode 11 72 11 [1,0,0,6,2,9,5,0,4,3] [10] [] t118389 = true := by
  decide +kernel
def t118388 : CertTree := (.conflictDup 2 5 7 10)
theorem t118388_ok : checkTreeNode 11 72 11 [1,0,9,6,2,0,5,10,4,3] [] [] t118388 = true := by
  decide +kernel
def t118387 : CertTree := (.conflictDup 2 4 5 7)
theorem t118387_ok : checkTreeNode 11 72 11 [1,0,9,6,2,10,5,0,4,3] [] [] t118387 = true := by
  decide +kernel
def t118386 : CertTree := (.advance 0 2 t155810)
theorem t118386_ok : checkTreeNode 11 72 11 [1,10,9,6,2,0,5,0,4,3] [] [] t118386 = true := by
  dsimp only [t118386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155810_ok]
  decide +kernel
def t118385 : CertTree := (.dual 8 [(1,p 0x2a520e3c7314398818c3162882),(1,p 0x8420318c)] [])
theorem t118385_ok : checkTreeNode 11 72 11 [1,0,9,6,2,0,5,0,4,3] [10] [] t118385 = true := by
  decide +kernel
def t118384 : CertTree := (.branch false t155806 [(2,t155807),(5,t155808),(7,t155809)])
theorem t118384_ok : checkTreeNode 11 72 11 [1,9,0,6,2,0,5,0,4,3] [] [] t118384 = true := by
  dsimp only [t118384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155806_ok,t155807_ok,t155808_ok,t155809_ok]
  decide +kernel
def t118383 : CertTree := (.conflictDup 1 3 7 9)
theorem t118383_ok : checkTreeNode 11 72 11 [1,8,6,0,2,0,5,10,4,3] [] [] t118383 = true := by
  decide +kernel
def t118382 : CertTree := (.conflictDup 0 3 5 7)
theorem t118382_ok : checkTreeNode 11 72 11 [1,8,6,0,2,10,5,0,4,3] [] [] t118382 = true := by
  decide +kernel
def t118381 : CertTree := (.branch false t155803 [(5,t155804),(7,t155805)])
theorem t118381_ok : checkTreeNode 11 72 11 [1,8,6,10,2,0,5,0,4,3] [] [] t118381 = true := by
  dsimp only [t118381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155803_ok,t155804_ok,t155805_ok]
  decide +kernel
def t118380 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t118380_ok : checkTreeNode 11 72 11 [1,8,6,0,2,0,5,0,4,3] [10] [] t118380 = true := by
  decide +kernel
def t118379 : CertTree := (.conflictDup 0 3 7 9)
theorem t118379_ok : checkTreeNode 11 72 11 [1,8,5,0,2,0,6,10,4,3] [] [] t118379 = true := by
  decide +kernel
def t118378 : CertTree := (.branch false t155800 [(3,t155801),(7,t155802)])
theorem t118378_ok : checkTreeNode 11 72 11 [1,8,5,0,2,10,6,0,4,3] [] [] t118378 = true := by
  dsimp only [t118378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155800_ok,t155801_ok,t155802_ok]
  decide +kernel
def t118377 : CertTree := (.branch false t155797 [(5,t155798),(7,t155799)])
theorem t118377_ok : checkTreeNode 11 72 11 [1,8,5,10,2,0,6,0,4,3] [] [] t118377 = true := by
  dsimp only [t118377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155797_ok,t155798_ok,t155799_ok]
  decide +kernel
def t118376 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t118376_ok : checkTreeNode 11 72 11 [1,8,5,0,2,0,6,0,4,3] [10] [] t118376 = true := by
  decide +kernel
def t118375 : CertTree := (.conflictDup 5 7 7 10)
theorem t118375_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,10,9,4,3] [] [] t118375 = true := by
  decide +kernel
def t118374 : CertTree := (.branch false t155794 [(1,t155795),(6,t155796)])
theorem t118374_ok : checkTreeNode 11 72 11 [1,0,5,10,2,6,0,9,4,3] [] [] t118374 = true := by
  dsimp only [t118374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155794_ok,t155795_ok,t155796_ok]
  decide +kernel
def t118373 : CertTree := (.conflictDup 0 3 7 10)
theorem t118373_ok : checkTreeNode 11 72 11 [1,10,5,0,2,6,0,9,4,3] [] [] t118373 = true := by
  decide +kernel
def t118372 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t118372_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,0,9,4,3] [10] [] t118372 = true := by
  decide +kernel
def t118371 : CertTree := (.conflictDup 4 7 7 10)
theorem t118371_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,9,10,4,3] [] [] t118371 = true := by
  decide +kernel
def t118370 : CertTree := (.conflictDup 2 4 5 7)
theorem t118370_ok : checkTreeNode 11 72 11 [1,0,5,10,2,6,9,0,4,3] [] [] t118370 = true := by
  decide +kernel
def t118369 : CertTree := (.conflictDup 1 3 5 7)
theorem t118369_ok : checkTreeNode 11 72 11 [1,10,5,0,2,6,9,0,4,3] [] [] t118369 = true := by
  decide +kernel
def t118368 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t118368_ok : checkTreeNode 11 72 11 [1,0,5,0,2,6,9,0,4,3] [10] [] t118368 = true := by
  decide +kernel
def t118367 : CertTree := (.conflictDup 3 6 7 10)
theorem t118367_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,0,10,4,3] [] [] t118367 = true := by
  decide +kernel
def t118366 : CertTree := (.conflictDup 2 5 5 7)
theorem t118366_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,10,0,4,3] [] [] t118366 = true := by
  decide +kernel
def t118365 : CertTree := (.conflictDup 0 2 3 5)
theorem t118365_ok : checkTreeNode 11 72 11 [1,10,5,9,2,6,0,0,4,3] [] [] t118365 = true := by
  decide +kernel
def t118364 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t118364_ok : checkTreeNode 11 72 11 [1,0,5,9,2,6,0,0,4,3] [10] [] t118364 = true := by
  decide +kernel
def t118363 : CertTree := (.branch false t155790 [(3,t155791),(6,t155792),(7,t155793)])
theorem t118363_ok : checkTreeNode 11 72 11 [1,9,5,0,2,6,0,0,4,3] [] [] t118363 = true := by
  dsimp only [t118363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155790_ok,t155791_ok,t155792_ok,t155793_ok]
  decide +kernel
def t118362 : CertTree := (.advance 2 4 t155789)
theorem t118362_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,9,10,4,3] [] [] t118362 = true := by
  dsimp only [t118362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155789_ok]
  decide +kernel
def t118361 : CertTree := (.advance 2 4 t155788)
theorem t118361_ok : checkTreeNode 11 72 11 [1,0,5,6,2,10,9,0,4,3] [] [] t118361 = true := by
  dsimp only [t118361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155788_ok]
  decide +kernel
def t118360 : CertTree := (.conflictDup 0 2 2 4)
theorem t118360_ok : checkTreeNode 11 72 11 [1,10,5,6,2,0,9,0,4,3] [] [] t118360 = true := by
  decide +kernel
def t118359 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t118359_ok : checkTreeNode 11 72 11 [1,0,5,6,2,0,9,0,4,3] [10] [] t118359 = true := by
  decide +kernel
def t79853 : CertTree := (.branch false t118422 [(3,t118423),(4,t118424),(6,t118425),(8,t118426)])
theorem t79853_ok : checkTreeNode 11 72 10 [1,3,5,0,0,2,0,7,0,6] [] [] t79853 = true := by
  dsimp only [t79853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118422_ok,t118423_ok,t118424_ok,t118425_ok,t118426_ok]
  decide +kernel
def t79852 : CertTree := (.branch false t118417 [(3,t118418),(4,t118419),(6,t118420),(8,t118421)])
theorem t79852_ok : checkTreeNode 11 72 10 [1,3,5,0,0,2,0,6,0,7] [] [] t79852 = true := by
  dsimp only [t79852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118417_ok,t118418_ok,t118419_ok,t118420_ok,t118421_ok]
  decide +kernel
def t79851 : CertTree := (.branch false t118412 [(1,t118413),(2,t118414),(3,t118415),(6,t118416)])
theorem t79851_ok : checkTreeNode 11 72 10 [1,0,0,0,2,6,0,5,4,3] [] [] t79851 = true := by
  dsimp only [t79851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118412_ok,t118413_ok,t118414_ok,t118415_ok,t118416_ok]
  decide +kernel
def t79850 : CertTree := (.branch false t118407 [(1,t118408),(2,t118409),(5,t118410),(6,t118411)])
theorem t79850_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,0,5,4,3] [] [] t79850 = true := by
  dsimp only [t79850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118407_ok,t118408_ok,t118409_ok,t118410_ok,t118411_ok]
  decide +kernel
def t79849 : CertTree := (.branch false t118403 [(1,t118404),(3,t118405),(5,t118406)])
theorem t79849_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,8,5,4,3] [] [] t79849 = true := by
  dsimp only [t79849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118403_ok,t118404_ok,t118405_ok,t118406_ok]
  decide +kernel
def t79848 : CertTree := (.advance 4 6 t118402)
theorem t79848_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,0,5,4,3] [] [] t79848 = true := by
  dsimp only [t79848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118402_ok]
  decide +kernel
def t79847 : CertTree := (.conflictDup 4 7 7 9)
theorem t79847_ok : checkTreeNode 11 72 10 [1,0,0,0,2,6,5,9,4,3] [] [] t79847 = true := by
  decide +kernel
def t79846 : CertTree := (.conflictDup 3 5 5 7)
theorem t79846_ok : checkTreeNode 11 72 10 [1,0,0,9,2,6,5,0,4,3] [] [] t79846 = true := by
  decide +kernel
def t79845 : CertTree := (.branch false t118398 [(1,t118399),(3,t118400),(7,t118401)])
theorem t79845_ok : checkTreeNode 11 72 10 [1,0,9,0,2,6,5,0,4,3] [] [] t79845 = true := by
  dsimp only [t79845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118398_ok,t118399_ok,t118400_ok,t118401_ok]
  decide +kernel
def t79844 : CertTree := (.advance 0 2 t118397)
theorem t79844_ok : checkTreeNode 11 72 10 [1,9,0,0,2,6,5,0,4,3] [] [] t79844 = true := by
  dsimp only [t79844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118397_ok]
  decide +kernel
def t79843 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t79843_ok : checkTreeNode 11 72 10 [1,0,0,0,2,6,5,0,4,3] [9] [] t79843 = true := by
  decide +kernel
def t79842 : CertTree := (.branch false t118393 [(1,t118394),(2,t118395),(5,t118396)])
theorem t79842_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,5,9,4,3] [] [] t79842 = true := by
  dsimp only [t79842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118393_ok,t118394_ok,t118395_ok,t118396_ok]
  decide +kernel
def t79841 : CertTree := (.branch false t118389 [(1,t118390),(2,t118391),(7,t118392)])
theorem t79841_ok : checkTreeNode 11 72 10 [1,0,0,6,2,9,5,0,4,3] [] [] t79841 = true := by
  dsimp only [t79841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118389_ok,t118390_ok,t118391_ok,t118392_ok]
  decide +kernel
def t79840 : CertTree := (.branch false t118385 [(1,t118386),(5,t118387),(7,t118388)])
theorem t79840_ok : checkTreeNode 11 72 10 [1,0,9,6,2,0,5,0,4,3] [] [] t79840 = true := by
  dsimp only [t79840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118385_ok,t118386_ok,t118387_ok,t118388_ok]
  decide +kernel
def t79839 : CertTree := (.advance 0 2 t118384)
theorem t79839_ok : checkTreeNode 11 72 10 [1,9,0,6,2,0,5,0,4,3] [] [] t79839 = true := by
  dsimp only [t79839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118384_ok]
  decide +kernel
def t79838 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t79838_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,5,0,4,3] [9] [] t79838 = true := by
  decide +kernel
def t79837 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79837_ok : checkTreeNode 11 72 10 [1,0,6,0,2,9,5,8,4,3] [] [] t79837 = true := by
  decide +kernel
def t79836 : CertTree := (.conflictDup 2 4 7 10)
theorem t79836_ok : checkTreeNode 11 72 10 [1,0,6,9,2,0,5,8,4,3] [] [] t79836 = true := by
  decide +kernel
def t79835 : CertTree := (.conflictDup 1 3 7 10)
theorem t79835_ok : checkTreeNode 11 72 10 [1,9,6,0,2,0,5,8,4,3] [] [] t79835 = true := by
  decide +kernel
def t79834 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t79834_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,5,8,4,3] [9] [] t79834 = true := by
  decide +kernel
def t79833 : CertTree := (.conflictDup 5 7 7 9)
theorem t79833_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,5,9,4,3] [] [] t79833 = true := by
  decide +kernel
def t79832 : CertTree := (.conflictDup 2 4 4 7)
theorem t79832_ok : checkTreeNode 11 72 10 [1,0,6,9,2,8,5,0,4,3] [] [] t79832 = true := by
  decide +kernel
def t79831 : CertTree := (.conflictDup 1 3 4 7)
theorem t79831_ok : checkTreeNode 11 72 10 [1,9,6,0,2,8,5,0,4,3] [] [] t79831 = true := by
  decide +kernel
def t79830 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t79830_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,5,0,4,3] [9] [] t79830 = true := by
  decide +kernel
def t79829 : CertTree := (.conflictDup 2 5 7 10)
theorem t79829_ok : checkTreeNode 11 72 10 [1,0,6,8,2,0,5,9,4,3] [] [] t79829 = true := by
  decide +kernel
def t79828 : CertTree := (.conflictDup 2 4 5 7)
theorem t79828_ok : checkTreeNode 11 72 10 [1,0,6,8,2,9,5,0,4,3] [] [] t79828 = true := by
  decide +kernel
def t79827 : CertTree := (.conflictDup 0 2 3 5)
theorem t79827_ok : checkTreeNode 11 72 10 [1,9,6,8,2,0,5,0,4,3] [] [] t79827 = true := by
  decide +kernel
def t79826 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79826_ok : checkTreeNode 11 72 10 [1,0,6,8,2,0,5,0,4,3] [9] [] t79826 = true := by
  decide +kernel
def t79825 : CertTree := (.branch false t118380 [(3,t118381),(5,t118382),(7,t118383)])
theorem t79825_ok : checkTreeNode 11 72 10 [1,8,6,0,2,0,5,0,4,3] [] [] t79825 = true := by
  dsimp only [t79825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118380_ok,t118381_ok,t118382_ok,t118383_ok]
  decide +kernel
def t79824 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t79824_ok : checkTreeNode 11 72 10 [1,0,5,0,2,9,8,6,4,3] [] [] t79824 = true := by
  decide +kernel
def t79823 : CertTree := (.conflictDup 2 4 6 8)
theorem t79823_ok : checkTreeNode 11 72 10 [1,0,5,9,2,0,8,6,4,3] [] [] t79823 = true := by
  decide +kernel
def t79822 : CertTree := (.conflictDup 0 2 7 9)
theorem t79822_ok : checkTreeNode 11 72 10 [1,9,5,0,2,0,8,6,4,3] [] [] t79822 = true := by
  decide +kernel
def t79821 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t79821_ok : checkTreeNode 11 72 10 [1,0,5,0,2,0,8,6,4,3] [9] [] t79821 = true := by
  decide +kernel
def t79820 : CertTree := (.conflictDup 5 7 7 10)
theorem t79820_ok : checkTreeNode 11 72 10 [1,0,5,0,2,9,6,8,4,3] [] [] t79820 = true := by
  decide +kernel
def t79819 : CertTree := (.conflictDup 2 4 6 8)
theorem t79819_ok : checkTreeNode 11 72 10 [1,0,5,9,2,0,6,8,4,3] [] [] t79819 = true := by
  decide +kernel
def t79818 : CertTree := (.conflictDup 0 3 7 10)
theorem t79818_ok : checkTreeNode 11 72 10 [1,9,5,0,2,0,6,8,4,3] [] [] t79818 = true := by
  decide +kernel
def t79817 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t79817_ok : checkTreeNode 11 72 10 [1,0,5,0,2,0,6,8,4,3] [9] [] t79817 = true := by
  decide +kernel
def t79816 : CertTree := (.conflictDup 4 7 7 10)
theorem t79816_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,6,9,4,3] [] [] t79816 = true := by
  decide +kernel
def t79815 : CertTree := (.conflictDup 2 4 5 7)
theorem t79815_ok : checkTreeNode 11 72 10 [1,0,5,9,2,8,6,0,4,3] [] [] t79815 = true := by
  decide +kernel
def t79814 : CertTree := (.conflictDup 1 3 5 7)
theorem t79814_ok : checkTreeNode 11 72 10 [1,9,5,0,2,8,6,0,4,3] [] [] t79814 = true := by
  decide +kernel
def t79813 : CertTree := (.dual 4 [(1,p 0xa90838b14830e1882)] [])
theorem t79813_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,6,0,4,3] [9] [] t79813 = true := by
  decide +kernel
def t79812 : CertTree := (.conflictDup 2 4 7 9)
theorem t79812_ok : checkTreeNode 11 72 10 [1,0,5,8,2,0,6,9,4,3] [] [] t79812 = true := by
  decide +kernel
def t79811 : CertTree := (.conflictDup 2 5 5 7)
theorem t79811_ok : checkTreeNode 11 72 10 [1,0,5,8,2,9,6,0,4,3] [] [] t79811 = true := by
  decide +kernel
def t79810 : CertTree := (.conflictDup 0 2 3 5)
theorem t79810_ok : checkTreeNode 11 72 10 [1,9,5,8,2,0,6,0,4,3] [] [] t79810 = true := by
  decide +kernel
def t79809 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79809_ok : checkTreeNode 11 72 10 [1,0,5,8,2,0,6,0,4,3] [9] [] t79809 = true := by
  decide +kernel
def t79808 : CertTree := (.branch false t118376 [(3,t118377),(5,t118378),(7,t118379)])
theorem t79808_ok : checkTreeNode 11 72 10 [1,8,5,0,2,0,6,0,4,3] [] [] t79808 = true := by
  dsimp only [t79808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118376_ok,t118377_ok,t118378_ok,t118379_ok]
  decide +kernel
def t79807 : CertTree := (.branch false t118372 [(1,t118373),(3,t118374),(6,t118375)])
theorem t79807_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,9,4,3] [] [] t79807 = true := by
  dsimp only [t79807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118372_ok,t118373_ok,t118374_ok,t118375_ok]
  decide +kernel
def t79806 : CertTree := (.branch false t118368 [(1,t118369),(3,t118370),(7,t118371)])
theorem t79806_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,9,0,4,3] [] [] t79806 = true := by
  dsimp only [t79806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118368_ok,t118369_ok,t118370_ok,t118371_ok]
  decide +kernel
def t79805 : CertTree := (.branch false t118364 [(1,t118365),(6,t118366),(7,t118367)])
theorem t79805_ok : checkTreeNode 11 72 10 [1,0,5,9,2,6,0,0,4,3] [] [] t79805 = true := by
  dsimp only [t79805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118364_ok,t118365_ok,t118366_ok,t118367_ok]
  decide +kernel
def t79804 : CertTree := (.advance 0 2 t118363)
theorem t79804_ok : checkTreeNode 11 72 10 [1,9,5,0,2,6,0,0,4,3] [] [] t79804 = true := by
  dsimp only [t79804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118363_ok]
  decide +kernel
def t79803 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t79803_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,0,4,3] [9] [] t79803 = true := by
  decide +kernel
def t79802 : CertTree := (.conflictDup 2 5 7 9)
theorem t79802_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,0,9,4,3] [] [] t79802 = true := by
  decide +kernel
def t79801 : CertTree := (.branch false t118359 [(1,t118360),(5,t118361),(7,t118362)])
theorem t79801_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,9,0,4,3] [] [] t79801 = true := by
  dsimp only [t79801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118359_ok,t118360_ok,t118361_ok,t118362_ok]
  decide +kernel
def t79800 : CertTree := (.conflictDup 2 4 4 6)
theorem t79800_ok : checkTreeNode 11 72 10 [1,0,5,6,2,9,0,0,4,3] [] [] t79800 = true := by
  decide +kernel
def t79799 : CertTree := (.dual 9999 [(714,p 0x5553c73143188),(2857,p 0x2679a318a),(715,p 0x1e318c)] [])
theorem t79799_ok : checkTreeNode 11 72 10 [1,9,5,6,2,0,0,0,4,3] [] [] t79799 = true := by
  decide +kernel
def t79798 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t79798_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,0,0,4,3] [9] [] t79798 = true := by
  decide +kernel
def t46303 : CertTree := (.advance 0 3 t79853)
theorem t46303_ok : checkTreeNode 11 72 9 [1,3,5,0,0,2,0,7,0,6] [] [] t46303 = true := by
  dsimp only [t46303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79853_ok]
  decide +kernel
def t46302 : CertTree := (.advance 0 3 t79852)
theorem t46302_ok : checkTreeNode 11 72 9 [1,3,5,0,0,2,0,6,0,7] [] [] t46302 = true := by
  dsimp only [t46302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79852_ok]
  decide +kernel
def t46301 : CertTree := (.advance 7 9 t79851)
theorem t46301_ok : checkTreeNode 11 72 9 [1,0,0,0,2,6,0,5,4,3] [] [] t46301 = true := by
  dsimp only [t46301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79851_ok]
  decide +kernel
def t46300 : CertTree := (.advance 7 9 t79850)
theorem t46300_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,0,5,4,3] [] [] t46300 = true := by
  dsimp only [t46300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79850_ok]
  decide +kernel
def t46299 : CertTree := (.advance 7 9 t79849)
theorem t46299_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,8,5,4,3] [] [] t46299 = true := by
  dsimp only [t46299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79849_ok]
  decide +kernel
def t46298 : CertTree := (.advance 7 9 t79848)
theorem t46298_ok : checkTreeNode 11 72 9 [1,0,6,0,2,8,0,5,4,3] [] [] t46298 = true := by
  dsimp only [t46298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79848_ok]
  decide +kernel
def t46297 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t46297_ok : checkTreeNode 11 72 9 [1,0,6,8,2,0,0,5,4,3] [] [] t46297 = true := by
  decide +kernel
def t46296 : CertTree := (.conflictDup 0 2 7 9)
theorem t46296_ok : checkTreeNode 11 72 9 [1,8,6,0,2,0,0,5,4,3] [] [] t46296 = true := by
  decide +kernel
def t46295 : CertTree := (.dual 16 [(1,p 0x2a992628d1883162882),(2,p 0x99a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t46295_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,0,5,4,3] [8] [] t46295 = true := by
  decide +kernel
def t46294 : CertTree := (.conflictDup 5 7 7 10)
theorem t46294_ok : checkTreeNode 11 72 9 [1,0,0,0,2,8,5,6,4,3] [] [] t46294 = true := by
  decide +kernel
def t46293 : CertTree := (.conflictDup 3 5 7 9)
theorem t46293_ok : checkTreeNode 11 72 9 [1,0,0,8,2,0,5,6,4,3] [] [] t46293 = true := by
  decide +kernel
def t46292 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t46292_ok : checkTreeNode 11 72 9 [1,0,8,0,2,0,5,6,4,3] [] [] t46292 = true := by
  decide +kernel
def t46291 : CertTree := (.dual 10000 [(2857,p 0x78c628b1c318818c2),(1429,p 0x18c61618c6),(1428,p 0x2108)] [])
theorem t46291_ok : checkTreeNode 11 72 9 [1,8,0,0,2,0,5,6,4,3] [] [] t46291 = true := by
  decide +kernel
def t46290 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t46290_ok : checkTreeNode 11 72 9 [1,0,0,0,2,0,5,6,4,3] [8] [] t46290 = true := by
  decide +kernel
def t46289 : CertTree := (.branch false t79843 [(1,t79844),(2,t79845),(3,t79846),(7,t79847)])
theorem t46289_ok : checkTreeNode 11 72 9 [1,0,0,0,2,6,5,0,4,3] [] [] t46289 = true := by
  dsimp only [t46289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79843_ok,t79844_ok,t79845_ok,t79846_ok,t79847_ok]
  decide +kernel
def t46288 : CertTree := (.branch false t79838 [(1,t79839),(2,t79840),(5,t79841),(7,t79842)])
theorem t46288_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,5,0,4,3] [] [] t46288 = true := by
  dsimp only [t46288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79838_ok,t79839_ok,t79840_ok,t79841_ok,t79842_ok]
  decide +kernel
def t46287 : CertTree := (.branch false t79834 [(1,t79835),(3,t79836),(5,t79837)])
theorem t46287_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,5,8,4,3] [] [] t46287 = true := by
  dsimp only [t46287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79834_ok,t79835_ok,t79836_ok,t79837_ok]
  decide +kernel
def t46286 : CertTree := (.branch false t79830 [(1,t79831),(3,t79832),(7,t79833)])
theorem t46286_ok : checkTreeNode 11 72 9 [1,0,6,0,2,8,5,0,4,3] [] [] t46286 = true := by
  dsimp only [t46286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79830_ok,t79831_ok,t79832_ok,t79833_ok]
  decide +kernel
def t46285 : CertTree := (.branch false t79826 [(1,t79827),(5,t79828),(7,t79829)])
theorem t46285_ok : checkTreeNode 11 72 9 [1,0,6,8,2,0,5,0,4,3] [] [] t46285 = true := by
  dsimp only [t46285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79826_ok,t79827_ok,t79828_ok,t79829_ok]
  decide +kernel
def t46284 : CertTree := (.advance 0 2 t79825)
theorem t46284_ok : checkTreeNode 11 72 9 [1,8,6,0,2,0,5,0,4,3] [] [] t46284 = true := by
  dsimp only [t46284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79825_ok]
  decide +kernel
def t46283 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t46283_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,5,0,4,3] [8] [] t46283 = true := by
  decide +kernel
def t46282 : CertTree := (.branch false t79821 [(1,t79822),(3,t79823),(5,t79824)])
theorem t46282_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,8,6,4,3] [] [] t46282 = true := by
  dsimp only [t46282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79821_ok,t79822_ok,t79823_ok,t79824_ok]
  decide +kernel
def t46281 : CertTree := (.conflictDup 4 6 7 9)
theorem t46281_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,0,6,4,3] [] [] t46281 = true := by
  decide +kernel
def t46280 : CertTree := (.conflictDup 2 4 7 10)
theorem t46280_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,0,6,4,3] [] [] t46280 = true := by
  decide +kernel
def t46279 : CertTree := (.conflictDup 1 3 7 10)
theorem t46279_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,0,6,4,3] [] [] t46279 = true := by
  decide +kernel
def t46278 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t46278_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,0,6,4,3] [8] [] t46278 = true := by
  decide +kernel
def t46277 : CertTree := (.branch false t79817 [(1,t79818),(3,t79819),(5,t79820)])
theorem t46277_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,6,8,4,3] [] [] t46277 = true := by
  dsimp only [t46277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79817_ok,t79818_ok,t79819_ok,t79820_ok]
  decide +kernel
def t46276 : CertTree := (.branch false t79813 [(1,t79814),(3,t79815),(7,t79816)])
theorem t46276_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,6,0,4,3] [] [] t46276 = true := by
  dsimp only [t46276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79813_ok,t79814_ok,t79815_ok,t79816_ok]
  decide +kernel
def t46275 : CertTree := (.branch false t79809 [(1,t79810),(5,t79811),(7,t79812)])
theorem t46275_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,6,0,4,3] [] [] t46275 = true := by
  dsimp only [t46275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79809_ok,t79810_ok,t79811_ok,t79812_ok]
  decide +kernel
def t46274 : CertTree := (.advance 0 2 t79808)
theorem t46274_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,6,0,4,3] [] [] t46274 = true := by
  dsimp only [t46274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79808_ok]
  decide +kernel
def t46273 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t46273_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,6,0,4,3] [8] [] t46273 = true := by
  decide +kernel
def t46272 : CertTree := (.branch false t79803 [(1,t79804),(3,t79805),(6,t79806),(7,t79807)])
theorem t46272_ok : checkTreeNode 11 72 9 [1,0,5,0,2,6,0,0,4,3] [] [] t46272 = true := by
  dsimp only [t46272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79803_ok,t79804_ok,t79805_ok,t79806_ok,t79807_ok]
  decide +kernel
def t46271 : CertTree := (.branch false t79798 [(1,t79799),(5,t79800),(6,t79801),(7,t79802)])
theorem t46271_ok : checkTreeNode 11 72 9 [1,0,5,6,2,0,0,0,4,3] [] [] t46271 = true := by
  dsimp only [t46271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79798_ok,t79799_ok,t79800_ok,t79801_ok,t79802_ok]
  decide +kernel
def t23016 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t23016_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,0,7,6] [] [] t23016 = true := by
  decide +kernel
def t23015 : CertTree := (.advance 1 3 t46303)
theorem t23015_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,7,0,6] [] [] t23015 = true := by
  dsimp only [t23015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46303_ok]
  decide +kernel
def t23014 : CertTree := (.conflictDup 0 3 5 7)
theorem t23014_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,7,0,0,6] [] [] t23014 = true := by
  decide +kernel
def t23013 : CertTree := (.conflictDup 0 3 4 6)
theorem t23013_ok : checkTreeNode 11 72 8 [1,3,5,0,7,2,0,0,0,6] [] [] t23013 = true := by
  decide +kernel
def t23012 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23012_ok : checkTreeNode 11 72 8 [1,3,5,7,0,2,0,0,0,6] [] [] t23012 = true := by
  decide +kernel
def t23011 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t23011_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,0,0,6] [7] [] t23011 = true := by
  decide +kernel
def t23010 : CertTree := (.advance 1 3 t46302)
theorem t23010_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,6,0,7] [] [] t23010 = true := by
  dsimp only [t23010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46302_ok]
  decide +kernel
def t23009 : CertTree := (.dual 10000 [(1111,p 0x15294914a4111ce61a58841842082102),(2222,p 0xa94a4911ce61a2108),(2223,p 0x294a162108)] [])
theorem t23009_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,6,7,0] [] [] t23009 = true := by
  decide +kernel
def t23008 : CertTree := (.conflictDup 0 3 5 7)
theorem t23008_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,7,6,0,0] [] [] t23008 = true := by
  decide +kernel
def t23007 : CertTree := (.conflictDup 0 3 4 6)
theorem t23007_ok : checkTreeNode 11 72 8 [1,3,5,0,7,2,0,6,0,0] [] [] t23007 = true := by
  decide +kernel
def t23006 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23006_ok : checkTreeNode 11 72 8 [1,3,5,7,0,2,0,6,0,0] [] [] t23006 = true := by
  decide +kernel
def t23005 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t23005_ok : checkTreeNode 11 72 8 [1,3,5,0,0,2,0,6,0,0] [7] [] t23005 = true := by
  decide +kernel
def t23004 : CertTree := (.advance 4 6 t46301)
theorem t23004_ok : checkTreeNode 11 72 8 [1,0,0,0,2,6,0,5,4,3] [] [] t23004 = true := by
  dsimp only [t23004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46301_ok]
  decide +kernel
def t23003 : CertTree := (.advance 3 5 t46300)
theorem t23003_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,0,5,4,3] [] [] t23003 = true := by
  dsimp only [t23003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46300_ok]
  decide +kernel
def t23002 : CertTree := (.branch false t46295 [(1,t46296),(3,t46297),(5,t46298),(6,t46299)])
theorem t23002_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,5,4,3] [] [] t23002 = true := by
  dsimp only [t23002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46295_ok,t46296_ok,t46297_ok,t46298_ok,t46299_ok]
  decide +kernel
def t23001 : CertTree := (.branch false t46290 [(1,t46291),(2,t46292),(3,t46293),(5,t46294)])
theorem t23001_ok : checkTreeNode 11 72 8 [1,0,0,0,2,0,5,6,4,3] [] [] t23001 = true := by
  dsimp only [t23001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46290_ok,t46291_ok,t46292_ok,t46293_ok,t46294_ok]
  decide +kernel
def t23000 : CertTree := (.advance 4 6 t46289)
theorem t23000_ok : checkTreeNode 11 72 8 [1,0,0,0,2,6,5,0,4,3] [] [] t23000 = true := by
  dsimp only [t23000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46289_ok]
  decide +kernel
def t22999 : CertTree := (.advance 3 5 t46288)
theorem t22999_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,5,0,4,3] [] [] t22999 = true := by
  dsimp only [t22999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46288_ok]
  decide +kernel
def t22998 : CertTree := (.branch false t46283 [(1,t46284),(3,t46285),(5,t46286),(7,t46287)])
theorem t22998_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,0,4,3] [] [] t22998 = true := by
  dsimp only [t22998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46283_ok,t46284_ok,t46285_ok,t46286_ok,t46287_ok]
  decide +kernel
def t22997 : CertTree := (.branch false t46278 [(1,t46279),(3,t46280),(5,t46281),(6,t46282)])
theorem t22997_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,6,4,3] [] [] t22997 = true := by
  dsimp only [t22997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46278_ok,t46279_ok,t46280_ok,t46281_ok,t46282_ok]
  decide +kernel
def t22996 : CertTree := (.branch false t46273 [(1,t46274),(3,t46275),(5,t46276),(7,t46277)])
theorem t22996_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,0,4,3] [] [] t22996 = true := by
  dsimp only [t22996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46273_ok,t46274_ok,t46275_ok,t46276_ok,t46277_ok]
  decide +kernel
def t22995 : CertTree := (.advance 4 6 t46272)
theorem t22995_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,0,4,3] [] [] t22995 = true := by
  dsimp only [t22995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46272_ok]
  decide +kernel
def t22994 : CertTree := (.advance 3 5 t46271)
theorem t22994_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,0,0,4,3] [] [] t22994 = true := by
  dsimp only [t22994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46271_ok]
  decide +kernel
def t8897 : CertTree := (.branch false t23011 [(3,t23012),(4,t23013),(6,t23014),(7,t23015),(8,t23016)])
theorem t8897_ok : checkTreeNode 11 72 7 [1,3,5,0,0,2,0,0,0,6] [] [] t8897 = true := by
  dsimp only [t8897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23011_ok,t23012_ok,t23013_ok,t23014_ok,t23015_ok,t23016_ok]
  decide +kernel
def t8896 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a58841842082102),(2,p 0x2a52924cf1ce61a2108),(1,p 0x2a52924cf1ce6162108)] [])
theorem t8896_ok : checkTreeNode 11 72 7 [1,3,5,0,0,2,0,0,6,0] [] [] t8896 = true := by
  decide +kernel
def t8895 : CertTree := (.branch false t23005 [(3,t23006),(4,t23007),(6,t23008),(8,t23009),(9,t23010)])
theorem t8895_ok : checkTreeNode 11 72 7 [1,3,5,0,0,2,0,6,0,0] [] [] t8895 = true := by
  dsimp only [t8895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23005_ok,t23006_ok,t23007_ok,t23008_ok,t23009_ok,t23010_ok]
  decide +kernel
def t8894 : CertTree := (.conflictDup 1 3 5 7)
theorem t8894_ok : checkTreeNode 11 72 7 [1,3,5,0,0,2,6,0,0,0] [] [] t8894 = true := by
  decide +kernel
def t8893 : CertTree := (.conflictDup 1 3 4 6)
theorem t8893_ok : checkTreeNode 11 72 7 [1,3,5,0,6,2,0,0,0,0] [] [] t8893 = true := by
  decide +kernel
def t8892 : CertTree := (.dual 16 [(1,p 0x155554c939878c520628c3144),(1,p 0x15555448398394a),(1,p 0x155553c7398314a),(1,p 0x155513c7398314a),(5,p 0x5294)] [])
theorem t8892_ok : checkTreeNode 11 72 7 [1,3,5,6,0,2,0,0,0,0] [] [] t8892 = true := by
  decide +kernel
def t8891 : CertTree := (.dual 30 [(1,p 0x55555528e62278c41852082902),(2,p 0x55555520e61e68a41842082102),(2,p 0x55554f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t8891_ok : checkTreeNode 11 72 7 [1,3,5,0,0,2,0,0,0,0] [6] [] t8891 = true := by
  decide +kernel
def t8890 : CertTree := (.dual 10001 [(556,p 0x1120c51658e1882),(1111,p 0xf18c51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t8890_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,5,4,3] [] [] t8890 = true := by
  decide +kernel
def t8889 : CertTree := (.advance 8 10 t23004)
theorem t8889_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,5,4,3] [] [] t8889 = true := by
  dsimp only [t8889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23004_ok]
  decide +kernel
def t8888 : CertTree := (.advance 8 10 t23003)
theorem t8888_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,5,4,3] [] [] t8888 = true := by
  dsimp only [t8888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23003_ok]
  decide +kernel
def t8887 : CertTree := (.advance 8 10 t23002)
theorem t8887_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,5,4,3] [] [] t8887 = true := by
  dsimp only [t8887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23002_ok]
  decide +kernel
def t8886 : CertTree := (.conflictDup 0 2 8 10)
theorem t8886_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,5,4,3] [] [] t8886 = true := by
  decide +kernel
def t8885 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8885_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,5,4,3] [6] [] t8885 = true := by
  decide +kernel
def t8884 : CertTree := (.advance 8 10 t23001)
theorem t8884_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,6,4,3] [] [] t8884 = true := by
  dsimp only [t8884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23001_ok]
  decide +kernel
def t8883 : CertTree := (.advance 8 10 t23000)
theorem t8883_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,5,0,4,3] [] [] t8883 = true := by
  dsimp only [t8883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23000_ok]
  decide +kernel
def t8882 : CertTree := (.advance 8 10 t22999)
theorem t8882_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,5,0,4,3] [] [] t8882 = true := by
  dsimp only [t8882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22999_ok]
  decide +kernel
def t8881 : CertTree := (.advance 8 10 t22998)
theorem t8881_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,5,0,4,3] [] [] t8881 = true := by
  dsimp only [t8881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22998_ok]
  decide +kernel
def t8880 : CertTree := (.conflictDup 0 2 8 10)
theorem t8880_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,5,0,4,3] [] [] t8880 = true := by
  decide +kernel
def t8879 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t8879_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,0,4,3] [6] [] t8879 = true := by
  decide +kernel
def t8878 : CertTree := (.advance 8 10 t22997)
theorem t8878_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,6,4,3] [] [] t8878 = true := by
  dsimp only [t8878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22997_ok]
  decide +kernel
def t8877 : CertTree := (.advance 8 10 t22996)
theorem t8877_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,0,4,3] [] [] t8877 = true := by
  dsimp only [t8877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22996_ok]
  decide +kernel
def t8876 : CertTree := (.advance 8 10 t22995)
theorem t8876_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,0,4,3] [] [] t8876 = true := by
  dsimp only [t8876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22995_ok]
  decide +kernel
def t8875 : CertTree := (.advance 8 10 t22994)
theorem t8875_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,0,4,3] [] [] t8875 = true := by
  dsimp only [t8875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22994_ok]
  decide +kernel
def t8874 : CertTree := (.conflictDup 0 2 8 10)
theorem t8874_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,0,4,3] [] [] t8874 = true := by
  decide +kernel
def t8873 : CertTree := (.dual 10000 [(238,p 0xaaaa90628f1883162882),(714,p 0xaaa88e628d1483122082),(238,p 0xa9e78e628b14830e1882),(477,p 0x2a79e318a14840e1882),(238,p 0x2679e318a14840e1882)] [])
theorem t8873_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,0,4,3] [6] [] t8873 = true := by
  decide +kernel
def t2685 : CertTree := (.branch false t8891 [(3,t8892),(4,t8893),(6,t8894),(7,t8895),(8,t8896),(9,t8897)])
theorem t2685_ok : checkTreeNode 11 72 6 [1,3,5,0,0,2,0,0,0,0] [] [] t2685 = true := by
  dsimp only [t2685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8891_ok,t8892_ok,t8893_ok,t8894_ok,t8895_ok,t8896_ok,t8897_ok]
  decide +kernel
def t2684 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f34518828c2),(2,p 0xaaaaaa41cc3cd2c418820c2),(2,p 0xaaaa9e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t2684_ok : checkTreeNode 11 72 6 [1,3,0,0,0,2,0,0,0,0] [5] [] t2684 = true := by
  decide +kernel
def t2683 : CertTree := (.branch false t8885 [(1,t8886),(2,t8887),(3,t8888),(5,t8889),(6,t8890)])
theorem t2683_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,5,4,3] [] [] t2683 = true := by
  dsimp only [t2683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8885_ok,t8886_ok,t8887_ok,t8888_ok,t8889_ok,t8890_ok]
  decide +kernel
def t2682 : CertTree := (.branch false t8879 [(1,t8880),(2,t8881),(3,t8882),(5,t8883),(7,t8884)])
theorem t2682_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,0,4,3] [] [] t2682 = true := by
  dsimp only [t2682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8879_ok,t8880_ok,t8881_ok,t8882_ok,t8883_ok,t8884_ok]
  decide +kernel
def t2681 : CertTree := (.conflictDup 4 6 8 10)
theorem t2681_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,0,4,3] [] [] t2681 = true := by
  decide +kernel
def t2680 : CertTree := (.conflictDup 3 5 8 10)
theorem t2680_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,0,4,3] [] [] t2680 = true := by
  decide +kernel
def t2679 : CertTree := (.branch false t8873 [(1,t8874),(3,t8875),(5,t8876),(6,t8877),(7,t8878)])
theorem t2679_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,0,4,3] [] [] t2679 = true := by
  dsimp only [t2679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8873_ok,t8874_ok,t8875_ok,t8876_ok,t8877_ok,t8878_ok]
  decide +kernel
end Pure11L72
