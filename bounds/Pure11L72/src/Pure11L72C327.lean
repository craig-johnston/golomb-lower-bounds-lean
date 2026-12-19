import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219317 : CertTree := (.conflictDup 3 7 7 10)
theorem t219317_ok : checkTreeNode 11 72 14 [2,5,0,8,1,11,3,13,4,6] [] [] t219317 = true := by
  decide +kernel
def t219316 : CertTree := (.conflictDup 0 3 3 6)
theorem t219316_ok : checkTreeNode 11 72 14 [2,5,13,8,1,11,3,0,4,6] [] [] t219316 = true := by
  decide +kernel
def t219315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219315_ok : checkTreeNode 11 72 14 [2,5,0,8,1,11,3,0,4,6] [13] [] t219315 = true := by
  decide +kernel
def t205970 : CertTree := (.conflictDup 5 7 7 9)
theorem t205970_ok : checkTreeNode 11 72 13 [2,8,0,6,1,12,3,11,4,5] [] [] t205970 = true := by
  decide +kernel
def t205969 : CertTree := (.conflictDup 1 3 7 10)
theorem t205969_ok : checkTreeNode 11 72 13 [2,8,12,6,1,0,3,11,4,5] [] [] t205969 = true := by
  decide +kernel
def t205968 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205968_ok : checkTreeNode 11 72 13 [2,8,0,6,1,0,3,11,4,5] [12] [] t205968 = true := by
  decide +kernel
def t205967 : CertTree := (.conflictDup 3 6 7 10)
theorem t205967_ok : checkTreeNode 11 72 13 [2,5,0,8,1,12,3,11,4,6] [] [] t205967 = true := by
  decide +kernel
def t205966 : CertTree := (.conflictDup 2 5 7 10)
theorem t205966_ok : checkTreeNode 11 72 13 [2,5,12,8,1,0,3,11,4,6] [] [] t205966 = true := by
  decide +kernel
def t205965 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205965_ok : checkTreeNode 11 72 13 [2,5,0,8,1,0,3,11,4,6] [12] [] t205965 = true := by
  decide +kernel
def t205964 : CertTree := (.branch false t219315 [(2,t219316),(7,t219317)])
theorem t205964_ok : checkTreeNode 11 72 13 [2,5,0,8,1,11,3,0,4,6] [] [] t205964 = true := by
  dsimp only [t205964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219315_ok,t219316_ok,t219317_ok]
  decide +kernel
def t181149 : CertTree := (.branch false t205968 [(2,t205969),(5,t205970)])
theorem t181149_ok : checkTreeNode 11 72 12 [2,8,0,6,1,0,3,11,4,5] [] [] t181149 = true := by
  dsimp only [t181149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205968_ok,t205969_ok,t205970_ok]
  decide +kernel
def t181148 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t181148_ok : checkTreeNode 11 72 12 [2,8,0,6,1,11,3,0,4,5] [] [] t181148 = true := by
  decide +kernel
def t181147 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t181147_ok : checkTreeNode 11 72 12 [2,8,11,6,1,0,3,0,4,5] [] [] t181147 = true := by
  decide +kernel
def t181146 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181146_ok : checkTreeNode 11 72 12 [2,8,0,6,1,0,3,0,4,5] [11] [] t181146 = true := by
  decide +kernel
def t181145 : CertTree := (.branch false t205965 [(2,t205966),(5,t205967)])
theorem t181145_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,3,11,4,6] [] [] t181145 = true := by
  dsimp only [t181145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205965_ok,t205966_ok,t205967_ok]
  decide +kernel
def t181144 : CertTree := (.advance 4 6 t205964)
theorem t181144_ok : checkTreeNode 11 72 12 [2,5,0,8,1,11,3,0,4,6] [] [] t181144 = true := by
  dsimp only [t181144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205964_ok]
  decide +kernel
def t181143 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t181143_ok : checkTreeNode 11 72 12 [2,5,11,8,1,0,3,0,4,6] [] [] t181143 = true := by
  decide +kernel
def t181142 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181142_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,3,0,4,6] [11] [] t181142 = true := by
  decide +kernel
def t147565 : CertTree := (.conflictDup 3 6 7 10)
theorem t147565_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,3,8,4,5] [] [] t147565 = true := by
  decide +kernel
def t147564 : CertTree := (.conflictDup 2 5 7 10)
theorem t147564_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,3,8,4,5] [] [] t147564 = true := by
  decide +kernel
def t147563 : CertTree := (.conflictDup 0 2 7 9)
theorem t147563_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,3,8,4,5] [] [] t147563 = true := by
  decide +kernel
def t147562 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147562_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,3,8,4,5] [10] [] t147562 = true := by
  decide +kernel
def t147561 : CertTree := (.branch false t181146 [(2,t181147),(5,t181148),(7,t181149)])
theorem t147561_ok : checkTreeNode 11 72 11 [2,8,0,6,1,0,3,0,4,5] [] [] t147561 = true := by
  dsimp only [t147561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181146_ok,t181147_ok,t181148_ok,t181149_ok]
  decide +kernel
def t147560 : CertTree := (.conflictDup 1 3 6 8)
theorem t147560_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,3,10,4,5] [] [] t147560 = true := by
  decide +kernel
def t147559 : CertTree := (.conflictDup 1 3 5 7)
theorem t147559_ok : checkTreeNode 11 72 11 [2,6,7,0,1,10,3,0,4,5] [] [] t147559 = true := by
  decide +kernel
def t147558 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t147558_ok : checkTreeNode 11 72 11 [2,6,7,10,1,0,3,0,4,5] [] [] t147558 = true := by
  decide +kernel
def t147557 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t147557_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,3,0,4,5] [10] [] t147557 = true := by
  decide +kernel
def t147556 : CertTree := (.branch false t181142 [(2,t181143),(5,t181144),(7,t181145)])
theorem t147556_ok : checkTreeNode 11 72 11 [2,5,0,8,1,0,3,0,4,6] [] [] t147556 = true := by
  dsimp only [t147556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181142_ok,t181143_ok,t181144_ok,t181145_ok]
  decide +kernel
def t108309 : CertTree := (.branch false t147562 [(1,t147563),(2,t147564),(5,t147565)])
theorem t108309_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,3,8,4,5] [] [] t108309 = true := by
  dsimp only [t108309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147562_ok,t147563_ok,t147564_ok,t147565_ok]
  decide +kernel
def t108308 : CertTree := (.advance 0 2 t147561)
theorem t108308_ok : checkTreeNode 11 72 10 [2,8,0,6,1,0,3,0,4,5] [] [] t108308 = true := by
  dsimp only [t108308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147561_ok]
  decide +kernel
def t108307 : CertTree := (.branch false t147557 [(3,t147558),(5,t147559),(7,t147560)])
theorem t108307_ok : checkTreeNode 11 72 10 [2,6,7,0,1,0,3,0,4,5] [] [] t108307 = true := by
  dsimp only [t108307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147557_ok,t147558_ok,t147559_ok,t147560_ok]
  decide +kernel
def t108306 : CertTree := (.conflictDup 4 6 8 10)
theorem t108306_ok : checkTreeNode 11 72 10 [2,5,0,0,1,9,3,8,4,6] [] [] t108306 = true := by
  decide +kernel
def t108305 : CertTree := (.conflictDup 3 5 8 10)
theorem t108305_ok : checkTreeNode 11 72 10 [2,5,0,9,1,0,3,8,4,6] [] [] t108305 = true := by
  decide +kernel
def t108304 : CertTree := (.dual 10000 [(3333,p 0x3c63142908),(1667,p 0x2908)] [])
theorem t108304_ok : checkTreeNode 11 72 10 [2,5,9,0,1,0,3,8,4,6] [] [] t108304 = true := by
  decide +kernel
def t108303 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108303_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,3,8,4,6] [9] [] t108303 = true := by
  decide +kernel
def t108302 : CertTree := (.advance 8 10 t147556)
theorem t108302_ok : checkTreeNode 11 72 10 [2,5,0,8,1,0,3,0,4,6] [] [] t108302 = true := by
  dsimp only [t108302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147556_ok]
  decide +kernel
def t108301 : CertTree := (.conflictDup 1 3 7 9)
theorem t108301_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,3,9,4,6] [] [] t108301 = true := by
  decide +kernel
def t108300 : CertTree := (.conflictDup 4 6 8 10)
theorem t108300_ok : checkTreeNode 11 72 10 [2,5,8,0,1,9,3,0,4,6] [] [] t108300 = true := by
  decide +kernel
def t108299 : CertTree := (.conflictDup 3 5 8 10)
theorem t108299_ok : checkTreeNode 11 72 10 [2,5,8,9,1,0,3,0,4,6] [] [] t108299 = true := by
  decide +kernel
def t108298 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108298_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,3,0,4,6] [9] [] t108298 = true := by
  decide +kernel
def t108297 : CertTree := (.conflictDup 6 8 8 10)
theorem t108297_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,3,9,4,8] [] [] t108297 = true := by
  decide +kernel
def t108296 : CertTree := (.conflictDup 5 7 8 10)
theorem t108296_ok : checkTreeNode 11 72 10 [2,5,6,0,1,9,3,0,4,8] [] [] t108296 = true := by
  decide +kernel
def t108295 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t108295_ok : checkTreeNode 11 72 10 [2,5,6,9,1,0,3,0,4,8] [] [] t108295 = true := by
  decide +kernel
def t108294 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108294_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,3,0,4,8] [9] [] t108294 = true := by
  decide +kernel
def t68822 : CertTree := (.advance 8 10 t108309)
theorem t68822_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,3,8,4,5] [] [] t68822 = true := by
  dsimp only [t68822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108309_ok]
  decide +kernel
def t68821 : CertTree := (.conflictDup 4 6 8 10)
theorem t68821_ok : checkTreeNode 11 72 9 [2,0,0,6,1,8,3,0,4,5] [] [] t68821 = true := by
  decide +kernel
def t68820 : CertTree := (.dual 10000 [(357,p 0x2a520e4c931441881cc3162882),(893,p 0x1529071e398a1cc4162882),(714,p 0x4210)] [])
theorem t68820_ok : checkTreeNode 11 72 9 [2,0,8,6,1,0,3,0,4,5] [] [] t68820 = true := by
  decide +kernel
def t68819 : CertTree := (.advance 8 10 t108308)
theorem t68819_ok : checkTreeNode 11 72 9 [2,8,0,6,1,0,3,0,4,5] [] [] t68819 = true := by
  dsimp only [t68819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108308_ok]
  decide +kernel
def t68818 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68818_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,3,0,4,5] [8] [] t68818 = true := by
  decide +kernel
def t68817 : CertTree := (.advance 8 10 t108307)
theorem t68817_ok : checkTreeNode 11 72 9 [2,6,7,0,1,0,3,0,4,5] [] [] t68817 = true := by
  dsimp only [t68817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108307_ok]
  decide +kernel
def t68816 : CertTree := (.conflictDup 1 3 7 9)
theorem t68816_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,3,8,4,6] [] [] t68816 = true := by
  decide +kernel
def t68815 : CertTree := (.conflictDup 1 3 4 7)
theorem t68815_ok : checkTreeNode 11 72 9 [2,7,5,0,1,8,3,0,4,6] [] [] t68815 = true := by
  decide +kernel
def t68814 : CertTree := (.conflictDup 0 2 3 5)
theorem t68814_ok : checkTreeNode 11 72 9 [2,7,5,8,1,0,3,0,4,6] [] [] t68814 = true := by
  decide +kernel
def t68813 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t68813_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,3,0,4,6] [8] [] t68813 = true := by
  decide +kernel
def t68812 : CertTree := (.branch false t108303 [(2,t108304),(3,t108305),(5,t108306)])
theorem t68812_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,8,4,6] [] [] t68812 = true := by
  dsimp only [t68812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108303_ok,t108304_ok,t108305_ok,t108306_ok]
  decide +kernel
def t68811 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t68811_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,3,0,4,6] [] [] t68811 = true := by
  decide +kernel
def t68810 : CertTree := (.advance 3 5 t108302)
theorem t68810_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,3,0,4,6] [] [] t68810 = true := by
  dsimp only [t68810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108302_ok]
  decide +kernel
def t68809 : CertTree := (.branch false t108298 [(3,t108299),(5,t108300),(7,t108301)])
theorem t68809_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,3,0,4,6] [] [] t68809 = true := by
  dsimp only [t68809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108298_ok,t108299_ok,t108300_ok,t108301_ok]
  decide +kernel
def t68808 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68808_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,0,4,6] [8] [] t68808 = true := by
  decide +kernel
def t68807 : CertTree := (.branch false t108294 [(3,t108295),(5,t108296),(7,t108297)])
theorem t68807_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,0,4,8] [] [] t68807 = true := by
  dsimp only [t68807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108294_ok,t108295_ok,t108296_ok,t108297_ok]
  decide +kernel
def t68806 : CertTree := (.conflictDup 1 3 6 8)
theorem t68806_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,8,4,0] [] [] t68806 = true := by
  decide +kernel
def t68805 : CertTree := (.conflictDup 1 3 5 7)
theorem t68805_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,3,0,4,0] [] [] t68805 = true := by
  decide +kernel
def t68804 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t68804_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,3,0,4,0] [] [] t68804 = true := by
  decide +kernel
def t68803 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68803_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,0,4,0] [8] [] t68803 = true := by
  decide +kernel
def t37148 : CertTree := (.branch false t68818 [(1,t68819),(2,t68820),(5,t68821),(7,t68822)])
theorem t37148_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,3,0,4,5] [] [] t37148 = true := by
  dsimp only [t37148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68818_ok,t68819_ok,t68820_ok,t68821_ok,t68822_ok]
  decide +kernel
def t37147 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37147_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,7,4,5] [] [] t37147 = true := by
  decide +kernel
def t37146 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c83162882),(769,p 0x421010840e1082),(770,p 0xa1082)] [])
theorem t37146_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,3,0,4,5] [] [] t37146 = true := by
  decide +kernel
def t37145 : CertTree := (.dual 10002 [(357,p 0x2a520e4c931439881cc3162882),(714,p 0x1529071e398a1cc4162882),(358,p 0xa94838f1cc50e1882)] [])
theorem t37145_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,3,0,4,5] [] [] t37145 = true := by
  decide +kernel
def t37144 : CertTree := (.conflictDup 0 2 8 10)
theorem t37144_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,3,0,4,5] [] [] t37144 = true := by
  decide +kernel
def t37143 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37143_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,0,4,5] [7] [] t37143 = true := by
  decide +kernel
def t37142 : CertTree := (.dual 10000 [(2857,p 0x78c628b1c318818c2),(1429,p 0x18c61618c6),(1428,p 0x2108)] [])
theorem t37142_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,3,7,4,5] [] [] t37142 = true := by
  decide +kernel
def t37141 : CertTree := (.conflictDup 0 2 4 6)
theorem t37141_ok : checkTreeNode 11 72 8 [2,6,0,0,1,7,3,0,4,5] [] [] t37141 = true := by
  decide +kernel
def t37140 : CertTree := (.conflictDup 0 2 3 5)
theorem t37140_ok : checkTreeNode 11 72 8 [2,6,0,7,1,0,3,0,4,5] [] [] t37140 = true := by
  decide +kernel
def t37139 : CertTree := (.advance 0 2 t68817)
theorem t37139_ok : checkTreeNode 11 72 8 [2,6,7,0,1,0,3,0,4,5] [] [] t37139 = true := by
  dsimp only [t37139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68817_ok]
  decide +kernel
def t37138 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t37138_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,3,0,4,5] [7] [] t37138 = true := by
  decide +kernel
def t37137 : CertTree := (.conflictDup 6 8 8 10)
theorem t37137_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,7,4,6] [] [] t37137 = true := by
  decide +kernel
def t37136 : CertTree := (.conflictDup 5 7 8 10)
theorem t37136_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,3,0,4,6] [] [] t37136 = true := by
  decide +kernel
def t37135 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t37135_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,3,0,4,6] [] [] t37135 = true := by
  decide +kernel
def t37134 : CertTree := (.branch false t68813 [(3,t68814),(5,t68815),(7,t68816)])
theorem t37134_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,3,0,4,6] [] [] t37134 = true := by
  dsimp only [t37134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68813_ok,t68814_ok,t68815_ok,t68816_ok]
  decide +kernel
def t37133 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37133_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,0,4,6] [7] [] t37133 = true := by
  decide +kernel
def t37132 : CertTree := (.conflictDup 1 3 8 10)
theorem t37132_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,0,4,7] [] [] t37132 = true := by
  decide +kernel
def t37131 : CertTree := (.conflictDup 1 3 7 9)
theorem t37131_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,7,4,0] [] [] t37131 = true := by
  decide +kernel
def t37130 : CertTree := (.conflictDup 1 3 4 7)
theorem t37130_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,3,0,4,0] [] [] t37130 = true := by
  decide +kernel
def t37129 : CertTree := (.conflictDup 0 2 3 5)
theorem t37129_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,3,0,4,0] [] [] t37129 = true := by
  decide +kernel
def t37128 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37128_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,0,4,0] [7] [] t37128 = true := by
  decide +kernel
def t37127 : CertTree := (.branch false t68808 [(2,t68809),(3,t68810),(5,t68811),(7,t68812)])
theorem t37127_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,3,0,4,6] [] [] t37127 = true := by
  dsimp only [t37127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68808_ok,t68809_ok,t68810_ok,t68811_ok,t68812_ok]
  decide +kernel
def t37126 : CertTree := (.branch false t68803 [(3,t68804),(5,t68805),(7,t68806),(9,t68807)])
theorem t37126_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,3,0,4,0] [] [] t37126 = true := by
  dsimp only [t37126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68803_ok,t68804_ok,t68805_ok,t68806_ok,t68807_ok]
  decide +kernel
def t17344 : CertTree := (.conflictDup 6 8 8 10)
theorem t17344_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,6,4,5] [] [] t17344 = true := by
  decide +kernel
def t17343 : CertTree := (.conflictDup 5 7 8 10)
theorem t17343_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,3,0,4,5] [] [] t17343 = true := by
  decide +kernel
def t17342 : CertTree := (.advance 3 5 t37148)
theorem t17342_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,3,0,4,5] [] [] t17342 = true := by
  dsimp only [t17342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37148_ok]
  decide +kernel
def t17341 : CertTree := (.branch false t37143 [(1,t37144),(3,t37145),(5,t37146),(7,t37147)])
theorem t17341_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,3,0,4,5] [] [] t17341 = true := by
  dsimp only [t17341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37143_ok,t37144_ok,t37145_ok,t37146_ok,t37147_ok]
  decide +kernel
def t17340 : CertTree := (.branch false t37138 [(2,t37139),(3,t37140),(5,t37141),(7,t37142)])
theorem t17340_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,3,0,4,5] [] [] t17340 = true := by
  dsimp only [t17340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37138_ok,t37139_ok,t37140_ok,t37141_ok,t37142_ok]
  decide +kernel
def t17339 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t17339_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,0,4,5] [6] [] t17339 = true := by
  decide +kernel
def t17338 : CertTree := (.branch false t37133 [(1,t37134),(3,t37135),(5,t37136),(7,t37137)])
theorem t17338_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,0,4,6] [] [] t17338 = true := by
  dsimp only [t17338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37133_ok,t37134_ok,t37135_ok,t37136_ok,t37137_ok]
  decide +kernel
def t17337 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17337_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,6,4,0] [] [] t17337 = true := by
  decide +kernel
def t17336 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t17336_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,3,0,4,0] [] [] t17336 = true := by
  decide +kernel
def t17335 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17335_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,3,0,4,0] [] [] t17335 = true := by
  decide +kernel
def t17334 : CertTree := (.branch false t37128 [(3,t37129),(5,t37130),(7,t37131),(9,t37132)])
theorem t17334_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,3,0,4,0] [] [] t17334 = true := by
  dsimp only [t17334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37128_ok,t37129_ok,t37130_ok,t37131_ok,t37132_ok]
  decide +kernel
def t17333 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17333_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,0,4,0] [6] [] t17333 = true := by
  decide +kernel
def t17332 : CertTree := (.advance 0 2 t37127)
theorem t17332_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,0,4,6] [] [] t17332 = true := by
  dsimp only [t17332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37127_ok]
  decide +kernel
def t17331 : CertTree := (.dual 10001 [(312,p 0x15294914a40a51c992628f2c518828c2),(313,p 0x15294914a40a51c78e628b2c318818c2),(1875,p 0xa94a48a52078c628b1c318818c2),(938,p 0x54a5242908)] [])
theorem t17331_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,6,4,0] [] [] t17331 = true := by
  decide +kernel
def t17330 : CertTree := (.conflictDup 0 2 4 6)
theorem t17330_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,3,0,4,0] [] [] t17330 = true := by
  decide +kernel
def t17329 : CertTree := (.conflictDup 0 2 3 5)
theorem t17329_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,3,0,4,0] [] [] t17329 = true := by
  decide +kernel
def t17328 : CertTree := (.advance 0 2 t37126)
theorem t17328_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,3,0,4,0] [] [] t17328 = true := by
  dsimp only [t17328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37126_ok]
  decide +kernel
def t17327 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17327_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,0,4,0] [6] [] t17327 = true := by
  decide +kernel
def t6137 : CertTree := (.branch false t17339 [(1,t17340),(2,t17341),(3,t17342),(5,t17343),(7,t17344)])
theorem t6137_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,0,4,5] [] [] t6137 = true := by
  dsimp only [t6137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17339_ok,t17340_ok,t17341_ok,t17342_ok,t17343_ok,t17344_ok]
  decide +kernel
def t6136 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6136_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,5,4,0] [] [] t6136 = true := by
  decide +kernel
def t6135 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6135_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,3,0,4,0] [] [] t6135 = true := by
  decide +kernel
def t6134 : CertTree := (.dual 10004 [(455,p 0x2a529254a41ca9062873106962882),(606,p 0x2a529254a41c89062873105962882),(151,p 0x54a524421018c60a1082),(455,p 0x529421080a1082),(151,p 0x294a0a1082),(4394,p 0x5294)] [])
theorem t6134_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,3,0,4,0] [] [] t6134 = true := by
  decide +kernel
def t6133 : CertTree := (.branch false t17333 [(1,t17334),(3,t17335),(5,t17336),(7,t17337),(9,t17338)])
theorem t6133_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,3,0,4,0] [] [] t6133 = true := by
  dsimp only [t6133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17333_ok,t17334_ok,t17335_ok,t17336_ok,t17337_ok,t17338_ok]
  decide +kernel
def t6132 : CertTree := (.branch false t17327 [(2,t17328),(3,t17329),(5,t17330),(7,t17331),(9,t17332)])
theorem t6132_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,3,0,4,0] [] [] t6132 = true := by
  dsimp only [t6132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17327_ok,t17328_ok,t17329_ok,t17330_ok,t17331_ok,t17332_ok]
  decide +kernel
def t6131 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6131_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,0,4,0] [5] [] t6131 = true := by
  decide +kernel
def t1707 : CertTree := (.branch false t6131 [(1,t6132),(2,t6133),(3,t6134),(5,t6135),(7,t6136),(9,t6137)])
theorem t1707_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,3,0,4,0] [] [] t1707 = true := by
  dsimp only [t1707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6131_ok,t6132_ok,t6133_ok,t6134_ok,t6135_ok,t6136_ok,t6137_ok]
  decide +kernel
end Pure11L72
