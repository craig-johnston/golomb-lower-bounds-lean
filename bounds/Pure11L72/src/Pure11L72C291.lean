import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t178820 : CertTree := (.conflictDup 4 6 7 10)
theorem t178820_ok : checkTreeNode 11 72 12 [2,0,4,1,11,8,7,10,6,3] [] [] t178820 = true := by
  decide +kernel
def t178819 : CertTree := (.conflictDup 1 4 7 9)
theorem t178819_ok : checkTreeNode 11 72 12 [2,11,4,1,0,8,7,10,6,3] [] [] t178819 = true := by
  decide +kernel
def t178818 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178818_ok : checkTreeNode 11 72 12 [2,0,4,1,0,8,7,10,6,3] [11] [] t178818 = true := by
  decide +kernel
def t178817 : CertTree := (.conflictDup 3 6 7 10)
theorem t178817_ok : checkTreeNode 11 72 12 [2,0,4,1,11,7,8,10,6,3] [] [] t178817 = true := by
  decide +kernel
def t178816 : CertTree := (.conflictDup 1 4 7 9)
theorem t178816_ok : checkTreeNode 11 72 12 [2,11,4,1,0,7,8,10,6,3] [] [] t178816 = true := by
  decide +kernel
def t178815 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178815_ok : checkTreeNode 11 72 12 [2,0,4,1,0,7,8,10,6,3] [11] [] t178815 = true := by
  decide +kernel
def t178814 : CertTree := (.conflictDup 2 5 7 9)
theorem t178814_ok : checkTreeNode 11 72 12 [2,0,4,1,11,6,8,9,7,3] [] [] t178814 = true := by
  decide +kernel
def t178813 : CertTree := (.conflictDup 1 4 7 9)
theorem t178813_ok : checkTreeNode 11 72 12 [2,11,4,1,0,6,8,9,7,3] [] [] t178813 = true := by
  decide +kernel
def t178812 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178812_ok : checkTreeNode 11 72 12 [2,0,4,1,0,6,8,9,7,3] [11] [] t178812 = true := by
  decide +kernel
def t144970 : CertTree := (.branch false t178818 [(1,t178819),(4,t178820)])
theorem t144970_ok : checkTreeNode 11 72 11 [2,0,4,1,0,8,7,10,6,3] [] [] t144970 = true := by
  dsimp only [t144970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178818_ok,t178819_ok,t178820_ok]
  decide +kernel
def t144969 : CertTree := (.conflictDup 2 5 5 7)
theorem t144969_ok : checkTreeNode 11 72 11 [2,0,4,1,10,8,7,0,6,3] [] [] t144969 = true := by
  decide +kernel
def t144968 : CertTree := (.conflictDup 1 4 5 7)
theorem t144968_ok : checkTreeNode 11 72 11 [2,10,4,1,0,8,7,0,6,3] [] [] t144968 = true := by
  decide +kernel
def t144967 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144967_ok : checkTreeNode 11 72 11 [2,0,4,1,0,8,7,0,6,3] [10] [] t144967 = true := by
  decide +kernel
def t144966 : CertTree := (.branch false t178815 [(1,t178816),(4,t178817)])
theorem t144966_ok : checkTreeNode 11 72 11 [2,0,4,1,0,7,8,10,6,3] [] [] t144966 = true := by
  dsimp only [t144966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178815_ok,t178816_ok,t178817_ok]
  decide +kernel
def t144965 : CertTree := (.conflictDup 2 5 5 7)
theorem t144965_ok : checkTreeNode 11 72 11 [2,0,4,1,10,7,8,0,6,3] [] [] t144965 = true := by
  decide +kernel
def t144964 : CertTree := (.conflictDup 1 4 5 7)
theorem t144964_ok : checkTreeNode 11 72 11 [2,10,4,1,0,7,8,0,6,3] [] [] t144964 = true := by
  decide +kernel
def t144963 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144963_ok : checkTreeNode 11 72 11 [2,0,4,1,0,7,8,0,6,3] [10] [] t144963 = true := by
  decide +kernel
def t144962 : CertTree := (.branch false t178812 [(1,t178813),(4,t178814)])
theorem t144962_ok : checkTreeNode 11 72 11 [2,0,4,1,0,6,8,9,7,3] [] [] t144962 = true := by
  dsimp only [t144962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178812_ok,t178813_ok,t178814_ok]
  decide +kernel
def t144961 : CertTree := (.conflictDup 3 5 8 10)
theorem t144961_ok : checkTreeNode 11 72 11 [2,0,4,1,10,6,7,9,8,3] [] [] t144961 = true := by
  decide +kernel
def t144960 : CertTree := (.conflictDup 0 4 7 9)
theorem t144960_ok : checkTreeNode 11 72 11 [2,10,4,1,0,6,7,9,8,3] [] [] t144960 = true := by
  decide +kernel
def t144959 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144959_ok : checkTreeNode 11 72 11 [2,0,4,1,0,6,7,9,8,3] [10] [] t144959 = true := by
  decide +kernel
def t105719 : CertTree := (.branch false t144967 [(1,t144968),(4,t144969),(7,t144970)])
theorem t105719_ok : checkTreeNode 11 72 10 [2,0,4,1,0,8,7,0,6,3] [] [] t105719 = true := by
  dsimp only [t105719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144967_ok,t144968_ok,t144969_ok,t144970_ok]
  decide +kernel
def t105718 : CertTree := (.branch false t144963 [(1,t144964),(4,t144965),(7,t144966)])
theorem t105718_ok : checkTreeNode 11 72 10 [2,0,4,1,0,7,8,0,6,3] [] [] t105718 = true := by
  dsimp only [t105718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144963_ok,t144964_ok,t144965_ok,t144966_ok]
  decide +kernel
def t105717 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t105717_ok : checkTreeNode 11 72 10 [2,0,4,1,0,8,6,9,7,3] [] [] t105717 = true := by
  decide +kernel
def t105716 : CertTree := (.conflictDup 3 5 8 10)
theorem t105716_ok : checkTreeNode 11 72 10 [2,0,4,1,9,8,6,0,7,3] [] [] t105716 = true := by
  decide +kernel
def t105715 : CertTree := (.conflictDup 1 4 5 7)
theorem t105715_ok : checkTreeNode 11 72 10 [2,9,4,1,0,8,6,0,7,3] [] [] t105715 = true := by
  decide +kernel
def t105714 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105714_ok : checkTreeNode 11 72 10 [2,0,4,1,0,8,6,0,7,3] [9] [] t105714 = true := by
  decide +kernel
def t105713 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t105713_ok : checkTreeNode 11 72 10 [2,0,4,1,0,7,6,9,8,3] [] [] t105713 = true := by
  decide +kernel
def t105712 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t105712_ok : checkTreeNode 11 72 10 [2,0,4,1,9,7,6,0,8,3] [] [] t105712 = true := by
  decide +kernel
def t105711 : CertTree := (.conflictDup 0 2 8 10)
theorem t105711_ok : checkTreeNode 11 72 10 [2,9,4,1,0,7,6,0,8,3] [] [] t105711 = true := by
  decide +kernel
def t105710 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105710_ok : checkTreeNode 11 72 10 [2,0,4,1,0,7,6,0,8,3] [9] [] t105710 = true := by
  decide +kernel
def t105709 : CertTree := (.advance 8 10 t144962)
theorem t105709_ok : checkTreeNode 11 72 10 [2,0,4,1,0,6,8,9,7,3] [] [] t105709 = true := by
  dsimp only [t105709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144962_ok]
  decide +kernel
def t105708 : CertTree := (.conflictDup 3 5 8 10)
theorem t105708_ok : checkTreeNode 11 72 10 [2,0,4,1,9,6,8,0,7,3] [] [] t105708 = true := by
  decide +kernel
def t105707 : CertTree := (.conflictDup 1 4 5 7)
theorem t105707_ok : checkTreeNode 11 72 10 [2,9,4,1,0,6,8,0,7,3] [] [] t105707 = true := by
  decide +kernel
def t105706 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105706_ok : checkTreeNode 11 72 10 [2,0,4,1,0,6,8,0,7,3] [9] [] t105706 = true := by
  decide +kernel
def t105705 : CertTree := (.branch false t144959 [(1,t144960),(4,t144961)])
theorem t105705_ok : checkTreeNode 11 72 10 [2,0,4,1,0,6,7,9,8,3] [] [] t105705 = true := by
  dsimp only [t105705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144959_ok,t144960_ok,t144961_ok]
  decide +kernel
def t105704 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t105704_ok : checkTreeNode 11 72 10 [2,0,4,1,9,6,7,0,8,3] [] [] t105704 = true := by
  decide +kernel
def t105703 : CertTree := (.conflictDup 0 2 8 10)
theorem t105703_ok : checkTreeNode 11 72 10 [2,9,4,1,0,6,7,0,8,3] [] [] t105703 = true := by
  decide +kernel
def t105702 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105702_ok : checkTreeNode 11 72 10 [2,0,4,1,0,6,7,0,8,3] [9] [] t105702 = true := by
  decide +kernel
def t66579 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t66579_ok : checkTreeNode 11 72 9 [2,0,4,1,0,0,7,8,6,3] [] [] t66579 = true := by
  decide +kernel
def t66578 : CertTree := (.advance 8 10 t105719)
theorem t66578_ok : checkTreeNode 11 72 9 [2,0,4,1,0,8,7,0,6,3] [] [] t66578 = true := by
  dsimp only [t66578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105719_ok]
  decide +kernel
def t66577 : CertTree := (.conflictDup 3 5 8 10)
theorem t66577_ok : checkTreeNode 11 72 9 [2,0,4,1,8,0,7,0,6,3] [] [] t66577 = true := by
  decide +kernel
def t66576 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t66576_ok : checkTreeNode 11 72 9 [2,8,4,1,0,0,7,0,6,3] [] [] t66576 = true := by
  decide +kernel
def t66575 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66575_ok : checkTreeNode 11 72 9 [2,0,4,1,0,0,7,0,6,3] [8] [] t66575 = true := by
  decide +kernel
def t66574 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t66574_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,0,8,6,3] [] [] t66574 = true := by
  decide +kernel
def t66573 : CertTree := (.advance 8 10 t105718)
theorem t66573_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,8,0,6,3] [] [] t66573 = true := by
  dsimp only [t66573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105718_ok]
  decide +kernel
def t66572 : CertTree := (.conflictDup 3 5 8 10)
theorem t66572_ok : checkTreeNode 11 72 9 [2,0,4,1,8,7,0,0,6,3] [] [] t66572 = true := by
  decide +kernel
def t66571 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t66571_ok : checkTreeNode 11 72 9 [2,8,4,1,0,7,0,0,6,3] [] [] t66571 = true := by
  decide +kernel
def t66570 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66570_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,0,0,6,3] [8] [] t66570 = true := by
  decide +kernel
def t66569 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t66569_ok : checkTreeNode 11 72 9 [2,0,4,1,0,0,6,8,7,3] [] [] t66569 = true := by
  decide +kernel
def t66568 : CertTree := (.branch false t105714 [(1,t105715),(4,t105716),(7,t105717)])
theorem t66568_ok : checkTreeNode 11 72 9 [2,0,4,1,0,8,6,0,7,3] [] [] t66568 = true := by
  dsimp only [t66568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105714_ok,t105715_ok,t105716_ok,t105717_ok]
  decide +kernel
def t66567 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t66567_ok : checkTreeNode 11 72 9 [2,0,4,1,8,0,6,0,7,3] [] [] t66567 = true := by
  decide +kernel
def t66566 : CertTree := (.conflictDup 0 2 8 10)
theorem t66566_ok : checkTreeNode 11 72 9 [2,8,4,1,0,0,6,0,7,3] [] [] t66566 = true := by
  decide +kernel
def t66565 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66565_ok : checkTreeNode 11 72 9 [2,0,4,1,0,0,6,0,7,3] [8] [] t66565 = true := by
  decide +kernel
def t66564 : CertTree := (.branch false t105710 [(1,t105711),(4,t105712),(7,t105713)])
theorem t66564_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,6,0,8,3] [] [] t66564 = true := by
  dsimp only [t66564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105710_ok,t105711_ok,t105712_ok,t105713_ok]
  decide +kernel
def t66563 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e25261e394818a3122082),(833,p 0x2a525029271a314814a3122082),(278,p 0x1529281a314814a3122082)] [])
theorem t66563_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,6,8,0,3] [] [] t66563 = true := by
  decide +kernel
def t66562 : CertTree := (.conflictDup 2 5 5 7)
theorem t66562_ok : checkTreeNode 11 72 9 [2,0,4,1,8,7,6,0,0,3] [] [] t66562 = true := by
  decide +kernel
def t66561 : CertTree := (.conflictDup 1 4 5 7)
theorem t66561_ok : checkTreeNode 11 72 9 [2,8,4,1,0,7,6,0,0,3] [] [] t66561 = true := by
  decide +kernel
def t66560 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66560_ok : checkTreeNode 11 72 9 [2,0,4,1,0,7,6,0,0,3] [8] [] t66560 = true := by
  decide +kernel
def t66559 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t66559_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,0,8,7,3] [] [] t66559 = true := by
  decide +kernel
def t66558 : CertTree := (.branch false t105706 [(1,t105707),(4,t105708),(7,t105709)])
theorem t66558_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,8,0,7,3] [] [] t66558 = true := by
  dsimp only [t66558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105706_ok,t105707_ok,t105708_ok,t105709_ok]
  decide +kernel
def t66557 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t66557_ok : checkTreeNode 11 72 9 [2,0,4,1,8,6,0,0,7,3] [] [] t66557 = true := by
  decide +kernel
def t66556 : CertTree := (.conflictDup 0 2 8 10)
theorem t66556_ok : checkTreeNode 11 72 9 [2,8,4,1,0,6,0,0,7,3] [] [] t66556 = true := by
  decide +kernel
def t66555 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66555_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,0,0,7,3] [8] [] t66555 = true := by
  decide +kernel
def t66554 : CertTree := (.branch false t105702 [(1,t105703),(4,t105704),(7,t105705)])
theorem t66554_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,7,0,8,3] [] [] t66554 = true := by
  dsimp only [t66554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105702_ok,t105703_ok,t105704_ok,t105705_ok]
  decide +kernel
def t66553 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e25261e394818a3122082),(833,p 0x2a525029271a314814a3122082),(278,p 0x1529281a314814a3122082)] [])
theorem t66553_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,7,8,0,3] [] [] t66553 = true := by
  decide +kernel
def t66552 : CertTree := (.conflictDup 2 5 5 7)
theorem t66552_ok : checkTreeNode 11 72 9 [2,0,4,1,8,6,7,0,0,3] [] [] t66552 = true := by
  decide +kernel
def t66551 : CertTree := (.conflictDup 1 4 5 7)
theorem t66551_ok : checkTreeNode 11 72 9 [2,8,4,1,0,6,7,0,0,3] [] [] t66551 = true := by
  decide +kernel
def t66550 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66550_ok : checkTreeNode 11 72 9 [2,0,4,1,0,6,7,0,0,3] [8] [] t66550 = true := by
  decide +kernel
def t35283 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t35283_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,0,7,6,3] [] [] t35283 = true := by
  decide +kernel
def t35282 : CertTree := (.branch false t66575 [(1,t66576),(4,t66577),(5,t66578),(7,t66579)])
theorem t35282_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,7,0,6,3] [] [] t35282 = true := by
  dsimp only [t35282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66575_ok,t66576_ok,t66577_ok,t66578_ok,t66579_ok]
  decide +kernel
def t35281 : CertTree := (.branch false t66570 [(1,t66571),(4,t66572),(6,t66573),(7,t66574)])
theorem t35281_ok : checkTreeNode 11 72 8 [2,0,4,1,0,7,0,0,6,3] [] [] t35281 = true := by
  dsimp only [t35281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66570_ok,t66571_ok,t66572_ok,t66573_ok,t66574_ok]
  decide +kernel
def t35280 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t35280_ok : checkTreeNode 11 72 8 [2,0,4,1,7,0,0,0,6,3] [] [] t35280 = true := by
  decide +kernel
def t35279 : CertTree := (.conflictDup 0 2 8 10)
theorem t35279_ok : checkTreeNode 11 72 8 [2,7,4,1,0,0,0,0,6,3] [] [] t35279 = true := by
  decide +kernel
def t35278 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35278_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,0,0,6,3] [7] [] t35278 = true := by
  decide +kernel
def t35277 : CertTree := (.branch false t66565 [(1,t66566),(4,t66567),(5,t66568),(7,t66569)])
theorem t35277_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,6,0,7,3] [] [] t35277 = true := by
  dsimp only [t35277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66565_ok,t66566_ok,t66567_ok,t66568_ok,t66569_ok]
  decide +kernel
def t35276 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t35276_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,6,7,0,3] [] [] t35276 = true := by
  decide +kernel
def t35275 : CertTree := (.branch false t66560 [(1,t66561),(4,t66562),(7,t66563),(8,t66564)])
theorem t35275_ok : checkTreeNode 11 72 8 [2,0,4,1,0,7,6,0,0,3] [] [] t35275 = true := by
  dsimp only [t35275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66560_ok,t66561_ok,t66562_ok,t66563_ok,t66564_ok]
  decide +kernel
def t35274 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35274_ok : checkTreeNode 11 72 8 [2,0,4,1,7,0,6,0,0,3] [] [] t35274 = true := by
  decide +kernel
def t35273 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35273_ok : checkTreeNode 11 72 8 [2,7,4,1,0,0,6,0,0,3] [] [] t35273 = true := by
  decide +kernel
def t35272 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t35272_ok : checkTreeNode 11 72 8 [2,0,4,1,0,0,6,0,0,3] [7] [] t35272 = true := by
  decide +kernel
def t35271 : CertTree := (.branch false t66555 [(1,t66556),(4,t66557),(6,t66558),(7,t66559)])
theorem t35271_ok : checkTreeNode 11 72 8 [2,0,4,1,0,6,0,0,7,3] [] [] t35271 = true := by
  dsimp only [t35271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66555_ok,t66556_ok,t66557_ok,t66558_ok,t66559_ok]
  decide +kernel
def t35270 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t35270_ok : checkTreeNode 11 72 8 [2,0,4,1,0,6,0,7,0,3] [] [] t35270 = true := by
  decide +kernel
def t35269 : CertTree := (.branch false t66550 [(1,t66551),(4,t66552),(7,t66553),(8,t66554)])
theorem t35269_ok : checkTreeNode 11 72 8 [2,0,4,1,0,6,7,0,0,3] [] [] t35269 = true := by
  dsimp only [t35269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66550_ok,t66551_ok,t66552_ok,t66553_ok,t66554_ok]
  decide +kernel
def t35268 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t35268_ok : checkTreeNode 11 72 8 [2,0,4,1,7,6,0,0,0,3] [] [] t35268 = true := by
  decide +kernel
def t35267 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35267_ok : checkTreeNode 11 72 8 [2,7,4,1,0,6,0,0,0,3] [] [] t35267 = true := by
  decide +kernel
def t35266 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t35266_ok : checkTreeNode 11 72 8 [2,0,4,1,0,6,0,0,0,3] [7] [] t35266 = true := by
  decide +kernel
def t15844 : CertTree := (.branch false t35278 [(1,t35279),(4,t35280),(5,t35281),(6,t35282),(7,t35283)])
theorem t15844_ok : checkTreeNode 11 72 7 [2,0,4,1,0,0,0,0,6,3] [] [] t15844 = true := by
  dsimp only [t15844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35278_ok,t35279_ok,t35280_ok,t35281_ok,t35282_ok,t35283_ok]
  decide +kernel
def t15843 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t15843_ok : checkTreeNode 11 72 7 [2,0,4,1,0,0,0,6,0,3] [] [] t15843 = true := by
  decide +kernel
def t15842 : CertTree := (.branch false t35272 [(1,t35273),(4,t35274),(5,t35275),(7,t35276),(8,t35277)])
theorem t15842_ok : checkTreeNode 11 72 7 [2,0,4,1,0,0,6,0,0,3] [] [] t15842 = true := by
  dsimp only [t15842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35272_ok,t35273_ok,t35274_ok,t35275_ok,t35276_ok,t35277_ok]
  decide +kernel
def t15841 : CertTree := (.branch false t35266 [(1,t35267),(4,t35268),(6,t35269),(7,t35270),(8,t35271)])
theorem t15841_ok : checkTreeNode 11 72 7 [2,0,4,1,0,6,0,0,0,3] [] [] t15841 = true := by
  dsimp only [t15841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35266_ok,t35267_ok,t35268_ok,t35269_ok,t35270_ok,t35271_ok]
  decide +kernel
def t15840 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t15840_ok : checkTreeNode 11 72 7 [2,0,4,1,6,0,0,0,0,3] [] [] t15840 = true := by
  decide +kernel
def t15839 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t15839_ok : checkTreeNode 11 72 7 [2,6,4,1,0,0,0,0,0,3] [] [] t15839 = true := by
  decide +kernel
def t15838 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t15838_ok : checkTreeNode 11 72 7 [2,0,4,1,0,0,0,0,0,3] [6] [] t15838 = true := by
  decide +kernel
def t5454 : CertTree := (.branch false t15838 [(1,t15839),(4,t15840),(5,t15841),(6,t15842),(7,t15843),(8,t15844)])
theorem t5454_ok : checkTreeNode 11 72 6 [2,0,4,1,0,0,0,0,0,3] [] [] t5454 = true := by
  dsimp only [t5454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15838_ok,t15839_ok,t15840_ok,t15841_ok,t15842_ok,t15843_ok,t15844_ok]
  decide +kernel
def t1452 : CertTree := (.advance 2 4 t5454)
theorem t1452_ok : checkTreeNode 11 72 5 [2,0,4,1,0,0,0,0,0,3] [] [] t1452 = true := by
  dsimp only [t1452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5454_ok]
  decide +kernel
end Pure11L72
