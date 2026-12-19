import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228513 : CertTree := (.conflictDup 4 7 7 10)
theorem t228513_ok : checkTreeNode 11 72 17 [1,11,2,6,15,7,3,16,4,5] [] [] t228513 = true := by
  decide +kernel
def t228512 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228512_ok : checkTreeNode 11 72 17 [1,11,2,6,15,7,3,0,4,5] [16] [] t228512 = true := by
  decide +kernel
def t228511 : CertTree := (.conflictDup 2 5 7 10)
theorem t228511_ok : checkTreeNode 11 72 17 [1,11,2,7,16,5,3,15,4,6] [] [] t228511 = true := by
  decide +kernel
def t228510 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228510_ok : checkTreeNode 11 72 17 [1,11,2,7,0,5,3,15,4,6] [16] [] t228510 = true := by
  decide +kernel
def t225918 : CertTree := (.conflictDup 1 4 7 9)
theorem t225918_ok : checkTreeNode 11 72 16 [1,11,2,6,0,7,3,15,4,5] [] [] t225918 = true := by
  decide +kernel
def t225917 : CertTree := (.branch false t228512 [(7,t228513)])
theorem t225917_ok : checkTreeNode 11 72 16 [1,11,2,6,15,7,3,0,4,5] [] [] t225917 = true := by
  dsimp only [t225917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228512_ok,t228513_ok]
  decide +kernel
def t225916 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225916_ok : checkTreeNode 11 72 16 [1,11,2,6,0,7,3,0,4,5] [15] [] t225916 = true := by
  decide +kernel
def t225915 : CertTree := (.branch false t228510 [(4,t228511)])
theorem t225915_ok : checkTreeNode 11 72 16 [1,11,2,7,0,5,3,15,4,6] [] [] t225915 = true := by
  dsimp only [t225915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228510_ok,t228511_ok]
  decide +kernel
def t225914 : CertTree := (.conflictDup 1 4 4 6)
theorem t225914_ok : checkTreeNode 11 72 16 [1,11,2,7,15,5,3,0,4,6] [] [] t225914 = true := by
  decide +kernel
def t225913 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225913_ok : checkTreeNode 11 72 16 [1,11,2,7,0,5,3,0,4,6] [15] [] t225913 = true := by
  decide +kernel
def t220512 : CertTree := (.branch false t225916 [(4,t225917),(7,t225918)])
theorem t220512_ok : checkTreeNode 11 72 15 [1,11,2,6,0,7,3,0,4,5] [] [] t220512 = true := by
  dsimp only [t220512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225916_ok,t225917_ok,t225918_ok]
  decide +kernel
def t220511 : CertTree := (.branch false t225913 [(4,t225914),(7,t225915)])
theorem t220511_ok : checkTreeNode 11 72 15 [1,11,2,7,0,5,3,0,4,6] [] [] t220511 = true := by
  dsimp only [t220511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225913_ok,t225914_ok,t225915_ok]
  decide +kernel
def t208107 : CertTree := (.advance 0 3 t220512)
theorem t208107_ok : checkTreeNode 11 72 14 [1,11,2,6,0,7,3,0,4,5] [] [] t208107 = true := by
  dsimp only [t208107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220512_ok]
  decide +kernel
def t208106 : CertTree := (.advance 0 3 t220511)
theorem t208106_ok : checkTreeNode 11 72 14 [1,11,2,7,0,5,3,0,4,6] [] [] t208106 = true := by
  dsimp only [t208106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220511_ok]
  decide +kernel
def t184694 : CertTree := (.advance 1 3 t208107)
theorem t184694_ok : checkTreeNode 11 72 13 [1,11,2,6,0,7,3,0,4,5] [] [] t184694 = true := by
  dsimp only [t184694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208107_ok]
  decide +kernel
def t184693 : CertTree := (.advance 1 3 t208106)
theorem t184693_ok : checkTreeNode 11 72 13 [1,11,2,7,0,5,3,0,4,6] [] [] t184693 = true := by
  dsimp only [t184693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208106_ok]
  decide +kernel
def t152659 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t152659_ok : checkTreeNode 11 72 12 [1,0,2,6,0,7,3,11,4,5] [] [] t152659 = true := by
  decide +kernel
def t152658 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152658_ok : checkTreeNode 11 72 12 [1,0,2,6,11,7,3,0,4,5] [] [] t152658 = true := by
  decide +kernel
def t152657 : CertTree := (.advance 0 2 t184694)
theorem t152657_ok : checkTreeNode 11 72 12 [1,11,2,6,0,7,3,0,4,5] [] [] t152657 = true := by
  dsimp only [t152657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184694_ok]
  decide +kernel
def t152656 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152656_ok : checkTreeNode 11 72 12 [1,0,2,6,0,7,3,0,4,5] [11] [] t152656 = true := by
  decide +kernel
def t152655 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t152655_ok : checkTreeNode 11 72 12 [1,0,2,7,0,5,3,11,4,6] [] [] t152655 = true := by
  decide +kernel
def t152654 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152654_ok : checkTreeNode 11 72 12 [1,0,2,7,11,5,3,0,4,6] [] [] t152654 = true := by
  decide +kernel
def t152653 : CertTree := (.advance 0 2 t184693)
theorem t152653_ok : checkTreeNode 11 72 12 [1,11,2,7,0,5,3,0,4,6] [] [] t152653 = true := by
  dsimp only [t152653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184693_ok]
  decide +kernel
def t152652 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152652_ok : checkTreeNode 11 72 12 [1,0,2,7,0,5,3,0,4,6] [11] [] t152652 = true := by
  decide +kernel
def t114528 : CertTree := (.branch false t152656 [(1,t152657),(4,t152658),(7,t152659)])
theorem t114528_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,3,0,4,5] [] [] t114528 = true := by
  dsimp only [t114528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152656_ok,t152657_ok,t152658_ok,t152659_ok]
  decide +kernel
def t114527 : CertTree := (.branch false t152652 [(1,t152653),(4,t152654),(7,t152655)])
theorem t114527_ok : checkTreeNode 11 72 11 [1,0,2,7,0,5,3,0,4,6] [] [] t114527 = true := by
  dsimp only [t114527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152652_ok,t152653_ok,t152654_ok,t152655_ok]
  decide +kernel
def t75771 : CertTree := (.advance 5 7 t114528)
theorem t75771_ok : checkTreeNode 11 72 10 [1,0,2,6,0,7,3,0,4,5] [] [] t75771 = true := by
  dsimp only [t75771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114528_ok]
  decide +kernel
def t75770 : CertTree := (.conflictDup 4 6 6 8)
theorem t75770_ok : checkTreeNode 11 72 10 [1,0,2,0,7,5,3,9,4,6] [] [] t75770 = true := by
  decide +kernel
def t75769 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75769_ok : checkTreeNode 11 72 10 [1,0,2,9,7,5,3,0,4,6] [] [] t75769 = true := by
  decide +kernel
def t75768 : CertTree := (.conflictDup 0 2 8 10)
theorem t75768_ok : checkTreeNode 11 72 10 [1,9,2,0,7,5,3,0,4,6] [] [] t75768 = true := by
  decide +kernel
def t75767 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75767_ok : checkTreeNode 11 72 10 [1,0,2,0,7,5,3,0,4,6] [9] [] t75767 = true := by
  decide +kernel
def t75766 : CertTree := (.advance 8 10 t114527)
theorem t75766_ok : checkTreeNode 11 72 10 [1,0,2,7,0,5,3,0,4,6] [] [] t75766 = true := by
  dsimp only [t75766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114527_ok]
  decide +kernel
def t75765 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75765_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,3,9,4,6] [] [] t75765 = true := by
  decide +kernel
def t75764 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75764_ok : checkTreeNode 11 72 10 [1,0,2,5,9,8,3,0,4,6] [] [] t75764 = true := by
  decide +kernel
def t75763 : CertTree := (.conflictDup 0 2 8 10)
theorem t75763_ok : checkTreeNode 11 72 10 [1,9,2,5,0,8,3,0,4,6] [] [] t75763 = true := by
  decide +kernel
def t75762 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75762_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,3,0,4,6] [9] [] t75762 = true := by
  decide +kernel
def t42834 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42834_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,3,8,4,5] [] [] t42834 = true := by
  decide +kernel
def t42833 : CertTree := (.conflictDup 2 4 5 7)
theorem t42833_ok : checkTreeNode 11 72 9 [1,0,2,8,6,7,3,0,4,5] [] [] t42833 = true := by
  decide +kernel
def t42832 : CertTree := (.conflictDup 0 2 8 10)
theorem t42832_ok : checkTreeNode 11 72 9 [1,8,2,0,6,7,3,0,4,5] [] [] t42832 = true := by
  decide +kernel
def t42831 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42831_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,3,0,4,5] [8] [] t42831 = true := by
  decide +kernel
def t42830 : CertTree := (.advance 8 10 t75771)
theorem t42830_ok : checkTreeNode 11 72 9 [1,0,2,6,0,7,3,0,4,5] [] [] t42830 = true := by
  dsimp only [t42830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75771_ok]
  decide +kernel
def t42829 : CertTree := (.branch false t75767 [(1,t75768),(3,t75769),(7,t75770)])
theorem t42829_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,3,0,4,6] [] [] t42829 = true := by
  dsimp only [t42829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75767_ok,t75768_ok,t75769_ok,t75770_ok]
  decide +kernel
def t42828 : CertTree := (.advance 2 4 t75766)
theorem t42828_ok : checkTreeNode 11 72 9 [1,0,2,7,0,5,3,0,4,6] [] [] t42828 = true := by
  dsimp only [t42828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75766_ok]
  decide +kernel
def t42827 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t42827_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,3,8,4,6] [] [] t42827 = true := by
  decide +kernel
def t42826 : CertTree := (.branch false t75762 [(1,t75763),(4,t75764),(7,t75765)])
theorem t42826_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,3,0,4,6] [] [] t42826 = true := by
  dsimp only [t42826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75762_ok,t75763_ok,t75764_ok,t75765_ok]
  decide +kernel
def t42825 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t42825_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,3,0,4,6] [] [] t42825 = true := by
  decide +kernel
def t42824 : CertTree := (.conflictDup 1 3 8 10)
theorem t42824_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,3,0,4,6] [] [] t42824 = true := by
  decide +kernel
def t42823 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42823_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,3,0,4,6] [8] [] t42823 = true := by
  decide +kernel
def t20580 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20580_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,3,7,4,5] [] [] t20580 = true := by
  decide +kernel
def t20579 : CertTree := (.branch false t42831 [(1,t42832),(3,t42833),(7,t42834)])
theorem t20579_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,3,0,4,5] [] [] t20579 = true := by
  dsimp only [t20579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42831_ok,t42832_ok,t42833_ok,t42834_ok]
  decide +kernel
def t20578 : CertTree := (.conflictDup 2 4 8 10)
theorem t20578_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,3,0,4,5] [] [] t20578 = true := by
  decide +kernel
def t20577 : CertTree := (.conflictDup 1 3 8 10)
theorem t20577_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,3,0,4,5] [] [] t20577 = true := by
  decide +kernel
def t20576 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20576_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,3,0,4,5] [7] [] t20576 = true := by
  decide +kernel
def t20575 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t20575_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,3,7,4,5] [] [] t20575 = true := by
  decide +kernel
def t20574 : CertTree := (.advance 2 4 t42830)
theorem t20574_ok : checkTreeNode 11 72 8 [1,0,2,6,0,7,3,0,4,5] [] [] t20574 = true := by
  dsimp only [t20574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42830_ok]
  decide +kernel
def t20573 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0xa94838f1cc5122082)] [])
theorem t20573_ok : checkTreeNode 11 72 8 [1,0,2,6,7,0,3,0,4,5] [] [] t20573 = true := by
  decide +kernel
def t20572 : CertTree := (.conflictDup 1 3 8 10)
theorem t20572_ok : checkTreeNode 11 72 8 [1,7,2,6,0,0,3,0,4,5] [] [] t20572 = true := by
  decide +kernel
def t20571 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t20571_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,3,0,4,5] [7] [] t20571 = true := by
  decide +kernel
def t20570 : CertTree := (.conflictDup 6 8 8 10)
theorem t20570_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,3,7,4,6] [] [] t20570 = true := by
  decide +kernel
def t20569 : CertTree := (.advance 5 7 t42829)
theorem t20569_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,3,0,4,6] [] [] t20569 = true := by
  dsimp only [t20569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42829_ok]
  decide +kernel
def t20568 : CertTree := (.advance 5 7 t42828)
theorem t20568_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,3,0,4,6] [] [] t20568 = true := by
  dsimp only [t20568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42828_ok]
  decide +kernel
def t20567 : CertTree := (.conflictDup 0 3 8 10)
theorem t20567_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,3,0,4,6] [] [] t20567 = true := by
  decide +kernel
def t20566 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20566_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,3,0,4,6] [7] [] t20566 = true := by
  decide +kernel
def t20565 : CertTree := (.conflictDup 6 8 8 10)
theorem t20565_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,7,4,6] [] [] t20565 = true := by
  decide +kernel
def t20564 : CertTree := (.conflictDup 5 7 8 10)
theorem t20564_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,3,0,4,6] [] [] t20564 = true := by
  decide +kernel
def t20563 : CertTree := (.dual 20 [(1,p 0x2a520e44731439881cc3162882),(1,p 0x15290722398a18c4122082),(1,p 0x1529071e398a18c4122082)] [])
theorem t20563_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,3,0,4,6] [] [] t20563 = true := by
  decide +kernel
def t20562 : CertTree := (.conflictDup 0 3 8 10)
theorem t20562_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,3,0,4,6] [] [] t20562 = true := by
  decide +kernel
def t20561 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20561_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,3,0,4,6] [7] [] t20561 = true := by
  decide +kernel
def t20560 : CertTree := (.branch false t42823 [(1,t42824),(4,t42825),(5,t42826),(7,t42827)])
theorem t20560_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,3,0,4,6] [] [] t20560 = true := by
  dsimp only [t20560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42823_ok,t42824_ok,t42825_ok,t42826_ok,t42827_ok]
  decide +kernel
def t7473 : CertTree := (.conflictDup 6 8 8 10)
theorem t7473_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,3,6,4,5] [] [] t7473 = true := by
  decide +kernel
def t7472 : CertTree := (.conflictDup 5 7 8 10)
theorem t7472_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,3,0,4,5] [] [] t7472 = true := by
  decide +kernel
def t7471 : CertTree := (.branch false t20576 [(1,t20577),(3,t20578),(5,t20579),(7,t20580)])
theorem t7471_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,3,0,4,5] [] [] t7471 = true := by
  dsimp only [t7471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20576_ok,t20577_ok,t20578_ok,t20579_ok,t20580_ok]
  decide +kernel
def t7470 : CertTree := (.branch false t20571 [(1,t20572),(4,t20573),(5,t20574),(7,t20575)])
theorem t7470_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,3,0,4,5] [] [] t7470 = true := by
  dsimp only [t7470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20571_ok,t20572_ok,t20573_ok,t20574_ok,t20575_ok]
  decide +kernel
def t7469 : CertTree := (.conflictDup 0 3 8 10)
theorem t7469_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,3,0,4,5] [] [] t7469 = true := by
  decide +kernel
def t7468 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t7468_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,3,0,4,5] [6] [] t7468 = true := by
  decide +kernel
def t7467 : CertTree := (.branch false t20566 [(1,t20567),(3,t20568),(4,t20569),(7,t20570)])
theorem t7467_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,0,4,6] [] [] t7467 = true := by
  dsimp only [t7467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20566_ok,t20567_ok,t20568_ok,t20569_ok,t20570_ok]
  decide +kernel
def t7466 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7466_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,6,4,0] [] [] t7466 = true := by
  decide +kernel
def t7465 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t7465_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,3,0,4,0] [] [] t7465 = true := by
  decide +kernel
def t7464 : CertTree := (.conflictDup 2 4 5 7)
theorem t7464_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,3,0,4,0] [] [] t7464 = true := by
  decide +kernel
def t7463 : CertTree := (.conflictDup 1 3 5 7)
theorem t7463_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,3,0,4,0] [] [] t7463 = true := by
  decide +kernel
def t7462 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7462_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,3,0,4,0] [6] [] t7462 = true := by
  decide +kernel
def t7461 : CertTree := (.branch false t20561 [(1,t20562),(3,t20563),(5,t20564),(7,t20565)])
theorem t7461_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,0,4,6] [] [] t7461 = true := by
  dsimp only [t7461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20561_ok,t20562_ok,t20563_ok,t20564_ok,t20565_ok]
  decide +kernel
def t7460 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7460_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,6,4,0] [] [] t7460 = true := by
  decide +kernel
def t7459 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t7459_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,3,0,4,0] [] [] t7459 = true := by
  decide +kernel
def t7458 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7458_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,3,0,4,0] [] [] t7458 = true := by
  decide +kernel
def t7457 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7457_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,3,0,4,0] [] [] t7457 = true := by
  decide +kernel
def t7456 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7456_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,3,0,4,0] [6] [] t7456 = true := by
  decide +kernel
def t7455 : CertTree := (.advance 2 4 t20560)
theorem t7455_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,0,4,6] [] [] t7455 = true := by
  dsimp only [t7455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20560_ok]
  decide +kernel
def t7454 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t7454_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,6,4,0] [] [] t7454 = true := by
  decide +kernel
def t7453 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(2,p 0xa5281084)] [])
theorem t7453_ok : checkTreeNode 11 72 7 [1,0,2,5,0,6,3,0,4,0] [] [] t7453 = true := by
  decide +kernel
def t7452 : CertTree := (.dual 10000 [(1111,p 0xa94a495290726418a1cc4162882),(5556,p 0x5294)] [])
theorem t7452_ok : checkTreeNode 11 72 7 [1,0,2,5,6,0,3,0,4,0] [] [] t7452 = true := by
  decide +kernel
def t7451 : CertTree := (.conflictDup 0 2 2 4)
theorem t7451_ok : checkTreeNode 11 72 7 [1,6,2,5,0,0,3,0,4,0] [] [] t7451 = true := by
  decide +kernel
def t7450 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t7450_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,3,0,4,0] [6] [] t7450 = true := by
  decide +kernel
def t2136 : CertTree := (.branch false t7468 [(1,t7469),(3,t7470),(4,t7471),(5,t7472),(7,t7473)])
theorem t2136_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,0,4,5] [] [] t2136 = true := by
  dsimp only [t2136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7468_ok,t7469_ok,t7470_ok,t7471_ok,t7472_ok,t7473_ok]
  decide +kernel
def t2135 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t2135_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,5,4,0] [] [] t2135 = true := by
  decide +kernel
def t2134 : CertTree := (.branch false t7462 [(1,t7463),(3,t7464),(4,t7465),(7,t7466),(9,t7467)])
theorem t2134_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,3,0,4,0] [] [] t2134 = true := by
  dsimp only [t2134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7462_ok,t7463_ok,t7464_ok,t7465_ok,t7466_ok,t7467_ok]
  decide +kernel
def t2133 : CertTree := (.branch false t7456 [(1,t7457),(3,t7458),(5,t7459),(7,t7460),(9,t7461)])
theorem t2133_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,3,0,4,0] [] [] t2133 = true := by
  dsimp only [t2133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7456_ok,t7457_ok,t7458_ok,t7459_ok,t7460_ok,t7461_ok]
  decide +kernel
def t2132 : CertTree := (.branch false t7450 [(1,t7451),(4,t7452),(5,t7453),(7,t7454),(9,t7455)])
theorem t2132_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,3,0,4,0] [] [] t2132 = true := by
  dsimp only [t2132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7450_ok,t7451_ok,t7452_ok,t7453_ok,t7454_ok,t7455_ok]
  decide +kernel
def t2131 : CertTree := (.dual 10000 [(714,p 0x2a52924c941c79e58a41842082102),(2143,p 0xa94a49121071e5922106),(1429,p 0x529444841c6962108),(1428,p 0x294a1a294a),(1429,p 0xa528294a)] [])
theorem t2131_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,3,0,4,0] [] [] t2131 = true := by
  decide +kernel
def t2130 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t2130_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,3,0,4,0] [5] [] t2130 = true := by
  decide +kernel
def t422 : CertTree := (.branch false t2130 [(1,t2131),(3,t2132),(4,t2133),(5,t2134),(7,t2135),(9,t2136)])
theorem t422_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,3,0,4,0] [] [] t422 = true := by
  dsimp only [t422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2130_ok,t2131_ok,t2132_ok,t2133_ok,t2134_ok,t2135_ok,t2136_ok]
  decide +kernel
end Pure11L72
