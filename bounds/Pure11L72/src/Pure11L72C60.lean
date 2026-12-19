import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228525 : CertTree := (.conflictDup 3 5 7 10)
theorem t228525_ok : checkTreeNode 11 72 17 [1,11,2,7,16,6,4,15,3,5] [] [] t228525 = true := by
  decide +kernel
def t228524 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t228524_ok : checkTreeNode 11 72 17 [1,11,2,7,0,6,4,15,3,5] [16] [] t228524 = true := by
  decide +kernel
def t228523 : CertTree := (.conflictDup 2 5 7 10)
theorem t228523_ok : checkTreeNode 11 72 17 [1,11,2,7,15,4,6,16,3,5] [] [] t228523 = true := by
  decide +kernel
def t228522 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228522_ok : checkTreeNode 11 72 17 [1,11,2,7,15,4,6,0,3,5] [16] [] t228522 = true := by
  decide +kernel
def t225935 : CertTree := (.branch false t228524 [(4,t228525)])
theorem t225935_ok : checkTreeNode 11 72 16 [1,11,2,7,0,6,4,15,3,5] [] [] t225935 = true := by
  dsimp only [t225935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228524_ok,t228525_ok]
  decide +kernel
def t225934 : CertTree := (.conflictDup 0 4 4 6)
theorem t225934_ok : checkTreeNode 11 72 16 [1,11,2,7,15,6,4,0,3,5] [] [] t225934 = true := by
  decide +kernel
def t225933 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225933_ok : checkTreeNode 11 72 16 [1,11,2,7,0,6,4,0,3,5] [15] [] t225933 = true := by
  decide +kernel
def t225932 : CertTree := (.conflictDup 0 4 6 8)
theorem t225932_ok : checkTreeNode 11 72 16 [1,11,2,7,0,4,6,15,3,5] [] [] t225932 = true := by
  decide +kernel
def t225931 : CertTree := (.branch false t228522 [(7,t228523)])
theorem t225931_ok : checkTreeNode 11 72 16 [1,11,2,7,15,4,6,0,3,5] [] [] t225931 = true := by
  dsimp only [t225931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228522_ok,t228523_ok]
  decide +kernel
def t225930 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225930_ok : checkTreeNode 11 72 16 [1,11,2,7,0,4,6,0,3,5] [15] [] t225930 = true := by
  decide +kernel
def t220523 : CertTree := (.branch false t225933 [(4,t225934),(7,t225935)])
theorem t220523_ok : checkTreeNode 11 72 15 [1,11,2,7,0,6,4,0,3,5] [] [] t220523 = true := by
  dsimp only [t220523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225933_ok,t225934_ok,t225935_ok]
  decide +kernel
def t220522 : CertTree := (.branch false t225930 [(4,t225931),(7,t225932)])
theorem t220522_ok : checkTreeNode 11 72 15 [1,11,2,7,0,4,6,0,3,5] [] [] t220522 = true := by
  dsimp only [t220522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225930_ok,t225931_ok,t225932_ok]
  decide +kernel
def t208136 : CertTree := (.advance 0 3 t220523)
theorem t208136_ok : checkTreeNode 11 72 14 [1,11,2,7,0,6,4,0,3,5] [] [] t208136 = true := by
  dsimp only [t208136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220523_ok]
  decide +kernel
def t208135 : CertTree := (.conflictDup 2 5 6 8)
theorem t208135_ok : checkTreeNode 11 72 14 [1,0,2,10,7,4,13,6,3,5] [] [] t208135 = true := by
  decide +kernel
def t208134 : CertTree := (.conflictDup 0 2 7 10)
theorem t208134_ok : checkTreeNode 11 72 14 [1,13,2,10,7,4,0,6,3,5] [] [] t208134 = true := by
  decide +kernel
def t208133 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208133_ok : checkTreeNode 11 72 14 [1,0,2,10,7,4,0,6,3,5] [13] [] t208133 = true := by
  decide +kernel
def t208132 : CertTree := (.advance 0 3 t220522)
theorem t208132_ok : checkTreeNode 11 72 14 [1,11,2,7,0,4,6,0,3,5] [] [] t208132 = true := by
  dsimp only [t208132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220522_ok]
  decide +kernel
def t208131 : CertTree := (.conflictDup 3 6 6 9)
theorem t208131_ok : checkTreeNode 11 72 14 [1,0,2,10,7,4,13,5,3,6] [] [] t208131 = true := by
  decide +kernel
def t208130 : CertTree := (.conflictDup 0 2 7 10)
theorem t208130_ok : checkTreeNode 11 72 14 [1,13,2,10,7,4,0,5,3,6] [] [] t208130 = true := by
  decide +kernel
def t208129 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t208129_ok : checkTreeNode 11 72 14 [1,0,2,10,7,4,0,5,3,6] [13] [] t208129 = true := by
  decide +kernel
def t184751 : CertTree := (.advance 1 3 t208136)
theorem t184751_ok : checkTreeNode 11 72 13 [1,11,2,7,0,6,4,0,3,5] [] [] t184751 = true := by
  dsimp only [t184751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208136_ok]
  decide +kernel
def t184750 : CertTree := (.branch false t208133 [(1,t208134),(6,t208135)])
theorem t184750_ok : checkTreeNode 11 72 13 [1,0,2,10,7,4,0,6,3,5] [] [] t184750 = true := by
  dsimp only [t184750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208133_ok,t208134_ok,t208135_ok]
  decide +kernel
def t184749 : CertTree := (.advance 1 3 t208132)
theorem t184749_ok : checkTreeNode 11 72 13 [1,11,2,7,0,4,6,0,3,5] [] [] t184749 = true := by
  dsimp only [t184749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208132_ok]
  decide +kernel
def t184748 : CertTree := (.branch false t208129 [(1,t208130),(6,t208131)])
theorem t184748_ok : checkTreeNode 11 72 13 [1,0,2,10,7,4,0,5,3,6] [] [] t184748 = true := by
  dsimp only [t184748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208129_ok,t208130_ok,t208131_ok]
  decide +kernel
def t152749 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t152749_ok : checkTreeNode 11 72 12 [1,0,2,7,0,6,4,11,3,5] [] [] t152749 = true := by
  decide +kernel
def t152748 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t152748_ok : checkTreeNode 11 72 12 [1,0,2,7,11,6,4,0,3,5] [] [] t152748 = true := by
  decide +kernel
def t152747 : CertTree := (.advance 0 2 t184751)
theorem t152747_ok : checkTreeNode 11 72 12 [1,11,2,7,0,6,4,0,3,5] [] [] t152747 = true := by
  dsimp only [t152747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184751_ok]
  decide +kernel
def t152746 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152746_ok : checkTreeNode 11 72 12 [1,0,2,7,0,6,4,0,3,5] [11] [] t152746 = true := by
  decide +kernel
def t152745 : CertTree := (.advance 2 4 t184750)
theorem t152745_ok : checkTreeNode 11 72 12 [1,0,2,10,7,4,0,6,3,5] [] [] t152745 = true := by
  dsimp only [t152745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184750_ok]
  decide +kernel
def t152744 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t152744_ok : checkTreeNode 11 72 12 [1,0,2,7,0,4,6,11,3,5] [] [] t152744 = true := by
  decide +kernel
def t152743 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t152743_ok : checkTreeNode 11 72 12 [1,0,2,7,11,4,6,0,3,5] [] [] t152743 = true := by
  decide +kernel
def t152742 : CertTree := (.advance 0 2 t184749)
theorem t152742_ok : checkTreeNode 11 72 12 [1,11,2,7,0,4,6,0,3,5] [] [] t152742 = true := by
  dsimp only [t152742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184749_ok]
  decide +kernel
def t152741 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152741_ok : checkTreeNode 11 72 12 [1,0,2,7,0,4,6,0,3,5] [11] [] t152741 = true := by
  decide +kernel
def t152740 : CertTree := (.advance 2 4 t184748)
theorem t152740_ok : checkTreeNode 11 72 12 [1,0,2,10,7,4,0,5,3,6] [] [] t152740 = true := by
  dsimp only [t152740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184748_ok]
  decide +kernel
def t114646 : CertTree := (.branch false t152746 [(1,t152747),(4,t152748),(7,t152749)])
theorem t114646_ok : checkTreeNode 11 72 11 [1,0,2,7,0,6,4,0,3,5] [] [] t114646 = true := by
  dsimp only [t114646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152746_ok,t152747_ok,t152748_ok,t152749_ok]
  decide +kernel
def t114645 : CertTree := (.conflictDup 3 5 7 9)
theorem t114645_ok : checkTreeNode 11 72 11 [1,0,2,7,6,0,4,10,3,5] [] [] t114645 = true := by
  decide +kernel
def t114644 : CertTree := (.dual 20 [(1,p 0x2a520e2506162082),(1,p 0x152907162082),(1,p 0x152907122082)] [])
theorem t114644_ok : checkTreeNode 11 72 11 [1,0,2,7,6,10,4,0,3,5] [] [] t114644 = true := by
  decide +kernel
def t114643 : CertTree := (.conflictDup 0 3 3 5)
theorem t114643_ok : checkTreeNode 11 72 11 [1,10,2,7,6,0,4,0,3,5] [] [] t114643 = true := by
  decide +kernel
def t114642 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114642_ok : checkTreeNode 11 72 11 [1,0,2,7,6,0,4,0,3,5] [10] [] t114642 = true := by
  decide +kernel
def t114641 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114641_ok : checkTreeNode 11 72 11 [1,0,2,5,0,8,4,10,3,6] [] [] t114641 = true := by
  decide +kernel
def t114640 : CertTree := (.dual 16 [(1,p 0x2a520e2906162082),(1,p 0x2a520e2106122082)] [])
theorem t114640_ok : checkTreeNode 11 72 11 [1,0,2,5,10,8,4,0,3,6] [] [] t114640 = true := by
  decide +kernel
def t114639 : CertTree := (.conflictDup 1 3 5 7)
theorem t114639_ok : checkTreeNode 11 72 11 [1,10,2,5,0,8,4,0,3,6] [] [] t114639 = true := by
  decide +kernel
def t114638 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114638_ok : checkTreeNode 11 72 11 [1,0,2,5,0,8,4,0,3,6] [10] [] t114638 = true := by
  decide +kernel
def t114637 : CertTree := (.conflictDup 5 7 7 10)
theorem t114637_ok : checkTreeNode 11 72 11 [1,0,2,0,7,4,10,6,3,5] [] [] t114637 = true := by
  decide +kernel
def t114636 : CertTree := (.advance 4 6 t152745)
theorem t114636_ok : checkTreeNode 11 72 11 [1,0,2,10,7,4,0,6,3,5] [] [] t114636 = true := by
  dsimp only [t114636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152745_ok]
  decide +kernel
def t114635 : CertTree := (.conflictDup 0 2 4 6)
theorem t114635_ok : checkTreeNode 11 72 11 [1,10,2,0,7,4,0,6,3,5] [] [] t114635 = true := by
  decide +kernel
def t114634 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114634_ok : checkTreeNode 11 72 11 [1,0,2,0,7,4,0,6,3,5] [10] [] t114634 = true := by
  decide +kernel
def t114633 : CertTree := (.branch false t152741 [(1,t152742),(4,t152743),(7,t152744)])
theorem t114633_ok : checkTreeNode 11 72 11 [1,0,2,7,0,4,6,0,3,5] [] [] t114633 = true := by
  dsimp only [t114633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152741_ok,t152742_ok,t152743_ok,t152744_ok]
  decide +kernel
def t114632 : CertTree := (.conflictDup 5 7 7 10)
theorem t114632_ok : checkTreeNode 11 72 11 [1,0,2,0,7,4,10,5,3,6] [] [] t114632 = true := by
  decide +kernel
def t114631 : CertTree := (.advance 4 6 t152740)
theorem t114631_ok : checkTreeNode 11 72 11 [1,0,2,10,7,4,0,5,3,6] [] [] t114631 = true := by
  dsimp only [t114631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152740_ok]
  decide +kernel
def t114630 : CertTree := (.conflictDup 0 2 4 6)
theorem t114630_ok : checkTreeNode 11 72 11 [1,10,2,0,7,4,0,5,3,6] [] [] t114630 = true := by
  decide +kernel
def t114629 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114629_ok : checkTreeNode 11 72 11 [1,0,2,0,7,4,0,5,3,6] [10] [] t114629 = true := by
  decide +kernel
def t114628 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114628_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,8,10,3,6] [] [] t114628 = true := by
  decide +kernel
def t114627 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114627_ok : checkTreeNode 11 72 11 [1,0,2,5,10,4,8,0,3,6] [] [] t114627 = true := by
  decide +kernel
def t114626 : CertTree := (.conflictDup 1 3 5 7)
theorem t114626_ok : checkTreeNode 11 72 11 [1,10,2,5,0,4,8,0,3,6] [] [] t114626 = true := by
  decide +kernel
def t114625 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114625_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,8,0,3,6] [10] [] t114625 = true := by
  decide +kernel
def t75869 : CertTree := (.conflictDup 4 7 7 10)
theorem t75869_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,4,9,3,5] [] [] t75869 = true := by
  decide +kernel
def t75868 : CertTree := (.dual 10002 [(833,p 0x2a520e2106122082),(834,p 0x152507122082)] [])
theorem t75868_ok : checkTreeNode 11 72 10 [1,0,2,9,7,6,4,0,3,5] [] [] t75868 = true := by
  decide +kernel
def t75867 : CertTree := (.conflictDup 0 2 5 7)
theorem t75867_ok : checkTreeNode 11 72 10 [1,9,2,0,7,6,4,0,3,5] [] [] t75867 = true := by
  decide +kernel
def t75866 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75866_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,4,0,3,5] [9] [] t75866 = true := by
  decide +kernel
def t75865 : CertTree := (.advance 5 7 t114646)
theorem t75865_ok : checkTreeNode 11 72 10 [1,0,2,7,0,6,4,0,3,5] [] [] t75865 = true := by
  dsimp only [t75865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114646_ok]
  decide +kernel
def t75864 : CertTree := (.conflictDup 4 7 7 10)
theorem t75864_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,4,9,3,5] [] [] t75864 = true := by
  decide +kernel
def t75863 : CertTree := (.conflictDup 2 4 5 7)
theorem t75863_ok : checkTreeNode 11 72 10 [1,0,2,9,6,7,4,0,3,5] [] [] t75863 = true := by
  decide +kernel
def t75862 : CertTree := (.conflictDup 1 3 5 7)
theorem t75862_ok : checkTreeNode 11 72 10 [1,9,2,0,6,7,4,0,3,5] [] [] t75862 = true := by
  decide +kernel
def t75861 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75861_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,4,0,3,5] [9] [] t75861 = true := by
  decide +kernel
def t75860 : CertTree := (.branch false t114642 [(1,t114643),(5,t114644),(7,t114645)])
theorem t75860_ok : checkTreeNode 11 72 10 [1,0,2,7,6,0,4,0,3,5] [] [] t75860 = true := by
  dsimp only [t75860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114642_ok,t114643_ok,t114644_ok,t114645_ok]
  decide +kernel
def t75859 : CertTree := (.branch false t114638 [(1,t114639),(4,t114640),(7,t114641)])
theorem t75859_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,4,0,3,6] [] [] t75859 = true := by
  dsimp only [t75859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114638_ok,t114639_ok,t114640_ok,t114641_ok]
  decide +kernel
def t75858 : CertTree := (.branch false t114634 [(1,t114635),(3,t114636),(6,t114637)])
theorem t75858_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,0,6,3,5] [] [] t75858 = true := by
  dsimp only [t75858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114634_ok,t114635_ok,t114636_ok,t114637_ok]
  decide +kernel
def t75857 : CertTree := (.conflictDup 4 7 7 10)
theorem t75857_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,6,9,3,5] [] [] t75857 = true := by
  decide +kernel
def t75856 : CertTree := (.conflictDup 2 4 4 6)
theorem t75856_ok : checkTreeNode 11 72 10 [1,0,2,9,7,4,6,0,3,5] [] [] t75856 = true := by
  decide +kernel
def t75855 : CertTree := (.conflictDup 0 2 5 7)
theorem t75855_ok : checkTreeNode 11 72 10 [1,9,2,0,7,4,6,0,3,5] [] [] t75855 = true := by
  decide +kernel
def t75854 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75854_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,6,0,3,5] [9] [] t75854 = true := by
  decide +kernel
def t75853 : CertTree := (.advance 5 7 t114633)
theorem t75853_ok : checkTreeNode 11 72 10 [1,0,2,7,0,4,6,0,3,5] [] [] t75853 = true := by
  dsimp only [t75853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114633_ok]
  decide +kernel
def t75852 : CertTree := (.conflictDup 4 7 7 10)
theorem t75852_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,7,9,3,5] [] [] t75852 = true := by
  decide +kernel
def t75851 : CertTree := (.conflictDup 2 4 5 7)
theorem t75851_ok : checkTreeNode 11 72 10 [1,0,2,9,6,4,7,0,3,5] [] [] t75851 = true := by
  decide +kernel
def t75850 : CertTree := (.conflictDup 1 3 5 7)
theorem t75850_ok : checkTreeNode 11 72 10 [1,9,2,0,6,4,7,0,3,5] [] [] t75850 = true := by
  decide +kernel
def t75849 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75849_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,7,0,3,5] [9] [] t75849 = true := by
  decide +kernel
def t75848 : CertTree := (.branch false t114629 [(1,t114630),(3,t114631),(6,t114632)])
theorem t75848_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,0,5,3,6] [] [] t75848 = true := by
  dsimp only [t75848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114629_ok,t114630_ok,t114631_ok,t114632_ok]
  decide +kernel
def t75847 : CertTree := (.branch false t114625 [(1,t114626),(4,t114627),(7,t114628)])
theorem t75847_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,8,0,3,6] [] [] t75847 = true := by
  dsimp only [t75847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114625_ok,t114626_ok,t114627_ok,t114628_ok]
  decide +kernel
def t42957 : CertTree := (.branch false t75866 [(1,t75867),(3,t75868),(7,t75869)])
theorem t42957_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,4,0,3,5] [] [] t42957 = true := by
  dsimp only [t42957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75866_ok,t75867_ok,t75868_ok,t75869_ok]
  decide +kernel
def t42956 : CertTree := (.advance 2 4 t75865)
theorem t42956_ok : checkTreeNode 11 72 9 [1,0,2,7,0,6,4,0,3,5] [] [] t42956 = true := by
  dsimp only [t42956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75865_ok]
  decide +kernel
def t42955 : CertTree := (.branch false t75861 [(1,t75862),(3,t75863),(7,t75864)])
theorem t42955_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,4,0,3,5] [] [] t42955 = true := by
  dsimp only [t42955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75861_ok,t75862_ok,t75863_ok,t75864_ok]
  decide +kernel
def t42954 : CertTree := (.advance 2 4 t75860)
theorem t42954_ok : checkTreeNode 11 72 9 [1,0,2,7,6,0,4,0,3,5] [] [] t42954 = true := by
  dsimp only [t42954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75860_ok]
  decide +kernel
def t42953 : CertTree := (.conflictDup 4 6 7 9)
theorem t42953_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,4,8,3,7] [] [] t42953 = true := by
  decide +kernel
def t42952 : CertTree := (.conflictDup 2 4 8 10)
theorem t42952_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,4,0,3,7] [] [] t42952 = true := by
  decide +kernel
def t42951 : CertTree := (.conflictDup 1 3 8 10)
theorem t42951_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,4,0,3,7] [] [] t42951 = true := by
  decide +kernel
def t42950 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42950_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,4,0,3,7] [8] [] t42950 = true := by
  decide +kernel
def t42949 : CertTree := (.conflictDup 5 7 7 9)
theorem t42949_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,8,3,6] [] [] t42949 = true := by
  decide +kernel
def t42948 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t42948_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,4,0,3,6] [] [] t42948 = true := by
  decide +kernel
def t42947 : CertTree := (.conflictDup 0 2 8 10)
theorem t42947_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,4,0,3,6] [] [] t42947 = true := by
  decide +kernel
def t42946 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42946_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,0,3,6] [8] [] t42946 = true := by
  decide +kernel
def t42945 : CertTree := (.dual 6 [(1,p 0x89a314818a3122082)] [])
theorem t42945_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,8,3,6] [] [] t42945 = true := by
  decide +kernel
def t42944 : CertTree := (.advance 8 10 t75859)
theorem t42944_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,4,0,3,6] [] [] t42944 = true := by
  dsimp only [t42944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75859_ok]
  decide +kernel
def t42943 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t42943_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,4,0,3,6] [] [] t42943 = true := by
  decide +kernel
def t42942 : CertTree := (.conflictDup 0 2 8 10)
theorem t42942_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,4,0,3,6] [] [] t42942 = true := by
  decide +kernel
def t42941 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t42941_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,0,3,6] [8] [] t42941 = true := by
  decide +kernel
def t42940 : CertTree := (.advance 7 9 t75858)
theorem t42940_ok : checkTreeNode 11 72 9 [1,0,2,0,7,4,0,6,3,5] [] [] t42940 = true := by
  dsimp only [t42940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75858_ok]
  decide +kernel
def t42939 : CertTree := (.branch false t75854 [(1,t75855),(3,t75856),(7,t75857)])
theorem t42939_ok : checkTreeNode 11 72 9 [1,0,2,0,7,4,6,0,3,5] [] [] t42939 = true := by
  dsimp only [t42939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75854_ok,t75855_ok,t75856_ok,t75857_ok]
  decide +kernel
def t42938 : CertTree := (.advance 2 4 t75853)
theorem t42938_ok : checkTreeNode 11 72 9 [1,0,2,7,0,4,6,0,3,5] [] [] t42938 = true := by
  dsimp only [t42938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75853_ok]
  decide +kernel
def t42937 : CertTree := (.branch false t75849 [(1,t75850),(3,t75851),(7,t75852)])
theorem t42937_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,7,0,3,5] [] [] t42937 = true := by
  dsimp only [t42937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75849_ok,t75850_ok,t75851_ok,t75852_ok]
  decide +kernel
def t42936 : CertTree := (.advance 8 10 t75848)
theorem t42936_ok : checkTreeNode 11 72 9 [1,0,2,0,7,4,0,5,3,6] [] [] t42936 = true := by
  dsimp only [t42936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75848_ok]
  decide +kernel
def t42935 : CertTree := (.dual 6 [(1,p 0x1520e61a314818a3122082)] [])
theorem t42935_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,8,3,6] [] [] t42935 = true := by
  decide +kernel
def t42934 : CertTree := (.advance 8 10 t75847)
theorem t42934_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,8,0,3,6] [] [] t42934 = true := by
  dsimp only [t42934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75847_ok]
  decide +kernel
def t42933 : CertTree := (.dual 9998 [(833,p 0x2aa92730839439c81ce31a3082),(417,p 0x54f1ce60e1882)] [])
theorem t42933_ok : checkTreeNode 11 72 9 [1,0,2,5,8,4,0,0,3,6] [] [] t42933 = true := by
  decide +kernel
def t42932 : CertTree := (.conflictDup 0 2 8 10)
theorem t42932_ok : checkTreeNode 11 72 9 [1,8,2,5,0,4,0,0,3,6] [] [] t42932 = true := by
  decide +kernel
def t42931 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42931_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,0,3,6] [8] [] t42931 = true := by
  decide +kernel
def t20832 : CertTree := (.conflictDup 5 7 7 9)
theorem t20832_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,7,3,5] [] [] t20832 = true := by
  decide +kernel
def t20831 : CertTree := (.advance 8 10 t42957)
theorem t20831_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,4,0,3,5] [] [] t20831 = true := by
  dsimp only [t20831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42957_ok]
  decide +kernel
def t20830 : CertTree := (.advance 8 10 t42956)
theorem t20830_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,4,0,3,5] [] [] t20830 = true := by
  dsimp only [t20830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42956_ok]
  decide +kernel
def t20829 : CertTree := (.conflictDup 0 2 8 10)
theorem t20829_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,4,0,3,5] [] [] t20829 = true := by
  decide +kernel
def t20828 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20828_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,0,3,5] [7] [] t20828 = true := by
  decide +kernel
def t20827 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20827_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,7,3,5] [] [] t20827 = true := by
  decide +kernel
def t20826 : CertTree := (.advance 8 10 t42955)
theorem t20826_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,4,0,3,5] [] [] t20826 = true := by
  dsimp only [t20826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42955_ok]
  decide +kernel
def t20825 : CertTree := (.advance 8 10 t42954)
theorem t20825_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,4,0,3,5] [] [] t20825 = true := by
  dsimp only [t20825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42954_ok]
  decide +kernel
def t20824 : CertTree := (.conflictDup 0 2 8 10)
theorem t20824_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,4,0,3,5] [] [] t20824 = true := by
  decide +kernel
def t20823 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20823_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,0,3,5] [7] [] t20823 = true := by
  decide +kernel
def t20822 : CertTree := (.branch false t42950 [(1,t42951),(3,t42952),(7,t42953)])
theorem t20822_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,0,3,7] [] [] t20822 = true := by
  dsimp only [t20822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42950_ok,t42951_ok,t42952_ok,t42953_ok]
  decide +kernel
def t20821 : CertTree := (.conflictDup 4 6 6 8)
theorem t20821_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,7,3,0] [] [] t20821 = true := by
  decide +kernel
def t20820 : CertTree := (.conflictDup 2 4 5 7)
theorem t20820_ok : checkTreeNode 11 72 8 [1,0,2,7,6,5,4,0,3,0] [] [] t20820 = true := by
  decide +kernel
def t20819 : CertTree := (.conflictDup 1 3 5 7)
theorem t20819_ok : checkTreeNode 11 72 8 [1,7,2,0,6,5,4,0,3,0] [] [] t20819 = true := by
  decide +kernel
def t20818 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20818_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,0,3,0] [7] [] t20818 = true := by
  decide +kernel
def t20817 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20817_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,7,3,6] [] [] t20817 = true := by
  decide +kernel
def t20816 : CertTree := (.branch false t42946 [(1,t42947),(3,t42948),(7,t42949)])
theorem t20816_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,4,0,3,6] [] [] t20816 = true := by
  dsimp only [t20816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42946_ok,t42947_ok,t42948_ok,t42949_ok]
  decide +kernel
def t20815 : CertTree := (.conflictDup 2 4 8 10)
theorem t20815_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,4,0,3,6] [] [] t20815 = true := by
  decide +kernel
def t20814 : CertTree := (.conflictDup 1 3 8 10)
theorem t20814_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,4,0,3,6] [] [] t20814 = true := by
  decide +kernel
def t20813 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20813_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,0,3,6] [7] [] t20813 = true := by
  decide +kernel
def t20812 : CertTree := (.conflictDup 5 7 8 10)
theorem t20812_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,0,3,7] [] [] t20812 = true := by
  decide +kernel
def t20811 : CertTree := (.conflictDup 5 7 7 9)
theorem t20811_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,7,3,0] [] [] t20811 = true := by
  decide +kernel
def t20810 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c2105162882),(2,p 0x1529492a520e2106122082),(2,p 0x2a529229080e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t20810_ok : checkTreeNode 11 72 8 [1,0,2,7,5,6,4,0,3,0] [] [] t20810 = true := by
  decide +kernel
def t20809 : CertTree := (.conflictDup 0 3 5 7)
theorem t20809_ok : checkTreeNode 11 72 8 [1,7,2,0,5,6,4,0,3,0] [] [] t20809 = true := by
  decide +kernel
def t20808 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20808_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,0,3,0] [7] [] t20808 = true := by
  decide +kernel
def t20807 : CertTree := (.branch false t42941 [(1,t42942),(4,t42943),(5,t42944),(7,t42945)])
theorem t20807_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,4,0,3,6] [] [] t20807 = true := by
  dsimp only [t20807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42941_ok,t42942_ok,t42943_ok,t42944_ok,t42945_ok]
  decide +kernel
def t20806 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t20806_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,6,3,5] [] [] t20806 = true := by
  decide +kernel
def t20805 : CertTree := (.advance 8 10 t42940)
theorem t20805_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,6,3,5] [] [] t20805 = true := by
  dsimp only [t20805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42940_ok]
  decide +kernel
def t20804 : CertTree := (.conflictDup 2 4 7 9)
theorem t20804_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,6,3,5] [] [] t20804 = true := by
  decide +kernel
def t20803 : CertTree := (.conflictDup 0 2 8 10)
theorem t20803_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,6,3,5] [] [] t20803 = true := by
  decide +kernel
def t20802 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20802_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,6,3,5] [7] [] t20802 = true := by
  decide +kernel
def t20801 : CertTree := (.conflictDup 5 7 7 9)
theorem t20801_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,7,3,5] [] [] t20801 = true := by
  decide +kernel
def t20800 : CertTree := (.advance 8 10 t42939)
theorem t20800_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,6,0,3,5] [] [] t20800 = true := by
  dsimp only [t20800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42939_ok]
  decide +kernel
def t20799 : CertTree := (.advance 8 10 t42938)
theorem t20799_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,6,0,3,5] [] [] t20799 = true := by
  dsimp only [t20799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42938_ok]
  decide +kernel
def t20798 : CertTree := (.conflictDup 0 2 8 10)
theorem t20798_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,6,0,3,5] [] [] t20798 = true := by
  decide +kernel
def t20797 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20797_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,0,3,5] [7] [] t20797 = true := by
  decide +kernel
def t20796 : CertTree := (.conflictDup 4 6 7 9)
theorem t20796_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,7,3,5] [] [] t20796 = true := by
  decide +kernel
def t20795 : CertTree := (.advance 8 10 t42937)
theorem t20795_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,0,3,5] [] [] t20795 = true := by
  dsimp only [t20795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42937_ok]
  decide +kernel
def t20794 : CertTree := (.dual 10003 [(185,p 0x2aa94730839439c81ce31a3082),(371,p 0x1554a39841ca1ce4162882),(185,p 0x1554939841ca1ce4162882),(926,p 0x54f1ce60e1882)] [])
theorem t20794_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,0,3,5] [] [] t20794 = true := by
  decide +kernel
def t20793 : CertTree := (.conflictDup 0 2 8 10)
theorem t20793_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,0,3,5] [] [] t20793 = true := by
  decide +kernel
def t20792 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20792_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,0,3,5] [7] [] t20792 = true := by
  decide +kernel
def t20791 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t20791_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,5,3,6] [] [] t20791 = true := by
  decide +kernel
def t20790 : CertTree := (.advance 7 9 t42936)
theorem t20790_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,5,3,6] [] [] t20790 = true := by
  dsimp only [t20790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42936_ok]
  decide +kernel
def t20789 : CertTree := (.conflictDup 2 4 8 10)
theorem t20789_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,5,3,6] [] [] t20789 = true := by
  decide +kernel
def t20788 : CertTree := (.conflictDup 1 3 8 10)
theorem t20788_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,5,3,6] [] [] t20788 = true := by
  decide +kernel
def t20787 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20787_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,5,3,6] [7] [] t20787 = true := by
  decide +kernel
def t20786 : CertTree := (.conflictDup 4 6 8 10)
theorem t20786_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,5,3,7] [] [] t20786 = true := by
  decide +kernel
def t20785 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20785_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,5,3,0] [] [] t20785 = true := by
  decide +kernel
def t20784 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20784_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,5,3,0] [] [] t20784 = true := by
  decide +kernel
def t20783 : CertTree := (.conflictDup 0 2 7 9)
theorem t20783_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,5,3,0] [] [] t20783 = true := by
  decide +kernel
def t20782 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20782_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,5,3,0] [7] [] t20782 = true := by
  decide +kernel
def t20781 : CertTree := (.conflictDup 4 6 8 10)
theorem t20781_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,0,3,7] [] [] t20781 = true := by
  decide +kernel
def t20780 : CertTree := (.conflictDup 4 6 7 9)
theorem t20780_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,7,3,0] [] [] t20780 = true := by
  decide +kernel
def t20779 : CertTree := (.conflictDup 2 4 5 7)
theorem t20779_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,5,0,3,0] [] [] t20779 = true := by
  decide +kernel
def t20778 : CertTree := (.conflictDup 1 3 5 7)
theorem t20778_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,5,0,3,0] [] [] t20778 = true := by
  decide +kernel
def t20777 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20777_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,0,3,0] [7] [] t20777 = true := by
  decide +kernel
def t20776 : CertTree := (.conflictDup 5 7 8 10)
theorem t20776_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,0,3,7] [] [] t20776 = true := by
  decide +kernel
def t20775 : CertTree := (.conflictDup 5 7 7 9)
theorem t20775_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,7,3,0] [] [] t20775 = true := by
  decide +kernel
def t20774 : CertTree := (.conflictDup 2 4 4 6)
theorem t20774_ok : checkTreeNode 11 72 8 [1,0,2,7,5,4,6,0,3,0] [] [] t20774 = true := by
  decide +kernel
def t20773 : CertTree := (.conflictDup 0 3 5 7)
theorem t20773_ok : checkTreeNode 11 72 8 [1,7,2,0,5,4,6,0,3,0] [] [] t20773 = true := by
  decide +kernel
def t20772 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20772_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,0,3,0] [7] [] t20772 = true := by
  decide +kernel
def t20771 : CertTree := (.branch false t42931 [(1,t42932),(4,t42933),(6,t42934),(7,t42935)])
theorem t20771_ok : checkTreeNode 11 72 8 [1,0,2,5,0,4,0,0,3,6] [] [] t20771 = true := by
  dsimp only [t20771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42931_ok,t42932_ok,t42933_ok,t42934_ok,t42935_ok]
  decide +kernel
def t7649 : CertTree := (.dual 10002 [(192,p 0x1544b1483122082),(289,p 0x1544b14830e1882),(192,p 0x1534b14830e1882),(1539,p 0xf34b14830e1882),(192,p 0xf2c910830e1882)] [])
theorem t7649_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,6,3,5] [] [] t7649 = true := by
  decide +kernel
def t7648 : CertTree := (.branch false t20828 [(1,t20829),(3,t20830),(4,t20831),(7,t20832)])
theorem t7648_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,4,0,3,5] [] [] t7648 = true := by
  dsimp only [t7648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20828_ok,t20829_ok,t20830_ok,t20831_ok,t20832_ok]
  decide +kernel
def t7647 : CertTree := (.branch false t20823 [(1,t20824),(3,t20825),(5,t20826),(7,t20827)])
theorem t7647_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,4,0,3,5] [] [] t7647 = true := by
  dsimp only [t7647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20823_ok,t20824_ok,t20825_ok,t20826_ok,t20827_ok]
  decide +kernel
def t7646 : CertTree := (.conflictDup 2 4 8 10)
theorem t7646_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,4,0,3,5] [] [] t7646 = true := by
  decide +kernel
def t7645 : CertTree := (.conflictDup 1 3 8 10)
theorem t7645_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,4,0,3,5] [] [] t7645 = true := by
  decide +kernel
def t7644 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t7644_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,0,3,5] [6] [] t7644 = true := by
  decide +kernel
def t7643 : CertTree := (.conflictDup 5 7 8 10)
theorem t7643_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,0,3,6] [] [] t7643 = true := by
  decide +kernel
def t7642 : CertTree := (.conflictDup 5 7 7 9)
theorem t7642_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,6,3,0] [] [] t7642 = true := by
  decide +kernel
def t7641 : CertTree := (.branch false t20818 [(1,t20819),(3,t20820),(7,t20821),(9,t20822)])
theorem t7641_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,4,0,3,0] [] [] t7641 = true := by
  dsimp only [t7641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20818_ok,t20819_ok,t20820_ok,t20821_ok,t20822_ok]
  decide +kernel
def t7640 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t7640_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,4,0,3,0] [] [] t7640 = true := by
  decide +kernel
def t7639 : CertTree := (.conflictDup 0 3 5 7)
theorem t7639_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,4,0,3,0] [] [] t7639 = true := by
  decide +kernel
def t7638 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7638_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,0,3,0] [6] [] t7638 = true := by
  decide +kernel
def t7637 : CertTree := (.branch false t20813 [(1,t20814),(3,t20815),(5,t20816),(7,t20817)])
theorem t7637_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,0,3,6] [] [] t7637 = true := by
  dsimp only [t7637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20813_ok,t20814_ok,t20815_ok,t20816_ok,t20817_ok]
  decide +kernel
def t7636 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7636_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,6,3,0] [] [] t7636 = true := by
  decide +kernel
def t7635 : CertTree := (.branch false t20808 [(1,t20809),(3,t20810),(7,t20811),(9,t20812)])
theorem t7635_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,4,0,3,0] [] [] t7635 = true := by
  dsimp only [t7635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20808_ok,t20809_ok,t20810_ok,t20811_ok,t20812_ok]
  decide +kernel
def t7634 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7634_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,4,0,3,0] [] [] t7634 = true := by
  decide +kernel
def t7633 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7633_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,4,0,3,0] [] [] t7633 = true := by
  decide +kernel
def t7632 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7632_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,0,3,0] [6] [] t7632 = true := by
  decide +kernel
def t7631 : CertTree := (.advance 2 4 t20807)
theorem t7631_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,0,3,6] [] [] t7631 = true := by
  dsimp only [t7631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20807_ok]
  decide +kernel
def t7630 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t7630_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,6,3,0] [] [] t7630 = true := by
  decide +kernel
def t7629 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t7629_ok : checkTreeNode 11 72 7 [1,0,2,5,0,6,4,0,3,0] [] [] t7629 = true := by
  decide +kernel
def t7628 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7628_ok : checkTreeNode 11 72 7 [1,0,2,5,6,0,4,0,3,0] [] [] t7628 = true := by
  decide +kernel
def t7627 : CertTree := (.conflictDup 0 2 2 4)
theorem t7627_ok : checkTreeNode 11 72 7 [1,6,2,5,0,0,4,0,3,0] [] [] t7627 = true := by
  decide +kernel
def t7626 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t7626_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,0,3,0] [6] [] t7626 = true := by
  decide +kernel
def t7625 : CertTree := (.branch false t20802 [(1,t20803),(3,t20804),(4,t20805),(6,t20806)])
theorem t7625_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,6,3,5] [] [] t7625 = true := by
  dsimp only [t7625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20802_ok,t20803_ok,t20804_ok,t20805_ok,t20806_ok]
  decide +kernel
def t7624 : CertTree := (.branch false t20797 [(1,t20798),(3,t20799),(4,t20800),(7,t20801)])
theorem t7624_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,0,3,5] [] [] t7624 = true := by
  dsimp only [t7624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20797_ok,t20798_ok,t20799_ok,t20800_ok,t20801_ok]
  decide +kernel
def t7623 : CertTree := (.branch false t20792 [(1,t20793),(3,t20794),(6,t20795),(7,t20796)])
theorem t7623_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,0,3,5] [] [] t7623 = true := by
  dsimp only [t7623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20792_ok,t20793_ok,t20794_ok,t20795_ok,t20796_ok]
  decide +kernel
def t7622 : CertTree := (.conflictDup 2 4 8 10)
theorem t7622_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,0,3,5] [] [] t7622 = true := by
  decide +kernel
def t7621 : CertTree := (.conflictDup 1 3 8 10)
theorem t7621_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,0,3,5] [] [] t7621 = true := by
  decide +kernel
def t7620 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t7620_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,0,3,5] [6] [] t7620 = true := by
  decide +kernel
def t7619 : CertTree := (.branch false t20787 [(1,t20788),(3,t20789),(4,t20790),(6,t20791)])
theorem t7619_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,5,3,6] [] [] t7619 = true := by
  dsimp only [t7619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20787_ok,t20788_ok,t20789_ok,t20790_ok,t20791_ok]
  decide +kernel
def t7618 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7618_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,5,3,0] [] [] t7618 = true := by
  decide +kernel
def t7617 : CertTree := (.branch false t20782 [(1,t20783),(3,t20784),(6,t20785),(9,t20786)])
theorem t7617_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,5,3,0] [] [] t7617 = true := by
  dsimp only [t7617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20782_ok,t20783_ok,t20784_ok,t20785_ok,t20786_ok]
  decide +kernel
def t7616 : CertTree := (.conflictDup 2 4 7 9)
theorem t7616_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,5,3,0] [] [] t7616 = true := by
  decide +kernel
def t7615 : CertTree := (.conflictDup 1 3 7 9)
theorem t7615_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,5,3,0] [] [] t7615 = true := by
  decide +kernel
def t7614 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t7614_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,5,3,0] [6] [] t7614 = true := by
  decide +kernel
def t7613 : CertTree := (.conflictDup 5 7 8 10)
theorem t7613_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,0,3,6] [] [] t7613 = true := by
  decide +kernel
def t7612 : CertTree := (.conflictDup 5 7 7 9)
theorem t7612_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,6,3,0] [] [] t7612 = true := by
  decide +kernel
def t7611 : CertTree := (.branch false t20777 [(1,t20778),(3,t20779),(7,t20780),(9,t20781)])
theorem t7611_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,5,0,3,0] [] [] t7611 = true := by
  dsimp only [t7611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20777_ok,t20778_ok,t20779_ok,t20780_ok,t20781_ok]
  decide +kernel
def t7610 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t7610_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,5,0,3,0] [] [] t7610 = true := by
  decide +kernel
def t7609 : CertTree := (.conflictDup 0 3 5 7)
theorem t7609_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,5,0,3,0] [] [] t7609 = true := by
  decide +kernel
def t7608 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t7608_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,0,3,0] [6] [] t7608 = true := by
  decide +kernel
def t7607 : CertTree := (.conflictDup 4 6 8 10)
theorem t7607_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,0,3,6] [] [] t7607 = true := by
  decide +kernel
def t7606 : CertTree := (.conflictDup 4 6 7 9)
theorem t7606_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,6,3,0] [] [] t7606 = true := by
  decide +kernel
def t7605 : CertTree := (.branch false t20772 [(1,t20773),(3,t20774),(7,t20775),(9,t20776)])
theorem t7605_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,6,0,3,0] [] [] t7605 = true := by
  dsimp only [t7605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20772_ok,t20773_ok,t20774_ok,t20775_ok,t20776_ok]
  decide +kernel
def t7604 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7604_ok : checkTreeNode 11 72 7 [1,0,2,6,5,4,0,0,3,0] [] [] t7604 = true := by
  decide +kernel
def t7603 : CertTree := (.conflictDup 0 3 4 6)
theorem t7603_ok : checkTreeNode 11 72 7 [1,6,2,0,5,4,0,0,3,0] [] [] t7603 = true := by
  decide +kernel
def t7602 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7602_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,0,3,0] [6] [] t7602 = true := by
  decide +kernel
def t7601 : CertTree := (.advance 2 4 t20771)
theorem t7601_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,0,3,6] [] [] t7601 = true := by
  dsimp only [t7601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20771_ok]
  decide +kernel
def t7600 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t7600_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,6,3,0] [] [] t7600 = true := by
  decide +kernel
def t7599 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t7599_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,6,0,3,0] [] [] t7599 = true := by
  decide +kernel
def t7598 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7598_ok : checkTreeNode 11 72 7 [1,0,2,5,6,4,0,0,3,0] [] [] t7598 = true := by
  decide +kernel
def t7597 : CertTree := (.conflictDup 0 2 2 4)
theorem t7597_ok : checkTreeNode 11 72 7 [1,6,2,5,0,4,0,0,3,0] [] [] t7597 = true := by
  decide +kernel
def t7596 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t7596_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,0,3,0] [6] [] t7596 = true := by
  decide +kernel
def t2199 : CertTree := (.branch false t7644 [(1,t7645),(3,t7646),(4,t7647),(5,t7648),(7,t7649)])
theorem t2199_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,0,3,5] [] [] t2199 = true := by
  dsimp only [t2199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7644_ok,t7645_ok,t7646_ok,t7647_ok,t7648_ok,t7649_ok]
  decide +kernel
def t2198 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t2198_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,5,3,0] [] [] t2198 = true := by
  decide +kernel
def t2197 : CertTree := (.branch false t7638 [(1,t7639),(3,t7640),(4,t7641),(7,t7642),(9,t7643)])
theorem t2197_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,4,0,3,0] [] [] t2197 = true := by
  dsimp only [t2197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7638_ok,t7639_ok,t7640_ok,t7641_ok,t7642_ok,t7643_ok]
  decide +kernel
def t2196 : CertTree := (.branch false t7632 [(1,t7633),(3,t7634),(5,t7635),(7,t7636),(9,t7637)])
theorem t2196_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,4,0,3,0] [] [] t2196 = true := by
  dsimp only [t2196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7632_ok,t7633_ok,t7634_ok,t7635_ok,t7636_ok,t7637_ok]
  decide +kernel
def t2195 : CertTree := (.branch false t7626 [(1,t7627),(4,t7628),(5,t7629),(7,t7630),(9,t7631)])
theorem t2195_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,4,0,3,0] [] [] t2195 = true := by
  dsimp only [t2195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7626_ok,t7627_ok,t7628_ok,t7629_ok,t7630_ok,t7631_ok]
  decide +kernel
def t2194 : CertTree := (.dual 9 [(1,p 0x2a529254941c79e58a41842082102),(1,p 0x2a529225081e6922106),(1,p 0xa94a4894206962108),(1,p 0x1529491a294a)] [])
theorem t2194_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,4,0,3,0] [] [] t2194 = true := by
  decide +kernel
def t2193 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t2193_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,0,3,0] [5] [] t2193 = true := by
  decide +kernel
def t2192 : CertTree := (.branch false t7620 [(1,t7621),(3,t7622),(4,t7623),(6,t7624),(7,t7625)])
theorem t2192_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,0,3,5] [] [] t2192 = true := by
  dsimp only [t2192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7620_ok,t7621_ok,t7622_ok,t7623_ok,t7624_ok,t7625_ok]
  decide +kernel
def t2191 : CertTree := (.branch false t7614 [(1,t7615),(3,t7616),(4,t7617),(6,t7618),(9,t7619)])
theorem t2191_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,5,3,0] [] [] t2191 = true := by
  dsimp only [t2191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7614_ok,t7615_ok,t7616_ok,t7617_ok,t7618_ok,t7619_ok]
  decide +kernel
def t2190 : CertTree := (.branch false t7608 [(1,t7609),(3,t7610),(4,t7611),(7,t7612),(9,t7613)])
theorem t2190_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,5,0,3,0] [] [] t2190 = true := by
  dsimp only [t2190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7608_ok,t7609_ok,t7610_ok,t7611_ok,t7612_ok,t7613_ok]
  decide +kernel
def t2189 : CertTree := (.branch false t7602 [(1,t7603),(3,t7604),(6,t7605),(7,t7606),(9,t7607)])
theorem t2189_ok : checkTreeNode 11 72 6 [1,0,2,0,5,4,0,0,3,0] [] [] t2189 = true := by
  dsimp only [t2189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7602_ok,t7603_ok,t7604_ok,t7605_ok,t7606_ok,t7607_ok]
  decide +kernel
def t2188 : CertTree := (.branch false t7596 [(1,t7597),(4,t7598),(6,t7599),(7,t7600),(9,t7601)])
theorem t2188_ok : checkTreeNode 11 72 6 [1,0,2,5,0,4,0,0,3,0] [] [] t2188 = true := by
  dsimp only [t2188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7596_ok,t7597_ok,t7598_ok,t7599_ok,t7600_ok,t7601_ok]
  decide +kernel
def t2187 : CertTree := (.dual 9 [(1,p 0x2a52925531ce61e58a41842082102),(1,p 0xa94a4933c73986922106),(1,p 0xa94a4931ce7162108),(1,p 0xa94a48739c294a)] [])
theorem t2187_ok : checkTreeNode 11 72 6 [1,5,2,0,0,4,0,0,3,0] [] [] t2187 = true := by
  decide +kernel
def t2186 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2186_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,0,3,0] [5] [] t2186 = true := by
  decide +kernel
def t437 : CertTree := (.branch false t2193 [(1,t2194),(3,t2195),(4,t2196),(5,t2197),(7,t2198),(9,t2199)])
theorem t437_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,4,0,3,0] [] [] t437 = true := by
  dsimp only [t437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2193_ok,t2194_ok,t2195_ok,t2196_ok,t2197_ok,t2198_ok,t2199_ok]
  decide +kernel
def t436 : CertTree := (.branch false t2186 [(1,t2187),(3,t2188),(4,t2189),(6,t2190),(7,t2191),(9,t2192)])
theorem t436_ok : checkTreeNode 11 72 5 [1,0,2,0,0,4,0,0,3,0] [] [] t436 = true := by
  dsimp only [t436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2186_ok,t2187_ok,t2188_ok,t2189_ok,t2190_ok,t2191_ok,t2192_ok]
  decide +kernel
end Pure11L72
