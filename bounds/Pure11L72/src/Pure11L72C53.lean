import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228507 : CertTree := (.conflictDup 4 7 7 10)
theorem t228507_ok : checkTreeNode 11 72 17 [1,11,2,6,15,3,7,16,5,4] [] [] t228507 = true := by
  decide +kernel
def t228506 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228506_ok : checkTreeNode 11 72 17 [1,11,2,6,15,3,7,0,5,4] [16] [] t228506 = true := by
  decide +kernel
def t228505 : CertTree := (.conflictDup 3 5 7 9)
theorem t228505_ok : checkTreeNode 11 72 17 [1,11,2,7,15,3,5,16,6,4] [] [] t228505 = true := by
  decide +kernel
def t228504 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228504_ok : checkTreeNode 11 72 17 [1,11,2,7,15,3,5,0,6,4] [16] [] t228504 = true := by
  decide +kernel
def t225911 : CertTree := (.conflictDup 0 4 7 9)
theorem t225911_ok : checkTreeNode 11 72 16 [1,11,2,6,0,3,7,15,5,4] [] [] t225911 = true := by
  decide +kernel
def t225910 : CertTree := (.branch false t228506 [(7,t228507)])
theorem t225910_ok : checkTreeNode 11 72 16 [1,11,2,6,15,3,7,0,5,4] [] [] t225910 = true := by
  dsimp only [t225910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228506_ok,t228507_ok]
  decide +kernel
def t225909 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t225909_ok : checkTreeNode 11 72 16 [1,11,2,6,0,3,7,0,5,4] [15] [] t225909 = true := by
  decide +kernel
def t225908 : CertTree := (.conflictDup 0 4 7 9)
theorem t225908_ok : checkTreeNode 11 72 16 [1,11,2,7,0,3,5,15,6,4] [] [] t225908 = true := by
  decide +kernel
def t225907 : CertTree := (.branch false t228504 [(7,t228505)])
theorem t225907_ok : checkTreeNode 11 72 16 [1,11,2,7,15,3,5,0,6,4] [] [] t225907 = true := by
  dsimp only [t225907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228504_ok,t228505_ok]
  decide +kernel
def t225906 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225906_ok : checkTreeNode 11 72 16 [1,11,2,7,0,3,5,0,6,4] [15] [] t225906 = true := by
  decide +kernel
def t220507 : CertTree := (.branch false t225909 [(4,t225910),(7,t225911)])
theorem t220507_ok : checkTreeNode 11 72 15 [1,11,2,6,0,3,7,0,5,4] [] [] t220507 = true := by
  dsimp only [t220507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225909_ok,t225910_ok,t225911_ok]
  decide +kernel
def t220506 : CertTree := (.branch false t225906 [(4,t225907),(7,t225908)])
theorem t220506_ok : checkTreeNode 11 72 15 [1,11,2,7,0,3,5,0,6,4] [] [] t220506 = true := by
  dsimp only [t220506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225906_ok,t225907_ok,t225908_ok]
  decide +kernel
def t208092 : CertTree := (.advance 0 3 t220507)
theorem t208092_ok : checkTreeNode 11 72 14 [1,11,2,6,0,3,7,0,5,4] [] [] t208092 = true := by
  dsimp only [t208092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220507_ok]
  decide +kernel
def t208091 : CertTree := (.advance 0 3 t220506)
theorem t208091_ok : checkTreeNode 11 72 14 [1,11,2,7,0,3,5,0,6,4] [] [] t208091 = true := by
  dsimp only [t208091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220506_ok]
  decide +kernel
def t184675 : CertTree := (.conflictDup 2 5 7 10)
theorem t184675_ok : checkTreeNode 11 72 13 [1,0,2,6,12,3,7,11,5,4] [] [] t184675 = true := by
  decide +kernel
def t184674 : CertTree := (.conflictDup 1 4 7 10)
theorem t184674_ok : checkTreeNode 11 72 13 [1,12,2,6,0,3,7,11,5,4] [] [] t184674 = true := by
  decide +kernel
def t184673 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184673_ok : checkTreeNode 11 72 13 [1,0,2,6,0,3,7,11,5,4] [12] [] t184673 = true := by
  decide +kernel
def t184672 : CertTree := (.advance 1 3 t208092)
theorem t184672_ok : checkTreeNode 11 72 13 [1,11,2,6,0,3,7,0,5,4] [] [] t184672 = true := by
  dsimp only [t184672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208092_ok]
  decide +kernel
def t184671 : CertTree := (.dual 5 [(1,p 0x24420c2104),(1,p 0x122106)] [])
theorem t184671_ok : checkTreeNode 11 72 13 [1,6,2,0,11,3,10,5,12,4] [] [] t184671 = true := by
  decide +kernel
def t184670 : CertTree := (.conflictDup 2 4 4 6)
theorem t184670_ok : checkTreeNode 11 72 13 [1,6,2,12,11,3,10,5,0,4] [] [] t184670 = true := by
  decide +kernel
def t184669 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184669_ok : checkTreeNode 11 72 13 [1,6,2,0,11,3,10,5,0,4] [12] [] t184669 = true := by
  decide +kernel
def t184668 : CertTree := (.conflictDup 5 7 8 10)
theorem t184668_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,12,5,11,4] [] [] t184668 = true := by
  decide +kernel
def t184667 : CertTree := (.conflictDup 1 4 7 10)
theorem t184667_ok : checkTreeNode 11 72 13 [1,6,2,12,10,3,0,5,11,4] [] [] t184667 = true := by
  decide +kernel
def t184666 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t184666_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,0,5,11,4] [12] [] t184666 = true := by
  decide +kernel
def t184665 : CertTree := (.conflictDup 6 8 8 10)
theorem t184665_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,11,5,12,4] [] [] t184665 = true := by
  decide +kernel
def t184664 : CertTree := (.conflictDup 2 4 5 7)
theorem t184664_ok : checkTreeNode 11 72 13 [1,6,2,12,10,3,11,5,0,4] [] [] t184664 = true := by
  decide +kernel
def t184663 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184663_ok : checkTreeNode 11 72 13 [1,6,2,0,10,3,11,5,0,4] [12] [] t184663 = true := by
  decide +kernel
def t184662 : CertTree := (.advance 1 3 t208091)
theorem t184662_ok : checkTreeNode 11 72 13 [1,11,2,7,0,3,5,0,6,4] [] [] t184662 = true := by
  dsimp only [t184662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208091_ok]
  decide +kernel
def t152641 : CertTree := (.branch false t184673 [(1,t184674),(4,t184675)])
theorem t152641_ok : checkTreeNode 11 72 12 [1,0,2,6,0,3,7,11,5,4] [] [] t152641 = true := by
  dsimp only [t152641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184673_ok,t184674_ok,t184675_ok]
  decide +kernel
def t152640 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152640_ok : checkTreeNode 11 72 12 [1,0,2,6,11,3,7,0,5,4] [] [] t152640 = true := by
  decide +kernel
def t152639 : CertTree := (.advance 0 2 t184672)
theorem t152639_ok : checkTreeNode 11 72 12 [1,11,2,6,0,3,7,0,5,4] [] [] t152639 = true := by
  dsimp only [t152639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184672_ok]
  decide +kernel
def t152638 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152638_ok : checkTreeNode 11 72 12 [1,0,2,6,0,3,7,0,5,4] [11] [] t152638 = true := by
  decide +kernel
def t152637 : CertTree := (.conflictDup 5 7 8 10)
theorem t152637_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,11,5,10,4] [] [] t152637 = true := by
  decide +kernel
def t152636 : CertTree := (.conflictDup 4 6 8 10)
theorem t152636_ok : checkTreeNode 11 72 12 [1,6,2,0,11,3,0,5,10,4] [] [] t152636 = true := by
  decide +kernel
def t152635 : CertTree := (.conflictDup 1 4 7 10)
theorem t152635_ok : checkTreeNode 11 72 12 [1,6,2,11,0,3,0,5,10,4] [] [] t152635 = true := by
  decide +kernel
def t152634 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t152634_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,0,5,10,4] [11] [] t152634 = true := by
  decide +kernel
def t152633 : CertTree := (.conflictDup 6 8 8 10)
theorem t152633_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,10,5,11,4] [] [] t152633 = true := by
  decide +kernel
def t152632 : CertTree := (.branch false t184669 [(3,t184670),(8,t184671)])
theorem t152632_ok : checkTreeNode 11 72 12 [1,6,2,0,11,3,10,5,0,4] [] [] t152632 = true := by
  dsimp only [t152632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184669_ok,t184670_ok,t184671_ok]
  decide +kernel
def t152631 : CertTree := (.conflictDup 2 4 5 7)
theorem t152631_ok : checkTreeNode 11 72 12 [1,6,2,11,0,3,10,5,0,4] [] [] t152631 = true := by
  decide +kernel
def t152630 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152630_ok : checkTreeNode 11 72 12 [1,6,2,0,0,3,10,5,0,4] [11] [] t152630 = true := by
  decide +kernel
def t152629 : CertTree := (.branch false t184666 [(3,t184667),(6,t184668)])
theorem t152629_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,0,5,11,4] [] [] t152629 = true := by
  dsimp only [t152629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184666_ok,t184667_ok,t184668_ok]
  decide +kernel
def t152628 : CertTree := (.branch false t184663 [(3,t184664),(8,t184665)])
theorem t152628_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,11,5,0,4] [] [] t152628 = true := by
  dsimp only [t152628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184663_ok,t184664_ok,t184665_ok]
  decide +kernel
def t152627 : CertTree := (.conflictDup 2 4 4 6)
theorem t152627_ok : checkTreeNode 11 72 12 [1,6,2,11,10,3,0,5,0,4] [] [] t152627 = true := by
  decide +kernel
def t152626 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152626_ok : checkTreeNode 11 72 12 [1,6,2,0,10,3,0,5,0,4] [11] [] t152626 = true := by
  decide +kernel
def t152625 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t152625_ok : checkTreeNode 11 72 12 [1,0,2,7,0,3,5,11,6,4] [] [] t152625 = true := by
  decide +kernel
def t152624 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152624_ok : checkTreeNode 11 72 12 [1,0,2,7,11,3,5,0,6,4] [] [] t152624 = true := by
  decide +kernel
def t152623 : CertTree := (.advance 0 2 t184662)
theorem t152623_ok : checkTreeNode 11 72 12 [1,11,2,7,0,3,5,0,6,4] [] [] t152623 = true := by
  dsimp only [t152623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184662_ok]
  decide +kernel
def t152622 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152622_ok : checkTreeNode 11 72 12 [1,0,2,7,0,3,5,0,6,4] [11] [] t152622 = true := by
  decide +kernel
def t114519 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114519_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,10,7,5,4] [] [] t114519 = true := by
  decide +kernel
def t114518 : CertTree := (.conflictDup 3 5 7 10)
theorem t114518_ok : checkTreeNode 11 72 11 [1,0,2,6,10,3,0,7,5,4] [] [] t114518 = true := by
  decide +kernel
def t114517 : CertTree := (.conflictDup 1 3 7 9)
theorem t114517_ok : checkTreeNode 11 72 11 [1,10,2,6,0,3,0,7,5,4] [] [] t114517 = true := by
  decide +kernel
def t114516 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114516_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,0,7,5,4] [10] [] t114516 = true := by
  decide +kernel
def t114515 : CertTree := (.branch false t152638 [(1,t152639),(4,t152640),(7,t152641)])
theorem t114515_ok : checkTreeNode 11 72 11 [1,0,2,6,0,3,7,0,5,4] [] [] t114515 = true := by
  dsimp only [t114515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152638_ok,t152639_ok,t152640_ok,t152641_ok]
  decide +kernel
def t114514 : CertTree := (.branch false t152634 [(3,t152635),(4,t152636),(6,t152637)])
theorem t114514_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,0,5,10,4] [] [] t114514 = true := by
  dsimp only [t114514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152634_ok,t152635_ok,t152636_ok,t152637_ok]
  decide +kernel
def t114513 : CertTree := (.branch false t152630 [(3,t152631),(4,t152632),(8,t152633)])
theorem t114513_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,10,5,0,4] [] [] t114513 = true := by
  dsimp only [t114513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152630_ok,t152631_ok,t152632_ok,t152633_ok]
  decide +kernel
def t114512 : CertTree := (.branch false t152626 [(3,t152627),(6,t152628),(8,t152629)])
theorem t114512_ok : checkTreeNode 11 72 11 [1,6,2,0,10,3,0,5,0,4] [] [] t114512 = true := by
  dsimp only [t114512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152626_ok,t152627_ok,t152628_ok,t152629_ok]
  decide +kernel
def t114511 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t114511_ok : checkTreeNode 11 72 11 [1,6,2,10,0,3,0,5,0,4] [] [] t114511 = true := by
  decide +kernel
def t114510 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t114510_ok : checkTreeNode 11 72 11 [1,6,2,0,0,3,0,5,0,4] [10] [] t114510 = true := by
  decide +kernel
def t114509 : CertTree := (.branch false t152622 [(1,t152623),(4,t152624),(7,t152625)])
theorem t114509_ok : checkTreeNode 11 72 11 [1,0,2,7,0,3,5,0,6,4] [] [] t114509 = true := by
  dsimp only [t114509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152622_ok,t152623_ok,t152624_ok,t152625_ok]
  decide +kernel
def t114508 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t114508_ok : checkTreeNode 11 72 11 [1,0,2,0,6,3,5,10,7,4] [] [] t114508 = true := by
  decide +kernel
def t114507 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114507_ok : checkTreeNode 11 72 11 [1,0,2,10,6,3,5,0,7,4] [] [] t114507 = true := by
  decide +kernel
def t114506 : CertTree := (.conflictDup 0 2 8 10)
theorem t114506_ok : checkTreeNode 11 72 11 [1,10,2,0,6,3,5,0,7,4] [] [] t114506 = true := by
  decide +kernel
def t114505 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t114505_ok : checkTreeNode 11 72 11 [1,0,2,0,6,3,5,0,7,4] [10] [] t114505 = true := by
  decide +kernel
def t114504 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t114504_ok : checkTreeNode 11 72 11 [1,0,2,0,5,3,6,10,7,4] [] [] t114504 = true := by
  decide +kernel
def t114503 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114503_ok : checkTreeNode 11 72 11 [1,0,2,10,5,3,6,0,7,4] [] [] t114503 = true := by
  decide +kernel
def t114502 : CertTree := (.conflictDup 0 2 8 10)
theorem t114502_ok : checkTreeNode 11 72 11 [1,10,2,0,5,3,6,0,7,4] [] [] t114502 = true := by
  decide +kernel
def t114501 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t114501_ok : checkTreeNode 11 72 11 [1,0,2,0,5,3,6,0,7,4] [10] [] t114501 = true := by
  decide +kernel
def t114500 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114500_ok : checkTreeNode 11 72 11 [1,0,2,5,0,3,6,10,8,4] [] [] t114500 = true := by
  decide +kernel
def t114499 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t114499_ok : checkTreeNode 11 72 11 [1,0,2,5,10,3,6,0,8,4] [] [] t114499 = true := by
  decide +kernel
def t114498 : CertTree := (.conflictDup 1 3 8 10)
theorem t114498_ok : checkTreeNode 11 72 11 [1,10,2,5,0,3,6,0,8,4] [] [] t114498 = true := by
  decide +kernel
def t114497 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114497_ok : checkTreeNode 11 72 11 [1,0,2,5,0,3,6,0,8,4] [10] [] t114497 = true := by
  decide +kernel
def t75734 : CertTree := (.branch false t114516 [(1,t114517),(4,t114518),(6,t114519)])
theorem t75734_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,0,7,5,4] [] [] t75734 = true := by
  dsimp only [t75734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114516_ok,t114517_ok,t114518_ok,t114519_ok]
  decide +kernel
def t75733 : CertTree := (.advance 5 7 t114515)
theorem t75733_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,7,0,5,4] [] [] t75733 = true := by
  dsimp only [t75733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114515_ok]
  decide +kernel
def t75732 : CertTree := (.conflictDup 5 7 7 9)
theorem t75732_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,9,5,7,4] [] [] t75732 = true := by
  decide +kernel
def t75731 : CertTree := (.conflictDup 4 6 7 9)
theorem t75731_ok : checkTreeNode 11 72 10 [1,0,2,6,9,3,0,5,7,4] [] [] t75731 = true := by
  decide +kernel
def t75730 : CertTree := (.conflictDup 1 3 8 10)
theorem t75730_ok : checkTreeNode 11 72 10 [1,9,2,6,0,3,0,5,7,4] [] [] t75730 = true := by
  decide +kernel
def t75729 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75729_ok : checkTreeNode 11 72 10 [1,0,2,6,0,3,0,5,7,4] [9] [] t75729 = true := by
  decide +kernel
def t75728 : CertTree := (.branch false t114510 [(3,t114511),(4,t114512),(6,t114513),(8,t114514)])
theorem t75728_ok : checkTreeNode 11 72 10 [1,6,2,0,0,3,0,5,0,4] [] [] t75728 = true := by
  dsimp only [t75728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114510_ok,t114511_ok,t114512_ok,t114513_ok,t114514_ok]
  decide +kernel
def t75727 : CertTree := (.advance 8 10 t114509)
theorem t75727_ok : checkTreeNode 11 72 10 [1,0,2,7,0,3,5,0,6,4] [] [] t75727 = true := by
  dsimp only [t75727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114509_ok]
  decide +kernel
def t75726 : CertTree := (.branch false t114505 [(1,t114506),(3,t114507),(7,t114508)])
theorem t75726_ok : checkTreeNode 11 72 10 [1,0,2,0,6,3,5,0,7,4] [] [] t75726 = true := by
  dsimp only [t75726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114505_ok,t114506_ok,t114507_ok,t114508_ok]
  decide +kernel
def t75725 : CertTree := (.conflictDup 4 7 7 10)
theorem t75725_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,7,6,4] [] [] t75725 = true := by
  decide +kernel
def t75724 : CertTree := (.conflictDup 3 6 7 10)
theorem t75724_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,7,6,4] [] [] t75724 = true := by
  decide +kernel
def t75723 : CertTree := (.conflictDup 0 2 8 10)
theorem t75723_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,7,6,4] [] [] t75723 = true := by
  decide +kernel
def t75722 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75722_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,7,6,4] [9] [] t75722 = true := by
  decide +kernel
def t75721 : CertTree := (.conflictDup 4 7 7 10)
theorem t75721_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,9,6,7,4] [] [] t75721 = true := by
  decide +kernel
def t75720 : CertTree := (.conflictDup 2 4 8 10)
theorem t75720_ok : checkTreeNode 11 72 10 [1,0,2,9,5,3,0,6,7,4] [] [] t75720 = true := by
  decide +kernel
def t75719 : CertTree := (.conflictDup 1 3 8 10)
theorem t75719_ok : checkTreeNode 11 72 10 [1,9,2,0,5,3,0,6,7,4] [] [] t75719 = true := by
  decide +kernel
def t75718 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t75718_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,0,6,7,4] [9] [] t75718 = true := by
  decide +kernel
def t75717 : CertTree := (.branch false t114501 [(1,t114502),(3,t114503),(7,t114504)])
theorem t75717_ok : checkTreeNode 11 72 10 [1,0,2,0,5,3,6,0,7,4] [] [] t75717 = true := by
  dsimp only [t75717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114501_ok,t114502_ok,t114503_ok,t114504_ok]
  decide +kernel
def t75716 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75716_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,9,8,6,4] [] [] t75716 = true := by
  decide +kernel
def t75715 : CertTree := (.conflictDup 3 5 7 9)
theorem t75715_ok : checkTreeNode 11 72 10 [1,0,2,5,9,3,0,8,6,4] [] [] t75715 = true := by
  decide +kernel
def t75714 : CertTree := (.conflictDup 0 2 8 10)
theorem t75714_ok : checkTreeNode 11 72 10 [1,9,2,5,0,3,0,8,6,4] [] [] t75714 = true := by
  decide +kernel
def t75713 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75713_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,0,8,6,4] [9] [] t75713 = true := by
  decide +kernel
def t75712 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t75712_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,8,9,6,4] [] [] t75712 = true := by
  decide +kernel
def t75711 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75711_ok : checkTreeNode 11 72 10 [1,0,2,5,9,3,8,0,6,4] [] [] t75711 = true := by
  decide +kernel
def t75710 : CertTree := (.conflictDup 0 2 8 10)
theorem t75710_ok : checkTreeNode 11 72 10 [1,9,2,5,0,3,8,0,6,4] [] [] t75710 = true := by
  decide +kernel
def t75709 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75709_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,8,0,6,4] [9] [] t75709 = true := by
  decide +kernel
def t75708 : CertTree := (.conflictDup 5 7 8 10)
theorem t75708_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,9,6,8,4] [] [] t75708 = true := by
  decide +kernel
def t75707 : CertTree := (.conflictDup 4 6 8 10)
theorem t75707_ok : checkTreeNode 11 72 10 [1,0,2,5,9,3,0,6,8,4] [] [] t75707 = true := by
  decide +kernel
def t75706 : CertTree := (.conflictDup 0 3 8 10)
theorem t75706_ok : checkTreeNode 11 72 10 [1,9,2,5,0,3,0,6,8,4] [] [] t75706 = true := by
  decide +kernel
def t75705 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75705_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,0,6,8,4] [9] [] t75705 = true := by
  decide +kernel
def t75704 : CertTree := (.branch false t114497 [(1,t114498),(4,t114499),(7,t114500)])
theorem t75704_ok : checkTreeNode 11 72 10 [1,0,2,5,0,3,6,0,8,4] [] [] t75704 = true := by
  dsimp only [t75704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114497_ok,t114498_ok,t114499_ok,t114500_ok]
  decide +kernel
def t42795 : CertTree := (.conflictDup 5 7 7 9)
theorem t42795_ok : checkTreeNode 11 72 9 [1,0,2,0,7,3,8,6,5,4] [] [] t42795 = true := by
  decide +kernel
def t42794 : CertTree := (.conflictDup 3 5 7 10)
theorem t42794_ok : checkTreeNode 11 72 9 [1,0,2,8,7,3,0,6,5,4] [] [] t42794 = true := by
  decide +kernel
def t42793 : CertTree := (.conflictDup 0 2 8 10)
theorem t42793_ok : checkTreeNode 11 72 9 [1,8,2,0,7,3,0,6,5,4] [] [] t42793 = true := by
  decide +kernel
def t42792 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42792_ok : checkTreeNode 11 72 9 [1,0,2,0,7,3,0,6,5,4] [8] [] t42792 = true := by
  decide +kernel
def t42791 : CertTree := (.advance 8 10 t75734)
theorem t42791_ok : checkTreeNode 11 72 9 [1,0,2,6,0,3,0,7,5,4] [] [] t42791 = true := by
  dsimp only [t42791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75734_ok]
  decide +kernel
def t42790 : CertTree := (.advance 8 10 t75733)
theorem t42790_ok : checkTreeNode 11 72 9 [1,0,2,6,0,3,7,0,5,4] [] [] t42790 = true := by
  dsimp only [t42790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75733_ok]
  decide +kernel
def t42789 : CertTree := (.conflictDup 5 7 7 9)
theorem t42789_ok : checkTreeNode 11 72 9 [1,0,2,7,0,3,8,5,6,4] [] [] t42789 = true := by
  decide +kernel
def t42788 : CertTree := (.conflictDup 3 5 7 10)
theorem t42788_ok : checkTreeNode 11 72 9 [1,0,2,7,8,3,0,5,6,4] [] [] t42788 = true := by
  decide +kernel
def t42787 : CertTree := (.conflictDup 1 3 8 10)
theorem t42787_ok : checkTreeNode 11 72 9 [1,8,2,7,0,3,0,5,6,4] [] [] t42787 = true := by
  decide +kernel
def t42786 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42786_ok : checkTreeNode 11 72 9 [1,0,2,7,0,3,0,5,6,4] [8] [] t42786 = true := by
  decide +kernel
def t42785 : CertTree := (.conflictDup 5 7 8 10)
theorem t42785_ok : checkTreeNode 11 72 9 [1,0,2,0,6,3,8,5,7,4] [] [] t42785 = true := by
  decide +kernel
def t42784 : CertTree := (.conflictDup 2 5 7 10)
theorem t42784_ok : checkTreeNode 11 72 9 [1,0,2,8,6,3,0,5,7,4] [] [] t42784 = true := by
  decide +kernel
def t42783 : CertTree := (.conflictDup 0 3 8 10)
theorem t42783_ok : checkTreeNode 11 72 9 [1,8,2,0,6,3,0,5,7,4] [] [] t42783 = true := by
  decide +kernel
def t42782 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42782_ok : checkTreeNode 11 72 9 [1,0,2,0,6,3,0,5,7,4] [8] [] t42782 = true := by
  decide +kernel
def t42781 : CertTree := (.branch false t75729 [(1,t75730),(4,t75731),(6,t75732)])
theorem t42781_ok : checkTreeNode 11 72 9 [1,0,2,6,0,3,0,5,7,4] [] [] t42781 = true := by
  dsimp only [t42781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75729_ok,t75730_ok,t75731_ok,t75732_ok]
  decide +kernel
def t42780 : CertTree := (.advance 0 3 t75728)
theorem t42780_ok : checkTreeNode 11 72 9 [1,6,2,0,0,3,0,5,0,4] [] [] t42780 = true := by
  dsimp only [t42780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75728_ok]
  decide +kernel
def t42779 : CertTree := (.advance 2 4 t75727)
theorem t42779_ok : checkTreeNode 11 72 9 [1,0,2,7,0,3,5,0,6,4] [] [] t42779 = true := by
  dsimp only [t42779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75727_ok]
  decide +kernel
def t42778 : CertTree := (.advance 4 6 t75726)
theorem t42778_ok : checkTreeNode 11 72 9 [1,0,2,0,6,3,5,0,7,4] [] [] t42778 = true := by
  dsimp only [t42778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75726_ok]
  decide +kernel
def t42777 : CertTree := (.branch false t75722 [(1,t75723),(3,t75724),(6,t75725)])
theorem t42777_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,7,6,4] [] [] t42777 = true := by
  dsimp only [t42777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75722_ok,t75723_ok,t75724_ok,t75725_ok]
  decide +kernel
def t42776 : CertTree := (.branch false t75718 [(1,t75719),(3,t75720),(6,t75721)])
theorem t42776_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,0,6,7,4] [] [] t42776 = true := by
  dsimp only [t42776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75718_ok,t75719_ok,t75720_ok,t75721_ok]
  decide +kernel
def t42775 : CertTree := (.advance 5 7 t75717)
theorem t42775_ok : checkTreeNode 11 72 9 [1,0,2,0,5,3,6,0,7,4] [] [] t42775 = true := by
  dsimp only [t42775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75717_ok]
  decide +kernel
def t42774 : CertTree := (.branch false t75713 [(1,t75714),(4,t75715),(6,t75716)])
theorem t42774_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,8,6,4] [] [] t42774 = true := by
  dsimp only [t42774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75713_ok,t75714_ok,t75715_ok,t75716_ok]
  decide +kernel
def t42773 : CertTree := (.branch false t75709 [(1,t75710),(4,t75711),(7,t75712)])
theorem t42773_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,8,0,6,4] [] [] t42773 = true := by
  dsimp only [t42773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75709_ok,t75710_ok,t75711_ok,t75712_ok]
  decide +kernel
def t42772 : CertTree := (.dual 9998 [(833,p 0x2aa92730839439c81ce31a3082),(417,p 0x54f1ce60e1882)] [])
theorem t42772_ok : checkTreeNode 11 72 9 [1,0,2,5,8,3,0,0,6,4] [] [] t42772 = true := by
  decide +kernel
def t42771 : CertTree := (.conflictDup 1 3 8 10)
theorem t42771_ok : checkTreeNode 11 72 9 [1,8,2,5,0,3,0,0,6,4] [] [] t42771 = true := by
  decide +kernel
def t42770 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t42770_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,0,6,4] [8] [] t42770 = true := by
  decide +kernel
def t42769 : CertTree := (.branch false t75705 [(1,t75706),(4,t75707),(6,t75708)])
theorem t42769_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,6,8,4] [] [] t42769 = true := by
  dsimp only [t42769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75705_ok,t75706_ok,t75707_ok,t75708_ok]
  decide +kernel
def t42768 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t42768_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,8,6,0,4] [] [] t42768 = true := by
  decide +kernel
def t42767 : CertTree := (.dual 10002 [(53,p 0x54a4a0a92730739439c81ce31a3082),(1210,p 0x1529282a41cc1ce5122082),(53,p 0x1529282641cc1ce5122082),(263,p 0xa94940f1ce6122082),(158,p 0x52521ce70a1082),(316,p 0x4a52)] [])
theorem t42767_ok : checkTreeNode 11 72 9 [1,0,2,5,8,3,0,6,0,4] [] [] t42767 = true := by
  decide +kernel
def t42766 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t42766_ok : checkTreeNode 11 72 9 [1,8,2,5,0,3,0,6,0,4] [] [] t42766 = true := by
  decide +kernel
def t42765 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t42765_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,0,6,0,4] [8] [] t42765 = true := by
  decide +kernel
def t42764 : CertTree := (.advance 5 7 t75704)
theorem t42764_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,6,0,8,4] [] [] t42764 = true := by
  dsimp only [t42764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75704_ok]
  decide +kernel
def t42763 : CertTree := (.dual 10002 [(1167,p 0x54a4a0524e25261e314818a3122082),(166,p 0x2a525025271e314818a3122082),(334,p 0x2a4a5018a5122082)] [])
theorem t42763_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,6,8,0,4] [] [] t42763 = true := by
  decide +kernel
def t42762 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t42762_ok : checkTreeNode 11 72 9 [1,0,2,5,8,3,6,0,0,4] [] [] t42762 = true := by
  decide +kernel
def t42761 : CertTree := (.conflictDup 0 2 5 7)
theorem t42761_ok : checkTreeNode 11 72 9 [1,8,2,5,0,3,6,0,0,4] [] [] t42761 = true := by
  decide +kernel
def t42760 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t42760_ok : checkTreeNode 11 72 9 [1,0,2,5,0,3,6,0,0,4] [8] [] t42760 = true := by
  decide +kernel
def t20535 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t20535_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,6,5,4] [] [] t20535 = true := by
  decide +kernel
def t20534 : CertTree := (.branch false t42792 [(1,t42793),(3,t42794),(6,t42795)])
theorem t20534_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,6,5,4] [] [] t20534 = true := by
  dsimp only [t20534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42792_ok,t42793_ok,t42794_ok,t42795_ok]
  decide +kernel
def t20533 : CertTree := (.conflictDup 2 4 8 10)
theorem t20533_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,6,5,4] [] [] t20533 = true := by
  decide +kernel
def t20532 : CertTree := (.conflictDup 1 3 8 10)
theorem t20532_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,6,5,4] [] [] t20532 = true := by
  decide +kernel
def t20531 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20531_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,6,5,4] [7] [] t20531 = true := by
  decide +kernel
def t20530 : CertTree := (.advance 2 4 t42791)
theorem t20530_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,7,5,4] [] [] t20530 = true := by
  dsimp only [t20530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42791_ok]
  decide +kernel
def t20529 : CertTree := (.advance 2 4 t42790)
theorem t20529_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,7,0,5,4] [] [] t20529 = true := by
  dsimp only [t20529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42790_ok]
  decide +kernel
def t20528 : CertTree := (.dual 10003 [(185,p 0x2aa94730839439c81ce31a3082),(371,p 0x1554a39841ca1ce4162882),(185,p 0x1554939841ca1ce4162882),(926,p 0x54f1ce60e1882)] [])
theorem t20528_ok : checkTreeNode 11 72 8 [1,0,2,6,7,3,0,0,5,4] [] [] t20528 = true := by
  decide +kernel
def t20527 : CertTree := (.conflictDup 1 3 8 10)
theorem t20527_ok : checkTreeNode 11 72 8 [1,7,2,6,0,3,0,0,5,4] [] [] t20527 = true := by
  decide +kernel
def t20526 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t20526_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,0,5,4] [7] [] t20526 = true := by
  decide +kernel
def t20525 : CertTree := (.conflictDup 5 7 8 10)
theorem t20525_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,7,5,6,4] [] [] t20525 = true := by
  decide +kernel
def t20524 : CertTree := (.conflictDup 4 6 8 10)
theorem t20524_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,0,5,6,4] [] [] t20524 = true := by
  decide +kernel
def t20523 : CertTree := (.branch false t42786 [(1,t42787),(4,t42788),(6,t42789)])
theorem t20523_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,0,5,6,4] [] [] t20523 = true := by
  dsimp only [t20523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42786_ok,t42787_ok,t42788_ok,t42789_ok]
  decide +kernel
def t20522 : CertTree := (.conflictDup 0 3 8 10)
theorem t20522_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,0,5,6,4] [] [] t20522 = true := by
  decide +kernel
def t20521 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20521_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,0,5,6,4] [7] [] t20521 = true := by
  decide +kernel
def t20520 : CertTree := (.branch false t42782 [(1,t42783),(3,t42784),(6,t42785)])
theorem t20520_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,0,5,7,4] [] [] t20520 = true := by
  dsimp only [t20520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42782_ok,t42783_ok,t42784_ok,t42785_ok]
  decide +kernel
def t20519 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20519_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,7,5,0,4] [] [] t20519 = true := by
  decide +kernel
def t20518 : CertTree := (.conflictDup 2 4 4 6)
theorem t20518_ok : checkTreeNode 11 72 8 [1,0,2,7,6,3,0,5,0,4] [] [] t20518 = true := by
  decide +kernel
def t20517 : CertTree := (.conflictDup 1 3 4 6)
theorem t20517_ok : checkTreeNode 11 72 8 [1,7,2,0,6,3,0,5,0,4] [] [] t20517 = true := by
  decide +kernel
def t20516 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20516_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,0,5,0,4] [7] [] t20516 = true := by
  decide +kernel
def t20515 : CertTree := (.advance 2 4 t42781)
theorem t20515_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,5,7,4] [] [] t20515 = true := by
  dsimp only [t20515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42781_ok]
  decide +kernel
def t20514 : CertTree := (.dual 10000 [(135,p 0x54a4a0524e292622394818a3162882),(1216,p 0x54a4a0524e25261e314818a3122082),(406,p 0x25290e1882)] [])
theorem t20514_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,7,5,0,4] [] [] t20514 = true := by
  decide +kernel
def t20513 : CertTree := (.dual 20 [(2,p 0x2a525054839841ca1ce4162882),(1,p 0x2a525020e70e1882),(4,p 0x4a52)] [])
theorem t20513_ok : checkTreeNode 11 72 8 [1,0,2,6,7,3,0,5,0,4] [] [] t20513 = true := by
  decide +kernel
def t20512 : CertTree := (.conflictDup 0 2 2 4)
theorem t20512_ok : checkTreeNode 11 72 8 [1,7,2,6,0,3,0,5,0,4] [] [] t20512 = true := by
  decide +kernel
def t20511 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20511_ok : checkTreeNode 11 72 8 [1,0,2,6,0,3,0,5,0,4] [7] [] t20511 = true := by
  decide +kernel
def t20510 : CertTree := (.advance 1 3 t42780)
theorem t20510_ok : checkTreeNode 11 72 8 [1,6,2,0,0,3,0,5,0,4] [] [] t20510 = true := by
  dsimp only [t20510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42780_ok]
  decide +kernel
def t20509 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t20509_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,5,7,6,4] [] [] t20509 = true := by
  decide +kernel
def t20508 : CertTree := (.conflictDup 4 6 8 10)
theorem t20508_ok : checkTreeNode 11 72 8 [1,0,2,0,7,3,5,0,6,4] [] [] t20508 = true := by
  decide +kernel
def t20507 : CertTree := (.advance 5 7 t42779)
theorem t20507_ok : checkTreeNode 11 72 8 [1,0,2,7,0,3,5,0,6,4] [] [] t20507 = true := by
  dsimp only [t20507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42779_ok]
  decide +kernel
def t20506 : CertTree := (.conflictDup 0 3 8 10)
theorem t20506_ok : checkTreeNode 11 72 8 [1,7,2,0,0,3,5,0,6,4] [] [] t20506 = true := by
  decide +kernel
def t20505 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t20505_ok : checkTreeNode 11 72 8 [1,0,2,0,0,3,5,0,6,4] [7] [] t20505 = true := by
  decide +kernel
def t20504 : CertTree := (.advance 5 7 t42778)
theorem t20504_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,5,0,7,4] [] [] t20504 = true := by
  dsimp only [t20504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42778_ok]
  decide +kernel
def t20503 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20503_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,5,7,0,4] [] [] t20503 = true := by
  decide +kernel
def t20502 : CertTree := (.conflictDup 2 4 4 6)
theorem t20502_ok : checkTreeNode 11 72 8 [1,0,2,7,6,3,5,0,0,4] [] [] t20502 = true := by
  decide +kernel
def t20501 : CertTree := (.conflictDup 0 2 5 7)
theorem t20501_ok : checkTreeNode 11 72 8 [1,7,2,0,6,3,5,0,0,4] [] [] t20501 = true := by
  decide +kernel
def t20500 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20500_ok : checkTreeNode 11 72 8 [1,0,2,0,6,3,5,0,0,4] [7] [] t20500 = true := by
  decide +kernel
def t20499 : CertTree := (.advance 4 6 t42777)
theorem t20499_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,7,6,4] [] [] t20499 = true := by
  dsimp only [t20499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42777_ok]
  decide +kernel
def t20498 : CertTree := (.conflictDup 5 7 8 10)
theorem t20498_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,0,6,4] [] [] t20498 = true := by
  decide +kernel
def t20497 : CertTree := (.dual 10000 [(714,p 0x2aa94730a39439c81ce31a3082),(715,p 0x25080e1882)] [])
theorem t20497_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,0,6,4] [] [] t20497 = true := by
  decide +kernel
def t20496 : CertTree := (.conflictDup 0 3 8 10)
theorem t20496_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,0,6,4] [] [] t20496 = true := by
  decide +kernel
def t20495 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20495_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,0,6,4] [7] [] t20495 = true := by
  decide +kernel
def t20494 : CertTree := (.advance 4 6 t42776)
theorem t20494_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,6,7,4] [] [] t20494 = true := by
  dsimp only [t20494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42776_ok]
  decide +kernel
def t20493 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20493_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,7,6,0,4] [] [] t20493 = true := by
  decide +kernel
def t20492 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t20492_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,0,6,0,4] [] [] t20492 = true := by
  decide +kernel
def t20491 : CertTree := (.conflictDup 0 2 4 6)
theorem t20491_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,0,6,0,4] [] [] t20491 = true := by
  decide +kernel
def t20490 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20490_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,0,6,0,4] [7] [] t20490 = true := by
  decide +kernel
def t20489 : CertTree := (.advance 4 6 t42775)
theorem t20489_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,6,0,7,4] [] [] t20489 = true := by
  dsimp only [t20489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42775_ok]
  decide +kernel
def t20488 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20488_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,6,7,0,4] [] [] t20488 = true := by
  decide +kernel
def t20487 : CertTree := (.conflictDup 2 4 5 7)
theorem t20487_ok : checkTreeNode 11 72 8 [1,0,2,7,5,3,6,0,0,4] [] [] t20487 = true := by
  decide +kernel
def t20486 : CertTree := (.conflictDup 1 3 5 7)
theorem t20486_ok : checkTreeNode 11 72 8 [1,7,2,0,5,3,6,0,0,4] [] [] t20486 = true := by
  decide +kernel
def t20485 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20485_ok : checkTreeNode 11 72 8 [1,0,2,0,5,3,6,0,0,4] [7] [] t20485 = true := by
  decide +kernel
def t20484 : CertTree := (.branch false t42770 [(1,t42771),(4,t42772),(6,t42773),(7,t42774)])
theorem t20484_ok : checkTreeNode 11 72 8 [1,0,2,5,0,3,0,0,6,4] [] [] t20484 = true := by
  dsimp only [t20484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42770_ok,t42771_ok,t42772_ok,t42773_ok,t42774_ok]
  decide +kernel
def t20483 : CertTree := (.branch false t42765 [(1,t42766),(4,t42767),(6,t42768),(8,t42769)])
theorem t20483_ok : checkTreeNode 11 72 8 [1,0,2,5,0,3,0,6,0,4] [] [] t20483 = true := by
  dsimp only [t20483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42765_ok,t42766_ok,t42767_ok,t42768_ok,t42769_ok]
  decide +kernel
def t20482 : CertTree := (.branch false t42760 [(1,t42761),(4,t42762),(7,t42763),(8,t42764)])
theorem t20482_ok : checkTreeNode 11 72 8 [1,0,2,5,0,3,6,0,0,4] [] [] t20482 = true := by
  dsimp only [t20482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42760_ok,t42761_ok,t42762_ok,t42763_ok,t42764_ok]
  decide +kernel
def t7424 : CertTree := (.branch false t20531 [(1,t20532),(3,t20533),(4,t20534),(6,t20535)])
theorem t7424_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,6,5,4] [] [] t7424 = true := by
  dsimp only [t7424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20531_ok,t20532_ok,t20533_ok,t20534_ok,t20535_ok]
  decide +kernel
def t7423 : CertTree := (.conflictDup 5 7 8 10)
theorem t7423_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,0,5,4] [] [] t7423 = true := by
  decide +kernel
def t7422 : CertTree := (.conflictDup 4 6 8 10)
theorem t7422_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,0,5,4] [] [] t7422 = true := by
  decide +kernel
def t7421 : CertTree := (.branch false t20526 [(1,t20527),(4,t20528),(6,t20529),(7,t20530)])
theorem t7421_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,0,5,4] [] [] t7421 = true := by
  dsimp only [t7421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20526_ok,t20527_ok,t20528_ok,t20529_ok,t20530_ok]
  decide +kernel
def t7420 : CertTree := (.conflictDup 0 3 8 10)
theorem t7420_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,0,5,4] [] [] t7420 = true := by
  decide +kernel
def t7419 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t7419_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,0,5,4] [6] [] t7419 = true := by
  decide +kernel
def t7418 : CertTree := (.branch false t20521 [(1,t20522),(3,t20523),(4,t20524),(6,t20525)])
theorem t7418_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,5,6,4] [] [] t7418 = true := by
  dsimp only [t7418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20521_ok,t20522_ok,t20523_ok,t20524_ok,t20525_ok]
  decide +kernel
def t7417 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t7417_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,6,5,0,4] [] [] t7417 = true := by
  decide +kernel
def t7416 : CertTree := (.branch false t20516 [(1,t20517),(3,t20518),(6,t20519),(8,t20520)])
theorem t7416_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,0,5,0,4] [] [] t7416 = true := by
  dsimp only [t7416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20516_ok,t20517_ok,t20518_ok,t20519_ok,t20520_ok]
  decide +kernel
def t7415 : CertTree := (.branch false t20511 [(1,t20512),(4,t20513),(6,t20514),(8,t20515)])
theorem t7415_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,0,5,0,4] [] [] t7415 = true := by
  dsimp only [t7415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20511_ok,t20512_ok,t20513_ok,t20514_ok,t20515_ok]
  decide +kernel
def t7414 : CertTree := (.advance 0 2 t20510)
theorem t7414_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,0,5,0,4] [] [] t7414 = true := by
  dsimp only [t7414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20510_ok]
  decide +kernel
def t7413 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7413_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,0,5,0,4] [6] [] t7413 = true := by
  decide +kernel
def t7412 : CertTree := (.branch false t20505 [(1,t20506),(3,t20507),(4,t20508),(7,t20509)])
theorem t7412_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,0,6,4] [] [] t7412 = true := by
  dsimp only [t7412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20505_ok,t20506_ok,t20507_ok,t20508_ok,t20509_ok]
  decide +kernel
def t7411 : CertTree := (.dual 20 [(2,p 0xa94940a49c524c44d1883122082),(1,p 0x2a4a503c910830e1882),(1,p 0x4a522c910830e1882)] [])
theorem t7411_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,6,0,4] [] [] t7411 = true := by
  decide +kernel
def t7410 : CertTree := (.branch false t20500 [(1,t20501),(3,t20502),(7,t20503),(8,t20504)])
theorem t7410_ok : checkTreeNode 11 72 7 [1,0,2,0,6,3,5,0,0,4] [] [] t7410 = true := by
  dsimp only [t7410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20500_ok,t20501_ok,t20502_ok,t20503_ok,t20504_ok]
  decide +kernel
def t7409 : CertTree := (.conflictDup 2 4 5 7)
theorem t7409_ok : checkTreeNode 11 72 7 [1,0,2,6,0,3,5,0,0,4] [] [] t7409 = true := by
  decide +kernel
def t7408 : CertTree := (.conflictDup 1 3 5 7)
theorem t7408_ok : checkTreeNode 11 72 7 [1,6,2,0,0,3,5,0,0,4] [] [] t7408 = true := by
  decide +kernel
def t7407 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7407_ok : checkTreeNode 11 72 7 [1,0,2,0,0,3,5,0,0,4] [6] [] t7407 = true := by
  decide +kernel
def t7406 : CertTree := (.branch false t20495 [(1,t20496),(3,t20497),(6,t20498),(7,t20499)])
theorem t7406_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,0,6,4] [] [] t7406 = true := by
  dsimp only [t7406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20495_ok,t20496_ok,t20497_ok,t20498_ok,t20499_ok]
  decide +kernel
def t7405 : CertTree := (.branch false t20490 [(1,t20491),(3,t20492),(6,t20493),(8,t20494)])
theorem t7405_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,6,0,4] [] [] t7405 = true := by
  dsimp only [t7405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20490_ok,t20491_ok,t20492_ok,t20493_ok,t20494_ok]
  decide +kernel
def t7404 : CertTree := (.branch false t20485 [(1,t20486),(3,t20487),(7,t20488),(8,t20489)])
theorem t7404_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,6,0,0,4] [] [] t7404 = true := by
  dsimp only [t7404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20485_ok,t20486_ok,t20487_ok,t20488_ok,t20489_ok]
  decide +kernel
def t7403 : CertTree := (.conflictDup 2 4 4 6)
theorem t7403_ok : checkTreeNode 11 72 7 [1,0,2,6,5,3,0,0,0,4] [] [] t7403 = true := by
  decide +kernel
def t7402 : CertTree := (.conflictDup 1 3 4 6)
theorem t7402_ok : checkTreeNode 11 72 7 [1,6,2,0,5,3,0,0,0,4] [] [] t7402 = true := by
  decide +kernel
def t7401 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7401_ok : checkTreeNode 11 72 7 [1,0,2,0,5,3,0,0,0,4] [6] [] t7401 = true := by
  decide +kernel
def t7400 : CertTree := (.advance 2 4 t20484)
theorem t7400_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,0,6,4] [] [] t7400 = true := by
  dsimp only [t7400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20484_ok]
  decide +kernel
def t7399 : CertTree := (.advance 2 4 t20483)
theorem t7399_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,6,0,4] [] [] t7399 = true := by
  dsimp only [t7399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20483_ok]
  decide +kernel
def t7398 : CertTree := (.advance 2 4 t20482)
theorem t7398_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,6,0,0,4] [] [] t7398 = true := by
  dsimp only [t7398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20482_ok]
  decide +kernel
def t7397 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t7397_ok : checkTreeNode 11 72 7 [1,0,2,5,6,3,0,0,0,4] [] [] t7397 = true := by
  decide +kernel
def t7396 : CertTree := (.conflictDup 0 2 2 4)
theorem t7396_ok : checkTreeNode 11 72 7 [1,6,2,5,0,3,0,0,0,4] [] [] t7396 = true := by
  decide +kernel
def t7395 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t7395_ok : checkTreeNode 11 72 7 [1,0,2,5,0,3,0,0,0,4] [6] [] t7395 = true := by
  decide +kernel
def t2108 : CertTree := (.branch false t7419 [(1,t7420),(3,t7421),(4,t7422),(6,t7423),(7,t7424)])
theorem t2108_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,0,5,4] [] [] t2108 = true := by
  dsimp only [t2108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7419_ok,t7420_ok,t7421_ok,t7422_ok,t7423_ok,t7424_ok]
  decide +kernel
def t2107 : CertTree := (.branch false t7413 [(1,t7414),(3,t7415),(4,t7416),(6,t7417),(8,t7418)])
theorem t2107_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,5,0,4] [] [] t2107 = true := by
  dsimp only [t2107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7413_ok,t7414_ok,t7415_ok,t7416_ok,t7417_ok,t7418_ok]
  decide +kernel
def t2106 : CertTree := (.branch false t7407 [(1,t7408),(3,t7409),(4,t7410),(7,t7411),(8,t7412)])
theorem t2106_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,5,0,0,4] [] [] t2106 = true := by
  dsimp only [t2106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7407_ok,t7408_ok,t7409_ok,t7410_ok,t7411_ok,t7412_ok]
  decide +kernel
def t2105 : CertTree := (.branch false t7401 [(1,t7402),(3,t7403),(6,t7404),(7,t7405),(8,t7406)])
theorem t2105_ok : checkTreeNode 11 72 6 [1,0,2,0,5,3,0,0,0,4] [] [] t2105 = true := by
  dsimp only [t2105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7401_ok,t7402_ok,t7403_ok,t7404_ok,t7405_ok,t7406_ok]
  decide +kernel
def t2104 : CertTree := (.branch false t7395 [(1,t7396),(4,t7397),(6,t7398),(7,t7399),(8,t7400)])
theorem t2104_ok : checkTreeNode 11 72 6 [1,0,2,5,0,3,0,0,0,4] [] [] t2104 = true := by
  dsimp only [t2104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7395_ok,t7396_ok,t7397_ok,t7398_ok,t7399_ok,t7400_ok]
  decide +kernel
def t2103 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t2103_ok : checkTreeNode 11 72 6 [1,5,2,0,0,3,0,0,0,4] [] [] t2103 = true := by
  decide +kernel
def t2102 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2102_ok : checkTreeNode 11 72 6 [1,0,2,0,0,3,0,0,0,4] [5] [] t2102 = true := by
  decide +kernel
def t417 : CertTree := (.dual 8 [(1,p 0x55554841c79a58a41842082102),(1,p 0x1555121071e6922106),(2,p 0x55321081a294a),(1,p 0x5294)] [])
theorem t417_ok : checkTreeNode 11 72 5 [1,4,2,0,0,0,3,0,0,0] [] [] t417 = true := by
  decide +kernel
def t416 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f1883162882),(2,p 0xaaaa9483913cd1483122082),(2,p 0xaaa52103cd14840e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t416_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,3,0,0,0] [4] [] t416 = true := by
  decide +kernel
def t415 : CertTree := (.branch false t2102 [(1,t2103),(3,t2104),(4,t2105),(6,t2106),(7,t2107),(8,t2108)])
theorem t415_ok : checkTreeNode 11 72 5 [1,0,2,0,0,3,0,0,0,4] [] [] t415 = true := by
  dsimp only [t415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2102_ok,t2103_ok,t2104_ok,t2105_ok,t2106_ok,t2107_ok,t2108_ok]
  decide +kernel
end Pure11L72
