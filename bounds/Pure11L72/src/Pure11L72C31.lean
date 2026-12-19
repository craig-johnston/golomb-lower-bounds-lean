import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204927 : CertTree := (.conflictDup 3 6 6 10)
theorem t204927_ok : checkTreeNode 11 72 13 [4,6,0,1,8,12,3,11,2,5] [] [] t204927 = true := by
  decide +kernel
def t204926 : CertTree := (.conflictDup 1 3 7 10)
theorem t204926_ok : checkTreeNode 11 72 13 [4,6,12,1,8,0,3,11,2,5] [] [] t204926 = true := by
  decide +kernel
def t204925 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204925_ok : checkTreeNode 11 72 13 [4,6,0,1,8,0,3,11,2,5] [12] [] t204925 = true := by
  decide +kernel
def t204924 : CertTree := (.conflictDup 4 6 7 10)
theorem t204924_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,3,12,2,5] [] [] t204924 = true := by
  decide +kernel
def t204923 : CertTree := (.conflictDup 0 3 4 7)
theorem t204923_ok : checkTreeNode 11 72 13 [4,6,12,1,8,11,3,0,2,5] [] [] t204923 = true := by
  decide +kernel
def t204922 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204922_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,3,0,2,5] [12] [] t204922 = true := by
  decide +kernel
def t179751 : CertTree := (.branch false t204925 [(2,t204926),(5,t204927)])
theorem t179751_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,3,11,2,5] [] [] t179751 = true := by
  dsimp only [t179751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204925_ok,t204926_ok,t204927_ok]
  decide +kernel
def t179750 : CertTree := (.branch false t204922 [(2,t204923),(7,t204924)])
theorem t179750_ok : checkTreeNode 11 72 12 [4,6,0,1,8,11,3,0,2,5] [] [] t179750 = true := by
  dsimp only [t179750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204922_ok,t204923_ok,t204924_ok]
  decide +kernel
def t179749 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t179749_ok : checkTreeNode 11 72 12 [4,6,11,1,8,0,3,0,2,5] [] [] t179749 = true := by
  decide +kernel
def t179748 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179748_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,3,0,2,5] [11] [] t179748 = true := by
  decide +kernel
def t179747 : CertTree := (.conflictDup 5 7 7 9)
theorem t179747_ok : checkTreeNode 11 72 12 [5,7,8,1,0,3,10,11,2,4] [] [] t179747 = true := by
  decide +kernel
def t179746 : CertTree := (.conflictDup 1 3 3 6)
theorem t179746_ok : checkTreeNode 11 72 12 [5,7,8,1,11,3,10,0,2,4] [] [] t179746 = true := by
  decide +kernel
def t179745 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179745_ok : checkTreeNode 11 72 12 [5,7,8,1,0,3,10,0,2,4] [11] [] t179745 = true := by
  decide +kernel
def t146012 : CertTree := (.branch false t179748 [(2,t179749),(5,t179750),(7,t179751)])
theorem t146012_ok : checkTreeNode 11 72 11 [4,6,0,1,8,0,3,0,2,5] [] [] t146012 = true := by
  dsimp only [t146012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179748_ok,t179749_ok,t179750_ok,t179751_ok]
  decide +kernel
def t146011 : CertTree := (.conflictDup 1 4 7 10)
theorem t146011_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,0,10,2,4] [] [] t146011 = true := by
  decide +kernel
def t146010 : CertTree := (.branch false t179745 [(4,t179746),(7,t179747)])
theorem t146010_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,10,0,2,4] [] [] t146010 = true := by
  dsimp only [t146010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179745_ok,t179746_ok,t179747_ok]
  decide +kernel
def t146009 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t146009_ok : checkTreeNode 11 72 11 [5,7,8,1,10,3,0,0,2,4] [] [] t146009 = true := by
  decide +kernel
def t146008 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146008_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,0,0,2,4] [10] [] t146008 = true := by
  decide +kernel
def t106894 : CertTree := (.conflictDup 5 7 7 9)
theorem t106894_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,3,9,2,5] [] [] t106894 = true := by
  decide +kernel
def t106893 : CertTree := (.conflictDup 0 2 3 5)
theorem t106893_ok : checkTreeNode 11 72 10 [4,6,0,1,9,8,3,0,2,5] [] [] t106893 = true := by
  decide +kernel
def t106892 : CertTree := (.conflictDup 0 2 2 4)
theorem t106892_ok : checkTreeNode 11 72 10 [4,6,9,1,0,8,3,0,2,5] [] [] t106892 = true := by
  decide +kernel
def t106891 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106891_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,3,0,2,5] [9] [] t106891 = true := by
  decide +kernel
def t106890 : CertTree := (.advance 0 2 t146012)
theorem t106890_ok : checkTreeNode 11 72 10 [4,6,0,1,8,0,3,0,2,5] [] [] t106890 = true := by
  dsimp only [t106890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146012_ok]
  decide +kernel
def t106889 : CertTree := (.conflictDup 0 2 5 7)
theorem t106889_ok : checkTreeNode 11 72 10 [5,7,0,1,0,3,9,8,2,4] [] [] t106889 = true := by
  decide +kernel
def t106888 : CertTree := (.conflictDup 3 5 7 9)
theorem t106888_ok : checkTreeNode 11 72 10 [5,7,0,1,9,3,0,8,2,4] [] [] t106888 = true := by
  decide +kernel
def t106887 : CertTree := (.conflictDup 2 4 7 9)
theorem t106887_ok : checkTreeNode 11 72 10 [5,7,9,1,0,3,0,8,2,4] [] [] t106887 = true := by
  decide +kernel
def t106886 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106886_ok : checkTreeNode 11 72 10 [5,7,0,1,0,3,0,8,2,4] [9] [] t106886 = true := by
  decide +kernel
def t106885 : CertTree := (.branch false t146008 [(4,t146009),(6,t146010),(7,t146011)])
theorem t106885_ok : checkTreeNode 11 72 10 [5,7,8,1,0,3,0,0,2,4] [] [] t106885 = true := by
  dsimp only [t106885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146008_ok,t146009_ok,t146010_ok,t146011_ok]
  decide +kernel
def t106884 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t106884_ok : checkTreeNode 11 72 10 [4,0,0,1,0,3,9,6,2,5] [] [] t106884 = true := by
  decide +kernel
def t106883 : CertTree := (.conflictDup 3 6 7 10)
theorem t106883_ok : checkTreeNode 11 72 10 [4,0,0,1,9,3,0,6,2,5] [] [] t106883 = true := by
  decide +kernel
def t106882 : CertTree := (.dual 10002 [(833,p 0x1528e61a314818a3122082),(834,p 0x131ce61a314818a3122082)] [])
theorem t106882_ok : checkTreeNode 11 72 10 [4,0,9,1,0,3,0,6,2,5] [] [] t106882 = true := by
  decide +kernel
def t106881 : CertTree := (.conflictDup 0 2 7 10)
theorem t106881_ok : checkTreeNode 11 72 10 [4,9,0,1,0,3,0,6,2,5] [] [] t106881 = true := by
  decide +kernel
def t106880 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106880_ok : checkTreeNode 11 72 10 [4,0,0,1,0,3,0,6,2,5] [9] [] t106880 = true := by
  decide +kernel
def t106879 : CertTree := (.conflictDup 5 7 7 9)
theorem t106879_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,8,9,2,5] [] [] t106879 = true := by
  decide +kernel
def t106878 : CertTree := (.conflictDup 0 2 3 5)
theorem t106878_ok : checkTreeNode 11 72 10 [4,6,0,1,9,3,8,0,2,5] [] [] t106878 = true := by
  decide +kernel
def t106877 : CertTree := (.conflictDup 0 2 2 4)
theorem t106877_ok : checkTreeNode 11 72 10 [4,6,9,1,0,3,8,0,2,5] [] [] t106877 = true := by
  decide +kernel
def t106876 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106876_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,8,0,2,5] [9] [] t106876 = true := by
  decide +kernel
def t67571 : CertTree := (.conflictDup 0 2 7 9)
theorem t67571_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,3,8,2,5] [] [] t67571 = true := by
  decide +kernel
def t67570 : CertTree := (.branch false t106891 [(2,t106892),(4,t106893),(7,t106894)])
theorem t67570_ok : checkTreeNode 11 72 9 [4,6,0,1,0,8,3,0,2,5] [] [] t67570 = true := by
  dsimp only [t67570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106891_ok,t106892_ok,t106893_ok,t106894_ok]
  decide +kernel
def t67569 : CertTree := (.advance 3 5 t106890)
theorem t67569_ok : checkTreeNode 11 72 9 [4,6,0,1,8,0,3,0,2,5] [] [] t67569 = true := by
  dsimp only [t67569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106890_ok]
  decide +kernel
def t67568 : CertTree := (.dual 5000 [(577,p 0x1529072278e520528c2944),(192,p 0x54941c7962948),(577,p 0x318c)] [])
theorem t67568_ok : checkTreeNode 11 72 9 [4,6,8,1,0,0,3,0,2,5] [] [] t67568 = true := by
  decide +kernel
def t67567 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67567_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,3,0,2,5] [8] [] t67567 = true := by
  decide +kernel
def t67566 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67566_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,8,7,2,4] [] [] t67566 = true := by
  decide +kernel
def t67565 : CertTree := (.conflictDup 3 5 7 9)
theorem t67565_ok : checkTreeNode 11 72 9 [5,0,0,1,8,3,0,7,2,4] [] [] t67565 = true := by
  decide +kernel
def t67564 : CertTree := (.conflictDup 2 4 7 9)
theorem t67564_ok : checkTreeNode 11 72 9 [5,0,8,1,0,3,0,7,2,4] [] [] t67564 = true := by
  decide +kernel
def t67563 : CertTree := (.conflictDup 0 2 7 10)
theorem t67563_ok : checkTreeNode 11 72 9 [5,8,0,1,0,3,0,7,2,4] [] [] t67563 = true := by
  decide +kernel
def t67562 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67562_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,0,7,2,4] [8] [] t67562 = true := by
  decide +kernel
def t67561 : CertTree := (.branch false t106886 [(2,t106887),(4,t106888),(6,t106889)])
theorem t67561_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,0,8,2,4] [] [] t67561 = true := by
  dsimp only [t67561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106886_ok,t106887_ok,t106888_ok,t106889_ok]
  decide +kernel
def t67560 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67560_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,8,0,2,4] [] [] t67560 = true := by
  decide +kernel
def t67559 : CertTree := (.conflictDup 0 2 3 6)
theorem t67559_ok : checkTreeNode 11 72 9 [5,7,0,1,8,3,0,0,2,4] [] [] t67559 = true := by
  decide +kernel
def t67558 : CertTree := (.advance 2 4 t106885)
theorem t67558_ok : checkTreeNode 11 72 9 [5,7,8,1,0,3,0,0,2,4] [] [] t67558 = true := by
  dsimp only [t67558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106885_ok]
  decide +kernel
def t67557 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67557_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,0,0,2,4] [8] [] t67557 = true := by
  decide +kernel
def t67556 : CertTree := (.conflictDup 0 2 7 9)
theorem t67556_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,0,8,2,5] [] [] t67556 = true := by
  decide +kernel
def t67555 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t67555_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,8,0,2,5] [] [] t67555 = true := by
  decide +kernel
def t67554 : CertTree := (.dual 10001 [(222,p 0x2aa94730939449c834618830c2),(667,p 0x2aa92730739439c834618828c2),(889,p 0x2639ce)] [])
theorem t67554_ok : checkTreeNode 11 72 9 [6,4,0,1,8,3,0,0,2,5] [] [] t67554 = true := by
  decide +kernel
def t67553 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67553_ok : checkTreeNode 11 72 9 [6,4,8,1,0,3,0,0,2,5] [] [] t67553 = true := by
  decide +kernel
def t67552 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67552_ok : checkTreeNode 11 72 9 [6,4,0,1,0,3,0,0,2,5] [8] [] t67552 = true := by
  decide +kernel
def t67551 : CertTree := (.branch false t106880 [(1,t106881),(2,t106882),(4,t106883),(6,t106884)])
theorem t67551_ok : checkTreeNode 11 72 9 [4,0,0,1,0,3,0,6,2,5] [] [] t67551 = true := by
  dsimp only [t67551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106880_ok,t106881_ok,t106882_ok,t106883_ok,t106884_ok]
  decide +kernel
def t67550 : CertTree := (.conflictDup 0 2 7 9)
theorem t67550_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,8,2,5] [] [] t67550 = true := by
  decide +kernel
def t67549 : CertTree := (.branch false t106876 [(2,t106877),(4,t106878),(7,t106879)])
theorem t67549_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,8,0,2,5] [] [] t67549 = true := by
  dsimp only [t67549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106876_ok,t106877_ok,t106878_ok,t106879_ok]
  decide +kernel
def t67548 : CertTree := (.dual 2 [(1,p 0x4c739c20c6),(1,p 0x39ce)] [])
theorem t67548_ok : checkTreeNode 11 72 9 [4,6,0,1,8,3,0,0,2,5] [] [] t67548 = true := by
  decide +kernel
def t67547 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67547_ok : checkTreeNode 11 72 9 [4,6,8,1,0,3,0,0,2,5] [] [] t67547 = true := by
  decide +kernel
def t67546 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67546_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,0,2,5] [8] [] t67546 = true := by
  decide +kernel
def t36137 : CertTree := (.branch false t67567 [(2,t67568),(4,t67569),(5,t67570),(7,t67571)])
theorem t36137_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,3,0,2,5] [] [] t36137 = true := by
  dsimp only [t36137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67567_ok,t67568_ok,t67569_ok,t67570_ok,t67571_ok]
  decide +kernel
def t36136 : CertTree := (.branch false t67562 [(1,t67563),(2,t67564),(4,t67565),(6,t67566)])
theorem t36136_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,7,2,4] [] [] t36136 = true := by
  dsimp only [t36136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67562_ok,t67563_ok,t67564_ok,t67565_ok,t67566_ok]
  decide +kernel
def t36135 : CertTree := (.dual 9999 [(222,p 0x54a41c520c3c729079a3082),(889,p 0x54a41c520c3c72906922082)] [])
theorem t36135_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,7,0,2,4] [] [] t36135 = true := by
  decide +kernel
def t36134 : CertTree := (.dual 9994 [(560,p 0x55528e614728a39079a3082),(236,p 0x153c73986962082),(295,p 0xa42048a1082)] [])
theorem t36134_ok : checkTreeNode 11 72 8 [5,0,0,1,7,3,0,0,2,4] [] [] t36134 = true := by
  decide +kernel
def t36133 : CertTree := (.dual 10000 [(667,p 0x55528e61e394818a3162082),(666,p 0x55320e61a314818a3122082),(1334,p 0x1084)] [])
theorem t36133_ok : checkTreeNode 11 72 8 [5,0,7,1,0,3,0,0,2,4] [] [] t36133 = true := by
  decide +kernel
def t36132 : CertTree := (.branch false t67557 [(2,t67558),(4,t67559),(6,t67560),(7,t67561)])
theorem t36132_ok : checkTreeNode 11 72 8 [5,7,0,1,0,3,0,0,2,4] [] [] t36132 = true := by
  dsimp only [t36132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67557_ok,t67558_ok,t67559_ok,t67560_ok,t67561_ok]
  decide +kernel
def t36131 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36131_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,0,2,4] [7] [] t36131 = true := by
  decide +kernel
def t36130 : CertTree := (.branch false t67552 [(2,t67553),(4,t67554),(6,t67555),(7,t67556)])
theorem t36130_ok : checkTreeNode 11 72 8 [6,4,0,1,0,3,0,0,2,5] [] [] t36130 = true := by
  dsimp only [t36130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67552_ok,t67553_ok,t67554_ok,t67555_ok,t67556_ok]
  decide +kernel
def t36129 : CertTree := (.conflictDup 0 2 7 9)
theorem t36129_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,7,2,6] [] [] t36129 = true := by
  decide +kernel
def t36128 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t36128_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,7,0,2,6] [] [] t36128 = true := by
  decide +kernel
def t36127 : CertTree := (.conflictDup 3 5 8 10)
theorem t36127_ok : checkTreeNode 11 72 8 [5,4,0,1,7,3,0,0,2,6] [] [] t36127 = true := by
  decide +kernel
def t36126 : CertTree := (.conflictDup 2 4 8 10)
theorem t36126_ok : checkTreeNode 11 72 8 [5,4,7,1,0,3,0,0,2,6] [] [] t36126 = true := by
  decide +kernel
def t36125 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t36125_ok : checkTreeNode 11 72 8 [5,4,0,1,0,3,0,0,2,6] [7] [] t36125 = true := by
  decide +kernel
def t36124 : CertTree := (.advance 7 9 t67551)
theorem t36124_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,0,6,2,5] [] [] t36124 = true := by
  dsimp only [t36124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67551_ok]
  decide +kernel
def t36123 : CertTree := (.branch false t67546 [(2,t67547),(4,t67548),(6,t67549),(7,t67550)])
theorem t36123_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,0,2,5] [] [] t36123 = true := by
  dsimp only [t36123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67546_ok,t67547_ok,t67548_ok,t67549_ok,t67550_ok]
  decide +kernel
def t36122 : CertTree := (.conflictDup 0 2 7 9)
theorem t36122_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,7,2,6] [] [] t36122 = true := by
  decide +kernel
def t36121 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t36121_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,7,0,2,6] [] [] t36121 = true := by
  decide +kernel
def t36120 : CertTree := (.conflictDup 3 5 8 10)
theorem t36120_ok : checkTreeNode 11 72 8 [4,5,0,1,7,3,0,0,2,6] [] [] t36120 = true := by
  decide +kernel
def t36119 : CertTree := (.conflictDup 2 4 8 10)
theorem t36119_ok : checkTreeNode 11 72 8 [4,5,7,1,0,3,0,0,2,6] [] [] t36119 = true := by
  decide +kernel
def t36118 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t36118_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,0,2,6] [7] [] t36118 = true := by
  decide +kernel
def t16687 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16687_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,6,2,5] [] [] t16687 = true := by
  decide +kernel
def t16686 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16686_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,3,0,2,5] [] [] t16686 = true := by
  decide +kernel
def t16685 : CertTree := (.conflictDup 3 5 8 10)
theorem t16685_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,3,0,2,5] [] [] t16685 = true := by
  decide +kernel
def t16684 : CertTree := (.conflictDup 2 4 8 10)
theorem t16684_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,3,0,2,5] [] [] t16684 = true := by
  decide +kernel
def t16683 : CertTree := (.advance 8 10 t36137)
theorem t16683_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,3,0,2,5] [] [] t16683 = true := by
  dsimp only [t16683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36137_ok]
  decide +kernel
def t16682 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16682_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,0,2,5] [6] [] t16682 = true := by
  decide +kernel
def t16681 : CertTree := (.branch false t36131 [(1,t36132),(2,t36133),(4,t36134),(6,t36135),(7,t36136)])
theorem t16681_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,0,2,4] [] [] t16681 = true := by
  dsimp only [t16681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36131_ok,t36132_ok,t36133_ok,t36134_ok,t36135_ok,t36136_ok]
  decide +kernel
def t16680 : CertTree := (.dual 9999 [(937,p 0x2a51cc3c72906883109),(625,p 0x39ce3462904883105),(5001,p 0x3)] [])
theorem t16680_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,6,2,5] [] [] t16680 = true := by
  decide +kernel
def t16679 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16679_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,6,0,2,5] [] [] t16679 = true := by
  decide +kernel
def t16678 : CertTree := (.conflictDup 3 5 8 10)
theorem t16678_ok : checkTreeNode 11 72 7 [0,4,0,1,6,3,0,0,2,5] [] [] t16678 = true := by
  decide +kernel
def t16677 : CertTree := (.conflictDup 2 4 8 10)
theorem t16677_ok : checkTreeNode 11 72 7 [0,4,6,1,0,3,0,0,2,5] [] [] t16677 = true := by
  decide +kernel
def t16676 : CertTree := (.advance 8 10 t36130)
theorem t16676_ok : checkTreeNode 11 72 7 [6,4,0,1,0,3,0,0,2,5] [] [] t16676 = true := by
  dsimp only [t16676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36130_ok]
  decide +kernel
def t16675 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16675_ok : checkTreeNode 11 72 7 [0,4,0,1,0,3,0,0,2,5] [6] [] t16675 = true := by
  decide +kernel
def t16674 : CertTree := (.branch false t36125 [(2,t36126),(4,t36127),(6,t36128),(7,t36129)])
theorem t16674_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,0,2,6] [] [] t16674 = true := by
  dsimp only [t16674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36125_ok,t36126_ok,t36127_ok,t36128_ok,t36129_ok]
  decide +kernel
def t16673 : CertTree := (.dual 10005 [(385,p 0x15294914a41528e626494834618830c2),(769,p 0x15294914a41324e61a31482c418820c2),(2884,p 0x2a5292)] [])
theorem t16673_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,6,2,0] [] [] t16673 = true := by
  decide +kernel
def t16672 : CertTree := (.conflictDup 0 2 5 7)
theorem t16672_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,6,0,2,0] [] [] t16672 = true := by
  decide +kernel
def t16671 : CertTree := (.conflictDup 0 2 4 6)
theorem t16671_ok : checkTreeNode 11 72 7 [5,4,0,1,6,3,0,0,2,0] [] [] t16671 = true := by
  decide +kernel
def t16670 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16670_ok : checkTreeNode 11 72 7 [5,4,6,1,0,3,0,0,2,0] [] [] t16670 = true := by
  decide +kernel
def t16669 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16669_ok : checkTreeNode 11 72 7 [5,4,0,1,0,3,0,0,2,0] [6] [] t16669 = true := by
  decide +kernel
def t16668 : CertTree := (.advance 8 10 t36124)
theorem t16668_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,6,2,5] [] [] t16668 = true := by
  dsimp only [t16668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36124_ok]
  decide +kernel
def t16667 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16667_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,6,0,2,5] [] [] t16667 = true := by
  decide +kernel
def t16666 : CertTree := (.conflictDup 3 5 8 10)
theorem t16666_ok : checkTreeNode 11 72 7 [4,0,0,1,6,3,0,0,2,5] [] [] t16666 = true := by
  decide +kernel
def t16665 : CertTree := (.conflictDup 2 4 8 10)
theorem t16665_ok : checkTreeNode 11 72 7 [4,0,6,1,0,3,0,0,2,5] [] [] t16665 = true := by
  decide +kernel
def t16664 : CertTree := (.advance 8 10 t36123)
theorem t16664_ok : checkTreeNode 11 72 7 [4,6,0,1,0,3,0,0,2,5] [] [] t16664 = true := by
  dsimp only [t16664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36123_ok]
  decide +kernel
def t16663 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16663_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,0,2,5] [6] [] t16663 = true := by
  decide +kernel
def t16662 : CertTree := (.branch false t36118 [(2,t36119),(4,t36120),(6,t36121),(7,t36122)])
theorem t16662_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,0,2,6] [] [] t16662 = true := by
  dsimp only [t16662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36118_ok,t36119_ok,t36120_ok,t36121_ok,t36122_ok]
  decide +kernel
def t16661 : CertTree := (.dual 10005 [(385,p 0x15294914a41528e626494834618830c2),(769,p 0x15294914a41324e61a31482c418820c2),(2884,p 0x2a5292)] [])
theorem t16661_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,6,2,0] [] [] t16661 = true := by
  decide +kernel
def t16660 : CertTree := (.conflictDup 0 2 5 7)
theorem t16660_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,6,0,2,0] [] [] t16660 = true := by
  decide +kernel
def t16659 : CertTree := (.conflictDup 0 2 4 6)
theorem t16659_ok : checkTreeNode 11 72 7 [4,5,0,1,6,3,0,0,2,0] [] [] t16659 = true := by
  decide +kernel
def t16658 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16658_ok : checkTreeNode 11 72 7 [4,5,6,1,0,3,0,0,2,0] [] [] t16658 = true := by
  decide +kernel
def t16657 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16657_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,0,2,0] [6] [] t16657 = true := by
  decide +kernel
def t5902 : CertTree := (.branch false t16682 [(1,t16683),(2,t16684),(4,t16685),(5,t16686),(7,t16687)])
theorem t5902_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,0,2,5] [] [] t5902 = true := by
  dsimp only [t5902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16682_ok,t16683_ok,t16684_ok,t16685_ok,t16686_ok,t16687_ok]
  decide +kernel
def t5901 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t5901_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,5,2,0] [] [] t5901 = true := by
  decide +kernel
def t5900 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t5900_ok : checkTreeNode 11 72 6 [4,0,0,1,0,5,3,0,2,0] [] [] t5900 = true := by
  decide +kernel
def t5899 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t5899_ok : checkTreeNode 11 72 6 [4,0,0,1,5,0,3,0,2,0] [] [] t5899 = true := by
  decide +kernel
def t5898 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5898_ok : checkTreeNode 11 72 6 [4,0,5,1,0,0,3,0,2,0] [] [] t5898 = true := by
  decide +kernel
def t5897 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t5897_ok : checkTreeNode 11 72 6 [4,5,0,1,0,0,3,0,2,0] [] [] t5897 = true := by
  decide +kernel
def t5896 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5896_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,0,2,0] [5] [] t5896 = true := by
  decide +kernel
def t5895 : CertTree := (.dual 10 [(1,p 0x54a39868c520d249),(1,p 0x839c68c5209145),(2,p 0x143)] [])
theorem t5895_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,5,2,4] [] [] t5895 = true := by
  decide +kernel
def t5894 : CertTree := (.dual 9999 [(667,p 0xa94838941878e520b2c9),(666,p 0xa94838841878e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t5894_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,5,0,2,4] [] [] t5894 = true := by
  decide +kernel
def t5893 : CertTree := (.conflictDup 3 5 8 10)
theorem t5893_ok : checkTreeNode 11 72 6 [0,0,0,1,5,3,0,0,2,4] [] [] t5893 = true := by
  decide +kernel
def t5892 : CertTree := (.conflictDup 2 4 8 10)
theorem t5892_ok : checkTreeNode 11 72 6 [0,0,5,1,0,3,0,0,2,4] [] [] t5892 = true := by
  decide +kernel
def t5891 : CertTree := (.dual 10001 [(909,p 0xaaa51cc3c729068a3109),(455,p 0xa9e39cc3462904883105),(454,p 0x108403),(5000,p 0x3)] [])
theorem t5891_ok : checkTreeNode 11 72 6 [0,5,0,1,0,3,0,0,2,4] [] [] t5891 = true := by
  decide +kernel
def t5890 : CertTree := (.advance 8 10 t16681)
theorem t5890_ok : checkTreeNode 11 72 6 [5,0,0,1,0,3,0,0,2,4] [] [] t5890 = true := by
  dsimp only [t5890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16681_ok]
  decide +kernel
def t5889 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t5889_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,0,2,4] [5] [] t5889 = true := by
  decide +kernel
def t5888 : CertTree := (.branch false t16675 [(0,t16676),(2,t16677),(4,t16678),(6,t16679),(7,t16680)])
theorem t5888_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,0,2,5] [] [] t5888 = true := by
  dsimp only [t5888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16675_ok,t16676_ok,t16677_ok,t16678_ok,t16679_ok,t16680_ok]
  decide +kernel
def t5887 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5887_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,5,2,0] [] [] t5887 = true := by
  decide +kernel
def t5886 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5886_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,5,0,2,0] [] [] t5886 = true := by
  decide +kernel
def t5885 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5885_ok : checkTreeNode 11 72 6 [0,4,0,1,5,3,0,0,2,0] [] [] t5885 = true := by
  decide +kernel
def t5884 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5884_ok : checkTreeNode 11 72 6 [0,4,5,1,0,3,0,0,2,0] [] [] t5884 = true := by
  decide +kernel
def t5883 : CertTree := (.branch false t16669 [(2,t16670),(4,t16671),(6,t16672),(7,t16673),(9,t16674)])
theorem t5883_ok : checkTreeNode 11 72 6 [5,4,0,1,0,3,0,0,2,0] [] [] t5883 = true := by
  dsimp only [t5883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16669_ok,t16670_ok,t16671_ok,t16672_ok,t16673_ok,t16674_ok]
  decide +kernel
def t5882 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5882_ok : checkTreeNode 11 72 6 [0,4,0,1,0,3,0,0,2,0] [5] [] t5882 = true := by
  decide +kernel
def t5881 : CertTree := (.branch false t16663 [(1,t16664),(2,t16665),(4,t16666),(6,t16667),(7,t16668)])
theorem t5881_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,0,2,5] [] [] t5881 = true := by
  dsimp only [t5881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16663_ok,t16664_ok,t16665_ok,t16666_ok,t16667_ok,t16668_ok]
  decide +kernel
def t5880 : CertTree := (.dual 10000 [(588,p 0x2a529229482a51cc3c72906922082),(588,p 0x2a529229482649cc3462905922082),(589,p 0xa94a48a52039ce34629048a1082),(1764,p 0x54a5241084)] [])
theorem t5880_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,5,2,0] [] [] t5880 = true := by
  decide +kernel
def t5879 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t5879_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,5,0,2,0] [] [] t5879 = true := by
  decide +kernel
def t5878 : CertTree := (.dual 10005 [(556,p 0x2a529255528e614728739069a3082),(555,p 0x1529492a78e730739438e1882),(556,p 0xa94a4953c739838e1882),(3333,p 0x5294)] [])
theorem t5878_ok : checkTreeNode 11 72 6 [4,0,0,1,5,3,0,0,2,0] [] [] t5878 = true := by
  decide +kernel
def t5877 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t5877_ok : checkTreeNode 11 72 6 [4,0,5,1,0,3,0,0,2,0] [] [] t5877 = true := by
  decide +kernel
def t5876 : CertTree := (.branch false t16657 [(2,t16658),(4,t16659),(6,t16660),(7,t16661),(9,t16662)])
theorem t5876_ok : checkTreeNode 11 72 6 [4,5,0,1,0,3,0,0,2,0] [] [] t5876 = true := by
  dsimp only [t5876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16657_ok,t16658_ok,t16659_ok,t16660_ok,t16661_ok,t16662_ok]
  decide +kernel
def t5875 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5875_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,0,2,0] [5] [] t5875 = true := by
  decide +kernel
def t1625 : CertTree := (.dual 9999 [(667,p 0x1529072678e520b2c9),(666,p 0x1529072278e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t1625_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,0,2,4] [] [] t1625 = true := by
  decide +kernel
def t1624 : CertTree := (.dual 30 [(1,p 0x54a524529029472a88e520d2cb),(2,p 0x54a524529029472278c520b249),(2,p 0x2a529229481e68a52071c7),(1,p 0x1529491a294a145),(9,p 0x14a503)] [])
theorem t1624_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,4,2,0] [] [] t1624 = true := by
  decide +kernel
def t1623 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520b2c9),(666,p 0x54a524a94838841878e520b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1623_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,3,0,2,0] [] [] t1623 = true := by
  decide +kernel
def t1622 : CertTree := (.dual 9999 [(667,p 0x54a524a9483931cc50e620b2c9),(666,p 0x54a524a9483911cc50e620b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1622_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,3,0,2,0] [] [] t1622 = true := by
  decide +kernel
def t1621 : CertTree := (.dual 30 [(1,p 0x54a524a94839544729031462cb),(2,p 0x54a524a9483913c62902946249),(2,p 0xa94a48a42079a29481c7),(1,p 0x1529491a294a145),(9,p 0x14a503)] [])
theorem t1621_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,3,0,2,0] [] [] t1621 = true := by
  decide +kernel
def t1620 : CertTree := (.dual 8 [(1,p 0x54a524a9483933c729058a3109),(2,p 0xa94a485)] [])
theorem t1620_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,3,0,2,0] [] [] t1620 = true := by
  decide +kernel
def t1619 : CertTree := (.branch false t5896 [(1,t5897),(2,t5898),(4,t5899),(5,t5900),(7,t5901),(9,t5902)])
theorem t1619_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,3,0,2,0] [] [] t1619 = true := by
  dsimp only [t1619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5896_ok,t5897_ok,t5898_ok,t5899_ok,t5900_ok,t5901_ok,t5902_ok]
  decide +kernel
def t1618 : CertTree := (.dual 30 [(1,p 0xa94a49529072a88e520d2cb),(2,p 0xa94a49529072278c520b249),(2,p 0x2a529229081e68a52071c7),(1,p 0x1529491a294a145),(9,p 0x14a503)] [])
theorem t1618_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,0,2,0] [4] [] t1618 = true := by
  decide +kernel
def t1617 : CertTree := (.branch false t5889 [(0,t5890),(1,t5891),(2,t5892),(4,t5893),(6,t5894),(7,t5895)])
theorem t1617_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,0,2,4] [] [] t1617 = true := by
  dsimp only [t1617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5889_ok,t5890_ok,t5891_ok,t5892_ok,t5893_ok,t5894_ok,t5895_ok]
  decide +kernel
def t1616 : CertTree := (.dual 9999 [(714,p 0x54a524529054a39888e520d2cb),(119,p 0x54a524529054a39868c520d249),(238,p 0x54a52452904c839868c520d249),(2143,p 0x2a5292143),(834,p 0x14a503)] [])
theorem t1616_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,4,2,0] [] [] t1616 = true := by
  decide +kernel
def t1615 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520b2c9),(666,p 0x54a524a94838841878e520b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1615_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,4,0,2,0] [] [] t1615 = true := by
  decide +kernel
def t1614 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e50e720d2cb),(2,p 0x2a529255520e60e728b249),(2,p 0x1529492a78e73071c7),(1,p 0x54a52439ce145),(9,p 0x14a503)] [])
theorem t1614_ok : checkTreeNode 11 72 5 [0,0,0,1,4,3,0,0,2,0] [] [] t1614 = true := by
  decide +kernel
def t1613 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729031462cb),(2,p 0x54a524aaa41cc3c62902946249),(2,p 0x2a529254f1ce61a29481c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1613_ok : checkTreeNode 11 72 5 [0,0,4,1,0,3,0,0,2,0] [] [] t1613 = true := by
  decide +kernel
def t1612 : CertTree := (.branch false t5882 [(0,t5883),(2,t5884),(4,t5885),(6,t5886),(7,t5887),(9,t5888)])
theorem t1612_ok : checkTreeNode 11 72 5 [0,4,0,1,0,3,0,0,2,0] [] [] t1612 = true := by
  dsimp only [t1612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5882_ok,t5883_ok,t5884_ok,t5885_ok,t5886_ok,t5887_ok,t5888_ok]
  decide +kernel
def t1611 : CertTree := (.branch false t5875 [(1,t5876),(2,t5877),(4,t5878),(6,t5879),(7,t5880),(9,t5881)])
theorem t1611_ok : checkTreeNode 11 72 5 [4,0,0,1,0,3,0,0,2,0] [] [] t1611 = true := by
  dsimp only [t1611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5875_ok,t5876_ok,t5877_ok,t5878_ok,t5879_ok,t5880_ok,t5881_ok]
  decide +kernel
def t1610 : CertTree := (.dual 30 [(1,p 0xa94a49554a39888e520d2cb),(2,p 0xa94a49554839878c520b249),(2,p 0xa94a4953c739868a52071c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1610_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,0,2,0] [4] [] t1610 = true := by
  decide +kernel
def t314 : CertTree := (.dual 9999 [(833,p 0x5555533c629031462c9),(417,p 0x5554d13462903146249),(208,p 0x55544f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t314_ok : checkTreeNode 11 72 4 [0,0,3,1,0,0,0,0,0,2] [] [] t314 = true := by
  decide +kernel
def t311 : CertTree := (.dual 30 [(1,p 0xaaaaaa88e520d2cb),(2,p 0xaaaaa278c520b249),(2,p 0xaaa79e68a52071c7),(1,p 0xa4a479a294a145),(9,p 0x3)] [])
theorem t311_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,0,0,2] [3] [] t311 = true := by
  decide +kernel
def t309 : CertTree := (.dual 10004 [(78,p 0xa94a48a520aaa992520d34b),(310,p 0xa94a48a520aa678c520b249),(620,p 0xa94a48a520aa668c520b249),(310,p 0xa94a48a520aa268c520b249),(232,p 0xa94a48a52079a68c5209145),(698,p 0xa94a48a5206962948145),(1861,p 0x14a503)] [])
theorem t309_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,3,2,0] [] [] t309 = true := by
  decide +kernel
def t308 : CertTree := (.branch false t1618 [(0,t1619),(1,t1620),(2,t1621),(4,t1622),(5,t1623),(7,t1624),(9,t1625)])
theorem t308_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,3,0,2,0] [] [] t308 = true := by
  dsimp only [t308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1618_ok,t1619_ok,t1620_ok,t1621_ok,t1622_ok,t1623_ok,t1624_ok,t1625_ok]
  decide +kernel
def t307 : CertTree := (.branch false t1610 [(0,t1611),(1,t1612),(2,t1613),(4,t1614),(6,t1615),(7,t1616),(9,t1617)])
theorem t307_ok : checkTreeNode 11 72 4 [0,0,0,1,0,3,0,0,2,0] [] [] t307 = true := by
  dsimp only [t307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1610_ok,t1611_ok,t1612_ok,t1613_ok,t1614_ok,t1615_ok,t1616_ok,t1617_ok]
  decide +kernel
end Pure11L72
