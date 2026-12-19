import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185327 : CertTree := (.conflictDup 5 7 7 9)
theorem t185327_ok : checkTreeNode 12 85 13 [3,5,0,1,0,10,6,12,4,7,2] [] [] t185327 = true := by
  decide +kernel
def t185326 : CertTree := (.conflictDup 3 5 8 11)
theorem t185326_ok : checkTreeNode 12 85 13 [3,5,0,1,12,10,6,0,4,7,2] [] [] t185326 = true := by
  decide +kernel
def t185325 : CertTree := (.conflictDup 2 4 8 11)
theorem t185325_ok : checkTreeNode 12 85 13 [3,5,12,1,0,10,6,0,4,7,2] [] [] t185325 = true := by
  decide +kernel
def t185324 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185324_ok : checkTreeNode 12 85 13 [3,5,0,1,0,10,6,0,4,7,2] [12] [] t185324 = true := by
  decide +kernel
def t185323 : CertTree := (.conflictDup 5 7 7 9)
theorem t185323_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,10,12,4,7,2] [] [] t185323 = true := by
  decide +kernel
def t185322 : CertTree := (.conflictDup 3 5 8 11)
theorem t185322_ok : checkTreeNode 12 85 13 [3,5,0,1,12,6,10,0,4,7,2] [] [] t185322 = true := by
  decide +kernel
def t185321 : CertTree := (.conflictDup 2 4 8 11)
theorem t185321_ok : checkTreeNode 12 85 13 [3,5,12,1,0,6,10,0,4,7,2] [] [] t185321 = true := by
  decide +kernel
def t185320 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185320_ok : checkTreeNode 12 85 13 [3,5,0,1,0,6,10,0,4,7,2] [12] [] t185320 = true := by
  decide +kernel
def t185319 : CertTree := (.conflictDup 3 6 8 11)
theorem t185319_ok : checkTreeNode 12 85 13 [3,6,0,1,10,8,0,4,12,5,2] [] [] t185319 = true := by
  decide +kernel
def t185318 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t185318_ok : checkTreeNode 12 85 13 [3,6,0,1,10,8,12,4,0,5,2] [] [] t185318 = true := by
  decide +kernel
def t185317 : CertTree := (.conflictDup 1 3 4 6)
theorem t185317_ok : checkTreeNode 12 85 13 [3,6,12,1,10,8,0,4,0,5,2] [] [] t185317 = true := by
  decide +kernel
def t185316 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185316_ok : checkTreeNode 12 85 13 [3,6,0,1,10,8,0,4,0,5,2] [12] [] t185316 = true := by
  decide +kernel
def t156496 : CertTree := (.branch false t185324 [(2,t185325),(4,t185326),(7,t185327)])
theorem t156496_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,6,0,4,7,2] [] [] t156496 = true := by
  dsimp only [t156496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185324_ok,t185325_ok,t185326_ok,t185327_ok]
  decide +kernel
def t156495 : CertTree := (.branch false t185320 [(2,t185321),(4,t185322),(7,t185323)])
theorem t156495_ok : checkTreeNode 12 85 12 [3,5,0,1,0,6,10,0,4,7,2] [] [] t156495 = true := by
  dsimp only [t156495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185320_ok,t185321_ok,t185322_ok,t185323_ok]
  decide +kernel
def t156494 : CertTree := (.conflictDup 5 7 8 11)
theorem t156494_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,10,4,11,5,2] [] [] t156494 = true := by
  decide +kernel
def t156493 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t156493_ok : checkTreeNode 12 85 12 [3,6,0,1,11,8,10,4,0,5,2] [] [] t156493 = true := by
  decide +kernel
def t156492 : CertTree := (.conflictDup 1 4 5 7)
theorem t156492_ok : checkTreeNode 12 85 12 [3,6,11,1,0,8,10,4,0,5,2] [] [] t156492 = true := by
  decide +kernel
def t156491 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156491_ok : checkTreeNode 12 85 12 [3,6,0,1,0,8,10,4,0,5,2] [11] [] t156491 = true := by
  decide +kernel
def t156490 : CertTree := (.branch false t185316 [(2,t185317),(6,t185318),(8,t185319)])
theorem t156490_ok : checkTreeNode 12 85 12 [3,6,0,1,10,8,0,4,0,5,2] [] [] t156490 = true := by
  dsimp only [t156490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185316_ok,t185317_ok,t185318_ok,t185319_ok]
  decide +kernel
def t116516 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116516_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,6,10,4,7,2] [] [] t116516 = true := by
  decide +kernel
def t116515 : CertTree := (.advance 8 10 t156496)
theorem t116515_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,6,0,4,7,2] [] [] t116515 = true := by
  dsimp only [t116515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156496_ok]
  decide +kernel
def t116514 : CertTree := (.conflictDup 3 5 8 10)
theorem t116514_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,6,0,4,7,2] [] [] t116514 = true := by
  decide +kernel
def t116513 : CertTree := (.conflictDup 2 4 8 10)
theorem t116513_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,6,0,4,7,2] [] [] t116513 = true := by
  decide +kernel
def t116512 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116512_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,6,0,4,7,2] [10] [] t116512 = true := by
  decide +kernel
def t116511 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t116511_ok : checkTreeNode 12 85 11 [3,5,0,1,0,6,0,10,4,7,2] [] [] t116511 = true := by
  decide +kernel
def t116510 : CertTree := (.advance 8 10 t156495)
theorem t116510_ok : checkTreeNode 12 85 11 [3,5,0,1,0,6,10,0,4,7,2] [] [] t116510 = true := by
  dsimp only [t116510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156495_ok]
  decide +kernel
def t116509 : CertTree := (.conflictDup 3 5 8 10)
theorem t116509_ok : checkTreeNode 12 85 11 [3,5,0,1,10,6,0,0,4,7,2] [] [] t116509 = true := by
  decide +kernel
def t116508 : CertTree := (.conflictDup 2 4 8 10)
theorem t116508_ok : checkTreeNode 12 85 11 [3,5,10,1,0,6,0,0,4,7,2] [] [] t116508 = true := by
  decide +kernel
def t116507 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116507_ok : checkTreeNode 12 85 11 [3,5,0,1,0,6,0,0,4,7,2] [10] [] t116507 = true := by
  decide +kernel
def t116506 : CertTree := (.dual 10002 [(357,p 0x1728e622414834518828c2),(1072,p 0x1320e61a314824418820c2)] [])
theorem t116506_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,0,4,10,5,2] [] [] t116506 = true := by
  decide +kernel
def t116505 : CertTree := (.branch false t156491 [(2,t156492),(4,t156493),(8,t156494)])
theorem t116505_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,10,4,0,5,2] [] [] t116505 = true := by
  dsimp only [t116505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156491_ok,t156492_ok,t156493_ok,t156494_ok]
  decide +kernel
def t116504 : CertTree := (.advance 3 5 t156490)
theorem t116504_ok : checkTreeNode 12 85 11 [3,6,0,1,10,8,0,4,0,5,2] [] [] t116504 = true := by
  dsimp only [t116504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156490_ok]
  decide +kernel
def t116503 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116503_ok : checkTreeNode 12 85 11 [3,6,10,1,0,8,0,4,0,5,2] [] [] t116503 = true := by
  decide +kernel
def t116502 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116502_ok : checkTreeNode 12 85 11 [3,6,0,1,0,8,0,4,0,5,2] [10] [] t116502 = true := by
  decide +kernel
def t77359 : CertTree := (.branch false t116512 [(2,t116513),(4,t116514),(5,t116515),(7,t116516)])
theorem t77359_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,6,0,4,7,2] [] [] t77359 = true := by
  dsimp only [t77359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116512_ok,t116513_ok,t116514_ok,t116515_ok,t116516_ok]
  decide +kernel
def t77358 : CertTree := (.branch false t116507 [(2,t116508),(4,t116509),(6,t116510),(7,t116511)])
theorem t77358_ok : checkTreeNode 12 85 10 [3,5,0,1,0,6,0,0,4,7,2] [] [] t77358 = true := by
  dsimp only [t77358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116507_ok,t116508_ok,t116509_ok,t116510_ok,t116511_ok]
  decide +kernel
def t77357 : CertTree := (.branch false t116502 [(2,t116503),(4,t116504),(6,t116505),(8,t116506)])
theorem t77357_ok : checkTreeNode 12 85 10 [3,6,0,1,0,8,0,4,0,5,2] [] [] t77357 = true := by
  dsimp only [t77357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116502_ok,t116503_ok,t116504_ok,t116505_ok,t116506_ok]
  decide +kernel
def t41896 : CertTree := (.advance 9 11 t77359)
theorem t41896_ok : checkTreeNode 12 85 9 [3,5,0,1,0,0,6,0,4,7,2] [] [] t41896 = true := by
  dsimp only [t41896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77359_ok]
  decide +kernel
def t41895 : CertTree := (.advance 9 11 t77358)
theorem t41895_ok : checkTreeNode 12 85 9 [3,5,0,1,0,6,0,0,4,7,2] [] [] t41895 = true := by
  dsimp only [t41895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77358_ok]
  decide +kernel
def t41894 : CertTree := (.dual 10005 [(455,p 0x2e9a2414834518828c2),(909,p 0x2689a314824418820c2),(454,p 0x6962948)] [])
theorem t41894_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,0,4,8,5,2] [] [] t41894 = true := by
  decide +kernel
def t41893 : CertTree := (.dual 9997 [(588,p 0xb96940b49c9a2414834518828c2),(588,p 0xb96940949c89a31482c418820c2),(589,p 0x318c)] [])
theorem t41893_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,8,4,0,5,2] [] [] t41893 = true := by
  decide +kernel
def t41892 : CertTree := (.advance 0 2 t77357)
theorem t41892_ok : checkTreeNode 12 85 9 [3,6,0,1,0,8,0,4,0,5,2] [] [] t41892 = true := by
  dsimp only [t41892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77357_ok]
  decide +kernel
def t41891 : CertTree := (.conflictDup 0 2 3 5)
theorem t41891_ok : checkTreeNode 12 85 9 [3,6,0,1,8,0,0,4,0,5,2] [] [] t41891 = true := by
  decide +kernel
def t41890 : CertTree := (.conflictDup 0 2 2 4)
theorem t41890_ok : checkTreeNode 12 85 9 [3,6,8,1,0,0,0,4,0,5,2] [] [] t41890 = true := by
  decide +kernel
def t41889 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41889_ok : checkTreeNode 12 85 9 [3,6,0,1,0,0,0,4,0,5,2] [8] [] t41889 = true := by
  decide +kernel
def t20882 : CertTree := (.dual 10000 [(714,p 0xbaa890628f2c518828c2),(715,p 0xaa278e628b1c318818c2),(714,p 0x44f34631458e18c4)] [])
theorem t20882_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,7,4,6] [] [] t20882 = true := by
  decide +kernel
def t20881 : CertTree := (.dual 10001 [(159,p 0x172d282ea94629134618830c2),(793,p 0x172d282a890628d2c518828c2),(318,p 0x1729282278e628b1c318818c2)] [])
theorem t20881_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,7,0,4,6] [] [] t20881 = true := by
  decide +kernel
def t20880 : CertTree := (.dual 10000 [(833,p 0x175ca41c890628f2c518828c2),(834,p 0x174c841c78e628b1c318818c2)] [])
theorem t20880_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,7,0,0,4,6] [] [] t20880 = true := by
  decide +kernel
def t20879 : CertTree := (.dual 10000 [(641,p 0x175d724e612728f34618830c2),(128,p 0x175511ce60e728d1c318818c2),(385,p 0x174d11ce60e728b1c318818c2),(256,p 0x2a98e738b1c318818c2)] [])
theorem t20879_ok : checkTreeNode 12 85 8 [2,3,0,0,1,7,0,0,0,4,6] [] [] t20879 = true := by
  decide +kernel
def t20878 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t20878_ok : checkTreeNode 12 85 8 [2,3,0,7,1,0,0,0,0,4,6] [] [] t20878 = true := by
  decide +kernel
def t20877 : CertTree := (.conflictDup 1 3 9 11)
theorem t20877_ok : checkTreeNode 12 85 8 [2,3,7,0,1,0,0,0,0,4,6] [] [] t20877 = true := by
  decide +kernel
def t20876 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t20876_ok : checkTreeNode 12 85 8 [2,3,0,0,1,0,0,0,0,4,6] [7] [] t20876 = true := by
  decide +kernel
def t20817 : CertTree := (.conflictDup 0 2 9 11)
theorem t20817_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,5,0,4,7,2] [] [] t20817 = true := by
  decide +kernel
def t20816 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20816_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,5,7,4,0,2] [] [] t20816 = true := by
  decide +kernel
def t20815 : CertTree := (.dual 10003 [(1429,p 0x172d492e4a0e21061e39482c418820c2),(1428,p 0x5294)] [])
theorem t20815_ok : checkTreeNode 12 85 8 [3,6,0,1,0,7,5,0,4,0,2] [] [] t20815 = true := by
  decide +kernel
def t20814 : CertTree := (.dual 10003 [(526,p 0x172d492e5a0e4c8314398834518828c2),(527,p 0x172d492e4a0e3c731439882c518828c2),(1052,p 0x16a508420318c),(527,p 0xa528318c)] [])
theorem t20814_ok : checkTreeNode 12 85 8 [3,6,0,1,7,0,5,0,4,0,2] [] [] t20814 = true := by
  decide +kernel
def t20813 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20813_ok : checkTreeNode 12 85 8 [3,6,7,1,0,0,5,0,4,0,2] [] [] t20813 = true := by
  decide +kernel
def t20812 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20812_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,5,0,4,0,2] [7] [] t20812 = true := by
  decide +kernel
def t20811 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20811_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,0,7,4,6,2] [] [] t20811 = true := by
  decide +kernel
def t20810 : CertTree := (.conflictDup 5 7 8 11)
theorem t20810_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,7,0,4,6,2] [] [] t20810 = true := by
  decide +kernel
def t20809 : CertTree := (.conflictDup 3 5 9 11)
theorem t20809_ok : checkTreeNode 12 85 8 [3,0,0,1,7,5,0,0,4,6,2] [] [] t20809 = true := by
  decide +kernel
def t20808 : CertTree := (.conflictDup 2 4 9 11)
theorem t20808_ok : checkTreeNode 12 85 8 [3,0,7,1,0,5,0,0,4,6,2] [] [] t20808 = true := by
  decide +kernel
def t20807 : CertTree := (.conflictDup 0 2 8 10)
theorem t20807_ok : checkTreeNode 12 85 8 [3,7,0,1,0,5,0,0,4,6,2] [] [] t20807 = true := by
  decide +kernel
def t20806 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20806_ok : checkTreeNode 12 85 8 [3,0,0,1,0,5,0,0,4,6,2] [7] [] t20806 = true := by
  decide +kernel
def t20805 : CertTree := (.conflictDup 0 2 9 11)
theorem t20805_ok : checkTreeNode 12 85 8 [3,6,0,1,0,5,0,0,4,7,2] [] [] t20805 = true := by
  decide +kernel
def t20804 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t20804_ok : checkTreeNode 12 85 8 [3,6,0,1,0,5,0,7,4,0,2] [] [] t20804 = true := by
  decide +kernel
def t20803 : CertTree := (.dual 10003 [(1429,p 0x172d492e4a0e21061e39482c418820c2),(1428,p 0x5294)] [])
theorem t20803_ok : checkTreeNode 12 85 8 [3,6,0,1,0,5,7,0,4,0,2] [] [] t20803 = true := by
  decide +kernel
def t20802 : CertTree := (.dual 10003 [(526,p 0x172d492eb92730839439c834518828c2),(527,p 0x172d492e98e730739439c82c518828c2),(1052,p 0x2d4a2239ce),(527,p 0x5294)] [])
theorem t20802_ok : checkTreeNode 12 85 8 [3,6,0,1,7,5,0,0,4,0,2] [] [] t20802 = true := by
  decide +kernel
def t20801 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t20801_ok : checkTreeNode 12 85 8 [3,6,7,1,0,5,0,0,4,0,2] [] [] t20801 = true := by
  decide +kernel
def t20800 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20800_ok : checkTreeNode 12 85 8 [3,6,0,1,0,5,0,0,4,0,2] [7] [] t20800 = true := by
  decide +kernel
def t20799 : CertTree := (.advance 0 2 t41896)
theorem t20799_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,6,0,4,7,2] [] [] t20799 = true := by
  dsimp only [t20799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41896_ok]
  decide +kernel
def t20798 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a2414834518828c2),(1,p 0xb96a48a52089a314824418820c2)] [])
theorem t20798_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,6,7,4,0,2] [] [] t20798 = true := by
  decide +kernel
def t20797 : CertTree := (.dual 10003 [(1429,p 0x172d492e4a0e21061e39482c418820c2),(1428,p 0x5294)] [])
theorem t20797_ok : checkTreeNode 12 85 8 [3,5,0,1,0,7,6,0,4,0,2] [] [] t20797 = true := by
  decide +kernel
def t20796 : CertTree := (.conflictDup 0 2 3 5)
theorem t20796_ok : checkTreeNode 12 85 8 [3,5,0,1,7,0,6,0,4,0,2] [] [] t20796 = true := by
  decide +kernel
def t20795 : CertTree := (.conflictDup 0 2 2 4)
theorem t20795_ok : checkTreeNode 12 85 8 [3,5,7,1,0,0,6,0,4,0,2] [] [] t20795 = true := by
  decide +kernel
def t20794 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20794_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,6,0,4,0,2] [7] [] t20794 = true := by
  decide +kernel
def t20793 : CertTree := (.advance 0 2 t41895)
theorem t20793_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,0,0,4,7,2] [] [] t20793 = true := by
  dsimp only [t20793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41895_ok]
  decide +kernel
def t20792 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t20792_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,0,7,4,0,2] [] [] t20792 = true := by
  decide +kernel
def t20791 : CertTree := (.dual 10003 [(1429,p 0x172d492e4a0e21061e39482c418820c2),(1428,p 0x5294)] [])
theorem t20791_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,7,0,4,0,2] [] [] t20791 = true := by
  decide +kernel
def t20790 : CertTree := (.conflictDup 0 2 3 5)
theorem t20790_ok : checkTreeNode 12 85 8 [3,5,0,1,7,6,0,0,4,0,2] [] [] t20790 = true := by
  decide +kernel
def t20789 : CertTree := (.conflictDup 0 2 2 4)
theorem t20789_ok : checkTreeNode 12 85 8 [3,5,7,1,0,6,0,0,4,0,2] [] [] t20789 = true := by
  decide +kernel
def t20788 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20788_ok : checkTreeNode 12 85 8 [3,5,0,1,0,6,0,0,4,0,2] [7] [] t20788 = true := by
  decide +kernel
def t20787 : CertTree := (.branch false t41889 [(2,t41890),(4,t41891),(5,t41892),(6,t41893),(8,t41894)])
theorem t20787_ok : checkTreeNode 12 85 8 [3,6,0,1,0,0,0,4,0,5,2] [] [] t20787 = true := by
  dsimp only [t20787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41889_ok,t41890_ok,t41891_ok,t41892_ok,t41893_ok,t41894_ok]
  decide +kernel
def t9829 : CertTree := (.branch false t20876 [(2,t20877),(3,t20878),(5,t20879),(6,t20880),(7,t20881),(8,t20882)])
theorem t9829_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,0,4,6] [] [] t9829 = true := by
  dsimp only [t9829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20876_ok,t20877_ok,t20878_ok,t20879_ok,t20880_ok,t20881_ok,t20882_ok]
  decide +kernel
def t9828 : CertTree := (.dual 9996 [(256,p 0xb96b50b5a4baea92628f34618830c2),(513,p 0xb96b50b5a4baa890628f2c518828c2),(513,p 0xb96b50b5a49a278c628b1c318818c2),(256,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t9828_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,6,4,0] [] [] t9828 = true := by
  decide +kernel
def t9827 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a890628d2c518820c2),(454,p 0xb96b5172d2826890628d2c518820c2),(455,p 0xb96b5172d2826890628d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t9827_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,6,0,4,0] [] [] t9827 = true := by
  decide +kernel
def t9826 : CertTree := (.dual 9999 [(833,p 0xb96b5175ca41c990628f2c518828c2),(834,p 0xb96b51744841c78c628b1c318818c2)] [])
theorem t9826_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,6,0,0,4,0] [] [] t9826 = true := by
  decide +kernel
def t9825 : CertTree := (.dual 10003 [(667,p 0xb96b5175d728e610728f34618830c2),(222,p 0xb96b5175511ce60e728d1c318818c2),(222,p 0xb96b5175511ce60e728b1c318818c2),(222,p 0x172d6a2a88e73891c318818c2)] [])
theorem t9825_ok : checkTreeNode 12 85 7 [2,3,0,0,1,6,0,0,0,4,0] [] [] t9825 = true := by
  decide +kernel
def t9824 : CertTree := (.dual 10004 [(146,p 0xb96b5175d75c831441883c718830c2),(631,p 0xb96b5175d544731439882c518820c2),(485,p 0xb96b5175d1447314318824418820c2),(49,p 0x2e5ad429291e398c),(97,p 0x2e5ad429291e318c),(4369,p 0x5ad6)] [])
theorem t9824_ok : checkTreeNode 12 85 7 [2,3,0,6,1,0,0,0,0,4,0] [] [] t9824 = true := by
  decide +kernel
def t9823 : CertTree := (.dual 9998 [(588,p 0xb96b5175d74c831478c41852082902),(294,p 0xb96b5175d544831468c41852082902),(147,p 0x2e5ad45d144f1cc5162906),(368,p 0x5cb5a8ba279a318a),(221,p 0x5cb5a89a279a318a),(3382,p 0x5ad6)] [])
theorem t9823_ok : checkTreeNode 12 85 7 [2,3,6,0,1,0,0,0,0,4,0] [] [] t9823 = true := by
  decide +kernel
def t9822 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t9822_ok : checkTreeNode 12 85 7 [2,3,0,0,1,0,0,0,0,4,0] [6] [] t9822 = true := by
  decide +kernel
def t9787 : CertTree := (.dual 16 [(2,p 0xb9483913c72905922082),(1,p 0xf2c529048a1082)] [])
theorem t9787_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,5,0,4,6,2] [] [] t9787 = true := by
  decide +kernel
def t9786 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t9786_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,5,6,4,0,2] [] [] t9786 = true := by
  decide +kernel
def t9785 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9785_ok : checkTreeNode 12 85 7 [3,0,0,1,0,6,5,0,4,0,2] [] [] t9785 = true := by
  decide +kernel
def t9784 : CertTree := (.dual 10002 [(531,p 0x2e5a925cb41c99062873106962882),(439,p 0x2e5a925c941c88e62873106962882),(151,p 0xb96a48a42068c628631048a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t9784_ok : checkTreeNode 12 85 7 [3,0,0,1,6,0,5,0,4,0,2] [] [] t9784 = true := by
  decide +kernel
def t9783 : CertTree := (.dual 10001 [(60,p 0x2e5a925c941c89e39481ca3162882),(181,p 0x2e5a925c941c89e39481ca3122082),(964,p 0x2e5a925c941c89e314814a3122082),(60,p 0x2e5a9254941c89e314814a3122082),(181,p 0x2e5a924c841c89e314814a3122082),(120,p 0x172d4922420e3cd14a4122082),(121,p 0xb528890838f14a50e1882)] [])
theorem t9783_ok : checkTreeNode 12 85 7 [3,0,6,1,0,0,5,0,4,0,2] [] [] t9783 = true := by
  decide +kernel
def t9782 : CertTree := (.branch false t20812 [(2,t20813),(4,t20814),(5,t20815),(7,t20816),(9,t20817)])
theorem t9782_ok : checkTreeNode 12 85 7 [3,6,0,1,0,0,5,0,4,0,2] [] [] t9782 = true := by
  dsimp only [t9782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20812_ok,t20813_ok,t20814_ok,t20815_ok,t20816_ok,t20817_ok]
  decide +kernel
def t9781 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t9781_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,5,0,4,0,2] [6] [] t9781 = true := by
  decide +kernel
def t9780 : CertTree := (.branch false t20806 [(1,t20807),(2,t20808),(4,t20809),(6,t20810),(7,t20811)])
theorem t9780_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,0,0,4,6,2] [] [] t9780 = true := by
  dsimp only [t9780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20806_ok,t20807_ok,t20808_ok,t20809_ok,t20810_ok,t20811_ok]
  decide +kernel
def t9779 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t9779_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,0,6,4,0,2] [] [] t9779 = true := by
  decide +kernel
def t9778 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9778_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,6,0,4,0,2] [] [] t9778 = true := by
  decide +kernel
def t9777 : CertTree := (.dual 10002 [(531,p 0x2e5a925d724e61072873906962882),(439,p 0x2e5a925d320e60e72873906962882),(151,p 0x2e5a9254739c48a1082),(19,p 0xb96a4931ce70a1082),(15,p 0xb94a4931ce70a1082),(370,p 0xb94a4911ce70a1082),(195,p 0x16a5111ce70a1082),(337,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t9777_ok : checkTreeNode 12 85 7 [3,0,0,1,6,5,0,0,4,0,2] [] [] t9777 = true := by
  decide +kernel
def t9776 : CertTree := (.dual 10001 [(60,p 0x2e5a925d320e61e39481ca3162882),(181,p 0x2e5a925d320e61e39481ca3122082),(964,p 0x2e5a925d320e61e314814a3122082),(60,p 0x2e5a9255320e61e314814a3122082),(181,p 0x2e5a924d120e61e314814a3122082),(120,p 0x172d492288e730d14a4122082),(121,p 0xb5288a239cc14a50e1882)] [])
theorem t9776_ok : checkTreeNode 12 85 7 [3,0,6,1,0,5,0,0,4,0,2] [] [] t9776 = true := by
  decide +kernel
def t9775 : CertTree := (.branch false t20800 [(2,t20801),(4,t20802),(6,t20803),(7,t20804),(9,t20805)])
theorem t9775_ok : checkTreeNode 12 85 7 [3,6,0,1,0,5,0,0,4,0,2] [] [] t9775 = true := by
  dsimp only [t9775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20800_ok,t20801_ok,t20802_ok,t20803_ok,t20804_ok,t20805_ok]
  decide +kernel
def t9774 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t9774_ok : checkTreeNode 12 85 7 [3,0,0,1,0,5,0,0,4,0,2] [6] [] t9774 = true := by
  decide +kernel
def t9773 : CertTree := (.conflictDup 0 2 9 11)
theorem t9773_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,0,4,6,2] [] [] t9773 = true := by
  decide +kernel
def t9772 : CertTree := (.dual 9998 [(83,p 0x2e5a922d482eba6494834618830c2),(84,p 0x2e5a922d482e9a2394834518828c2),(1166,p 0x2e5a922d482689e31482c418820c2),(750,p 0xb52879a294a)] [])
theorem t9772_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,6,4,0,2] [] [] t9772 = true := by
  decide +kernel
def t9771 : CertTree := (.branch false t20794 [(2,t20795),(4,t20796),(5,t20797),(7,t20798),(9,t20799)])
theorem t9771_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,6,0,4,0,2] [] [] t9771 = true := by
  dsimp only [t9771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20794_ok,t20795_ok,t20796_ok,t20797_ok,t20798_ok,t20799_ok]
  decide +kernel
def t9770 : CertTree := (.branch false t20788 [(2,t20789),(4,t20790),(6,t20791),(7,t20792),(9,t20793)])
theorem t9770_ok : checkTreeNode 12 85 7 [3,5,0,1,0,6,0,0,4,0,2] [] [] t9770 = true := by
  dsimp only [t9770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20788_ok,t20789_ok,t20790_ok,t20791_ok,t20792_ok,t20793_ok]
  decide +kernel
def t9769 : CertTree := (.dual 10000 [(179,p 0x2e5a925d74c8314418834618828c2),(892,p 0x2e5a925d344731439882c518828c2),(1608,p 0xb52889e318c)] [])
theorem t9769_ok : checkTreeNode 12 85 7 [3,5,0,1,6,0,0,0,4,0,2] [] [] t9769 = true := by
  decide +kernel
def t9768 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t9768_ok : checkTreeNode 12 85 7 [3,5,6,1,0,0,0,0,4,0,2] [] [] t9768 = true := by
  decide +kernel
def t9767 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9767_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,0,4,0,2] [6] [] t9767 = true := by
  decide +kernel
def t9766 : CertTree := (.dual 20 [(1,p 0x5d13c62905922082),(2,p 0x3cf34529048a1082),(1,p 0xf34529448a1082),(4,p 0xf34529438a1082),(3,p 0xf34529418c6)] [])
theorem t9766_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,0,4,6,5,2] [] [] t9766 = true := by
  decide +kernel
def t9765 : CertTree := (.dual 10003 [(526,p 0x172d281693934482906962882),(527,p 0x172d281693913c72905922082),(526,p 0x631848a1082),(1579,p 0x1084)] [])
theorem t9765_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,6,4,0,5,2] [] [] t9765 = true := by
  decide +kernel
def t9764 : CertTree := (.dual 10004 [(556,p 0x172d282e59cc44829069a2882),(555,p 0x172d282241cc3462905922082),(1667,p 0x1084)] [])
theorem t9764_ok : checkTreeNode 12 85 7 [3,0,0,1,0,6,0,4,0,5,2] [] [] t9764 = true := by
  decide +kernel
def t9763 : CertTree := (.conflictDup 3 5 9 11)
theorem t9763_ok : checkTreeNode 12 85 7 [3,0,0,1,6,0,0,4,0,5,2] [] [] t9763 = true := by
  decide +kernel
def t9762 : CertTree := (.conflictDup 2 4 9 11)
theorem t9762_ok : checkTreeNode 12 85 7 [3,0,6,1,0,0,0,4,0,5,2] [] [] t9762 = true := by
  decide +kernel
def t9761 : CertTree := (.advance 9 11 t20787)
theorem t9761_ok : checkTreeNode 12 85 7 [3,6,0,1,0,0,0,4,0,5,2] [] [] t9761 = true := by
  dsimp only [t9761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20787_ok]
  decide +kernel
def t9760 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t9760_ok : checkTreeNode 12 85 7 [3,0,0,1,0,0,0,4,0,5,2] [6] [] t9760 = true := by
  decide +kernel
def t9759 : CertTree := (.conflictDup 0 2 9 11)
theorem t9759_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,4,0,6,2] [] [] t9759 = true := by
  decide +kernel
def t9758 : CertTree := (.dual 9998 [(83,p 0x2e5a922d482eba6494834618830c2),(84,p 0x2e5a922d482e9a2394834518828c2),(1166,p 0x2e5a922d482689e31482c418820c2),(750,p 0xb52879a294a)] [])
theorem t9758_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,4,6,0,2] [] [] t9758 = true := by
  decide +kernel
def t9757 : CertTree := (.dual 9999 [(833,p 0x2eb96940b49c9a241482c518828c2),(417,p 0x175c94a0896294824418820c2),(417,p 0xb528318c),(833,p 0x5294)] [])
theorem t9757_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,6,4,0,0,2] [] [] t9757 = true := by
  decide +kernel
def t9756 : CertTree := (.dual 17 [(1,p 0x2eb96941724e622414834618828c2),(1,p 0x2eb96941320e61a314824418820c2)] [])
theorem t9756_ok : checkTreeNode 12 85 7 [3,5,0,1,0,6,0,4,0,0,2] [] [] t9756 = true := by
  decide +kernel
def t9755 : CertTree := (.dual 17 [(1,p 0x2eb9694174c8314418834618828c2),(1,p 0x2eb969413446314318824418820c2)] [])
theorem t9755_ok : checkTreeNode 12 85 7 [3,5,0,1,6,0,0,4,0,0,2] [] [] t9755 = true := by
  decide +kernel
def t9754 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t9754_ok : checkTreeNode 12 85 7 [3,5,6,1,0,0,0,4,0,0,2] [] [] t9754 = true := by
  decide +kernel
def t9753 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t9753_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,4,0,0,2] [6] [] t9753 = true := by
  decide +kernel
def t3930 : CertTree := (.branch false t9822 [(2,t9823),(3,t9824),(5,t9825),(6,t9826),(7,t9827),(8,t9828),(10,t9829)])
theorem t3930_ok : checkTreeNode 12 85 6 [2,3,0,0,1,0,0,0,0,4,0] [] [] t3930 = true := by
  dsimp only [t3930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9822_ok,t9823_ok,t9824_ok,t9825_ok,t9826_ok,t9827_ok,t9828_ok,t9829_ok]
  decide +kernel
def t3904 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t3904_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,0,4,5,2] [] [] t3904 = true := by
  decide +kernel
def t3903 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3903_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,5,4,0,2] [] [] t3903 = true := by
  decide +kernel
def t3902 : CertTree := (.branch false t9781 [(1,t9782),(2,t9783),(4,t9784),(5,t9785),(7,t9786),(9,t9787)])
theorem t3902_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,5,0,4,0,2] [] [] t3902 = true := by
  dsimp only [t3902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9781_ok,t9782_ok,t9783_ok,t9784_ok,t9785_ok,t9786_ok,t9787_ok]
  decide +kernel
def t3901 : CertTree := (.branch false t9774 [(1,t9775),(2,t9776),(4,t9777),(6,t9778),(7,t9779),(9,t9780)])
theorem t3901_ok : checkTreeNode 12 85 6 [3,0,0,1,0,5,0,0,4,0,2] [] [] t3901 = true := by
  dsimp only [t3901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9774_ok,t9775_ok,t9776_ok,t9777_ok,t9778_ok,t9779_ok,t9780_ok]
  decide +kernel
def t3900 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t3900_ok : checkTreeNode 12 85 6 [3,0,0,1,5,0,0,0,4,0,2] [] [] t3900 = true := by
  decide +kernel
def t3899 : CertTree := (.dual 10002 [(294,p 0x5cb524bae99e39481ca3162882),(294,p 0x5cb524ba689e314818a3122082),(588,p 0x5cb524ba689e314814a3122082),(295,p 0x5cb5249a279a294814a3122082),(294,p 0xb96a48f1cc60a1082)] [])
theorem t3899_ok : checkTreeNode 12 85 6 [3,0,5,1,0,0,0,0,4,0,2] [] [] t3899 = true := by
  decide +kernel
def t3898 : CertTree := (.branch false t9767 [(2,t9768),(4,t9769),(5,t9770),(6,t9771),(7,t9772),(9,t9773)])
theorem t3898_ok : checkTreeNode 12 85 6 [3,5,0,1,0,0,0,0,4,0,2] [] [] t3898 = true := by
  dsimp only [t3898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9767_ok,t9768_ok,t9769_ok,t9770_ok,t9771_ok,t9772_ok,t9773_ok]
  decide +kernel
def t3897 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t3897_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,0,4,0,2] [5] [] t3897 = true := by
  decide +kernel
def t3896 : CertTree := (.branch false t9760 [(1,t9761),(2,t9762),(4,t9763),(5,t9764),(6,t9765),(8,t9766)])
theorem t3896_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,4,0,5,2] [] [] t3896 = true := by
  dsimp only [t3896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9760_ok,t9761_ok,t9762_ok,t9763_ok,t9764_ok,t9765_ok,t9766_ok]
  decide +kernel
def t3895 : CertTree := (.dual 10001 [(229,p 0x5cb5245a905d34c82906962882),(321,p 0x5cb5245a905533c62905922082),(505,p 0x5cb5245a904d13462905922082),(482,p 0x5cb5245a904cf34629048e1882),(550,p 0xd14a50a1082),(92,p 0x14a50a1082)] [])
theorem t3895_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,4,5,0,2] [] [] t3895 = true := by
  decide +kernel
def t3894 : CertTree := (.dual 10 [(1,p 0x5d72d281693934472905962882),(1,p 0x16a50631838a1082)] [])
theorem t3894_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,5,4,0,0,2] [] [] t3894 = true := by
  decide +kernel
def t3893 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t3893_ok : checkTreeNode 12 85 6 [3,0,0,1,0,5,0,4,0,0,2] [] [] t3893 = true := by
  decide +kernel
def t3892 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t3892_ok : checkTreeNode 12 85 6 [3,0,0,1,5,0,0,4,0,0,2] [] [] t3892 = true := by
  decide +kernel
def t3891 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t3891_ok : checkTreeNode 12 85 6 [3,0,5,1,0,0,0,4,0,0,2] [] [] t3891 = true := by
  decide +kernel
def t3890 : CertTree := (.branch false t9753 [(2,t9754),(4,t9755),(5,t9756),(6,t9757),(8,t9758),(9,t9759)])
theorem t3890_ok : checkTreeNode 12 85 6 [3,5,0,1,0,0,0,4,0,0,2] [] [] t3890 = true := by
  dsimp only [t3890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9753_ok,t9754_ok,t9755_ok,t9756_ok,t9757_ok,t9758_ok,t9759_ok]
  decide +kernel
def t3889 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t3889_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,4,0,0,2] [5] [] t3889 = true := by
  decide +kernel
def t1322 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e6962882),(1,p 0x2e5ad45d74d11cc51a5922082),(2,p 0x2e5ad45d74511cc51a4922082),(3,p 0x2e5ad45d144f18c51638e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1322_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,0,3,0] [4] [] t1322 = true := by
  decide +kernel
def t1293 : CertTree := (.advance 0 2 t3930)
theorem t1293_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,0,0,0,4,0] [] [] t1293 = true := by
  dsimp only [t1293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3930_ok]
  decide +kernel
def t1292 : CertTree := (.dual 10000 [(588,p 0x175cb524bae992628f34518828c2),(196,p 0x175cb524baa78e628f2c518828c2),(785,p 0x175cb52499e78c628b1c318818c2),(784,p 0x2e5294),(3137,p 0x5ad6)] [])
theorem t1292_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,0,0,4,0,0] [] [] t1292 = true := by
  decide +kernel
def t1291 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t1291_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,0,4,0,0,0] [] [] t1291 = true := by
  decide +kernel
def t1290 : CertTree := (.dual 10000 [(833,p 0x175d75cb41c890628f2c518828c2),(834,p 0x175d744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t1290_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,4,0,0,0,0] [] [] t1290 = true := by
  decide +kernel
def t1289 : CertTree := (.conflictDup 0 2 4 6)
theorem t1289_ok : checkTreeNode 12 85 5 [2,3,0,0,1,4,0,0,0,0,0] [] [] t1289 = true := by
  decide +kernel
def t1288 : CertTree := (.conflictDup 0 2 3 5)
theorem t1288_ok : checkTreeNode 12 85 5 [2,3,0,4,1,0,0,0,0,0,0] [] [] t1288 = true := by
  decide +kernel
def t1287 : CertTree := (.dual 9999 [(588,p 0x175d75d74c831478c41852082902),(294,p 0x175d75d544831468c41852082902),(147,p 0x5d75d144f1cc5162906),(368,p 0xbaeba279a318a),(221,p 0xbae9a279a318a),(735,p 0x2e5294),(2647,p 0x5ad6)] [])
theorem t1287_ok : checkTreeNode 12 85 5 [2,3,4,0,1,0,0,0,0,0,0] [] [] t1287 = true := by
  decide +kernel
def t1286 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t1286_ok : checkTreeNode 12 85 5 [2,3,0,0,1,0,0,0,0,0,0] [4] [] t1286 = true := by
  decide +kernel
def t1266 : CertTree := (.branch false t3897 [(1,t3898),(2,t3899),(4,t3900),(5,t3901),(6,t3902),(7,t3903),(9,t3904)])
theorem t1266_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,0,4,0,2] [] [] t1266 = true := by
  dsimp only [t1266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3897_ok,t3898_ok,t3899_ok,t3900_ok,t3901_ok,t3902_ok,t3903_ok,t3904_ok]
  decide +kernel
def t1265 : CertTree := (.branch false t3889 [(1,t3890),(2,t3891),(4,t3892),(5,t3893),(6,t3894),(8,t3895),(9,t3896)])
theorem t1265_ok : checkTreeNode 12 85 5 [3,0,0,1,0,0,0,4,0,0,2] [] [] t1265 = true := by
  dsimp only [t1265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3889_ok,t3890_ok,t3891_ok,t3892_ok,t3893_ok,t3894_ok,t3895_ok,t3896_ok]
  decide +kernel
end Pure12L85
