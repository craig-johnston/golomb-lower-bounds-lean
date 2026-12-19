import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229896 : CertTree := (.conflictDup 1 5 5 10)
theorem t229896_ok : checkTreeNode 11 72 18 [1,4,17,12,2,11,8,7,3,6] [] [] t229896 = true := by
  decide +kernel
def t229895 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229895_ok : checkTreeNode 11 72 18 [1,4,0,12,2,11,8,7,3,6] [17] [] t229895 = true := by
  decide +kernel
def t229894 : CertTree := (.conflictDup 2 5 5 9)
theorem t229894_ok : checkTreeNode 11 72 18 [1,4,17,11,2,12,8,7,3,6] [] [] t229894 = true := by
  decide +kernel
def t229893 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229893_ok : checkTreeNode 11 72 18 [1,4,0,11,2,12,8,7,3,6] [17] [] t229893 = true := by
  decide +kernel
def t228629 : CertTree := (.branch false t229895 [(2,t229896)])
theorem t228629_ok : checkTreeNode 11 72 17 [1,4,0,12,2,11,8,7,3,6] [] [] t228629 = true := by
  dsimp only [t228629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229895_ok,t229896_ok]
  decide +kernel
def t228628 : CertTree := (.branch false t229893 [(2,t229894)])
theorem t228628_ok : checkTreeNode 11 72 17 [1,4,0,11,2,12,8,7,3,6] [] [] t228628 = true := by
  dsimp only [t228628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229893_ok,t229894_ok]
  decide +kernel
def t226115 : CertTree := (.advance 7 10 t228629)
theorem t226115_ok : checkTreeNode 11 72 16 [1,4,0,12,2,11,8,7,3,6] [] [] t226115 = true := by
  dsimp only [t226115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228629_ok]
  decide +kernel
def t226114 : CertTree := (.advance 7 10 t228628)
theorem t226114_ok : checkTreeNode 11 72 16 [1,4,0,11,2,12,8,7,3,6] [] [] t226114 = true := by
  dsimp only [t226114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228628_ok]
  decide +kernel
def t226113 : CertTree := (.conflictDup 0 4 6 10)
theorem t226113_ok : checkTreeNode 11 72 16 [1,4,7,15,2,14,8,10,3,6] [] [] t226113 = true := by
  decide +kernel
def t226112 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226112_ok : checkTreeNode 11 72 16 [1,4,7,0,2,14,8,10,3,6] [15] [] t226112 = true := by
  decide +kernel
def t220997 : CertTree := (.conflictDup 0 4 7 10)
theorem t220997_ok : checkTreeNode 11 72 15 [1,4,14,6,2,9,7,12,10,3] [] [] t220997 = true := by
  decide +kernel
def t220996 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220996_ok : checkTreeNode 11 72 15 [1,4,0,6,2,9,7,12,10,3] [14] [] t220996 = true := by
  decide +kernel
def t220995 : CertTree := (.conflictDup 0 4 7 10)
theorem t220995_ok : checkTreeNode 11 72 15 [1,4,14,6,2,7,11,12,10,3] [] [] t220995 = true := by
  decide +kernel
def t220994 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220994_ok : checkTreeNode 11 72 15 [1,4,0,6,2,7,11,12,10,3] [14] [] t220994 = true := by
  decide +kernel
def t220993 : CertTree := (.conflictDup 3 5 8 10)
theorem t220993_ok : checkTreeNode 11 72 15 [1,4,6,14,2,7,8,12,13,3] [] [] t220993 = true := by
  decide +kernel
def t220992 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220992_ok : checkTreeNode 11 72 15 [1,4,6,0,2,7,8,12,13,3] [14] [] t220992 = true := by
  decide +kernel
def t220954 : CertTree := (.advance 6 8 t226115)
theorem t220954_ok : checkTreeNode 11 72 15 [1,4,0,12,2,11,8,7,3,6] [] [] t220954 = true := by
  dsimp only [t220954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226115_ok]
  decide +kernel
def t220953 : CertTree := (.advance 6 8 t226114)
theorem t220953_ok : checkTreeNode 11 72 15 [1,4,0,11,2,12,8,7,3,6] [] [] t220953 = true := by
  dsimp only [t220953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226114_ok]
  decide +kernel
def t220952 : CertTree := (.branch false t226112 [(3,t226113)])
theorem t220952_ok : checkTreeNode 11 72 15 [1,4,7,0,2,14,8,10,3,6] [] [] t220952 = true := by
  dsimp only [t220952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226112_ok,t226113_ok]
  decide +kernel
def t220951 : CertTree := (.conflictDup 1 5 6 10)
theorem t220951_ok : checkTreeNode 11 72 15 [1,4,7,14,2,0,8,10,3,6] [] [] t220951 = true := by
  decide +kernel
def t220950 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t220950_ok : checkTreeNode 11 72 15 [1,4,7,0,2,0,8,10,3,6] [14] [] t220950 = true := by
  decide +kernel
def t209188 : CertTree := (.conflictDup 5 7 7 10)
theorem t209188_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,13,12,7,3] [] [] t209188 = true := by
  decide +kernel
def t209187 : CertTree := (.conflictDup 2 4 7 9)
theorem t209187_ok : checkTreeNode 11 72 14 [1,4,13,6,2,9,0,12,7,3] [] [] t209187 = true := by
  decide +kernel
def t209186 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t209186_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,0,12,7,3] [13] [] t209186 = true := by
  decide +kernel
def t209185 : CertTree := (.conflictDup 4 7 7 10)
theorem t209185_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,12,13,7,3] [] [] t209185 = true := by
  decide +kernel
def t209184 : CertTree := (.conflictDup 2 5 5 7)
theorem t209184_ok : checkTreeNode 11 72 14 [1,4,13,6,2,9,12,0,7,3] [] [] t209184 = true := by
  decide +kernel
def t209183 : CertTree := (.dual 1 [] [])
theorem t209183_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,12,0,7,3] [13] [] t209183 = true := by
  decide +kernel
def t209182 : CertTree := (.conflictDup 1 4 7 10)
theorem t209182_ok : checkTreeNode 11 72 14 [1,4,13,6,2,10,7,9,11,3] [] [] t209182 = true := by
  decide +kernel
def t209181 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209181_ok : checkTreeNode 11 72 14 [1,4,0,6,2,10,7,9,11,3] [13] [] t209181 = true := by
  decide +kernel
def t209180 : CertTree := (.branch false t220996 [(2,t220997)])
theorem t209180_ok : checkTreeNode 11 72 14 [1,4,0,6,2,9,7,12,10,3] [] [] t209180 = true := by
  dsimp only [t209180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220996_ok,t220997_ok]
  decide +kernel
def t209179 : CertTree := (.branch false t220994 [(2,t220995)])
theorem t209179_ok : checkTreeNode 11 72 14 [1,4,0,6,2,7,11,12,10,3] [] [] t209179 = true := by
  dsimp only [t209179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220994_ok,t220995_ok]
  decide +kernel
def t209178 : CertTree := (.conflictDup 0 5 7 10)
theorem t209178_ok : checkTreeNode 11 72 14 [1,4,13,6,2,7,10,12,11,3] [] [] t209178 = true := by
  decide +kernel
def t209177 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209177_ok : checkTreeNode 11 72 14 [1,4,0,6,2,7,10,12,11,3] [13] [] t209177 = true := by
  decide +kernel
def t209176 : CertTree := (.conflictDup 4 6 6 8)
theorem t209176_ok : checkTreeNode 11 72 14 [1,4,6,0,2,13,8,7,9,3] [] [] t209176 = true := by
  decide +kernel
def t209175 : CertTree := (.conflictDup 2 4 7 10)
theorem t209175_ok : checkTreeNode 11 72 14 [1,4,6,13,2,0,8,7,9,3] [] [] t209175 = true := by
  decide +kernel
def t209174 : CertTree := (.dual 10001 [(667,p 0x44831468a41852082902),(666,p 0x1e398a2c520c2904),(1334,p 0x1a318a)] [])
theorem t209174_ok : checkTreeNode 11 72 14 [1,4,6,0,2,0,8,7,9,3] [13] [] t209174 = true := by
  decide +kernel
def t209173 : CertTree := (.conflictDup 5 7 7 10)
theorem t209173_ok : checkTreeNode 11 72 14 [1,4,6,0,2,13,7,8,9,3] [] [] t209173 = true := by
  decide +kernel
def t209172 : CertTree := (.conflictDup 0 4 6 9)
theorem t209172_ok : checkTreeNode 11 72 14 [1,4,6,13,2,0,7,8,9,3] [] [] t209172 = true := by
  decide +kernel
def t209171 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t209171_ok : checkTreeNode 11 72 14 [1,4,6,0,2,0,7,8,9,3] [13] [] t209171 = true := by
  decide +kernel
def t209170 : CertTree := (.conflictDup 5 7 7 9)
theorem t209170_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,13,8,12,3] [] [] t209170 = true := by
  decide +kernel
def t209169 : CertTree := (.conflictDup 3 5 8 10)
theorem t209169_ok : checkTreeNode 11 72 14 [1,4,6,13,2,7,0,8,12,3] [] [] t209169 = true := by
  decide +kernel
def t209168 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t209168_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,0,8,12,3] [13] [] t209168 = true := by
  decide +kernel
def t209167 : CertTree := (.conflictDup 4 7 7 9)
theorem t209167_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,12,8,13,3] [] [] t209167 = true := by
  decide +kernel
def t209166 : CertTree := (.conflictDup 2 4 5 7)
theorem t209166_ok : checkTreeNode 11 72 14 [1,4,6,13,2,7,12,8,0,3] [] [] t209166 = true := by
  decide +kernel
def t209165 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t209165_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,12,8,0,3] [13] [] t209165 = true := by
  decide +kernel
def t209164 : CertTree := (.branch false t220992 [(3,t220993)])
theorem t209164_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,8,12,13,3] [] [] t209164 = true := by
  dsimp only [t209164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220992_ok,t220993_ok]
  decide +kernel
def t209163 : CertTree := (.conflictDup 3 5 5 7)
theorem t209163_ok : checkTreeNode 11 72 14 [1,4,6,13,2,7,8,12,0,3] [] [] t209163 = true := by
  decide +kernel
def t209162 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t209162_ok : checkTreeNode 11 72 14 [1,4,6,0,2,7,8,12,0,3] [13] [] t209162 = true := by
  decide +kernel
def t209082 : CertTree := (.advance 3 5 t220954)
theorem t209082_ok : checkTreeNode 11 72 14 [1,4,0,12,2,11,8,7,3,6] [] [] t209082 = true := by
  dsimp only [t209082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220954_ok]
  decide +kernel
def t209081 : CertTree := (.advance 4 6 t220953)
theorem t209081_ok : checkTreeNode 11 72 14 [1,4,0,11,2,12,8,7,3,6] [] [] t209081 = true := by
  dsimp only [t209081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220953_ok]
  decide +kernel
def t209080 : CertTree := (.conflictDup 4 6 6 8)
theorem t209080_ok : checkTreeNode 11 72 14 [1,4,0,10,2,13,7,8,3,6] [] [] t209080 = true := by
  decide +kernel
def t209079 : CertTree := (.conflictDup 1 3 7 10)
theorem t209079_ok : checkTreeNode 11 72 14 [1,4,13,10,2,0,7,8,3,6] [] [] t209079 = true := by
  decide +kernel
def t209078 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209078_ok : checkTreeNode 11 72 14 [1,4,0,10,2,0,7,8,3,6] [13] [] t209078 = true := by
  decide +kernel
def t209077 : CertTree := (.branch false t220950 [(3,t220951),(5,t220952)])
theorem t209077_ok : checkTreeNode 11 72 14 [1,4,7,0,2,0,8,10,3,6] [] [] t209077 = true := by
  dsimp only [t209077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220950_ok,t220951_ok,t220952_ok]
  decide +kernel
def t186632 : CertTree := (.conflictDup 3 6 6 8)
theorem t186632_ok : checkTreeNode 11 72 13 [1,4,0,6,2,12,11,9,7,3] [] [] t186632 = true := by
  decide +kernel
def t186631 : CertTree := (.conflictDup 1 3 7 9)
theorem t186631_ok : checkTreeNode 11 72 13 [1,4,12,6,2,0,11,9,7,3] [] [] t186631 = true := by
  decide +kernel
def t186630 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186630_ok : checkTreeNode 11 72 13 [1,4,0,6,2,0,11,9,7,3] [12] [] t186630 = true := by
  decide +kernel
def t186629 : CertTree := (.conflictDup 5 7 7 10)
theorem t186629_ok : checkTreeNode 11 72 13 [1,4,0,6,2,12,9,11,7,3] [] [] t186629 = true := by
  decide +kernel
def t186628 : CertTree := (.conflictDup 2 4 7 9)
theorem t186628_ok : checkTreeNode 11 72 13 [1,4,12,6,2,0,9,11,7,3] [] [] t186628 = true := by
  decide +kernel
def t186627 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186627_ok : checkTreeNode 11 72 13 [1,4,0,6,2,0,9,11,7,3] [12] [] t186627 = true := by
  decide +kernel
def t186626 : CertTree := (.conflictDup 4 7 7 10)
theorem t186626_ok : checkTreeNode 11 72 13 [1,4,0,6,2,11,9,12,7,3] [] [] t186626 = true := by
  decide +kernel
def t186625 : CertTree := (.conflictDup 2 5 5 7)
theorem t186625_ok : checkTreeNode 11 72 13 [1,4,12,6,2,11,9,0,7,3] [] [] t186625 = true := by
  decide +kernel
def t186624 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t186624_ok : checkTreeNode 11 72 13 [1,4,0,6,2,11,9,0,7,3] [12] [] t186624 = true := by
  decide +kernel
def t186623 : CertTree := (.conflictDup 0 4 7 10)
theorem t186623_ok : checkTreeNode 11 72 13 [1,4,11,6,2,0,9,12,7,3] [] [] t186623 = true := by
  decide +kernel
def t186622 : CertTree := (.conflictDup 1 4 5 7)
theorem t186622_ok : checkTreeNode 11 72 13 [1,4,11,6,2,12,9,0,7,3] [] [] t186622 = true := by
  decide +kernel
def t186621 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186621_ok : checkTreeNode 11 72 13 [1,4,11,6,2,0,9,0,7,3] [12] [] t186621 = true := by
  decide +kernel
def t186620 : CertTree := (.branch false t209186 [(2,t209187),(6,t209188)])
theorem t186620_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,0,12,7,3] [] [] t186620 = true := by
  dsimp only [t186620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209186_ok,t209187_ok,t209188_ok]
  decide +kernel
def t186619 : CertTree := (.branch false t209183 [(2,t209184),(7,t209185)])
theorem t186619_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,12,0,7,3] [] [] t186619 = true := by
  dsimp only [t186619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209183_ok,t209184_ok,t209185_ok]
  decide +kernel
def t186618 : CertTree := (.conflictDup 0 3 3 6)
theorem t186618_ok : checkTreeNode 11 72 13 [1,4,12,6,2,9,0,0,7,3] [] [] t186618 = true := by
  decide +kernel
def t186617 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t186617_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,0,0,7,3] [12] [] t186617 = true := by
  decide +kernel
def t186616 : CertTree := (.branch false t209181 [(2,t209182)])
theorem t186616_ok : checkTreeNode 11 72 13 [1,4,0,6,2,10,7,9,11,3] [] [] t186616 = true := by
  dsimp only [t186616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209181_ok,t209182_ok]
  decide +kernel
def t186615 : CertTree := (.advance 8 10 t209180)
theorem t186615_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,7,12,10,3] [] [] t186615 = true := by
  dsimp only [t186615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209180_ok]
  decide +kernel
def t186614 : CertTree := (.conflictDup 1 3 5 7)
theorem t186614_ok : checkTreeNode 11 72 13 [1,4,12,6,2,9,7,0,10,3] [] [] t186614 = true := by
  decide +kernel
def t186613 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186613_ok : checkTreeNode 11 72 13 [1,4,0,6,2,9,7,0,10,3] [12] [] t186613 = true := by
  decide +kernel
def t186612 : CertTree := (.conflictDup 4 7 7 9)
theorem t186612_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,12,11,10,3] [] [] t186612 = true := by
  decide +kernel
def t186611 : CertTree := (.conflictDup 1 5 7 10)
theorem t186611_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,0,11,10,3] [] [] t186611 = true := by
  decide +kernel
def t186610 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186610_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,0,11,10,3] [12] [] t186610 = true := by
  decide +kernel
def t186609 : CertTree := (.advance 8 10 t209179)
theorem t186609_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,11,12,10,3] [] [] t186609 = true := by
  dsimp only [t186609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209179_ok]
  decide +kernel
def t186608 : CertTree := (.conflictDup 2 4 5 7)
theorem t186608_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,11,0,10,3] [] [] t186608 = true := by
  decide +kernel
def t186607 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186607_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,11,0,10,3] [12] [] t186607 = true := by
  decide +kernel
def t186606 : CertTree := (.conflictDup 4 7 7 9)
theorem t186606_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,12,10,11,3] [] [] t186606 = true := by
  decide +kernel
def t186605 : CertTree := (.conflictDup 1 5 7 10)
theorem t186605_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,0,10,11,3] [] [] t186605 = true := by
  decide +kernel
def t186604 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186604_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,0,10,11,3] [12] [] t186604 = true := by
  decide +kernel
def t186603 : CertTree := (.conflictDup 3 6 8 10)
theorem t186603_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,11,10,12,3] [] [] t186603 = true := by
  decide +kernel
def t186602 : CertTree := (.conflictDup 2 4 5 7)
theorem t186602_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,11,10,0,3] [] [] t186602 = true := by
  decide +kernel
def t186601 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186601_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,11,10,0,3] [12] [] t186601 = true := by
  decide +kernel
def t186600 : CertTree := (.branch false t209177 [(2,t209178)])
theorem t186600_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,10,12,11,3] [] [] t186600 = true := by
  dsimp only [t186600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209177_ok,t209178_ok]
  decide +kernel
def t186599 : CertTree := (.conflictDup 0 3 5 7)
theorem t186599_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,10,0,11,3] [] [] t186599 = true := by
  decide +kernel
def t186598 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t186598_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,10,0,11,3] [12] [] t186598 = true := by
  decide +kernel
def t186597 : CertTree := (.conflictDup 3 6 8 10)
theorem t186597_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,10,11,12,3] [] [] t186597 = true := by
  decide +kernel
def t186596 : CertTree := (.conflictDup 0 3 5 7)
theorem t186596_ok : checkTreeNode 11 72 13 [1,4,12,6,2,7,10,11,0,3] [] [] t186596 = true := by
  decide +kernel
def t186595 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186595_ok : checkTreeNode 11 72 13 [1,4,0,6,2,7,10,11,0,3] [12] [] t186595 = true := by
  decide +kernel
def t186594 : CertTree := (.branch false t209174 [(3,t209175),(5,t209176)])
theorem t186594_ok : checkTreeNode 11 72 13 [1,4,6,0,2,0,8,7,9,3] [] [] t186594 = true := by
  dsimp only [t186594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209174_ok,t209175_ok,t209176_ok]
  decide +kernel
def t186593 : CertTree := (.branch false t209171 [(3,t209172),(5,t209173)])
theorem t186593_ok : checkTreeNode 11 72 13 [1,4,6,0,2,0,7,8,9,3] [] [] t186593 = true := by
  dsimp only [t186593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209171_ok,t209172_ok,t209173_ok]
  decide +kernel
def t186592 : CertTree := (.branch false t209168 [(3,t209169),(6,t209170)])
theorem t186592_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,0,8,12,3] [] [] t186592 = true := by
  dsimp only [t186592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209168_ok,t209169_ok,t209170_ok]
  decide +kernel
def t186591 : CertTree := (.branch false t209165 [(3,t209166),(8,t209167)])
theorem t186591_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,12,8,0,3] [] [] t186591 = true := by
  dsimp only [t186591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209165_ok,t209166_ok,t209167_ok]
  decide +kernel
def t186590 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t186590_ok : checkTreeNode 11 72 13 [1,4,6,12,2,7,0,8,0,3] [] [] t186590 = true := by
  decide +kernel
def t186589 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t186589_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,0,8,0,3] [12] [] t186589 = true := by
  decide +kernel
def t186588 : CertTree := (.conflictDup 5 7 8 10)
theorem t186588_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,8,0,12,3] [] [] t186588 = true := by
  decide +kernel
def t186587 : CertTree := (.branch false t209162 [(3,t209163),(8,t209164)])
theorem t186587_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,8,12,0,3] [] [] t186587 = true := by
  dsimp only [t186587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209162_ok,t209163_ok,t209164_ok]
  decide +kernel
def t186586 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t186586_ok : checkTreeNode 11 72 13 [1,4,6,12,2,7,8,0,0,3] [] [] t186586 = true := by
  decide +kernel
def t186585 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t186585_ok : checkTreeNode 11 72 13 [1,4,6,0,2,7,8,0,0,3] [12] [] t186585 = true := by
  decide +kernel
def t186455 : CertTree := (.advance 4 6 t209082)
theorem t186455_ok : checkTreeNode 11 72 13 [1,4,0,12,2,11,8,7,3,6] [] [] t186455 = true := by
  dsimp only [t186455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209082_ok]
  decide +kernel
def t186454 : CertTree := (.conflictDup 1 3 7 10)
theorem t186454_ok : checkTreeNode 11 72 13 [1,4,12,0,2,11,8,7,3,6] [] [] t186454 = true := by
  decide +kernel
def t186453 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186453_ok : checkTreeNode 11 72 13 [1,4,0,0,2,11,8,7,3,6] [12] [] t186453 = true := by
  decide +kernel
def t186452 : CertTree := (.advance 3 5 t209081)
theorem t186452_ok : checkTreeNode 11 72 13 [1,4,0,11,2,12,8,7,3,6] [] [] t186452 = true := by
  dsimp only [t186452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209081_ok]
  decide +kernel
def t186451 : CertTree := (.conflictDup 1 3 7 10)
theorem t186451_ok : checkTreeNode 11 72 13 [1,4,12,11,2,0,8,7,3,6] [] [] t186451 = true := by
  decide +kernel
def t186450 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186450_ok : checkTreeNode 11 72 13 [1,4,0,11,2,0,8,7,3,6] [12] [] t186450 = true := by
  decide +kernel
def t186449 : CertTree := (.branch false t209078 [(2,t209079),(5,t209080)])
theorem t186449_ok : checkTreeNode 11 72 13 [1,4,0,10,2,0,7,8,3,6] [] [] t186449 = true := by
  dsimp only [t186449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209078_ok,t209079_ok,t209080_ok]
  decide +kernel
def t186448 : CertTree := (.conflictDup 3 5 7 9)
theorem t186448_ok : checkTreeNode 11 72 13 [1,4,0,12,2,8,7,11,3,6] [] [] t186448 = true := by
  decide +kernel
def t186447 : CertTree := (.conflictDup 0 3 4 7)
theorem t186447_ok : checkTreeNode 11 72 13 [1,4,12,0,2,8,7,11,3,6] [] [] t186447 = true := by
  decide +kernel
def t186446 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186446_ok : checkTreeNode 11 72 13 [1,4,0,0,2,8,7,11,3,6] [12] [] t186446 = true := by
  decide +kernel
def t186445 : CertTree := (.conflictDup 3 6 7 10)
theorem t186445_ok : checkTreeNode 11 72 13 [1,4,0,11,2,8,7,12,3,6] [] [] t186445 = true := by
  decide +kernel
def t186444 : CertTree := (.conflictDup 0 3 4 7)
theorem t186444_ok : checkTreeNode 11 72 13 [1,4,12,11,2,8,7,0,3,6] [] [] t186444 = true := by
  decide +kernel
def t186443 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t186443_ok : checkTreeNode 11 72 13 [1,4,0,11,2,8,7,0,3,6] [12] [] t186443 = true := by
  decide +kernel
def t186442 : CertTree := (.conflictDup 4 6 7 9)
theorem t186442_ok : checkTreeNode 11 72 13 [1,4,0,8,2,12,7,11,3,6] [] [] t186442 = true := by
  decide +kernel
def t186441 : CertTree := (.conflictDup 2 4 7 10)
theorem t186441_ok : checkTreeNode 11 72 13 [1,4,12,8,2,0,7,11,3,6] [] [] t186441 = true := by
  decide +kernel
def t186440 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186440_ok : checkTreeNode 11 72 13 [1,4,0,8,2,0,7,11,3,6] [12] [] t186440 = true := by
  decide +kernel
def t186439 : CertTree := (.conflictDup 3 6 7 10)
theorem t186439_ok : checkTreeNode 11 72 13 [1,4,0,8,2,11,7,12,3,6] [] [] t186439 = true := by
  decide +kernel
def t186438 : CertTree := (.conflictDup 2 4 4 7)
theorem t186438_ok : checkTreeNode 11 72 13 [1,4,12,8,2,11,7,0,3,6] [] [] t186438 = true := by
  decide +kernel
def t186437 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t186437_ok : checkTreeNode 11 72 13 [1,4,0,8,2,11,7,0,3,6] [12] [] t186437 = true := by
  decide +kernel
def t186436 : CertTree := (.conflictDup 2 5 7 10)
theorem t186436_ok : checkTreeNode 11 72 13 [1,4,11,8,2,0,7,12,3,6] [] [] t186436 = true := by
  decide +kernel
def t186435 : CertTree := (.conflictDup 2 4 5 7)
theorem t186435_ok : checkTreeNode 11 72 13 [1,4,11,8,2,12,7,0,3,6] [] [] t186435 = true := by
  decide +kernel
def t186434 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186434_ok : checkTreeNode 11 72 13 [1,4,11,8,2,0,7,0,3,6] [12] [] t186434 = true := by
  decide +kernel
def t186433 : CertTree := (.advance 7 9 t209077)
theorem t186433_ok : checkTreeNode 11 72 13 [1,4,7,0,2,0,8,10,3,6] [] [] t186433 = true := by
  dsimp only [t186433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209077_ok]
  decide +kernel
def t155359 : CertTree := (.branch false t186630 [(2,t186631),(5,t186632)])
theorem t155359_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,11,9,7,3] [] [] t155359 = true := by
  dsimp only [t155359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186630_ok,t186631_ok,t186632_ok]
  decide +kernel
def t155358 : CertTree := (.conflictDup 3 6 7 10)
theorem t155358_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,0,9,7,3] [] [] t155358 = true := by
  decide +kernel
def t155357 : CertTree := (.conflictDup 2 5 7 10)
theorem t155357_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,0,9,7,3] [] [] t155357 = true := by
  decide +kernel
def t155356 : CertTree := (.dual 10000 [(1111,p 0x133c731431882c518828c2),(4445,p 0x1e318c)] [])
theorem t155356_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,0,9,7,3] [11] [] t155356 = true := by
  decide +kernel
def t155355 : CertTree := (.branch false t186627 [(2,t186628),(5,t186629)])
theorem t155355_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,9,11,7,3] [] [] t155355 = true := by
  dsimp only [t155355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186627_ok,t186628_ok,t186629_ok]
  decide +kernel
def t155354 : CertTree := (.branch false t186624 [(2,t186625),(7,t186626)])
theorem t155354_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,9,0,7,3] [] [] t155354 = true := by
  dsimp only [t155354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186624_ok,t186625_ok,t186626_ok]
  decide +kernel
def t155353 : CertTree := (.branch false t186621 [(5,t186622),(7,t186623)])
theorem t155353_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,9,0,7,3] [] [] t155353 = true := by
  dsimp only [t155353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186621_ok,t186622_ok,t186623_ok]
  decide +kernel
def t155352 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t155352_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,9,0,7,3] [11] [] t155352 = true := by
  decide +kernel
def t155351 : CertTree := (.branch false t186617 [(2,t186618),(6,t186619),(7,t186620)])
theorem t155351_ok : checkTreeNode 11 72 12 [1,4,0,6,2,9,0,0,7,3] [] [] t155351 = true := by
  dsimp only [t155351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186617_ok,t186618_ok,t186619_ok,t186620_ok]
  decide +kernel
def t155350 : CertTree := (.conflictDup 3 6 7 10)
theorem t155350_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,10,7,9,3] [] [] t155350 = true := by
  decide +kernel
def t155349 : CertTree := (.conflictDup 2 5 7 10)
theorem t155349_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,10,7,9,3] [] [] t155349 = true := by
  decide +kernel
def t155348 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155348_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,10,7,9,3] [11] [] t155348 = true := by
  decide +kernel
def t155347 : CertTree := (.conflictDup 4 6 8 10)
theorem t155347_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,9,7,10,3] [] [] t155347 = true := by
  decide +kernel
def t155346 : CertTree := (.conflictDup 2 4 7 9)
theorem t155346_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,9,7,10,3] [] [] t155346 = true := by
  decide +kernel
def t155345 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155345_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,9,7,10,3] [11] [] t155345 = true := by
  decide +kernel
def t155344 : CertTree := (.conflictDup 4 7 7 10)
theorem t155344_ok : checkTreeNode 11 72 12 [1,4,0,6,2,10,9,7,11,3] [] [] t155344 = true := by
  decide +kernel
def t155343 : CertTree := (.conflictDup 0 3 6 8)
theorem t155343_ok : checkTreeNode 11 72 12 [1,4,11,6,2,10,9,7,0,3] [] [] t155343 = true := by
  decide +kernel
def t155342 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155342_ok : checkTreeNode 11 72 12 [1,4,0,6,2,10,9,7,0,3] [11] [] t155342 = true := by
  decide +kernel
def t155341 : CertTree := (.conflictDup 3 6 7 9)
theorem t155341_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,7,10,9,3] [] [] t155341 = true := by
  decide +kernel
def t155340 : CertTree := (.conflictDup 0 4 7 10)
theorem t155340_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,7,10,9,3] [] [] t155340 = true := by
  decide +kernel
def t155339 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t155339_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,7,10,9,3] [11] [] t155339 = true := by
  decide +kernel
def t155338 : CertTree := (.conflictDup 4 6 8 10)
theorem t155338_ok : checkTreeNode 11 72 12 [1,4,0,6,2,11,7,9,10,3] [] [] t155338 = true := by
  decide +kernel
def t155337 : CertTree := (.conflictDup 0 4 7 10)
theorem t155337_ok : checkTreeNode 11 72 12 [1,4,11,6,2,0,7,9,10,3] [] [] t155337 = true := by
  decide +kernel
def t155336 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t155336_ok : checkTreeNode 11 72 12 [1,4,0,6,2,0,7,9,10,3] [11] [] t155336 = true := by
  decide +kernel
def t155335 : CertTree := (.advance 4 6 t186616)
theorem t155335_ok : checkTreeNode 11 72 12 [1,4,0,6,2,10,7,9,11,3] [] [] t155335 = true := by
  dsimp only [t155335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186616_ok]
  decide +kernel
def t155334 : CertTree := (.conflictDup 0 3 6 8)
theorem t155334_ok : checkTreeNode 11 72 12 [1,4,11,6,2,10,7,9,0,3] [] [] t155334 = true := by
  decide +kernel
def t155333 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155333_ok : checkTreeNode 11 72 12 [1,4,0,6,2,10,7,9,0,3] [11] [] t155333 = true := by
  decide +kernel
def t155332 : CertTree := (.branch false t186613 [(2,t186614),(7,t186615)])
theorem t155332_ok : checkTreeNode 11 72 12 [1,4,0,6,2,9,7,0,10,3] [] [] t155332 = true := by
  dsimp only [t155332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186613_ok,t186614_ok,t186615_ok]
  decide +kernel
def t155331 : CertTree := (.branch false t186610 [(2,t186611),(6,t186612)])
theorem t155331_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,0,11,10,3] [] [] t155331 = true := by
  dsimp only [t155331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186610_ok,t186611_ok,t186612_ok]
  decide +kernel
def t155330 : CertTree := (.branch false t186607 [(2,t186608),(7,t186609)])
theorem t155330_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,11,0,10,3] [] [] t155330 = true := by
  dsimp only [t155330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186607_ok,t186608_ok,t186609_ok]
  decide +kernel
def t155329 : CertTree := (.conflictDup 1 3 3 6)
theorem t155329_ok : checkTreeNode 11 72 12 [1,4,11,6,2,7,0,0,10,3] [] [] t155329 = true := by
  decide +kernel
def t155328 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t155328_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,0,0,10,3] [11] [] t155328 = true := by
  decide +kernel
def t155327 : CertTree := (.branch false t186604 [(2,t186605),(6,t186606)])
theorem t155327_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,0,10,11,3] [] [] t155327 = true := by
  dsimp only [t155327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186604_ok,t186605_ok,t186606_ok]
  decide +kernel
def t155326 : CertTree := (.branch false t186601 [(2,t186602),(8,t186603)])
theorem t155326_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,11,10,0,3] [] [] t155326 = true := by
  dsimp only [t155326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186601_ok,t186602_ok,t186603_ok]
  decide +kernel
def t155325 : CertTree := (.conflictDup 1 3 3 6)
theorem t155325_ok : checkTreeNode 11 72 12 [1,4,11,6,2,7,0,10,0,3] [] [] t155325 = true := by
  decide +kernel
def t155324 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155324_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,0,10,0,3] [11] [] t155324 = true := by
  decide +kernel
def t155323 : CertTree := (.branch false t186598 [(2,t186599),(7,t186600)])
theorem t155323_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,10,0,11,3] [] [] t155323 = true := by
  dsimp only [t155323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186598_ok,t186599_ok,t186600_ok]
  decide +kernel
def t155322 : CertTree := (.branch false t186595 [(2,t186596),(8,t186597)])
theorem t155322_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,10,11,0,3] [] [] t155322 = true := by
  dsimp only [t155322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186595_ok,t186596_ok,t186597_ok]
  decide +kernel
def t155321 : CertTree := (.conflictDup 2 4 5 7)
theorem t155321_ok : checkTreeNode 11 72 12 [1,4,11,6,2,7,10,0,0,3] [] [] t155321 = true := by
  decide +kernel
def t155320 : CertTree := (.dual 15 [(1,p 0x555290714830a41442083c718838c2)] [])
theorem t155320_ok : checkTreeNode 11 72 12 [1,4,0,6,2,7,10,0,0,3] [11] [] t155320 = true := by
  decide +kernel
def t155319 : CertTree := (.advance 8 10 t186594)
theorem t155319_ok : checkTreeNode 11 72 12 [1,4,6,0,2,0,8,7,9,3] [] [] t155319 = true := by
  dsimp only [t155319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186594_ok]
  decide +kernel
def t155318 : CertTree := (.advance 8 10 t186593)
theorem t155318_ok : checkTreeNode 11 72 12 [1,4,6,0,2,0,7,8,9,3] [] [] t155318 = true := by
  dsimp only [t155318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186593_ok]
  decide +kernel
def t155317 : CertTree := (.branch false t186589 [(3,t186590),(6,t186591),(8,t186592)])
theorem t155317_ok : checkTreeNode 11 72 12 [1,4,6,0,2,7,0,8,0,3] [] [] t155317 = true := by
  dsimp only [t155317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186589_ok,t186590_ok,t186591_ok,t186592_ok]
  decide +kernel
def t155316 : CertTree := (.branch false t186585 [(3,t186586),(7,t186587),(8,t186588)])
theorem t155316_ok : checkTreeNode 11 72 12 [1,4,6,0,2,7,8,0,0,3] [] [] t155316 = true := by
  dsimp only [t155316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186585_ok,t186586_ok,t186587_ok,t186588_ok]
  decide +kernel
def t155179 : CertTree := (.branch false t186453 [(2,t186454),(3,t186455)])
theorem t155179_ok : checkTreeNode 11 72 12 [1,4,0,0,2,11,8,7,3,6] [] [] t155179 = true := by
  dsimp only [t155179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186453_ok,t186454_ok,t186455_ok]
  decide +kernel
def t155178 : CertTree := (.branch false t186450 [(2,t186451),(5,t186452)])
theorem t155178_ok : checkTreeNode 11 72 12 [1,4,0,11,2,0,8,7,3,6] [] [] t155178 = true := by
  dsimp only [t155178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186450_ok,t186451_ok,t186452_ok]
  decide +kernel
def t155177 : CertTree := (.conflictDup 0 3 7 10)
theorem t155177_ok : checkTreeNode 11 72 12 [1,4,11,0,2,0,8,7,3,6] [] [] t155177 = true := by
  decide +kernel
def t155176 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t155176_ok : checkTreeNode 11 72 12 [1,4,0,0,2,0,8,7,3,6] [11] [] t155176 = true := by
  decide +kernel
def t155175 : CertTree := (.advance 3 5 t186449)
theorem t155175_ok : checkTreeNode 11 72 12 [1,4,0,10,2,0,7,8,3,6] [] [] t155175 = true := by
  dsimp only [t155175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186449_ok]
  decide +kernel
def t155174 : CertTree := (.branch false t186446 [(2,t186447),(3,t186448)])
theorem t155174_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,7,11,3,6] [] [] t155174 = true := by
  dsimp only [t155174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186446_ok,t186447_ok,t186448_ok]
  decide +kernel
def t155173 : CertTree := (.branch false t186443 [(2,t186444),(7,t186445)])
theorem t155173_ok : checkTreeNode 11 72 12 [1,4,0,11,2,8,7,0,3,6] [] [] t155173 = true := by
  dsimp only [t155173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186443_ok,t186444_ok,t186445_ok]
  decide +kernel
def t155172 : CertTree := (.conflictDup 1 3 5 7)
theorem t155172_ok : checkTreeNode 11 72 12 [1,4,11,0,2,8,7,0,3,6] [] [] t155172 = true := by
  decide +kernel
def t155171 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t155171_ok : checkTreeNode 11 72 12 [1,4,0,0,2,8,7,0,3,6] [11] [] t155171 = true := by
  decide +kernel
def t155170 : CertTree := (.branch false t186440 [(2,t186441),(5,t186442)])
theorem t155170_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,7,11,3,6] [] [] t155170 = true := by
  dsimp only [t155170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186440_ok,t186441_ok,t186442_ok]
  decide +kernel
def t155169 : CertTree := (.branch false t186437 [(2,t186438),(7,t186439)])
theorem t155169_ok : checkTreeNode 11 72 12 [1,4,0,8,2,11,7,0,3,6] [] [] t155169 = true := by
  dsimp only [t155169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186437_ok,t186438_ok,t186439_ok]
  decide +kernel
def t155168 : CertTree := (.branch false t186434 [(5,t186435),(7,t186436)])
theorem t155168_ok : checkTreeNode 11 72 12 [1,4,11,8,2,0,7,0,3,6] [] [] t155168 = true := by
  dsimp only [t155168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186434_ok,t186435_ok,t186436_ok]
  decide +kernel
def t155167 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t155167_ok : checkTreeNode 11 72 12 [1,4,0,8,2,0,7,0,3,6] [11] [] t155167 = true := by
  decide +kernel
def t155166 : CertTree := (.advance 0 3 t186433)
theorem t155166_ok : checkTreeNode 11 72 12 [1,4,7,0,2,0,8,10,3,6] [] [] t155166 = true := by
  dsimp only [t155166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186433_ok]
  decide +kernel
def t117886 : CertTree := (.branch false t155356 [(2,t155357),(5,t155358),(6,t155359)])
theorem t117886_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,0,9,7,3] [] [] t117886 = true := by
  dsimp only [t117886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155356_ok,t155357_ok,t155358_ok,t155359_ok]
  decide +kernel
def t117885 : CertTree := (.branch false t155352 [(2,t155353),(5,t155354),(7,t155355)])
theorem t117885_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,9,0,7,3] [] [] t117885 = true := by
  dsimp only [t117885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155352_ok,t155353_ok,t155354_ok,t155355_ok]
  decide +kernel
def t117884 : CertTree := (.advance 4 6 t155351)
theorem t117884_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,0,0,7,3] [] [] t117884 = true := by
  dsimp only [t117884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155351_ok]
  decide +kernel
def t117883 : CertTree := (.branch false t155348 [(2,t155349),(5,t155350)])
theorem t117883_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,10,7,9,3] [] [] t117883 = true := by
  dsimp only [t117883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155348_ok,t155349_ok,t155350_ok]
  decide +kernel
def t117882 : CertTree := (.conflictDup 4 6 8 10)
theorem t117882_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,0,7,9,3] [] [] t117882 = true := by
  decide +kernel
def t117881 : CertTree := (.conflictDup 2 4 7 9)
theorem t117881_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,0,7,9,3] [] [] t117881 = true := by
  decide +kernel
def t117880 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t117880_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,0,7,9,3] [10] [] t117880 = true := by
  decide +kernel
def t117879 : CertTree := (.branch false t155345 [(2,t155346),(5,t155347)])
theorem t117879_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,9,7,10,3] [] [] t117879 = true := by
  dsimp only [t117879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155345_ok,t155346_ok,t155347_ok]
  decide +kernel
def t117878 : CertTree := (.branch false t155342 [(2,t155343),(8,t155344)])
theorem t117878_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,9,7,0,3] [] [] t117878 = true := by
  dsimp only [t117878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155342_ok,t155343_ok,t155344_ok]
  decide +kernel
def t117877 : CertTree := (.conflictDup 2 4 6 8)
theorem t117877_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,9,7,0,3] [] [] t117877 = true := by
  decide +kernel
def t117876 : CertTree := (.dual 10002 [(370,p 0x54a4a0524e4c8314418834618830c2),(618,p 0x54a4a0524e44731439882c518828c2),(61,p 0x2a4a503463143188),(247,p 0x5494a0318c),(432,p 0xa4a4318c),(309,p 0x5252),(1296,p 0x4a52)] [])
theorem t117876_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,9,7,0,3] [10] [] t117876 = true := by
  decide +kernel
def t117875 : CertTree := (.conflictDup 3 6 7 9)
theorem t117875_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,0,7,10,3] [] [] t117875 = true := by
  decide +kernel
def t117874 : CertTree := (.conflictDup 3 6 6 8)
theorem t117874_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,10,7,0,3] [] [] t117874 = true := by
  decide +kernel
def t117873 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t117873_ok : checkTreeNode 11 72 11 [1,4,10,6,2,9,0,7,0,3] [] [] t117873 = true := by
  decide +kernel
def t117872 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t117872_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,0,7,0,3] [10] [] t117872 = true := by
  decide +kernel
def t117871 : CertTree := (.branch false t155339 [(2,t155340),(5,t155341)])
theorem t117871_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,10,9,3] [] [] t117871 = true := by
  dsimp only [t117871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155339_ok,t155340_ok,t155341_ok]
  decide +kernel
def t117870 : CertTree := (.conflictDup 4 6 8 10)
theorem t117870_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,7,0,9,3] [] [] t117870 = true := by
  decide +kernel
def t117869 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t117869_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,7,0,9,3] [] [] t117869 = true := by
  decide +kernel
def t117868 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117868_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,0,9,3] [10] [] t117868 = true := by
  decide +kernel
def t117867 : CertTree := (.branch false t155336 [(2,t155337),(5,t155338)])
theorem t117867_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,9,10,3] [] [] t117867 = true := by
  dsimp only [t117867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155336_ok,t155337_ok,t155338_ok]
  decide +kernel
def t117866 : CertTree := (.branch false t155333 [(2,t155334),(8,t155335)])
theorem t117866_ok : checkTreeNode 11 72 11 [1,4,0,6,2,10,7,9,0,3] [] [] t117866 = true := by
  dsimp only [t117866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155333_ok,t155334_ok,t155335_ok]
  decide +kernel
def t117865 : CertTree := (.conflictDup 2 4 6 8)
theorem t117865_ok : checkTreeNode 11 72 11 [1,4,10,6,2,0,7,9,0,3] [] [] t117865 = true := by
  decide +kernel
def t117864 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t117864_ok : checkTreeNode 11 72 11 [1,4,0,6,2,0,7,9,0,3] [10] [] t117864 = true := by
  decide +kernel
def t117863 : CertTree := (.advance 4 6 t155332)
theorem t117863_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,7,0,10,3] [] [] t117863 = true := by
  dsimp only [t117863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155332_ok]
  decide +kernel
def t117862 : CertTree := (.conflictDup 3 6 6 8)
theorem t117862_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,7,10,0,3] [] [] t117862 = true := by
  decide +kernel
def t117861 : CertTree := (.conflictDup 2 4 5 7)
theorem t117861_ok : checkTreeNode 11 72 11 [1,4,10,6,2,9,7,0,0,3] [] [] t117861 = true := by
  decide +kernel
def t117860 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t117860_ok : checkTreeNode 11 72 11 [1,4,0,6,2,9,7,0,0,3] [10] [] t117860 = true := by
  decide +kernel
def t117859 : CertTree := (.branch false t155328 [(2,t155329),(6,t155330),(7,t155331)])
theorem t117859_ok : checkTreeNode 11 72 11 [1,4,0,6,2,7,0,0,10,3] [] [] t117859 = true := by
  dsimp only [t117859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155328_ok,t155329_ok,t155330_ok,t155331_ok]
  decide +kernel
def t117858 : CertTree := (.branch false t155324 [(2,t155325),(6,t155326),(8,t155327)])
theorem t117858_ok : checkTreeNode 11 72 11 [1,4,0,6,2,7,0,10,0,3] [] [] t117858 = true := by
  dsimp only [t117858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155324_ok,t155325_ok,t155326_ok,t155327_ok]
  decide +kernel
def t117857 : CertTree := (.branch false t155320 [(2,t155321),(7,t155322),(8,t155323)])
theorem t117857_ok : checkTreeNode 11 72 11 [1,4,0,6,2,7,10,0,0,3] [] [] t117857 = true := by
  dsimp only [t117857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155320_ok,t155321_ok,t155322_ok,t155323_ok]
  decide +kernel
def t117856 : CertTree := (.conflictDup 0 3 3 6)
theorem t117856_ok : checkTreeNode 11 72 11 [1,4,10,6,2,7,0,0,0,3] [] [] t117856 = true := by
  decide +kernel
def t117855 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t117855_ok : checkTreeNode 11 72 11 [1,4,0,6,2,7,0,0,0,3] [10] [] t117855 = true := by
  decide +kernel
def t117854 : CertTree := (.advance 0 3 t155319)
theorem t117854_ok : checkTreeNode 11 72 11 [1,4,6,0,2,0,8,7,9,3] [] [] t117854 = true := by
  dsimp only [t117854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155319_ok]
  decide +kernel
def t117853 : CertTree := (.advance 0 3 t155318)
theorem t117853_ok : checkTreeNode 11 72 11 [1,4,6,0,2,0,7,8,9,3] [] [] t117853 = true := by
  dsimp only [t117853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155318_ok]
  decide +kernel
def t117852 : CertTree := (.advance 0 3 t155317)
theorem t117852_ok : checkTreeNode 11 72 11 [1,4,6,0,2,7,0,8,0,3] [] [] t117852 = true := by
  dsimp only [t117852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155317_ok]
  decide +kernel
def t117851 : CertTree := (.advance 0 3 t155316)
theorem t117851_ok : checkTreeNode 11 72 11 [1,4,6,0,2,7,8,0,0,3] [] [] t117851 = true := by
  dsimp only [t117851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155316_ok]
  decide +kernel
def t117641 : CertTree := (.branch false t155176 [(2,t155177),(3,t155178),(5,t155179)])
theorem t117641_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,8,7,3,6] [] [] t117641 = true := by
  dsimp only [t117641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155176_ok,t155177_ok,t155178_ok,t155179_ok]
  decide +kernel
def t117640 : CertTree := (.conflictDup 5 7 7 10)
theorem t117640_ok : checkTreeNode 11 72 11 [1,4,0,0,2,10,7,8,3,6] [] [] t117640 = true := by
  decide +kernel
def t117639 : CertTree := (.advance 7 9 t155175)
theorem t117639_ok : checkTreeNode 11 72 11 [1,4,0,10,2,0,7,8,3,6] [] [] t117639 = true := by
  dsimp only [t117639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155175_ok]
  decide +kernel
def t117638 : CertTree := (.conflictDup 0 3 6 8)
theorem t117638_ok : checkTreeNode 11 72 11 [1,4,10,0,2,0,7,8,3,6] [] [] t117638 = true := by
  decide +kernel
def t117637 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117637_ok : checkTreeNode 11 72 11 [1,4,0,0,2,0,7,8,3,6] [10] [] t117637 = true := by
  decide +kernel
def t117636 : CertTree := (.branch false t155171 [(2,t155172),(3,t155173),(7,t155174)])
theorem t117636_ok : checkTreeNode 11 72 11 [1,4,0,0,2,8,7,0,3,6] [] [] t117636 = true := by
  dsimp only [t117636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155171_ok,t155172_ok,t155173_ok,t155174_ok]
  decide +kernel
def t117635 : CertTree := (.branch false t155167 [(2,t155168),(5,t155169),(7,t155170)])
theorem t117635_ok : checkTreeNode 11 72 11 [1,4,0,8,2,0,7,0,3,6] [] [] t117635 = true := by
  dsimp only [t117635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155167_ok,t155168_ok,t155169_ok,t155170_ok]
  decide +kernel
def t117634 : CertTree := (.conflictDup 0 3 7 9)
theorem t117634_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,7,10,3,6] [] [] t117634 = true := by
  decide +kernel
def t117633 : CertTree := (.conflictDup 1 3 4 6)
theorem t117633_ok : checkTreeNode 11 72 11 [1,4,8,0,2,10,7,0,3,6] [] [] t117633 = true := by
  decide +kernel
def t117632 : CertTree := (.conflictDup 1 3 3 5)
theorem t117632_ok : checkTreeNode 11 72 11 [1,4,8,10,2,0,7,0,3,6] [] [] t117632 = true := by
  decide +kernel
def t117631 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t117631_ok : checkTreeNode 11 72 11 [1,4,8,0,2,0,7,0,3,6] [10] [] t117631 = true := by
  decide +kernel
def t117630 : CertTree := (.advance 1 3 t155166)
theorem t117630_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,8,10,3,6] [] [] t117630 = true := by
  dsimp only [t117630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155166_ok]
  decide +kernel
def t117629 : CertTree := (.conflictDup 0 3 4 6)
theorem t117629_ok : checkTreeNode 11 72 11 [1,4,7,0,2,10,8,0,3,6] [] [] t117629 = true := by
  decide +kernel
def t117628 : CertTree := (.conflictDup 0 3 3 5)
theorem t117628_ok : checkTreeNode 11 72 11 [1,4,7,10,2,0,8,0,3,6] [] [] t117628 = true := by
  decide +kernel
def t117627 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t117627_ok : checkTreeNode 11 72 11 [1,4,7,0,2,0,8,0,3,6] [10] [] t117627 = true := by
  decide +kernel
def t79383 : CertTree := (.advance 8 10 t117886)
theorem t79383_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,9,7,3] [] [] t79383 = true := by
  dsimp only [t79383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117886_ok]
  decide +kernel
def t79382 : CertTree := (.advance 8 10 t117885)
theorem t79382_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,9,0,7,3] [] [] t79382 = true := by
  dsimp only [t79382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117885_ok]
  decide +kernel
def t79381 : CertTree := (.advance 8 10 t117884)
theorem t79381_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,0,0,7,3] [] [] t79381 = true := by
  dsimp only [t79381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117884_ok]
  decide +kernel
def t79380 : CertTree := (.dual 5 [(1,p 0x2a79e318a),(1,p 0x2679a318a)] [])
theorem t79380_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,0,0,7,3] [] [] t79380 = true := by
  decide +kernel
def t79379 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t79379_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,0,7,3] [9] [] t79379 = true := by
  decide +kernel
def t79378 : CertTree := (.branch false t117880 [(2,t117881),(5,t117882),(6,t117883)])
theorem t79378_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,7,9,3] [] [] t79378 = true := by
  dsimp only [t79378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117880_ok,t117881_ok,t117882_ok,t117883_ok]
  decide +kernel
def t79377 : CertTree := (.branch false t117876 [(2,t117877),(5,t117878),(8,t117879)])
theorem t79377_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,9,7,0,3] [] [] t79377 = true := by
  dsimp only [t79377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117876_ok,t117877_ok,t117878_ok,t117879_ok]
  decide +kernel
def t79376 : CertTree := (.branch false t117872 [(2,t117873),(6,t117874),(8,t117875)])
theorem t79376_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,0,7,0,3] [] [] t79376 = true := by
  dsimp only [t79376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117872_ok,t117873_ok,t117874_ok,t117875_ok]
  decide +kernel
def t79375 : CertTree := (.dual 9999 [(278,p 0x1529282a88e62863103186),(833,p 0xa9494154473143188),(278,p 0xa9494113c73143188),(555,p 0x54a4a079e318a)] [])
theorem t79375_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,0,7,0,3] [] [] t79375 = true := by
  decide +kernel
def t79374 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t79374_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,0,7,0,3] [9] [] t79374 = true := by
  decide +kernel
def t79373 : CertTree := (.branch false t117868 [(2,t117869),(5,t117870),(7,t117871)])
theorem t79373_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,0,9,3] [] [] t79373 = true := by
  dsimp only [t79373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117868_ok,t117869_ok,t117870_ok,t117871_ok]
  decide +kernel
def t79372 : CertTree := (.branch false t117864 [(2,t117865),(5,t117866),(8,t117867)])
theorem t79372_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,9,0,3] [] [] t79372 = true := by
  dsimp only [t79372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117864_ok,t117865_ok,t117866_ok,t117867_ok]
  decide +kernel
def t79371 : CertTree := (.branch false t117860 [(2,t117861),(7,t117862),(8,t117863)])
theorem t79371_ok : checkTreeNode 11 72 10 [1,4,0,6,2,9,7,0,0,3] [] [] t79371 = true := by
  dsimp only [t79371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117860_ok,t117861_ok,t117862_ok,t117863_ok]
  decide +kernel
def t79370 : CertTree := (.dual 5 [(1,p 0xaaa420e3c73143188)] [])
theorem t79370_ok : checkTreeNode 11 72 10 [1,4,9,6,2,0,7,0,0,3] [] [] t79370 = true := by
  decide +kernel
def t79369 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t79369_ok : checkTreeNode 11 72 10 [1,4,0,6,2,0,7,0,0,3] [9] [] t79369 = true := by
  decide +kernel
def t79368 : CertTree := (.branch false t117855 [(2,t117856),(6,t117857),(7,t117858),(8,t117859)])
theorem t79368_ok : checkTreeNode 11 72 10 [1,4,0,6,2,7,0,0,0,3] [] [] t79368 = true := by
  dsimp only [t79368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117855_ok,t117856_ok,t117857_ok,t117858_ok,t117859_ok]
  decide +kernel
def t79367 : CertTree := (.advance 1 3 t117854)
theorem t79367_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,8,7,9,3] [] [] t79367 = true := by
  dsimp only [t79367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117854_ok]
  decide +kernel
def t79366 : CertTree := (.conflictDup 0 3 4 6)
theorem t79366_ok : checkTreeNode 11 72 10 [1,4,6,0,2,9,8,7,0,3] [] [] t79366 = true := by
  decide +kernel
def t79365 : CertTree := (.conflictDup 2 4 6 8)
theorem t79365_ok : checkTreeNode 11 72 10 [1,4,6,9,2,0,8,7,0,3] [] [] t79365 = true := by
  decide +kernel
def t79364 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79364_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,8,7,0,3] [9] [] t79364 = true := by
  decide +kernel
def t79363 : CertTree := (.advance 1 3 t117853)
theorem t79363_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,7,8,9,3] [] [] t79363 = true := by
  dsimp only [t79363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117853_ok]
  decide +kernel
def t79362 : CertTree := (.conflictDup 0 3 4 6)
theorem t79362_ok : checkTreeNode 11 72 10 [1,4,6,0,2,9,7,8,0,3] [] [] t79362 = true := by
  decide +kernel
def t79361 : CertTree := (.conflictDup 2 4 6 8)
theorem t79361_ok : checkTreeNode 11 72 10 [1,4,6,9,2,0,7,8,0,3] [] [] t79361 = true := by
  decide +kernel
def t79360 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79360_ok : checkTreeNode 11 72 10 [1,4,6,0,2,0,7,8,0,3] [9] [] t79360 = true := by
  decide +kernel
def t79359 : CertTree := (.advance 1 3 t117852)
theorem t79359_ok : checkTreeNode 11 72 10 [1,4,6,0,2,7,0,8,0,3] [] [] t79359 = true := by
  dsimp only [t79359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117852_ok]
  decide +kernel
def t79358 : CertTree := (.advance 1 3 t117851)
theorem t79358_ok : checkTreeNode 11 72 10 [1,4,6,0,2,7,8,0,0,3] [] [] t79358 = true := by
  dsimp only [t79358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117851_ok]
  decide +kernel
def t79189 : CertTree := (.advance 7 9 t117641)
theorem t79189_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,8,7,3,6] [] [] t79189 = true := by
  dsimp only [t79189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117641_ok]
  decide +kernel
def t79188 : CertTree := (.branch false t117637 [(2,t117638),(3,t117639),(5,t117640)])
theorem t79188_ok : checkTreeNode 11 72 10 [1,4,0,0,2,0,7,8,3,6] [] [] t79188 = true := by
  dsimp only [t79188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117637_ok,t117638_ok,t117639_ok,t117640_ok]
  decide +kernel
def t79187 : CertTree := (.advance 4 6 t117636)
theorem t79187_ok : checkTreeNode 11 72 10 [1,4,0,0,2,8,7,0,3,6] [] [] t79187 = true := by
  dsimp only [t79187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117636_ok]
  decide +kernel
def t79186 : CertTree := (.advance 3 5 t117635)
theorem t79186_ok : checkTreeNode 11 72 10 [1,4,0,8,2,0,7,0,3,6] [] [] t79186 = true := by
  dsimp only [t79186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117635_ok]
  decide +kernel
def t79185 : CertTree := (.branch false t117631 [(3,t117632),(5,t117633),(7,t117634)])
theorem t79185_ok : checkTreeNode 11 72 10 [1,4,8,0,2,0,7,0,3,6] [] [] t79185 = true := by
  dsimp only [t79185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117631_ok,t117632_ok,t117633_ok,t117634_ok]
  decide +kernel
def t79184 : CertTree := (.branch false t117627 [(3,t117628),(5,t117629),(7,t117630)])
theorem t79184_ok : checkTreeNode 11 72 10 [1,4,7,0,2,0,8,0,3,6] [] [] t79184 = true := by
  dsimp only [t79184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117627_ok,t117628_ok,t117629_ok,t117630_ok]
  decide +kernel
def t45928 : CertTree := (.branch false t79379 [(2,t79380),(5,t79381),(6,t79382),(7,t79383)])
theorem t45928_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,0,0,7,3] [] [] t45928 = true := by
  dsimp only [t45928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79379_ok,t79380_ok,t79381_ok,t79382_ok,t79383_ok]
  decide +kernel
def t45927 : CertTree := (.branch false t79374 [(2,t79375),(5,t79376),(6,t79377),(8,t79378)])
theorem t45927_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,0,7,0,3] [] [] t45927 = true := by
  dsimp only [t45927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79374_ok,t79375_ok,t79376_ok,t79377_ok,t79378_ok]
  decide +kernel
def t45926 : CertTree := (.branch false t79369 [(2,t79370),(5,t79371),(7,t79372),(8,t79373)])
theorem t45926_ok : checkTreeNode 11 72 9 [1,4,0,6,2,0,7,0,0,3] [] [] t45926 = true := by
  dsimp only [t45926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79369_ok,t79370_ok,t79371_ok,t79372_ok,t79373_ok]
  decide +kernel
def t45925 : CertTree := (.advance 4 6 t79368)
theorem t45925_ok : checkTreeNode 11 72 9 [1,4,0,6,2,7,0,0,0,3] [] [] t45925 = true := by
  dsimp only [t45925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79368_ok]
  decide +kernel
def t45924 : CertTree := (.conflictDup 0 3 8 10)
theorem t45924_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,0,7,8,3] [] [] t45924 = true := by
  decide +kernel
def t45923 : CertTree := (.branch false t79364 [(3,t79365),(5,t79366),(8,t79367)])
theorem t45923_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,8,7,0,3] [] [] t45923 = true := by
  dsimp only [t45923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79364_ok,t79365_ok,t79366_ok,t79367_ok]
  decide +kernel
def t45922 : CertTree := (.conflictDup 1 3 4 6)
theorem t45922_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,0,7,0,3] [] [] t45922 = true := by
  decide +kernel
def t45921 : CertTree := (.conflictDup 1 3 3 5)
theorem t45921_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,0,7,0,3] [] [] t45921 = true := by
  decide +kernel
def t45920 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t45920_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,0,7,0,3] [8] [] t45920 = true := by
  decide +kernel
def t45919 : CertTree := (.conflictDup 0 3 8 10)
theorem t45919_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,0,8,3] [] [] t45919 = true := by
  decide +kernel
def t45918 : CertTree := (.branch false t79360 [(3,t79361),(5,t79362),(8,t79363)])
theorem t45918_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,8,0,3] [] [] t45918 = true := by
  dsimp only [t45918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79360_ok,t79361_ok,t79362_ok,t79363_ok]
  decide +kernel
def t45917 : CertTree := (.conflictDup 1 3 4 6)
theorem t45917_ok : checkTreeNode 11 72 9 [1,4,6,0,2,8,7,0,0,3] [] [] t45917 = true := by
  decide +kernel
def t45916 : CertTree := (.conflictDup 1 3 3 5)
theorem t45916_ok : checkTreeNode 11 72 9 [1,4,6,8,2,0,7,0,0,3] [] [] t45916 = true := by
  decide +kernel
def t45915 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t45915_ok : checkTreeNode 11 72 9 [1,4,6,0,2,0,7,0,0,3] [8] [] t45915 = true := by
  decide +kernel
def t45914 : CertTree := (.conflictDup 0 3 8 10)
theorem t45914_ok : checkTreeNode 11 72 9 [1,4,6,0,2,7,0,0,8,3] [] [] t45914 = true := by
  decide +kernel
def t45913 : CertTree := (.advance 4 6 t79359)
theorem t45913_ok : checkTreeNode 11 72 9 [1,4,6,0,2,7,0,8,0,3] [] [] t45913 = true := by
  dsimp only [t45913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79359_ok]
  decide +kernel
def t45912 : CertTree := (.advance 4 6 t79358)
theorem t45912_ok : checkTreeNode 11 72 9 [1,4,6,0,2,7,8,0,0,3] [] [] t45912 = true := by
  dsimp only [t45912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79358_ok]
  decide +kernel
def t45911 : CertTree := (.conflictDup 1 3 3 5)
theorem t45911_ok : checkTreeNode 11 72 9 [1,4,6,8,2,7,0,0,0,3] [] [] t45911 = true := by
  decide +kernel
def t45910 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t45910_ok : checkTreeNode 11 72 9 [1,4,6,0,2,7,0,0,0,3] [8] [] t45910 = true := by
  decide +kernel
def t45787 : CertTree := (.advance 8 10 t79189)
theorem t45787_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,8,7,3,6] [] [] t45787 = true := by
  dsimp only [t45787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79189_ok]
  decide +kernel
def t45786 : CertTree := (.conflictDup 4 6 7 9)
theorem t45786_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,0,7,3,6] [] [] t45786 = true := by
  decide +kernel
def t45785 : CertTree := (.conflictDup 3 5 7 9)
theorem t45785_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,0,7,3,6] [] [] t45785 = true := by
  decide +kernel
def t45784 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t45784_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,0,7,3,6] [] [] t45784 = true := by
  decide +kernel
def t45783 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45783_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,0,7,3,6] [8] [] t45783 = true := by
  decide +kernel
def t45782 : CertTree := (.advance 8 10 t79188)
theorem t45782_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,8,3,6] [] [] t45782 = true := by
  dsimp only [t45782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79188_ok]
  decide +kernel
def t45781 : CertTree := (.advance 8 10 t79187)
theorem t45781_ok : checkTreeNode 11 72 9 [1,4,0,0,2,8,7,0,3,6] [] [] t45781 = true := by
  dsimp only [t45781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79187_ok]
  decide +kernel
def t45780 : CertTree := (.advance 8 10 t79186)
theorem t45780_ok : checkTreeNode 11 72 9 [1,4,0,8,2,0,7,0,3,6] [] [] t45780 = true := by
  dsimp only [t45780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79186_ok]
  decide +kernel
def t45779 : CertTree := (.advance 8 10 t79185)
theorem t45779_ok : checkTreeNode 11 72 9 [1,4,8,0,2,0,7,0,3,6] [] [] t45779 = true := by
  dsimp only [t45779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79185_ok]
  decide +kernel
def t45778 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45778_ok : checkTreeNode 11 72 9 [1,4,0,0,2,0,7,0,3,6] [8] [] t45778 = true := by
  decide +kernel
def t45777 : CertTree := (.conflictDup 1 3 7 9)
theorem t45777_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,8,3,6] [] [] t45777 = true := by
  decide +kernel
def t45776 : CertTree := (.advance 8 10 t79184)
theorem t45776_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,8,0,3,6] [] [] t45776 = true := by
  dsimp only [t45776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79184_ok]
  decide +kernel
def t45775 : CertTree := (.dual 10000 [(3333,p 0x4c739c2908),(3334,p 0x44739c2108),(3333,p 0x39ce)] [])
theorem t45775_ok : checkTreeNode 11 72 9 [1,4,7,0,2,8,0,0,3,6] [] [] t45775 = true := by
  decide +kernel
def t45774 : CertTree := (.dual 10001 [(667,p 0x5554473143988),(666,p 0x5513c63143188),(2667,p 0x89e318c)] [])
theorem t45774_ok : checkTreeNode 11 72 9 [1,4,7,8,2,0,0,0,3,6] [] [] t45774 = true := by
  decide +kernel
def t45773 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t45773_ok : checkTreeNode 11 72 9 [1,4,7,0,2,0,0,0,3,6] [8] [] t45773 = true := by
  decide +kernel
def t22772 : CertTree := (.advance 3 5 t45928)
theorem t22772_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,0,7,3] [] [] t22772 = true := by
  dsimp only [t22772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45928_ok]
  decide +kernel
def t22771 : CertTree := (.advance 3 5 t45927)
theorem t22771_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,7,0,3] [] [] t22771 = true := by
  dsimp only [t22771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45927_ok]
  decide +kernel
def t22770 : CertTree := (.advance 3 5 t45926)
theorem t22770_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,7,0,0,3] [] [] t22770 = true := by
  dsimp only [t22770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45926_ok]
  decide +kernel
def t22769 : CertTree := (.advance 3 5 t45925)
theorem t22769_ok : checkTreeNode 11 72 8 [1,4,0,6,2,7,0,0,0,3] [] [] t22769 = true := by
  dsimp only [t22769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45925_ok]
  decide +kernel
def t22768 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t22768_ok : checkTreeNode 11 72 8 [1,4,7,6,2,0,0,0,0,3] [] [] t22768 = true := by
  decide +kernel
def t22767 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t22767_ok : checkTreeNode 11 72 8 [1,4,0,6,2,0,0,0,0,3] [7] [] t22767 = true := by
  decide +kernel
def t22766 : CertTree := (.conflictDup 1 3 8 10)
theorem t22766_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,0,7,3] [] [] t22766 = true := by
  decide +kernel
def t22765 : CertTree := (.branch false t45920 [(3,t45921),(5,t45922),(6,t45923),(8,t45924)])
theorem t22765_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,7,0,3] [] [] t22765 = true := by
  dsimp only [t22765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45920_ok,t45921_ok,t45922_ok,t45923_ok,t45924_ok]
  decide +kernel
def t22764 : CertTree := (.branch false t45915 [(3,t45916),(5,t45917),(7,t45918),(8,t45919)])
theorem t22764_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,7,0,0,3] [] [] t22764 = true := by
  dsimp only [t22764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45915_ok,t45916_ok,t45917_ok,t45918_ok,t45919_ok]
  decide +kernel
def t22763 : CertTree := (.branch false t45910 [(3,t45911),(6,t45912),(7,t45913),(8,t45914)])
theorem t22763_ok : checkTreeNode 11 72 8 [1,4,6,0,2,7,0,0,0,3] [] [] t22763 = true := by
  dsimp only [t22763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45910_ok,t45911_ok,t45912_ok,t45913_ok,t45914_ok]
  decide +kernel
def t22762 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t22762_ok : checkTreeNode 11 72 8 [1,4,6,7,2,0,0,0,0,3] [] [] t22762 = true := by
  decide +kernel
def t22761 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t22761_ok : checkTreeNode 11 72 8 [1,4,6,0,2,0,0,0,0,3] [7] [] t22761 = true := by
  decide +kernel
def t22663 : CertTree := (.branch false t45783 [(2,t45784),(3,t45785),(5,t45786),(6,t45787)])
theorem t22663_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,7,3,6] [] [] t22663 = true := by
  dsimp only [t22663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45783_ok,t45784_ok,t45785_ok,t45786_ok,t45787_ok]
  decide +kernel
def t22662 : CertTree := (.branch false t45778 [(2,t45779),(3,t45780),(5,t45781),(7,t45782)])
theorem t22662_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,7,0,3,6] [] [] t22662 = true := by
  dsimp only [t22662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45778_ok,t45779_ok,t45780_ok,t45781_ok,t45782_ok]
  decide +kernel
def t22661 : CertTree := (.conflictDup 4 6 8 10)
theorem t22661_ok : checkTreeNode 11 72 8 [1,4,0,0,2,7,0,0,3,6] [] [] t22661 = true := by
  decide +kernel
def t22660 : CertTree := (.conflictDup 3 5 8 10)
theorem t22660_ok : checkTreeNode 11 72 8 [1,4,0,7,2,0,0,0,3,6] [] [] t22660 = true := by
  decide +kernel
def t22659 : CertTree := (.branch false t45773 [(3,t45774),(5,t45775),(6,t45776),(7,t45777)])
theorem t22659_ok : checkTreeNode 11 72 8 [1,4,7,0,2,0,0,0,3,6] [] [] t22659 = true := by
  dsimp only [t22659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45773_ok,t45774_ok,t45775_ok,t45776_ok,t45777_ok]
  decide +kernel
def t22658 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22658_ok : checkTreeNode 11 72 8 [1,4,0,0,2,0,0,0,3,6] [7] [] t22658 = true := by
  decide +kernel
def t8774 : CertTree := (.branch false t22767 [(2,t22768),(5,t22769),(6,t22770),(7,t22771),(8,t22772)])
theorem t8774_ok : checkTreeNode 11 72 7 [1,4,0,6,2,0,0,0,0,3] [] [] t8774 = true := by
  dsimp only [t8774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22767_ok,t22768_ok,t22769_ok,t22770_ok,t22771_ok,t22772_ok]
  decide +kernel
def t8773 : CertTree := (.branch false t22761 [(3,t22762),(5,t22763),(6,t22764),(7,t22765),(8,t22766)])
theorem t8773_ok : checkTreeNode 11 72 7 [1,4,6,0,2,0,0,0,0,3] [] [] t8773 = true := by
  dsimp only [t8773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22761_ok,t22762_ok,t22763_ok,t22764_ok,t22765_ok,t22766_ok]
  decide +kernel
def t8772 : CertTree := (.dual 10000 [(714,p 0x2aaaa890628f2c518828c2),(715,p 0x2aaa278e628b1c318818c2),(357,p 0x2a99e68c628b1c318818c2),(357,p 0x5513cd18c51618c6)] [])
theorem t8772_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,0,0,3] [6] [] t8772 = true := by
  decide +kernel
def t8689 : CertTree := (.branch false t22658 [(2,t22659),(3,t22660),(5,t22661),(6,t22662),(7,t22663)])
theorem t8689_ok : checkTreeNode 11 72 7 [1,4,0,0,2,0,0,0,3,6] [] [] t8689 = true := by
  dsimp only [t8689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22658_ok,t22659_ok,t22660_ok,t22661_ok,t22662_ok,t22663_ok]
  decide +kernel
end Pure11L72
