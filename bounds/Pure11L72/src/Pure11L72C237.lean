import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203197 : CertTree := (.conflictDup 5 7 8 10)
theorem t203197_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,12,5,11,4] [] [] t203197 = true := by
  decide +kernel
def t203196 : CertTree := (.conflictDup 2 4 4 6)
theorem t203196_ok : checkTreeNode 11 72 13 [2,6,1,12,10,3,0,5,11,4] [] [] t203196 = true := by
  decide +kernel
def t203195 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203195_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,0,5,11,4] [12] [] t203195 = true := by
  decide +kernel
def t203194 : CertTree := (.conflictDup 6 8 8 10)
theorem t203194_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,11,5,12,4] [] [] t203194 = true := by
  decide +kernel
def t203193 : CertTree := (.conflictDup 1 4 5 8)
theorem t203193_ok : checkTreeNode 11 72 13 [2,6,1,12,10,3,11,5,0,4] [] [] t203193 = true := by
  decide +kernel
def t203192 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203192_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,11,5,0,4] [12] [] t203192 = true := by
  decide +kernel
def t177084 : CertTree := (.conflictDup 5 7 8 10)
theorem t177084_ok : checkTreeNode 11 72 12 [2,6,1,0,0,3,11,5,10,4] [] [] t177084 = true := by
  decide +kernel
def t177083 : CertTree := (.conflictDup 4 6 8 10)
theorem t177083_ok : checkTreeNode 11 72 12 [2,6,1,0,11,3,0,5,10,4] [] [] t177083 = true := by
  decide +kernel
def t177082 : CertTree := (.dual 4 [(1,p 0x1120e61a2948)] [])
theorem t177082_ok : checkTreeNode 11 72 12 [2,6,1,11,0,3,0,5,10,4] [] [] t177082 = true := by
  decide +kernel
def t177081 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t177081_ok : checkTreeNode 11 72 12 [2,6,1,0,0,3,0,5,10,4] [11] [] t177081 = true := by
  decide +kernel
def t177080 : CertTree := (.branch false t203195 [(3,t203196),(6,t203197)])
theorem t177080_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,0,5,11,4] [] [] t177080 = true := by
  dsimp only [t177080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203195_ok,t203196_ok,t203197_ok]
  decide +kernel
def t177079 : CertTree := (.branch false t203192 [(3,t203193),(8,t203194)])
theorem t177079_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,11,5,0,4] [] [] t177079 = true := by
  dsimp only [t177079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203192_ok,t203193_ok,t203194_ok]
  decide +kernel
def t177078 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t177078_ok : checkTreeNode 11 72 12 [2,6,1,11,10,3,0,5,0,4] [] [] t177078 = true := by
  decide +kernel
def t177077 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177077_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,0,5,0,4] [11] [] t177077 = true := by
  decide +kernel
def t142612 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t142612_ok : checkTreeNode 11 72 11 [2,0,1,7,0,3,10,6,5,4] [] [] t142612 = true := by
  decide +kernel
def t142611 : CertTree := (.dual 6 [(1,p 0x2641cc1ce5122082)] [])
theorem t142611_ok : checkTreeNode 11 72 11 [2,0,1,7,10,3,0,6,5,4] [] [] t142611 = true := by
  decide +kernel
def t142610 : CertTree := (.conflictDup 1 3 7 9)
theorem t142610_ok : checkTreeNode 11 72 11 [2,10,1,7,0,3,0,6,5,4] [] [] t142610 = true := by
  decide +kernel
def t142609 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142609_ok : checkTreeNode 11 72 11 [2,0,1,7,0,3,0,6,5,4] [10] [] t142609 = true := by
  decide +kernel
def t142608 : CertTree := (.conflictDup 5 7 7 9)
theorem t142608_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,10,8,5,4] [] [] t142608 = true := by
  decide +kernel
def t142607 : CertTree := (.conflictDup 2 5 7 10)
theorem t142607_ok : checkTreeNode 11 72 11 [2,0,1,6,10,3,0,8,5,4] [] [] t142607 = true := by
  decide +kernel
def t142606 : CertTree := (.conflictDup 1 4 7 10)
theorem t142606_ok : checkTreeNode 11 72 11 [2,10,1,6,0,3,0,8,5,4] [] [] t142606 = true := by
  decide +kernel
def t142605 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142605_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,0,8,5,4] [10] [] t142605 = true := by
  decide +kernel
def t142604 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t142604_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,8,10,5,4] [] [] t142604 = true := by
  decide +kernel
def t142603 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t142603_ok : checkTreeNode 11 72 11 [2,0,1,6,10,3,8,0,5,4] [] [] t142603 = true := by
  decide +kernel
def t142602 : CertTree := (.conflictDup 1 3 5 7)
theorem t142602_ok : checkTreeNode 11 72 11 [2,10,1,6,0,3,8,0,5,4] [] [] t142602 = true := by
  decide +kernel
def t142601 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142601_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,8,0,5,4] [10] [] t142601 = true := by
  decide +kernel
def t142600 : CertTree := (.branch false t177081 [(3,t177082),(4,t177083),(6,t177084)])
theorem t142600_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,0,5,10,4] [] [] t142600 = true := by
  dsimp only [t142600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177081_ok,t177082_ok,t177083_ok,t177084_ok]
  decide +kernel
def t142599 : CertTree := (.dual 10000 [(1667,p 0x1525281a48841842082102),(1666,p 0x5494a06922106)] [])
theorem t142599_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,10,5,0,4] [] [] t142599 = true := by
  decide +kernel
def t142598 : CertTree := (.branch false t177077 [(3,t177078),(6,t177079),(8,t177080)])
theorem t142598_ok : checkTreeNode 11 72 11 [2,6,1,0,10,3,0,5,0,4] [] [] t142598 = true := by
  dsimp only [t142598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177077_ok,t177078_ok,t177079_ok,t177080_ok]
  decide +kernel
def t142597 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t142597_ok : checkTreeNode 11 72 11 [2,6,1,10,0,3,0,5,0,4] [] [] t142597 = true := by
  decide +kernel
def t142596 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142596_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,0,5,0,4] [10] [] t142596 = true := by
  decide +kernel
def t142595 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t142595_ok : checkTreeNode 11 72 11 [2,0,1,0,6,3,5,10,7,4] [] [] t142595 = true := by
  decide +kernel
def t142594 : CertTree := (.conflictDup 2 4 8 10)
theorem t142594_ok : checkTreeNode 11 72 11 [2,0,1,10,6,3,5,0,7,4] [] [] t142594 = true := by
  decide +kernel
def t142593 : CertTree := (.conflictDup 1 3 8 10)
theorem t142593_ok : checkTreeNode 11 72 11 [2,10,1,0,6,3,5,0,7,4] [] [] t142593 = true := by
  decide +kernel
def t142592 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t142592_ok : checkTreeNode 11 72 11 [2,0,1,0,6,3,5,0,7,4] [10] [] t142592 = true := by
  decide +kernel
def t142591 : CertTree := (.dual 10000 [(385,p 0x1e39481ca3162882),(1153,p 0x1a314814a3122082)] [])
theorem t142591_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,8,10,4,5] [] [] t142591 = true := by
  decide +kernel
def t142590 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t142590_ok : checkTreeNode 11 72 11 [2,0,1,6,10,3,8,0,4,5] [] [] t142590 = true := by
  decide +kernel
def t142589 : CertTree := (.conflictDup 1 3 5 7)
theorem t142589_ok : checkTreeNode 11 72 11 [2,10,1,6,0,3,8,0,4,5] [] [] t142589 = true := by
  decide +kernel
def t142588 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142588_ok : checkTreeNode 11 72 11 [2,0,1,6,0,3,8,0,4,5] [10] [] t142588 = true := by
  decide +kernel
def t103180 : CertTree := (.branch false t142609 [(1,t142610),(4,t142611),(6,t142612)])
theorem t103180_ok : checkTreeNode 11 72 10 [2,0,1,7,0,3,0,6,5,4] [] [] t103180 = true := by
  dsimp only [t103180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142609_ok,t142610_ok,t142611_ok,t142612_ok]
  decide +kernel
def t103179 : CertTree := (.branch false t142605 [(1,t142606),(4,t142607),(6,t142608)])
theorem t103179_ok : checkTreeNode 11 72 10 [2,0,1,6,0,3,0,8,5,4] [] [] t103179 = true := by
  dsimp only [t103179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142605_ok,t142606_ok,t142607_ok,t142608_ok]
  decide +kernel
def t103178 : CertTree := (.branch false t142601 [(1,t142602),(4,t142603),(7,t142604)])
theorem t103178_ok : checkTreeNode 11 72 10 [2,0,1,6,0,3,8,0,5,4] [] [] t103178 = true := by
  dsimp only [t103178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142601_ok,t142602_ok,t142603_ok,t142604_ok]
  decide +kernel
def t103177 : CertTree := (.branch false t142596 [(3,t142597),(4,t142598),(6,t142599),(8,t142600)])
theorem t103177_ok : checkTreeNode 11 72 10 [2,6,1,0,0,3,0,5,0,4] [] [] t103177 = true := by
  dsimp only [t103177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142596_ok,t142597_ok,t142598_ok,t142599_ok,t142600_ok]
  decide +kernel
def t103176 : CertTree := (.branch false t142592 [(1,t142593),(3,t142594),(7,t142595)])
theorem t103176_ok : checkTreeNode 11 72 10 [2,0,1,0,6,3,5,0,7,4] [] [] t103176 = true := by
  dsimp only [t103176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142592_ok,t142593_ok,t142594_ok,t142595_ok]
  decide +kernel
def t103175 : CertTree := (.conflictDup 4 7 7 10)
theorem t103175_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,7,6,4] [] [] t103175 = true := by
  decide +kernel
def t103174 : CertTree := (.conflictDup 2 4 8 10)
theorem t103174_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,7,6,4] [] [] t103174 = true := by
  decide +kernel
def t103173 : CertTree := (.conflictDup 1 3 8 10)
theorem t103173_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,7,6,4] [] [] t103173 = true := by
  decide +kernel
def t103172 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103172_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,7,6,4] [9] [] t103172 = true := by
  decide +kernel
def t103171 : CertTree := (.conflictDup 4 7 7 10)
theorem t103171_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,6,7,4] [] [] t103171 = true := by
  decide +kernel
def t103170 : CertTree := (.conflictDup 3 6 7 10)
theorem t103170_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,6,7,4] [] [] t103170 = true := by
  decide +kernel
def t103169 : CertTree := (.conflictDup 0 2 8 10)
theorem t103169_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,6,7,4] [] [] t103169 = true := by
  decide +kernel
def t103168 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103168_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,6,7,4] [9] [] t103168 = true := by
  decide +kernel
def t103167 : CertTree := (.dual 9999 [(833,p 0x1e314818a3162082),(417,p 0x1a314818a3122082),(208,p 0x1a294814a3122082),(209,p 0x1884)] [])
theorem t103167_ok : checkTreeNode 11 72 10 [2,0,1,5,0,3,7,9,8,4] [] [] t103167 = true := by
  decide +kernel
def t103166 : CertTree := (.conflictDup 4 6 8 10)
theorem t103166_ok : checkTreeNode 11 72 10 [2,0,1,5,9,3,7,0,8,4] [] [] t103166 = true := by
  decide +kernel
def t103165 : CertTree := (.conflictDup 0 3 8 10)
theorem t103165_ok : checkTreeNode 11 72 10 [2,9,1,5,0,3,7,0,8,4] [] [] t103165 = true := by
  decide +kernel
def t103164 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103164_ok : checkTreeNode 11 72 10 [2,0,1,5,0,3,7,0,8,4] [9] [] t103164 = true := by
  decide +kernel
def t103163 : CertTree := (.branch false t142588 [(1,t142589),(4,t142590),(7,t142591)])
theorem t103163_ok : checkTreeNode 11 72 10 [2,0,1,6,0,3,8,0,4,5] [] [] t103163 = true := by
  dsimp only [t103163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142588_ok,t142589_ok,t142590_ok,t142591_ok]
  decide +kernel
def t103162 : CertTree := (.conflictDup 4 7 7 10)
theorem t103162_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,7,4,6] [] [] t103162 = true := by
  decide +kernel
def t103161 : CertTree := (.conflictDup 2 4 8 10)
theorem t103161_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,7,4,6] [] [] t103161 = true := by
  decide +kernel
def t103160 : CertTree := (.conflictDup 1 3 8 10)
theorem t103160_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,7,4,6] [] [] t103160 = true := by
  decide +kernel
def t103159 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103159_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,7,4,6] [9] [] t103159 = true := by
  decide +kernel
def t103158 : CertTree := (.conflictDup 4 7 7 10)
theorem t103158_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,6,4,7] [] [] t103158 = true := by
  decide +kernel
def t103157 : CertTree := (.conflictDup 3 6 7 10)
theorem t103157_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,6,4,7] [] [] t103157 = true := by
  decide +kernel
def t103156 : CertTree := (.conflictDup 0 2 8 10)
theorem t103156_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,6,4,7] [] [] t103156 = true := by
  decide +kernel
def t103155 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103155_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,6,4,7] [9] [] t103155 = true := by
  decide +kernel
def t63936 : CertTree := (.conflictDup 5 7 7 9)
theorem t63936_ok : checkTreeNode 11 72 9 [2,0,1,0,7,3,8,6,5,4] [] [] t63936 = true := by
  decide +kernel
def t63935 : CertTree := (.conflictDup 2 4 8 10)
theorem t63935_ok : checkTreeNode 11 72 9 [2,0,1,8,7,3,0,6,5,4] [] [] t63935 = true := by
  decide +kernel
def t63934 : CertTree := (.conflictDup 1 3 8 10)
theorem t63934_ok : checkTreeNode 11 72 9 [2,8,1,0,7,3,0,6,5,4] [] [] t63934 = true := by
  decide +kernel
def t63933 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63933_ok : checkTreeNode 11 72 9 [2,0,1,0,7,3,0,6,5,4] [8] [] t63933 = true := by
  decide +kernel
def t63932 : CertTree := (.advance 8 10 t103180)
theorem t63932_ok : checkTreeNode 11 72 9 [2,0,1,7,0,3,0,6,5,4] [] [] t63932 = true := by
  dsimp only [t63932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103180_ok]
  decide +kernel
def t63931 : CertTree := (.advance 8 10 t103179)
theorem t63931_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,0,8,5,4] [] [] t63931 = true := by
  dsimp only [t63931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103179_ok]
  decide +kernel
def t63930 : CertTree := (.advance 8 10 t103178)
theorem t63930_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,8,0,5,4] [] [] t63930 = true := by
  dsimp only [t63930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103178_ok]
  decide +kernel
def t63929 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t63929_ok : checkTreeNode 11 72 9 [2,0,1,6,8,3,0,0,5,4] [] [] t63929 = true := by
  decide +kernel
def t63928 : CertTree := (.conflictDup 1 3 8 10)
theorem t63928_ok : checkTreeNode 11 72 9 [2,8,1,6,0,3,0,0,5,4] [] [] t63928 = true := by
  decide +kernel
def t63927 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63927_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,0,0,5,4] [8] [] t63927 = true := by
  decide +kernel
def t63926 : CertTree := (.conflictDup 5 7 8 10)
theorem t63926_ok : checkTreeNode 11 72 9 [2,0,1,0,6,3,8,5,7,4] [] [] t63926 = true := by
  decide +kernel
def t63925 : CertTree := (.conflictDup 2 4 4 6)
theorem t63925_ok : checkTreeNode 11 72 9 [2,0,1,8,6,3,0,5,7,4] [] [] t63925 = true := by
  decide +kernel
def t63924 : CertTree := (.conflictDup 0 3 8 10)
theorem t63924_ok : checkTreeNode 11 72 9 [2,8,1,0,6,3,0,5,7,4] [] [] t63924 = true := by
  decide +kernel
def t63923 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63923_ok : checkTreeNode 11 72 9 [2,0,1,0,6,3,0,5,7,4] [8] [] t63923 = true := by
  decide +kernel
def t63922 : CertTree := (.advance 0 3 t103177)
theorem t63922_ok : checkTreeNode 11 72 9 [2,6,1,0,0,3,0,5,0,4] [] [] t63922 = true := by
  dsimp only [t63922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103177_ok]
  decide +kernel
def t63921 : CertTree := (.advance 4 6 t103176)
theorem t63921_ok : checkTreeNode 11 72 9 [2,0,1,0,6,3,5,0,7,4] [] [] t63921 = true := by
  dsimp only [t63921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103176_ok]
  decide +kernel
def t63920 : CertTree := (.branch false t103172 [(1,t103173),(3,t103174),(6,t103175)])
theorem t63920_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,7,6,4] [] [] t63920 = true := by
  dsimp only [t63920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103172_ok,t103173_ok,t103174_ok,t103175_ok]
  decide +kernel
def t63919 : CertTree := (.branch false t103168 [(1,t103169),(3,t103170),(6,t103171)])
theorem t63919_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,6,7,4] [] [] t63919 = true := by
  dsimp only [t63919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103168_ok,t103169_ok,t103170_ok,t103171_ok]
  decide +kernel
def t63918 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t63918_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,0,8,7,4] [] [] t63918 = true := by
  decide +kernel
def t63917 : CertTree := (.conflictDup 5 7 8 10)
theorem t63917_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,8,0,7,4] [] [] t63917 = true := by
  decide +kernel
def t63916 : CertTree := (.conflictDup 4 6 8 10)
theorem t63916_ok : checkTreeNode 11 72 9 [2,0,1,5,8,3,0,0,7,4] [] [] t63916 = true := by
  decide +kernel
def t63915 : CertTree := (.conflictDup 0 3 8 10)
theorem t63915_ok : checkTreeNode 11 72 9 [2,8,1,5,0,3,0,0,7,4] [] [] t63915 = true := by
  decide +kernel
def t63914 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63914_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,0,0,7,4] [8] [] t63914 = true := by
  decide +kernel
def t63913 : CertTree := (.branch false t103164 [(1,t103165),(4,t103166),(7,t103167)])
theorem t63913_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,7,0,8,4] [] [] t63913 = true := by
  dsimp only [t63913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103164_ok,t103165_ok,t103166_ok,t103167_ok]
  decide +kernel
def t63912 : CertTree := (.dual 9999 [(385,p 0x54a4a0524e292622394818a3162882),(384,p 0x54a4a0524e29261e314818a3122082),(769,p 0x2a525025271a294814a3122082)] [])
theorem t63912_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,7,8,0,4] [] [] t63912 = true := by
  decide +kernel
def t63911 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t63911_ok : checkTreeNode 11 72 9 [2,0,1,5,8,3,7,0,0,4] [] [] t63911 = true := by
  decide +kernel
def t63910 : CertTree := (.conflictDup 0 2 5 7)
theorem t63910_ok : checkTreeNode 11 72 9 [2,8,1,5,0,3,7,0,0,4] [] [] t63910 = true := by
  decide +kernel
def t63909 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t63909_ok : checkTreeNode 11 72 9 [2,0,1,5,0,3,7,0,0,4] [8] [] t63909 = true := by
  decide +kernel
def t63908 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t63908_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,0,8,4,5] [] [] t63908 = true := by
  decide +kernel
def t63907 : CertTree := (.advance 8 10 t103163)
theorem t63907_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,8,0,4,5] [] [] t63907 = true := by
  dsimp only [t63907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103163_ok]
  decide +kernel
def t63906 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63906_ok : checkTreeNode 11 72 9 [2,0,1,6,8,3,0,0,4,5] [] [] t63906 = true := by
  decide +kernel
def t63905 : CertTree := (.conflictDup 1 3 8 10)
theorem t63905_ok : checkTreeNode 11 72 9 [2,8,1,6,0,3,0,0,4,5] [] [] t63905 = true := by
  decide +kernel
def t63904 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63904_ok : checkTreeNode 11 72 9 [2,0,1,6,0,3,0,0,4,5] [8] [] t63904 = true := by
  decide +kernel
def t63903 : CertTree := (.branch false t103159 [(1,t103160),(3,t103161),(6,t103162)])
theorem t63903_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,7,4,6] [] [] t63903 = true := by
  dsimp only [t63903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103159_ok,t103160_ok,t103161_ok,t103162_ok]
  decide +kernel
def t63902 : CertTree := (.branch false t103155 [(1,t103156),(3,t103157),(6,t103158)])
theorem t63902_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,6,4,7] [] [] t63902 = true := by
  dsimp only [t63902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103155_ok,t103156_ok,t103157_ok,t103158_ok]
  decide +kernel
def t32765 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t32765_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,6,5,4] [] [] t32765 = true := by
  decide +kernel
def t32764 : CertTree := (.branch false t63933 [(1,t63934),(3,t63935),(6,t63936)])
theorem t32764_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,6,5,4] [] [] t32764 = true := by
  dsimp only [t32764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63933_ok,t63934_ok,t63935_ok,t63936_ok]
  decide +kernel
def t32763 : CertTree := (.advance 2 4 t63932)
theorem t32763_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,6,5,4] [] [] t32763 = true := by
  dsimp only [t32763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63932_ok]
  decide +kernel
def t32762 : CertTree := (.conflictDup 0 2 8 10)
theorem t32762_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,6,5,4] [] [] t32762 = true := by
  decide +kernel
def t32761 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32761_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,6,5,4] [7] [] t32761 = true := by
  decide +kernel
def t32760 : CertTree := (.branch false t63927 [(1,t63928),(4,t63929),(6,t63930),(7,t63931)])
theorem t32760_ok : checkTreeNode 11 72 8 [2,0,1,6,0,3,0,0,5,4] [] [] t32760 = true := by
  dsimp only [t32760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63927_ok,t63928_ok,t63929_ok,t63930_ok,t63931_ok]
  decide +kernel
def t32759 : CertTree := (.conflictDup 5 7 8 10)
theorem t32759_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,5,6,4] [] [] t32759 = true := by
  decide +kernel
def t32758 : CertTree := (.conflictDup 4 6 8 10)
theorem t32758_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,5,6,4] [] [] t32758 = true := by
  decide +kernel
def t32757 : CertTree := (.dual 10003 [(556,p 0x1528e61a314818a3122082),(1111,p 0x1320e61a314818a3122082)] [])
theorem t32757_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,5,6,4] [] [] t32757 = true := by
  decide +kernel
def t32756 : CertTree := (.conflictDup 0 3 8 10)
theorem t32756_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,5,6,4] [] [] t32756 = true := by
  decide +kernel
def t32755 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32755_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,5,6,4] [7] [] t32755 = true := by
  decide +kernel
def t32754 : CertTree := (.branch false t63923 [(1,t63924),(3,t63925),(6,t63926)])
theorem t32754_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,0,5,7,4] [] [] t32754 = true := by
  dsimp only [t32754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63923_ok,t63924_ok,t63925_ok,t63926_ok]
  decide +kernel
def t32753 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32753_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,7,5,0,4] [] [] t32753 = true := by
  decide +kernel
def t32752 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32752_ok : checkTreeNode 11 72 8 [2,0,1,7,6,3,0,5,0,4] [] [] t32752 = true := by
  decide +kernel
def t32751 : CertTree := (.conflictDup 0 2 4 6)
theorem t32751_ok : checkTreeNode 11 72 8 [2,7,1,0,6,3,0,5,0,4] [] [] t32751 = true := by
  decide +kernel
def t32750 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32750_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,0,5,0,4] [7] [] t32750 = true := by
  decide +kernel
def t32749 : CertTree := (.advance 0 2 t63922)
theorem t32749_ok : checkTreeNode 11 72 8 [2,6,1,0,0,3,0,5,0,4] [] [] t32749 = true := by
  dsimp only [t32749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63922_ok]
  decide +kernel
def t32748 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t32748_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,5,7,6,4] [] [] t32748 = true := by
  decide +kernel
def t32747 : CertTree := (.conflictDup 4 6 8 10)
theorem t32747_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,5,0,6,4] [] [] t32747 = true := by
  decide +kernel
def t32746 : CertTree := (.conflictDup 2 4 5 7)
theorem t32746_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,5,0,6,4] [] [] t32746 = true := by
  decide +kernel
def t32745 : CertTree := (.conflictDup 0 3 8 10)
theorem t32745_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,5,0,6,4] [] [] t32745 = true := by
  decide +kernel
def t32744 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32744_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,5,0,6,4] [7] [] t32744 = true := by
  decide +kernel
def t32743 : CertTree := (.advance 5 7 t63921)
theorem t32743_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,5,0,7,4] [] [] t32743 = true := by
  dsimp only [t32743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63921_ok]
  decide +kernel
def t32742 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32742_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,5,7,0,4] [] [] t32742 = true := by
  decide +kernel
def t32741 : CertTree := (.conflictDup 2 4 5 7)
theorem t32741_ok : checkTreeNode 11 72 8 [2,0,1,7,6,3,5,0,0,4] [] [] t32741 = true := by
  decide +kernel
def t32740 : CertTree := (.conflictDup 1 3 5 7)
theorem t32740_ok : checkTreeNode 11 72 8 [2,7,1,0,6,3,5,0,0,4] [] [] t32740 = true := by
  decide +kernel
def t32739 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t32739_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,5,0,0,4] [7] [] t32739 = true := by
  decide +kernel
def t32738 : CertTree := (.advance 4 6 t63920)
theorem t32738_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,7,6,4] [] [] t32738 = true := by
  dsimp only [t32738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63920_ok]
  decide +kernel
def t32737 : CertTree := (.conflictDup 5 7 8 10)
theorem t32737_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,0,6,4] [] [] t32737 = true := by
  decide +kernel
def t32736 : CertTree := (.conflictDup 2 4 4 6)
theorem t32736_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,0,6,4] [] [] t32736 = true := by
  decide +kernel
def t32735 : CertTree := (.conflictDup 0 3 8 10)
theorem t32735_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,0,6,4] [] [] t32735 = true := by
  decide +kernel
def t32734 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32734_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,0,6,4] [7] [] t32734 = true := by
  decide +kernel
def t32733 : CertTree := (.advance 4 6 t63919)
theorem t32733_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,6,7,4] [] [] t32733 = true := by
  dsimp only [t32733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63919_ok]
  decide +kernel
def t32732 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32732_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,6,0,4] [] [] t32732 = true := by
  decide +kernel
def t32731 : CertTree := (.conflictDup 2 4 4 6)
theorem t32731_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,6,0,4] [] [] t32731 = true := by
  decide +kernel
def t32730 : CertTree := (.conflictDup 1 3 4 6)
theorem t32730_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,6,0,4] [] [] t32730 = true := by
  decide +kernel
def t32729 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32729_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,6,0,4] [7] [] t32729 = true := by
  decide +kernel
def t32728 : CertTree := (.branch false t63914 [(1,t63915),(4,t63916),(6,t63917),(7,t63918)])
theorem t32728_ok : checkTreeNode 11 72 8 [2,0,1,5,0,3,0,0,7,4] [] [] t32728 = true := by
  dsimp only [t32728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63914_ok,t63915_ok,t63916_ok,t63917_ok,t63918_ok]
  decide +kernel
def t32727 : CertTree := (.dual 10003 [(439,p 0xa94941528e61e314818a3122082),(1140,p 0xa94941320e61a314818a3122082),(88,p 0x1529282241cc14a5122082)] [])
theorem t32727_ok : checkTreeNode 11 72 8 [2,0,1,5,0,3,0,7,0,4] [] [] t32727 = true := by
  decide +kernel
def t32726 : CertTree := (.branch false t63909 [(1,t63910),(4,t63911),(7,t63912),(8,t63913)])
theorem t32726_ok : checkTreeNode 11 72 8 [2,0,1,5,0,3,7,0,0,4] [] [] t32726 = true := by
  dsimp only [t32726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63909_ok,t63910_ok,t63911_ok,t63912_ok,t63913_ok]
  decide +kernel
def t32725 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32725_ok : checkTreeNode 11 72 8 [2,0,1,5,7,3,0,0,0,4] [] [] t32725 = true := by
  decide +kernel
def t32724 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t32724_ok : checkTreeNode 11 72 8 [2,7,1,5,0,3,0,0,0,4] [] [] t32724 = true := by
  decide +kernel
def t32723 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t32723_ok : checkTreeNode 11 72 8 [2,0,1,5,0,3,0,0,0,4] [7] [] t32723 = true := by
  decide +kernel
def t32722 : CertTree := (.conflictDup 5 7 7 9)
theorem t32722_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,6,4,5] [] [] t32722 = true := by
  decide +kernel
def t32721 : CertTree := (.conflictDup 4 6 7 9)
theorem t32721_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,6,4,5] [] [] t32721 = true := by
  decide +kernel
def t32720 : CertTree := (.dual 10003 [(556,p 0x1528e61a314818a3122082),(1111,p 0x1320e61a314818a3122082)] [])
theorem t32720_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,6,4,5] [] [] t32720 = true := by
  decide +kernel
def t32719 : CertTree := (.conflictDup 0 2 8 10)
theorem t32719_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,6,4,5] [] [] t32719 = true := by
  decide +kernel
def t32718 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32718_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,6,4,5] [7] [] t32718 = true := by
  decide +kernel
def t32717 : CertTree := (.branch false t63904 [(1,t63905),(4,t63906),(6,t63907),(7,t63908)])
theorem t32717_ok : checkTreeNode 11 72 8 [2,0,1,6,0,3,0,0,4,5] [] [] t32717 = true := by
  dsimp only [t32717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63904_ok,t63905_ok,t63906_ok,t63907_ok,t63908_ok]
  decide +kernel
def t32716 : CertTree := (.conflictDup 5 7 8 10)
theorem t32716_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,5,4,6] [] [] t32716 = true := by
  decide +kernel
def t32715 : CertTree := (.conflictDup 4 6 8 10)
theorem t32715_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,5,4,6] [] [] t32715 = true := by
  decide +kernel
def t32714 : CertTree := (.dual 10003 [(667,p 0x1528e61e314818a3122082),(866,p 0x1120e61a314818a3122082),(134,p 0x2241cc14a5122082)] [])
theorem t32714_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,5,4,6] [] [] t32714 = true := by
  decide +kernel
def t32713 : CertTree := (.conflictDup 0 3 8 10)
theorem t32713_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,5,4,6] [] [] t32713 = true := by
  decide +kernel
def t32712 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32712_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,5,4,6] [7] [] t32712 = true := by
  decide +kernel
def t32711 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t32711_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,5,7,4,6] [] [] t32711 = true := by
  decide +kernel
def t32710 : CertTree := (.conflictDup 4 6 8 10)
theorem t32710_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,5,0,4,6] [] [] t32710 = true := by
  decide +kernel
def t32709 : CertTree := (.conflictDup 2 4 5 7)
theorem t32709_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,5,0,4,6] [] [] t32709 = true := by
  decide +kernel
def t32708 : CertTree := (.conflictDup 0 3 8 10)
theorem t32708_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,5,0,4,6] [] [] t32708 = true := by
  decide +kernel
def t32707 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32707_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,5,0,4,6] [7] [] t32707 = true := by
  decide +kernel
def t32706 : CertTree := (.advance 4 6 t63903)
theorem t32706_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,7,4,6] [] [] t32706 = true := by
  dsimp only [t32706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63903_ok]
  decide +kernel
def t32705 : CertTree := (.conflictDup 5 7 8 10)
theorem t32705_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,0,4,6] [] [] t32705 = true := by
  decide +kernel
def t32704 : CertTree := (.conflictDup 2 4 4 6)
theorem t32704_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,0,4,6] [] [] t32704 = true := by
  decide +kernel
def t32703 : CertTree := (.conflictDup 0 3 8 10)
theorem t32703_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,0,4,6] [] [] t32703 = true := by
  decide +kernel
def t32702 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t32702_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,0,4,6] [7] [] t32702 = true := by
  decide +kernel
def t32701 : CertTree := (.advance 4 6 t63902)
theorem t32701_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,6,4,7] [] [] t32701 = true := by
  dsimp only [t32701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63902_ok]
  decide +kernel
def t32700 : CertTree := (.conflictDup 5 7 7 9)
theorem t32700_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,6,4,0] [] [] t32700 = true := by
  decide +kernel
def t32699 : CertTree := (.conflictDup 2 4 4 6)
theorem t32699_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,6,4,0] [] [] t32699 = true := by
  decide +kernel
def t32698 : CertTree := (.conflictDup 0 3 7 9)
theorem t32698_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,6,4,0] [] [] t32698 = true := by
  decide +kernel
def t32697 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32697_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,6,4,0] [7] [] t32697 = true := by
  decide +kernel
def t13992 : CertTree := (.branch false t32761 [(1,t32762),(3,t32763),(4,t32764),(6,t32765)])
theorem t13992_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,6,5,4] [] [] t13992 = true := by
  dsimp only [t13992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32761_ok,t32762_ok,t32763_ok,t32764_ok,t32765_ok]
  decide +kernel
def t13991 : CertTree := (.conflictDup 5 7 8 10)
theorem t13991_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,0,5,4] [] [] t13991 = true := by
  decide +kernel
def t13990 : CertTree := (.conflictDup 4 6 8 10)
theorem t13990_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,0,5,4] [] [] t13990 = true := by
  decide +kernel
def t13989 : CertTree := (.advance 2 4 t32760)
theorem t13989_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,0,5,4] [] [] t13989 = true := by
  dsimp only [t13989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32760_ok]
  decide +kernel
def t13988 : CertTree := (.conflictDup 0 3 8 10)
theorem t13988_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,0,5,4] [] [] t13988 = true := by
  decide +kernel
def t13987 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13987_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,0,5,4] [6] [] t13987 = true := by
  decide +kernel
def t13986 : CertTree := (.branch false t32755 [(1,t32756),(3,t32757),(4,t32758),(6,t32759)])
theorem t13986_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,5,6,4] [] [] t13986 = true := by
  dsimp only [t13986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32755_ok,t32756_ok,t32757_ok,t32758_ok,t32759_ok]
  decide +kernel
def t13985 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t13985_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,5,0,4] [] [] t13985 = true := by
  decide +kernel
def t13984 : CertTree := (.branch false t32750 [(1,t32751),(3,t32752),(6,t32753),(8,t32754)])
theorem t13984_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,5,0,4] [] [] t13984 = true := by
  dsimp only [t13984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32750_ok,t32751_ok,t32752_ok,t32753_ok,t32754_ok]
  decide +kernel
def t13983 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t13983_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,5,0,4] [] [] t13983 = true := by
  decide +kernel
def t13982 : CertTree := (.advance 1 3 t32749)
theorem t13982_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,5,0,4] [] [] t13982 = true := by
  dsimp only [t13982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32749_ok]
  decide +kernel
def t13981 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t13981_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,5,0,4] [6] [] t13981 = true := by
  decide +kernel
def t13980 : CertTree := (.branch false t32744 [(1,t32745),(3,t32746),(4,t32747),(7,t32748)])
theorem t13980_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,0,6,4] [] [] t13980 = true := by
  dsimp only [t13980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32744_ok,t32745_ok,t32746_ok,t32747_ok,t32748_ok]
  decide +kernel
def t13979 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t13979_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,6,0,4] [] [] t13979 = true := by
  decide +kernel
def t13978 : CertTree := (.branch false t32739 [(1,t32740),(3,t32741),(7,t32742),(8,t32743)])
theorem t13978_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,5,0,0,4] [] [] t13978 = true := by
  dsimp only [t13978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32739_ok,t32740_ok,t32741_ok,t32742_ok,t32743_ok]
  decide +kernel
def t13977 : CertTree := (.dual 16 [(1,p 0xaaa520e29061e39481ca3122082),(1,p 0xaaa4a0e21061e314818a3122082),(1,p 0x1521080e1882),(1,p 0x4a52)] [])
theorem t13977_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,5,0,0,4] [] [] t13977 = true := by
  decide +kernel
def t13976 : CertTree := (.conflictDup 0 2 5 7)
theorem t13976_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,5,0,0,4] [] [] t13976 = true := by
  decide +kernel
def t13975 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t13975_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,0,0,4] [6] [] t13975 = true := by
  decide +kernel
def t13974 : CertTree := (.branch false t32734 [(1,t32735),(3,t32736),(6,t32737),(7,t32738)])
theorem t13974_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,0,6,4] [] [] t13974 = true := by
  dsimp only [t13974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32734_ok,t32735_ok,t32736_ok,t32737_ok,t32738_ok]
  decide +kernel
def t13973 : CertTree := (.branch false t32729 [(1,t32730),(3,t32731),(6,t32732),(8,t32733)])
theorem t13973_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,6,0,4] [] [] t13973 = true := by
  dsimp only [t13973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32729_ok,t32730_ok,t32731_ok,t32732_ok,t32733_ok]
  decide +kernel
def t13972 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t13972_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,6,0,0,4] [] [] t13972 = true := by
  decide +kernel
def t13971 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t13971_ok : checkTreeNode 11 72 7 [2,0,1,6,5,3,0,0,0,4] [] [] t13971 = true := by
  decide +kernel
def t13970 : CertTree := (.conflictDup 0 2 4 6)
theorem t13970_ok : checkTreeNode 11 72 7 [2,6,1,0,5,3,0,0,0,4] [] [] t13970 = true := by
  decide +kernel
def t13969 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t13969_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,0,0,4] [6] [] t13969 = true := by
  decide +kernel
def t13968 : CertTree := (.branch false t32723 [(1,t32724),(4,t32725),(6,t32726),(7,t32727),(8,t32728)])
theorem t13968_ok : checkTreeNode 11 72 7 [2,0,1,5,0,3,0,0,0,4] [] [] t13968 = true := by
  dsimp only [t13968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32723_ok,t32724_ok,t32725_ok,t32726_ok,t32727_ok,t32728_ok]
  decide +kernel
def t13967 : CertTree := (.branch false t32718 [(1,t32719),(3,t32720),(4,t32721),(6,t32722)])
theorem t13967_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,6,4,5] [] [] t13967 = true := by
  dsimp only [t13967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32718_ok,t32719_ok,t32720_ok,t32721_ok,t32722_ok]
  decide +kernel
def t13966 : CertTree := (.conflictDup 5 7 8 10)
theorem t13966_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,0,4,5] [] [] t13966 = true := by
  decide +kernel
def t13965 : CertTree := (.conflictDup 4 6 8 10)
theorem t13965_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,0,4,5] [] [] t13965 = true := by
  decide +kernel
def t13964 : CertTree := (.advance 2 4 t32717)
theorem t13964_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,0,4,5] [] [] t13964 = true := by
  dsimp only [t13964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32717_ok]
  decide +kernel
def t13963 : CertTree := (.conflictDup 0 3 8 10)
theorem t13963_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,0,4,5] [] [] t13963 = true := by
  decide +kernel
def t13962 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13962_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,0,4,5] [6] [] t13962 = true := by
  decide +kernel
def t13961 : CertTree := (.branch false t32712 [(1,t32713),(3,t32714),(4,t32715),(6,t32716)])
theorem t13961_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,5,4,6] [] [] t13961 = true := by
  dsimp only [t13961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32712_ok,t32713_ok,t32714_ok,t32715_ok,t32716_ok]
  decide +kernel
def t13960 : CertTree := (.conflictDup 5 7 7 9)
theorem t13960_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,5,4,0] [] [] t13960 = true := by
  decide +kernel
def t13959 : CertTree := (.conflictDup 4 6 7 9)
theorem t13959_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,5,4,0] [] [] t13959 = true := by
  decide +kernel
def t13958 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t13958_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,5,4,0] [] [] t13958 = true := by
  decide +kernel
def t13957 : CertTree := (.conflictDup 0 3 7 9)
theorem t13957_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,5,4,0] [] [] t13957 = true := by
  decide +kernel
def t13956 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t13956_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,5,4,0] [6] [] t13956 = true := by
  decide +kernel
def t13955 : CertTree := (.branch false t32707 [(1,t32708),(3,t32709),(4,t32710),(7,t32711)])
theorem t13955_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,0,4,6] [] [] t13955 = true := by
  dsimp only [t13955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32707_ok,t32708_ok,t32709_ok,t32710_ok,t32711_ok]
  decide +kernel
def t13954 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t13954_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,6,4,0] [] [] t13954 = true := by
  decide +kernel
def t13953 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13953_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,5,0,4,0] [] [] t13953 = true := by
  decide +kernel
def t13952 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t13952_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,5,0,4,0] [] [] t13952 = true := by
  decide +kernel
def t13951 : CertTree := (.conflictDup 0 2 5 7)
theorem t13951_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,5,0,4,0] [] [] t13951 = true := by
  decide +kernel
def t13950 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t13950_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,5,0,4,0] [6] [] t13950 = true := by
  decide +kernel
def t13949 : CertTree := (.branch false t32702 [(1,t32703),(3,t32704),(6,t32705),(7,t32706)])
theorem t13949_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,0,4,6] [] [] t13949 = true := by
  dsimp only [t13949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32702_ok,t32703_ok,t32704_ok,t32705_ok,t32706_ok]
  decide +kernel
def t13948 : CertTree := (.branch false t32697 [(1,t32698),(3,t32699),(6,t32700),(9,t32701)])
theorem t13948_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,6,4,0] [] [] t13948 = true := by
  dsimp only [t13948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32697_ok,t32698_ok,t32699_ok,t32700_ok,t32701_ok]
  decide +kernel
def t13947 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13947_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,6,0,4,0] [] [] t13947 = true := by
  decide +kernel
def t13946 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t13946_ok : checkTreeNode 11 72 7 [2,0,1,6,5,3,0,0,4,0] [] [] t13946 = true := by
  decide +kernel
def t13945 : CertTree := (.conflictDup 0 2 4 6)
theorem t13945_ok : checkTreeNode 11 72 7 [2,6,1,0,5,3,0,0,4,0] [] [] t13945 = true := by
  decide +kernel
def t13944 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t13944_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,0,4,0] [6] [] t13944 = true := by
  decide +kernel
def t4582 : CertTree := (.branch false t13987 [(1,t13988),(3,t13989),(4,t13990),(6,t13991),(7,t13992)])
theorem t4582_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,0,5,4] [] [] t4582 = true := by
  dsimp only [t4582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13987_ok,t13988_ok,t13989_ok,t13990_ok,t13991_ok,t13992_ok]
  decide +kernel
def t4581 : CertTree := (.branch false t13981 [(1,t13982),(3,t13983),(4,t13984),(6,t13985),(8,t13986)])
theorem t4581_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,5,0,4] [] [] t4581 = true := by
  dsimp only [t4581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13981_ok,t13982_ok,t13983_ok,t13984_ok,t13985_ok,t13986_ok]
  decide +kernel
def t4580 : CertTree := (.branch false t13975 [(1,t13976),(3,t13977),(4,t13978),(7,t13979),(8,t13980)])
theorem t4580_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,5,0,0,4] [] [] t4580 = true := by
  dsimp only [t4580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13975_ok,t13976_ok,t13977_ok,t13978_ok,t13979_ok,t13980_ok]
  decide +kernel
def t4579 : CertTree := (.branch false t13969 [(1,t13970),(3,t13971),(6,t13972),(7,t13973),(8,t13974)])
theorem t4579_ok : checkTreeNode 11 72 6 [2,0,1,0,5,3,0,0,0,4] [] [] t4579 = true := by
  dsimp only [t4579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13969_ok,t13970_ok,t13971_ok,t13972_ok,t13973_ok,t13974_ok]
  decide +kernel
def t4578 : CertTree := (.advance 2 4 t13968)
theorem t4578_ok : checkTreeNode 11 72 6 [2,0,1,5,0,3,0,0,0,4] [] [] t4578 = true := by
  dsimp only [t4578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13968_ok]
  decide +kernel
def t4577 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t4577_ok : checkTreeNode 11 72 6 [2,5,1,0,0,3,0,0,0,4] [] [] t4577 = true := by
  decide +kernel
def t4576 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t4576_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,0,0,4] [5] [] t4576 = true := by
  decide +kernel
def t4575 : CertTree := (.branch false t13962 [(1,t13963),(3,t13964),(4,t13965),(6,t13966),(7,t13967)])
theorem t4575_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,0,4,5] [] [] t4575 = true := by
  dsimp only [t4575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13962_ok,t13963_ok,t13964_ok,t13965_ok,t13966_ok,t13967_ok]
  decide +kernel
def t4574 : CertTree := (.branch false t13956 [(1,t13957),(3,t13958),(4,t13959),(6,t13960),(9,t13961)])
theorem t4574_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,5,4,0] [] [] t4574 = true := by
  dsimp only [t4574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13956_ok,t13957_ok,t13958_ok,t13959_ok,t13960_ok,t13961_ok]
  decide +kernel
def t4573 : CertTree := (.branch false t13950 [(1,t13951),(3,t13952),(4,t13953),(7,t13954),(9,t13955)])
theorem t4573_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,5,0,4,0] [] [] t4573 = true := by
  dsimp only [t4573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13950_ok,t13951_ok,t13952_ok,t13953_ok,t13954_ok,t13955_ok]
  decide +kernel
def t4572 : CertTree := (.branch false t13944 [(1,t13945),(3,t13946),(6,t13947),(7,t13948),(9,t13949)])
theorem t4572_ok : checkTreeNode 11 72 6 [2,0,1,0,5,3,0,0,4,0] [] [] t4572 = true := by
  dsimp only [t4572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13944_ok,t13945_ok,t13946_ok,t13947_ok,t13948_ok,t13949_ok]
  decide +kernel
def t4571 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t4571_ok : checkTreeNode 11 72 6 [2,0,1,5,0,3,0,0,4,0] [] [] t4571 = true := by
  decide +kernel
def t4570 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t4570_ok : checkTreeNode 11 72 6 [2,5,1,0,0,3,0,0,4,0] [] [] t4570 = true := by
  decide +kernel
def t4569 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t4569_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,0,4,0] [5] [] t4569 = true := by
  decide +kernel
def t1154 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1154_ok : checkTreeNode 11 72 5 [2,0,1,4,0,0,3,0,0,0] [] [] t1154 = true := by
  decide +kernel
def t1153 : CertTree := (.dual 10000 [(714,p 0x5554c941c79e58a41842082102),(2143,p 0x1555121071e5922106),(1429,p 0x55344841c6962108),(1428,p 0x1525291a294a),(1429,p 0xa528294a)] [])
theorem t1153_ok : checkTreeNode 11 72 5 [2,4,1,0,0,0,3,0,0,0] [] [] t1153 = true := by
  decide +kernel
def t1152 : CertTree := (.dual 30 [(1,p 0xaaaa94839544f1883162882),(2,p 0xaaaa9483913cd1483122082),(2,p 0xaaa52103cd14840e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t1152_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,3,0,0,0] [4] [] t1152 = true := by
  decide +kernel
def t1151 : CertTree := (.branch false t4576 [(1,t4577),(3,t4578),(4,t4579),(6,t4580),(7,t4581),(8,t4582)])
theorem t1151_ok : checkTreeNode 11 72 5 [2,0,1,0,0,3,0,0,0,4] [] [] t1151 = true := by
  dsimp only [t1151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4576_ok,t4577_ok,t4578_ok,t4579_ok,t4580_ok,t4581_ok,t4582_ok]
  decide +kernel
def t1150 : CertTree := (.branch false t4569 [(1,t4570),(3,t4571),(4,t4572),(6,t4573),(7,t4574),(9,t4575)])
theorem t1150_ok : checkTreeNode 11 72 5 [2,0,1,0,0,3,0,0,4,0] [] [] t1150 = true := by
  dsimp only [t1150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4569_ok,t4570_ok,t4571_ok,t4572_ok,t4573_ok,t4574_ok,t4575_ok]
  decide +kernel
end Pure11L72
