import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230229 : CertTree := (.conflictDup 2 5 7 10)
theorem t230229_ok : checkTreeNode 11 72 18 [6,9,1,13,8,4,7,17,2,3] [] [] t230229 = true := by
  decide +kernel
def t230228 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230228_ok : checkTreeNode 11 72 18 [6,9,1,13,8,4,7,0,2,3] [17] [] t230228 = true := by
  decide +kernel
def t230227 : CertTree := (.conflictDup 4 7 7 9)
theorem t230227_ok : checkTreeNode 11 72 18 [6,9,1,13,7,4,8,17,2,3] [] [] t230227 = true := by
  decide +kernel
def t230226 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230226_ok : checkTreeNode 11 72 18 [6,9,1,13,7,4,8,0,2,3] [17] [] t230226 = true := by
  decide +kernel
def t229605 : CertTree := (.branch false t230228 [(7,t230229)])
theorem t229605_ok : checkTreeNode 11 72 17 [6,9,1,13,8,4,7,0,2,3] [] [] t229605 = true := by
  dsimp only [t229605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230228_ok,t230229_ok]
  decide +kernel
def t229604 : CertTree := (.branch false t230226 [(7,t230227)])
theorem t229604_ok : checkTreeNode 11 72 17 [6,9,1,13,7,4,8,0,2,3] [] [] t229604 = true := by
  dsimp only [t229604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230226_ok,t230227_ok]
  decide +kernel
def t228002 : CertTree := (.advance 0 3 t229605)
theorem t228002_ok : checkTreeNode 11 72 16 [6,9,1,13,8,4,7,0,2,3] [] [] t228002 = true := by
  dsimp only [t228002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229605_ok]
  decide +kernel
def t228001 : CertTree := (.advance 0 3 t229604)
theorem t228001_ok : checkTreeNode 11 72 16 [6,9,1,13,7,4,8,0,2,3] [] [] t228001 = true := by
  dsimp only [t228001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229604_ok]
  decide +kernel
def t224868 : CertTree := (.conflictDup 0 3 7 9)
theorem t224868_ok : checkTreeNode 11 72 15 [7,8,1,11,13,4,6,14,2,3] [] [] t224868 = true := by
  decide +kernel
def t224867 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224867_ok : checkTreeNode 11 72 15 [7,8,1,11,13,4,6,0,2,3] [14] [] t224867 = true := by
  decide +kernel
def t224866 : CertTree := (.advance 0 2 t228002)
theorem t224866_ok : checkTreeNode 11 72 15 [6,9,1,13,8,4,7,0,2,3] [] [] t224866 = true := by
  dsimp only [t224866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228002_ok]
  decide +kernel
def t224865 : CertTree := (.advance 0 2 t228001)
theorem t224865_ok : checkTreeNode 11 72 15 [6,9,1,13,7,4,8,0,2,3] [] [] t224865 = true := by
  dsimp only [t224865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228001_ok]
  decide +kernel
def t217934 : CertTree := (.conflictDup 0 2 7 9)
theorem t217934_ok : checkTreeNode 11 72 14 [7,8,1,11,0,4,6,13,2,3] [] [] t217934 = true := by
  decide +kernel
def t217933 : CertTree := (.branch false t224867 [(7,t224868)])
theorem t217933_ok : checkTreeNode 11 72 14 [7,8,1,11,13,4,6,0,2,3] [] [] t217933 = true := by
  dsimp only [t217933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224867_ok,t224868_ok]
  decide +kernel
def t217932 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217932_ok : checkTreeNode 11 72 14 [7,8,1,11,0,4,6,0,2,3] [13] [] t217932 = true := by
  decide +kernel
def t217931 : CertTree := (.conflictDup 0 2 7 9)
theorem t217931_ok : checkTreeNode 11 72 14 [6,9,1,0,8,4,7,13,2,3] [] [] t217931 = true := by
  decide +kernel
def t217930 : CertTree := (.advance 2 4 t224866)
theorem t217930_ok : checkTreeNode 11 72 14 [6,9,1,13,8,4,7,0,2,3] [] [] t217930 = true := by
  dsimp only [t217930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224866_ok]
  decide +kernel
def t217929 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217929_ok : checkTreeNode 11 72 14 [6,9,1,0,8,4,7,0,2,3] [13] [] t217929 = true := by
  decide +kernel
def t217928 : CertTree := (.conflictDup 0 2 7 9)
theorem t217928_ok : checkTreeNode 11 72 14 [6,9,1,0,7,4,8,13,2,3] [] [] t217928 = true := by
  decide +kernel
def t217927 : CertTree := (.advance 2 4 t224865)
theorem t217927_ok : checkTreeNode 11 72 14 [6,9,1,13,7,4,8,0,2,3] [] [] t217927 = true := by
  dsimp only [t217927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224865_ok]
  decide +kernel
def t217926 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217926_ok : checkTreeNode 11 72 14 [6,9,1,0,7,4,8,0,2,3] [13] [] t217926 = true := by
  decide +kernel
def t203556 : CertTree := (.branch false t217932 [(4,t217933),(7,t217934)])
theorem t203556_ok : checkTreeNode 11 72 13 [7,8,1,11,0,4,6,0,2,3] [] [] t203556 = true := by
  dsimp only [t203556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217932_ok,t217933_ok,t217934_ok]
  decide +kernel
def t203555 : CertTree := (.branch false t217929 [(3,t217930),(7,t217931)])
theorem t203555_ok : checkTreeNode 11 72 13 [6,9,1,0,8,4,7,0,2,3] [] [] t203555 = true := by
  dsimp only [t203555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217929_ok,t217930_ok,t217931_ok]
  decide +kernel
def t203554 : CertTree := (.branch false t217926 [(3,t217927),(7,t217928)])
theorem t203554_ok : checkTreeNode 11 72 13 [6,9,1,0,7,4,8,0,2,3] [] [] t203554 = true := by
  dsimp only [t203554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217926_ok,t217927_ok,t217928_ok]
  decide +kernel
def t203553 : CertTree := (.conflictDup 0 3 7 10)
theorem t203553_ok : checkTreeNode 11 72 13 [6,10,1,7,0,4,9,12,2,3] [] [] t203553 = true := by
  decide +kernel
def t203552 : CertTree := (.conflictDup 0 2 4 6)
theorem t203552_ok : checkTreeNode 11 72 13 [6,10,1,7,12,4,9,0,2,3] [] [] t203552 = true := by
  decide +kernel
def t203551 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203551_ok : checkTreeNode 11 72 13 [6,10,1,7,0,4,9,0,2,3] [12] [] t203551 = true := by
  decide +kernel
def t177594 : CertTree := (.conflictDup 0 3 7 10)
theorem t177594_ok : checkTreeNode 11 72 12 [7,8,1,0,0,4,6,11,2,3] [] [] t177594 = true := by
  decide +kernel
def t177593 : CertTree := (.conflictDup 0 2 4 6)
theorem t177593_ok : checkTreeNode 11 72 12 [7,8,1,0,11,4,6,0,2,3] [] [] t177593 = true := by
  decide +kernel
def t177592 : CertTree := (.advance 2 4 t203556)
theorem t177592_ok : checkTreeNode 11 72 12 [7,8,1,11,0,4,6,0,2,3] [] [] t177592 = true := by
  dsimp only [t177592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203556_ok]
  decide +kernel
def t177591 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177591_ok : checkTreeNode 11 72 12 [7,8,1,0,0,4,6,0,2,3] [11] [] t177591 = true := by
  decide +kernel
def t177590 : CertTree := (.conflictDup 0 3 7 10)
theorem t177590_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,0,11,2,3] [] [] t177590 = true := by
  decide +kernel
def t177589 : CertTree := (.conflictDup 0 2 5 7)
theorem t177589_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,11,0,2,3] [] [] t177589 = true := by
  decide +kernel
def t177588 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t177588_ok : checkTreeNode 11 72 12 [7,8,1,11,6,4,0,0,2,3] [] [] t177588 = true := by
  decide +kernel
def t177587 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177587_ok : checkTreeNode 11 72 12 [7,8,1,0,6,4,0,0,2,3] [11] [] t177587 = true := by
  decide +kernel
def t177586 : CertTree := (.advance 4 6 t203555)
theorem t177586_ok : checkTreeNode 11 72 12 [6,9,1,0,8,4,7,0,2,3] [] [] t177586 = true := by
  dsimp only [t177586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203555_ok]
  decide +kernel
def t177585 : CertTree := (.advance 5 7 t203554)
theorem t177585_ok : checkTreeNode 11 72 12 [6,9,1,0,7,4,8,0,2,3] [] [] t177585 = true := by
  dsimp only [t177585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203554_ok]
  decide +kernel
def t177584 : CertTree := (.branch false t203551 [(4,t203552),(7,t203553)])
theorem t177584_ok : checkTreeNode 11 72 12 [6,10,1,7,0,4,9,0,2,3] [] [] t177584 = true := by
  dsimp only [t177584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203551_ok,t203552_ok,t203553_ok]
  decide +kernel
def t177583 : CertTree := (.conflictDup 0 3 7 10)
theorem t177583_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,0,11,2,3] [] [] t177583 = true := by
  decide +kernel
def t177582 : CertTree := (.conflictDup 0 2 5 7)
theorem t177582_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,11,0,2,3] [] [] t177582 = true := by
  decide +kernel
def t177581 : CertTree := (.conflictDup 0 2 4 6)
theorem t177581_ok : checkTreeNode 11 72 12 [6,9,1,7,11,4,0,0,2,3] [] [] t177581 = true := by
  decide +kernel
def t177580 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t177580_ok : checkTreeNode 11 72 12 [6,9,1,7,0,4,0,0,2,3] [11] [] t177580 = true := by
  decide +kernel
def t143460 : CertTree := (.branch false t177591 [(3,t177592),(4,t177593),(7,t177594)])
theorem t143460_ok : checkTreeNode 11 72 11 [7,8,1,0,0,4,6,0,2,3] [] [] t143460 = true := by
  dsimp only [t143460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177591_ok,t177592_ok,t177593_ok,t177594_ok]
  decide +kernel
def t143459 : CertTree := (.branch false t177587 [(3,t177588),(6,t177589),(7,t177590)])
theorem t143459_ok : checkTreeNode 11 72 11 [7,8,1,0,6,4,0,0,2,3] [] [] t143459 = true := by
  dsimp only [t143459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177587_ok,t177588_ok,t177589_ok,t177590_ok]
  decide +kernel
def t143458 : CertTree := (.advance 5 7 t177586)
theorem t143458_ok : checkTreeNode 11 72 11 [6,9,1,0,8,4,7,0,2,3] [] [] t143458 = true := by
  dsimp only [t143458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177586_ok]
  decide +kernel
def t143457 : CertTree := (.conflictDup 0 3 7 10)
theorem t143457_ok : checkTreeNode 11 72 11 [6,8,1,0,0,4,7,10,2,3] [] [] t143457 = true := by
  decide +kernel
def t143456 : CertTree := (.conflictDup 0 2 4 6)
theorem t143456_ok : checkTreeNode 11 72 11 [6,8,1,0,10,4,7,0,2,3] [] [] t143456 = true := by
  decide +kernel
def t143455 : CertTree := (.conflictDup 2 4 5 7)
theorem t143455_ok : checkTreeNode 11 72 11 [6,8,1,10,0,4,7,0,2,3] [] [] t143455 = true := by
  decide +kernel
def t143454 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t143454_ok : checkTreeNode 11 72 11 [6,8,1,0,0,4,7,0,2,3] [10] [] t143454 = true := by
  decide +kernel
def t143453 : CertTree := (.advance 4 6 t177585)
theorem t143453_ok : checkTreeNode 11 72 11 [6,9,1,0,7,4,8,0,2,3] [] [] t143453 = true := by
  dsimp only [t143453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177585_ok]
  decide +kernel
def t143452 : CertTree := (.conflictDup 0 3 7 10)
theorem t143452_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,0,10,2,3] [] [] t143452 = true := by
  decide +kernel
def t143451 : CertTree := (.conflictDup 0 2 5 7)
theorem t143451_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,10,0,2,3] [] [] t143451 = true := by
  decide +kernel
def t143450 : CertTree := (.conflictDup 2 4 4 6)
theorem t143450_ok : checkTreeNode 11 72 11 [6,8,1,10,7,4,0,0,2,3] [] [] t143450 = true := by
  decide +kernel
def t143449 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t143449_ok : checkTreeNode 11 72 11 [6,8,1,0,7,4,0,0,2,3] [10] [] t143449 = true := by
  decide +kernel
def t143448 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143448_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,9,10,2,3] [] [] t143448 = true := by
  decide +kernel
def t143447 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143447_ok : checkTreeNode 11 72 11 [6,0,1,7,10,4,9,0,2,3] [] [] t143447 = true := by
  decide +kernel
def t143446 : CertTree := (.advance 1 3 t177584)
theorem t143446_ok : checkTreeNode 11 72 11 [6,10,1,7,0,4,9,0,2,3] [] [] t143446 = true := by
  dsimp only [t143446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177584_ok]
  decide +kernel
def t143445 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143445_ok : checkTreeNode 11 72 11 [6,0,1,7,0,4,9,0,2,3] [10] [] t143445 = true := by
  decide +kernel
def t143444 : CertTree := (.branch false t177580 [(4,t177581),(6,t177582),(7,t177583)])
theorem t143444_ok : checkTreeNode 11 72 11 [6,9,1,7,0,4,0,0,2,3] [] [] t143444 = true := by
  dsimp only [t143444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177580_ok,t177581_ok,t177582_ok,t177583_ok]
  decide +kernel
def t104070 : CertTree := (.advance 5 7 t143460)
theorem t104070_ok : checkTreeNode 11 72 10 [7,8,1,0,0,4,6,0,2,3] [] [] t104070 = true := by
  dsimp only [t104070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143460_ok]
  decide +kernel
def t104069 : CertTree := (.advance 4 6 t143459)
theorem t104069_ok : checkTreeNode 11 72 10 [7,8,1,0,6,4,0,0,2,3] [] [] t104069 = true := by
  dsimp only [t104069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143459_ok]
  decide +kernel
def t104068 : CertTree := (.conflictDup 5 7 7 9)
theorem t104068_ok : checkTreeNode 11 72 10 [6,0,1,0,8,4,7,9,2,3] [] [] t104068 = true := by
  decide +kernel
def t104067 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104067_ok : checkTreeNode 11 72 10 [6,0,1,9,8,4,7,0,2,3] [] [] t104067 = true := by
  decide +kernel
def t104066 : CertTree := (.advance 1 3 t143458)
theorem t104066_ok : checkTreeNode 11 72 10 [6,9,1,0,8,4,7,0,2,3] [] [] t104066 = true := by
  dsimp only [t104066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143458_ok]
  decide +kernel
def t104065 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104065_ok : checkTreeNode 11 72 10 [6,0,1,0,8,4,7,0,2,3] [9] [] t104065 = true := by
  decide +kernel
def t104064 : CertTree := (.branch false t143454 [(3,t143455),(4,t143456),(7,t143457)])
theorem t104064_ok : checkTreeNode 11 72 10 [6,8,1,0,0,4,7,0,2,3] [] [] t104064 = true := by
  dsimp only [t104064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143454_ok,t143455_ok,t143456_ok,t143457_ok]
  decide +kernel
def t104063 : CertTree := (.conflictDup 5 7 7 10)
theorem t104063_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,9,8,2,3] [] [] t104063 = true := by
  decide +kernel
def t104062 : CertTree := (.conflictDup 2 4 7 9)
theorem t104062_ok : checkTreeNode 11 72 10 [6,0,1,9,7,4,0,8,2,3] [] [] t104062 = true := by
  decide +kernel
def t104061 : CertTree := (.conflictDup 1 3 7 9)
theorem t104061_ok : checkTreeNode 11 72 10 [6,9,1,0,7,4,0,8,2,3] [] [] t104061 = true := by
  decide +kernel
def t104060 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104060_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,0,8,2,3] [9] [] t104060 = true := by
  decide +kernel
def t104059 : CertTree := (.conflictDup 4 6 7 9)
theorem t104059_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,8,9,2,3] [] [] t104059 = true := by
  decide +kernel
def t104058 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104058_ok : checkTreeNode 11 72 10 [6,0,1,9,7,4,8,0,2,3] [] [] t104058 = true := by
  decide +kernel
def t104057 : CertTree := (.advance 1 3 t143453)
theorem t104057_ok : checkTreeNode 11 72 10 [6,9,1,0,7,4,8,0,2,3] [] [] t104057 = true := by
  dsimp only [t104057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143453_ok]
  decide +kernel
def t104056 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104056_ok : checkTreeNode 11 72 10 [6,0,1,0,7,4,8,0,2,3] [9] [] t104056 = true := by
  decide +kernel
def t104055 : CertTree := (.branch false t143449 [(3,t143450),(6,t143451),(7,t143452)])
theorem t104055_ok : checkTreeNode 11 72 10 [6,8,1,0,7,4,0,0,2,3] [] [] t104055 = true := by
  dsimp only [t104055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143449_ok,t143450_ok,t143451_ok,t143452_ok]
  decide +kernel
def t104054 : CertTree := (.dual 10002 [(833,p 0x1528e61a314818a3122082),(834,p 0x131ce61a314818a3122082)] [])
theorem t104054_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,0,9,2,3] [] [] t104054 = true := by
  decide +kernel
def t104053 : CertTree := (.branch false t143445 [(1,t143446),(4,t143447),(7,t143448)])
theorem t104053_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,9,0,2,3] [] [] t104053 = true := by
  dsimp only [t104053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143445_ok,t143446_ok,t143447_ok,t143448_ok]
  decide +kernel
def t104052 : CertTree := (.dual 9999 [(833,p 0xaaa49cc1ce5162082),(417,p 0x55320e6122082),(208,p 0x5511ce6122082),(209,p 0x739c1884),(416,p 0x39ce)] [])
theorem t104052_ok : checkTreeNode 11 72 10 [6,0,1,7,9,4,0,0,2,3] [] [] t104052 = true := by
  decide +kernel
def t104051 : CertTree := (.advance 1 3 t143444)
theorem t104051_ok : checkTreeNode 11 72 10 [6,9,1,7,0,4,0,0,2,3] [] [] t104051 = true := by
  dsimp only [t104051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143444_ok]
  decide +kernel
def t104050 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t104050_ok : checkTreeNode 11 72 10 [6,0,1,7,0,4,0,0,2,3] [9] [] t104050 = true := by
  decide +kernel
def t65028 : CertTree := (.conflictDup 5 7 7 9)
theorem t65028_ok : checkTreeNode 11 72 9 [7,0,1,0,0,4,6,8,2,3] [] [] t65028 = true := by
  decide +kernel
def t65027 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t65027_ok : checkTreeNode 11 72 9 [7,0,1,0,8,4,6,0,2,3] [] [] t65027 = true := by
  decide +kernel
def t65026 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65026_ok : checkTreeNode 11 72 9 [7,0,1,8,0,4,6,0,2,3] [] [] t65026 = true := by
  decide +kernel
def t65025 : CertTree := (.advance 1 3 t104070)
theorem t65025_ok : checkTreeNode 11 72 9 [7,8,1,0,0,4,6,0,2,3] [] [] t65025 = true := by
  dsimp only [t65025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104070_ok]
  decide +kernel
def t65024 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65024_ok : checkTreeNode 11 72 9 [7,0,1,0,0,4,6,0,2,3] [8] [] t65024 = true := by
  decide +kernel
def t65023 : CertTree := (.conflictDup 4 6 7 9)
theorem t65023_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,0,8,2,3] [] [] t65023 = true := by
  decide +kernel
def t65022 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t65022_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,8,0,2,3] [] [] t65022 = true := by
  decide +kernel
def t65021 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65021_ok : checkTreeNode 11 72 9 [7,0,1,8,6,4,0,0,2,3] [] [] t65021 = true := by
  decide +kernel
def t65020 : CertTree := (.advance 1 3 t104069)
theorem t65020_ok : checkTreeNode 11 72 9 [7,8,1,0,6,4,0,0,2,3] [] [] t65020 = true := by
  dsimp only [t65020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104069_ok]
  decide +kernel
def t65019 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65019_ok : checkTreeNode 11 72 9 [7,0,1,0,6,4,0,0,2,3] [8] [] t65019 = true := by
  decide +kernel
def t65018 : CertTree := (.conflictDup 5 7 7 10)
theorem t65018_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,8,7,2,3] [] [] t65018 = true := by
  decide +kernel
def t65017 : CertTree := (.conflictDup 4 6 7 10)
theorem t65017_ok : checkTreeNode 11 72 9 [6,0,1,0,8,4,0,7,2,3] [] [] t65017 = true := by
  decide +kernel
def t65016 : CertTree := (.conflictDup 2 4 7 9)
theorem t65016_ok : checkTreeNode 11 72 9 [6,0,1,8,0,4,0,7,2,3] [] [] t65016 = true := by
  decide +kernel
def t65015 : CertTree := (.conflictDup 1 3 7 9)
theorem t65015_ok : checkTreeNode 11 72 9 [6,8,1,0,0,4,0,7,2,3] [] [] t65015 = true := by
  decide +kernel
def t65014 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65014_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,0,7,2,3] [8] [] t65014 = true := by
  decide +kernel
def t65013 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65013_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,7,8,2,3] [] [] t65013 = true := by
  decide +kernel
def t65012 : CertTree := (.branch false t104065 [(1,t104066),(3,t104067),(7,t104068)])
theorem t65012_ok : checkTreeNode 11 72 9 [6,0,1,0,8,4,7,0,2,3] [] [] t65012 = true := by
  dsimp only [t65012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104065_ok,t104066_ok,t104067_ok,t104068_ok]
  decide +kernel
def t65011 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65011_ok : checkTreeNode 11 72 9 [6,0,1,8,0,4,7,0,2,3] [] [] t65011 = true := by
  decide +kernel
def t65010 : CertTree := (.advance 1 3 t104064)
theorem t65010_ok : checkTreeNode 11 72 9 [6,8,1,0,0,4,7,0,2,3] [] [] t65010 = true := by
  dsimp only [t65010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104064_ok]
  decide +kernel
def t65009 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65009_ok : checkTreeNode 11 72 9 [6,0,1,0,0,4,7,0,2,3] [8] [] t65009 = true := by
  decide +kernel
def t65008 : CertTree := (.branch false t104060 [(1,t104061),(3,t104062),(6,t104063)])
theorem t65008_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,0,8,2,3] [] [] t65008 = true := by
  dsimp only [t65008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104060_ok,t104061_ok,t104062_ok,t104063_ok]
  decide +kernel
def t65007 : CertTree := (.branch false t104056 [(1,t104057),(3,t104058),(7,t104059)])
theorem t65007_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,8,0,2,3] [] [] t65007 = true := by
  dsimp only [t65007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104056_ok,t104057_ok,t104058_ok,t104059_ok]
  decide +kernel
def t65006 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65006_ok : checkTreeNode 11 72 9 [6,0,1,8,7,4,0,0,2,3] [] [] t65006 = true := by
  decide +kernel
def t65005 : CertTree := (.advance 1 3 t104055)
theorem t65005_ok : checkTreeNode 11 72 9 [6,8,1,0,7,4,0,0,2,3] [] [] t65005 = true := by
  dsimp only [t65005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104055_ok]
  decide +kernel
def t65004 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65004_ok : checkTreeNode 11 72 9 [6,0,1,0,7,4,0,0,2,3] [8] [] t65004 = true := by
  decide +kernel
def t65003 : CertTree := (.branch false t104050 [(1,t104051),(4,t104052),(6,t104053),(7,t104054)])
theorem t65003_ok : checkTreeNode 11 72 9 [6,0,1,7,0,4,0,0,2,3] [] [] t65003 = true := by
  dsimp only [t65003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104050_ok,t104051_ok,t104052_ok,t104053_ok,t104054_ok]
  decide +kernel
def t34024 : CertTree := (.dual 30 [(1,p 0x89e31062cb),(2,p 0x79a2906249),(2,p 0x1a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34024_ok : checkTreeNode 11 72 8 [0,0,1,0,0,4,6,7,2,3] [] [] t34024 = true := by
  decide +kernel
def t34023 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34023_ok : checkTreeNode 11 72 8 [0,0,1,0,7,4,6,0,2,3] [] [] t34023 = true := by
  decide +kernel
def t34022 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729029462c9),(666,p 0x54a41c420c3c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34022_ok : checkTreeNode 11 72 8 [0,0,1,7,0,4,6,0,2,3] [] [] t34022 = true := by
  decide +kernel
def t34021 : CertTree := (.dual 10004 [(385,p 0x54a41c520c54f1c830c4109),(769,p 0x54a41c420c3cd1483084109),(5384,p 0x3)] [])
theorem t34021_ok : checkTreeNode 11 72 8 [0,7,1,0,0,4,6,0,2,3] [] [] t34021 = true := by
  decide +kernel
def t34020 : CertTree := (.branch false t65024 [(1,t65025),(3,t65026),(4,t65027),(7,t65028)])
theorem t34020_ok : checkTreeNode 11 72 8 [7,0,1,0,0,4,6,0,2,3] [] [] t34020 = true := by
  dsimp only [t34020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65024_ok,t65025_ok,t65026_ok,t65027_ok,t65028_ok]
  decide +kernel
def t34019 : CertTree := (.dual 30 [(1,p 0xa94838a41889e31062cb),(2,p 0xa94838841879a2906249),(2,p 0x29081a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34019_ok : checkTreeNode 11 72 8 [0,0,1,0,0,4,6,0,2,3] [7] [] t34019 = true := by
  decide +kernel
def t34018 : CertTree := (.dual 11 [(1,p 0x2a51cc24e51a31062c9),(1,p 0x1221061c3),(1,p 0x1c3)] [])
theorem t34018_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,0,7,2,3] [] [] t34018 = true := by
  decide +kernel
def t34017 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34017_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,7,0,2,3] [] [] t34017 = true := by
  decide +kernel
def t34016 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c82cb),(2,p 0x1554839839ca249),(2,p 0xa9e39cc1c7),(1,p 0x39ce145),(9,p 0x3)] [])
theorem t34016_ok : checkTreeNode 11 72 8 [0,0,1,7,6,4,0,0,2,3] [] [] t34016 = true := by
  decide +kernel
def t34015 : CertTree := (.dual 10000 [(909,p 0x55528e612728d18830c410b),(5455,p 0x3)] [])
theorem t34015_ok : checkTreeNode 11 72 8 [0,7,1,0,6,4,0,0,2,3] [] [] t34015 = true := by
  decide +kernel
def t34014 : CertTree := (.branch false t65019 [(1,t65020),(3,t65021),(6,t65022),(7,t65023)])
theorem t34014_ok : checkTreeNode 11 72 8 [7,0,1,0,6,4,0,0,2,3] [] [] t34014 = true := by
  dsimp only [t34014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65019_ok,t65020_ok,t65021_ok,t65022_ok,t65023_ok]
  decide +kernel
def t34013 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t34013_ok : checkTreeNode 11 72 8 [0,0,1,0,6,4,0,0,2,3] [7] [] t34013 = true := by
  decide +kernel
def t34012 : CertTree := (.branch false t65014 [(1,t65015),(3,t65016),(4,t65017),(6,t65018)])
theorem t34012_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,0,7,2,3] [] [] t34012 = true := by
  dsimp only [t34012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65014_ok,t65015_ok,t65016_ok,t65017_ok,t65018_ok]
  decide +kernel
def t34011 : CertTree := (.branch false t65009 [(1,t65010),(3,t65011),(4,t65012),(7,t65013)])
theorem t34011_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,7,0,2,3] [] [] t34011 = true := by
  dsimp only [t34011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65009_ok,t65010_ok,t65011_ok,t65012_ok,t65013_ok]
  decide +kernel
def t34010 : CertTree := (.branch false t65004 [(1,t65005),(3,t65006),(6,t65007),(7,t65008)])
theorem t34010_ok : checkTreeNode 11 72 8 [6,0,1,0,7,4,0,0,2,3] [] [] t34010 = true := by
  dsimp only [t34010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65004_ok,t65005_ok,t65006_ok,t65007_ok,t65008_ok]
  decide +kernel
def t34009 : CertTree := (.advance 2 4 t65003)
theorem t34009_ok : checkTreeNode 11 72 8 [6,0,1,7,0,4,0,0,2,3] [] [] t34009 = true := by
  dsimp only [t34009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65003_ok]
  decide +kernel
def t34008 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t34008_ok : checkTreeNode 11 72 8 [6,7,1,0,0,4,0,0,2,3] [] [] t34008 = true := by
  decide +kernel
def t34007 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34007_ok : checkTreeNode 11 72 8 [6,0,1,0,0,4,0,0,2,3] [7] [] t34007 = true := by
  decide +kernel
def t15072 : CertTree := (.dual 9999 [(769,p 0x54a39879a3106247),(769,p 0x3c739869221061c7),(1539,p 0x739c69221061c3)] [])
theorem t15072_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,0,6,2,3] [] [] t15072 = true := by
  decide +kernel
def t15071 : CertTree := (.branch false t34019 [(0,t34020),(1,t34021),(3,t34022),(4,t34023),(7,t34024)])
theorem t15071_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,6,0,2,3] [] [] t15071 = true := by
  dsimp only [t15071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34019_ok,t34020_ok,t34021_ok,t34022_ok,t34023_ok,t34024_ok]
  decide +kernel
def t15070 : CertTree := (.branch false t34013 [(0,t34014),(1,t34015),(3,t34016),(6,t34017),(7,t34018)])
theorem t15070_ok : checkTreeNode 11 72 7 [0,0,1,0,6,4,0,0,2,3] [] [] t15070 = true := by
  dsimp only [t15070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34013_ok,t34014_ok,t34015_ok,t34016_ok,t34017_ok,t34018_ok]
  decide +kernel
def t15069 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t15069_ok : checkTreeNode 11 72 7 [0,0,1,6,0,4,0,0,2,3] [] [] t15069 = true := by
  decide +kernel
def t15068 : CertTree := (.dual 20 [(1,p 0xaaa51cc3cd18830c4109),(1,p 0x54f1ce61a4884187),(4,p 0x4cf1ce61a4884187),(1,p 0x1ce70a5283)] [])
theorem t15068_ok : checkTreeNode 11 72 7 [0,6,1,0,0,4,0,0,2,3] [] [] t15068 = true := by
  decide +kernel
def t15067 : CertTree := (.branch false t34007 [(1,t34008),(3,t34009),(4,t34010),(6,t34011),(7,t34012)])
theorem t15067_ok : checkTreeNode 11 72 7 [6,0,1,0,0,4,0,0,2,3] [] [] t15067 = true := by
  dsimp only [t15067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34007_ok,t34008_ok,t34009_ok,t34010_ok,t34011_ok,t34012_ok]
  decide +kernel
def t15066 : CertTree := (.dual 30 [(1,p 0x1554a39889e31062cb),(2,p 0x1554839879a2906249),(2,p 0x54f1ce61a29081c7),(1,p 0x1ce7162108145),(9,p 0x3)] [])
theorem t15066_ok : checkTreeNode 11 72 7 [0,0,1,0,0,4,0,0,2,3] [6] [] t15066 = true := by
  decide +kernel
def t5134 : CertTree := (.branch false t15066 [(0,t15067),(1,t15068),(3,t15069),(4,t15070),(6,t15071),(7,t15072)])
theorem t5134_ok : checkTreeNode 11 72 6 [0,0,1,0,0,4,0,0,2,3] [] [] t5134 = true := by
  dsimp only [t5134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15066_ok,t15067_ok,t15068_ok,t15069_ok,t15070_ok,t15071_ok,t15072_ok]
  decide +kernel
def t1357 : CertTree := (.advance 8 10 t5134)
theorem t1357_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,0,0,2,3] [] [] t1357 = true := by
  dsimp only [t1357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5134_ok]
  decide +kernel
end Pure11L72
