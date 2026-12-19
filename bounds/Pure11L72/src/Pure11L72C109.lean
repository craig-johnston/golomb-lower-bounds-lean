import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t119220 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t119220_ok : checkTreeNode 11 72 11 [1,7,0,4,0,2,10,3,6,5] [] [] t119220 = true := by
  decide +kernel
def t119219 : CertTree := (.conflictDup 3 5 7 10)
theorem t119219_ok : checkTreeNode 11 72 11 [1,7,0,4,10,2,0,3,6,5] [] [] t119219 = true := by
  decide +kernel
def t119218 : CertTree := (.conflictDup 2 4 7 10)
theorem t119218_ok : checkTreeNode 11 72 11 [1,7,10,4,0,2,0,3,6,5] [] [] t119218 = true := by
  decide +kernel
def t119217 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t119217_ok : checkTreeNode 11 72 11 [1,7,0,4,0,2,0,3,6,5] [10] [] t119217 = true := by
  decide +kernel
def t119216 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119216_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,10,3,5,9] [] [] t119216 = true := by
  decide +kernel
def t119215 : CertTree := (.conflictDup 3 5 8 10)
theorem t119215_ok : checkTreeNode 11 72 11 [1,6,0,4,10,2,0,3,5,9] [] [] t119215 = true := by
  decide +kernel
def t119214 : CertTree := (.conflictDup 2 4 8 10)
theorem t119214_ok : checkTreeNode 11 72 11 [1,6,10,4,0,2,0,3,5,9] [] [] t119214 = true := by
  decide +kernel
def t119213 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119213_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,0,3,5,9] [10] [] t119213 = true := by
  decide +kernel
def t119212 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t119212_ok : checkTreeNode 11 72 11 [1,0,4,0,7,2,10,3,5,6] [] [] t119212 = true := by
  decide +kernel
def t119211 : CertTree := (.conflictDup 2 4 7 10)
theorem t119211_ok : checkTreeNode 11 72 11 [1,0,4,10,7,2,0,3,5,6] [] [] t119211 = true := by
  decide +kernel
def t119210 : CertTree := (.conflictDup 0 2 8 10)
theorem t119210_ok : checkTreeNode 11 72 11 [1,10,4,0,7,2,0,3,5,6] [] [] t119210 = true := by
  decide +kernel
def t119209 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t119209_ok : checkTreeNode 11 72 11 [1,0,4,0,7,2,0,3,5,6] [10] [] t119209 = true := by
  decide +kernel
def t119208 : CertTree := (.conflictDup 0 3 7 9)
theorem t119208_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,0,3,10,6] [] [] t119208 = true := by
  decide +kernel
def t119207 : CertTree := (.conflictDup 0 3 6 8)
theorem t119207_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,10,3,0,6] [] [] t119207 = true := by
  decide +kernel
def t119206 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t119206_ok : checkTreeNode 11 72 11 [1,8,4,10,5,2,0,3,0,6] [] [] t119206 = true := by
  decide +kernel
def t119205 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t119205_ok : checkTreeNode 11 72 11 [1,8,4,0,5,2,0,3,0,6] [10] [] t119205 = true := by
  decide +kernel
def t80779 : CertTree := (.branch false t119217 [(2,t119218),(4,t119219),(6,t119220)])
theorem t80779_ok : checkTreeNode 11 72 10 [1,7,0,4,0,2,0,3,6,5] [] [] t80779 = true := by
  dsimp only [t80779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119217_ok,t119218_ok,t119219_ok,t119220_ok]
  decide +kernel
def t80778 : CertTree := (.conflictDup 5 7 7 9)
theorem t80778_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,3,8,5] [] [] t80778 = true := by
  decide +kernel
def t80777 : CertTree := (.conflictDup 3 5 8 10)
theorem t80777_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,3,8,5] [] [] t80777 = true := by
  decide +kernel
def t80776 : CertTree := (.conflictDup 2 4 8 10)
theorem t80776_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,3,8,5] [] [] t80776 = true := by
  decide +kernel
def t80775 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80775_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,3,8,5] [9] [] t80775 = true := by
  decide +kernel
def t80774 : CertTree := (.conflictDup 3 6 8 10)
theorem t80774_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,0,3,9,5] [] [] t80774 = true := by
  decide +kernel
def t80773 : CertTree := (.conflictDup 3 5 6 8)
theorem t80773_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,9,3,0,5] [] [] t80773 = true := by
  decide +kernel
def t80772 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80772_ok : checkTreeNode 11 72 10 [1,6,9,4,8,2,0,3,0,5] [] [] t80772 = true := by
  decide +kernel
def t80771 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80771_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,0,3,0,5] [9] [] t80771 = true := by
  decide +kernel
def t80770 : CertTree := (.branch false t119213 [(2,t119214),(4,t119215),(6,t119216)])
theorem t80770_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,3,5,9] [] [] t80770 = true := by
  dsimp only [t80770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119213_ok,t119214_ok,t119215_ok,t119216_ok]
  decide +kernel
def t80769 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t80769_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,3,5,0] [] [] t80769 = true := by
  decide +kernel
def t80768 : CertTree := (.dual 9996 [(333,p 0xa94a48a520a94730a39449c834618830c2),(500,p 0xa94a48a520992730939439c834618830c2)] [])
theorem t80768_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,3,5,0] [] [] t80768 = true := by
  decide +kernel
def t80767 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t80767_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,3,5,0] [] [] t80767 = true := by
  decide +kernel
def t80766 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t80766_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,3,5,0] [9] [] t80766 = true := by
  decide +kernel
def t80765 : CertTree := (.conflictDup 5 7 7 9)
theorem t80765_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,3,8,7] [] [] t80765 = true := by
  decide +kernel
def t80764 : CertTree := (.conflictDup 3 6 8 10)
theorem t80764_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,3,8,7] [] [] t80764 = true := by
  decide +kernel
def t80763 : CertTree := (.conflictDup 0 3 8 10)
theorem t80763_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,3,8,7] [] [] t80763 = true := by
  decide +kernel
def t80762 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80762_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,3,8,7] [9] [] t80762 = true := by
  decide +kernel
def t80761 : CertTree := (.dual 10002 [(313,p 0x2241483c418820c2),(937,p 0x22394824418820c2)] [])
theorem t80761_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,3,7,8] [] [] t80761 = true := by
  decide +kernel
def t80760 : CertTree := (.conflictDup 3 6 8 10)
theorem t80760_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,3,7,8] [] [] t80760 = true := by
  decide +kernel
def t80759 : CertTree := (.conflictDup 0 3 8 10)
theorem t80759_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,3,7,8] [] [] t80759 = true := by
  decide +kernel
def t80758 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80758_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,3,7,8] [9] [] t80758 = true := by
  decide +kernel
def t80757 : CertTree := (.conflictDup 6 8 8 10)
theorem t80757_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,9,3,7,5] [] [] t80757 = true := by
  decide +kernel
def t80756 : CertTree := (.conflictDup 3 5 7 10)
theorem t80756_ok : checkTreeNode 11 72 10 [1,0,4,9,6,2,0,3,7,5] [] [] t80756 = true := by
  decide +kernel
def t80755 : CertTree := (.conflictDup 0 2 7 9)
theorem t80755_ok : checkTreeNode 11 72 10 [1,9,4,0,6,2,0,3,7,5] [] [] t80755 = true := by
  decide +kernel
def t80754 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80754_ok : checkTreeNode 11 72 10 [1,0,4,0,6,2,0,3,7,5] [9] [] t80754 = true := by
  decide +kernel
def t80753 : CertTree := (.branch false t119209 [(1,t119210),(3,t119211),(6,t119212)])
theorem t80753_ok : checkTreeNode 11 72 10 [1,0,4,0,7,2,0,3,5,6] [] [] t80753 = true := by
  dsimp only [t80753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119209_ok,t119210_ok,t119211_ok,t119212_ok]
  decide +kernel
def t80752 : CertTree := (.conflictDup 5 8 8 10)
theorem t80752_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,9,3,8,6] [] [] t80752 = true := by
  decide +kernel
def t80751 : CertTree := (.conflictDup 3 5 8 10)
theorem t80751_ok : checkTreeNode 11 72 10 [1,0,4,9,5,2,0,3,8,6] [] [] t80751 = true := by
  decide +kernel
def t80750 : CertTree := (.conflictDup 0 3 8 10)
theorem t80750_ok : checkTreeNode 11 72 10 [1,9,4,0,5,2,0,3,8,6] [] [] t80750 = true := by
  decide +kernel
def t80749 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80749_ok : checkTreeNode 11 72 10 [1,0,4,0,5,2,0,3,8,6] [9] [] t80749 = true := by
  decide +kernel
def t80748 : CertTree := (.branch false t119205 [(3,t119206),(6,t119207),(8,t119208)])
theorem t80748_ok : checkTreeNode 11 72 10 [1,8,4,0,5,2,0,3,0,6] [] [] t80748 = true := by
  dsimp only [t80748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119205_ok,t119206_ok,t119207_ok,t119208_ok]
  decide +kernel
def t47091 : CertTree := (.advance 7 9 t80779)
theorem t47091_ok : checkTreeNode 11 72 9 [1,7,0,4,0,2,0,3,6,5] [] [] t47091 = true := by
  dsimp only [t47091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80779_ok]
  decide +kernel
def t47090 : CertTree := (.branch false t80775 [(2,t80776),(4,t80777),(6,t80778)])
theorem t47090_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,3,8,5] [] [] t47090 = true := by
  dsimp only [t47090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80775_ok,t80776_ok,t80777_ok,t80778_ok]
  decide +kernel
def t47089 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(2,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t47089_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,8,3,0,5] [] [] t47089 = true := by
  decide +kernel
def t47088 : CertTree := (.branch false t80771 [(2,t80772),(6,t80773),(8,t80774)])
theorem t47088_ok : checkTreeNode 11 72 9 [1,6,0,4,8,2,0,3,0,5] [] [] t47088 = true := by
  dsimp only [t47088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80771_ok,t80772_ok,t80773_ok,t80774_ok]
  decide +kernel
def t47087 : CertTree := (.dual 10000 [(556,p 0x1529282649cc3462902946),(1111,p 0x1529282241cc3462902946),(555,p 0xa94941120e61a2948)] [])
theorem t47087_ok : checkTreeNode 11 72 9 [1,6,8,4,0,2,0,3,0,5] [] [] t47087 = true := by
  decide +kernel
def t47086 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t47086_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,3,0,5] [8] [] t47086 = true := by
  decide +kernel
def t47085 : CertTree := (.branch false t80766 [(2,t80767),(4,t80768),(6,t80769),(9,t80770)])
theorem t47085_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,3,5,0] [] [] t47085 = true := by
  dsimp only [t47085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80766_ok,t80767_ok,t80768_ok,t80769_ok,t80770_ok]
  decide +kernel
def t47084 : CertTree := (.branch false t80762 [(2,t80763),(4,t80764),(6,t80765)])
theorem t47084_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,3,8,7] [] [] t47084 = true := by
  dsimp only [t47084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80762_ok,t80763_ok,t80764_ok,t80765_ok]
  decide +kernel
def t47083 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29262239482c418820c2)] [])
theorem t47083_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,3,0,7] [] [] t47083 = true := by
  decide +kernel
def t47082 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t47082_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,3,0,7] [] [] t47082 = true := by
  decide +kernel
def t47081 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t47081_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,3,0,7] [] [] t47081 = true := by
  decide +kernel
def t47080 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t47080_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,3,0,7] [8] [] t47080 = true := by
  decide +kernel
def t47079 : CertTree := (.branch false t80758 [(2,t80759),(4,t80760),(6,t80761)])
theorem t47079_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,3,7,8] [] [] t47079 = true := by
  dsimp only [t47079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80758_ok,t80759_ok,t80760_ok,t80761_ok]
  decide +kernel
def t47078 : CertTree := (.conflictDup 5 7 7 9)
theorem t47078_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,3,7,0] [] [] t47078 = true := by
  decide +kernel
def t47077 : CertTree := (.conflictDup 4 6 7 9)
theorem t47077_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,3,7,0] [] [] t47077 = true := by
  decide +kernel
def t47076 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t47076_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,3,7,0] [] [] t47076 = true := by
  decide +kernel
def t47075 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t47075_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,3,7,0] [8] [] t47075 = true := by
  decide +kernel
def t47074 : CertTree := (.branch false t80754 [(1,t80755),(3,t80756),(6,t80757)])
theorem t47074_ok : checkTreeNode 11 72 9 [1,0,4,0,6,2,0,3,7,5] [] [] t47074 = true := by
  dsimp only [t47074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80754_ok,t80755_ok,t80756_ok,t80757_ok]
  decide +kernel
def t47073 : CertTree := (.conflictDup 0 3 7 9)
theorem t47073_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,0,3,8,5] [] [] t47073 = true := by
  decide +kernel
def t47072 : CertTree := (.conflictDup 0 3 6 8)
theorem t47072_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,8,3,0,5] [] [] t47072 = true := by
  decide +kernel
def t47071 : CertTree := (.conflictDup 1 3 4 6)
theorem t47071_ok : checkTreeNode 11 72 9 [1,6,4,0,8,2,0,3,0,5] [] [] t47071 = true := by
  decide +kernel
def t47070 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t47070_ok : checkTreeNode 11 72 9 [1,6,4,8,0,2,0,3,0,5] [] [] t47070 = true := by
  decide +kernel
def t47069 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47069_ok : checkTreeNode 11 72 9 [1,6,4,0,0,2,0,3,0,5] [8] [] t47069 = true := by
  decide +kernel
def t47068 : CertTree := (.advance 4 6 t80753)
theorem t47068_ok : checkTreeNode 11 72 9 [1,0,4,0,7,2,0,3,5,6] [] [] t47068 = true := by
  dsimp only [t47068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80753_ok]
  decide +kernel
def t47067 : CertTree := (.branch false t80749 [(1,t80750),(3,t80751),(6,t80752)])
theorem t47067_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,3,8,6] [] [] t47067 = true := by
  dsimp only [t47067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80749_ok,t80750_ok,t80751_ok,t80752_ok]
  decide +kernel
def t47066 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t47066_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,8,3,0,6] [] [] t47066 = true := by
  decide +kernel
def t47065 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t47065_ok : checkTreeNode 11 72 9 [1,0,4,8,5,2,0,3,0,6] [] [] t47065 = true := by
  decide +kernel
def t47064 : CertTree := (.advance 0 2 t80748)
theorem t47064_ok : checkTreeNode 11 72 9 [1,8,4,0,5,2,0,3,0,6] [] [] t47064 = true := by
  dsimp only [t47064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80748_ok]
  decide +kernel
def t47063 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t47063_ok : checkTreeNode 11 72 9 [1,0,4,0,5,2,0,3,0,6] [8] [] t47063 = true := by
  decide +kernel
def t47062 : CertTree := (.dual 10000 [(769,p 0x1120e61a58841842082102),(2308,p 0x4473986922106),(1538,p 0x1a2108)] [])
theorem t47062_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,0,3,8,7] [] [] t47062 = true := by
  decide +kernel
def t47061 : CertTree := (.conflictDup 0 3 5 7)
theorem t47061_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,8,3,0,7] [] [] t47061 = true := by
  decide +kernel
def t47060 : CertTree := (.conflictDup 0 3 4 6)
theorem t47060_ok : checkTreeNode 11 72 9 [1,5,4,0,8,2,0,3,0,7] [] [] t47060 = true := by
  decide +kernel
def t47059 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t47059_ok : checkTreeNode 11 72 9 [1,5,4,8,0,2,0,3,0,7] [] [] t47059 = true := by
  decide +kernel
def t47058 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47058_ok : checkTreeNode 11 72 9 [1,5,4,0,0,2,0,3,0,7] [8] [] t47058 = true := by
  decide +kernel
def t23563 : CertTree := (.conflictDup 5 7 7 9)
theorem t23563_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,3,6,5] [] [] t23563 = true := by
  decide +kernel
def t23562 : CertTree := (.conflictDup 3 5 8 10)
theorem t23562_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,3,6,5] [] [] t23562 = true := by
  decide +kernel
def t23561 : CertTree := (.conflictDup 2 4 8 10)
theorem t23561_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,3,6,5] [] [] t23561 = true := by
  decide +kernel
def t23560 : CertTree := (.advance 0 2 t47091)
theorem t23560_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,3,6,5] [] [] t23560 = true := by
  dsimp only [t23560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47091_ok]
  decide +kernel
def t23559 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23559_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,3,6,5] [7] [] t23559 = true := by
  decide +kernel
def t23558 : CertTree := (.branch false t47086 [(2,t47087),(4,t47088),(6,t47089),(8,t47090)])
theorem t23558_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,3,0,5] [] [] t23558 = true := by
  dsimp only [t23558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47086_ok,t47087_ok,t47088_ok,t47089_ok,t47090_ok]
  decide +kernel
def t23557 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t23557_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,3,5,6] [] [] t23557 = true := by
  decide +kernel
def t23556 : CertTree := (.conflictDup 3 5 8 10)
theorem t23556_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,3,5,6] [] [] t23556 = true := by
  decide +kernel
def t23555 : CertTree := (.conflictDup 2 4 8 10)
theorem t23555_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,3,5,6] [] [] t23555 = true := by
  decide +kernel
def t23554 : CertTree := (.conflictDup 0 2 7 9)
theorem t23554_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,3,5,6] [] [] t23554 = true := by
  decide +kernel
def t23553 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23553_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,3,5,6] [7] [] t23553 = true := by
  decide +kernel
def t23552 : CertTree := (.advance 7 9 t47085)
theorem t23552_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,3,5,0] [] [] t23552 = true := by
  dsimp only [t23552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47085_ok]
  decide +kernel
def t23551 : CertTree := (.branch false t47080 [(2,t47081),(4,t47082),(6,t47083),(8,t47084)])
theorem t23551_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,3,0,7] [] [] t23551 = true := by
  dsimp only [t23551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47080_ok,t47081_ok,t47082_ok,t47083_ok,t47084_ok]
  decide +kernel
def t23550 : CertTree := (.branch false t47075 [(2,t47076),(4,t47077),(6,t47078),(9,t47079)])
theorem t23550_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,3,7,0] [] [] t23550 = true := by
  dsimp only [t23550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47075_ok,t47076_ok,t47077_ok,t47078_ok,t47079_ok]
  decide +kernel
def t23549 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t23549_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,7,3,0,0] [] [] t23549 = true := by
  decide +kernel
def t23548 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23548_ok : checkTreeNode 11 72 8 [1,5,0,4,7,2,0,3,0,0] [] [] t23548 = true := by
  decide +kernel
def t23547 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23547_ok : checkTreeNode 11 72 8 [1,5,7,4,0,2,0,3,0,0] [] [] t23547 = true := by
  decide +kernel
def t23546 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23546_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,3,0,0] [7] [] t23546 = true := by
  decide +kernel
def t23545 : CertTree := (.conflictDup 5 7 7 9)
theorem t23545_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,3,6,5] [] [] t23545 = true := by
  decide +kernel
def t23544 : CertTree := (.conflictDup 4 6 7 9)
theorem t23544_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,3,6,5] [] [] t23544 = true := by
  decide +kernel
def t23543 : CertTree := (.conflictDup 2 4 8 10)
theorem t23543_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,3,6,5] [] [] t23543 = true := by
  decide +kernel
def t23542 : CertTree := (.conflictDup 1 3 8 10)
theorem t23542_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,3,6,5] [] [] t23542 = true := by
  decide +kernel
def t23541 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23541_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,3,6,5] [7] [] t23541 = true := by
  decide +kernel
def t23540 : CertTree := (.advance 4 6 t47074)
theorem t23540_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,0,3,7,5] [] [] t23540 = true := by
  dsimp only [t23540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47074_ok]
  decide +kernel
def t23539 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t23539_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,7,3,0,5] [] [] t23539 = true := by
  decide +kernel
def t23538 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23538_ok : checkTreeNode 11 72 8 [1,0,4,7,6,2,0,3,0,5] [] [] t23538 = true := by
  decide +kernel
def t23537 : CertTree := (.conflictDup 0 2 4 6)
theorem t23537_ok : checkTreeNode 11 72 8 [1,7,4,0,6,2,0,3,0,5] [] [] t23537 = true := by
  decide +kernel
def t23536 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23536_ok : checkTreeNode 11 72 8 [1,0,4,0,6,2,0,3,0,5] [7] [] t23536 = true := by
  decide +kernel
def t23535 : CertTree := (.branch false t47069 [(3,t47070),(4,t47071),(6,t47072),(8,t47073)])
theorem t23535_ok : checkTreeNode 11 72 8 [1,6,4,0,0,2,0,3,0,5] [] [] t23535 = true := by
  dsimp only [t23535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47069_ok,t47070_ok,t47071_ok,t47072_ok,t47073_ok]
  decide +kernel
def t23534 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t23534_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,7,3,5,6] [] [] t23534 = true := by
  decide +kernel
def t23533 : CertTree := (.advance 7 9 t47068)
theorem t23533_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,0,3,5,6] [] [] t23533 = true := by
  dsimp only [t23533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47068_ok]
  decide +kernel
def t23532 : CertTree := (.conflictDup 2 4 8 10)
theorem t23532_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,0,3,5,6] [] [] t23532 = true := by
  decide +kernel
def t23531 : CertTree := (.conflictDup 1 3 8 10)
theorem t23531_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,0,3,5,6] [] [] t23531 = true := by
  decide +kernel
def t23530 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23530_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,0,3,5,6] [7] [] t23530 = true := by
  decide +kernel
def t23529 : CertTree := (.branch false t47063 [(1,t47064),(3,t47065),(6,t47066),(8,t47067)])
theorem t23529_ok : checkTreeNode 11 72 8 [1,0,4,0,5,2,0,3,0,6] [] [] t23529 = true := by
  dsimp only [t23529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47063_ok,t47064_ok,t47065_ok,t47066_ok,t47067_ok]
  decide +kernel
def t23528 : CertTree := (.branch false t47058 [(3,t47059),(4,t47060),(6,t47061),(8,t47062)])
theorem t23528_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,3,0,7] [] [] t23528 = true := by
  dsimp only [t23528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47058_ok,t47059_ok,t47060_ok,t47061_ok,t47062_ok]
  decide +kernel
def t23527 : CertTree := (.conflictDup 0 3 7 9)
theorem t23527_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,3,7,0] [] [] t23527 = true := by
  decide +kernel
def t23526 : CertTree := (.conflictDup 0 3 6 8)
theorem t23526_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,7,3,0,0] [] [] t23526 = true := by
  decide +kernel
def t23525 : CertTree := (.conflictDup 1 3 4 6)
theorem t23525_ok : checkTreeNode 11 72 8 [1,5,4,0,7,2,0,3,0,0] [] [] t23525 = true := by
  decide +kernel
def t23524 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23524_ok : checkTreeNode 11 72 8 [1,5,4,7,0,2,0,3,0,0] [] [] t23524 = true := by
  decide +kernel
def t23523 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t23523_ok : checkTreeNode 11 72 8 [1,5,4,0,0,2,0,3,0,0] [7] [] t23523 = true := by
  decide +kernel
def t9195 : CertTree := (.branch false t23559 [(1,t23560),(2,t23561),(4,t23562),(6,t23563)])
theorem t9195_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,3,6,5] [] [] t9195 = true := by
  dsimp only [t9195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23559_ok,t23560_ok,t23561_ok,t23562_ok,t23563_ok]
  decide +kernel
def t9194 : CertTree := (.dual 5000 [(156,p 0xa94940a49c524c4472906962882),(469,p 0xa94940a49c524c4472904922082)] [])
theorem t9194_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,3,0,5] [] [] t9194 = true := by
  decide +kernel
def t9193 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t9193_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,3,0,5] [] [] t9193 = true := by
  decide +kernel
def t9192 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t9192_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,3,0,5] [] [] t9192 = true := by
  decide +kernel
def t9191 : CertTree := (.advance 0 2 t23558)
theorem t9191_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,3,0,5] [] [] t9191 = true := by
  dsimp only [t9191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23558_ok]
  decide +kernel
def t9190 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9190_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,3,0,5] [6] [] t9190 = true := by
  decide +kernel
def t9189 : CertTree := (.branch false t23553 [(1,t23554),(2,t23555),(4,t23556),(6,t23557)])
theorem t9189_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,3,5,6] [] [] t9189 = true := by
  dsimp only [t9189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23553_ok,t23554_ok,t23555_ok,t23556_ok,t23557_ok]
  decide +kernel
def t9188 : CertTree := (.conflictDup 5 7 7 9)
theorem t9188_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,3,5,0] [] [] t9188 = true := by
  decide +kernel
def t9187 : CertTree := (.conflictDup 4 6 7 9)
theorem t9187_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,3,5,0] [] [] t9187 = true := by
  decide +kernel
def t9186 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t9186_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,3,5,0] [] [] t9186 = true := by
  decide +kernel
def t9185 : CertTree := (.advance 0 2 t23552)
theorem t9185_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,3,5,0] [] [] t9185 = true := by
  dsimp only [t9185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23552_ok]
  decide +kernel
def t9184 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9184_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,3,5,0] [6] [] t9184 = true := by
  decide +kernel
def t9183 : CertTree := (.branch false t23546 [(2,t23547),(4,t23548),(6,t23549),(8,t23550),(9,t23551)])
theorem t9183_ok : checkTreeNode 11 72 7 [1,5,0,4,0,2,0,3,0,0] [] [] t9183 = true := by
  dsimp only [t9183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23546_ok,t23547_ok,t23548_ok,t23549_ok,t23550_ok,t23551_ok]
  decide +kernel
def t9182 : CertTree := (.branch false t23541 [(1,t23542),(3,t23543),(4,t23544),(6,t23545)])
theorem t9182_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,3,6,5] [] [] t9182 = true := by
  dsimp only [t9182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23541_ok,t23542_ok,t23543_ok,t23544_ok,t23545_ok]
  decide +kernel
def t9181 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t9181_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,3,0,5] [] [] t9181 = true := by
  decide +kernel
def t9180 : CertTree := (.branch false t23536 [(1,t23537),(3,t23538),(6,t23539),(8,t23540)])
theorem t9180_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,3,0,5] [] [] t9180 = true := by
  dsimp only [t9180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23536_ok,t23537_ok,t23538_ok,t23539_ok,t23540_ok]
  decide +kernel
def t9179 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t9179_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,3,0,5] [] [] t9179 = true := by
  decide +kernel
def t9178 : CertTree := (.advance 0 2 t23535)
theorem t9178_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,3,0,5] [] [] t9178 = true := by
  dsimp only [t9178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23535_ok]
  decide +kernel
def t9177 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t9177_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,3,0,5] [6] [] t9177 = true := by
  decide +kernel
def t9176 : CertTree := (.branch false t23530 [(1,t23531),(3,t23532),(4,t23533),(6,t23534)])
theorem t9176_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,3,5,6] [] [] t9176 = true := by
  dsimp only [t9176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23530_ok,t23531_ok,t23532_ok,t23533_ok,t23534_ok]
  decide +kernel
def t9175 : CertTree := (.conflictDup 5 7 7 9)
theorem t9175_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,6,3,5,0] [] [] t9175 = true := by
  decide +kernel
def t9174 : CertTree := (.conflictDup 4 6 7 9)
theorem t9174_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,0,3,5,0] [] [] t9174 = true := by
  decide +kernel
def t9173 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t9173_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,0,3,5,0] [] [] t9173 = true := by
  decide +kernel
def t9172 : CertTree := (.dual 10002 [(385,p 0x15294914a41324e61e68c41842082102),(1153,p 0x54a52452904c83986922106),(385,p 0x54a52452904483986922106),(1731,p 0x54a5246922106),(384,p 0x1529491a2108)] [])
theorem t9172_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,0,3,5,0] [] [] t9172 = true := by
  decide +kernel
def t9171 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t9171_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,0,3,5,0] [6] [] t9171 = true := by
  decide +kernel
def t9170 : CertTree := (.advance 4 6 t23529)
theorem t9170_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,3,0,6] [] [] t9170 = true := by
  dsimp only [t9170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23529_ok]
  decide +kernel
def t9169 : CertTree := (.dual 8 [(1,p 0x15294914a41324e610728d1883122082),(1,p 0x294a0a1082),(4,p 0x5294)] [])
theorem t9169_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,3,6,0] [] [] t9169 = true := by
  decide +kernel
def t9168 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t9168_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,6,3,0,0] [] [] t9168 = true := by
  decide +kernel
def t9167 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t9167_ok : checkTreeNode 11 72 7 [1,0,4,6,5,2,0,3,0,0] [] [] t9167 = true := by
  decide +kernel
def t9166 : CertTree := (.conflictDup 0 2 4 6)
theorem t9166_ok : checkTreeNode 11 72 7 [1,6,4,0,5,2,0,3,0,0] [] [] t9166 = true := by
  decide +kernel
def t9165 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t9165_ok : checkTreeNode 11 72 7 [1,0,4,0,5,2,0,3,0,0] [6] [] t9165 = true := by
  decide +kernel
def t9164 : CertTree := (.branch false t23523 [(3,t23524),(4,t23525),(6,t23526),(8,t23527),(9,t23528)])
theorem t9164_ok : checkTreeNode 11 72 7 [1,5,4,0,0,2,0,3,0,0] [] [] t9164 = true := by
  dsimp only [t9164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23523_ok,t23524_ok,t23525_ok,t23526_ok,t23527_ok,t23528_ok]
  decide +kernel
def t2791 : CertTree := (.branch false t9190 [(1,t9191),(2,t9192),(4,t9193),(6,t9194),(8,t9195)])
theorem t2791_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,3,0,5] [] [] t2791 = true := by
  dsimp only [t2791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9190_ok,t9191_ok,t9192_ok,t9193_ok,t9194_ok,t9195_ok]
  decide +kernel
def t2790 : CertTree := (.branch false t9184 [(1,t9185),(2,t9186),(4,t9187),(6,t9188),(9,t9189)])
theorem t2790_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,3,5,0] [] [] t2790 = true := by
  dsimp only [t2790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9184_ok,t9185_ok,t9186_ok,t9187_ok,t9188_ok,t9189_ok]
  decide +kernel
def t2789 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2789_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,5,3,0,0] [] [] t2789 = true := by
  decide +kernel
def t2788 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2788_ok : checkTreeNode 11 72 6 [1,0,0,4,5,2,0,3,0,0] [] [] t2788 = true := by
  decide +kernel
def t2787 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2787_ok : checkTreeNode 11 72 6 [1,0,5,4,0,2,0,3,0,0] [] [] t2787 = true := by
  decide +kernel
def t2786 : CertTree := (.advance 0 2 t9183)
theorem t2786_ok : checkTreeNode 11 72 6 [1,5,0,4,0,2,0,3,0,0] [] [] t2786 = true := by
  dsimp only [t2786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9183_ok]
  decide +kernel
def t2785 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2785_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,3,0,0] [5] [] t2785 = true := by
  decide +kernel
def t2784 : CertTree := (.branch false t9177 [(1,t9178),(3,t9179),(4,t9180),(6,t9181),(8,t9182)])
theorem t2784_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,3,0,5] [] [] t2784 = true := by
  dsimp only [t2784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9177_ok,t9178_ok,t9179_ok,t9180_ok,t9181_ok,t9182_ok]
  decide +kernel
def t2783 : CertTree := (.branch false t9171 [(1,t9172),(3,t9173),(4,t9174),(6,t9175),(9,t9176)])
theorem t2783_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,3,5,0] [] [] t2783 = true := by
  dsimp only [t2783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9171_ok,t9172_ok,t9173_ok,t9174_ok,t9175_ok,t9176_ok]
  decide +kernel
def t2782 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2782_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,5,3,0,0] [] [] t2782 = true := by
  decide +kernel
def t2781 : CertTree := (.branch false t9165 [(1,t9166),(3,t9167),(6,t9168),(8,t9169),(9,t9170)])
theorem t2781_ok : checkTreeNode 11 72 6 [1,0,4,0,5,2,0,3,0,0] [] [] t2781 = true := by
  dsimp only [t2781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9165_ok,t9166_ok,t9167_ok,t9168_ok,t9169_ok,t9170_ok]
  decide +kernel
def t2780 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2780_ok : checkTreeNode 11 72 6 [1,0,4,5,0,2,0,3,0,0] [] [] t2780 = true := by
  decide +kernel
def t2779 : CertTree := (.advance 0 2 t9164)
theorem t2779_ok : checkTreeNode 11 72 6 [1,5,4,0,0,2,0,3,0,0] [] [] t2779 = true := by
  dsimp only [t2779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9164_ok]
  decide +kernel
def t2778 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t2778_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,0,3,0,0] [5] [] t2778 = true := by
  decide +kernel
def t598 : CertTree := (.branch false t2785 [(1,t2786),(2,t2787),(4,t2788),(6,t2789),(8,t2790),(9,t2791)])
theorem t598_ok : checkTreeNode 11 72 5 [1,0,0,4,0,2,0,3,0,0] [] [] t598 = true := by
  dsimp only [t598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2785_ok,t2786_ok,t2787_ok,t2788_ok,t2789_ok,t2790_ok,t2791_ok]
  decide +kernel
def t597 : CertTree := (.branch false t2778 [(1,t2779),(3,t2780),(4,t2781),(6,t2782),(8,t2783),(9,t2784)])
theorem t597_ok : checkTreeNode 11 72 5 [1,0,4,0,0,2,0,3,0,0] [] [] t597 = true := by
  dsimp only [t597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2778_ok,t2779_ok,t2780_ok,t2781_ok,t2782_ok,t2783_ok,t2784_ok]
  decide +kernel
end Pure11L72
