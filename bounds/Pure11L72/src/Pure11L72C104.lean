import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t118921 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t118921_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,10,4,5,6] [] [] t118921 = true := by
  decide +kernel
def t118920 : CertTree := (.conflictDup 3 6 7 10)
theorem t118920_ok : checkTreeNode 11 72 11 [1,7,0,3,10,2,0,4,5,6] [] [] t118920 = true := by
  decide +kernel
def t118919 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t118919_ok : checkTreeNode 11 72 11 [1,7,10,3,0,2,0,4,5,6] [] [] t118919 = true := by
  decide +kernel
def t118918 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118918_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,0,4,5,6] [10] [] t118918 = true := by
  decide +kernel
def t118917 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t118917_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,10,4,5,8] [] [] t118917 = true := by
  decide +kernel
def t118916 : CertTree := (.conflictDup 3 5 8 10)
theorem t118916_ok : checkTreeNode 11 72 11 [1,6,0,3,10,2,0,4,5,8] [] [] t118916 = true := by
  decide +kernel
def t118915 : CertTree := (.conflictDup 2 4 8 10)
theorem t118915_ok : checkTreeNode 11 72 11 [1,6,10,3,0,2,0,4,5,8] [] [] t118915 = true := by
  decide +kernel
def t118914 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118914_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,0,4,5,8] [10] [] t118914 = true := by
  decide +kernel
def t80418 : CertTree := (.conflictDup 5 7 8 10)
theorem t80418_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,9,4,6,5] [] [] t80418 = true := by
  decide +kernel
def t80417 : CertTree := (.conflictDup 4 6 8 10)
theorem t80417_ok : checkTreeNode 11 72 10 [1,7,0,3,9,2,0,4,6,5] [] [] t80417 = true := by
  decide +kernel
def t80416 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t80416_ok : checkTreeNode 11 72 10 [1,7,9,3,0,2,0,4,6,5] [] [] t80416 = true := by
  decide +kernel
def t80415 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80415_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,4,6,5] [9] [] t80415 = true := by
  decide +kernel
def t80414 : CertTree := (.conflictDup 6 8 8 10)
theorem t80414_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,9,4,8,5] [] [] t80414 = true := by
  decide +kernel
def t80413 : CertTree := (.conflictDup 3 5 7 9)
theorem t80413_ok : checkTreeNode 11 72 10 [1,6,0,3,9,2,0,4,8,5] [] [] t80413 = true := by
  decide +kernel
def t80412 : CertTree := (.conflictDup 2 4 7 9)
theorem t80412_ok : checkTreeNode 11 72 10 [1,6,9,3,0,2,0,4,8,5] [] [] t80412 = true := by
  decide +kernel
def t80411 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80411_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,4,8,5] [9] [] t80411 = true := by
  decide +kernel
def t80410 : CertTree := (.conflictDup 3 6 7 9)
theorem t80410_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,4,9,5] [] [] t80410 = true := by
  decide +kernel
def t80409 : CertTree := (.conflictDup 3 6 6 8)
theorem t80409_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,9,4,0,5] [] [] t80409 = true := by
  decide +kernel
def t80408 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80408_ok : checkTreeNode 11 72 10 [1,6,9,3,8,2,0,4,0,5] [] [] t80408 = true := by
  decide +kernel
def t80407 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80407_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,4,0,5] [9] [] t80407 = true := by
  decide +kernel
def t80406 : CertTree := (.branch false t118918 [(2,t118919),(4,t118920),(6,t118921)])
theorem t80406_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,4,5,6] [] [] t80406 = true := by
  dsimp only [t80406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118918_ok,t118919_ok,t118920_ok,t118921_ok]
  decide +kernel
def t80405 : CertTree := (.branch false t118914 [(2,t118915),(4,t118916),(6,t118917)])
theorem t80405_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,4,5,8] [] [] t80405 = true := by
  dsimp only [t80405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118914_ok,t118915_ok,t118916_ok,t118917_ok]
  decide +kernel
def t80404 : CertTree := (.conflictDup 5 8 8 10)
theorem t80404_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,4,8,7] [] [] t80404 = true := by
  decide +kernel
def t80403 : CertTree := (.conflictDup 3 5 7 9)
theorem t80403_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,4,8,7] [] [] t80403 = true := by
  decide +kernel
def t80402 : CertTree := (.conflictDup 0 3 8 10)
theorem t80402_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,4,8,7] [] [] t80402 = true := by
  decide +kernel
def t80401 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80401_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,4,8,7] [9] [] t80401 = true := by
  decide +kernel
def t80400 : CertTree := (.conflictDup 5 8 8 10)
theorem t80400_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,9,4,7,8] [] [] t80400 = true := by
  decide +kernel
def t80399 : CertTree := (.conflictDup 4 6 7 9)
theorem t80399_ok : checkTreeNode 11 72 10 [1,5,0,3,9,2,0,4,7,8] [] [] t80399 = true := by
  decide +kernel
def t80398 : CertTree := (.conflictDup 0 3 8 10)
theorem t80398_ok : checkTreeNode 11 72 10 [1,5,9,3,0,2,0,4,7,8] [] [] t80398 = true := by
  decide +kernel
def t80397 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80397_ok : checkTreeNode 11 72 10 [1,5,0,3,0,2,0,4,7,8] [9] [] t80397 = true := by
  decide +kernel
def t46757 : CertTree := (.branch false t80415 [(2,t80416),(4,t80417),(6,t80418)])
theorem t46757_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,4,6,5] [] [] t46757 = true := by
  dsimp only [t46757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80415_ok,t80416_ok,t80417_ok,t80418_ok]
  decide +kernel
def t46756 : CertTree := (.branch false t80411 [(2,t80412),(4,t80413),(6,t80414)])
theorem t46756_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,4,8,5] [] [] t46756 = true := by
  dsimp only [t46756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80411_ok,t80412_ok,t80413_ok,t80414_ok]
  decide +kernel
def t46755 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(2,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t46755_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,4,0,5] [] [] t46755 = true := by
  decide +kernel
def t46754 : CertTree := (.branch false t80407 [(2,t80408),(6,t80409),(8,t80410)])
theorem t46754_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,4,0,5] [] [] t46754 = true := by
  dsimp only [t46754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80407_ok,t80408_ok,t80409_ok,t80410_ok]
  decide +kernel
def t46753 : CertTree := (.dual 20 [(4,p 0x1529282241cc3462902946),(1,p 0x1529282241cc)] [])
theorem t46753_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,4,0,5] [] [] t46753 = true := by
  decide +kernel
def t46752 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46752_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,4,0,5] [8] [] t46752 = true := by
  decide +kernel
def t46751 : CertTree := (.advance 7 9 t80406)
theorem t46751_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,4,5,6] [] [] t46751 = true := by
  dsimp only [t46751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80406_ok]
  decide +kernel
def t46750 : CertTree := (.advance 7 9 t80405)
theorem t46750_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,4,5,8] [] [] t46750 = true := by
  dsimp only [t46750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80405_ok]
  decide +kernel
def t46749 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46749_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,4,5,0] [] [] t46749 = true := by
  decide +kernel
def t46748 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t46748_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,4,5,0] [] [] t46748 = true := by
  decide +kernel
def t46747 : CertTree := (.dual 10001 [(833,p 0x2a529229482a49cc3462903146),(834,p 0x2a529229482641cc3462902946)] [])
theorem t46747_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,4,5,0] [] [] t46747 = true := by
  decide +kernel
def t46746 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46746_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,4,5,0] [8] [] t46746 = true := by
  decide +kernel
def t46745 : CertTree := (.branch false t80401 [(2,t80402),(4,t80403),(6,t80404)])
theorem t46745_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,4,8,7] [] [] t46745 = true := by
  dsimp only [t46745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80401_ok,t80402_ok,t80403_ok,t80404_ok]
  decide +kernel
def t46744 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271a314824418820c2)] [])
theorem t46744_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,4,0,7] [] [] t46744 = true := by
  decide +kernel
def t46743 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t46743_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,4,0,7] [] [] t46743 = true := by
  decide +kernel
def t46742 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t46742_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,4,0,7] [] [] t46742 = true := by
  decide +kernel
def t46741 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46741_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,4,0,7] [8] [] t46741 = true := by
  decide +kernel
def t46740 : CertTree := (.branch false t80397 [(2,t80398),(4,t80399),(6,t80400)])
theorem t46740_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,4,7,8] [] [] t46740 = true := by
  dsimp only [t46740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80397_ok,t80398_ok,t80399_ok,t80400_ok]
  decide +kernel
def t46739 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46739_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,8,4,7,0] [] [] t46739 = true := by
  decide +kernel
def t46738 : CertTree := (.conflictDup 3 5 7 9)
theorem t46738_ok : checkTreeNode 11 72 9 [1,5,0,3,8,2,0,4,7,0] [] [] t46738 = true := by
  decide +kernel
def t46737 : CertTree := (.conflictDup 2 4 7 9)
theorem t46737_ok : checkTreeNode 11 72 9 [1,5,8,3,0,2,0,4,7,0] [] [] t46737 = true := by
  decide +kernel
def t46736 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46736_ok : checkTreeNode 11 72 9 [1,5,0,3,0,2,0,4,7,0] [8] [] t46736 = true := by
  decide +kernel
def t23329 : CertTree := (.conflictDup 6 8 8 10)
theorem t23329_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,4,6,5] [] [] t23329 = true := by
  decide +kernel
def t23328 : CertTree := (.conflictDup 3 5 7 9)
theorem t23328_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,4,6,5] [] [] t23328 = true := by
  decide +kernel
def t23327 : CertTree := (.conflictDup 2 4 7 9)
theorem t23327_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,4,6,5] [] [] t23327 = true := by
  decide +kernel
def t23326 : CertTree := (.advance 0 2 t46757)
theorem t23326_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,4,6,5] [] [] t23326 = true := by
  dsimp only [t23326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46757_ok]
  decide +kernel
def t23325 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23325_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,4,6,5] [7] [] t23325 = true := by
  decide +kernel
def t23324 : CertTree := (.branch false t46752 [(2,t46753),(4,t46754),(6,t46755),(8,t46756)])
theorem t23324_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,4,0,5] [] [] t23324 = true := by
  dsimp only [t23324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46752_ok,t46753_ok,t46754_ok,t46755_ok,t46756_ok]
  decide +kernel
def t23323 : CertTree := (.conflictDup 6 8 8 10)
theorem t23323_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,4,5,6] [] [] t23323 = true := by
  decide +kernel
def t23322 : CertTree := (.conflictDup 4 6 7 9)
theorem t23322_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,4,5,6] [] [] t23322 = true := by
  decide +kernel
def t23321 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t23321_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,4,5,6] [] [] t23321 = true := by
  decide +kernel
def t23320 : CertTree := (.advance 0 2 t46751)
theorem t23320_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,4,5,6] [] [] t23320 = true := by
  dsimp only [t23320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46751_ok]
  decide +kernel
def t23319 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23319_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,4,5,6] [7] [] t23319 = true := by
  decide +kernel
def t23318 : CertTree := (.branch false t46746 [(2,t46747),(4,t46748),(6,t46749),(9,t46750)])
theorem t23318_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,4,5,0] [] [] t23318 = true := by
  dsimp only [t23318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46746_ok,t46747_ok,t46748_ok,t46749_ok,t46750_ok]
  decide +kernel
def t23317 : CertTree := (.branch false t46741 [(2,t46742),(4,t46743),(6,t46744),(8,t46745)])
theorem t23317_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,4,0,7] [] [] t23317 = true := by
  dsimp only [t23317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46741_ok,t46742_ok,t46743_ok,t46744_ok,t46745_ok]
  decide +kernel
def t23316 : CertTree := (.branch false t46736 [(2,t46737),(4,t46738),(6,t46739),(9,t46740)])
theorem t23316_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,4,7,0] [] [] t23316 = true := by
  dsimp only [t23316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46736_ok,t46737_ok,t46738_ok,t46739_ok,t46740_ok]
  decide +kernel
def t23315 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t23315_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,7,4,0,0] [] [] t23315 = true := by
  decide +kernel
def t23314 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23314_ok : checkTreeNode 11 72 8 [1,5,0,3,7,2,0,4,0,0] [] [] t23314 = true := by
  decide +kernel
def t23313 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t23313_ok : checkTreeNode 11 72 8 [1,5,7,3,0,2,0,4,0,0] [] [] t23313 = true := by
  decide +kernel
def t23312 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23312_ok : checkTreeNode 11 72 8 [1,5,0,3,0,2,0,4,0,0] [7] [] t23312 = true := by
  decide +kernel
def t9057 : CertTree := (.branch false t23325 [(1,t23326),(2,t23327),(4,t23328),(6,t23329)])
theorem t9057_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,4,6,5] [] [] t9057 = true := by
  dsimp only [t9057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23325_ok,t23326_ok,t23327_ok,t23328_ok,t23329_ok]
  decide +kernel
def t9056 : CertTree := (.dual 10002 [(588,p 0xa94940a49c524c4482905922082),(588,p 0x54a4a0524e3c62905922082),(295,p 0x54a4a0524e3462904922082),(588,p 0xa1082)] [])
theorem t9056_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,4,0,5] [] [] t9056 = true := by
  decide +kernel
def t9055 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t9055_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,4,0,5] [] [] t9055 = true := by
  decide +kernel
def t9054 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t9054_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,4,0,5] [] [] t9054 = true := by
  decide +kernel
def t9053 : CertTree := (.advance 0 2 t23324)
theorem t9053_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,4,0,5] [] [] t9053 = true := by
  dsimp only [t9053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23324_ok]
  decide +kernel
def t9052 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9052_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,4,0,5] [6] [] t9052 = true := by
  decide +kernel
def t9051 : CertTree := (.branch false t23319 [(1,t23320),(2,t23321),(4,t23322),(6,t23323)])
theorem t9051_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,4,5,6] [] [] t9051 = true := by
  dsimp only [t9051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23319_ok,t23320_ok,t23321_ok,t23322_ok,t23323_ok]
  decide +kernel
def t9050 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t9050_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,4,5,0] [] [] t9050 = true := by
  decide +kernel
def t9049 : CertTree := (.conflictDup 3 5 7 9)
theorem t9049_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,4,5,0] [] [] t9049 = true := by
  decide +kernel
def t9048 : CertTree := (.conflictDup 2 4 7 9)
theorem t9048_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,4,5,0] [] [] t9048 = true := by
  decide +kernel
def t9047 : CertTree := (.advance 0 2 t23318)
theorem t9047_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,4,5,0] [] [] t9047 = true := by
  dsimp only [t9047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23318_ok]
  decide +kernel
def t9046 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t9046_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,4,5,0] [6] [] t9046 = true := by
  decide +kernel
def t9045 : CertTree := (.branch false t23312 [(2,t23313),(4,t23314),(6,t23315),(8,t23316),(9,t23317)])
theorem t9045_ok : checkTreeNode 11 72 7 [1,5,0,3,0,2,0,4,0,0] [] [] t9045 = true := by
  dsimp only [t9045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23312_ok,t23313_ok,t23314_ok,t23315_ok,t23316_ok,t23317_ok]
  decide +kernel
def t2755 : CertTree := (.branch false t9052 [(1,t9053),(2,t9054),(4,t9055),(6,t9056),(8,t9057)])
theorem t2755_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,4,0,5] [] [] t2755 = true := by
  dsimp only [t2755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9052_ok,t9053_ok,t9054_ok,t9055_ok,t9056_ok,t9057_ok]
  decide +kernel
def t2754 : CertTree := (.branch false t9046 [(1,t9047),(2,t9048),(4,t9049),(6,t9050),(9,t9051)])
theorem t2754_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,4,5,0] [] [] t2754 = true := by
  dsimp only [t2754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9046_ok,t9047_ok,t9048_ok,t9049_ok,t9050_ok,t9051_ok]
  decide +kernel
def t2753 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2753_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,5,4,0,0] [] [] t2753 = true := by
  decide +kernel
def t2752 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2752_ok : checkTreeNode 11 72 6 [1,0,0,3,5,2,0,4,0,0] [] [] t2752 = true := by
  decide +kernel
def t2751 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2751_ok : checkTreeNode 11 72 6 [1,0,5,3,0,2,0,4,0,0] [] [] t2751 = true := by
  decide +kernel
def t2750 : CertTree := (.advance 0 2 t9045)
theorem t2750_ok : checkTreeNode 11 72 6 [1,5,0,3,0,2,0,4,0,0] [] [] t2750 = true := by
  dsimp only [t2750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9045_ok]
  decide +kernel
def t2749 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t2749_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,4,0,0] [5] [] t2749 = true := by
  decide +kernel
def t576 : CertTree := (.branch false t2749 [(1,t2750),(2,t2751),(4,t2752),(6,t2753),(8,t2754),(9,t2755)])
theorem t576_ok : checkTreeNode 11 72 5 [1,0,0,3,0,2,0,4,0,0] [] [] t576 = true := by
  dsimp only [t576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2749_ok,t2750_ok,t2751_ok,t2752_ok,t2753_ok,t2754_ok,t2755_ok]
  decide +kernel
end Pure11L72
